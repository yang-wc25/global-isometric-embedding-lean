import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature

/-! Estimate translated Gaussian lattice masses and exterior moments at the sampled mesh. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section OriginalPhysicalLatticeMass

open MeasureTheory CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open scoped SchwartzMap

private abbrev originalIntegerLattice (n₁:ℕ) : Submodule ℤ (CriticalEmbedding.E n₁) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n₁) ℝ).toBasis)

private def originalIntegerLatticeEquiv (n₁:ℕ) :
    (Fin n₁→ℤ) ≃ originalIntegerLattice n₁ := by
  classical
  let basis₁:=(EuclideanSpace.basisFun (Fin n₁) ℝ).toBasis
  let put: (Fin n₁→ℤ) → originalIntegerLattice n₁ := fun m₁=>⟨nativeIntegerPoint m₁,by
    apply (basis₁.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨m₁ i,by simp [basis₁,nativeIntegerPoint]⟩⟩
  apply Equiv.ofBijective put
  constructor
  · intro a₁ b₁ same
    funext i
    have h:(a₁ i:ℝ)=(b₁ i:ℝ):=
      congrArg (fun v:originalIntegerLattice n₁=>(v:CriticalEmbedding.E n₁) i) same
    exact_mod_cast h
  · intro v
    have integer (i:Fin n₁):∃m₁:ℤ,(m₁:ℝ)=(v:CriticalEmbedding.E n₁) i:=by
      have value:=(basis₁.mem_span_iff_repr_mem ℤ (v:CriticalEmbedding.E n₁)).mp v.property i
      simpa [basis₁] using value
    choose m₁ hm₁ using integer
    refine ⟨m₁,Subtype.ext ?_⟩
    apply (EuclideanSpace.equiv (Fin n₁) ℝ).injective
    funext i
    exact hm₁ i

private theorem originalIntegerLatticeEquiv_coe (n₁:ℕ) (m₁:Fin n₁→ℤ) :
    ((originalIntegerLatticeEquiv n₁ m₁:originalIntegerLattice n₁):CriticalEmbedding.E n₁)=
      nativeIntegerPoint m₁ := rfl

/-- Summability is for the original integer grid after the actual dilation
and translation. No compact truncation is used to obtain convergence. -/
private theorem original_translated_grid_summable (n₁:ℕ)
    (f₁:SchwartzMap (CriticalEmbedding.E n₁) ℝ) (mesh:ℝ)
    (shift:CriticalEmbedding.E n₁) (positive:0<mesh) :
    Summable (fun m₁:Fin n₁→ℤ=>f₁ (shift+mesh • nativeIntegerPoint m₁)) := by
  classical
  let dilation:CriticalEmbedding.E n₁≃L[ℝ]CriticalEmbedding.E n₁:=
    (LinearEquiv.smulOfNeZero ℝ (CriticalEmbedding.E n₁) mesh positive.ne').toContinuousLinearEquiv
  let pulled:SchwartzMap (CriticalEmbedding.E n₁) ℝ:=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ dilation f₁
  let center:=mesh⁻¹ • shift
  letI:DiscreteTopology (originalIntegerLattice n₁):=by
    unfold originalIntegerLattice
    infer_instance
  obtain ⟨majorant,summable,dominates⟩:=schwartz_lattice_jet_majorant
    (originalIntegerLattice n₁) pulled 0 (R:=‖center‖) (norm_nonneg center)
  have lattice:Summable (fun v:originalIntegerLattice n₁=>
      ‖pulled (center+(v:CriticalEmbedding.E n₁))‖):=by
    refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ summable
    intro v
    simpa only [norm_iteratedFDeriv_zero] using dominates v center le_rfl
  have indexed:=((originalIntegerLatticeEquiv n₁).summable_iff).2 lattice
  change Summable (fun m₁:Fin n₁→ℤ=>
    ‖pulled (center+((originalIntegerLatticeEquiv n₁ m₁:
      originalIntegerLattice n₁):CriticalEmbedding.E n₁))‖) at indexed
  have values (m₁:Fin n₁→ℤ):
      pulled (center+nativeIntegerPoint m₁)=f₁ (shift+mesh • nativeIntegerPoint m₁):=by
    change f₁ (mesh • (mesh⁻¹ • shift+nativeIntegerPoint m₁))=_
    rw [smul_add,smul_smul,mul_inv_cancel₀ positive.ne',one_smul]
  have norms:Summable (fun m₁:Fin n₁→ℤ=>‖f₁ (shift+mesh • nativeIntegerPoint m₁)‖):=by
    simpa only [originalIntegerLatticeEquiv_coe,values] using indexed
  exact norms.of_norm

/-- The zeroth quadrature price gives a uniform mass bound for every
finite part of the same nonnegative Schwartz grid, independently of its
translation and of its mesh in the unit interval. -/
private theorem exists_original_translated_schwartz_mass (n₁:ℕ)
    (f₁:SchwartzMap (CriticalEmbedding.E n₁) ℝ) (nonnegative:∀x,0≤f₁ x) :
    ∃ ceiling>0,∀mesh:ℝ,0<mesh→mesh≤1→∀shift:CriticalEmbedding.E n₁,
      ∀sites:Finset (Fin n₁→ℤ),
        mesh^n₁*(∑m₁∈sites,f₁ (shift+mesh • nativeIntegerPoint m₁))≤ceiling := by
  classical
  obtain ⟨constant,pos,quadrature⟩:=exists_translated_lattice_quadrature_bound_banach n₁ 0
  let jets:ℝ:=∑j∈Finset.range (n₁+1+1),
    ∫x:CriticalEmbedding.E n₁,‖iteratedFDeriv ℝ j (f₁:CriticalEmbedding.E n₁→ℝ) x‖
  have jetsNonnegative:0≤jets:=by
    exact Finset.sum_nonneg (fun j _=>integral_nonneg (fun _=>norm_nonneg _))
  refine ⟨|∫x:CriticalEmbedding.E n₁,f₁ x| + constant*jets+1,by positivity,?_⟩
  intro mesh positive small shift sites
  have summable:=original_translated_grid_summable n₁ f₁ mesh shift positive
  have partialBound : (∑m₁∈sites,f₁ (shift+mesh • nativeIntegerPoint m₁))≤
      ∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁):=
    Summable.sum_le_tsum sites (fun _ _=>nonnegative _) summable
  have «near»:
      |mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁))-
        ∫x:CriticalEmbedding.E n₁,f₁ x|≤constant*jets:=by
    simpa only [jets,nativeIntegerPoint,Real.norm_eq_abs,smul_eq_mul,pow_zero,mul_one,Nat.zero_add]
      using quadrature ℝ f₁ mesh shift positive small
  have above:mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁))≤
      constant*jets+|∫x:CriticalEmbedding.E n₁,f₁ x|:=by
    have error:=(le_abs_self (mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁))-
      ∫x:CriticalEmbedding.E n₁,f₁ x)).trans «near»
    have integralBound:=le_abs_self (∫x:CriticalEmbedding.E n₁,f₁ x)
    linarith only [error,integralBound]
  calc
    _≤mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁)):=
      mul_le_mul_of_nonneg_left partialBound (pow_nonneg positive.le n₁)
    _≤constant*jets+|∫x:CriticalEmbedding.E n₁,f₁ x|:=above
    _≤|∫x:CriticalEmbedding.E n₁,f₁ x| + constant*jets+1:=by linarith


/-- The same early Gaussian price controls the full original lattice and
every finite subset, for every physical translation and permitted mesh. -/
theorem exists_original_gaussian_grid_mass (n₁:ℕ) (rate:ℝ) (positive:0<rate) :
    ∃ ceiling>0,∀(r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→
      let value:=fun m₁:Fin n₁→ℤ=>
        Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)
      Summable value ∧ ((r₁:ℝ)/width)^n₁*(∑'m₁,value m₁)≤ceiling ∧
        ∀sites:Finset (Fin n₁→ℤ),((r₁:ℝ)/width)^n₁*(∑m₁∈sites,value m₁)≤ceiling := by
  classical
  let f₁:SchwartzMap (CriticalEmbedding.E n₁) ℝ:=
    polynomialGaussian (fun _:CriticalEmbedding.E n₁=>(1:ℝ)) (fun y=>rate*‖y‖^2)
      (by fun_prop) (by fun_prop) positive (fun _=>le_rfl)
  have values (y:CriticalEmbedding.E n₁):f₁ y=Real.exp (-rate*‖y‖^2):=by
    change (1:ℝ)*Real.exp (-(rate*‖y‖^2))=_
    rw [one_mul,neg_mul]
  obtain ⟨ceiling,paid,mass⟩:=exists_original_translated_schwartz_mass n₁ f₁
    (fun y=>by rw [values]; exact (Real.exp_pos _).le)
  refine ⟨ceiling,paid,?_⟩
  intro r₁ width x positiveWidth small value
  have summable:Summable value:=by
    simpa only [value,values,siteOffset_grid] using
      original_translated_grid_summable n₁ f₁ ((r₁:ℝ)/width) (width⁻¹ • x)
        (div_pos r₁.property positiveWidth)
  have finite (sites:Finset (Fin n₁→ℤ)):
      ((r₁:ℝ)/width)^n₁*(∑m₁∈sites,value m₁)≤ceiling:=by
    simpa only [value,values,siteOffset_grid] using mass ((r₁:ℝ)/width)
      (div_pos r₁.property positiveWidth) ((div_le_one positiveWidth).2 small) (width⁻¹ • x) sites
  have factor:0<((r₁:ℝ)/width)^n₁:=pow_pos (div_pos r₁.property positiveWidth) n₁
  have infinite:(∑'m₁,value m₁)≤ceiling/((r₁:ℝ)/width)^n₁:=
    summable.tsum_le_of_sum_le (fun sites=>(le_div_iff₀ factor).2 (by
      simpa only [mul_comm] using finite sites))
  refine ⟨summable,?_,finite⟩
  simpa only [mul_comm] using (le_div_iff₀ factor).1 infinite

/-- One Gaussian lattice mass is bought before the physical support,
spacing, width and observation. The original sites and their exact
offsets are retained, including in dimension zero and for empty support. -/
theorem exists_original_physical_gaussian_lattice_mass (n₁:ℕ) (rate:ℝ) (positive:0<rate) :
    ∃ ceiling>0,∀(K:Set (CriticalEmbedding.E n₁)) (compact:IsCompact K)
      (r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→
      ((r₁:ℝ)/width)^n₁*
        (∑m₁∈physicalLatticeSites K compact r₁,
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))≤ceiling := by
  obtain ⟨ceiling,paid,mass⟩:=exists_original_gaussian_grid_mass n₁ rate positive
  refine ⟨ceiling,paid,?_⟩
  intro K compact r₁ width x positiveWidth small
  exact (mass r₁ width x positiveWidth small).2.2 (physicalLatticeSites K compact r₁)

/-- A Gaussian mass bound pays the actual finite vector sum. This form
applies directly to fixed-center multilinear jets and keeps the physical
factor (r/d)^n outside the sum. -/
theorem original_physical_lattice_gaussian_sum_price {n₁:ℕ} {Y₁:Type*}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    (rate ceiling fee:ℝ) (feeNonnegative:0≤fee)
    (K:Set (CriticalEmbedding.E n₁)) (compact:IsCompact K)
    (r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁) (positiveWidth:0<width)
    (mass:((r₁:ℝ)/width)^n₁*
      (∑m₁∈physicalLatticeSites K compact r₁,
        Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))≤ceiling)
    (field:(Fin n₁→ℤ)→Y₁)
    (price:∀m₁∈physicalLatticeSites K compact r₁,
      ‖field m₁‖≤fee*Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)) :
    ‖(((r₁:ℝ)/width)^n₁) • (∑m₁∈physicalLatticeSites K compact r₁,field m₁)‖≤fee*ceiling := by
  classical
  have factor:0≤((r₁:ℝ)/width)^n₁:=pow_nonneg (div_nonneg r₁.property.le positiveWidth.le) n₁
  calc
    _=((r₁:ℝ)/width)^n₁*‖∑m₁∈physicalLatticeSites K compact r₁,field m₁‖:=by
      rw [norm_smul,Real.norm_of_nonneg factor]
    _≤((r₁:ℝ)/width)^n₁*(∑m₁∈physicalLatticeSites K compact r₁,‖field m₁‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) factor
    _≤((r₁:ℝ)/width)^n₁*
        (∑m₁∈physicalLatticeSites K compact r₁,
          fee*Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum price) factor
    _=fee*(((r₁:ℝ)/width)^n₁*
        (∑m₁∈physicalLatticeSites K compact r₁,
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))):=by
      rw [←Finset.mul_sum]
      ring
    _≤fee*ceiling:=mul_le_mul_of_nonneg_left mass feeNonnegative


/-- Outside a growing offset ball, any requested power is paid by the
same Gaussian with half its damping. Only offset decay is used. -/
theorem original_gaussian_exterior_moment {X₁:Type*} [NormedAddCommGroup X₁]
    (rate:ℝ) (positive:0<rate) (N₁ q₁:ℕ) (h₁ ν:ℝ) (height:0<h₁)
    (y:X₁) (outside:1≤h₁^ν*‖y‖) :
    (1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2)≤
      h₁^(ν*(N₁:ℝ))*(((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate)))*
        Real.exp (-(rate/2)*‖y‖^2) := by
  have multiplier:1≤h₁^ν*(1+‖y‖):=outside.trans
    (mul_le_mul_of_nonneg_left (by linarith:‖y‖≤1+‖y‖) (Real.rpow_nonneg height.le _))
  have raised:1≤(h₁^ν*(1+‖y‖))^N₁:=by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) multiplier N₁
  have lift:=mul_le_mul_of_nonneg_right raised
    (show 0≤(1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2) by positivity)
  calc
    _≤(h₁^ν*(1+‖y‖))^N₁*((1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2)):=by
      simpa only [one_mul] using lift
    _=(h₁^ν)^N₁*((1+‖y‖)^(N₁+q₁)*Real.exp (-rate*‖y‖^2)):=by
      rw [mul_pow,pow_add]
      ring
    _≤(h₁^ν)^N₁*
        ((((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate)))*Real.exp (-(rate/2)*‖y‖^2)):=
      mul_le_mul_of_nonneg_left (absorb_gaussian_power (N₁+q₁) positive ‖y‖ (norm_nonneg _))
        (pow_nonneg (Real.rpow_nonneg height.le _) N₁)
    _=_:=by
      rw [Real.rpow_mul_natCast height.le]
      ring

/-- The discarded part of an arbitrary original finite lattice has every
fixed decay order, with a price chosen before the height, spacing, support
or observation. Polynomial frozen Taylor coefficients are included. -/
theorem exists_original_gaussian_lattice_tail_price (n₁:ℕ) (rate:ℝ) (positive:0<rate) (N₁ q₁:ℕ) :
    ∃ ceiling>0,∀(h₁ ν:ℝ),0<h₁→∀(r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→∀sites:Finset (Fin n₁→ℤ),
      (∀m₁∈sites,1≤h₁^ν*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)→
      ((r₁:ℝ)/width)^n₁*(∑m₁∈sites,
        (1+‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)^q₁*
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))≤
        ceiling*h₁^(ν*(N₁:ℝ)) := by
  classical
  obtain ⟨mass,massPositive,grid⟩:=exists_original_gaussian_grid_mass n₁ (rate/2) (half_pos positive)
  let price:=((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate))
  have pricePositive:0<price:=by dsimp only [price]; positivity
  refine ⟨price*mass,mul_pos pricePositive massPositive,?_⟩
  intro h₁ ν height r₁ width x positiveWidth small sites outside
  have bound:=(grid r₁ width x positiveWidth small).2.2 sites
  have factor:0≤((r₁:ℝ)/width)^n₁:=pow_nonneg (div_nonneg r₁.property.le positiveWidth.le) n₁
  calc
    _≤((r₁:ℝ)/width)^n₁*(∑m₁∈sites,
        h₁^(ν*(N₁:ℝ))*price*
          Real.exp (-(rate/2)*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)):=by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) factor
      intro m₁ hm₁
      exact original_gaussian_exterior_moment rate positive N₁ q₁ h₁ ν height _ (outside m₁ hm₁)
    _=(h₁^(ν*(N₁:ℝ))*price)*(((r₁:ℝ)/width)^n₁*
        (∑m₁∈sites,Real.exp (-(rate/2)*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))):=by
      rw [←Finset.mul_sum]
      ring
    _≤(h₁^(ν*(N₁:ℝ))*price)*mass:=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (Real.rpow_nonneg height.le _) pricePositive.le)
    _=(price*mass)*h₁^(ν*(N₁:ℝ)):=by ring


/-- The exterior estimate also holds for the entire discarded lattice,
with absolute convergence proved from its finite partial sums. -/
theorem exists_original_gaussian_lattice_tail_series_price (n₁:ℕ) (rate:ℝ)
    (positive:0<rate) (N₁ q₁:ℕ) :
    ∃ ceiling>0,∀(h₁ ν:ℝ),0<h₁→∀(r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→∀discarded:Set (Fin n₁→ℤ),
      (∀m₁∈discarded,1≤h₁^ν*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)→
      let value:=discarded.indicator (fun m₁:Fin n₁→ℤ=>
        (1+‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)^q₁*
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))
      Summable value ∧ ((r₁:ℝ)/width)^n₁*(∑'m₁,value m₁)≤ceiling*h₁^(ν*(N₁:ℝ)) := by
  classical
  obtain ⟨ceiling,paid,finite⟩:=exists_original_gaussian_lattice_tail_price n₁ rate positive N₁ q₁
  refine ⟨ceiling,paid,?_⟩
  intro h₁ ν height r₁ width x positiveWidth small discarded outside value
  have nonnegative (m₁:Fin n₁→ℤ):0≤value m₁:=by
    by_cases hit:m₁∈discarded
    · simp only [value,Set.indicator_of_mem hit]
      positivity
    · simp only [value,Set.indicator_of_notMem hit,le_refl]
  have partialBound (sites:Finset (Fin n₁→ℤ)):
      ((r₁:ℝ)/width)^n₁*(∑m₁∈sites,value m₁)≤ceiling*h₁^(ν*(N₁:ℝ)):=by
    have bound:=finite h₁ ν height r₁ width x positiveWidth small
      (sites.filter (fun m₁=>m₁∈discarded))
      (fun m₁ hm₁=>outside m₁ (Finset.mem_filter.mp hm₁).2)
    simpa only [Finset.sum_filter,value,Set.indicator] using bound
  have factor:0<((r₁:ℝ)/width)^n₁:=pow_pos (div_pos r₁.property positiveWidth) n₁
  have bounded (sites:Finset (Fin n₁→ℤ)):
      (∑m₁∈sites,value m₁)≤(ceiling*h₁^(ν*(N₁:ℝ)))/((r₁:ℝ)/width)^n₁:=
    (le_div_iff₀ factor).2 (by simpa only [mul_comm] using partialBound sites)
  have summable:Summable value:=summable_of_sum_le nonnegative bounded
  refine ⟨summable,?_⟩
  simpa only [mul_comm] using (le_div_iff₀ factor).1 (summable.tsum_le_of_sum_le bounded)

/-- The continuum has the identical exterior decay order. No derivative
of the material coefficients is required for this Gaussian tail. -/
theorem exists_original_gaussian_integral_tail_price (n₁:ℕ) (rate:ℝ) (positive:0<rate) (N₁ q₁:ℕ) :
    ∃ ceiling>0,∀(h₁ ν:ℝ),0<h₁→
      (∫y:CriticalEmbedding.E n₁ in {y|1≤h₁^ν*‖y‖},
        (1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2))≤ceiling*h₁^(ν*(N₁:ℝ)) := by
  let gauss:=fun y:CriticalEmbedding.E n₁=>Real.exp (-(rate/2)*‖y‖^2)
  let moment:=fun y:CriticalEmbedding.E n₁=>(1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2)
  let price:=((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate))
  have pricePositive:0<price:=by dsimp only [price]; positivity
  have integrableGauss:Integrable gauss:=integrable_floor_gaussian n₁ (half_pos positive)
  have massPositive:0<(∫y:CriticalEmbedding.E n₁,gauss y):=by
    dsimp only [gauss]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos positive)]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (half_pos positive)) _
  have integrableMoment:Integrable moment:=by
    apply (integrableGauss.const_mul
      ((q₁.factorial:ℝ)*Real.exp (1+1/(2*rate)))).mono'
    · exact (show Continuous moment by dsimp only [moment]; fun_prop).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (show 0≤moment y by dsimp only [moment]; positivity)]
      exact absorb_gaussian_power q₁ positive ‖y‖ (norm_nonneg y)
  refine ⟨price*(∫y:CriticalEmbedding.E n₁,gauss y),mul_pos pricePositive massPositive,?_⟩
  intro h₁ ν height
  let body:Set (CriticalEmbedding.E n₁):={y|1≤h₁^ν*‖y‖}
  let scale:=h₁^(ν*(N₁:ℝ))*price
  have scaleNonnegative:0≤scale:=mul_nonneg (Real.rpow_nonneg height.le _) pricePositive.le
  have measurable:MeasurableSet body:=
    (isClosed_le continuous_const (continuous_const.mul continuous_norm)).measurableSet
  have onBody:(∫y in body,moment y)≤∫y in body,scale*gauss y:=by
    apply setIntegral_mono_on integrableMoment.restrict (integrableGauss.const_mul scale).restrict measurable
    intro y hy
    exact original_gaussian_exterior_moment rate positive N₁ q₁ h₁ ν height y hy
  calc
    _≤∫y in body,scale*gauss y:=onBody
    _≤∫y:CriticalEmbedding.E n₁,scale*gauss y:=
      setIntegral_le_integral (integrableGauss.const_mul scale)
        (ae_of_all _ fun y=>mul_nonneg scaleNonnegative (Real.exp_pos _).le)
    _=scale*(∫y:CriticalEmbedding.E n₁,gauss y):=integral_const_mul scale gauss
    _=(price*(∫y:CriticalEmbedding.E n₁,gauss y))*h₁^(ν*(N₁:ℝ)):=by
      dsimp only [scale]
      ring

/-- A center outside the original closed ball is separated from every
observation in its half ball by at least half the original radius. -/
theorem original_half_ball_offset_escape {n₁:ℕ} (center x site:CriticalEmbedding.E n₁)
    (radius width:ℝ) (positiveWidth:0<width)
    (inside:x∈Metric.closedBall center (radius/2)) (outside:site∉Metric.closedBall center radius) :
    radius/2<width*‖siteOffset width x site‖ := by
  have «near»:_root_.Dist.dist x center≤radius/2:=Metric.mem_closedBall.mp inside
  have far:radius<_root_.Dist.dist site center:=lt_of_not_ge (fun h=>outside (Metric.mem_closedBall.mpr h))
  have triangle:=_root_.dist_triangle site x center
  have offset:width*‖siteOffset width x site‖=_root_.Dist.dist site x:=by
    rw [siteOffset,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr positiveWidth.le)]
    rw [←mul_assoc,mul_inv_cancel₀ positiveWidth.ne',one_mul]
    rw [dist_eq_norm,norm_sub_rev]
  rw [offset]
  linarith only [«near»,far,triangle]

/-- The true half-ball geometry gives the growing-offset condition for
the same excluded physical centers, with their original width. -/
theorem original_half_ball_offset_tail_gate {n₁:ℕ} (center x site:CriticalEmbedding.E n₁)
    (radius width h₁ ν:ℝ) (positiveWidth:0<width) (height:0<h₁)
    (inside:x∈Metric.closedBall center (radius/2)) (outside:site∉Metric.closedBall center radius)
    (buffer:width*h₁^(-ν)≤radius/2) :
    1<h₁^ν*‖siteOffset width x site‖ := by
  have escape:=original_half_ball_offset_escape center x site radius width positiveWidth inside outside
  have inverse:h₁^ν*h₁^(-ν)=1:=by
    rw [←Real.rpow_add height]
    simp
  have buffer':width≤h₁^ν*(radius/2):=by
    calc
      width=width*(h₁^ν*h₁^(-ν)):=by rw [inverse,mul_one]
      _=h₁^ν*(width*h₁^(-ν)):=by ring
      _≤h₁^ν*(radius/2):=mul_le_mul_of_nonneg_left buffer (Real.rpow_nonneg height.le _)
  have large:width<width*(h₁^ν*‖siteOffset width x site‖):=by
    calc
      width≤h₁^ν*(radius/2):=buffer'
      _<h₁^ν*(width*‖siteOffset width x site‖):=
        mul_lt_mul_of_pos_left escape (Real.rpow_pos_of_pos height _)
      _=width*(h₁^ν*‖siteOffset width x site‖):=by ring
  by_contra! small
  exact (not_le_of_gt large) ((mul_le_mul_of_nonneg_left small positiveWidth.le).trans_eq (mul_one width))


end OriginalPhysicalLatticeMass

#print axioms exists_original_gaussian_grid_mass
#print axioms exists_original_physical_gaussian_lattice_mass
#print axioms original_physical_lattice_gaussian_sum_price
#print axioms original_gaussian_exterior_moment
#print axioms exists_original_gaussian_lattice_tail_price
#print axioms exists_original_gaussian_lattice_tail_series_price
#print axioms exists_original_gaussian_integral_tail_price
#print axioms original_half_ball_offset_escape
#print axioms original_half_ball_offset_tail_gate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
