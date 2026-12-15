import CriticalEmbedding.Feedback.FreshRadialLiveProfiles
import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "M₀" => CriticalEmbedding.E k
local notation "ColX" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

open scoped MatrixOrder Matrix.Norms.Elementwise ComplexConjugate NNReal
open PhysicalSiteSampling OrdinaryRecursionMaterial

/-- The guard has scale ρ, the genuine interior pair uses scale 3ρ.
Their common radial function is unchanged. -/
def freshRadial_outer (χ : X → ℝ) : X → ℝ := fun y => χ ((3:ℝ)⁻¹ • y)

theorem freshRadial_forward_guard (B : FixedGaussianMaterial site)
    (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ)
    (cut : B.cutoff = (fun y => χ (rad • y))) :
    let η := freshRadial_outer χ
    let z := B.center
    let d := B.width
    let small := primaryCutoffBody (fun y => χ ((3*ρ) • y)) z d
    let large := primaryCutoffBody (fun y => η ((3*ρ) • y)) z d
    HasCompactSupport η ∧ (∀ y ∈ tsupport χ, η y = 1) ∧
      small ⊆ large ∧ large ⊆ B.body ∩ closedBall z ((d:ℝ)*(2/ρ)) := by
  intro η z d small large
  have hp : 0 < ρ := (mul_pos (by norm_num) rp).trans gap
  have scale : ContDiff ℝ ∞ (fun y : X => (3:ℝ)⁻¹ • y) := contDiff_id.const_smul _
  have bound (y : X) (h : y ∈ tsupport χ) : ‖y‖ ≤ 2 := by
    simpa only [mem_closedBall,dist_zero_right] using supp h
  have compact : HasCompactSupport η := by
    apply (isCompact_closedBall (0:X) 6).of_isClosed_subset (isClosed_tsupport η)
    intro y hy
    have trim := bound _ (tsupport_comp_subset_preimage χ scale.continuous hy)
    rw [mem_closedBall,dist_zero_right]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹)] at trim
    linarith only [trim]
  have flat (y) (hy : y ∈ tsupport χ) : η y = 1 := by
    apply unit
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹)]
    linarith only [bound y hy]
  refine ⟨compact,flat,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨y,subset_tsupport _ ?_,rfl⟩
    have eq := flat _ (tsupport_comp_subset_preimage χ ((continuous_id : Continuous (fun x : X => x)).const_smul (3*ρ)) hy)
    exact fun bad => one_ne_zero (eq.symm.trans bad)
  · have scaled (y : X) : η ((3*ρ) • y) = χ (ρ • y) := by
      unfold η freshRadial_outer
      rw [smul_smul,show (3:ℝ)⁻¹ * (3*ρ) = ρ by ring]
    rintro _ ⟨y,hy,rfl⟩
    rw [funext scaled] at hy
    have rate := bound _ (tsupport_comp_subset_preimage χ ((continuous_id : Continuous (fun x : X => x)).const_smul ρ) hy)
    change ‖ρ • y‖ ≤ 2 at rate
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at rate
    have span : ‖y‖ ≤ 2/ρ := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le rate)
    constructor
    · refine ⟨y,subset_tsupport B.cutoff ?_,rfl⟩
      have plateau : B.cutoff y = 1 := by
        rw [cut]
        apply unit
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
        refine (mul_le_mul_of_nonneg_left span rp.le).trans_lt ?_
        rw [← mul_div_assoc,div_lt_iff₀ hp]
        linarith only [gap]
      exact fun bad => one_ne_zero (plateau.symm.trans bad)
    · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
      exact mul_le_mul_of_nonneg_left span d.property.le

/-- The original registered cell pays the outer shell, without enlarging
its support. This supplies all positive-forward fields on the same
physical ray that is used by the angular moment receiver. -/
theorem freshRadial_forward_material (B : FixedGaussianMaterial site)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nonzero : σ ≠ 0)
    (G : X → Y) (frame : X → M₀ →L[ℝ] Y) (str : X → M₀ →L[ℝ] M₀)
    (O : Set X) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame str O)
    (imm : ∀ y ∈ O, Function.Injective (fderiv ℝ G y))
    (hf : ContDiffOn ℝ ∞ frame O) (hrt : ContDiffOn ℝ ∞ str O)
    (normal : ∀ y ∈ O, ∀ a : M₀, frame y (str y a) ∈ (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ)
    (cut : B.cutoff = fun y => χ (rad • y)) (H : Matrix (Fin n) (Fin n) ℂ)
    (hs : H.transpose = H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X) (vs : List ColX)
    (fit : B.body ∩ closedBall B.center ((B.width:ℝ)*(2/ρ)) ⊆ O) :
    ∃ R : PositiveForwardMaterial site B.source j σ G frame str H hs pos ξ vs
        χ (freshRadial_outer χ) (3*ρ) B.center B.width,
      R.placed.body ⊆ B.body ∩ closedBall B.center ((B.width:ℝ)*(2/ρ)) := by
  obtain ⟨compact,flat,small,large⟩ := freshRadial_forward_guard B χ unit supp rp gap cut
  have up : 0 < ρ := (mul_pos (by norm_num) rp).trans gap
  have reg : ContDiff ℝ ∞ (freshRadial_outer χ) := smooth.comp (contDiff_id.const_smul _)
  obtain ⟨Z,source,ctr,width,freq,gate,co,si,re,im⟩ := exists_finitePrimary_reconstructed_material
    site B.source j σ α nonzero G frame str O op phys imm hf hrt normal H hs pos ξ vs
    χ (freshRadial_outer χ) smooth reg compact flat (3*ρ) (by positivity) B.center B.width
    (small.trans (large.trans fit)) (fun _ hx => B.target (large hx).1)
    (by rintro _ ⟨x,hx,rfl⟩; exact B.window ⟨x,(large hx).1,rfl⟩)
  refine ⟨⟨Z,source,ctr,width,freq,gate,co,si,re,im⟩,?_⟩
  change primaryCutoffBody Z.cutoff Z.center Z.width ⊆ _
  rw [gate,ctr,width]
  exact large

/-- Fourteen complete transport recursions, not fourteen more observer
derivatives. The constant is kept separate from every mesh parameter.
No high-order estimate is being applied to an uncancelled low row. -/
theorem freshRadial_fourteenth_pressure {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    ∃ L₀ : ℕ, ∃ bill > (0:ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 → a^par.β ≤ 1/36 →
    let e := blockExponent stage
    let m := 14*(nativeGridFeedbackDepth n stage - 520 + 1)
    let gain := (a^e)^(-3:ℝ) * a^(-(e/32))
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2 * Real.sqrt (a^par.β)
    3*ρ ∈ Icc (0:ℝ) 1 ∧
    gain * (d^3*((d/w)^m + (3*ρ)^(L₀+1))) ≤ bill * d^3 * a^(21/10:ℝ) := by
  obtain ⟨l,hl⟩ := freshRadial_cut_pressure par
  let fee := 1+(6:ℝ)^(l+1)
  have feePos : 0 < fee := by unfold fee; positivity
  refine ⟨14*(l+1)-1,2*fee^14,by positivity,?_⟩
  intro a ap small thin e m gain w d ρ
  let s := nativeGridFeedbackDepth n stage - 520 + 1
  let u := (d/w)^s
  let v := (3*ρ)^(l+1)
  have pp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have hn : 0 ≤ u := pow_nonneg (div_nonneg pp.le (Real.sqrt_nonneg _)) _
  obtain ⟨radius,base⟩ := hl ap small thin
  have vn : 0 ≤ v := pow_nonneg radius.1 _
  have high : 1 ≤ gain := by
    have b : 0 < a^e := Real.rpow_pos_of_pos ap _
    have le : a^e ≤ 1 := Real.rpow_le_one ap.le small (blockExponent_pos stage).le
    exact one_le_mul_of_one_le_of_one_le
      ((Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge b le (by norm_num)))
      ((Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge ap small
        (neg_nonpos.mpr (div_nonneg (blockExponent_pos stage).le (by norm_num)))))
  have main : gain*(u+v) ≤ fee*a^(1/8+1/40:ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos pp 3)
    calc
      _ = gain*(d^3*(u+v)) := by ring
      _ ≤ fee*d^3*a^(1/8+1/40:ℝ) := base
      _ = _ := by ring
  have each (x : ℝ) (nn : 0 ≤ x) (hx : x ≤ u+v) :
      gain*x^14 ≤ fee^14*a^(21/10:ℝ) := by
    calc
      _ ≤ gain^14*x^14 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ high (by norm_num)) (by positivity)
      _ = (gain*x)^14 := (mul_pow _ _ _).symm
      _ ≤ (fee*a^(1/8+1/40:ℝ))^14 := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans high) nn)
        ((mul_le_mul_of_nonneg_left hx (zero_le_one.trans high)).trans main) _
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (a^(1/8+1/40:ℝ)),← Real.rpow_mul ap.le]
        norm_num
  refine ⟨radius,?_⟩
  rw [show 14*(l+1)-1+1=14*(l+1) by omega,show m = s*14 from Nat.mul_comm 14 s,
    show 14*(l+1) = (l+1)*14 from Nat.mul_comm 14 (l+1),pow_mul _ s 14,pow_mul _ (l+1) 14]
  calc
    _ = d^3*(gain*u^14 + gain*v^14) := by unfold u v; ring
    _ ≤ d^3*(fee^14*a^(21/10:ℝ)+fee^14*a^(21/10:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (each u hn (le_add_of_nonneg_right vn))
        (each v vn (le_add_of_nonneg_left hn))) (by positivity)
    _ = _ := by ring

/-- The strain in the original real column is what the W gate requests.
There is a factor σ⁻¹ here, even though it does not occur in the raw
metric variation. No positive power of σ is used twice. -/
theorem freshRadial_forward_projection (B : FixedGaussianMaterial site)
    (F : M → Y) (reg : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (σ : ℝ) (u v x : X) (hx : x ∈ B.chart.target)
    (dG : DifferentiableAt ℝ (F ∘ (B.chart.symm : X → M)) x) :
    B.spatialSite.sourceProjection F σ u v x =
      σ⁻¹ * primaryMetricVariation (F ∘ (B.chart.symm : X → M)) B.nativeReal u v x := by
  let G := F ∘ (B.chart.symm : X → M)
  have G' (w : X) : fderiv ℝ G x w = weightChartVelocity B.chart F x w :=
    fderiv_chart_repr_apply F B.chart B.spatialSite.maximal hx
      (reg.contMDiffAt.mdifferentiableAt (by simp)) w
  have H' (w : X) : fderiv ℝ B.nativeReal x w =
      weightChartVelocity B.chart B.spatialSite.realPosition x w := by
    have g := (B.real_spec.2.2 x hx).fderiv_eq (𝕜:=ℝ)
    rw [←g]
    exact fderiv_chart_repr_apply (B.onManifold B.nativeReal) B.chart B.spatialSite.maximal hx
      (B.real_spec.1.contMDiffAt.mdifferentiableAt (by simp)) w
  have h : primaryMetricVariation G B.nativeReal u v x =
      inner ℝ (fderiv ℝ G x u) (fderiv ℝ B.nativeReal x v)+
        inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ G x v) :=
    (increments_inducedMetric_hasDerivAt G B.nativeReal x u v dG
      (B.native_regular.1.differentiable (by simp) x)).deriv
  rw [G' u,G' v,H' u,H' v] at h
  rw [←B.spatialSite.sourceProjection_eqOn F σ u v hx]
  exact congrArg (fun b : ℝ => σ⁻¹ * b) h.symm

def freshRadial_pair (j : S ≃ₗ[ℝ] SymmetricSquare X) : X →L[ℝ] X →L[ℝ] S :=
  let L₁ := j.symm.toLinearMap.comp (symmetricSquareQuotient X)
  let mark := TensorProduct.mk ℝ X X
  let b : X →ₗ[ℝ] X →L[ℝ] S :=
    { toFun := fun x => (L₁.comp (mark x)).toContinuousLinearMap
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        change L₁ (mark (x+y) z) = L₁ (mark x z) + L₁ (mark y z)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro a x
        apply ContinuousLinearMap.ext
        intro z
        change L₁ (mark (a • x) z) = a • L₁ (mark x z)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  b.toContinuousLinearMap

/-- A common price for every direction and every slot. In particular
the positive power 1/10 can buy the constant after the width loss. -/
theorem freshRadial_projection_paid (B : FixedGaussianMaterial site)
    (reg : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.reference)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {x : X} (hx : x ∈ B.body) (J : ℕ) (v : Pos) (u w : X)
    (U : Set X) (op : IsOpen U) (hit : x ∈ U)
    (diff : ∀ y ∈ U, DifferentiableAt ℝ (site.reference ∘ (B.chart.symm : X → M)) y)
    {gain price rate error : ℝ} (gp : 1 ≤ gain) (pp : 0 ≤ price) (rp : 0 ≤ rate)
    (cap : |site.σ⁻¹| * price*‖freshRadial_pair j‖*site.amplitude^(1/10:ℝ) ≤ error)
    (width : (B.width:ℝ) ≤ 1)
    (paid : ForcingJet J v U {x} (gain • primaryMetricVariation
      (site.reference ∘ (B.chart.symm : X → M)) B.nativeReal u w)
        (price*‖j.symm (symmetricSquareProduct X u w)‖*(B.width:ℝ)^3*
          site.amplitude^(21/10:ℝ)*Real.exp (-rate*‖siteOffset B.width x B.center‖^2))) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ForcingJet J v O {x} (B.spatialSite.sourceProjection site.reference site.σ u w)
        ((site.amplitude^(2:ℝ))*(error*‖u‖*‖w‖)) := by
  let O := U ∩ B.chart.target
  have oo : IsOpen O := op.inter B.chart.open_target
  have oh : x ∈ O := ⟨hit,B.target hx⟩
  have small := singleton_subset_iff.mpr oh
  have gp' : 0 < gain := zero_lt_one.trans_le gp
  have jet := ForcingJet.scale op (singleton_subset_iff.mpr hit) (site.σ⁻¹/gain) paid
  have frac : |site.σ⁻¹/gain| ≤ |site.σ⁻¹| := by
    rw [abs_div,abs_of_pos gp']
    exact div_le_self (abs_nonneg _) gp
  have grad : ‖j.symm (symmetricSquareProduct X u w)‖ ≤ ‖freshRadial_pair j‖*‖u‖*‖w‖ :=
    ((freshRadial_pair j u).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((freshRadial_pair j).le_opNorm u) (norm_nonneg _))
  have tail : Real.exp (-rate*‖siteOffset B.width x B.center‖^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rp) (sq_nonneg _))
  have dp : 0 < (B.width:ℝ) := B.width.property
  have ap : 0 < site.amplitude := site.positive
  have pwr : site.amplitude^(21/10:ℝ) =
      site.amplitude^(2:ℝ)*site.amplitude^(1/10:ℝ) := by
    rw [←Real.rpow_add ap]
    norm_num
  have norm : |site.σ⁻¹/gain| * (price*‖j.symm (symmetricSquareProduct X u w)‖*
      (B.width:ℝ)^3*site.amplitude^(21/10:ℝ)*Real.exp (-rate*‖siteOffset B.width x B.center‖^2)) ≤
      (site.amplitude^(2:ℝ))*(error*‖u‖*‖w‖) := by
    calc
      _ ≤ |site.σ⁻¹| * (price*(‖freshRadial_pair j‖*‖u‖*‖w‖)*1*
          site.amplitude^(21/10:ℝ)*1) := by
            have third : (B.width:ℝ)^3 ≤ 1 := pow_le_one₀ dp.le width
            gcongr
      _ = (site.amplitude^(2:ℝ))*((|site.σ⁻¹| * price*‖freshRadial_pair j‖*
          site.amplitude^(1/10:ℝ))*‖u‖*‖w‖) := by rw [pwr]; ring
      _ ≤ _ := by gcongr
  have lifted := jet.increase norm
  refine ⟨O,oo,oh,?_⟩
  have localJet : ForcingJet J v O {x} ((site.σ⁻¹/gain) •
      (gain • primaryMetricVariation (site.reference ∘ (B.chart.symm : X → M)) B.nativeReal u w))
      (site.amplitude^(2:ℝ)*(error*‖u‖*‖w‖)) :=
    ⟨lifted.smooth.mono inter_subset_left,lifted.budget.1.mono inter_subset_left,lifted.budget.2⟩
  refine ForcingJet.congr oo small localJet ?_
  intro y hy
  rw [freshRadial_forward_projection B site.reference reg site.σ u w y hy.2 (diff y hy.1),
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc,div_mul_cancel₀ _ gp'.ne']

/-- The full support, two native prices, and physical projection charge
for one actual packet. All slot indices remain explicit. -/
def freshRadial_forward_readings
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F : M → Y) (chart : OpenPartialHomeomorph M X)
    (G : X → Y) (B packet : FixedGaussianMaterial site)
    (z o : X) (r a ρ w gain rate price decay : ℝ) (bound : ℝ≥0) (d : Pos)
    (J profileOrder : ℕ) : Prop :=
  packet.body ⊆ B.body ∩ closedBall z ((d:ℝ)*(2/ρ)) ∧ (d:ℝ)*(2/ρ) ≤ w ∧
  (∀ y : X,
    ForcingJet profileOrder ⟨1,one_pos⟩ univ {y} (fun u => GaussianPrimary.envelope u • packet.realShape u)
      ((bound:ℝ)*Real.exp (-decay*‖y‖^2)) ∧
    ForcingJet profileOrder ⟨1,one_pos⟩ univ {y} (fun u => GaussianPrimary.envelope u • packet.imagShape u)
      ((bound:ℝ)*Real.exp (-decay*‖y‖^2))) ∧
  (∀ x : X, x ∈ closedBall o (r/2) → ∀ v : Pos, (v:ℝ) ≤ (d:ℝ)^2 →
  ∀ (im : Bool) (u f : X),
    let V := if im then packet.nativeImag else packet.nativeReal
    ForcingJet J v (ball o r) {x} (gain • primaryMetricVariation G V u f)
      (price * ‖j.symm (symmetricSquareProduct X u f)‖ * (d:ℝ)^3 *
        a^(21/10:ℝ) * Real.exp (-rate*‖siteOffset d x z‖^2))) ∧
  (site.reference = F → B.chart = chart → site.δ ≤ (d:ℝ)^2 →
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.reference →
    ∀ error : ℝ, |site.σ⁻¹| * price*‖freshRadial_pair j‖*a^(1/10:ℝ) ≤ error →
    ∀ x : X, x ∈ packet.body → ∀ u f : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ForcingJet J ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
        (packet.spatialSite.sourceProjection site.reference site.σ u f)
        (a^(2:ℝ)*(error*‖u‖*‖f‖)))

/-- A fixed finite order of actual transport, on the entire compact
nonresonant parameter tube. All choices here precede the positive width
and the draw. The constants are still local to the fixed material;
no uniform pre-installation claim is made. -/
theorem freshRadial_forward_live
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {N : NormalMeanChart S k F chart σ} {o : CriticalEmbedding.E n}
    {c : KernelAtlasChart N.row (N.row o).ker o}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : OrdinaryRecursionMaterial N c Z}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {basis : Module.Basis κ ℝ (N.row o).ker}
    {τ : Type*} [Fintype τ] [DecidableEq τ]
    {probe : Matrix τ κ ℂ} {cols : Matrix (Fin n) τ ℂ}
    (W : T.ImageWindow basis probe cols)
    (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ M₀ + n)
    (α : ℝ) (nz : σ ≠ 0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ M₀) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) x))
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) (supp : tsupport χ ⊆ closedBall (0:X) 2)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters) :
    let G : X → Y := F ∘ (chart.symm : X → M)
    let str : X → M₀ →L[ℝ] M₀ := fun _ : X => ContinuousLinearMap.id ℝ M₀
    ∃ r > (0:ℝ), ball o r ⊆ c.domain ∧
    ∀ stage : ℕ, ∀ (par : PhysicalFeedbackParameters n stage) (J order profileOrder : ℕ),
      let b := blockExponent stage
      let s : ℕ := 14*(nativeGridFeedbackDepth n stage - 520 + 1)
      ∀ (U : Set Z), U ⊆ K → IsCompact U →
      (∀ p ∈ U, T.Divisors basis s p) →
      ∃ fee ≥ (0:ℝ), T.BufferCoefficientPrice basis probe cols s order U fee ∧
      ∃ rate > (0:ℝ), ∃ price > (0:ℝ), ∃ decay > (0:ℝ), ∃ bound : ℝ≥0,
      ∀ q : Z, ∀ hq : q ∈ U, ∀ hd : q ∈ T.domain,
      let vs := T.history basis probe cols s q hd
      ∀ {cell : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (B : FixedGaussianMaterial cell),
      let a := cell.amplitude
      let z := B.center
      let rad := a^par.β
      let ρ := 2*Real.sqrt rad
      let gain := (a^b)^(-3:ℝ) * a^(-(b/32))
      let d := B.width
      let w := Real.sqrt (a^b)
      T.center q = z → z ∈ closedBall o (r/4) → rad ≤ 1/36 → w ≤ r/4 →
      B.cutoff = (fun y => χ (rad • y)) → (d:ℝ) = Real.sqrt (a^(b+2*fourthExitSlope stage)) →
      ∃ R : PositiveForwardMaterial cell B.source N.stress σ G N.frame str
          (T.hessian q) (T.sample q hd).2.2.1 (T.sample q hd).2.2.2.2.1 (T.frequency q) vs
          χ (freshRadial_outer χ) (3*ρ) z d,
        freshRadial_forward_readings N.stress F chart G B R.placed z o r a ρ w gain rate price
          decay bound d J profileOrder := by
  intro G str
  have dp := ki.trans W.inside
  obtain ⟨r,hr,win,book⟩ := exists_uniform_graph_metric_price N c sub basis α nz phys imm
    T.domain K dp ck T.hessian T.frequency T.hessian_smooth T.frequency_smooth.continuousOn
    (fun q h => (T.sample q h).2.2.1) (fun q h => (T.sample q h).2.2.2.2.1) χ cχ sχ oneχ
  let disk := closedBall o (r/2)
  have compact : IsCompact disk := isCompact_closedBall _ _
  have inside : disk ⊆ ball o r := closedBall_subset_ball (half_lt_self hr)
  have safe : disk ⊆ N.domain := inside.trans (win.trans sub)
  refine ⟨r,hr,win,?_⟩
  intro stage par J order profileOrder b s U uk cu avoid
  obtain ⟨A,hA,fee,hFee,coeff,rows⟩ := ImageWindow.exists_history_observer_price T basis W
    sub balance (fun x hx => (phys.regular x hx).contDiffWithinAt) imm s J order U cu
    (uk.trans ki) avoid
  obtain ⟨l,bill,hb,tariff⟩ := freshRadial_fourteenth_pressure par
  obtain ⟨rate,hrate,price,hprice,paid⟩ := book disk disk inside inside compact compact J s l A hA
  obtain ⟨decay,hdc,bound,cost⟩ := FreshRadialWindow.outer_price (L:=L) W sub balance
    phys imm χ cχ sχ U cu (uk.trans ki) avoid disk compact safe profileOrder
  refine ⟨fee,hFee,coeff,rate,hrate,price*bill,mul_pos hprice hb,decay,hdc,bound,?_⟩
  intro q hq hd vs cell B a z rad ρ gain d w center hz thin space cut dim
  have ap : 0 < a := cell.positive
  have small : a ≤ 1 := cell.small
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have rp : 0 < rad := Real.rpow_pos_of_pos ap _
  have tight := freshRadialCenter_fourth_scale par ap small (thin.trans (by norm_num))
  have gap : 2*rad < ρ := tight.1
  have dw : (d:ℝ) ≤ w := by
    rw [dim]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge ap small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)))
  have w1 : w ≤ 1 := (Real.sqrt_le_sqrt (Real.rpow_le_one ap.le small
    (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  have narrow : (d:ℝ)*(2/ρ) ≤ w := by
    have h : ((d:ℝ)*(2/ρ)/w)^2 ≤ (d:ℝ)/w := by rw [dim]; exact tight.2.2
    apply (div_le_one wp).mp
    have hi := h.trans ((div_le_one wp).mpr dw)
    nlinarith only [hi]
  have diskPart : closedBall z ((d:ℝ)*(2/ρ)) ⊆ disk := by
    intro x hx
    exact mem_closedBall.mpr ((dist_triangle x z o).trans
      (by linarith only [mem_closedBall.mp hx,mem_closedBall.mp hz,narrow,space]))
  have zIn : z ∈ disk := closedBall_subset_closedBall (by linarith only [hr] : r/4 ≤ r/2) hz
  obtain ⟨R,subR⟩ := freshRadial_forward_material B N.stress σ α nz G N.frame str N.domain
    N.openDomain phys imm N.frameSmooth contDiffOn_const (fun y hy v => N.normal y hy v)
    χ sχ oneχ supp rp gap cut (T.hessian q) (T.sample q hd).2.2.1
    (T.sample q hd).2.2.2.2.1 (T.frequency q) vs (inter_subset_right.trans (diskPart.trans safe))
  obtain ⟨cutBound,scaled⟩ := tariff ap small thin
  refine ⟨R,?_⟩
  unfold freshRadial_forward_readings
  refine ⟨subR,narrow,?_,?_⟩
  · let carry := fun (im : Bool) (x : X) => reconstructedPosition N.stress σ G
      (physicalCutChannel χ (T.hessian q) (T.sample q hd).2.2.1 (T.sample q hd).2.2.2.2.1
        (T.frequency q) x d (3*ρ) vs im) N.frame str
    exact cost q hq d (dw.trans w1) (3*ρ) cutBound R.placed (R.center.trans center.symm)
      R.width R.frequency (R.realField.trans (congrArg (carry false) center.symm))
      (R.imagField.trans (congrArg (carry true) center.symm)) (subR.trans (inter_subset_right.trans diskPart))
  have direct : ∀ x ∈ disk, ∀ v : Pos, (v:ℝ) ≤ (d:ℝ)^2 →
      ∀ (im : Bool) (u f : X),
        let V := if im then R.placed.nativeImag else R.placed.nativeReal
        ForcingJet J v (ball o r) {x} (gain • primaryMetricVariation G V u f)
          (price*bill*‖N.stress.symm (symmetricSquareProduct X u f)‖ * (d:ℝ)^3 *
            a^(21/10:ℝ) * Real.exp (-rate*‖siteOffset d x z‖^2)) := by
    intro x hx v fast im u f V
    let coarse : Pos := ⟨w,wp⟩
    have row := rows q hq hd
    have cleared := row.2.1
    unfold OrdinaryRecursionMaterial.operator OrdinaryRecursionMaterial.arrays at cleared
    rw [center] at cleared
    have full := paid q (uk hq) z zIn x hx v d coarse w1 dw fast (3*ρ) cutBound vs
      (fun _ => ⟨fun t ht => (convex_closedBall o (r/2)).add_smul_sub_mem zIn hx ht,
        row.1,cleared,row.2.2.1 w ⟨wp.le,w1⟩ _⟩) im u f
    have same : V = reconstructedPosition N.stress σ G
        (physicalCutChannel χ (T.hessian q) (T.sample q hd).2.2.1 (T.sample q hd).2.2.2.2.1
          (T.frequency q) z d (3*ρ) vs im) N.frame str := by
      cases im
      · exact R.realField
      · exact R.imagField
    rw [same]
    have scaledJet := ForcingJet.scale isOpen_ball (singleton_subset_iff.mpr (inside hx)) gain full
    have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ap _) _)
      (Real.rpow_pos_of_pos ap _)
    rw [abs_of_pos gp] at scaledJet
    apply scaledJet.increase
    have spend : gain*((d:ℝ)^3*(((d:ℝ)/w)^s+(3*ρ)^(l+1))) ≤
        bill*(d:ℝ)^3*a^(21/10:ℝ) := by rw [dim]; exact scaled
    let vector := ‖N.stress.symm (symmetricSquareProduct X u f)‖
    let tail := Real.exp (-rate*‖siteOffset d x z‖^2)
    have test := mul_le_mul_of_nonneg_right spend
      (show 0 ≤ price*vector*tail from mul_nonneg (mul_nonneg hprice.le (norm_nonneg _))
        (Real.exp_pos _).le)
    dsimp only [vector,tail] at test
    try dsimp only [coarse]
    convert test using 1 <;> ring
  refine ⟨direct,?_⟩
  intro ref same spacing reg error cap x hx u f
  have x₀ := diskPart (subR hx).2
  have chartEq : R.placed.chart = chart := (congrArg cell.chart R.source).trans same
  have step : 1 ≤ gain := by
    have big : 0 < a^b := Real.rpow_pos_of_pos ap _
    have le : a^b ≤ 1 := Real.rpow_le_one ap.le small (blockExponent_pos stage).le
    exact one_le_mul_of_one_le_of_one_le
      ((Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge big le (by norm_num)))
      ((Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge ap small
        (neg_nonpos.mpr (div_nonneg (blockExponent_pos stage).le (by norm_num)))))
  refine freshRadial_projection_paid R.placed reg N.stress hx J
    ⟨cell.δ,Real.rpow_pos_of_pos cell.positive _⟩ u f (ball o r) isOpen_ball (inside x₀)
    ?_ step (mul_pos hprice hb).le hrate.le cap ?_ ?_
  · intro y hy
    rw [ref,chartEq]
    exact (phys.regular y (sub (win hy))).differentiableAt (by simp)
  · rw [R.width]
    exact dw.trans w1
  · rw [R.width,R.center,ref,chartEq]
    exact direct x x₀ _ spacing false u f

#print axioms freshRadial_forward_material
#print axioms freshRadial_fourteenth_pressure
#print axioms freshRadial_forward_live
#print axioms freshRadial_projection_paid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
