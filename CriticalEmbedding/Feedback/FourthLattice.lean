import CriticalEmbedding.Feedback.SecondaryAmplitudes

noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
open MeasureTheory MeasureTheory.Measure Endpoint NativeStress NewBatch01 NewBatch06 NewBatch09
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open SliceCoordinates DirectedMasterFunding Endpoint.InvoicePrimitives CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Endpoint GaussianPrimary CriticalEmbedding.SignedPencils.P04 Correction.IntegerCarriers
open scoped MeasureTheory
/-- Take the first letter among the fastest wavelengths. Only the second
letter pays a loss, twice, by the mixed bivariate coefficient. -/
theorem registered_radial_determinant_price_fast {I V S:Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u v shift:StrongDual ℝ V) (c₁ c₂:ℝ)
    {h η ρ a r κ gain:ℝ} (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain) (first:1≤|c₁|) (second:ρ≤|c₂|) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v| →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law:Measure ℝ:=volume.restrict nativeRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law.prod law) {z:ℝ×ℝ | |p (shift+(α z.1*c₁) • u+(α z.2*c₂) • v)| ≤ gain*ρ^2*h^η} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p hessian α law C
  let mat:=nativeRegisteredPencilMatrix j β rows
  let Q:=nativeRadialDetPolynomial (c₁ • mat u) (c₂ • mat v) (mat shift)
  have nz:c₁≠0:=abs_pos.mp (one_pos.trans_le first)
  obtain ⟨degree,read,top⟩:=nativeRegisteredPencilMatrix_two_radii j β rows two u v shift c₁ c₂ nz
  have coeff:κ*ρ^2*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin 1→ℝ)).coeff 2).coeff (n-2)| := by
    rw [top (0:Fin 1→ℝ),abs_mul,abs_mul,abs_div,abs_pow,abs_pow]
    rw [show |(2:ℝ)| = 2 by norm_num]
    have products:ρ^2≤|c₁| ^ (n-2)*|c₂| ^ 2:=by
      calc
        _ ≤ |c₂| ^ 2 := pow_le_pow_left₀ scale.le second _
        _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ first)
    have lower:κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v| / 2:=by linarith only [hessian]
    calc
      _ = ρ^2*(κ*h^(η/2)) := by ring
      _ ≤ _ := mul_le_mul products lower (mul_nonneg floor.le (Real.rpow_nonneg hp.le _))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have dim : 0 < n := by dsimp only [n]; omega
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast dim.ne'
  let root := (ρ^2)^((n:ℝ)⁻¹)
  have rootPos : 0 < root := Real.rpow_pos_of_pos (pow_pos scale _) _
  have rootPow : root^n = ρ^2 := by
    dsimp only [root]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg ρ), inv_mul_cancel₀ hn, Real.rpow_one]
  have test:=genuine_radial_pair_remez (n:=n) (i:=n-2) (j:=2) Q degree
    (by omega) dim hp rootPos positive small floor nonneg
    (by rw [rootPow]; exact coeff) (fun _:Fin 1=>1)
  have eval (x y:ℝ):MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _:Fin 1=>1))) Q=
      p (shift+(x*c₁) • u+(y*c₂) • v):=by
    convert read x y using 2
    funext a
    fin_cases a <;> rfl
  simpa only [eval,rootPow] using test

theorem registered_mixed_angular_radial_bound_fast {X Y I V S:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u:X→StrongDual ℝ V) (v:Y→StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:1≤|c₁|) (second:ρ≤|c₂|) (angularPrice:ℝ≥0∞) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)| < 2*κ*h^(η/2)}
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let radial:Measure ℝ:=volume.restrict nativeRadialInterval
    let event:Set ((X×Y)×(ℝ×ℝ)):= {z | |p (shift + (α z.2.1*c₁) • u z.1.1 +
        (α z.2.2*c₂) • v z.1.2)| ≤ gain*ρ^2*h^η}
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    MeasurableSet weak→MeasurableSet event→(∀ᵐ x ∂μ,ν (Prod.mk x ⁻¹' weak)≤angularPrice) →
    ((μ.prod ν).prod (radial.prod radial)) event ≤ μ univ*angularPrice+
      ((μ univ)*(ν univ))*ENNReal.ofReal
        (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p weak α radial event C weakMeas eventMeas irregular
  letI : IsProbabilityMeasure radial:=⟨by
    change volume.restrict nativeRadialInterval univ=1
    rw [Measure.restrict_apply_univ,nativeRadialInterval_mass]⟩
  let spectral:=ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ))))
  let firstEvent:=weak ×ˢ (univ:Set (ℝ×ℝ))
  let secondEvent:=event∩(Prod.fst ⁻¹' weak)ᶜ
  have cover:event⊆firstEvent∪secondEvent:=by
    intro z hz
    by_cases thin:z.1∈weak
    · exact Or.inl ⟨thin,Set.mem_univ _⟩
    · exact Or.inr ⟨hz,thin⟩
  have one:((μ.prod ν).prod (radial.prod radial)) firstEvent ≤ μ univ*angularPrice:=by
    dsimp only [firstEvent]
    rw [Measure.prod_prod,measure_univ,mul_one,Measure.prod_apply weakMeas]
    calc
      _ ≤ ∫⁻ _x,angularPrice ∂μ := lintegral_mono_ae irregular
      _ = _ := by simp [mul_comm]
  have twoPrice:((μ.prod ν).prod (radial.prod radial)) secondEvent ≤ ((μ univ)*(ν univ))*spectral:=by
    rw [Measure.prod_apply (eventMeas.inter (measurable_fst weakMeas).compl)]
    calc
      _ ≤ ∫⁻ _z,spectral ∂(μ.prod ν) := by
        apply lintegral_mono
        intro z
        by_cases thin:z∈weak
        · have none:Prod.mk z ⁻¹' secondEvent=∅:=by
            apply Set.eq_empty_iff_forall_notMem.mpr
            exact fun _ hz=>hz.2 thin
          simp only [none,measure_empty,zero_le]
        · have hessian:2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|:=le_of_not_gt thin
          have sub:Prod.mk z ⁻¹' secondEvent⊆Prod.mk z ⁻¹' event:=fun _ hz=>hz.1
          exact (measure_mono sub).trans
            (registered_radial_determinant_price_fast j β rows two (u z.1) (v z.2) shift c₁ c₂ hp
              scale positive small floor nonneg first second hessian)
      _ = _ := by simp [Measure.prod_apply, mul_comm]
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add one twoPrice))

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
private theorem native_hessian_quadratic_scale_fast {V W:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Q:QuadraticForm ℝ V) (chart:(ℝ×W)→ₗ[ℝ]V) (s:ℝ) :
    homogeneousCoefficientNorm ((s • Q).comp chart)=|s| * homogeneousCoefficientNorm (Q.comp chart) := by
  let B:=(homogeneousCoordinateEquiv W).symm.toLinearEquiv.toLinearMap
  have q : ((s • Q).comp chart).comp B=s • ((Q.comp chart).comp B) := by
    ext z
    rfl
  change ‖quadraticCoefficientFunctional (((s • Q).comp chart).comp B)‖=
    |s| * ‖quadraticCoefficientFunctional ((Q.comp chart).comp B)‖
  rw [q]
  change ‖quadraticCoefficientLinearMap _ (s • _)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs] <;> rfl

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The registered determinant pays for both true augmented sheets. The
directional estimate uses the second sheet's original quadratic sublevel
law. Interference and the signs of the two labels stay arbitrary. -/
theorem native_registered_mixed_sheet_price_fast {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k l:ℕ} (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l)) (kc:IsCompact K) (lc:IsCompact L₁)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 k→StrongDual ℝ V) (v:NativeMarkSource 96 l→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:1≤|c₁|) (second:ρ≤|c₂|) {C ε:ℝ} {order:ℕ} (tested:h^(η/2)<ε)
    (quadratics:∀Q:QuadraticForm ℝ (StrongDual ℝ V),homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ,0<t→t<ε→ν {y∈L₁ | |Q (v y)| ≤ t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) :
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j basis rows ξ).det
    (∀x∈K,2*κ≤homogeneousCoefficientNorm
      (((fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂.toQuadraticMap).comp chart.toLinearMap)) →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₁) (nativeRadialLaw ν)
    let C₁:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant
      (Fintype.card I) (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₁ |
      let x:=nativeRadialSourceSplit k z.1.val
      let y:=nativeRadialSourceSplit l z.2.val
      |p (shift+(α x.2*c₁) • u x.1+(α y.2*c₂) • v y.1)| ≤ gain*ρ^2*h^η} ≤
      μ K*(ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*
          ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹)))+
      (μ K*ν L₁)*ENNReal.ofReal (a⁻¹^2*(C₁*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*
        h^(η/(4*(Fintype.card I:ℝ)))) := by
  classical
  intro p normed α law₁ law₂ C₁
  let X:=NativeMarkSource 96 k
  let Y:=NativeMarkSource 96 l
  let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|<2*κ*h^(η/2)}
  let event:Set ((X×Y)×(ℝ×ℝ)):={z | |p (shift+(α z.2.1*c₁) • u z.1.1+
      (α z.2.2*c₂) • v z.1.2)| ≤ gain*ρ^2*h^η}
  let angularFee:=ENNReal.ofReal ((a^finrank ℝ Y)⁻¹)*ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹))
  have sm:ContDiff ℝ ∞ p:=by
    dsimp [p,nativeRegisteredPencilMatrix,Matrix.det_apply']
    simp only [coordinatePencilOperator_apply,mixedStressCovector,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    fun_prop
  have hes:Continuous (fderiv ℝ (fderiv ℝ p)):=
    ((sm.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  have weakMeas:MeasurableSet weak:=by
    apply measurableSet_lt _ measurable_const
    let Cov₁:=StrongDual ℝ V
    have read:Continuous (fun z:((Cov₁→L[ℝ]Cov₁→L[ℝ]ℝ)×Cov₁)=>(z.1 z.2) z.2):=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    exact (read.measurable.comp ((hes.measurable.comp (hu.comp measurable_fst)).prodMk
      (hv.comp measurable_snd))).abs
  have eventMeas:MeasurableSet event:=by
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply sm.continuous.measurable.comp
    dsimp [α]
    fun_prop
  have conditioned:∀ᵐ x ∂μ.restrict K,ν.restrict L₁ (Prod.mk x ⁻¹' weak)≤angularFee:=by
    filter_upwards [ae_restrict_mem kc.measurableSet] with x hx
    let Q:QuadraticForm ℝ (StrongDual ℝ V):=(fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂.toQuadraticMap
    let normQ:=homogeneousCoefficientNorm (Q.comp chart.toLinearMap)
    have above:2*κ≤normQ:=normed x hx
    have normPos:0<normQ:=(mul_pos (by norm_num) floor).trans_le above
    have normalized:homogeneousCoefficientNorm ((normQ⁻¹ • Q).comp chart.toLinearMap)=1:=by
      rw [native_hessian_quadratic_scale_fast,abs_of_pos (inv_pos.mpr normPos)]
      exact inv_mul_cancel₀ normPos.ne'
    have smallEvent: (Prod.mk x ⁻¹' weak)∩L₁ ⊆ {y∈L₁ | |(normQ⁻¹ • Q) (v y)| ≤ h^(η/2)}:=by
      rintro y ⟨inside,hL⟩
      refine ⟨hL,?_⟩
      have vsmall:|Q (v y)|<2*κ*h^(η/2):=inside
      change |normQ⁻¹*Q (v y)| ≤ _
      rw [abs_mul,abs_of_pos (inv_pos.mpr normPos),←div_eq_inv_mul]
      exact (div_le_iff₀ normPos).mpr
        (by nlinarith only [vsmall.le,mul_le_mul_of_nonneg_right above (Real.rpow_nonneg hp.le (η/2))])
    rw [Measure.restrict_apply ((measurable_const.prodMk measurable_id) weakMeas)]
    exact (measure_mono smallEvent).trans (quadratics _ normalized _ (Real.rpow_pos_of_pos hp _) tested)
  letI : IsFiniteMeasure (μ.restrict K):=⟨by rw [Measure.restrict_apply_univ];exact kc.measure_lt_top⟩
  letI : IsFiniteMeasure (ν.restrict L₁):=⟨by rw [Measure.restrict_apply_univ];exact lc.measure_lt_top⟩
  let radial:Measure ℝ:=volume.restrict nativeRadialInterval
  have total:=registered_mixed_angular_radial_bound_fast (μ.restrict K) (ν.restrict L₁)
    j basis rows two u v shift c₁ c₂ hp scale positive small floor nonneg first second angularFee
    weakMeas eventMeas conditioned
  let read:=fun z:nativeRadialBody K×nativeRadialBody L₁=>
    let x:=nativeRadialSourceSplit k z.1.val
    let y:=nativeRadialSourceSplit l z.2.val
    ((x.1,y.1),(x.2,y.2))
  have pres:=native_radial_pair_read μ ν K L₁ kc lc
  change (law₁.prod law₂) (read ⁻¹' event)≤_
  rw [←Measure.map_apply pres.measurable eventMeas,pres.map_eq]
  simpa only [Measure.restrict_apply_univ] using total

#print axioms registered_radial_determinant_price_fast
#print axioms registered_mixed_angular_radial_bound_fast
#print axioms native_registered_mixed_sheet_price_fast

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
open Set Function Filter Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence

/-- Choose the first letter among the genuinely fastest surviving modes.
This allows the third, independent wavelength along with the two old ones. -/
theorem fourth_site_fastest_pair {Key : Type*} [DecidableEq Key]
    (word : Key →₀ ℤ) (wave : Key → ℝ) {h e γ : ℝ}
    (hp : 0 < h) (multiple : 1 < word.support.card)
    (band : ∀ a ∈ word.support, h^(e + 2*γ) ≤ wave a ∧ wave a ≤ h^e)
    (mass : (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4) :
    ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
      let coeff := fun i ↦ (word i : ℝ) * (wave a / wave i)
      1 ≤ |coeff a| ∧ ∀ i ∈ word.support,
        wave a ≤ wave i ∧ h^(2*γ) ≤ |coeff i| ∧ |coeff i| ≤ 4 := by
  classical
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp multiple
  obtain ⟨a,ha,first⟩ := Finset.exists_min_image word.support wave ⟨u,hu⟩
  have second : ∃ b ∈ word.support, a ≠ b := by
    by_cases eq : a = u
    · exact ⟨v,hv,by rw [eq]; exact ne⟩
    · exact ⟨u,hu,eq⟩
  obtain ⟨b,hb,ab⟩ := second
  have lower (i) (hi : i ∈ word.support) : 1 ≤ |(word i : ℝ)| := by
    have nz := Finsupp.mem_support_iff.mp hi
    rcases lt_or_gt_of_ne nz with neg | pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1 ≤ -(word i) by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1 ≤ word i by omega)
  have pos (i) (hi : i ∈ word.support) : 0 < wave i :=
    (Real.rpow_pos_of_pos hp _).trans_le (band i hi).1
  refine ⟨a,ha,b,hb,ab,?_⟩
  intro coeff
  refine ⟨by simpa only [coeff,div_self (pos a ha).ne',mul_one] using lower a ha,?_⟩
  intro i hi
  have ratio : h^(2*γ) ≤ wave a / wave i := by
    apply (le_div_iff₀ (pos i hi)).mpr
    calc
      _ ≤ h^(2*γ) * h^e := mul_le_mul_of_nonneg_left (band i hi).2 (Real.rpow_nonneg hp.le _)
      _ = h^(e+2*γ) := by rw [mul_comm,Real.rpow_add hp]
      _ ≤ _ := (band a ha).1
  have upper : |(word i:ℝ)| ≤ 4 := (Finset.single_le_sum (f:=fun j ↦ |(word j:ℝ)|)
    (fun _ _ ↦ abs_nonneg _) hi).trans mass
  have nonneg := (Real.rpow_nonneg hp.le _).trans ratio
  simp only [coeff,abs_mul,abs_of_nonneg nonneg]
  exact ⟨first i hi,ratio.trans (le_mul_of_one_le_left nonneg (lower i hi)),
    (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (pos i hi)).2 (first i hi))).trans upper⟩

/-- The new determinant floor is still within the smoothing reserve.
The angular contraction and sublevel exponent are the original ones. -/
theorem fourth_site_determinant_budget (n r : ℕ) (K : ℝ) (hk : 0 ≤ K)
    {h : ℝ} (hp : 0 < h) :
    let P := physicalSamplingParameters n r K hk
    let «D» := P.η + 4 * fourthExitSlope r
    (h^(2*fourthExitSlope r))^2 * h^P.η = h^«D» ∧ «D» ≤ physicalFeedbackMargin r / 4 := by
  intro P «D»
  constructor
  · rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    dsimp only [«D»]
    congr 1
    push_cast
    ring
  · have fee : P.η ≤ blockExponent r / 8192 := (feedbackSamplingEta_spec n r hk).2.1
    dsimp only [«D»,fourthExitSlope,physicalFeedbackMargin]
    linarith only [fee,blockExponent_pos r]

#print axioms fourth_site_fastest_pair
#print axioms fourth_site_determinant_budget
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

/-- A uniform price for moving a reference point.  Only the second factor
of the two-radius test is allowed to be small. -/
theorem fourth_cluster_transfer_entry {n stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (etaSmall : par.η ≤ blockExponent stage / 8192)
    (span markFee tolerance ε₀:ℝ) (spanNN:0≤span) (feeNN:0≤markFee)
    (target:0<tolerance) (testWindow:0<ε₀):
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=span*h^(e/2-par.β)
      let ρ:=h^(2*fourthExitSlope stage)
      h^(par.η/2)<ε₀ ∧
      ∀ b:ℝ,0≤b→b≤diam→markFee*(b/w)≤tolerance*ρ^2*h^par.η := by
  let e:=blockExponent stage
  let cost:=128*markFee*span/33
  let gap:=e/640-par.β-(4*fourthExitSlope stage+par.η)
  have gp:0<gap:=by
    dsimp only [gap,e,fourthExitSlope]
    linarith only [etaSmall,par.fine_width,blockExponent_pos stage]
  have cNN:0≤cost:=by dsimp only [cost];positivity
  have bound:=fixedSourceThreshold_spec cNN gp target
  have thin:=fixedSourceThreshold_spec (by norm_num:0≤(1:ℝ)) (half_pos par.eta_pos) (half_pos testWindow)
  let cap:=min (fixedSourceThreshold cost gap tolerance) (fixedSourceThreshold 1 (par.η/2) (ε₀/2))
  refine ⟨min 1 cap,lt_min one_pos (lt_min bound.1 thin.1),min_le_left _ _,?_⟩
  intro h hp under e₁ w diam ρ
  have small:=under.trans (min_le_right _ _)
  have move:=bound.2.2 h 1 hp (small.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl cost cNN le_rfl
  have sub:=thin.2.2 h 1 hp (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl 1 zero_le_one le_rfl
  simp only [one_mul,mul_one,pow_one] at move sub
  refine ⟨sub.trans_lt (half_lt_self testWindow),?_⟩
  intro b _ size
  have wp:0<w:=by dsimp only [w];positivity
  have rr:ρ^2*h^par.η=h^(4*fourthExitSlope stage+par.η):=by
    exact fourthExitSlope_pair_power hp stage par.η
  have ratio:markFee*(diam/w)=cost*h^(e/640-par.β):=by
    have pp:0<h^(e/2-e/640):=Real.rpow_pos_of_pos hp _
    have powEq:h^(e/2-par.β)=h^(e/640-par.β)*h^(e/2-e/640):=by
      rw [←Real.rpow_add hp];congr 1;ring
    change markFee*(span*h^(e/2-par.β)/(33*h^(e/2-e/640)/128))=_
    rw [powEq]
    dsimp only [cost]
    field_simp [pp.ne']
    <;> ring
  calc
    _ ≤ markFee*(diam/w):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right size wp.le) feeNN
    _ = (h^gap*cost)*(ρ^2*h^par.η):=by
      rw [ratio,rr,show e/640-par.β=gap+(4*fourthExitSlope stage+par.η) by dsimp [gap];ring,Real.rpow_add hp]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right move
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hp.le _) _) (Real.rpow_nonneg hp.le _))

/-- One entry for every band with exponent at least the coarse exponent.
The allowance covers the complete observing diameter and both cutoffs. -/
theorem fourth_lattice_reference_entry {n stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (etaSmall : par.η ≤ blockExponent stage / 8192)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance) :
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=(2*(n+1:ℝ))*Real.sqrt (h^e)
      let step:=A*diam
      let cut:=fun x:ℝ=>Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      ∀s:ℝ,0≤s→s≤1→∀x y:ℝ,(e≤x)→(e≤y)→
        ((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β)≤w ∧
        A*(step+cut x)+step+cut y≤((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β) ∧
        s*diam≤δ ∧ step≤4*w ∧ s*(step+cut x)≤δ ∧ A*(step+cut x)+step≤4*w ∧
        fee*((A*(step+cut x)+step+cut y)/w)≤tolerance*(h^(2*fourthExitSlope stage))^2*h^par.η := by
  let base:=A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)
  let span:=(A+1)*base
  have nn:0≤A:=zero_le_one.trans hA
  have mon:0≤base:=by dsimp only [base];positivity
  have spanNN:0≤span:=mul_nonneg (by linarith only [hA]) mon
  let target:=min δ (min 1 tolerance)
  have positive:0<target:=lt_min hδ (lt_min one_pos tol)
  let cost:=max 1 fee
  have costOne:1≤cost:=le_max_left _ _
  obtain ⟨entry,pos,one,paid⟩:=fourth_cluster_transfer_entry par etaSmall span cost target 1
    spanNN (zero_le_one.trans costOne) positive one_pos
  refine ⟨entry,pos,one,?_⟩
  intro h hp low e w diam step cut s hs ss x y xb yb
  let u:=h^(e/2-par.β)
  have small:=low.trans one
  have hβ:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have hu:0≤u:=Real.rpow_nonneg hp.le _
  have wp:0<w:=by dsimp only [w];positivity
  have wone:w≤1:=by
    have p:=Real.rpow_le_one hp.le small (show 0≤e/2-e/640 by dsimp only [e];linarith only [blockExponent_pos stage])
    change 33*h^(e/2-e/640)/128≤1
    linarith only [p]
  have uratio:h^(e/2)/h^par.β=u:=by dsimp only [u];rw [Real.rpow_sub hp]
  have sqrtBound (x:ℝ) (band:e≤x):Real.sqrt (h^x)≤h^(e/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    linarith only [band]
  have widen:h^(e/2)≤u:=Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [par.beta_pos])
  have dBound:diam≤(2*(n+1:ℝ))*u:=
    mul_le_mul_of_nonneg_left ((sqrtBound e le_rfl).trans widen) (by positivity)
  have cutBound (a:ℝ) (band:e≤a):cut a≤(2*Real.sqrt (n:ℝ))*u:=by
    calc
      cut a = (2*Real.sqrt (n:ℝ))*(Real.sqrt (h^a)/h^par.β) := by dsimp only [cut]; ring
      _ ≤ (2*Real.sqrt (n:ℝ))*(h^(e/2)/h^par.β) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sqrtBound a band) hβ.le) (by positivity)
      _ = _ := by rw [uratio]
  have leg (a:ℝ) (band:e≤a):step+cut a≤base*u:=by
    have bound:=add_le_add (mul_le_mul_of_nonneg_left dBound nn) (cutBound a band)
    dsimp only [step,base]
    linarith only [bound]
  have total:A*(step+cut x)+step+cut y≤span*u:=by
    have bound:=add_le_add (mul_le_mul_of_nonneg_left (leg x xb) nn) (leg y yb)
    dsimp only [span]
    linarith only [bound]
  have diamNN:0≤diam:=by dsimp only [diam];positivity
  have stepNN:0≤step:=mul_nonneg nn diamNN
  have cutNN (a:ℝ):0≤cut a:=by dsimp only [cut];positivity
  have firstNN:=add_nonneg stepNN (cutNN x)
  have bigNN:0≤span*u:=mul_nonneg spanNN hu
  have weight:(h^(2*fourthExitSlope stage))^2*h^par.η≤1:= by
    have v:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) (fourthExitSlope_spec stage).1.le)
    calc
      _ ≤ 1*1 := mul_le_mul (pow_le_one₀ (Real.rpow_nonneg hp.le _) v)
        (Real.rpow_le_one hp.le small par.eta_pos.le) (Real.rpow_nonneg hp.le _) zero_le_one
      _ = _ := one_mul _
  have shrunk:=((paid h hp low).2 (span*u) bigNN le_rfl)
  have ratio:span*u/w≤target:=by
    have unit:span*u/w≤cost*(span*u/w):=le_mul_of_one_le_left (div_nonneg bigNN wp.le) costOne
    have tar:target*(h^(2*fourthExitSlope stage))^2*h^par.η≤target:=by
      rw [mul_assoc]
      exact mul_le_of_le_one_right positive.le weight
    exact unit.trans (shrunk.trans tar)
  have cap:span*u≤target:=((div_le_iff₀ wp).mp ratio).trans (mul_le_of_le_one_right positive.le wone)
  have tδ:target≤δ:=min_le_left _ _
  have tOne:target≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have budget:span*u≤w:=(div_le_one wp).mp (ratio.trans tOne)
  have scaleMotion:s*(step+cut x)≤δ:=by
    have enlarge:step+cut x≤A*(step+cut x):=le_mul_of_one_le_left firstNN hA
    have sBound:step+cut x≤target:=by linarith only [enlarge,total,cap,stepNN,cutNN y]
    exact (mul_le_of_le_one_left firstNN ss).trans (sBound.trans tδ)
  have diamStep:diam≤step:=le_mul_of_one_le_left diamNN hA
  have smallDiagram:s*diam≤δ:=(mul_le_mul_of_nonneg_left
    (diamStep.trans (le_add_of_nonneg_right (cutNN x))) hs).trans scaleMotion
  have full:A*(step+cut x)+step≤w:=by linarith only [total,budget,cutNN y]
  refine ⟨budget,total,smallDiagram,by linarith only [full,mul_nonneg nn firstNN,wp],scaleMotion,
    by linarith only [full,wp],?_⟩
  calc
    _ ≤ cost*(span*u/w) := mul_le_mul (le_max_right 1 fee) (div_le_div_of_nonneg_right total wp.le)
      (div_nonneg (by linarith only [mul_nonneg nn firstNN,stepNN,cutNN y]) wp.le) (zero_le_one.trans costOne)
    _ ≤ target*(h^(2*fourthExitSlope stage))^2*h^par.η := shrunk
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (pow_nonneg (Real.rpow_nonneg hp.le _) _))
      (Real.rpow_nonneg hp.le _)

#print axioms fourth_cluster_transfer_entry
#print axioms fourth_lattice_reference_entry
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Topology ContDiff NNReal
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1

variable {n B : ℕ}
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- This key uses the physical center in the coarse bucket and the signed
lattice index modulo B. Neither the fine spacing nor its inverse appears
in the bound on the number of keys. -/
def fourthLatticeResidue (pos : 0 < B) (idx : Fin n → ℤ) : Fin n → Fin B :=
  fun j ↦ ⟨(idx j % (B:ℤ)).toNat,by
    have lower := Int.emod_nonneg (idx j) (show (B:ℤ) ≠ 0 by omega)
    have upper := Int.emod_lt_of_pos (idx j) (show 0 < (B:ℤ) by omega)
    omega⟩

def fourthSpatialBucket (coarse : ℝ) (z : X) : Fin n → ℤ :=
  fun j ↦ ⌊z j / coarse⌋

def fourthSpatialKey (pos : 0 < B) (coarse : ℝ) (z : X) (idx : Fin n → ℤ) :=
  (fourthLatticeResidue pos idx, fourthSpatialBucket coarse z)

private theorem fourth_same_residue {x y : ℤ} (pos : 0 < B)
    (same : (x % (B:ℤ)).toNat = (y % (B:ℤ)).toNat)
    (close : |(x:ℝ) - (y:ℝ)| < (B:ℝ)) : x = y := by
  have hp : (0:ℤ) < B := by omega
  have nonnegX := Int.emod_nonneg x hp.ne'
  have nonnegY := Int.emod_nonneg y hp.ne'
  have eq : x % (B:ℤ) = y % (B:ℤ) := by omega
  have div : (B:ℤ) ∣ x-y := by
    refine ⟨x / (B:ℤ) - y / (B:ℤ), ?_⟩
    rw [mul_sub]
    linear_combination eq - Int.emod_add_mul_ediv x (B:ℤ) + Int.emod_add_mul_ediv y (B:ℤ)
  have small : |x-y| < (B:ℤ) := by exact_mod_cast close
  obtain ⟨k,hk⟩ := div
  by_cases zero : k = 0
  · rw [zero,mul_zero] at hk
    exact sub_eq_zero.mp hk
  · have one : (1:ℤ) ≤ |k| := by
      rcases lt_or_gt_of_ne zero with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    rw [hk,abs_mul,abs_of_pos hp] at small
    exact (small.not_ge (le_mul_of_one_le_right hp.le one)).elim

/-- Two active fine sites in one chart cannot reuse a residue. This is
independent of whether their physical centers are in the same bucket. -/
theorem fourth_residue_separates (pos : 0 < B) {a b : Fin n → ℤ}
    (same : fourthLatticeResidue pos a = fourthLatticeResidue pos b)
    (center : Fin n → ℝ) {r : ℝ}
    (left : ∀ k, |center k - (a k:ℝ)| ≤ r)
    (right : ∀ k, |center k - (b k:ℝ)| ≤ r)
    (gap : 2*r < B) : a = b := by
  funext k
  apply fourth_same_residue pos (congrArg Fin.val (congrFun same k))
  obtain ⟨h₁,h₂⟩ := abs_le.mp (left k)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (right k)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Disjointness uses the two actual closed bodies, so coincident
registered draws cannot occur at different points of one active word. -/
theorem fourth_residue_separates_physical (pos : 0 < B) (step : Pos)
    {a b : Fin n → ℤ} {z : X} {R : ℝ}
    (same : fourthLatticeResidue pos (-a) = fourthLatticeResidue pos (-b))
    (left : dist (physicalLatticeSite (step:ℝ) a) z ≤ R)
    (right : dist (physicalLatticeSite (step:ℝ) b) z ≤ R)
    (gap : 2*(R/(step:ℝ)) < B) : a = b := by
  have close (i : Fin n → ℤ) (hit : dist (physicalLatticeSite (step:ℝ) i) z ≤ R) :=
    primaryGrid_coordinate_bound (0:X) z step (-i) (R:=R/(step:ℝ)) (by
      intro k
      rw [←physicalLatticeSite_original step i]
      have bound : ‖z - physicalLatticeSite (step:ℝ) i‖ ≤ R := by
        rwa [←dist_eq_norm,dist_comm]
      calc
        _ ≤ ‖z - physicalLatticeSite (step:ℝ) i‖ := PiLp.norm_apply_le _ _
        _ ≤ R := bound
        _ = (step:ℝ)*(R/(step:ℝ)) := by field_simp [step.property.ne'])
  exact neg_injective (fourth_residue_separates pos same _ (close a left) (close b right) gap)

theorem fourth_bucket_coordinate {w : ℝ} (hw : 0 < w) {x y : X}
    (same : fourthSpatialBucket w x = fourthSpatialBucket w y) (j : Fin n) :
    |x j - y j| ≤ w := by
  have hx : ((⌊x j/w⌋:ℤ):ℝ) ≤ x j/w := Int.floor_le _
  have hy : ((⌊y j/w⌋:ℤ):ℝ) ≤ y j/w := Int.floor_le _
  have left := Int.lt_floor_add_one (x j/w)
  have right := Int.lt_floor_add_one (y j/w)
  have eq : ⌊x j/w⌋ = ⌊y j/w⌋ := congrFun same j
  rw [eq] at hx left
  have u := (le_div_iff₀ hw).mp hx
  have v := (le_div_iff₀ hw).mp hy
  have s := (div_lt_iff₀ hw).mp left
  have t := (div_lt_iff₀ hw).mp right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fourth_bucket_distance {w : ℝ} (hw : 0 < w) {x y : X}
    (same : fourthSpatialBucket w x = fourthSpatialBucket w y) :
    dist x y ≤ Real.sqrt (n:ℝ) * w := by
  rw [dist_eq_norm]
  have each (k : Fin n) : ((x-y) k)^2 ≤ w^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos hw]
    exact fourth_bucket_coordinate hw same k
  have sum : ‖x-y‖^2 ≤ (n:ℝ)*w^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hw.le)).mp
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum

/-- Count distinct representative keys in a halo. The input list can
contain arbitrarily many fine sites per key. -/
theorem fourth_local_representative_count {A Room : Type*} [Fintype Room] [DecidableEq Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (idx : A → Fin n → ℤ) (center : A → X) (origin : Room → X)
    (pos : 0 < B) {w halo : ℝ} (hw : 0 < w) (hn : 0 ≤ halo)
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (hit : ∀ a ∈ S, dist (center a) (origin (room a)) ≤ halo) :
    let key := fun a ↦ (room a,sheet a,angle a,fourthSpatialKey pos w (center a) (idx a))
    ((S.image key).card:ℝ) ≤ ((rooms*sheets*angles:ℕ):ℝ) *
      ((B:ℝ) * (2*(halo/w+1)+5))^n := by
  classical
  intro key
  let T := S.image key
  have spec (u : ↥T) :
      u.val.1 ∈ kept ∧ u.val.2.1 < sheets ∧ u.val.2.2.1 < angles ∧
      ∀ j, |origin u.val.1 j / w - (u.val.2.2.2.2 j:ℝ)| ≤ halo/w+1 := by
    rcases u with ⟨u,hu⟩
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨active a h, hs a h, ha a h, ?_⟩
    intro j
    let x := center a j
    let y := origin (room a) j
    have gap : |y-x| ≤ halo := by
      have v := PiLp.norm_apply_le (origin (room a)-center a) j
      have e : ‖origin (room a)-center a‖ ≤ halo := by
        rw [←dist_eq_norm,dist_comm]
        exact hit a h
      simpa only [x,y,PiLp.sub_apply,Real.norm_eq_abs] using v.trans e
    have step : |y/w-x/w| ≤ halo/w := by
      rw [←sub_div,abs_div,abs_of_pos hw]
      exact div_le_div_of_nonneg_right gap hw.le
    change |y/w - ((⌊x/w⌋:ℤ):ℝ)| ≤ halo/w+1
    obtain ⟨h₁,h₂⟩ := abs_le.mp step
    have lo := Int.floor_le (x/w)
    have hi := Int.lt_floor_add_one (x/w)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let J := ↥kept × Fin sheets × Fin angles × (Fin n → Fin B)
  let tag (u : ↥T) : J :=
    (⟨u.val.1,(spec u).1⟩,⟨u.val.2.1,(spec u).2.1⟩,
     ⟨u.val.2.2.1,(spec u).2.2.1⟩,u.val.2.2.2.1)
  let loc (u : ↥T) := u.val.2.2.2.2
  have inj : Injective (fun u : ↥T ↦ (tag u,loc u)) := by
    intro u v eq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p ↦ p.1.1.val) eq)
      (Prod.ext (congrArg (fun p ↦ p.1.2.1.val) eq)
        (Prod.ext (congrArg (fun p ↦ p.1.2.2.1.val) eq)
          (Prod.ext (congrArg (fun p ↦ p.1.2.2.2) eq) (congrArg Prod.snd eq))))
  have radius : 0 ≤ halo/w+1 := add_nonneg (div_nonneg hn hw.le) zero_le_one
  have count := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥T)
    tag loc inj (fun u j ↦ origin u.1.val j / w) radius (fun u _ ↦ (spec u).2.2.2)
  rw [Finset.card_univ,Fintype.card_coe] at count
  have tags : Fintype.card J ≤ rooms*sheets*angles*B^n := by
    simpa [J,Nat.mul_assoc,Fintype.card_fun] using Nat.mul_le_mul_right (B^n)
      (Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size))
  have tagsR : (Fintype.card J:ℝ) ≤ ((rooms*sheets*angles:ℕ):ℝ) * (B:ℝ)^n :=
    by exact_mod_cast tags
  rw [mul_pow,←mul_assoc]
  exact count.trans (mul_le_mul_of_nonneg_right tagsR (pow_nonneg (by positivity) _))

/-- Use the same modulus at every physical width. -/
def fourthLatticePeriod (n : ℕ) (h β : ℝ) : ℕ :=
  ⌈(4*Real.sqrt (n:ℝ)+1)*(h^(-β))^2⌉₊

theorem fourthLatticePeriod_spec (n : ℕ) {h β : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (nonneg : 0 ≤ β) :
    let B := fourthLatticePeriod n h β
    0 < B ∧
    (∀ d : ℝ, 0 < d → 2*((Real.sqrt (n:ℝ)*(d*(2/h^β)))/(d*h^β)) < B) ∧
    ∀ w A : ℝ, 0 < w → 0 ≤ A →
      (B:ℝ)*(2*(A*w*h^(-β)/w+1)+5) ≤
        ((4*Real.sqrt (n:ℝ)+2)*(2*A+7))*h^(-(3*β)) := by
  intro B
  let t := h^(-β)
  let c := Real.sqrt (n:ℝ)
  have tone : 1 ≤ t := by
    simpa only [t,Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp small (neg_nonpos.mpr nonneg)
  have tp : 0 < t := zero_lt_one.trans_le tone
  have cn : 0 ≤ c := Real.sqrt_nonneg _
  have p : 0 < (4*c+1)*t^2 := by positivity
  have lo : (4*c+1)*t^2 ≤ (B:ℝ) := Nat.le_ceil _
  have hi : (B:ℝ) ≤ (4*c+1)*t^2+1 := (Nat.ceil_lt_add_one p.le).le
  have one : 1 ≤ t^2 := one_le_pow₀ tone
  have bn : (0:ℝ) < B := p.trans_le lo
  refine ⟨by exact_mod_cast bn,?_,?_⟩
  · intro d hd
    have scale : 2*((c*(d*(2/h^β)))/(d*h^β)) = 4*c*t^2 := by
      dsimp only [t]
      rw [Real.rpow_neg hp.le]
      field_simp [hd.ne',(Real.rpow_pos_of_pos hp β).ne'] <;> ring
    rw [scale]
    linarith only [lo,one]
  · intro w A hw hA
    have prod : A*w*h^(-β)/w = A*t := by
      dsimp only [t]
      field_simp [hw.ne'] <;> ring
    have power : h^(-(3*β)) = t^2*t := by
      dsimp only [t]
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
      congr 1 <;> push_cast <;> ring
    rw [prod,power]
    calc
      _ ≤ ((4*c+2)*t^2)*((2*A+7)*t) :=
        mul_le_mul (by linarith only [one,hi]) (by linarith only [tone])
          (by positivity) (by positivity)
      _ = _ := by dsimp only [c]; ring

#print axioms fourth_residue_separates_physical
#print axioms fourth_bucket_distance
#print axioms fourth_local_representative_count
#print axioms fourthLatticePeriod_spec

end CriticalEmbedding.Convergence
end
