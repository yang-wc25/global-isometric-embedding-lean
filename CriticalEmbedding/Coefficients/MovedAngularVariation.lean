import CriticalEmbedding.Coefficients.ActualMixedAngularVariation
import CriticalEmbedding.Coefficients.FixedNormalParameterChart

/-! The parameter derivative on each original normal coefficient chart,
evaluated at a prescribed parameter of that chart. Its angular derivative
uses the current coefficient-sphere tangents at every old label. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Matrix Manifold Stress GlobalEmbedding.Paper Incidence Incidence.OldRows Incidence.OldClassification
open Incidence.FundedBaseline Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory
  Incidence.PhysicalRegister Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding
open scoped ContDiff InnerProductSpace Classical BigOperators

variable {n : ℕ} {E M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M] {f : M → ReferenceAmbient n}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (seed : UnitReferenceSeed (E := E) f)

local notation "Sₓ" => normalSpace (I := 𝓘(ℝ,E)) f
local notation "Param" => NormalCoefficientParameters n

def UnitReferenceSeed.normalVelocity (a : Param) (x : M) : Param →ₗ[ℝ] (OldLine n → FourEnergy →ₗ[ℝ] Sₓ x) :=
  LinearMap.pi fun i =>
    (((energyColumnEquiv (V := Sₓ x)).symm.toLinearMap.comp
      (fderiv ℝ (seed.parameterColumns x) (a i)).toLinearMap).comp (LinearMap.proj i))

theorem UnitReferenceSeed.normalVelocity_lifts (a : Param) (x : M)
    (K : OldLine n → FourEnergy →ₗ[ℝ] Sₓ x) (h : K∈sphereCoefficientTangents (fun i => seed.parameterNormal x (a i))) :
    ∃ v : Param, seed.normalVelocity a x v=K := by
  choose v hv using fun i => seed.parameterColumns_lifts x (a i) (K i) (h i (Set.mem_univ i))
  refine ⟨v,funext fun i => ?_⟩
  change energyColumnEquiv.symm (fderiv ℝ (seed.parameterColumns x) (a i) (v i))=K i
  rw [hv i]
  exact (energyColumnEquiv (V := Sₓ x)).symm_apply_apply _

theorem UnitReferenceSeed.normalVelocity_hasDerivAt (a v : Param) (i : OldLine n) (x : M) (u : FourEnergy) :
    HasDerivAt (fun s : ℝ => seed.parameterNormal x ((a+s•v) i) u) (seed.normalVelocity a x v i u) 0 := by
  letI : NormedSpace ℝ (EnergyColumnSpace (Sₓ x)) :=
    PiLp.normedSpace (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => Sₓ x)
  let ev : EnergyColumnSpace (Sₓ x) →L[ℝ] Sₓ x := ({
    toFun := fun H => (energyColumnEquiv.symm H : FourEnergy →ₗ[ℝ] Sₓ x) u
    map_add' := fun H K => by rw [map_add]; rfl
    map_smul' := fun c H => by rw [map_smul]; rfl } : EnergyColumnSpace (Sₓ x) →ₗ[ℝ] Sₓ x).toContinuousLinearMap
  have he (p) : ev (seed.parameterColumns x p) = seed.parameterNormal x p u :=
    congrArg (fun H : FourEnergy →ₗ[ℝ] Sₓ x => H u) (energyColumnEquiv.symm_apply_apply (seed.parameterNormal x p))
  have vz : (0 : ℝ) • v i = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    apply PiLp.ext
    intro j
    change (0 : ℝ) * (v i y) j = 0
    exact zero_mul _
  have ray : HasDerivAt (fun s : ℝ => a i + s • v i) (v i) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : FourEnergy →L[ℝ] ReferenceAmbient n) =
      (a i + t • v i) - (a i + (0 : ℝ) • v i) - (t - 0) • v i
    simp [vz]
  have d := (seed.parameterColumns_contDiff x).differentiable (by simp) (a i)
  have base : HasFDerivAt (seed.parameterColumns x) (fderiv ℝ (seed.parameterColumns x) (a i)) (a i+(0:ℝ)•v i) := by
    simpa only [vz,add_zero] using d.hasFDerivAt
  have columns : HasDerivAt (fun s : ℝ => seed.parameterColumns x (a i + s • v i))
      (fderiv ℝ (seed.parameterColumns x) (a i) (v i)) 0 := by
    simpa only [Function.comp_def] using
      (HasFDerivAt.comp_hasDerivAt (l := seed.parameterColumns x) (l' := fderiv ℝ (seed.parameterColumns x) (a i))
        (f := fun s : ℝ => a i + s • v i) (f' := v i) 0 base ray)
  have hv : HasDerivAt (fun s : ℝ => ev (seed.parameterColumns x (a i + s • v i)))
      (ev (fderiv ℝ (seed.parameterColumns x) (a i) (v i))) 0 := by
    simpa only [Function.comp_def] using
      (HasFDerivAt.comp_hasDerivAt (l := ⇑ev) (l' := ev)
        (f := fun s : ℝ => seed.parameterColumns x (a i + s • v i)) 0 ev.hasFDerivAt columns)
  have pathEq : (fun s : ℝ => ev (seed.parameterColumns x (a i + s • v i))) =
      (fun s : ℝ => seed.parameterNormal x ((a + s • v) i) u) :=
    funext fun s => he (a i + s • v i)
  have velocityEq : ev (fderiv ℝ (seed.parameterColumns x) (a i) (v i)) = seed.normalVelocity a x v i u := rfl
  rw [← pathEq, ← velocityEq]
  exact hv

theorem UnitReferenceSeed.moved_normal_rank (a : Param) (x : M) (i : OldLine n)
    (rank : 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range) :
    3≤Module.finrank ℝ (seed.parameterNormal x (a i)).range := by
  let A := (seed.deformed a i x).toLinearMap
  let B := seed.parameterNormal x (a i)
  let U : A.range →ₗ[ℝ] Sₓ x := A.range.subtype.codRestrict (Sₓ x) (by rintro ⟨_,u,rfl⟩; exact seed.deformed_normal a i x u)
  let e : A.range →ₗ[ℝ] B.range := U.codRestrict B.range (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩)
  have inject : Injective e := fun u v huv => Subtype.ext (congrArg (fun t : B.range => t.val.val) huv)
  exact rank.trans (LinearMap.finrank_le_finrank_of_injective inject)

def UnitReferenceSeed.movedReading (a : Param) (x : M) (row : OldLine n → Module.Dual ℝ W)
    (l : Sₓ x) (r : OldLine n → FourEnergy) : Param →ₗ[ℝ] Module.Dual ℝ W :=
  (scalarIncidenceVariation row l r).comp (seed.normalVelocity a x)

theorem UnitReferenceSeed.movedReading_hasDerivAt (a v : Param) (x : M) (row : OldLine n → Module.Dual ℝ W)
    (l : Sₓ x) (r : OldLine n → FourEnergy) (w : W) :
    HasDerivAt (fun s : ℝ => ∑ i, row i w * inner ℝ l.val (seed.deformed (a+s•v) i x (r i)))
      (seed.movedReading a x row l r v w) 0 := by
  change HasDerivAt _ (scalarIncidenceVariation row l r (seed.normalVelocity a x v) w) 0
  rw [scalarIncidenceVariation_apply]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((innerSL ℝ l).hasFDerivAt.comp_hasDerivAt 0 (seed.normalVelocity_hasDerivAt a v i x (r i))).const_mul (row i w)

def UnitReferenceSeed.movedMixed (a : Param) (x : M) (row rowDot : OldLine n → Module.Dual ℝ W)
    (l leftDot : Sₓ x) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ) : Param →ₗ[ℝ] Module.Dual ℝ W :=
  seed.movedReading a x rowDot l (integerEnergyValue A θ) +
    seed.movedReading a x row leftDot (integerEnergyValue A θ) + seed.movedReading a x row l (integerEnergyVelocity A θ «ω»)

theorem UnitReferenceSeed.movedMixed_hasDerivAt (a : Param) (x : M) (row : ℝ → OldLine n → Module.Dual ℝ W)
    (rowDot : OldLine n → Module.Dual ℝ W) (l : ℝ → Sₓ x) (leftDot : Sₓ x)
    (hrow : ∀ i w, HasDerivAt (fun t => row t i w) (rowDot i w) 0) (hl : HasDerivAt l leftDot 0)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ)
    (v : Param) (w : W) :
    HasDerivAt (fun t => seed.movedReading a x (row t) (l t) (integerEnergyValue A (torusLine θ «ω» t)) v w)
      (seed.movedMixed a x (row 0) rowDot (l 0) leftDot A θ «ω» v w) 0 := by
  let H := seed.normalVelocity a x v
  have dv (i : OldLine n) :
      HasDerivAt (fun t => H i (integerEnergyValue A (torusLine θ «ω» t) i))
        (H i (integerEnergyVelocity A θ «ω» i)) 0 :=
    (H i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A θ «ω» i)
  simp only [UnitReferenceSeed.movedMixed, UnitReferenceSeed.movedReading,
    LinearMap.add_apply, LinearMap.comp_apply, scalarIncidenceVariation_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply ((hrow i w).mul (hl.inner ℝ (dv i))).congr_deriv
  simp only [torusLine_zero, H]
  ring

theorem UnitReferenceSeed.moved_mixed_onto (a : Param) (x : M) (rank : ∀ i, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (row rowDot : OldLine n → Module.Dual ℝ W) (l leftDot : Sₓ x) (hl : l ≠ 0)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : varyingTorusRows A «ω» => row i.val)=⊤) :
    Surjective ((seed.movedReading a x row l (integerEnergyValue A θ)).prod (seed.movedMixed a x row rowDot l leftDot A θ «ω»)) := by
  intro target
  let F := seed.movedReading a x row l (integerEnergyValue A θ)
  let G := seed.movedMixed a x row rowDot l leftDot A θ «ω»
  let s := varyingTorusRows A «ω»
  let B (i : OldLine n) := seed.parameterNormal x (a i)
  have rankB (i) : 3≤Module.finrank ℝ (B i).range := seed.moved_normal_rank a x i (rank i)
  obtain ⟨c,hc⟩ := exists_tensor_sum_of_detects row (fun w hw => detect_of_span row s hspan w (fun i => hw i.val)) target.1
  choose K hK hv using fun i => exists_rank_three_scalar_reading (B i) l hl (integerEnergyValue A θ i)
    ((fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _) (rankB i) (c i)
  obtain ⟨v,hv'⟩ := seed.normalVelocity_lifts a x K (fun i _ => hK i)
  have hF : F v = target.1 := by
    ext w
    change scalarIncidenceVariation row l (integerEnergyValue A θ) (seed.normalVelocity a x v) w=target.1 w
    rw [hv',scalarIncidenceVariation_apply]
    exact (Finset.sum_congr rfl fun i _ => congrArg (fun d : ℝ => row i w * d) (hv i)).trans (hc w)
  obtain ⟨e,he⟩ := exists_tensor_sum_of_detects (fun i : s => row i.val) (detect_of_span row s hspan) (target.2-G v)
  let d (i : OldLine n) := if h : i∈s then e ⟨i,h⟩ else 0
  let y (i : OldLine n) := (d i/‖l‖^2) • l
  have hy (i) : inner ℝ l (y i) = d i := by
    have hnorm : ‖l.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun hz => hl (Subtype.ext hz))
    change inner ℝ l.val ((d i / ‖l.val‖ ^ 2) • l.val) = d i
    calc
      _ = (d i / ‖l.val‖ ^ 2) * inner ℝ l.val l.val := real_inner_smul_right l.val l.val _
      _ = (d i / ‖l.val‖ ^ 2) * ‖l.val‖ ^ 2 :=
        congrArg (fun s : ℝ => (d i / ‖l.val‖ ^ 2) * s) (real_inner_self_eq_norm_sq l.val)
      _ = d i := div_mul_cancel₀ _ (pow_ne_zero _ hnorm)
  obtain ⟨J,hJ,zero,velocity⟩ := varying_four_harmonic_variations A (fun _ => accelerationEnergyCoordinates) θ «ω» B rankB y
  obtain ⟨u,hu⟩ := seed.normalVelocity_lifts a x J hJ
  have first (i) : J i (integerEnergyValue A θ i)=0 := zero i
  have second (i) : inner ℝ l (J i (integerEnergyVelocity A θ «ω» i)) = d i := by
    by_cases hi : i∈s
    · have h := (J i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A θ «ω» i)
      have hv : J i (integerEnergyVelocity A θ «ω» i) = y i := h.unique (velocity i hi)
      exact (congrArg (fun q : Sₓ x => inner ℝ l q) hv).trans (hy i)
    · have hzero : markedIntegerRate (A i) «ω»=0 := by
        by_contra hz
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hz⟩)
      simp [integerEnergyVelocity,hzero,d,hi]
  have Fzero : F u=0 := by
    ext w
    change scalarIncidenceVariation row l (integerEnergyValue A θ) (seed.normalVelocity a x u) w=0
    simp only [hu,scalarIncidenceVariation_apply,first,inner_zero_right,mul_zero,Finset.sum_const_zero]
  have Gpay : G u = target.2-G v := by
    ext w
    change scalarIncidenceVariation rowDot l (integerEnergyValue A θ) (seed.normalVelocity a x u) w +
      scalarIncidenceVariation row leftDot (integerEnergyValue A θ) (seed.normalVelocity a x u) w +
      scalarIncidenceVariation row l (integerEnergyVelocity A θ «ω») (seed.normalVelocity a x u) w = _
    simp only [hu,scalarIncidenceVariation_apply,first,inner_zero_right,mul_zero,Finset.sum_const_zero,zero_add,second]
    refine Eq.trans ?_ ((weighted_extension s e (fun i => row i w)).trans (he w))
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [d,hi]
  refine ⟨v+u,Prod.ext ?_ ?_⟩
  · change F (v+u)=target.1
    rw [map_add,Fzero,add_zero,hF]
  · change G (v+u)=target.2
    rw [map_add,Gpay]
    abel

/-- On one closed parameter ball, the moved reading and its angular
derivative have full joint rank at every point and for every spanning row family. -/
theorem UnitReferenceSeed.moved_mixed_neighborhood
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.closedBall (0 : Param) r,
      ∀ (x : M) (row rowDot : OldLine n → Module.Dual ℝ W) (l leftDot : Sₓ x), l ≠ 0 →
      ∀ (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ),
        Submodule.span ℝ (Set.range fun i : varyingTorusRows A «ω» => row i.val) = ⊤ →
        let J := (seed.movedReading a x row l (integerEnergyValue A θ)).prod
          (seed.movedMixed a x row rowDot l leftDot A θ «ω»)
        Surjective J ∧ Module.finrank ℝ J.range = 2 * Module.finrank ℝ W := by
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood hfRef hinj
  refine ⟨r,hr,?_⟩
  intro a ha x row rowDot l leftDot hl A θ «ω» hspan J
  have onto : Surjective J :=
    seed.moved_mixed_onto a x (fun i => rank a ha i x) row rowDot l leftDot hl A θ «ω» hspan
  refine ⟨onto,?_⟩
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,Subspace.dual_finrank_eq,two_mul]

#print axioms UnitReferenceSeed.movedReading_hasDerivAt
#print axioms UnitReferenceSeed.movedMixed_hasDerivAt
#print axioms UnitReferenceSeed.moved_mixed_onto
#print axioms UnitReferenceSeed.moved_mixed_neighborhood

end CriticalEmbedding.Coefficients.FlagStarRows

