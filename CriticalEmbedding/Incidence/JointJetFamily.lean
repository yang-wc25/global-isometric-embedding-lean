import CriticalEmbedding.Incidence.FiniteJetFamily
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Joint parameter and material regularity of the fixed scalar family

All evaluations here use the finite array and actual finite sum of fields in
`FiniteJetFamily`. The vertical variable is the parameter in that same array.
-/

open scoped Topology ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CriticalEmbedding.Incidence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} [Fintype ι] (A : FiniteJetAtlas I M)

/-- Use the ordinary pointwise module structure on the finite array. -/
scoped instance finiteJetParametersModule : Module ℝ (FiniteJetParameters A ι) := Pi.Function.module _ _ _

omit [Fintype ι] in
private theorem finiteJetField_zero (i : ι) :
    finiteJetField A (0 : FiniteJetParameters A ι) i = 0 := by
  funext z
  simp [finiteJetField, chartFlagVariation, flagQuadratic]

omit [Fintype ι] in
private theorem finiteJetField_add (p q : FiniteJetParameters A ι) (i : ι) :
    finiteJetField A (p + q) i = finiteJetField A p i + finiteJetField A q i := by
  have hone : (1 : ℝ) • q = q := by funext c j; exact one_smul ℝ (q c j)
  simpa only [hone, one_smul] using finiteJetField_parameter_line A p q 1 i

omit [Fintype ι] in
private theorem finiteJetField_smul (r : ℝ) (p : FiniteJetParameters A ι) (i : ι) :
    finiteJetField A (r • p) i = r • finiteJetField A p i := by
  have hzero : (0 : FiniteJetParameters A ι) + r • p = r • p := by
    funext c j; exact zero_add ((r • p) c j)
  simpa only [hzero, zero_add, finiteJetField_zero] using finiteJetField_parameter_line A 0 p r i

/-- At a fixed material point the actual value of a slot is a continuous linear
functional of the parameter. -/
noncomputable def finiteJetValueCLM (i : ι) (z : M) : FiniteJetParameters A ι →L[ℝ] ℝ := by
  let _ : FiniteDimensional ℝ (FiniteJetParameters A ι) := finiteJetParameters_finite A
  let f : FiniteJetParameters A ι →ₗ[ℝ] ℝ :=
    { toFun := fun p => finiteJetField A p i z
      map_add' := fun p q => congrFun (finiteJetField_add A p q i) z
      map_smul' := fun r p => congrFun (finiteJetField_smul A r p i) z }
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := FiniteJetParameters A ι) (F' := ℝ)) f

@[simp] theorem finiteJetValueCLM_apply (i : ι) (z : M) (p : FiniteJetParameters A ι) :
    finiteJetValueCLM A i z p = finiteJetField A p i z := rfl

omit [FiniteDimensional ℝ E] in
private theorem joint_of_linear_values {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : M → V →L[ℝ] ℝ)
    (h : ∀ v, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => g z v)) :
    ContMDiff ((𝓘(ℝ, V)).prod I) 𝓘(ℝ, ℝ) ∞ (fun t : V × M => g t.2 t.1) := by
  let b := Module.finBasis ℝ V
  let coord (j : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord j)
  have hsum (v : V) (z : M) : g z v = ∑ j, coord j v • g z (b j) := by
    calc g z v = g z (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
         _ = _ := by simp only [map_sum, map_smul]; rfl
  rw [show (fun t : V × M => g t.2 t.1) = (fun t => ∑ j, coord j t.1 • g t.2 (b j)) from
    funext fun t => hsum t.1 t.2]
  apply contMDiff_finsetSum
  intro j _
  exact ((coord j).contDiff.contMDiff.comp contMDiff_fst).smul ((h (b j)).comp contMDiff_snd)

/-- Joint smoothness on parameter space times the manifold. A finite basis
expands each field as a sum of smooth parameter coordinates times smooth
material fields. -/
theorem finiteJetField_joint_contMDiff [T2Space M] [IsManifold I ∞ M] (i : ι) :
    ContMDiff ((𝓘(ℝ, FiniteJetParameters A ι)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun t : FiniteJetParameters A ι × M => finiteJetField A t.1 i t.2) := by
  let _ : FiniteDimensional ℝ (FiniteJetParameters A ι) := finiteJetParameters_finite A
  exact joint_of_linear_values (V := FiniteJetParameters A ι) (fun z => finiteJetValueCLM A i z)
    (fun p => finiteJetField_contMDiff A p i)

/-- Vertical differentiation of the scalar value at any initial parameter. -/
theorem finiteJetValue_hasFDerivAt (i : ι) (z : M) (p : FiniteJetParameters A ι) :
    HasFDerivAt (fun q => finiteJetField A q i z) (finiteJetValueCLM A i z) p :=
  ContinuousLinearMap.hasFDerivAt (E := FiniteJetParameters A ι) (F := ℝ) (x := p) (finiteJetValueCLM A i z)

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_const_smul_scalar {f : M → ℝ} {z : M}
    (h : MDifferentiableAt I 𝓘(ℝ, ℝ) f z) (r : ℝ) :
    mvfderiv I (r • f) z = r • mvfderiv I f z := by
  change mvfderiv I ((fun _ : M => r) * f) z = _
  rw [mvfderiv_mul mdifferentiableAt_const h, mvfderiv_const]
  simp

/-- The values and actual cotangent vectors of all slots at `z`, bundled as
one continuous linear map on the original finite parameter space. -/
noncomputable def finiteFirstJetCLM [T2Space M] [IsManifold I ∞ M] (z : M) :
    FiniteJetParameters A ι →L[ℝ] (ι → ℝ × (TangentSpace I z →L[ℝ] ℝ)) := by
  let _ : FiniteDimensional ℝ (FiniteJetParameters A ι) := finiteJetParameters_finite A
  have hdiff (p : FiniteJetParameters A ι) (i : ι) :=
    (finiteJetField_contMDiff A p i).mdifferentiableAt (x := z) (by simp)
  let f : FiniteJetParameters A ι →ₗ[ℝ] (ι → ℝ × (TangentSpace I z →L[ℝ] ℝ)) :=
    { toFun := fun p i => (finiteJetField A p i z, mvfderiv I (finiteJetField A p i) z)
      map_add' := fun p q => by
        funext i
        apply Prod.ext
        · exact congrFun (finiteJetField_add A p q i) z
        · change mvfderiv I (finiteJetField A (p + q) i) z = _
          rw [finiteJetField_add, mvfderiv_add (hdiff p i) (hdiff q i)]
          rfl
      map_smul' := fun r p => by
        funext i
        apply Prod.ext
        · exact congrFun (finiteJetField_smul A r p i) z
        · change mvfderiv I (finiteJetField A (r • p) i) z = _
          rw [finiteJetField_smul, mvfderiv_const_smul_scalar (hdiff p i)]
          rfl }
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := FiniteJetParameters A ι)
    (F' := ι → ℝ × (TangentSpace I z →L[ℝ] ℝ))) f

@[simp] theorem finiteFirstJetCLM_apply [T2Space M] [IsManifold I ∞ M] (z : M)
    (p : FiniteJetParameters A ι) (i : ι) :
    finiteFirstJetCLM A z p i = (finiteJetField A p i z, mvfderiv I (finiteJetField A p i) z) := rfl

/-- The derivative of the simultaneous first-jet evaluation with respect to
its actual parameter is this continuous linear map at every parameter value. -/
theorem finiteFirstJet_hasFDerivAt [T2Space M] [IsManifold I ∞ M] (z : M)
    (p : FiniteJetParameters A ι) : HasFDerivAt
      (fun q : FiniteJetParameters A ι => fun i =>
        (finiteJetField A q i z, mvfderiv I (finiteJetField A q i) z)) (finiteFirstJetCLM A z) p :=
  ContinuousLinearMap.hasFDerivAt (E := FiniteJetParameters A ι)
    (F := ι → ℝ × (TangentSpace I z →L[ℝ] ℝ)) (x := p) (finiteFirstJetCLM A z)

/-- The vertical derivative is onto all genuine first jets at the given point. -/
theorem finiteFirstJet_vertical_surjective [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    (z : M) (p : FiniteJetParameters A ι) : Function.Surjective (fderiv ℝ
      (fun q : FiniteJetParameters A ι => fun i =>
        (finiteJetField A q i z, mvfderiv I (finiteJetField A q i) z)) p) := by
  rw [(finiteFirstJet_hasFDerivAt A z p).fderiv]
  exact finiteJetField_firstJet_surjective A z

/-- Joint smoothness of the actual material derivative, in the tangent-bundle
coordinates based at `t₀`. The point where the material derivative is taken
varies together with the parameter. -/
theorem finiteJetField_joint_material_derivative [T2Space M] [IsManifold I ∞ M] (i : ι)
    (t₀ : FiniteJetParameters A ι × M) :
    ContMDiffAt ((𝓘(ℝ, FiniteJetParameters A ι)).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (inTangentCoordinates I 𝓘(ℝ, ℝ) Prod.snd
        (fun t : FiniteJetParameters A ι × M => finiteJetField A t.1 i t.2)
        (fun t => mfderiv I 𝓘(ℝ, ℝ) (finiteJetField A t.1 i) t.2) t₀) t₀ := by
  let J := (𝓘(ℝ, FiniteJetParameters A ι)).prod I
  have hproj : ContMDiff (J.prod I) J ∞
      (fun t : (FiniteJetParameters A ι × M) × M => (t.1.1, t.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have h := ((finiteJetField_joint_contMDiff A i).comp hproj).contMDiffAt (x := (t₀, t₀.2))
  exact ContMDiffAt.mfderiv (I := I) (I' := 𝓘(ℝ, ℝ)) (J := J)
    (fun t : FiniteJetParameters A ι × M => finiteJetField A t.1 i) Prod.snd h contMDiffAt_snd
    (by simp)

/-- All the first jets are jointly smooth in their actual tangent coordinates
as the parameter and material point vary. -/
theorem finiteJetField_joint_firstJets [T2Space M] [IsManifold I ∞ M]
    (t₀ : FiniteJetParameters A ι × M) :
    ContMDiffAt ((𝓘(ℝ, FiniteJetParameters A ι)).prod I) 𝓘(ℝ, ι → ℝ × (E →L[ℝ] ℝ)) ∞
      (fun t : FiniteJetParameters A ι × M => fun i => (finiteJetField A t.1 i t.2,
        inTangentCoordinates I 𝓘(ℝ, ℝ) Prod.snd
          (fun s : FiniteJetParameters A ι × M => finiteJetField A s.1 i s.2)
          (fun s => mfderiv I 𝓘(ℝ, ℝ) (finiteJetField A s.1 i) s.2) t₀ t)) t₀ := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  exact (finiteJetField_joint_contMDiff A i).contMDiffAt.prodMk_space
    (finiteJetField_joint_material_derivative A i t₀)

end CriticalEmbedding.Incidence
