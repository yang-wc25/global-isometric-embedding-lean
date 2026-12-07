import CriticalEmbedding.Stress.ReferenceNormalSprayKernelGraph
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Manifold GlobalEmbedding.Paper
open scoped InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

universe u v w z uW uι

variable {E : Type u} {H : Type v} {M : Type w} {T : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type uW} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type uι} [Fintype ι] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)

omit [FiniteDimensional ℝ W] in
private theorem differentiableAt_row_sum
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (row : ι → W →L[ℝ] ℝ)
    (g : ι → X → V) (x : X) (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    DifferentiableAt ℝ (fun q ↦ ∑ i, (row i).smulRight (g i q)) x := by
  apply DifferentiableAt.fun_sum (u := Finset.univ)
    (A := fun i (q : X) ↦ (row i).smulRight (g i q))
  intro i _
  exact DifferentiableAt.comp (f := g i) (g := ContinuousLinearMap.smulRightL ℝ W V (row i))
    x (ContinuousLinearMap.smulRightL ℝ W V (row i)).differentiableAt (hg i)

private theorem differentiableAt_spray_reading
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : T → ℝ)
    (A : T → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) (y : T)
    (hn : ∀ u, A y u ∈ normalSpace (I := I) f (π y)) (hR : 0 < R y) (i : ι) (u : D₄) :
    let S := normalSpace (I := I) f (π y)
    let P := fun q : ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N) ↦
      (referenceNormalSphereSpray (I := I) f π R χ A (q i) 1 y).codRestrict S
        (referenceNormalSphereSpray_normal (I := I) f π R χ A (q i) 1 y hn)
    DifferentiableAt ℝ (fun q ↦ P q u) 0 := by
  intro S P
  let V := EuclideanSpace ℝ (Fin N)
  let U := ι → D₄ →L[ℝ] V
  obtain ⟨L, hL, _⟩ := referenceNormalSphereSpray_hasFDerivAt_parameter
    (I := I) f π R χ A y hR
  let spray : (D₄ →L[ℝ] V) → D₄ →L[ℝ] V := fun b ↦
    (referenceNormalSphereSpray (I := I) f π R χ A b 1 y).toContinuousLinearMap
  let G := fun q : U ↦ spray (q i)
  let ev : (D₄ →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V u
  have hd : DifferentiableAt ℝ spray 0 := hL.differentiableAt
  have hG : DifferentiableAt ℝ G (0 : U) :=
    DifferentiableAt.comp (f := fun q : U ↦ q i) (g := spray) (0 : U) hd
      (differentiableAt_apply (𝕜 := ℝ) i (0 : U))
  have heq : (fun q : U ↦ P q u) = fun q : U ↦ S.orthogonalProjectionOnto (ev (G q)) := by
    funext q
    exact (S.orthogonalProjectionOnto_mem_subspace_eq_self (P q u)).symm
  rw [heq]
  exact S.orthogonalProjectionOnto.differentiableAt.comp (0 : U)
    (ev.differentiableAt.comp (0 : U) hG)

private theorem surjective_fderiv_of_real_lines
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : U → Z) (hF : DifferentiableAt ℝ F 0)
    (hray : ∀ v : Z, ∃ a : U, HasDerivAt (fun t : ℝ ↦ F (t • a)) v 0) :
    HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  refine ⟨hF.hasFDerivAt, ?_⟩
  intro v
  obtain ⟨a, hline⟩ := hray v
  have hraw : HasDerivAt (fun t : ℝ ↦ F (t • a)) (fderiv ℝ F 0 a) 0 := by
    simpa only [HasLineDerivAt, zero_add] using hF.hasFDerivAt.hasLineDerivAt a
  exact ⟨a, hraw.unique hline⟩

private theorem doubleReadings_of_curves
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : U → ι → Fin 2 → V)
    (hd : ∀ i j, DifferentiableAt ℝ (fun q ↦ F q i j) 0)
    (hray : ∀ v : ι → Fin 2 → V, ∃ a : U, ∀ i j,
      HasDerivAt (fun t : ℝ ↦ F (t • a) i j) (v i j) 0) :
    HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  have hF : DifferentiableAt ℝ F 0 :=
    differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 (hd i)
  apply surjective_fderiv_of_real_lines F hF
  intro v
  obtain ⟨a, ha⟩ := hray v
  exact ⟨a, hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 (ha i)⟩

set_option maxHeartbeats 800000 in
private theorem kernelGraph_readings_of_curves
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : W →L[ℝ] V) (honto : Function.Surjective B) (C : U → W →L[ℝ] V) (d : U → ι → V)
    (hC : DifferentiableAt ℝ C 0) (hd : ∀ i, DifferentiableAt ℝ (fun q ↦ d q i) 0)
    (hray : ∀ (velocity : B.ker →L[ℝ] B.kerᗮ) (second : ι → V), ∃ a : U,
      C ((0 : ℝ) • a) = B ∧
      HasDerivAt (fun t : ℝ ↦ supportedRankKernelGraph B honto (C (t • a))) velocity 0 ∧
      ∀ i, HasDerivAt (fun t : ℝ ↦ d (t • a) i) (second i) 0) :
    let F := fun q ↦ (supportedRankKernelGraph B honto (C q), d q)
    HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  intro F
  have hzero : C 0 = B := by
    obtain ⟨a, hz, _⟩ := hray 0 0
    exact (congrArg C (zero_smul ℝ a)).symm.trans hz
  have hfirst : DifferentiableAt ℝ (fun q : U ↦ supportedRankKernelGraph B honto (C q)) 0 := by
    refine DifferentiableAt.comp (𝕜 := ℝ) (f := C) (g := supportedRankKernelGraph B honto)
      (0 : U) ?_ hC
    rw [hzero]
    exact (supportedRankKernelGraph_hasFDerivAt B honto).differentiableAt
  have hF : DifferentiableAt ℝ F 0 := DifferentiableAt.prodMk
    (f₁ := fun q : U ↦ supportedRankKernelGraph B honto (C q)) (f₂ := d)
    hfirst (differentiableAt_pi.2 hd)
  apply surjective_fderiv_of_real_lines F hF
  rintro ⟨velocity, second⟩
  obtain ⟨a, _, hg, hs⟩ := hray velocity second
  have hdline : HasDerivAt (fun t : ℝ ↦ d (t • a)) second 0 := hasDerivAt_pi.2 hs
  exact ⟨a, hg.prodMk hdline⟩

set_option maxHeartbeats 800000 in
/-- At one mark, the actual spray on the product of the label parameters has
a surjective Fréchet derivative for the kernel graph and all second readings together. -/
theorem referenceNormalSphereSpray_hasSurjectiveFDerivAt_kernelGraph_readings
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : ι → T → ℝ)
    (A : ι → T → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) (y : T)
    (hn : ∀ i u, A i y u ∈ normalSpace (I := I) f (π y))
    (hR : ∀ i, 0 < R i y) (hχ : ∀ i, χ i y = 1)
    (row : ι → W →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (row i w) ^ 2)
    (r : ι → Fin 2 → D₄) (hlin : ∀ i, LinearIndependent ℝ (r i)) :
    let S := normalSpace (I := I) f (π y)
    let A₀ : ι → D₄ →ₗ[ℝ] S := fun i ↦ ((A i y).codRestrict S (hn i)).toLinearMap
    let P : (ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) → ι → D₄ →ₗ[ℝ] S :=
      fun q i ↦
        (referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) (q i) 1 y).codRestrict
          S (referenceNormalSphereSpray_normal (I := I) f π (R i) (χ i) (A i) (q i) 1 y (hn i))
    let B := markedCompression row A₀ (fun i ↦ r i 0)
    let C := fun q ↦ markedCompression row (P q) (fun i ↦ r i 0)
    ∀ (_hr : ∀ i, 3 ≤ Module.finrank ℝ (A₀ i).range) (honto : Function.Surjective B),
      let F := fun q ↦ (supportedRankKernelGraph B honto (C q), fun i ↦ P q i (r i 1))
      HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  classical
  intro S A₀ P B C hr honto F
  let V := EuclideanSpace ℝ (Fin N)
  let U := ι → D₄ →L[ℝ] V
  have hray (velocity : B.ker →L[ℝ] B.kerᗮ) (second : ι → S) :
      ∃ a : U, C ((0 : ℝ) • a) = B ∧
        HasDerivAt (fun t : ℝ ↦ supportedRankKernelGraph B honto (C (t • a))) velocity 0 ∧
        ∀ i, HasDerivAt (fun t : ℝ ↦ P (t • a) i (r i 1)) (second i) 0 := by
    obtain ⟨a, hz, hg, _, hs⟩ := referenceNormalSphereSpray_realizes_kernelGraphVelocity
      (I := I) f π R χ A y hn hR hχ row κ hκ hfloor r hlin hr honto velocity second
    exact ⟨a, hz, hg, hs⟩
  have hreading (i : ι) (u : D₄) : DifferentiableAt ℝ (fun q : U ↦ P q i u) 0 :=
    differentiableAt_spray_reading (I := I) f π (R i) (χ i) (A i) y (hn i) (hR i) i u
  have hC : DifferentiableAt ℝ C (0 : U) :=
    differentiableAt_row_sum row (fun i (q : U) ↦ P q i (r i 0)) 0
      (fun i ↦ hreading i (r i 0))
  exact kernelGraph_readings_of_curves B honto C (fun q i ↦ P q i (r i 1)) hC
    (fun i ↦ hreading i (r i 1)) hray

set_option maxHeartbeats 800000 in
/-- Both normal readings of every label vary independently in the same product
of ambient spray parameters at the fixed mark. -/
theorem referenceNormalSphereSpray_hasSurjectiveFDerivAt_doubleReadings
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : ι → T → ℝ)
    (A : ι → T → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) (y : T)
    (hn : ∀ i u, A i y u ∈ normalSpace (I := I) f (π y))
    (hR : ∀ i, 0 < R i y) (hχ : ∀ i, χ i y = 1)
    (r : ι → Fin 2 → D₄) (hlin : ∀ i, LinearIndependent ℝ (r i)) :
    let S := normalSpace (I := I) f (π y)
    let A₀ : ι → D₄ →ₗ[ℝ] S := fun i ↦ ((A i y).codRestrict S (hn i)).toLinearMap
    let P : (ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) → ι → D₄ →ₗ[ℝ] S :=
      fun q i ↦
        (referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) (q i) 1 y).codRestrict
          S (referenceNormalSphereSpray_normal (I := I) f π (R i) (χ i) (A i) (q i) 1 y (hn i))
    (∀ i, 3 ≤ Module.finrank ℝ (A₀ i).range) →
      let F := fun q ↦ fun i j ↦ P q i (r i j)
      HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  classical
  intro S A₀ P hr F
  let U := ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)
  apply doubleReadings_of_curves F (fun i j ↦
    differentiableAt_spray_reading (I := I) f π (R i) (χ i) (A i) y
      (hn i) (hR i) i (r i j))
  intro values
  choose H' htan hvalues using fun i ↦ exists_fourColumn_double_reading
    (A₀ i) (r i) (hlin i) (hr i) (values i)
  let K : ι → D₄ →L[ℝ] S := fun i ↦ (H' i).toContinuousLinearMap
  let a : U := fun i ↦ S.subtypeL.comp (K i)
  have hK (i : ι) : (K i).toLinearMap = H' i :=
    LinearMap.coe_toContinuousLinearMap (H' i)
  have hrad (i : ι) :
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A₀ i) (K i).toLinearMap = 0 := by
    rw [hK]
    change (∑ j : Fin 4, ⟪A₀ i (EuclideanSpace.basisFun (Fin 4) ℝ j),
      H' i (EuclideanSpace.basisFun (Fin 4) ℝ j)⟫_ℝ) = 0
    simpa only [EuclideanSpace.basisFun_apply] using htan i
  refine ⟨a, ?_⟩
  intro i j
  have hline : (fun t : ℝ ↦ P (t • a) i (r i j)) =
      fun t : ℝ ↦ coefficientSpherePath (R i y) (A₀ i) (H' i) t (r i j) := by
    funext t
    apply Subtype.ext
    have h := referenceNormalSphereSpray_eq_coefficientSpherePath (I := I) f π
      (R i) (χ i) (A i) y (hχ i) (hn i) (K i) (hrad i) t (r i j)
    rw [hK i] at h
    exact h
  change HasDerivAt (fun t : ℝ ↦ P (t • a) i (r i j)) (values i j) 0
  rw [hline, ← hvalues i j]
  exact coefficientSpherePath_hasDerivAt (hR i) (A₀ i) (H' i) (r i j)

end CriticalEmbedding.Stress
