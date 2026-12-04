import CriticalEmbedding.Foundations.Phase1.BundleSmooth

/-!
# Composition and transpose of actual smooth bundle homomorphisms

In a finite-dimensional source chart, a Hom section can be tested on fixed
frame vectors. This reduces the composition and the transpose to evaluation
of smooth sections in the original bundles. Transposition precomposes a
continuous covector with the given fiber map.
-/

noncomputable section
open Bundle Manifold Filter GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace M] [ChartedSpace HB M]
  {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {F D : M → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] [∀ x, TopologicalSpace (F x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)] [∀ x, TopologicalSpace (D x)]
  [∀ x, IsTopologicalAddGroup (D x)] [∀ x, ContinuousSMul ℝ (D x)]
  [TopologicalSpace (TotalSpace S F)] [FiberBundle S F] [VectorBundle ℝ S F]
  [TopologicalSpace (TotalSpace T D)] [FiberBundle T D] [VectorBundle ℝ T D]
  {k : ℕ∞ω}

/-- Testing every constant source-model vector in a single inverse frame
detects smoothness of the entire Hom section at the base point. -/
theorem contMDiffAt_bundleHom_of_frame_evaluations (A : (x : M) → F x →L[ℝ] D x) (i : M)
    (h : ∀ v : S, ContMDiffAt I (I.prod 𝓘(ℝ, T)) k
      (fun x ↦ TotalSpace.mk' T x (A x ((trivializationAt S F i).symmL ℝ x v))) i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, S →L[ℝ] T)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] T) x (A x)) i := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (manifold_finite_operator_smooth_iff _ i).mpr
  intro v
  apply ((contMDiffAt_totalSpace.mp (h v)).2).congr_of_eventuallyEq
  let d := trivializationAt T D i
  filter_upwards [d.open_baseSet.mem_nhds (mem_baseSet_trivializationAt T D i)] with x hx
  exact d.continuousLinearMapAt_apply_of_mem ℝ hx _

variable [ContMDiffVectorBundle k S F I]

/-- Composition of smooth bundle Hom sections acts fiberwise by the actual
continuous linear composition on the original fibers. -/
theorem contMDiff_bundle_comp
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {G : M → Type*}
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, TopologicalSpace (G x)]
    [∀ x, IsTopologicalAddGroup (G x)] [∀ x, ContinuousSMul ℝ (G x)]
    [TopologicalSpace (TotalSpace U G)] [FiberBundle U G] [VectorBundle ℝ U G]
    (A : (x : M) → F x →L[ℝ] D x) (C : (x : M) → D x →L[ℝ] G x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] T)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] T) x (A x)))
    (hC : ContMDiff I (I.prod 𝓘(ℝ, T →L[ℝ] U)) k
      (fun x ↦ TotalSpace.mk' (T →L[ℝ] U) x (C x))) :
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] U)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] U) x ((C x).comp (A x))) := by
  intro i
  apply contMDiffAt_bundleHom_of_frame_evaluations (S := S) (T := U)
  intro v
  have hv := contMDiffAt_inverse_frame_vector (IB := I) (k := k)
    (trivializationAt S F i) (mem_baseSet_trivializationAt S F i) v
  have hAv := ContMDiffAt.clm_bundle_apply
    (F₁ := S) (E₁ := F) (F₂ := T) (E₂ := D) (IB := I) (IM := I)
    (b := id) (ϕ := A) (v := fun x ↦ (trivializationAt S F i).symmL ℝ x v) (hA i) hv
  exact ContMDiffAt.clm_bundle_apply
    (F₁ := T) (E₁ := D) (F₂ := U) (E₂ := G) (IB := I) (IM := I)
    (b := id) (ϕ := C) (v := fun x ↦ A x ((trivializationAt S F i).symmL ℝ x v))
    (hC i) hAv

/-- The smooth transpose on strong dual bundles is the actual operation
taking a covector ℓ to ℓ composed with A. It requires no fiber pairing. -/
theorem contMDiff_bundle_transpose [FiniteDimensional ℝ T] [ContMDiffVectorBundle k T D I]
    (A : (x : M) → F x →L[ℝ] D x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] T)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] T) x (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, StrongDual ℝ T →L[ℝ] StrongDual ℝ S)) k
      (fun x ↦ TotalSpace.mk' (StrongDual ℝ T →L[ℝ] StrongDual ℝ S)
        (E := fun y : M ↦ StrongDual ℝ (D y) →L[ℝ] StrongDual ℝ (F y))
        x (ContinuousLinearMap.precomp ℝ (A x))) := by
  intro i
  apply contMDiffAt_bundleHom_of_frame_evaluations (S := StrongDual ℝ T) (T := StrongDual ℝ S)
  intro l
  let t := trivializationAt (StrongDual ℝ T) (fun x : M ↦ StrongDual ℝ (D x)) i
  have hl := contMDiffAt_inverse_frame_vector (IB := I) (k := k) t
    (mem_baseSet_trivializationAt (StrongDual ℝ T) (fun x : M ↦ StrongDual ℝ (D x)) i) l
  apply contMDiffAt_bundleHom_of_frame_evaluations (S := S) (T := ℝ) (F := F) (D := fun _ : M ↦ ℝ)
  intro v
  have hv := contMDiffAt_inverse_frame_vector (IB := I) (k := k)
    (trivializationAt S F i) (mem_baseSet_trivializationAt S F i) v
  have hAv := ContMDiffAt.clm_bundle_apply
    (F₁ := S) (E₁ := F) (F₂ := T) (E₂ := D) (IB := I) (IM := I)
    (b := id) (ϕ := A) (v := fun x ↦ (trivializationAt S F i).symmL ℝ x v) (hA i) hv
  exact ContMDiffAt.clm_bundle_apply
    (F₁ := T) (E₁ := D) (F₂ := ℝ) (E₂ := fun _ : M ↦ ℝ) (IB := I) (IM := I)
    (b := id) (ϕ := fun x ↦ t.symmL ℝ x l)
    (v := fun x ↦ A x ((trivializationAt S F i).symmL ℝ x v)) hl hAv

end CriticalEmbedding.Phase1
