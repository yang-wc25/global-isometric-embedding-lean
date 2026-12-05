import CriticalEmbedding.Foundations.Phase1.BundleHomOperations
import CriticalEmbedding.Foundations.Phase1.StressMetric
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.Module.TransferInstance
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! # Trivializing a finite-rank bundle from its forward evaluation

The fiberwise linear equivalences act on the original bundle topology. A single
smooth forward evaluation determines both directions of the total-space map.
-/

noncomputable section
open Bundle Filter Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch10

variable {X B M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace B] {I : ModelWithCorners ℝ X B}
  [TopologicalSpace M] [ChartedSpace B M]
  {F R : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  {H : M → Type*} [∀ x, AddCommGroup (H x)] [∀ x, Module ℝ (H x)]
  [∀ x, TopologicalSpace (H x)] [TopologicalSpace (TotalSpace F H)]
  [FiberBundle F H] [VectorBundle ℝ F H] {k : ℕ∞ω}
  (D : (x : M) → H x ≃ₗ[ℝ] R)
  (hf : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, R) k (fun z : TotalSpace F H ↦ D z.proj z.2))

include D hf

/-- The diffeomorphism over the identity defined by the given fiber maps. -/
def smoothBundleTrivialization :
    Diffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, R)) (TotalSpace F H) (M × R) k := by
  let l (x : M) := VectorBundle.continuousLinearEquivAt ℝ F H x
  letI : ∀ x, IsTopologicalAddGroup (H x) := fun x ↦
    (l x).toContinuousAddEquiv.isTopologicalAddGroup
  letI : ∀ x, ContinuousSMul ℝ (H x) := fun x ↦ (l x).continuousSMul
  letI : ∀ x, T2Space (H x) := FiberBundle.t2Space F H
  letI : ∀ x, FiniteDimensional ℝ (H x) := fun x ↦ VectorBundle.finiteDimensional ℝ F H x
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A (x : M) : H x ≃L[ℝ] R := (D x).toContinuousLinearEquiv
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] R)) k
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] R) (E := fun y : M ↦ H y →L[ℝ] R)
        x (A x).toContinuousLinearMap) := by
    intro i
    apply Phase1.contMDiffAt_bundleHom_of_frame_evaluations
      (S := F) (T := R) (F := H) (D := fun _ : M ↦ R)
    intro v
    let t := trivializationAt F H i
    have hv : ContMDiffAt I (I.prod 𝓘(ℝ, F)) k
        (fun y ↦ TotalSpace.mk' F y (t.symmL ℝ y v)) i := by
      apply (Bundle.contMDiffAt_section i).mpr
      apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
      filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F H i)] with y hy
      change (t ⟨y, t.symmL ℝ y v⟩).2 = v
      rw [t.symmL_apply hy, t.apply_mk_symm hy]
    apply (Bundle.contMDiffAt_section (IB := I) (F := R) (E := fun _ : M ↦ R) i).mpr
    exact (hf _).comp i hv
  have hinv := Phase1.contMDiff_bundle_inverse (F := F) (G := R)
    (U := H) (W := fun _ : M ↦ R) A hA
  have hv : ContMDiff (I.prod 𝓘(ℝ, R)) (I.prod 𝓘(ℝ, R)) k
      (fun z : M × R ↦ TotalSpace.mk' R (E := fun _ : M ↦ R) z.1 z.2) := by
    intro z
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_fst, contMDiffAt_snd⟩
  refine
    { toFun := fun z ↦ (z.proj, D z.proj z.2)
      invFun := fun z ↦ TotalSpace.mk' F z.1 ((D z.1).symm z.2)
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := (Bundle.contMDiff_proj H).prodMk hf
      contMDiff_invFun := ?_ }
  · rintro ⟨x, w⟩
    exact congrArg (TotalSpace.mk' F x) ((D x).symm_apply_apply w)
  · rintro ⟨x, r⟩
    exact congrArg (Prod.mk x) ((D x).apply_symm_apply r)
  · exact ContMDiff.clm_bundle_apply
      (F₁ := R) (E₁ := fun _ : M ↦ R) (F₂ := F) (E₂ := H)
      (IB := I) (IM := I.prod 𝓘(ℝ, R)) (b := Prod.fst)
      (ϕ := fun z : M × R ↦ (A z.1).symm.toContinuousLinearMap)
      (v := Prod.snd) (hinv.comp contMDiff_fst) hv

@[simp] theorem smoothBundleTrivialization_apply (z : TotalSpace F H) :
    smoothBundleTrivialization D hf z = (z.proj, D z.proj z.2) := rfl

@[simp] theorem smoothBundleTrivialization_symm_apply (z : M × R) :
    (smoothBundleTrivialization D hf).symm z = TotalSpace.mk' F z.1 ((D z.1).symm z.2) := rfl

#print axioms smoothBundleTrivialization
#print axioms smoothBundleTrivialization_apply
#print axioms smoothBundleTrivialization_symm_apply

end CriticalEmbedding.NewBatch10
