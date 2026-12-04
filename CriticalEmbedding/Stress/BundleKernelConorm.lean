import CriticalEmbedding.Stress.BundleKernelEstimates
import CriticalEmbedding.Stress.MovingKernelAdjointFloor
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! A uniform conorm on the true moving kernel in finite rank Riemannian
bundles. Completeness is obtained from the actual bundle charts and finite
model dimensions, rather than assumed as a new property of the kernel. -/

noncomputable section
open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.Stress

variable {P K S T R : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  {V H E : P × K → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [∀ z, NormedAddCommGroup (H z)] [∀ z, NormedSpace ℝ (H z)]
  [∀ z, NormedAddCommGroup (E z)] [∀ z, InnerProductSpace ℝ (E z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace T H)] [FiberBundle T H] [VectorBundle ℝ T H]
  [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]
  [IsContinuousRiemannianBundle S V] [IsContinuousRiemannianBundle R E]

/-- All adjoints are formed in the actual fiber at `(p,k)`, with its given
inner product and the inherited norm on `ker B(p,k)`. The same positive
constant works for every mark and sufficiently close parameter. -/
theorem exists_uniform_bundle_kernel_adjoint_floor
    (B : (z : P × K) → V z →L[ℝ] H z) (C : (z : P × K) → V z →L[ℝ] E z)
    (p₀ : P)
    (hB : ∀ k, ContinuousAt
      (fun z ↦ TotalSpace.mk' (S →L[ℝ] T) z (B z)) (p₀, k))
    (hC : ∀ k, ContinuousAt
      (fun z ↦ TotalSpace.mk' (S →L[ℝ] R) z (C z)) (p₀, k))
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧
      Function.Surjective ((C (p₀, k)).toLinearMap.domRestrict (B (p₀, k)).ker)) :
    letI : ∀ z, FiniteDimensional ℝ (V z) := fun z ↦ VectorBundle.finiteDimensional ℝ S V z
    letI : ∀ z, FiniteDimensional ℝ (E z) := fun z ↦ VectorBundle.finiteDimensional ℝ R E z
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (y : E (p, k)),
      κ * ‖y‖ ≤ ‖((C (p, k)).comp (B (p, k)).ker.subtypeL).adjoint y‖ := by
  let : ∀ z, FiniteDimensional ℝ (V z) := fun z ↦ VectorBundle.finiteDimensional ℝ S V z
  let : ∀ z, FiniteDimensional ℝ (E z) := fun z ↦ VectorBundle.finiteDimensional ℝ R E z
  obtain ⟨L, hL, hpre⟩ := exists_uniform_bundle_held_kernel_bound B C p₀ hB hC h₀
  refine ⟨L⁻¹, inv_pos.mpr hL, hpre.mono ?_⟩
  intro p hp k
  apply adjoint_floor_of_bounded_preimages _ L hL
  intro y
  obtain ⟨w, hwB, hwC, hn⟩ := hp k y
  exact ⟨⟨w, hwB⟩, hwC, hn⟩

#print axioms exists_uniform_bundle_kernel_adjoint_floor

end CriticalEmbedding.Stress
