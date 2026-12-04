import CriticalEmbedding.Stress.LocalQuantitativeKernel
import Mathlib.Topology.VectorBundle.Riemannian

/-! Uniform solutions on the actual kernel of two morphisms of nontrivial
bundles over a compact marked family. Coordinate representatives and their
norm bounds are derived from the actual Hom-sections and Riemannian bundle
structures. There is no globally chosen trivialization of any bundle. -/

noncomputable section
open Bundle Filter Set
open scoped Topology

namespace CriticalEmbedding.Stress

variable {P K S T R : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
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

/-- A genuine continuous pair of bundle morphisms, jointly surjective at
every initial mark, has one positive preimage bound on its actual moving held
kernels. The source and residual fiber norms are the given Riemannian norms.
Only continuity at the initial compact slice is needed. -/
theorem exists_uniform_bundle_held_kernel_bound
    (B : (z : P × K) → V z →L[ℝ] H z) (C : (z : P × K) → V z →L[ℝ] E z)
    (p₀ : P)
    (hB : ∀ k, ContinuousAt
      (fun z ↦ TotalSpace.mk' (S →L[ℝ] T) z (B z)) (p₀, k))
    (hC : ∀ k, ContinuousAt
      (fun z ↦ TotalSpace.mk' (S →L[ℝ] R) z (C z)) (p₀, k))
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧
      Function.Surjective ((C (p₀, k)).toLinearMap.domRestrict (B (p₀, k)).ker)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (y : E (p, k)), ∃ w : V (p, k),
      B (p, k) w = 0 ∧ C (p, k) w = y ∧ ‖w‖ ≤ L * ‖y‖ := by
  let Bₘ (k : K) (z : P × K) : S →L[ℝ] T :=
    ContinuousLinearMap.inCoordinates S V T H (p₀, k) z (p₀, k) z (B z)
  let Cₘ (k : K) (z : P × K) : S →L[ℝ] R :=
    ContinuousLinearMap.inCoordinates S V R E (p₀, k) z (p₀, k) z (C z)
  have hBₘ (k : K) : ContinuousAt (Bₘ k) (p₀, k) := by
    have hh := hB k
    simp only [continuousAt_hom_bundle] at hh
    exact hh.2
  have hCₘ (k : K) : ContinuousAt (Cₘ k) (p₀, k) := by
    have hh := hC k
    simp only [continuousAt_hom_bundle] at hh
    exact hh.2
  apply exists_uniform_held_kernel_bound_of_local_coordinates
    (fun z ↦ (B z).toLinearMap) (fun z ↦ (C z).toLinearMap) Bₘ Cₘ p₀ hBₘ hCₘ ?_ h₀
  intro k
  let eV := trivializationAt S V (p₀, k)
  let eH := trivializationAt T H (p₀, k)
  let eE := trivializationAt R E (p₀, k)
  obtain ⟨a, ha, hVa⟩ := eventually_norm_symmL_trivializationAt_lt S V (p₀, k)
  obtain ⟨b, hb, hEb⟩ := eventually_norm_trivializationAt_lt R E (p₀, k)
  refine ⟨a, ha, b, hb, ?_⟩
  have hV : eV.baseSet ∈ 𝓝 (p₀, k) :=
    eV.open_baseSet.mem_nhds (mem_baseSet_trivializationAt S V (p₀, k))
  have hH : eH.baseSet ∈ 𝓝 (p₀, k) :=
    eH.open_baseSet.mem_nhds (mem_baseSet_trivializationAt T H (p₀, k))
  have hE : eE.baseSet ∈ 𝓝 (p₀, k) :=
    eE.open_baseSet.mem_nhds (mem_baseSet_trivializationAt R E (p₀, k))
  filter_upwards [hV, hH, hE, hVa, hEb] with z hzV hzH hzE hzVa hzEb
  let s := eV.continuousLinearEquivAt ℝ z hzV
  let h := eH.continuousLinearEquivAt ℝ z hzH
  let t := eE.continuousLinearEquivAt ℝ z hzE
  refine ⟨s, h.toLinearEquiv, t, ?_, ?_, ?_, ?_⟩
  · intro w
    change Bₘ k z (s w) = h (B z w)
    dsimp only [Bₘ]
    rw [ContinuousLinearMap.inCoordinates_eq hzV hzH]
    change (eH ⟨z, B z (eV.symm z (eV ⟨z, w⟩).2)⟩).2 = (eH ⟨z, B z w⟩).2
    rw [eV.symm_apply_apply_mk hzV]
  · intro w
    change Cₘ k z (s w) = t (C z w)
    dsimp only [Cₘ]
    rw [ContinuousLinearMap.inCoordinates_eq hzV hzE]
    change (eE ⟨z, C z (eV.symm z (eV ⟨z, w⟩).2)⟩).2 = (eE ⟨z, C z w⟩).2
    rw [eV.symm_apply_apply_mk hzV]
  · change ‖(eV.continuousLinearEquivAt ℝ z hzV).symm.toContinuousLinearMap‖ ≤ a
    rw [eV.symm_continuousLinearEquivAt_eq' hzV]
    exact hzVa.le
  · change ‖(eE.continuousLinearEquivAt ℝ z hzE).toContinuousLinearMap‖ ≤ b
    rw [eE.coe_continuousLinearEquivAt_eq' hzE]
    exact hzEb.le

#print axioms exists_uniform_bundle_held_kernel_bound

end CriticalEmbedding.Stress
