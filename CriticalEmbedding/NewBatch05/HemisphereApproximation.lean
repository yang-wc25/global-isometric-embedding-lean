import CriticalEmbedding.Stress.BundleSupportedVariations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Smooth units in the hemispheres of continuous unit sections

A finite family of smooth sections spans each true fiber. At each anchor,
one constant coefficient vector gives a smooth section agreeing there with
the prescribed continuous unit. Its pairing with that unit stays positive
near the anchor. Mathlib's convex selection theorem glues these local
candidates inside the open fiberwise halfspaces. Positive normalization then
gives a smooth unit without an assumed global smooth approximation.
-/

noncomputable section
open Bundle InnerProductSpace Filter Set
open scoped ContDiff Manifold Topology

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

variable {G H M S : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {D : M → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S D)] [FiberBundle S D] [VectorBundle ℝ S D]
  [ContMDiffVectorBundle ∞ S D I] [IsContMDiffRiemannianBundle I ∞ S D]

/-- A continuous unit section has a smooth section with positive pairing in
every original fiber. The smooth section is constructed, not assumed. -/
theorem exists_smooth_section_positive_pairing (p : (x : M) → D x)
    (hp : Continuous (fun x => TotalSpace.mk' S x (p x)))
    (hpu : ∀ x, ‖p x‖ = 1) :
    ∃ v : (x : M) → D x,
      ContMDiff I (I.prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (v x)) ∧
      ∀ x, 0 < inner ℝ (p x) (v x) := by
  let : IsContinuousRiemannianBundle S D := by
    obtain ⟨g, hg, heq⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle I ∞ S D).exists_contMDiff
    exact ⟨g, hg.continuous, heq⟩
  obtain ⟨n, _, s, hs, _, hspan⟩ := Stress.exists_finite_supported_spanning_sections
    (I := I) (F := S) (V := D) (fun _ => univ) (fun _ => Filter.univ_mem)
  let t (x : M) : Set (D x) := {v | 0 < inner ℝ (p x) v}
  have hconv (x : M) : Convex ℝ (t x) :=
    convex_halfSpace_gt (innerSL ℝ (p x)).toLinearMap.isLinear 0
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ v : (x : M) → D x,
      ContMDiffOn I (I.prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (v x)) U ∧
      ∀ x ∈ U, v x ∈ t x := by
    intro x₀
    obtain ⟨a, ha⟩ :=
      (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ (fun i => s i x₀)).mp
        (hspan x₀) (p x₀)
    let v (x : M) : D x := ∑ i, a i • s i x
    have hv : ContMDiff I (I.prod 𝓘(ℝ,S)) ∞
        (fun x => TotalSpace.mk' S x (v x)) :=
      ContMDiff.sum_section fun i _ => contMDiff_const.smul_section (hs i)
    have hv₀ : v x₀ = p x₀ := by
      simpa only [Fintype.linearCombination_apply] using ha
    have hpositive : 0 < inner ℝ (p x₀) (v x₀) := by
      rw [hv₀, inner_self_eq_one_of_norm_eq_one (hpu x₀)]
      exact zero_lt_one
    have hopen : IsOpen {x : M | 0 < inner ℝ (p x) (v x)} :=
      isOpen_lt continuous_const (hp.inner_bundle hv.continuous)
    exact ⟨_, hopen.mem_nhds hpositive, v, hv.contMDiffOn, fun _ h => h⟩
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) I D t hconv hloc
  exact ⟨v, v.contMDiff, hv⟩

/-- Normalize the selected positive section. The resulting smooth unit lies
in the same open hemisphere as the prescribed continuous unit at every point. -/
theorem exists_smooth_unit_section_in_same_hemisphere (p : (x : M) → D x)
    (hp : Continuous (fun x => TotalSpace.mk' S x (p x)))
    (hpu : ∀ x, ‖p x‖ = 1) :
    ∃ q : (x : M) → D x,
      ContMDiff I (I.prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (q x)) ∧
      (∀ x, ‖q x‖ = 1) ∧ (∀ x, 0 < inner ℝ (p x) (q x)) := by
  obtain ⟨v, hv, hpositive⟩ := exists_smooth_section_positive_pairing (I := I) p hp hpu
  have hn (x : M) : v x ≠ 0 := by
    intro hzero
    have h := hpositive x
    simp [hzero] at h
  have hnorm : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ‖v x‖) := by
    simp only [norm_eq_sqrt_real_inner]
    intro x
    exact (Real.contDiffAt_sqrt (inner_self_ne_zero.mpr (hn x))).comp_contMDiffAt
      (f := fun y : M => inner ℝ (v y) (v y)) ((hv.inner_bundle hv) x)
  let q (x : M) : D x := ‖v x‖⁻¹ • v x
  refine ⟨q, (hnorm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul_section hv,
    fun x => norm_smul_inv_norm (𝕜 := ℝ) (hn x), ?_⟩
  intro x
  change 0 < inner ℝ (p x) (‖v x‖⁻¹ • v x)
  rw [real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hn x))) (hpositive x)

#print axioms exists_smooth_section_positive_pairing
#print axioms exists_smooth_unit_section_in_same_hemisphere

end CriticalEmbedding.NewBatch05
