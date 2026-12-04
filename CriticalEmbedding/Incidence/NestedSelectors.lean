import CriticalEmbedding.Incidence.ManifoldSiteCover
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Larger selectors on the supports of the actual site functions

At lines 712–718 the selector of a site is one on a neighborhood of its
whole closed support. Closed supports of the larger selectors of one color
must still be disjoint. We construct all buffers together before choosing
the smooth functions.
-/

set_option autoImplicit false

open Set Function
open scoped Topology Manifold ContDiff

namespace CriticalEmbedding.Incidence

variable {σ κ E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Enlarge the supports of the prescribed site functions simultaneously.
The unit plateau is a neighborhood of the entire closed support. -/
theorem exists_nested_site_selectors [Fintype σ] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (χ : σ → M → ℝ) (color : σ → κ) (U : σ → Set M)
    (hU : ∀ s, IsOpen (U s)) (hχU : ∀ s, tsupport (χ s) ⊆ U s)
    (hcolor : ∀ s t, s ≠ t → color s = color t → Disjoint (tsupport (χ s)) (tsupport (χ t))) :
    ∃ η : σ → M → ℝ,
      (∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (η s) ∧ (∀ x, η s x ∈ Icc 0 1) ∧
        (∀ᶠ x in 𝓝ˢ (tsupport (χ s)), η s x = 1) ∧ tsupport (η s) ⊆ U s ∧
        (χ s = 0 → η s = 0)) ∧
      ∀ s t, s ≠ t → color s = color t → Disjoint (tsupport (η s)) (tsupport (η t)) := by
  classical
  let : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨V, hV, hinc⟩ := exists_material_buffers_preserving_all_incidence (H := H)
    (fun s => tsupport (χ s)) U (fun s => (isClosed_tsupport (χ s)).isCompact) hU hχU
  have each (s : σ) := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    (isClosed_tsupport (χ s)) ((hV s).1.interior_eq.symm ▸ (hV s).2.1)
  choose η hone hzero hrange using each
  have hsupp (s : σ) : tsupport (η s : M → ℝ) ⊆ closure (V s) := by
    apply closure_mono
    intro x hx
    by_contra h
    exact hx (hzero s x h)
  refine ⟨fun s => η s, ?_, ?_⟩
  · intro s
    refine ⟨(η s).contMDiff, hrange s, hone s, (hsupp s).trans (hV s).2.2.1, ?_⟩
    intro he
    have hempty : V s = ∅ := (hV s).2.2.2 (by simp [he])
    funext x
    exact hzero s x (by simp [hempty])
  · intro s t hst hsame
    have hpair : (⋂ i ∈ ({s, t} : Finset σ), tsupport (χ i)) = ∅ := by
      simpa using Set.disjoint_iff_inter_eq_empty.mp (hcolor s t hst hsame)
    have houter : Disjoint (closure (V s)) (closure (V t)) := by
      apply Set.disjoint_iff_inter_eq_empty.mpr
      simpa using (hinc {s, t}).2 hpair
    exact houter.mono (hsupp s) (hsupp t)

/-- Multiplying by a selector on its unit plateau recovers the original
site function everywhere. -/
theorem selector_mul_site_eq (η χ : M → ℝ) (hone : ∀ᶠ x in 𝓝ˢ (tsupport χ), η x = 1) :
    η * χ = χ := by
  funext x
  by_cases hx : x ∈ tsupport χ
  · simp [Pi.mul_apply, hone.self_of_nhdsSet _ hx]
  · simp [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx]

/-- In the product rule the original site function times the derivative of
its larger selector vanishes at every point, including support boundaries. -/
theorem site_smul_selector_mvfderiv_eq_zero (η χ : M → ℝ)
    (hone : ∀ᶠ x in 𝓝ˢ (tsupport χ), η x = 1) (x : M) :
    χ x • mvfderiv I η x = 0 := by
  by_cases hx : x ∈ tsupport χ
  · have heq : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := mem_nhdsSet_iff_forall.mp hone x hx
    rw [mvfderiv, heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))]
    simp [mfderiv_const]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end CriticalEmbedding.Incidence
