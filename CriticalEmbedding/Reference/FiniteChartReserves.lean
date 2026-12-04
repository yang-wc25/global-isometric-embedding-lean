import CriticalEmbedding.Reference.ReferenceSeed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Simultaneous finite-order height reserves on actual buffered charts

The local expressions below are the given manifold map composed with the
actual inverse chart. Their derivatives are used only on compact subsets of
the chart target. No smooth extension outside that target is assumed.
-/

noncomputable section
open Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Reference

theorem contDiffOn_height_in_chart {n q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {b : M → E q} (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (c : M) :
    ContDiffOn ℝ ∞ (b ∘ (extChartAt 𝓘(ℝ, E n) c).symm)
      (extChartAt 𝓘(ℝ, E n) c).target :=
  (hb.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn

/-- Smoothness gives actual finite derivative bounds on a compact buffer of
the inverse chart; no global smoothness of the inverse-chart extension is used. -/
theorem exists_compact_chart_jet_bound {n q i : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {b : M → E q} (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (c : M)
    {K : Set (E n)} (hK : IsCompact K) (hsub : K ⊆ (extChartAt 𝓘(ℝ, E n) c).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (b ∘ (extChartAt 𝓘(ℝ, E n) c).symm) x‖ ≤ B := by
  have hc : ContinuousOn (iteratedFDeriv ℝ i (b ∘ (extChartAt 𝓘(ℝ, E n) c).symm)) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_height_in_chart hb c)
      (isOpen_extChartAt_target c) (by simp)).mono hsub
  obtain ⟨B, hB, hbound⟩ := (hK.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  exact ⟨B, hB, fun x hx => hbound _ ⟨x, hx, rfl⟩⟩

/-- One finite bound covers every buffer and every order through r. The
family of buffers is allowed to be empty, as on an empty source. -/
theorem exists_finite_chart_jet_bound {n q r : ℕ} {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
    {b : M → E q} (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ ≤ B := by
  classical
  have hex (ij : ι × Fin (r+1)) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K ij.1,
      ‖iteratedFDeriv ℝ ij.2.val (b ∘ (extChartAt 𝓘(ℝ, E n) (c ij.1)).symm) x‖ ≤ B :=
    exists_compact_chart_jet_bound hb (c ij.1) (hK ij.1) (hsub ij.1)
  choose B hB hbound using hex
  let C := ∑ ij : ι × Fin (r+1), B ij
  have hC : 0 ≤ C := Finset.sum_nonneg (fun ij _ => (hB ij).le)
  refine ⟨1 + C, by linarith, ?_⟩
  intro i j hj x hx
  have hsum : B (i, ⟨j, Nat.lt_succ_of_le hj⟩) ≤ C :=
    Finset.single_le_sum (fun ij _ => (hB ij).le) (Finset.mem_univ _)
  exact (hbound (i, ⟨j, Nat.lt_succ_of_le hj⟩) x hx).trans (by linarith)

/-- Once the smooth graph and its scale are fixed, all finite grades have
finite bounds on the given chart buffers. The order is quantified after the
map and scale: no new reference is selected for a higher grade. -/
theorem fixed_referenceGraph_has_all_finite_chart_bounds {n m q : ℕ} {M ι : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
    {u : M → E m} {b : M → E q}
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (δ : ℝ)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target) :
    ∀ r : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (referenceGraph u b δ ∘
        (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ ≤ B := by
  intro r
  exact exists_finite_chart_jet_bound (r := r) (contMDiff_referenceGraph hu hb δ) c K hK hsub

/-- The same positive scale controls all actual chart expressions of the
height correction at every requested grade and stays below a metric cap. -/
theorem exists_height_scale_for_finite_charts {n m q r : ℕ} {M ι : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
    (u : M → E m) {b : M → E q}
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target)
    {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j ((referenceGraph u b δ - referenceGraph u b 0) ∘
        (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ < ε := by
  obtain ⟨B, hB, hbound⟩ := exists_finite_chart_jet_bound (r := r) hb c K hK hsub
  let δ := min δ₀ (ε / (2 * B))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hε (mul_pos (by norm_num) hB))
  have hsmall : δ * B ≤ ε / 2 := by
    calc
      δ * B ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = ε / 2 := by field_simp
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro i j hj x hx
  have hbj : ContDiffAt ℝ j (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) x :=
    ((contDiffOn_height_in_chart hb (c i)).contDiffAt
      ((isOpen_extChartAt_target (c i)).mem_nhds (hsub i hx))).of_le (by simp)
  change ‖iteratedFDeriv ℝ j
    (referenceGraph (u ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm)
      (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) δ -
     referenceGraph (u ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm)
      (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) 0) x‖ < ε
  rw [norm_iteratedFDeriv_referenceGraph_sub_zero_height _ hbj, abs_of_pos hδ]
  have hbudget := mul_le_mul_of_nonneg_left (hbound i j hj x hx) hδ.le
  linarith

/-- A joint construction: the same scale supplies an actual positive metric
and every requested finite chart reserve. These are not two independent
existence witnesses. -/
theorem exists_height_metric_with_finite_chart_reserves {n m q r : ℕ} {M ι : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι] (g : Draft.Metric n M)
    (u : M → E m) (b : M → E q) (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Draft.Metric n M,
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
        ‖iteratedFDeriv ℝ j ((referenceGraph u b δ - referenceGraph u b 0) ∘
          (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ < ε := by
  obtain ⟨δ₀, hδ₀, hcap⟩ := exists_height_metric_scale_cap g b hb
  obtain ⟨δ, hδ, hle, hjet⟩ := exists_height_scale_for_finite_charts (r := r) u hb c K hK hsub hδ₀ hε
  obtain ⟨g', hfield, hreserve⟩ := hcap δ hδ hle
  exact ⟨δ, hδ, g', hfield, hreserve, hjet⟩

end CriticalEmbedding.Reference
