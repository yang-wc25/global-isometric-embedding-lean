import CriticalEmbedding.Installation.UniformInitialGraph
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A common native unit-ball chart radius before the H2 witness

A fixed compact physical cover with coordinate interiors covering the source
gives a single radius and a chart choice for every material point. The
choice requires no regularity in the point. The same physical graph obtained
from H2 satisfies the first-jet bounds throughout each resulting native ball.
-/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped ContDiff Manifold

namespace CriticalEmbedding.Installation

/-- Uniform buffer for given physical chart blocks. The cover of a compact
source can be shrunk before taking chart images, so the radius and chart
choices do not use any map living on the source. Empty sources are allowed. -/
theorem exists_uniform_chart_block_radius
    {X V ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → OpenPartialHomeomorph X V) (P : ι → Set X) (K : ι → Set V)
    (hP : ∀ i, P i ⊆ (e i).source)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (P i) ∧ e i x ∈ interior (K i)) :
    ∃ r > (0 : ℝ), ∃ chartFor : X → ι, ∀ x,
      let i := chartFor x
      x ∈ interior (P i) ∧ ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
        ∀ y : V, ‖y‖ ≤ 1 → e i x + (s : ℝ) • y ∈ interior (K i) := by
  classical
  let U (i : ι) := interior (P i) ∩ ((e i).source ∩ e i ⁻¹' interior (K i))
  have hU (i : ι) : IsOpen (U i) :=
    isOpen_interior.inter ((e i).isOpen_inter_preimage isOpen_interior)
  have hc : (univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i, hx, hz⟩ := hcover x
    exact mem_iUnion.mpr ⟨i, hx, hP i (interior_subset hx), hz⟩
  obtain ⟨t, W, hw, _, hsub, hcompact⟩ :=
    Coefficients.Continuation.existsFiniteBufferedRefinement univ isCompact_univ U hU hc
  let C (j : t) := e (j : ι) '' closure (W j)
  have hC (j : t) : IsCompact (C j) :=
    (hcompact j).image_of_continuousOn ((e (j : ι)).continuousOn.mono
      (fun _ hx => (hsub j hx).2.1))
  have hCK (j : t) : C j ⊆ interior (K (j : ι)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsub j hx).2.2
  choose rad hrad hbuf using fun j : t =>
    (hC j).exists_cthickening_subset_open isOpen_interior (hCK j)
  obtain ⟨r, hr, hrle⟩ := (finite_range rad).isCompact.exists_forall_le'
    (f := id) (a := (0 : ℝ)) continuousOn_id (by rintro _ ⟨j, rfl⟩; exact hrad j)
  choose pick hmem using fun x : X => mem_iUnion.mp (hw (mem_univ x))
  refine ⟨r, hr, fun x => (pick x : ι), ?_⟩
  intro x
  let j := pick x
  have hx : x ∈ closure (W j) := subset_closure (hmem x)
  refine ⟨(hsub j hx).1, ?_⟩
  intro s hs y hy
  apply hbuf j
  have hxC : e (j : ι) x ∈ C j := ⟨x, hx, rfl⟩
  apply Metric.mem_cthickening_of_dist_le _ (e (j : ι) x) (rad j) (C j) hxC
  calc
    dist (e (j : ι) x + (s : ℝ) • y) (e (j : ι) x) = (s : ℝ) * ‖y‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos s.property]
    _ ≤ (s : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy s.property.le
    _ ≤ rad j := hs.trans (hrle (rad j) ⟨j, rfl⟩)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The independently prescribed metric supplies a height, a reduced metric,
one finite cover, a chart for each point, a common coordinate radius, and the
first-jet class before the H2 data. The single resulting graph uses those
bounds at every point of each rescaled closed unit ball. -/
theorem exists_initialGraph_uniform_native_balls (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) :
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M),
      0 < δ ∧ (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)) (chartFor : M → t),
    ∃ r > (0 : ℝ), ∃ B > (0 : ℝ), ∃ a > (0 : ℝ),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' P i ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
      (∀ x : M, let i := chartFor x
        x ∈ interior (P i) ∧ ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
          ∀ y : E n, ‖y‖ ≤ 1 →
            chartAt (E n) (i : M) x + (s : ℝ) • y ∈ interior (K i)) ∧
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
        Reference.Draft.approximationContract g' f → ∀ L : ℝ, 0 ≤ L →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
      ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A : ℝ), 0 < A → A < A₀ →
        Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ L * A^2 * g'.inner x v v) →
        ∀ η > (0 : ℝ), L * A^2 + η ≤ 1/2 → ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
          (∀ x, ‖u x - f x‖ ≤ C * A) ∧
          let F := initialCriticalGraph hn δ u b
          IsEmbedding F ∧
          (∀ x v, v ≠ 0 → let err := originalResidual g F x v v - H A x v v
            0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          ∀ x : M, ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
            ∀ y : E n, ‖y‖ ≤ 1 →
              let e := chartAt (E n) ((chartFor x : t) : M)
              fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y ∈
                FirstJetClass.firstJets B a := by
  obtain ⟨b, _, _, _, δ, hδ, g', _, _, _, _, hbase, _, t, P, K, hblocks, hcover,
      B, hB, a, ha, hH2⟩ := exists_uniform_initial_heightGraph hn g
  obtain ⟨r, hr, chartFor, hball⟩ := exists_uniform_chart_block_radius
    (fun i : t => chartAt (E n) (i : M)) P K (fun i => (hblocks i).2.1) hcover
  refine ⟨b, δ, g', hδ, hbase, t, P, K, chartFor, r, hr, B, hB, a, ha, hblocks, hball, ?_⟩
  intro f hf hcontract L hL
  obtain ⟨A₀, C, hA₀, hC, hpick⟩ := hH2 f hf hcontract L hL
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hsym hdebit η hη hhalf
  obtain ⟨u, hu, hclose, _, hemb, _, _, _, herr, _, hjets⟩ :=
    hpick H A hA hsmall (by linarith) hsym hdebit η hη hhalf
  refine ⟨u, hu, hclose, hemb, herr, ?_⟩
  intro x s hs y hy
  exact hjets (chartFor x) _ s y (interior_subset ((hball x).2 s hs y hy))

#print axioms exists_uniform_chart_block_radius
#print axioms exists_initialGraph_uniform_native_balls

end CriticalEmbedding.Installation
