import CriticalEmbedding.Coefficients.Continuation.FiniteJetStability
import CriticalEmbedding.Coefficients.Continuation.ManifoldFiniteOrder
import CriticalEmbedding.Coefficients.Continuation.CompactChartBuffers

/-! Uniform finite-order stability for the actual fields on the material product.
The chart buffer and normed value space may vary with the finite label. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric Manifold Filter
open scoped ContDiff Topology

/-- A single parameter radius works in every finite material chart and derivative
grade. The estimate compares the same coordinate representation of the same field
at the new parameter and at the base parameter. -/
theorem compactManifoldParameterJetsStable {P E H M D : Type*} [Finite D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (r : ℕ) [IsManifold I r M]
    {V : D → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (f : ∀ i, P × M → V i) (center : D → M) (K : D → Set M) (p₀ : P)
    (hK : ∀ i, IsCompact (K i)) (hchart : ∀ i, K i ⊆ (extChartAt I (center i)).source)
    (O : D → Set (P × M)) (hO : ∀ i, IsOpen (O i))
    (h₀ : ∀ i x, x ∈ K i → (p₀, x) ∈ O i)
    (hf : ∀ i, ContMDiffOn ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, V i) r (f i) (O i))
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall p₀ δ, ∀ i j, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (fun y => f i (p, (extChartAt I (center i)).symm y))
          (extChartAt I (center i) x) -
        iteratedFDeriv ℝ j (fun y => f i (p₀, (extChartAt I (center i)).symm y))
          (extChartAt I (center i) x)‖ < η := by
  let e (i : D) := extChartAt I (center i)
  let g (i : D) (z : P × E) := f i (z.1, (e i).symm z.2)
  let close (i : D) (p : P) := ∀ j ≤ r, ∀ x ∈ K i,
    ‖iteratedFDeriv ℝ j (fun y => g i (p, y)) (e i x) -
      iteratedFDeriv ℝ j (fun y => g i (p₀, y)) (e i x)‖ < η
  have hnear (i : D) : ∀ᶠ p in 𝓝 p₀, close i p := by
    obtain ⟨U, hU, hg, hmem⟩ := existsOpenJointChartDomain r (f i) (center i) (O i) (hO i) (hf i)
    have hcompact : IsCompact (e i '' K i) :=
      (hK i).image_of_continuousOn ((continuousOn_extChartAt (I := I) (center i)).mono (hchart i))
    have hbase : ∀ _ : Unit, ∀ y ∈ e i '' K i, (p₀, y) ∈ U := by
      rintro _ y ⟨x, hx, rfl⟩
      exact hmem p₀ x (hchart i hx) (h₀ i x hx)
    obtain ⟨a, ha, hclose⟩ := compactSmoothParameterJetsStable (I := Unit) r
      (fun _ => g i) (fun _ => U) (fun _ => hU) (fun _ => hg) (e i '' K i)
      hcompact p₀ hbase η hη
    filter_upwards [closedBall_mem_nhds p₀ ha] with p hp
    intro j hj x hx
    exact hclose p hp () j hj (e i x) (mem_image_of_mem (e i) hx)
  have hall : ∀ᶠ p in 𝓝 p₀, ∀ i, close i p := eventually_all.mpr hnear
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨a / 2, half_pos ha, fun p hp => hball (closedBall_subset_ball (half_lt_self ha) hp)⟩

/-- On a compact Hausdorff material manifold the finite atlas, its compact buffers,
the common parameter radius and the uniform finite-grade bound are all produced
from the actual globally named fields. Each field needs joint smoothness only in
its own open domain around the base slice. -/
theorem globalBufferedFiniteJetAvailability {P E H M D : Type*} [Finite D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    (r : ℕ) [IsManifold I r M] {V : D → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (f : ∀ i, P × M → V i) (O : D → Set (P × M)) (hO : ∀ i, IsOpen (O i))
    (hf : ∀ i, ContMDiffOn ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, V i) r (f i) (O i))
    (p₀ : P) (h₀ : ∀ i x, (p₀, x) ∈ O i) (η : ℝ) (hη : 0 < η) :
    ∃ (t : Finset M) (K : t → Set M) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      (∀ p ∈ closedBall p₀ δ, ∀ i x, (p, x) ∈ O i) ∧
      ∀ p ∈ closedBall p₀ δ, ∀ (c : t) i j, j ≤ r → ∀ x ∈ K c,
        let jet (q : P) := iteratedFDeriv ℝ j (fun y => f i (q, (extChartAt I (c : M)).symm y))
          (extChartAt I (c : M) x)
        ‖jet p‖ ≤ C ∧ ‖jet p - jet p₀‖ < η := by
  obtain ⟨t, K, hK, hchart, hcover⟩ := existsCoveringCompactChartBuffers (M := M) I
  let center (a : t × D) : M := a.1
  let buffer (a : t × D) := K a.1
  obtain ⟨b, hb, hdiff⟩ := compactManifoldParameterJetsStable (I := I)
    (D := t × D) (V := fun a => V a.2) r (fun a => f a.2)
    center buffer p₀ (fun a => hK a.1) (fun a => hchart a.1)
    (fun a => O a.2) (fun a => hO a.2) (fun a x _ => h₀ a.2 x) (fun a => hf a.2) η hη
  have hbase (a : t × D) : ({p₀} : Set P) ×ˢ buffer a ⊆ O a.2 := by
    rintro ⟨p, x⟩ ⟨hp, _⟩
    obtain rfl : p = p₀ := mem_singleton_iff.mp hp
    exact h₀ a.2 x
  obtain ⟨c₀, hc₀, hnorm⟩ := compactManifoldParameterFiniteOrders (I := I)
    (D := t × D) (V := fun a => V a.2) r (fun a => f a.2)
    center {p₀} buffer isCompact_singleton (fun a => hK a.1) (fun a => hchart a.1)
    (fun a => O a.2) (fun a => hO a.2) hbase (fun a => hf a.2)
  obtain ⟨a, ha, hdomain⟩ := finiteWindowNeighborhood (fun _ : D => (id : P × M → P × M))
    O (fun _ => continuous_id) hO p₀ h₀
  refine ⟨t, K, min a b, η + c₀, lt_min ha hb, add_pos hη hc₀, hK, hchart, hcover,
    fun p hp => hdomain p (closedBall_subset_closedBall (min_le_left _ _) hp), ?_⟩
  intro p hp c i j hj x hx
  have hclose := hdiff p (closedBall_subset_closedBall (min_le_right _ _) hp)
    (c, i) j hj x hx
  have hcenter := hnorm (c, i) j hj p₀ (mem_singleton p₀) x hx
  refine ⟨?_, hclose⟩
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hclose.le)).trans
    (add_le_add le_rfl hcenter)

#print axioms compactManifoldParameterJetsStable
#print axioms globalBufferedFiniteJetAvailability

end CriticalEmbedding.Coefficients.Continuation
