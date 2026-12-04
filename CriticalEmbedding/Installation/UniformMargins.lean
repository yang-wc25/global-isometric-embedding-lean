import CriticalEmbedding.Stress.Phase1.TopologyChecks
import Mathlib.Topology.MetricSpace.Thickening

/-!
For the compact guards of TeX 2218–2247 and 2382–2441 a strict test is
evaluated on a low-data record and an angular mark. Its formula only has
to be continuous on the open set where the chosen pivots are regular.
Different patches may use different compact angular guards and different
signed tests, including lower eigenvalue bounds and transverse derivative
readings. The geometric election must supply the patches and their coverage.
The menu indexes the fixed model patches. Any number of native charts can
use the resulting bounds once their records are placed in those patches.
The compact numerical record class is fixed before the graph producing
one of its elements. No compactness of a function space of graphs is used.
-/

namespace CriticalEmbedding.Installation.UniformMargins

open Set

universe u v w

/-- A signed, real-valued test on a buffered window. The threshold and sign
are incorporated into the reading, so passing the test means strict positivity. -/
structure Window (X : Type u) (K : Type v) [PseudoMetricSpace X] [TopologicalSpace K] where
  guard : Set X
  host : Set X
  compact_guard : IsCompact guard
  open_host : IsOpen host
  guard_subset : guard ⊆ host
  reading : X × K → ℝ
  continuousOn : ContinuousOn reading (host ×ˢ univ)
  positive : ∀ x ∈ guard, ∀ k, 0 < reading (x, k)

private theorem windowReserve {X : Type u} {K : Type v} [PseudoMetricSpace X]
    [TopologicalSpace K] [CompactSpace K] (w : Window X K) :
    ∃ m > 0, ∃ r > 0, ∀ x ∈ w.guard, ∀ y : X, dist y x ≤ r →
      y ∈ w.host ∧ ∀ k : K, m < w.reading (y, k) := by
  have hcompact : IsCompact (w.guard ×ˢ (univ : Set K)) :=
    w.compact_guard.prod isCompact_univ
  have hcont : ContinuousOn w.reading (w.guard ×ˢ (univ : Set K)) :=
    w.continuousOn.mono (fun _ hz => ⟨w.guard_subset hz.1, hz.2⟩)
  obtain ⟨a, ha, hfloor⟩ := hcompact.exists_forall_le' (a := (0 : ℝ)) hcont
    (fun z hz => w.positive z.1 hz.1 z.2)
  let good : Set (X × K) := (w.host ×ˢ univ) ∩ w.reading ⁻¹' Ioi (a / 2)
  have hgood : IsOpen good :=
    w.continuousOn.isOpen_inter_preimage (w.open_host.prod isOpen_univ) isOpen_Ioi
  let safe : Set X := w.host ∩ {x | ∀ k : K, (x, k) ∈ good}
  have hopen : IsOpen safe :=
    w.open_host.inter (Stress.Phase1.compactMarkedConditionOpen hgood)
  have hsub : w.guard ⊆ safe := by
    intro x hx
    refine ⟨w.guard_subset hx, fun k => ⟨⟨w.guard_subset hx, mem_univ k⟩, ?_⟩⟩
    exact (half_lt_self ha).trans_le (hfloor (x, k) ⟨hx, mem_univ k⟩)
  obtain ⟨r, hr, hbuffer⟩ := w.compact_guard.exists_cthickening_subset_open hopen hsub
  refine ⟨a / 2, half_pos ha, r, hr, ?_⟩
  intro x hx y hy
  have hsafe := hbuffer (Metric.mem_cthickening_of_dist_le y x r w.guard hx hy)
  exact ⟨hsafe.1, fun k => (hsafe.2 k).2⟩

/-- One positive floor and one positive radius for the entire finite menu,
followed by universal quantification over actual records, perturbations and
marks. The parameter and mark spaces can vary with the window. Empty menus,
empty guards and empty mark fibers are allowed. -/
theorem finiteWindowReserve {ι : Type w} [Finite ι] {X : ι → Type u} {K : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] (windows : ∀ i, Window (X i) (K i)) :
    ∃ m > 0, ∃ r > 0, ∀ i, ∀ x ∈ (windows i).guard, ∀ y : X i,
      dist y x ≤ r → y ∈ (windows i).host ∧ ∀ k : K i, m < (windows i).reading (y, k) := by
  classical
  choose margin hm radius hr hwindow using fun i => windowReserve (windows i)
  have common (v : ι → ℝ) (hv : ∀ i, 0 < v i) : ∃ c > 0, ∀ i, c ≤ v i := by
    have hc := (Set.finite_range v).isCompact
    obtain ⟨c, hpos, hle⟩ := hc.exists_forall_le' (f := id) (a := (0 : ℝ))
      continuousOn_id (by rintro _ ⟨i, rfl⟩; exact hv i)
    exact ⟨c, hpos, fun i => hle (v i) ⟨i, rfl⟩⟩
  obtain ⟨m, hmpos, hmsmall⟩ := common margin hm
  obtain ⟨r, hrpos, hrsmall⟩ := common radius hr
  refine ⟨m, hmpos, r, hrpos, ?_⟩
  intro i x hx y hy
  obtain ⟨hhost, hmarks⟩ := hwindow i x hx y (hy.trans (hrsmall i))
  exact ⟨hhost, fun k => (hmsmall i).trans_lt (hmarks k)⟩

/-- Split the common record-space reserve between the H7 installation error
and subsequent drift. The actual installed record need only be close to
the compact model guard. In the application `C` bounds the low-data drift,
including the low smoothing norm if used. Both budgets precede the choice
of the installed and moving records. -/
theorem finiteWindowReserve_of_drift {ι : Type w} [Finite ι] {X : ι → Type u} {K : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] (windows : ∀ i, Window (X i) (K i))
    (C : ℝ) (hC : 0 < C) :
    ∃ m > 0, ∃ η > 0, ∃ ρ > 0, ρ ≤ 1 ∧ ∀ i, ∀ x ∈ (windows i).guard,
      ∀ installed : X i, dist installed x ≤ η → ∀ moving : X i,
      ∀ size : ℝ, size ≤ ρ → dist moving installed ≤ C * size →
        moving ∈ (windows i).host ∧ ∀ k : K i, m < (windows i).reading (moving, k) := by
  obtain ⟨m, hm, r, hr, hmenu⟩ := finiteWindowReserve windows
  let η := r / 2
  have hη : 0 < η := half_pos hr
  let ρ := min 1 (η / C)
  refine ⟨m, hm, η, hη, ρ, lt_min zero_lt_one (div_pos hη hC), min_le_left _ _, ?_⟩
  intro i x hx installed hinstall moving size hsize hdrift
  have hmove : dist moving installed ≤ η := calc
    dist moving installed ≤ C * size := hdrift
    _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left (hsize.trans (min_le_right _ _)) hC.le
    _ = η := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  apply hmenu i x hx moving
  calc
    dist moving x ≤ dist moving installed + dist installed x := dist_triangle ..
    _ ≤ η + η := add_le_add hmove hinstall
    _ = r := add_halves r

#print axioms finiteWindowReserve
#print axioms finiteWindowReserve_of_drift

end CriticalEmbedding.Installation.UniformMargins
