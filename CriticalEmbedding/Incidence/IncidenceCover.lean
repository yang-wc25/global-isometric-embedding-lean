import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Finset.Powerset

/-!
# Finite covers and closed buffers for incidence sites

The compact set under consideration can be empty. A forbidden tuple can
contain an empty core. The same strictly positive radius works for every
listed tuple and every prescribed open buffer (manuscript lines 668–715).
-/

namespace CriticalEmbedding.Incidence

open Set Metric

variable {X ι : Type*} [MetricSpace X]

/-- A finite set of centers in a compact set covers it by open balls of one
radius. The concentric closed balls of twice that radius fit in individual
members of the original open cover. Labels can repeat. -/
theorem exists_finite_buffered_ball_cover (Z : Set X) (hZ : IsCompact Z)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (cover : Z ⊆ ⋃ i, U i) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset Z, ∃ label : Z → ι,
      (Z ⊆ ⋃ z ∈ centers, ball (z : X) r) ∧
        ∀ z ∈ centers, closedBall (z : X) (2 * r) ⊆ U (label z) := by
  classical
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hZ hU cover
  have hlabel : ∀ z : Z, ∃ i, ball (z : X) δ ⊆ U i := fun z => hball z z.property
  choose label hlabel using hlabel
  let r : ℝ := (δ / 2) / 2
  have hr : 0 < r := half_pos (half_pos hδ)
  have hlarge : 2 * r < δ := calc
    2 * r = r + r := two_mul r
    _ = δ / 2 := add_halves (δ / 2)
    _ < δ := half_lt_self hδ
  have hsmall : Z ⊆ ⋃ z : Z, ball (z : X) r := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr⟩
  obtain ⟨centers, hcenters⟩ :=
    hZ.elim_finite_subcover (fun z : Z => ball (z : X) r) (fun _ => isOpen_ball) hsmall
  refine ⟨r, hr, centers, label, hcenters, ?_⟩
  intro z _
  exact (closedBall_subset_ball hlarge).trans (hlabel z)

/-- A finite shrinking by compact cores, with the original labels retained
even when several balls use the same label. Their interiors relative to
the test set cover it. In particular, any same-color disjointness already
present for the original relative open sets passes to these cores. -/
theorem exists_finite_compact_cores (Z : Set X) (hZ : IsCompact Z)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (cover : Z ⊆ ⋃ i, U i) :
    ∃ labels : Finset ι, ∃ core : ι → Set X,
      (∀ i, IsCompact (core i) ∧ core i ⊆ Z ∩ U i) ∧
      (∀ x ∈ Z, ∃ i ∈ labels, ∃ O : Set X,
        IsOpen O ∧ x ∈ O ∧ Z ∩ O ⊆ core i) := by
  classical
  obtain ⟨r, hr, centers, label, hcover, hbuffer⟩ :=
    exists_finite_buffered_ball_cover Z hZ U hU cover
  let group (i : ι) := centers.filter (fun z => label z = i)
  let core (i : ι) : Set X := Z ∩ ⋃ z ∈ group i, closedBall (z : X) r
  have hle : r ≤ 2 * r := by
    rw [two_mul]
    exact le_add_of_nonneg_right hr.le
  refine ⟨centers.image label, core, ?_, ?_⟩
  · intro i
    refine ⟨hZ.inter_right (isClosed_biUnion_finset (fun _ _ => isClosed_closedBall)), ?_⟩
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx.2
    obtain ⟨hzGroup, hball⟩ := mem_iUnion.mp hz
    obtain ⟨hzCenters, hzi⟩ := Finset.mem_filter.mp hzGroup
    refine ⟨hx.1, ?_⟩
    rw [← hzi]
    exact hbuffer z hzCenters (closedBall_subset_closedBall hle hball)
  · intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hzCenters, hzBall⟩ := mem_iUnion.mp hz
    refine ⟨label z, Finset.mem_image_of_mem label hzCenters, ball (z : X) r,
      isOpen_ball, hzBall, ?_⟩
    intro y hy
    have hzGroup : z ∈ group (label z) := Finset.mem_filter.mpr ⟨hzCenters, rfl⟩
    exact ⟨hy.1, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzGroup, ball_subset_closedBall hy.2⟩⟩⟩

/-- With a finite family of positive radius bounds one can enforce all the
corresponding downward-closed conditions simultaneously. -/
private theorem exists_common_radius {κ : Type*} (keys : Finset κ)
    (P : κ → ℝ → Prop)
    (mono : ∀ i a b, a ≤ b → P i b → P i a)
    (each : ∀ i ∈ keys, ∃ r : ℝ, 0 < r ∧ P i r) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ keys, P i r := by
  classical
  induction keys using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i keys hi ih =>
    obtain ⟨a, ha, hia⟩ := each i (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hkeys⟩ := ih fun j hj => each j (Finset.mem_insert_of_mem hj)
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      exact mono i _ _ (min_le_left _ _) hia
    · exact mono j _ _ (min_le_right _ _) (hkeys j hj)

/-- If no point of a compact test set belongs to all the named closed cores
in one forbidden family, the same holds for a positive closed thickening
of every core. No nonemptiness hypothesis on a core is needed. -/
theorem exists_forbidden_family_radius (Z : Set X) (hZ : IsCompact Z)
    (K : ι → Set X) (hK : ∀ i, IsClosed (K i)) (f : Finset ι)
    (hmiss : ∀ x ∈ Z, ∃ i ∈ f, x ∉ K i) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Z, ∃ i ∈ f, x ∉ cthickening r (K i) := by
  classical
  have cover : Z ⊆ ⋃ i : {j // j ∈ f}, (K i.val)ᶜ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hmiss x hx
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric hZ (fun i : {j // j ∈ f} => (hK i).isOpen_compl) cover
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hball x hx
  refine ⟨i.val, i.property, ?_⟩
  intro hnear
  have hnear' := cthickening_subset_thickening' hδ (half_lt_self hδ) (K i.val) hnear
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hnear'
  exact hi (mem_ball.mpr (dist_comm x y ▸ hxy)) hy

/-- One radius simultaneously preserves all forbidden intersections on the
compact test set and places each protected closed thickening inside its
prescribed open buffer. On a compact material manifold take the test set
to be the entire space. Every conclusion also holds at smaller radii. -/
theorem exists_common_incidence_thickening (Z : Set X) (hZ : IsCompact Z)
    (K U : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (forbidden : Finset (Finset ι)) (protectedNames : Finset ι)
    (hmiss : ∀ f ∈ forbidden, ∀ x ∈ Z, ∃ i ∈ f, x ∉ K i)
    (hopen : ∀ i ∈ protectedNames, IsOpen (U i))
    (hbuffer : ∀ i ∈ protectedNames, K i ⊆ U i) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, s ≤ r →
      (∀ f ∈ forbidden, ∀ x ∈ Z, ∃ i ∈ f, x ∉ cthickening s (K i)) ∧
      (∀ i ∈ protectedNames, cthickening s (K i) ⊆ U i) := by
  have avoidMono (f : Finset ι) (a b : ℝ) (hab : a ≤ b)
      (hf : ∀ x ∈ Z, ∃ i ∈ f, x ∉ cthickening b (K i)) :
      ∀ x ∈ Z, ∃ i ∈ f, x ∉ cthickening a (K i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hf x hx
    exact ⟨i, hi, fun h => hxi (cthickening_mono hab (K i) h)⟩
  obtain ⟨a, ha, havoid⟩ :=
    exists_common_radius forbidden
      (fun f r => ∀ x ∈ Z, ∃ i ∈ f, x ∉ cthickening r (K i)) avoidMono
      (fun f hf => exists_forbidden_family_radius Z hZ K (fun i => (hK i).isClosed) f (hmiss f hf))
  obtain ⟨b, hb, hinside⟩ :=
    exists_common_radius protectedNames (fun i r => cthickening r (K i) ⊆ U i)
      (fun i _ _ h hs => (cthickening_mono h (K i)).trans hs)
      (fun i hi => (hK i).exists_cthickening_subset_open (hopen i hi) (hbuffer i hi))
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro s hs
  exact ⟨fun f hf => avoidMono f _ _ (hs.trans (min_le_left _ _)) (havoid f hf),
    fun i hi => (cthickening_mono (hs.trans (min_le_right _ _)) (K i)).trans (hinside i hi)⟩

/-- On a compact ambient space, state preservation using the actual finite
intersections themselves. The same radius works for all smaller nested
buffers. An empty forbidden list imposes no conditions. -/
theorem exists_closed_buffers_preserving_intersections [CompactSpace X]
    (K U : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (forbidden : Finset (Finset ι)) (protectedNames : Finset ι)
    (hempty : ∀ f ∈ forbidden, (⋂ i ∈ f, K i) = ∅)
    (hopen : ∀ i ∈ protectedNames, IsOpen (U i))
    (hbuffer : ∀ i ∈ protectedNames, K i ⊆ U i) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, s ≤ r →
      (∀ f ∈ forbidden, (⋂ i ∈ f, cthickening s (K i)) = ∅) ∧
      (∀ i ∈ protectedNames, cthickening s (K i) ⊆ U i) := by
  classical
  have hmiss (f) (hf : f ∈ forbidden) (x : X) (_ : x ∈ (univ : Set X)) :
      ∃ i ∈ f, x ∉ K i := by
    by_contra! hall
    exact eq_empty_iff_forall_notMem.mp (hempty f hf) x
      (mem_iInter.mpr fun i => mem_iInter.mpr (hall i))
  obtain ⟨r, hr, good⟩ := exists_common_incidence_thickening univ isCompact_univ
    K U hK forbidden protectedNames hmiss hopen hbuffer
  refine ⟨r, hr, ?_⟩
  intro s hs
  obtain ⟨havoid, hinside⟩ := good s hs
  refine ⟨?_, hinside⟩
  intro f hf
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := havoid f hf x (mem_univ x)
  exact hxi (mem_iInter.mp (mem_iInter.mp hx i) hi)

/-- Names from a fixed inventory whose site cores contain the point. -/
noncomputable def activeCoreNames (names : Finset ι) (K : ι → Set X) (x : X) : Finset ι := by
  classical
  exact names.filter fun i => x ∈ K i

/-- Thicken every core by the same radius while respecting a bound on the
combined cost of the active names. The cost may count the distinct lines in
a union of incident stars, so overlap need not be counted twice. -/
theorem exists_incidence_thickening_preserving_cost
    (Z : Set X) (hZ : IsCompact Z) (names : Finset ι)
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (cost : Finset ι → ℕ) (hmono : Monotone cost) (budget : ℕ)
    (hbudget : ∀ x ∈ Z, cost (activeCoreNames names K x) ≤ budget) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, s ≤ r → ∀ x ∈ Z,
      cost (activeCoreNames names (fun i => cthickening s (K i)) x) ≤ budget := by
  classical
  let bad := names.powerset.filter fun f => budget < cost f
  have hmiss (f : Finset ι) (hf : f ∈ bad) (x : X) (hx : x ∈ Z) :
      ∃ i ∈ f, x ∉ K i := by
    obtain ⟨hsub, hexcess⟩ := Finset.mem_filter.mp hf
    by_contra! hall
    have hactive : f ⊆ activeCoreNames names K x := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hsub hi, hall i hi⟩
    exact (not_lt_of_ge ((hmono hactive).trans (hbudget x hx))) hexcess
  obtain ⟨r, hr, good⟩ := exists_common_incidence_thickening Z hZ K (fun _ => univ)
    hK bad ∅ hmiss (fun _ _ => isOpen_univ) (fun _ _ => subset_univ _)
  refine ⟨r, hr, ?_⟩
  intro s hs x hx
  let active := activeCoreNames names (fun i => cthickening s (K i)) x
  change cost active ≤ budget
  apply le_of_not_gt
  intro hcost
  have hsub : active ⊆ names := Finset.filter_subset _ _
  have hbad : active ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcost⟩
  obtain ⟨i, hi, hxi⟩ := (good s hs).1 active hbad x hx
  exact hxi (Finset.mem_filter.mp hi).2

/-- The three requirements used together on the ambient material space:
preserve the forbidden intersections, stay inside each open buffer, and
preserve the cost bound even at points outside the original loss locus.
All compact cores are contained in that locus before thickening. -/
theorem exists_uniform_site_buffers [CompactSpace X] (Z : Set X)
    (names : Finset ι) (K U : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hsite : ∀ i, K i ⊆ Z)
    (forbidden : Finset (Finset ι)) (protectedNames : Finset ι)
    (hempty : ∀ f ∈ forbidden, (⋂ i ∈ f, K i) = ∅)
    (hopen : ∀ i ∈ protectedNames, IsOpen (U i))
    (hbuffer : ∀ i ∈ protectedNames, K i ⊆ U i)
    (cost : Finset ι → ℕ) (hmono : Monotone cost) (budget : ℕ)
    (hzero : cost ∅ ≤ budget)
    (hbudget : ∀ x ∈ Z, cost (activeCoreNames names K x) ≤ budget) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, s ≤ r →
      (∀ f ∈ forbidden, (⋂ i ∈ f, cthickening s (K i)) = ∅) ∧
      (∀ i ∈ protectedNames, cthickening s (K i) ⊆ U i) ∧
      (∀ x : X, cost (activeCoreNames names (fun i => cthickening s (K i)) x) ≤ budget) := by
  classical
  have hglobal (x : X) (_ : x ∈ (univ : Set X)) :
      cost (activeCoreNames names K x) ≤ budget := by
    by_cases hx : x ∈ Z
    · exact hbudget x hx
    have he : activeCoreNames names K x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hx (hsite i (Finset.mem_filter.mp hi).2)
    rw [he]
    exact hzero
  obtain ⟨a, ha, buffered⟩ :=
    exists_closed_buffers_preserving_intersections K U hK forbidden protectedNames hempty hopen hbuffer
  obtain ⟨b, hb, priced⟩ := exists_incidence_thickening_preserving_cost
    univ isCompact_univ names K hK cost hmono budget hglobal
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro s hs
  obtain ⟨hempty', hinside⟩ := buffered s (hs.trans (min_le_left _ _))
  exact ⟨hempty', hinside, fun x => priced s (hs.trans (min_le_right _ _)) x (mem_univ x)⟩

end CriticalEmbedding.Incidence
