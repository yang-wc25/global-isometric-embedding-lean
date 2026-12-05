module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Order.Compact

/-! Finite directional and order menus from pointwise nonzero angular readings. -/

@[expose] public section

open Set

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- A point may choose its own index from an arbitrary family of continuous
readings on open hosts. On a compact guard finitely many of the same indices
suffice, with one positive threshold on open witness sets. The compact guard
and the full index set may be empty. -/
theorem exists_finite_open_witness_cover {X ι : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (host : ι → Set X) (v : ι → X → ℝ)
    (ho : ∀ i, IsOpen (host i)) (hv : ∀ i, ContinuousOn (v i) (host i))
    (hpoint : ∀ x ∈ K, ∃ i, x ∈ host i ∧ v i x ≠ 0) :
    ∃ (s : Finset ι) (c : ℝ), 0 < c ∧
      (∀ i, IsOpen (host i ∩ {x | c < |v i x|})) ∧
      K ⊆ ⋃ i ∈ s, host i ∩ {x | c < |v i x|} := by
  classical
  let good (i : ι) (b : ℝ) := host i ∩ {x | b < |v i x|}
  have hopen (i : ι) (b : ℝ) : IsOpen (good i b) :=
    (hv i).abs.isOpen_inter_preimage (ho i) isOpen_Ioi
  let I := ι × Ioi (0 : ℝ)
  let U (j : I) := good j.1 j.2
  have hcover : K ⊆ ⋃ j : I, U j := by
    intro x hx
    obtain ⟨i, hi, hne⟩ := hpoint x hx
    have hp := abs_pos.mpr hne
    exact mem_iUnion.mpr ⟨(i, ⟨|v i x| / 2, half_pos hp⟩), hi, half_lt_self hp⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun j => hopen j.1 j.2) hcover
  let threshold (j : I) : ℝ := j.2
  have hcompact : IsCompact (threshold '' (t : Set I)) :=
    (t.finite_toSet.image threshold).isCompact
  obtain ⟨c, hc, hmin⟩ := hcompact.exists_forall_le' (f := id) (a := (0 : ℝ))
    continuousOn_id (by rintro _ ⟨j, _, rfl⟩; exact j.2.property)
  refine ⟨t.image Prod.fst, c, hc, (fun i => hopen i c), ?_⟩
  intro x hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ht hx)
  have hle : c ≤ (j.2 : ℝ) := hmin (threshold j) ⟨j, hj, rfl⟩
  exact mem_iUnion₂.mpr ⟨j.1, Finset.mem_image_of_mem Prod.fst hj, hxj.1, hle.trans_lt hxj.2⟩

/-- Applied to actual ray derivatives the elected menu bounds both the order
and the positive derivative floor on the same ambient-open windows. Order zero
enters as an ordinary candidate; the direction set can be infinite. -/
theorem exists_finite_angular_order_menu {X D : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (host : ℕ × D → Set X)
    (ray : D → X → ℝ → ℝ) (ho : ∀ j, IsOpen (host j))
    (hv : ∀ j, ContinuousOn (fun x => iteratedDeriv j.1 (ray j.2 x) 0) (host j))
    (hn : ∀ x ∈ K, ∃ j : ℕ × D,
      x ∈ host j ∧ iteratedDeriv j.1 (ray j.2 x) 0 ≠ 0) :
    ∃ (s : Finset (ℕ × D)) (A : ℕ) (c : ℝ), 0 < c ∧
      (∀ j ∈ s, j.1 ≤ A) ∧
      (∀ j : ℕ × D, IsOpen (host j ∩ {x | c < |iteratedDeriv j.1 (ray j.2 x) 0|})) ∧
      K ⊆ ⋃ j ∈ s, host j ∩ {x | c < |iteratedDeriv j.1 (ray j.2 x) 0|} := by
  obtain ⟨s, c, hc, hopen, hcover⟩ := exists_finite_open_witness_cover hK host
    (fun j x => iteratedDeriv j.1 (ray j.2 x) 0) ho hv hn
  exact ⟨s, s.sup Prod.fst, c, hc, fun _ hj => Finset.le_sup hj, hopen, hcover⟩

end CriticalEmbedding.NewBatch07.Sublevel
