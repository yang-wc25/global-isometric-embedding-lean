import CriticalEmbedding.NewBatch07.Sublevel.FiniteMenu
import Mathlib.Topology.Order.Compact

/-! Uniform sublevel estimates for a family on a compact product of
parameters and marks. All constants are chosen before either the parameter
or the threshold is tested. -/

open Set MeasureTheory
open scoped Topology

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- Rectangular windows may be active for only some parameters. The sum
includes every positive-order coefficient in the elected finite menu. The
same numerical witnesses therefore work for all parameters. Empty menus
and menus containing zero orders only have total coefficient zero. -/
theorem exists_parametric_finite_menu_bound
    {P X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (P₀ : Set P) (K : Set X) (V : ι → Set P) (W : ι → Set X)
    (order : ι → ℕ) (coeff : ι → ℝ) (f : P → X → ℝ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcover : P₀ ×ˢ K ⊆ ⋃ i ∈ s, V i ×ˢ W i)
    (hzero : ∀ i ∈ s, order i = 0 → ∀ p ∈ V i, p ∈ P₀ → ∀ x ∈ W i, c ≤ |f p x|)
    (hcoeff : ∀ i ∈ s, 0 < order i → 0 ≤ coeff i)
    (hpositive : ∀ i ∈ s, 0 < order i → ∀ p ∈ V i, p ∈ P₀ → ∀ t : ℝ, 0 < t → t < T →
      μ {x ∈ W i | |f p x| ≤ t} ≤ ENNReal.ofReal (coeff i * t ^ ((order i : ℝ)⁻¹))) :
    ∃ (C ε : ℝ) (A : ℕ), (C = ∑ i ∈ s.filter (fun i => 0 < order i), coeff i) ∧
      ε = min 1 (min c T) ∧ A = max 1 (s.sup order) ∧
      0 ≤ C ∧ 0 < ε ∧ 0 < A ∧ ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f p x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  classical
  let pos := s.filter fun i => 0 < order i
  let A := max 1 (s.sup order)
  have hA (i : ι) (hi : i ∈ s) : order i ≤ A :=
    (Finset.le_sup hi).trans (le_max_right _ _)
  have hnonneg (i : ι) (hi : i ∈ pos) : 0 ≤ coeff i := by
    obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
    exact hcoeff i his ha
  have orders (i : ι) (hi : i ∈ pos) : 0 < order i ∧ order i ≤ A := by
    obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
    exact ⟨ha, hA i his⟩
  refine ⟨∑ i ∈ pos, coeff i, min 1 (min c T), A, rfl, rfl, rfl, Finset.sum_nonneg hnonneg,
    lt_min zero_lt_one (lt_min hc hT), Nat.zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro p hp t ht hsmall
  have ht1 := hsmall.trans_le (min_le_left _ _)
  have ht' := hsmall.trans_le (min_le_right _ _)
  have htc := ht'.trans_le (min_le_left _ _)
  have htT := ht'.trans_le (min_le_right _ _)
  let S (i : ι) : Set X := if p ∈ V i then {x ∈ W i | |f p x| ≤ t} else ∅
  have hsub : {x ∈ K | |f p x| ≤ t} ⊆ ⋃ i ∈ pos, S i := by
    intro x hx
    obtain ⟨i, hi, hwin⟩ := mem_iUnion₂.mp (hcover (show (p, x) ∈ P₀ ×ˢ K from ⟨hp, hx.1⟩))
    have hmem : x ∈ {y ∈ W i | |f p y| ≤ t} := ⟨hwin.2, hx.2⟩
    have ha : 0 < order i := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hnone := setSublevel_eq_empty_of_value_floor (hzero i hi hz p hwin.1 hp) htc
      exact Set.notMem_empty x (hnone ▸ hmem)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩, by simpa [S, hwin.1] using hmem⟩
  apply (measure_mono hsub).trans
  apply measure_finite_biUnion_le_max_order μ pos S coeff order hnonneg orders ht ht1.le
  intro i hi
  obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
  by_cases hactive : p ∈ V i
  · simpa only [S, ite_eq_left hactive] using hpositive i his ha p hactive hp t ht htT
  · simp [S, hactive]

/-- Neighborhoods, orders and coefficients initially vary with each point
of the parameter/mark product. Compactness produces one finite menu, then
one coefficient, threshold and positive maximum order for the entire family.
The local estimates may assume measurability only at parameters in the guard. -/
theorem exists_uniform_sublevel_of_local_witnesses
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (P₀ : Set P) (K : Set X) (hP : IsCompact P₀) (hK : IsCompact K)
    (f : P → X → ℝ)
    (hlocal : ∀ p ∈ P₀, ∀ x ∈ K, ∃ (V : Set P) (S : Set X) (a : ℕ) (c D : ℝ),
      V ∈ 𝓝 p ∧ S ∈ 𝓝 x ∧ 0 < c ∧ 0 ≤ D ∧
      (a = 0 → ∀ q ∈ V, ∀ y ∈ S, c ≤ |f q y|) ∧
      (0 < a → ∀ q ∈ V, q ∈ P₀ → ∀ t : ℝ, 0 < t →
        μ {y ∈ S | |f q y| ≤ t} ≤ ENNReal.ofReal (D * t ^ ((a : ℝ)⁻¹)))) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧ ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
      μ {x ∈ K | |f p x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  classical
  let I := ↥(P₀ ×ˢ K)
  choose V S a c D hV hS hc hD hzero hpos using
    fun z : I => hlocal z.1.1 z.2.1 z.1.2 z.2.2
  let U (z : I) := interior (V z) ×ˢ interior (S z)
  have hopen (z : I) : IsOpen (U z) := isOpen_interior.prod isOpen_interior
  have hcover : P₀ ×ˢ K ⊆ ⋃ z : I, U z := by
    intro z hz
    let i : I := ⟨z, hz⟩
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (hV i),
      mem_interior_iff_mem_nhds.mpr (hS i)⟩
  obtain ⟨s, hs⟩ := (hP.prod hK).elim_finite_subcover U hopen hcover
  have hrect : P₀ ×ˢ K ⊆ ⋃ i ∈ s, V i ×ˢ S i := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion₂.mpr ⟨i, hi, interior_subset hzi.1, interior_subset hzi.2⟩
  have hsmall : IsCompact (c '' (s : Set I)) := (s.finite_toSet.image c).isCompact
  obtain ⟨m, hm, hfloor⟩ := hsmall.exists_forall_le' (a := (0 : ℝ)) (f := id)
    continuousOn_id (by rintro _ ⟨i, _, rfl⟩; exact hc i)
  obtain ⟨C, ε, A, _, _, _, _, hε, hA, h⟩ := exists_parametric_finite_menu_bound
    μ s P₀ K V S a D f hm zero_lt_one hrect
    (fun i hi hz p hp _ x hx => (hfloor (c i) ⟨i, hi, rfl⟩).trans (hzero i hz p hp x hx))
    (fun i _ _ => hD i) (fun i _ ha p hp hp₀ t ht _ => hpos i ha p hp hp₀ t ht)
  refine ⟨max 1 C, ε, A, zero_lt_one.trans_le (le_max_left _ _), hε, hA, ?_⟩
  intro p hp t ht htε
  exact (h p hp t ht htε).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)))

end CriticalEmbedding.NewBatch07.Sublevel
