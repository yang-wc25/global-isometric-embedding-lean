import CriticalEmbedding.NewBatch07.Sublevel.FiniteCover

/-!
# A common small-threshold estimate for a mixed-order menu

Order-zero readings exclude points below their strict value floor. Every
remaining point is covered by at least one positive-order window, and the
original real function is used on each window. No disjointness or measurability
is needed for finite outer-measure subadditivity.
-/

open Set MeasureTheory

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- The value-floor argument on an arbitrary window. For an interval of
real numbers this tests exactly the set in
`intervalSublevel_eq_empty_of_value_floor`. -/
theorem setSublevel_eq_empty_of_value_floor {X : Type*} {W : Set X} {f : X → ℝ}
    {c t : ℝ} (hfloor : ∀ x ∈ W, c ≤ |f x|) (ht : t < c) :
    {x ∈ W | |f x| ≤ t} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (not_le_of_gt ht) ((hfloor x hx.1).trans hx.2)

/-- A finite cover may contain zero-order windows only, positive-order windows
only, both kinds, or no windows. The common exponent has positive denominator
even if the positive-order part is empty. Constants for those windows are
independent of the tested threshold. -/
theorem exists_mixed_menu_sublevel_bound
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (K : Set X) (window : ι → Set X) (order : ι → ℕ) (coeff : ι → ℝ) (f : X → ℝ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcover : K ⊆ ⋃ i ∈ s, window i)
    (hzero : ∀ i ∈ s, order i = 0 → ∀ x ∈ window i, c ≤ |f x|)
    (hcoeff : ∀ i ∈ s, 0 < order i → 0 ≤ coeff i)
    (hpositive : ∀ i ∈ s, 0 < order i → ∀ t : ℝ, 0 < t → t < T →
      μ {x ∈ window i | |f x| ≤ t} ≤ ENNReal.ofReal (coeff i * t ^ ((order i : ℝ)⁻¹))) :
    ∃ (C ε : ℝ) (A : ℕ), 0 ≤ C ∧ 0 < ε ∧ 0 < A ∧ (∀ i ∈ s, order i ≤ A) ∧
      ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  classical
  let pos := s.filter fun i => 0 < order i
  let A := max 1 (s.sup order)
  have hA (i : ι) (hi : i ∈ s) : order i ≤ A :=
    (Finset.le_sup hi).trans (le_max_right _ _)
  have nonneg (i : ι) (hi : i ∈ pos) : 0 ≤ coeff i := by
    obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
    exact hcoeff i his ha
  refine ⟨∑ i ∈ pos, coeff i, min 1 (min c T), A,
    Finset.sum_nonneg nonneg, lt_min zero_lt_one (lt_min hc hT),
    Nat.zero_lt_one.trans_le (le_max_left _ _), hA, ?_⟩
  intro t ht hsmall
  have ht1 := hsmall.trans_le (min_le_left _ _)
  have ht' := hsmall.trans_le (min_le_right _ _)
  have htc := ht'.trans_le (min_le_left _ _)
  have htT := ht'.trans_le (min_le_right _ _)
  let S (i : ι) := {x ∈ window i | |f x| ≤ t}
  have hsub : {x ∈ K | |f x| ≤ t} ⊆ ⋃ i ∈ pos, S i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx.1)
    have hm : x ∈ S i := ⟨hxi, hx.2⟩
    have ha : 0 < order i := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hnone : S i = ∅ := setSublevel_eq_empty_of_value_floor (hzero i hi hz) htc
      exact (Set.notMem_empty x) (hnone ▸ hm)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩, hm⟩
  apply (measure_mono hsub).trans
  have orders (i : ι) (hi : i ∈ pos) : 0 < order i ∧ order i ≤ A := by
    obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
    exact ⟨ha, hA i his⟩
  apply measure_finite_biUnion_le_max_order μ pos S coeff order nonneg orders ht ht1.le
  intro i hi
  obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
  exact hpositive i his ha t ht htT

/-- In a finite family of real intervals all the local measure estimates are
produced from the actual derivatives of the same function. Different intervals
may elect different orders, including zero. -/
theorem exists_mixed_interval_sublevel_bound
    {ι : Type*} (s : Finset ι) (K : Set ℝ) (lo hi : ι → ℝ) (order : ι → ℕ) (f : ℝ → ℝ)
    {c : ℝ} (hc : 0 < c) (hcover : K ⊆ ⋃ i ∈ s, Icc (lo i) (hi i))
    (hsmooth : ∀ i ∈ s, 0 < order i → ∀ x ∈ Icc (lo i) (hi i),
      ContDiffAt ℝ (order i) f x)
    (hfloor : ∀ i ∈ s, ∀ x ∈ Icc (lo i) (hi i), c ≤ |iteratedDeriv (order i) f x|) :
    ∃ (C ε : ℝ) (A : ℕ), 0 ≤ C ∧ 0 < ε ∧ 0 < A ∧ (∀ i ∈ s, order i ≤ A) ∧
      ∀ t : ℝ, 0 < t → t < ε →
        volume {x ∈ K | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  apply exists_mixed_menu_sublevel_bound volume s K (fun i => Icc (lo i) (hi i)) order
    (fun i => sublevelConstant (order i) c) f hc zero_lt_one hcover
  · intro i hiS ha x hx
    simpa only [ha, iteratedDeriv_zero] using hfloor i hiS x hx
  · exact fun _ _ ha => (sublevelConstant_pos ha hc).le
  · intro i hiS ha t ht _
    exact volume_intervalSublevel_le_constant_mul_rpow ha hc ht.le
      (hsmooth i hiS ha) (hfloor i hiS)

end CriticalEmbedding.NewBatch07.Sublevel
