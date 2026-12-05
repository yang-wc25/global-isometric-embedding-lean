import CriticalEmbedding.NewBatch07.Sublevel.Interpolation
import CriticalEmbedding.NewBatch07.Sublevel.DifferenceBound
import CriticalEmbedding.NewBatch07.Sublevel.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A real derivative floor bounds an actual sublevel set

The derivative, the values tested at interpolation nodes, and the sublevel set
all come from the same function. The constant is deliberately coarse: the
exponent, uniformity and absence of a measurability assumption are what the
angular application needs.
-/

open Set MeasureTheory
open scoped BigOperators

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- The genuine sublevel set on one closed real section. -/
def intervalSublevel (f : ℝ → ℝ) (lo hi t : ℝ) : Set ℝ :=
  {x | x ∈ Icc lo hi ∧ |f x| ≤ t}

/-- An explicit scale inequality excludes `a + 1` separated small-value nodes. -/
theorem no_separated_intervalSublevel_nodes
    {a : ℕ} {lo hi c t δ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |iteratedDeriv a f z|)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hgap : (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t < c * δ ^ a) :
    ¬ ∃ x : Fin (a + 1) → ℝ,
      (∀ i, x i ∈ intervalSublevel f lo hi t) ∧ Function.Injective x ∧
      Pairwise (fun i j => δ ≤ |x i - x j|) := by
  rintro ⟨x, hx, hxi, hsep⟩
  obtain ⟨e, he⟩ := exists_perm_strictMono_nodes x hxi
  obtain ⟨z, hz, hderiv⟩ := exists_iteratedDeriv_eq_factorial_sum
    (x ∘ e) he (fun i => (hx (e i)).1) hf
  have hsep' : Pairwise fun i j => δ ≤ |(x ∘ e) i - (x ∘ e) j| := by
    intro i j hij
    exact hsep (e.injective.ne hij)
  have hbound := abs_factorial_mul_dividedDifference_le
    (x ∘ e) (fun i => f ((x ∘ e) i)) hδ ht hsep' (fun i => (hx (e i)).2)
  have hle : c ≤ (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / δ ^ a := by
    rw [← hderiv] at hbound
    exact (hfloor z hz).trans hbound
  exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hδ a)).mp hle)) hgap

/-- The scale form has no real powers and also handles order zero when its
strict scale inequality is satisfied. -/
theorem volume_intervalSublevel_le_of_scale
    {a : ℕ} {lo hi c t δ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |iteratedDeriv a f z|)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hgap : (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t < c * δ ^ a) :
    volume (intervalSublevel f lo hi t) ≤ ENNReal.ofReal (2 * (a : ℝ) * δ) :=
  volume_le_of_no_separated_nodes hδ.le
    (no_separated_intervalSublevel_nodes hf hfloor hδ ht hgap)

/-- A positive derivative floor gives a uniform broad sublevel estimate of
exponent `1/a` for each positive derivative order and positive threshold. -/
theorem volume_intervalSublevel_le_rpow
    {a : ℕ} (ha : 0 < a) {lo hi c t : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (ht : 0 < t)
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |iteratedDeriv a f z|) :
    volume (intervalSublevel f lo hi t) ≤
      ENNReal.ofReal (2 * (a : ℝ) *
        (2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c) ^ ((a : ℝ)⁻¹)) := by
  let q : ℝ := 2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c
  have hfact : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : (q ^ ((a : ℝ)⁻¹)) ^ a = q :=
    Real.rpow_inv_natCast_pow hq.le ha.ne'
  apply volume_intervalSublevel_le_of_scale hf hfloor (Real.rpow_pos_of_pos hq _) ht.le
  rw [hp]
  dsimp [q]
  have heq : c * (2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c) =
      2 * ((a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t) := by
    field_simp
  rw [heq]
  have hp0 : 0 < (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t := by positivity
  linarith

/-- A zero-order witness empties a sublevel below its strict floor. -/
theorem intervalSublevel_eq_empty_of_value_floor
    {lo hi c t : ℝ} {f : ℝ → ℝ}
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |f z|) (ht : t < c) :
    intervalSublevel f lo hi t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (not_le_of_gt ht) ((hfloor x hx.1).trans hx.2)

/-- The zero set is null. This uses the zero-radius packing theorem, so no
limit passage or measurability of the set is needed. -/
theorem volume_intervalSublevel_zero
    {a : ℕ} {lo hi c : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |iteratedDeriv a f z|) :
    volume (intervalSublevel f lo hi 0) = 0 := by
  have hno : ¬ ∃ x : Fin (a + 1) → ℝ,
      (∀ i, x i ∈ intervalSublevel f lo hi 0) ∧ Function.Injective x ∧
      Pairwise (fun i j => (0 : ℝ) ≤ |x i - x j|) := by
    rintro ⟨x, hx, hxi, _⟩
    obtain ⟨e, he⟩ := exists_perm_strictMono_nodes x hxi
    obtain ⟨z, hz, hzero⟩ := exists_iteratedDeriv_eq_zero_of_nodes
      (x ∘ e) he (fun i => (hx (e i)).1) hf
      (fun i => abs_nonpos_iff.mp (hx (e i)).2)
    have hbad : c ≤ 0 := by simpa [hzero] using hfloor z hz
    exact (not_le_of_gt hc) hbad
  have h := volume_le_of_no_separated_nodes (δ := 0) le_rfl hno
  simpa using h

/-- The power estimate includes the zero threshold without an exception. -/
theorem volume_intervalSublevel_le_rpow_nonneg
    {a : ℕ} (ha : 0 < a) {lo hi c t : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |iteratedDeriv a f z|) :
    volume (intervalSublevel f lo hi t) ≤
      ENNReal.ofReal (2 * (a : ℝ) *
        (2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c) ^ ((a : ℝ)⁻¹)) := by
  rcases eq_or_lt_of_le ht with ht | ht
  · subst t
    rw [volume_intervalSublevel_zero hc hf hfloor]
    exact zero_le
  · exact volume_intervalSublevel_le_rpow ha hc ht hf hfloor

/-- A constant depending only on the derivative order and its positive floor. -/
noncomputable def sublevelConstant (a : ℕ) (c : ℝ) : ℝ :=
  2 * (a : ℝ) * (2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) / c) ^ ((a : ℝ)⁻¹)

theorem sublevelConstant_pos {a : ℕ} (ha : 0 < a) {c : ℝ} (hc : 0 < c) :
    0 < sublevelConstant a c := by
  have hfact : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  unfold sublevelConstant
  positivity

/-- The usual `C * t^(1/a)` form, with a common constant for every function
and interval sharing the stated order and derivative floor. -/
theorem volume_intervalSublevel_le_constant_mul_rpow
    {a : ℕ} (ha : 0 < a) {lo hi c t : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hfloor : ∀ z ∈ Icc lo hi, c ≤ |iteratedDeriv a f z|) :
    volume (intervalSublevel f lo hi t) ≤
      ENNReal.ofReal (sublevelConstant a c * t ^ ((a : ℝ)⁻¹)) := by
  have hbase : 0 ≤ 2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) / c := by positivity
  have h := volume_intervalSublevel_le_rpow_nonneg ha hc ht hf hfloor
  have heq : 2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c =
      (2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) / c) * t := by ring
  rw [heq, Real.mul_rpow hbase ht] at h
  simpa only [sublevelConstant, mul_assoc] using h

end CriticalEmbedding.NewBatch07.Sublevel
