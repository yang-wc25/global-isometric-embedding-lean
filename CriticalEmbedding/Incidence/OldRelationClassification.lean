import CriticalEmbedding.Incidence.OldGraphSparsity
import CriticalEmbedding.Incidence.ShortNullReduction
import Mathlib.Tactic

/-!
# The old held relation away from its three named flags

Lines 367–385 of the prescribed-metric manuscript.  The two sides are the
retained lines and the points together with the isolates.  On the latter
vertices the inverse-shift matrix has a zero column.  An entry of this matrix
is `1 / c` on a retained edge and zero elsewhere.  This convention makes the
same formulas apply after deletion of a whole line star.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.OldClassification

open scoped BigOperators

variable {L A : Type*} [Fintype A]

/-- Two different lines have at most one common point. -/
def NoRectangle (r : L → A → ℝ) : Prop :=
  ∀ {i j a b}, i ≠ j → a ≠ b → r i a ≠ 0 → r i b ≠ 0 → r j a ≠ 0 → r j b ≠ 0 → False

/-- All mixed entries away from the diagonal of one side must vanish. -/
def AxisEquations {I : Type*} (u v : I → ℝ) : Prop :=
  ∀ i j, i ≠ j → u i * v j + u j * v i = 0

/-- Twice the actual residual line reading of the symmetric product. -/
def twiceReading (r : L → A → ℝ) (u v : L ⊕ A → ℝ) (i : L) : ℝ :=
  (2 * u (.inl i) + ∑ a, r i a * u (.inr a)) * v (.inl i) +
    u (.inl i) * ∑ a, r i a * v (.inr a)

/-- A partner contributes only allowed matrix entries and satisfies every
held line equation.  The two axis relations include pairs of isolated slots. -/
structure Partner (r : L → A → ℝ) (u v : L ⊕ A → ℝ) : Prop where
  lines : AxisEquations (fun i => u (.inl i)) (fun i => v (.inl i))
  points : AxisEquations (fun a => u (.inr a)) (fun a => v (.inr a))
  mixed : ∀ i a, r i a = 0 → u (.inl i) * v (.inr a) + u (.inr a) * v (.inl i) = 0
  reading : ∀ i, twiceReading r u v i = 0

/-- Exactly the three named flags: a singleton line, a cancelling pair on
one retained line, or a line and its two normalized negative leaves. -/
def Flag (r : L → A → ℝ) (u : L ⊕ A → ℝ) : Prop :=
  (∃ i, u (.inl i) ≠ 0 ∧ (∀ j, j ≠ i → u (.inl j) = 0) ∧ (∀ a, u (.inr a) = 0)) ∨
  ∃ i a b, a ≠ b ∧ u (.inr a) ≠ 0 ∧ u (.inr b) ≠ 0 ∧
    (∀ c, c ≠ a → c ≠ b → u (.inr c) = 0) ∧ r i a ≠ 0 ∧ r i b ≠ 0 ∧
    (((∀ j, u (.inl j) = 0) ∧ r i a * u (.inr a) + r i b * u (.inr b) = 0) ∨
      (u (.inl i) ≠ 0 ∧ (∀ j, j ≠ i → u (.inl j) = 0) ∧
        r i a * u (.inr a) = -u (.inl i) ∧ r i b * u (.inr b) = -u (.inl i)))

/-- A pivot recovers the whole partner from one scalar on the solution space. -/
def Determines (r : L → A → ℝ) (u : L ⊕ A → ℝ) (s : L ⊕ A) : Prop :=
  ∀ v, Partner r u v → v s = 0 → v = 0

private theorem axis_zero {I : Type*} {u v : I → ℝ} (h : AxisEquations u v)
    {i : I} (hi : u i ≠ 0) (hz : v i = 0) : ∀ j, v j = 0 := by
  intro j
  by_cases he : i = j
  · simpa [← he] using hz
  · have hj := h i j he
    rw [hz, mul_zero, add_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left hi

private theorem axis_outside {I : Type*} {u v : I → ℝ} (h : AxisEquations u v)
    {i j : I} (hi : u i ≠ 0) (hj : u j = 0) : v j = 0 := by
  have hd : i ≠ j := fun e => hi (e ▸ hj)
  have hh := h i j hd
  rw [hj, zero_mul, add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hi

private theorem axis_three {I : Type*} {u v : I → ℝ} (h : AxisEquations u v)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : u i ≠ 0) (hj : u j ≠ 0) (hk : u k ≠ 0) : ∀ t, v t = 0 := by
  apply axis_zero h hi
  have hzero : (2 * u j * u k) * v i = 0 := by
    linear_combination u k * h i j hij + u j * h i k hik - u i * h j k hjk
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hj) hk)

private theorem sum_one {I : Type*} [Fintype I] (f : I → ℝ) (a : I)
    (hz : ∀ c, c ≠ a → f c = 0) : ∑ c, f c = f a := by
  classical
  exact Finset.sum_eq_single a (fun c _ hc => hz c hc) (by simp)

private theorem sum_two {I : Type*} [Fintype I] (f : I → ℝ) (a b : I) (hab : a ≠ b)
    (hz : ∀ c, c ≠ a → c ≠ b → f c = 0) : ∑ c, f c = f a + f b := by
  classical
  have h : ∑ c ∈ ({a,b} : Finset I), f c = ∑ c, f c := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hz c hc.1 hc.2
  simpa [hab] using h.symm

private theorem both_zero {v : L ⊕ A → ℝ}
    (hl : ∀ i, v (.inl i) = 0) (hp : ∀ a, v (.inr a) = 0) : v = 0 := by
  funext t
  cases t with
  | inl i => exact hl i
  | inr a => exact hp a

/-- A nonedge joining the two supports ties their two axis parameters. -/
private theorem mixed_nonedge {r : L → A → ℝ} {u : L ⊕ A → ℝ}
    {i : L} {a : A} (hi : u (.inl i) ≠ 0) (ha : u (.inr a) ≠ 0)
    (hn : r i a = 0) : Determines r u (.inl i) := by
  intro v hv hz
  have h := hv.mixed i a hn
  rw [hz, mul_zero, add_zero] at h
  exact both_zero (axis_zero hv.lines hi hz)
    (axis_zero hv.points ha ((mul_eq_zero.mp h).resolve_left hi))

/-- If one point is the entire point support, its mixed reading is visible
at any incident line with nonzero line coordinate. -/
private theorem one_point_mixed {r : L → A → ℝ} {u : L ⊕ A → ℝ}
    {i : L} {a : A} (hi : u (.inl i) ≠ 0) (ha : u (.inr a) ≠ 0)
    (hone : ∀ b, b ≠ a → u (.inr b) = 0) (hedge : r i a ≠ 0) : Determines r u (.inl i) := by
  intro v hv hz
  have hvone (b : A) (hb : b ≠ a) := axis_outside hv.points ha (hone b hb)
  have hs := sum_one (fun b => r i b * v (.inr b)) a
    (fun b hb => by rw [hvone b hb, mul_zero])
  have h := hv.reading i
  rw [twiceReading, hz, mul_zero, zero_add, hs] at h
  have hzero : v (.inr a) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi)).resolve_left hedge
  exact both_zero (axis_zero hv.lines hi hz) (axis_zero hv.points ha hzero)

/-- The exact row at the center of a two-leaf star.  The first coefficient
is tested by varying the center.  The difference of the two weighted leaves
is tested by varying the opposite-ratio leaf pair. -/
private theorem two_points_mixed {r : L → A → ℝ} {u : L ⊕ A → ℝ}
    {i : L} {a b : A} (hab : a ≠ b) (hi : u (.inl i) ≠ 0)
    (ha : u (.inr a) ≠ 0) (hb : u (.inr b) ≠ 0)
    (htwo : ∀ c, c ≠ a → c ≠ b → u (.inr c) = 0)
    (hreg : 2 * u (.inl i) + (r i a * u (.inr a) + r i b * u (.inr b)) ≠ 0 ∨
      r i a * u (.inr a) ≠ r i b * u (.inr b)) : ∃ s, Determines r u s := by
  rcases hreg with hrow | hdiff
  · refine ⟨.inr a, ?_⟩
    intro v hv hz
    have hp := axis_zero hv.points ha hz
    have hs := sum_two (fun c => r i c * u (.inr c)) a b hab
      (fun c hca hcb => by rw [htwo c hca hcb, mul_zero])
    have h := hv.reading i
    simp only [twiceReading, hs, hp, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact both_zero (axis_zero hv.lines hi ((mul_eq_zero.mp h).resolve_left hrow)) hp
  · refine ⟨.inl i, ?_⟩
    intro v hv hz
    have hs := sum_two (fun c => r i c * v (.inr c)) a b hab (fun c hca hcb => by
      rw [axis_outside hv.points ha (htwo c hca hcb), mul_zero])
    have h := hv.reading i
    rw [twiceReading, hz, mul_zero, zero_add, hs] at h
    have hsum := (mul_eq_zero.mp h).resolve_left hi
    have hpair := hv.points a b hab
    have hzero : (r i a * u (.inr a) - r i b * u (.inr b)) * v (.inr a) = 0 := by
      linear_combination u (.inr a) * hsum - r i b * hpair
    exact both_zero (axis_zero hv.lines hi hz)
      (axis_zero hv.points ha ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hdiff)))

/-- With both axis supports present, complete adjacency forces a star as
soon as two points are present. Three point vertices kill their own axis. -/
private theorem mixed_support {r : L → A → ℝ} {u : L ⊕ A → ℝ}
    (hrect : NoRectangle r) (hflag : ¬ Flag r u) {i : L} {a : A}
    (hi : u (.inl i) ≠ 0) (ha : u (.inr a) ≠ 0) : ∃ s, Determines r u s := by
  classical
  by_cases edge : ∀ j b, u (.inl j) ≠ 0 → u (.inr b) ≠ 0 → r j b ≠ 0
  · by_cases hone : ∀ b, b ≠ a → u (.inr b) = 0
    · exact ⟨_, one_point_mixed hi ha hone (edge i a hi ha)⟩
    · push_neg at hone
      obtain ⟨b, hba, hb⟩ := hone
      by_cases htwo : ∀ c, c ≠ a → c ≠ b → u (.inr c) = 0
      · have line_only (j : L) (hj : j ≠ i) : u (.inl j) = 0 := by
          by_contra hu
          exact hrect hj hba.symm (edge j a hu ha) (edge j b hu hb)
            (edge i a hi ha) (edge i b hi hb)
        apply two_points_mixed hba.symm hi ha hb htwo
        by_contra! hn
        exact hflag (Or.inr ⟨i, a, b, hba.symm, ha, hb, htwo, edge i a hi ha,
          edge i b hi hb, Or.inr ⟨hi, line_only, by linarith [hn.1, hn.2], by linarith [hn.1, hn.2]⟩⟩)
      · push_neg at htwo
        obtain ⟨c, hca, hcb, hc⟩ := htwo
        exact ⟨.inl i, fun v hv hz => both_zero (axis_zero hv.lines hi hz)
          (axis_three hv.points hba.symm hca.symm hcb.symm ha hb hc)⟩
  · push_neg at edge
    obtain ⟨j, b, hj, hb, hn⟩ := edge
    exact ⟨_, mixed_nonedge hj hb hn⟩

/-- With zero point axis, any nonzero partner point must meet every line
in the support.  Two such lines have at most one common neighbor. -/
private theorem pure_lines {r : L → A → ℝ} {u : L ⊕ A → ℝ} (hrect : NoRectangle r)
    (hflag : ¬ Flag r u) {i : L} (hi : u (.inl i) ≠ 0)
    (hpoints : ∀ a, u (.inr a) = 0) : Determines r u (.inl i) := by
  classical
  have hj : ∃ j, j ≠ i ∧ u (.inl j) ≠ 0 := by
    by_contra! h
    exact hflag (Or.inl ⟨i, hi, h, hpoints⟩)
  obtain ⟨j, hji, hj⟩ := hj
  intro v hv hz
  apply both_zero (axis_zero hv.lines hi hz)
  have common {p : A} (hp : v (.inr p) ≠ 0) (l : L) (hl : u (.inl l) ≠ 0) : r l p ≠ 0 := by
    intro hn
    have h := hv.mixed l p hn
    simp only [hpoints, zero_mul, add_zero] at h
    exact mul_ne_zero hl hp h
  intro a
  by_contra ha
  have hvone (b : A) (hba : b ≠ a) : v (.inr b) = 0 := by
    by_contra hb
    exact hrect hji hba (common hb j hj) (common ha j hj) (common hb i hi) (common ha i hi)
  have hs := sum_one (fun b => r i b * v (.inr b)) a
    (fun b hb => by rw [hvone b hb, mul_zero])
  have h := hv.reading i
  rw [twiceReading, hz, mul_zero, zero_add, hs] at h
  exact mul_ne_zero hi (mul_ne_zero (common ha i hi) ha) h

/-- On a pure point support only one extra common-line coordinate can be
free.  Its coefficient is exactly the sum of the two inverse-shifted
nonzero coordinates of the short null. -/
private theorem pure_points {r : L → A → ℝ} {u : L ⊕ A → ℝ} (hrect : NoRectangle r)
    (hflag : ¬ Flag r u) {a : A} (ha : u (.inr a) ≠ 0)
    (hlines : ∀ i, u (.inl i) = 0) : ∃ s, Determines r u s := by
  classical
  have common {v : L ⊕ A → ℝ} (hv : Partner r u v) {i : L} (hi : v (.inl i) ≠ 0)
      (b : A) (hb : u (.inr b) ≠ 0) : r i b ≠ 0 := by
    intro hn
    have h := hv.mixed i b hn
    simp only [hlines, zero_mul, zero_add] at h
    exact mul_ne_zero hb hi h
  by_cases hone : ∀ b, b ≠ a → u (.inr b) = 0
  · refine ⟨.inr a, ?_⟩
    intro v hv hz
    apply both_zero _ (axis_zero hv.points ha hz)
    intro i
    by_contra hi
    have hs := sum_one (fun b => r i b * u (.inr b)) a
      (fun b hb => by rw [hone b hb, mul_zero])
    have h := hv.reading i
    simp only [twiceReading, hlines, mul_zero, zero_add, zero_mul, add_zero, hs] at h
    exact mul_ne_zero (mul_ne_zero (common hv hi a ha) ha) hi h
  · push_neg at hone
    obtain ⟨b, hba, hb⟩ := hone
    by_cases htwo : ∀ c, c ≠ a → c ≠ b → u (.inr c) = 0
    · refine ⟨.inr a, ?_⟩
      intro v hv hz
      apply both_zero _ (axis_zero hv.points ha hz)
      intro i
      by_contra hi
      have hs := sum_two (fun c => r i c * u (.inr c)) a b hba.symm
        (fun c hca hcb => by rw [htwo c hca hcb, mul_zero])
      have h := hv.reading i
      simp only [twiceReading, hlines, mul_zero, zero_add, zero_mul, add_zero, hs] at h
      exact hflag (Or.inr ⟨i, a, b, hba.symm, ha, hb, htwo, common hv hi a ha,
        common hv hi b hb, Or.inl ⟨hlines, (mul_eq_zero.mp h).resolve_right hi⟩⟩)
    · push_neg at htwo
      obtain ⟨c, hca, hcb, hc⟩ := htwo
      have hp {v : L ⊕ A → ℝ} (hv : Partner r u v) : ∀ p, v (.inr p) = 0 :=
        axis_three hv.points hba.symm hca.symm hcb.symm ha hb hc
      by_cases hex : ∃ i, r i a ≠ 0 ∧ r i b ≠ 0
      · obtain ⟨i, hia, hib⟩ := hex
        refine ⟨.inl i, ?_⟩
        intro v hv hz
        apply both_zero _ (hp hv)
        intro j
        by_contra hj
        have hji : j ≠ i := fun e => hj (e ▸ hz)
        exact hrect hji hba.symm (common hv hj a ha) (common hv hj b hb) hia hib
      · refine ⟨.inr a, ?_⟩
        intro v hv _
        apply both_zero _ (hp hv)
        intro i
        by_contra hi
        exact hex ⟨i, common hv hi a ha, common hv hi b hb⟩

/-- For every exact support, outside the three named flags, the complete
system of old held equations has a pivot determining its partner.  This
includes arbitrary numbers of points, lines, and isolated vertices. -/
theorem exists_determining_coordinate {r : L → A → ℝ} {u : L ⊕ A → ℝ}
    (hrect : NoRectangle r) (hu : u ≠ 0) (hflag : ¬ Flag r u) :
    ∃ s, Determines r u s := by
  classical
  by_cases hl : ∀ i, u (.inl i) = 0
  · by_cases hp : ∀ a, u (.inr a) = 0
    · exact (hu (both_zero hl hp)).elim
    · push_neg at hp
      obtain ⟨a, ha⟩ := hp
      exact pure_points hrect hflag ha hl
  · push_neg at hl
    obtain ⟨i, hi⟩ := hl
    by_cases hp : ∀ a, u (.inr a) = 0
    · exact ⟨.inl i, pure_lines hrect hflag hi hp⟩
    · push_neg at hp
      obtain ⟨a, ha⟩ := hp
      exact mixed_support hrect hflag hi ha

/-- The full formal linear subspace condition on matrices, independent of
any particular factorization. The diagonal equations are precisely `I_i=0`. -/
structure Held (r : L → A → ℝ) (D : Matrix (L ⊕ A) (L ⊕ A) ℝ) : Prop where
  lines : ∀ i j : L, i ≠ j → D (.inl i) (.inl j) = 0
  points : ∀ a b : A, a ≠ b → D (.inr a) (.inr b) = 0
  mixed : ∀ i a, r i a = 0 → D (.inl i) (.inr a) = 0
  reading : ∀ i, D (.inl i) (.inl i) + ∑ a, r i a * D (.inl i) (.inr a) = 0

/-- Substitute the actual symmetric factorization into the named line
readings. In particular, the inverse shifts occur only once per mixed entry. -/
theorem partner_of_held {r : L → A → ℝ} {u v : L ⊕ A → ℝ}
    (h : Held r (Funded.symProduct u v)) : Partner r u v := by
  have entry (i j : L ⊕ A) : Funded.symProduct u v i j = (u i * v j + v i * u j) / 2 := rfl
  constructor
  · intro i j hij
    have hh := h.lines i j hij
    rw [entry] at hh
    linear_combination 2 * hh
  · intro a b hab
    have hh := h.points a b hab
    rw [entry] at hh
    linear_combination 2 * hh
  · intro i a hzero
    have hh := h.mixed i a hzero
    rw [entry] at hh
    linear_combination 2 * hh
  · intro i
    have hsum : (∑ a, r i a * u (.inr a)) * v (.inl i) +
        u (.inl i) * (∑ a, r i a * v (.inr a)) =
        2 * ∑ a, r i a * Funded.symProduct u v (.inl i) (.inr a) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [entry]
      ring
    have hh := h.reading i
    rw [entry (.inl i) (.inl i)] at hh
    unfold twiceReading
    linear_combination hsum + 2 * hh

/-- Linearity of the coefficients permits checking each held row just once. -/
theorem held_combination {q : ℕ} (r : L → A → ℝ)
    (rows : Fin q → Matrix (L ⊕ A) (L ⊕ A) ℝ) (h : ∀ i, Held r (rows i))
    (t : Fin q → ℝ) : Held r (combination rows t) := by
  classical
  have entry (p s : L ⊕ A) : combination rows t p s = ∑ i, t i * rows i p s := by
    simp [combination, Matrix.sum_apply, Matrix.smul_apply]
  constructor
  · intro i j hij
    simp [entry, fun k => (h k).lines i j hij]
  · intro a b hab
    simp [entry, fun k => (h k).points a b hab]
  · intro i a hzero
    simp [entry, fun k => (h k).mixed i a hzero]
  · intro i
    simp only [entry, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    have hd := congrArg (fun x : ℝ => t k * x) ((h k).reading i)
    simpa only [mul_zero, mul_add, Finset.mul_sum, mul_left_comm (t k)] using hd

/-- A linear coordinate of a matrix reads off the partner pivot multiplied
by the nonzero constant `u p ^ 2`. This avoids making a nonlinear choice of
normalizations of the partners of different row relations. -/
def matrixPivot (u : L ⊕ A → ℝ) (p s : L ⊕ A) : Matrix (L ⊕ A) (L ⊕ A) ℝ →ₗ[ℝ] ℝ where
  toFun D := 2 * u p * D p s - u s * D p p
  map_add' D E := by simp only [Matrix.add_apply]; ring
  map_smul' c D := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem matrixPivot_symProduct (u v : L ⊕ A → ℝ) (p s : L ⊕ A) :
    matrixPivot u p s (Funded.symProduct u v) = u p ^ 2 * v s := by
  change 2 * u p * ((u p * v s + v p * u s) / 2) -
    u s * ((u p * v p + v p * u p) / 2) = _
  ring

/-- The dimension conclusion for a faithful named family with the common
first-kernel factor from the rectangular union-of-supports test. -/
theorem finrank_le_one_of_shared_factor {T : Type*} [AddCommGroup T] [Module ℝ T]
    {r : L → A → ℝ} {u : L ⊕ A → ℝ} (hrect : NoRectangle r) (hu : u ≠ 0)
    (hflag : ¬ Flag r u) (D : T →ₗ[ℝ] Matrix (L ⊕ A) (L ⊕ A) ℝ)
    (hinj : Function.Injective D) (hheld : ∀ t, Held r (D t))
    (hf : ∀ t, ∃ v, D t = Funded.symProduct u v) : Module.finrank ℝ T ≤ 1 := by
  classical
  obtain ⟨s, hs⟩ := exists_determining_coordinate hrect hu hflag
  obtain ⟨p, hp⟩ : ∃ p, u p ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let f := (matrixPivot u p s).comp D
  have hker (t : T) (hz : f t = 0) : t = 0 := by
    obtain ⟨v, hv⟩ := hf t
    change matrixPivot u p s (D t) = 0 at hz
    rw [hv, matrixPivot_symProduct] at hz
    have hvzero := hs v (partner_of_held (hv ▸ hheld t))
      ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp))
    apply hinj
    rw [map_zero, hv]
    exact (Funded.symProduct_eq_zero_iff _ _).mpr (Or.inr hvzero)
  have hi : Function.Injective f := by
    intro t t' h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- End of the old-table classification at a material point. All input
rank tests are on the same actual array `P`. Rank at most two and short
uniqueness are supplied by the sparse and rectangular elections; the held
row classification and the relation-space dimension are proved here. -/
theorem oldRows_corankAtMostOne [Fintype L] {n q : ℕ}
    (r : L → A → ℝ) (hrect : NoRectangle r)
    (P : Matrix (Fin n) (L ⊕ A) ℝ) (rows : Fin q → Matrix (L ⊕ A) (L ⊕ A) ℝ)
    (hfaithful : Function.Injective (combinationLinearMap rows)) (hrows : ∀ j, Held r (rows j))
    (support : (Fin q → ℝ) → Set (L ⊕ A))
    (hsym : ∀ t, (combination rows t).IsSymm)
    (hrank : ∀ t, combination (actualRows P rows) t = 0 → (combination rows t).rank ≤ 2)
    (hcols : ∀ t k, k ∉ support t → ∀ j, combination rows t j k = 0)
    (hunion : ∀ t s, combination (actualRows P rows) t = 0 → combination (actualRows P rows) s = 0 →
      t ≠ 0 → s ≠ 0 → Module.finrank ℝ (Funded.supportedFirstKernel P (support t ∪ support s)) ≤ 1)
    (hflags : ∀ t, combination (actualRows P rows) t = 0 → t ≠ 0 → ∀ u, u ≠ 0 →
      u ∈ Funded.supportedFirstKernel P (support t) → ¬ Flag r u) :
    BaselineCorankAtMostOne (actualRows P rows) := by
  classical
  let K := LinearMap.ker (combinationLinearMap (actualRows P rows))
  let D := (combinationLinearMap rows).comp K.subtype
  change Module.finrank ℝ K ≤ 1
  have hf : Function.Injective D := hfaithful.comp Subtype.val_injective
  have hactual (t : K) : combination (actualRows P rows) t.val = 0 := t.property
  have hcongr (t : K) : P * D t * P.transpose = 0 := by
    change P * (∑ i, t.val i • rows i) * P.transpose = 0
    simpa only [actualRows, evaluate, combination, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hactual t
  by_cases ha : ∃ t : K, D t ≠ 0
  · obtain ⟨anchor, ha⟩ := ha
    have hcoeff (t : K) (ht : D t ≠ 0) : t.val ≠ 0 := by
      intro h
      have ht0 : t = 0 := Subtype.ext h
      exact ht (ht0 ▸ D.map_zero)
    obtain ⟨u, hu, huS, hfactor⟩ := Funded.exists_shared_factor_for_null_family
      P D (fun t : K => support t.val) anchor ha (fun t => hsym t.val)
      (fun t => hrank t.val (hactual t)) hcongr (fun t => hcols t.val)
      (fun t ht => hunion anchor.val t.val (hactual anchor) (hactual t) (hcoeff anchor ha) (hcoeff t ht))
    exact finrank_le_one_of_shared_factor hrect hu
      (hflags anchor.val (hactual anchor) (hcoeff anchor ha) u hu huS)
      D hf (fun t => held_combination r rows hrows t.val) hfactor
  · push_neg at ha
    have hzero : Function.Injective (0 : K →ₗ[ℝ] ℝ) := by
      intro t s _
      exact hf ((ha t).trans (ha s).symm)
    simpa using LinearMap.finrank_le_finrank_of_injective hzero

end CriticalEmbedding.Incidence.OldClassification
