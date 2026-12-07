import CriticalEmbedding.Incidence.AlgebraTargets
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Named rows and the old line readings

The finite indices are the retained lines, all points, the old isolates and
the actual incidences. Coefficient uniqueness is proved on formal matrices;
rectangular congruence then evaluates the same coefficients on the actual
material covectors. Source: lines 349 and 352–358.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.OldRows

variable {L A O : Type*}

/-- An actual edge remembers its line and its point. -/
abbrev Edge (inc : L → A → Prop) := {p : L × A // inc p.1 p.2}

/-- A sparse symmetric array has one diagonal per vertex and exactly one
mixed entry per actual edge. -/
@[ext] structure SparseArray (inc : L → A → Prop) (O : Type*) where
  line : L → ℝ
  point : A → ℝ
  mixed : Edge inc → ℝ
  isolated : O → ℝ

/-- The optional line squares do not occur among the held coefficients. -/
@[ext] structure Coefficients (inc : L → A → Prop) (O : Type*) where
  point : A → ℝ
  edge : Edge inc → ℝ
  isolated : O → ℝ

variable {inc : L → A → Prop} [Fintype (Edge inc)]

def lineSum (x : Edge inc → ℝ) (i : L) : ℝ := by
  classical
  exact ∑ e, if e.val.1 = i then x e else 0

def pointSum (x : Edge inc → ℝ) (a : A) : ℝ := by
  classical
  exact ∑ e, if e.val.2 = a then x e else 0

/-- Synthesis of the held point, shifted-edge and isolate squares in the
coordinates of the formal sparse array. -/
def synth (c : Edge inc → ℝ) (w : Coefficients inc O) : SparseArray inc O where
  line := lineSum w.edge
  point := fun a => w.point a + pointSum (fun e => c e ^ 2 * w.edge e) a
  mixed := fun e => -(c e * w.edge e)
  isolated := w.isolated

/-- The leftover line diagonal after eliminating all mixed entries. -/
def reading (c : Edge inc → ℝ) (D : SparseArray inc O) (i : L) : ℝ :=
  D.line i + lineSum (fun e => D.mixed e / c e) i

/-- Eliminate each mixed entry using its unique edge, then correct the
point diagonals. Isolates have their own coefficients. -/
def recover (c : Edge inc → ℝ) (D : SparseArray inc O) : Coefficients inc O where
  edge := fun e => -D.mixed e / c e
  point := fun a => D.point a - pointSum (fun e => c e ^ 2 * (-D.mixed e / c e)) a
  isolated := D.isolated

private theorem lineSum_neg (x : Edge inc → ℝ) (i : L) :
    lineSum (fun e => -x e) i = -lineSum x i := by
  classical
  simp only [lineSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp

theorem recover_synth (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (w : Coefficients inc O) :
    recover c (synth c w) = w := by
  have he (e : Edge inc) : -(-(c e * w.edge e)) / c e = w.edge e := by
    field_simp [hc]
  apply Coefficients.ext
  · funext a
    simp only [recover, synth, he, add_sub_cancel_right]
  · exact funext he
  · rfl

theorem reading_synth (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (w : Coefficients inc O) (i : L) :
    reading c (synth c w) i = 0 := by
  have he (e : Edge inc) : -(c e * w.edge e) / c e = -w.edge e := by
    field_simp [hc]
  simp [reading, synth, he, lineSum_neg]

theorem synth_recover_iff (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (D : SparseArray inc O) :
    synth c (recover c D) = D ↔ ∀ i, reading c D i = 0 := by
  constructor
  · intro h i
    rw [← h]
    exact reading_synth c hc _ _
  · intro h
    apply SparseArray.ext
    · funext i
      have eqneg : (fun e => -D.mixed e / c e) = fun e => -(D.mixed e / c e) := by
        funext e
        exact neg_div _ _
      change lineSum (fun e => -D.mixed e / c e) i = D.line i
      rw [eqneg, lineSum_neg]
      exact (eq_neg_of_add_eq_zero_left (h i)).symm
    · funext a
      simp [recover, synth]
    · funext e
      change -(c e * (-D.mixed e / c e)) = D.mixed e
      field_simp [hc]
    · rfl

/-- The image is exactly the intersection of the reading kernels, and
the named coefficients of a held relation are unique. -/
theorem synth_injective_and_range (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) :
    Function.Injective (synth c : Coefficients inc O → SparseArray inc O) ∧
      Set.range (synth c : Coefficients inc O → SparseArray inc O) =
        {D | ∀ i, reading c D i = 0} := by
  refine ⟨(show Function.LeftInverse (recover c) (synth c : Coefficients inc O → _) from
    recover_synth c hc).injective, ?_⟩
  ext D
  constructor
  · rintro ⟨w, rfl⟩
    exact reading_synth c hc w
  · intro h
    exact ⟨recover c D, (synth_recover_iff c hc D).mpr h⟩

/-- Adding the optional line squares spans the whole formal sparse array:
each missing line coefficient is its reading. -/
theorem synth_with_line_squares (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (D : SparseArray inc O) :
    { synth c (recover c D) with line := fun i =>
      (synth c (recover c D)).line i + reading c D i } = D := by
  apply SparseArray.ext
  · funext i
    change lineSum (fun e => -D.mixed e / c e) i +
      (D.line i + lineSum (fun e => D.mixed e / c e) i) = D.line i
    simp only [neg_div, lineSum_neg]
    ring
  · funext a
    simp [synth, recover]
  · funext e
    change -(c e * (-D.mixed e / c e)) = D.mixed e
    field_simp [hc]
  · rfl

/-- Evaluations of the elementary covectors on one test vector. Tagged
coordinates keep line, point and isolate readings distinct. -/
structure TestVector (L A O : Type*) where
  line : L → ℝ
  point : A → ℝ
  isolated : O → ℝ

variable [Fintype L] [Fintype A] [Fintype O]

/-- The symmetric bilinear form represented by the sparse array. Each
stored mixed entry contributes in both orders. -/
def bilinearValue (D : SparseArray inc O) (x y : TestVector L A O) : ℝ :=
  (∑ i, D.line i * (x.line i * y.line i)) +
  (∑ a, D.point a * (x.point a * y.point a)) +
  (∑ e, D.mixed e * (x.line e.val.1 * y.point e.val.2 + x.point e.val.2 * y.line e.val.1)) +
    ∑ o, D.isolated o * (x.isolated o * y.isolated o)

omit [Fintype A] [Fintype O] in
private theorem sum_lineSum_mul (f : Edge inc → ℝ) (g : L → ℝ) :
    ∑ i, lineSum f i * g i = ∑ e, f e * g e.val.1 := by
  classical
  simp only [lineSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [ite_mul]

omit [Fintype L] [Fintype O] in
private theorem sum_pointSum_mul (f : Edge inc → ℝ) (g : A → ℝ) :
    ∑ a, pointSum f a * g a = ∑ e, f e * g e.val.2 := by
  classical
  simp only [pointSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [ite_mul]

/-- Bilinear evaluation of the synthesized sparse array is exactly the
weighted sum of point squares, shifted-edge squares and isolate squares.
This holds for every pair of tests, including after arbitrary substitution
of actual elementary covectors. -/
theorem bilinearValue_synth (c : Edge inc → ℝ) (w : Coefficients inc O)
    (x y : TestVector L A O) :
    bilinearValue (synth c w) x y =
      (∑ a, w.point a * (x.point a * y.point a)) +
      (∑ e, w.edge e * ((x.line e.val.1 - c e * x.point e.val.2) *
                        (y.line e.val.1 - c e * y.point e.val.2))) +
        ∑ o, w.isolated o * (x.isolated o * y.isolated o) := by
  have hedge :
      (∑ e, w.edge e * ((x.line e.val.1 - c e * x.point e.val.2) *
                        (y.line e.val.1 - c e * y.point e.val.2))) =
      (∑ e, w.edge e * (x.line e.val.1 * y.line e.val.1)) +
      (∑ e, (c e ^ 2 * w.edge e) * (x.point e.val.2 * y.point e.val.2)) +
        ∑ e, -(c e * w.edge e) *
          (x.line e.val.1 * y.point e.val.2 + x.point e.val.2 * y.line e.val.1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hedge]
  unfold bilinearValue
  simp only [synth, add_mul, Finset.sum_add_distrib]
  rw [sum_lineSum_mul _ (fun i => x.line i * y.line i),
    sum_pointSum_mul _ (fun a => x.point a * y.point a)]
  ring

/-- A common material substitution evaluates every elementary covector on
the same material coordinate vectors. The indices of the four finite sums
are independent of the number of material coordinates. -/
theorem matrix_synth {κ : Type*} (c : Edge inc → ℝ) (w : Coefficients inc O)
    (P : κ → TestVector L A O) :
    Matrix.of (fun i j => bilinearValue (synth c w) (P i) (P j)) =
      (∑ a, w.point a • Funded.covectorSquare (fun i => (P i).point a)) +
      (∑ e, w.edge e • Funded.covectorSquare
        (fun i => (P i).line e.val.1 - c e * (P i).point e.val.2)) +
        ∑ o, w.isolated o • Funded.covectorSquare (fun i => (P i).isolated o) := by
  ext i j
  simpa only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Funded.covectorSquare] using bilinearValue_synth c w (P i) (P j)

/-- Elementary formal vertices; the two injections used for the old
bipartition stay distinct even when their underlying labels coincide. -/
abbrev Vertex (L A O : Type*) := L ⊕ (A ⊕ O)

private def basisTest (v : Vertex L A O) : TestVector L A O := by
  classical
  exact ⟨fun i => if Sum.inl i = v then 1 else 0,
    fun a => if Sum.inr (Sum.inl a) = v then 1 else 0,
    fun o => if Sum.inr (Sum.inr o) = v then 1 else 0⟩

/-- Formal sparse symmetric matrix in elementary-vertex coordinates. -/
def formalMatrix (D : SparseArray inc O) : Matrix (Vertex L A O) (Vertex L A O) ℝ :=
  Matrix.of fun i j => bilinearValue D (basisTest i) (basisTest j)

theorem formalMatrix_injective : Function.Injective
    (formalMatrix : SparseArray inc O → Matrix (Vertex L A O) (Vertex L A O) ℝ) := by
  classical
  intro D E h
  apply SparseArray.ext
  · funext i
    simpa [formalMatrix, bilinearValue, basisTest, mul_ite] using
      congrFun (congrFun h (.inl i)) (.inl i)
  · funext a
    simpa [formalMatrix, bilinearValue, basisTest, mul_ite] using
      congrFun (congrFun h (.inr (.inl a))) (.inr (.inl a))
  · funext e
    have hu (b : Edge inc) : (b.val.2 = e.val.2 ∧ b.val.1 = e.val.1) ↔ b = e := by
      simp [Subtype.ext_iff, Prod.ext_iff, and_comm]
    simpa [formalMatrix, bilinearValue, basisTest, mul_ite, ite_mul, ← ite_and, hu] using
      congrFun (congrFun h (.inl e.val.1)) (.inr (.inl e.val.2))
  · funext o
    simpa [formalMatrix, bilinearValue, basisTest, mul_ite] using
      congrFun (congrFun h (.inr (.inr o))) (.inr (.inr o))

private theorem congr_square {κ V : Type*} [Fintype V] (P : Matrix κ V ℝ) (x : V → ℝ) :
    P * Funded.covectorSquare x * P.transpose = Funded.covectorSquare (P.mulVec x) := by
  change P * Matrix.vecMulVec x x * P.transpose = Matrix.vecMulVec (P.mulVec x) (P.mulVec x)
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Substituting the actual elementary columns in any held combination is
exactly rectangular congruence by that one matrix. No rank or independence
of those columns is used. -/
theorem congr_formalMatrix_synth {κ : Type*} (c : Edge inc → ℝ) (w : Coefficients inc O)
    (P : Matrix κ (Vertex L A O) ℝ) :
    P * formalMatrix (synth c w) * P.transpose =
      (∑ a, w.point a • Funded.covectorSquare (fun i => P i (.inr (.inl a)))) +
      (∑ e, w.edge e • Funded.covectorSquare
        (fun i => P i (.inl e.val.1) - c e * P i (.inr (.inl e.val.2)))) +
        ∑ o, w.isolated o • Funded.covectorSquare (fun i => P i (.inr (.inr o))) := by
  classical
  have hunit (v : Vertex L A O) :
      P.mulVec (fun j => if v = j then 1 else 0) = fun i => P i v := by
    funext i
    simp [Matrix.mulVec, dotProduct, mul_ite]
  have hedge (e : Edge inc) :
      P.mulVec (fun j => (basisTest j).line e.val.1 - c e * (basisTest j).point e.val.2) =
        fun i => P i (.inl e.val.1) - c e * P i (.inr (.inl e.val.2)) := by
    change P.mulVec ((fun j => if Sum.inl e.val.1 = j then 1 else 0) -
      c e • (fun j => if Sum.inr (Sum.inl e.val.2) = j then 1 else 0)) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hunit, hunit]
    rfl
  unfold formalMatrix
  rw [matrix_synth]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, congr_square, hedge]
  simp only [basisTest, hunit]

/-- These are the held names before any optional line squares are added. -/
abbrev Name (inc : L → A → Prop) (O : Type*) := A ⊕ (Edge inc ⊕ O)

/-- Pack or unpack coefficients without changing any held name. -/
def namesEquiv : (Name inc O → ℝ) ≃ Coefficients inc O where
  toFun t := ⟨fun a => t (.inl a), fun e => t (.inr (.inl e)), fun o => t (.inr (.inr o))⟩
  invFun w := Sum.elim w.point (Sum.elim w.edge w.isolated)
  left_inv t := funext fun n => by rcases n with a | (e | o) <;> rfl
  right_inv w := rfl

/-- The actual formal generators, indexed by held names. -/
def formalRow (c : Edge inc → ℝ) : Name inc O → Matrix (Vertex L A O) (Vertex L A O) ℝ :=
  Sum.elim (fun a => Funded.covectorSquare (fun j => (basisTest j).point a))
    (Sum.elim (fun e => Funded.covectorSquare
        (fun j => (basisTest j).line e.val.1 - c e * (basisTest j).point e.val.2))
      (fun o => Funded.covectorSquare (fun j => (basisTest j).isolated o)))

/-- The elementary reading on a named vertex. The comparison is made
before any substitution into a material frame. -/
def elementaryCoordinate {V : Type*} (i j : V) : ℝ := by
  classical
  exact if i = j then 1 else 0

/-- The old scalar assigned to each of the actual held positions. -/
def namedFirst (c : Edge inc → ℝ) : Name inc O → Vertex L A O → ℝ
  | .inl a => elementaryCoordinate (.inr (.inl a))
  | .inr (.inl e) => fun j => elementaryCoordinate (.inl e.val.1) j -
      c e * elementaryCoordinate (.inr (.inl e.val.2)) j
  | .inr (.inr o) => elementaryCoordinate (.inr (.inr o))

/-- The formal generator agrees with the named square independently of
the decision procedure used to compare concrete sum-type coordinates. -/
theorem formalRow_eq_square (c : Edge inc → ℝ) (s : Name inc O) :
    formalRow c s = Funded.covectorSquare (namedFirst c s) := by
  classical
  have hl (j : Vertex L A O) (l : L) : (basisTest j).line l = elementaryCoordinate (.inl l) j := by
    by_cases h : Sum.inl l = j <;> simp [basisTest,elementaryCoordinate,h]
  have hp (j : Vertex L A O) (a : A) : (basisTest j).point a = elementaryCoordinate (.inr (.inl a)) j := by
    by_cases h : Sum.inr (Sum.inl a) = j <;> simp [basisTest,elementaryCoordinate,h]
  have ho (j : Vertex L A O) (o : O) : (basisTest j).isolated o = elementaryCoordinate (.inr (.inr o)) j := by
    by_cases h : Sum.inr (Sum.inr o) = j <;> simp [basisTest,elementaryCoordinate,h]
  rcases s with a | (e | o) <;> simp only [formalRow,Sum.elim_inl,Sum.elim_inr,namedFirst,hl,hp,ho]

theorem linearCombination_formalRow (c : Edge inc → ℝ) (t : Name inc O → ℝ) :
    Fintype.linearCombination ℝ (formalRow c) t = formalMatrix (synth c (namesEquiv t)) := by
  unfold formalMatrix
  rw [matrix_synth, Fintype.linearCombination_apply]
  simp only [Fintype.sum_sum_type, formalRow, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rfl

/-- Formal named row coefficients are unique even when different elementary
covectors later agree after material substitution. -/
theorem linearCombination_formalRow_injective (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) :
    Function.Injective (Fintype.linearCombination ℝ (formalRow (O := O) c)) := by
  intro t u h
  simp only [linearCombination_formalRow] at h
  exact namesEquiv.injective
    ((synth_injective_and_range (O := O) c hc).1 (formalMatrix_injective h))

/-- The linear span of the named matrices consists of precisely the
formal sparse arrays on which every retained line reading vanishes. -/
theorem span_formalRow (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) :
    (Submodule.span ℝ (Set.range (formalRow (O := O) c)) : Set _) =
      formalMatrix '' {D : SparseArray inc O | ∀ i, reading c D i = 0} := by
  rw [← Fintype.range_linearCombination]
  ext M
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨synth c (namesEquiv t), reading_synth c hc _, (linearCombination_formalRow c t).symm⟩
  · rintro ⟨D, hD, rfl⟩
    refine ⟨namesEquiv.symm (recover c D), ?_⟩
    rw [linearCombination_formalRow, Equiv.apply_symm_apply, (synth_recover_iff c hc D).2 hD]

end CriticalEmbedding.Incidence.OldRows

