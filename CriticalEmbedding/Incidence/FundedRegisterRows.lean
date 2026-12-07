import CriticalEmbedding.Incidence.MasterGroupRank

/-!
# The principal register of the actual funded squares

This module identifies the grouped rank-test array with the literal sum of
five-slot and three-slot measured squares at zero measuring coupling. The
identity holds for every tuple of unrelated real coefficients and angles.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.MasterGroup

open Matrix
open scoped BigOperators Classical

variable {G Q T : Type*}

/-- An individual scalar differential `B + τ D + τ³ β` in formal coordinates. -/
def quintSlot (A : Layout G Q T) (q : Q) (τ : Fin 5) : Vertices G Q T → ℝ
  | .inl (.inl (b,x)) => if q = b then (τ.val : ℝ)^x.val else 0
  | .inl (.inr _) => 0
  | .inr (g,x) => (τ.val : ℝ)^3 * inGroup (A.quint q) g x

private def donorCoefficients (c d : ℝ) : Fin 3 → ℝ := ![1,-c,-d]
private def pairCoefficients (p s : ℝ) : Fin 3 → ℝ := ![0,p,s]

/-- The actual differentials `e`, `β-ce`, `γ-de` in their three slots. -/
def tripleSlot (A : Layout G Q T) (i : T) (a : Fin 3) : Vertices G Q T → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr j) => if i = j then donorCoefficients (A.leftShift i) (A.rightShift i) a else 0
  | .inr (g,x) => pairCoefficients (inGroup (A.left i) g x) (inGroup (A.right i) g x) a

/-- The formal master Hessian acts on the two original public coordinates. -/
def masterEntry (h u v : G → ℝ) : Matrix (Vertices G Q T) (Vertices G Q T) ℝ := fun s s' =>
  match s,s' with
  | .inr (g,x),.inr (g',y) => if g = g' then h g * primaryHessian (u g) (v g) x y else 0
  | _,_ => 0

/-- Literal weighted sums of the named squares. The fifth and third slots
retain exactly the same primary coordinates used in the master Hessian. -/
def rawRegister [Fintype Q] [Fintype T] (A : Layout G Q T) (w : Q → Fin 5 → ℝ)
    (t : T → Fin 3 → ℝ) (h u v : G → ℝ) : Matrix (Vertices G Q T) (Vertices G Q T) ℝ :=
  masterEntry h u v + (∑ q, ∑ τ, w q τ • Funded.covectorSquare (quintSlot A q τ)) +
    ∑ i, ∑ a, t i a • Funded.covectorSquare (tripleSlot A i a)

private def squareSum {J I : Type*} [Fintype J] (w : J → ℝ) (F : J → I → ℝ) (s v : I) : ℝ :=
  ∑ i, w i * F i s * F i v

private theorem squareSum_comm {J I : Type*} [Fintype J] (w : J → ℝ) (F : J → I → ℝ) (s v : I) :
    squareSum w F s v = squareSum w F v s := by
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem raw_entry [Fintype Q] [Fintype T] (A : Layout G Q T) (w : Q → Fin 5 → ℝ)
    (t : T → Fin 3 → ℝ) (h u v : G → ℝ) (s s' : Vertices G Q T) :
    rawRegister A w t h u v s s' = masterEntry h u v s s' +
      (∑ q, squareSum (w q) (quintSlot A q) s s') + ∑ i, squareSum (t i) (tripleSlot A i) s s' := by
  simp [rawRegister, squareSum, Funded.covectorSquare, Matrix.sum_apply, Matrix.smul_apply, mul_assoc]

private theorem raw_symmetric [Fintype Q] [Fintype T] (A : Layout G Q T) (w : Q → Fin 5 → ℝ)
    (t : T → Fin 3 → ℝ) (h u v : G → ℝ) (s s' : Vertices G Q T) :
    rawRegister A w t h u v s s' = rawRegister A w t h u v s' s := by
  have hm : masterEntry h u v s s' = masterEntry h u v s' s := by
    rcases s with p | ⟨g,x⟩ <;> rcases s' with p' | ⟨g',y⟩ <;> try rfl
    by_cases hg : g = g'
    · subst g'
      by_cases hxy : x = y
      · subst y; rfl
      · simp [masterEntry,primaryHessian,hxy,Ne.symm hxy]
    · simp [masterEntry,hg,Ne.symm hg]
  simp only [raw_entry, hm, squareSum_comm _ _ s s']

private theorem private_moment (w : Fin 5 → ℝ) (a b : ℕ) :
    ∑ i : Fin 5, w i * (i.val:ℝ)^a * (i.val:ℝ)^b = moment w (a+b) := by
  simp [moment,pow_add,mul_assoc]

private theorem mixed_moment (w : Fin 5 → ℝ) (a : ℕ) (z : ℝ) :
    ∑ i : Fin 5, w i * (i.val:ℝ)^a * ((i.val:ℝ)^3 * z) = moment w (3+a) * z := by
  rw [moment, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

private theorem public_moment (w : Fin 5 → ℝ) (x y : ℝ) :
    ∑ i : Fin 5, w i * ((i.val:ℝ)^3 * x) * ((i.val:ℝ)^3 * y) = moment w 6 * x * y := by
  rw [moment, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem triple_private (t : Fin 3 → ℝ) (c d : ℝ) :
    (∑ a, t a * donorCoefficients c d a * donorCoefficients c d a) = t 0 + c^2*t 1 + d^2*t 2 := by
  simp [donorCoefficients, Fin.sum_univ_succ] <;> ring

private theorem triple_mixed (t : Fin 3 → ℝ) (c d p s : ℝ) :
    (∑ a, t a * donorCoefficients c d a * pairCoefficients p s a) = -(c*t 1)*p - (d*t 2)*s := by
  simp [donorCoefficients, pairCoefficients, Fin.sum_univ_succ] <;> ring

private theorem triple_public (t : Fin 3 → ℝ) (p s p' s' : ℝ) :
    (∑ a, t a * pairCoefficients p s a * pairCoefficients p' s' a) = t 1*p*p' + t 2*s*s' := by
  simp [pairCoefficients, Fin.sum_univ_succ] <;> ring

section Entries

variable [Fintype Q] [Fintype T] (A : Layout G Q T) (w : Q → Fin 5 → ℝ)
  (t : T → Fin 3 → ℝ) (h u v : G → ℝ)

private theorem raw_quint_quint (q q' : Q) (x y : Fin 2) :
    rawRegister A w t h u v (.inl (.inl (q,x))) (.inl (.inl (q',y))) =
      (if q = q' then moment (w q) (x.val+y.val) else 0) := by
  rw [raw_entry]
  have hver (s : Q) : squareSum (w s) (quintSlot A s) (.inl (.inl (q,x))) (.inl (.inl (q',y))) =
      if s = q then if s = q' then moment (w s) (x.val+y.val) else 0 else 0 := by
    by_cases hs : s = q <;> by_cases hs' : s = q' <;> simp [squareSum,quintSlot,hs,hs',private_moment]
  simp_rw [hver]
  simp [masterEntry, squareSum, tripleSlot]

private theorem raw_quint_triple (q : Q) (x : Fin 2) (i : T) :
    rawRegister A w t h u v (.inl (.inl (q,x))) (.inl (.inr i)) = 0 := by
  simp [raw_entry,masterEntry,squareSum,quintSlot,tripleSlot]

private theorem raw_triple_triple (i j : T) :
    rawRegister A w t h u v (.inl (.inr i)) (.inl (.inr j)) =
      if i = j then t i 0 + (A.leftShift i)^2 * t i 1 + (A.rightShift i)^2 * t i 2 else 0 := by
  rw [raw_entry]
  have hver (s : T) : squareSum (t s) (tripleSlot A s) (.inl (.inr i)) (.inl (.inr j)) =
      if s = i then if s = j then t s 0 + (A.leftShift s)^2*t s 1 + (A.rightShift s)^2*t s 2 else 0 else 0 := by
    by_cases hs : s = i <;> by_cases hs' : s = j <;> simp [squareSum,tripleSlot,hs,hs',triple_private]
  simp_rw [hver]
  simp [masterEntry,squareSum,quintSlot]

private theorem raw_quint_public (q : Q) (x : Fin 2) (g : G) (y : Fin 2) :
    rawRegister A w t h u v (.inl (.inl (q,x))) (.inr (g,y)) =
      moment (w q) (3+x.val) * inGroup (A.quint q) g y := by
  rw [raw_entry]
  have hver (s : Q) : squareSum (w s) (quintSlot A s) (.inl (.inl (q,x))) (.inr (g,y)) =
      if s = q then moment (w s) (3+x.val) * inGroup (A.quint s) g y else 0 := by
    by_cases hs : s = q <;> simp [squareSum,quintSlot,hs,mixed_moment]
  simp_rw [hver]
  simp [masterEntry,squareSum,tripleSlot]

private theorem raw_triple_public (i : T) (g : G) (y : Fin 2) :
    rawRegister A w t h u v (.inl (.inr i)) (.inr (g,y)) =
      -(A.leftShift i*t i 1)*inGroup (A.left i) g y - (A.rightShift i*t i 2)*inGroup (A.right i) g y := by
  rw [raw_entry]
  have hver (s : T) : squareSum (t s) (tripleSlot A s) (.inl (.inr i)) (.inr (g,y)) =
      if s = i then -(A.leftShift s*t s 1)*inGroup (A.left s) g y -
        (A.rightShift s*t s 2)*inGroup (A.right s) g y else 0 := by
    by_cases hs : s = i <;> simp [squareSum,tripleSlot,hs,triple_mixed]
  simp_rw [hver]
  simp [masterEntry,squareSum,quintSlot]

private theorem raw_public_public (g g' : G) (x y : Fin 2) :
    rawRegister A w t h u v (.inr (g,x)) (.inr (g',y)) = if g = g' then publicBlock A w t h u v g x y else 0 := by
  rw [raw_entry]
  by_cases he : g = g'
  · subst g'
    simp [masterEntry,squareSum,quintSlot,tripleSlot,public_moment,triple_public,publicBlock]
  · have vanish (p : G × Fin 3) (c : ℝ) : c * inGroup p g x * inGroup p g' y = 0 := by
      by_cases hp : p.1 = g
      · have hp' : p.1 ≠ g' := fun e => he (hp.symm.trans e)
        simp [inGroup,hp']
      · simp [inGroup,hp]
    simp [masterEntry,squareSum,quintSlot,tripleSlot,public_moment,triple_public,he,vanish]

/-- Assemble the entire register from the actual scalar rows. The equality
includes private-private, private-public and public-public entries for all
positions and both shared-public copies. No support or rank assumption is
required. -/
theorem rawRegister_eq : rawRegister A w t h u v = register A w t h u v := by
  ext s s'
  rcases s with (⟨q,x⟩ | i) | ⟨g,x⟩ <;> rcases s' with (⟨q',y⟩ | j) | ⟨g',y⟩
  · exact raw_quint_quint A w t h u v q q' x y
  · exact raw_quint_triple A w t h u v q x j
  · exact raw_quint_public A w t h u v q x g' y
  · rw [raw_symmetric A w t h u v]
    exact raw_quint_triple A w t h u v q' y i
  · exact raw_triple_triple A w t h u v i j
  · exact raw_triple_public A w t h u v i g' y
  · rw [raw_symmetric A w t h u v]
    exact raw_quint_public A w t h u v q' y g x
  · rw [raw_symmetric A w t h u v]
    exact raw_triple_public A w t h u v j g x
  · exact raw_public_public A w t h u v g g' x y

end Entries

/-- The live-group bound for the literal sum of named funded squares and
the actual master Hessian. -/
theorem live_groups_of_raw_rank [Fintype G] [Fintype Q] [Fintype T] (A : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (h u v : G → ℝ)
    (hr : (rawRegister A w t h u v).rank ≤ 2) : supportCard h ≤ 8 :=
  live_master_groups_le_eight A w t h u v ((rawRegister_eq A w t h u v) ▸ hr)

/-- Each paid name specifies its own scalar reading. -/
abbrev PaidName (Q T : Type*) := (Q × Fin 5) ⊕ (T × Fin 3)

/-- The two types have disjoint formal registers, as do the remaining old
and fallback elementary variables. -/
abbrev FullVertex (O G Q T : Type*) := O ⊕ (Fin 2 × Vertices G Q T)

abbrev FullName (N Q T : Type*) := N ⊕ (Fin 2 × PaidName Q T)

private def bankVertex {O : Type*} (a : Fin 2) (s : Vertices G Q T) : FullVertex O G Q T := .inr (a,s)

/-- A funded name in its own register before material substitution. -/
def paidFirst (A : Layout G Q T) : PaidName Q T → Vertices G Q T → ℝ :=
  Sum.elim (fun q => quintSlot A q.1 q.2) (fun i => tripleSlot A i.1 i.2)

/-- The full named firsts. An active type reads its public and private
register; a disabled type uses the old/fallback part, whose actual values
can vary arbitrarily. Nonmaster names always read that same complementary
part. Reusing a geometric field is expressed by material substitution. -/
def tableFirst {O N : Type*} (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ) :
    FullName N Q T → FullVertex O G Q T → ℝ
  | .inl i, .inl o => old i o
  | .inl _, .inr _ => 0
  | .inr (a,p), .inl o => if enabled a then 0 else fallback a p o
  | .inr (a,p), .inr (b,s) => if enabled a ∧ a = b then paidFirst (layout a) p s else 0

/-- A single formal master Hessian, in its actual type and group only. -/
def tableHessian {O : Type*} (angles₁ angles₂ : Fin 2 → G → ℝ) (a : Fin 2) (g : G) :
    Matrix (FullVertex O G Q T) (FullVertex O G Q T) ℝ := fun s s' =>
  match s,s' with
  | .inr (b,.inr (i,x)), .inr (b',.inr (j,y)) =>
    if b = a ∧ b' = a ∧ i = g ∧ j = g then primaryHessian (angles₁ a g) (angles₂ a g) x y else 0
  | _,_ => 0

/-- The only contribution of the formal Hessian sum on a type's principal
register is its own list of actual code coefficients. -/
private theorem principal_master [Fintype G] {O : Type*} (a : Fin 2) (h angles₁ angles₂ : Fin 2 → G → ℝ)
    (x y : Vertices G Q T) :
    (∑ b, ∑ g, h b g * tableHessian (O := O) angles₁ angles₂ b g (bankVertex a x) (bankVertex a y)) =
      masterEntry (h a) (angles₁ a) (angles₂ a) x y := by
  rcases x with p | ⟨i,s⟩ <;> rcases y with p' | ⟨j,t⟩
  · simp [bankVertex,tableHessian,masterEntry]
  · simp [bankVertex,tableHessian,masterEntry]
  · simp [bankVertex,tableHessian,masterEntry]
  by_cases hij : i = j
  · subst j
    have each (b : Fin 2) : (∑ g, h b g * tableHessian (O := O) (Q := Q) (T := T) angles₁ angles₂ b g
        (bankVertex a (.inr (i,s))) (bankVertex a (.inr (i,t)))) =
        if b = a then h b i * primaryHessian (angles₁ b i) (angles₂ b i) s t else 0 := by
      by_cases hba : b = a
      · subst b; simp [bankVertex,tableHessian,mul_ite]
      · simp [bankVertex,tableHessian,hba,Ne.symm hba]
    simp [each,masterEntry]
  · have hbad (g : G) : ¬ (i = g ∧ j = g) := fun h => hij (h.1.trans h.2.symm)
    simp [bankVertex,tableHessian,masterEntry,hij,hbad,and_assoc]

/-- Restricting the genuine baseline squares to an enabled principal
register selects exactly its paid quintuple and triple positions. All old
slots and the other type vanish in the same principal entries. -/
private theorem principal_baseline {N O : Type*} [Fintype N] [Fintype Q] [Fintype T]
    (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (old : N → O → ℝ)
    (fallback : Fin 2 → PaidName Q T → O → ℝ) (z : FullName N Q T → ℝ)
    (a : Fin 2) (ha : enabled a) (x y : Vertices G Q T) :
    (∑ j, z j * tableFirst layout enabled old fallback j (bankVertex a x) *
      tableFirst layout enabled old fallback j (bankVertex a y)) =
      (∑ q, squareSum (fun τ => z (.inr (a,.inl (q,τ)))) (quintSlot (layout a) q) x y) +
        ∑ i, squareSum (fun p => z (.inr (a,.inr (i,p)))) (tripleSlot (layout a) i) x y := by
  let f := fun (j : FullName N Q T) => z j * tableFirst layout enabled old fallback j (bankVertex a x) *
    tableFirst layout enabled old fallback j (bankVertex a y)
  change (∑ j, f j) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have oldzero (i : N) : f (.inl i) = 0 := by simp [f,bankVertex,tableFirst]
  simp only [oldzero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [squareSum, f, bankVertex, tableFirst, paidFirst, ha]
  · intro b _ hba
    apply Finset.sum_eq_zero
    intro p _
    simp [f,bankVertex,tableFirst,hba]
  · simp

variable {N O : Type*} {m n q : ℕ} [Fintype N] [Fintype O] [Fintype Q] [Fintype T]

/-- The actual pulse-reweighted M1 formal relation on the whole layout,
with its two actual aggregate outputs as computed from the proposed material
relation and the fixed code. -/
def tableFormal (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ)
    (name : Fin q ≃ FullName N Q T) (receiver : Fin q → Fin 2) (D z : Fin q → ℝ)
    (δ : ℝ) (C : Matrix (Fin (m+12)) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (angles₁ angles₂ : Fin 2 → Fin (m+12) → ℝ) (t : Fin q → ℝ) :
    Matrix (FullVertex O (Fin (m+12)) Q T) (FullVertex O (Fin (m+12)) Q T) ℝ :=
  combination (fun i => Funded.covectorSquare (tableFirst layout enabled old fallback (name i))) (fun i => D i * t i) +
    ∑ b, combination (tableHessian angles₁ angles₂ b) (C.mulVec (actualMasterOutput receiver z V δ t b))

/-- Automatic register extraction from the actual M1 matrix. The same
position permutation, the same physical coefficients, and the actual two
aggregate outputs determine every entry. -/
theorem tableFormal_principal (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ)
    (name : Fin q ≃ FullName N Q T) (receiver : Fin q → Fin 2) (D z : Fin q → ℝ)
    (δ : ℝ) (C : Matrix (Fin (m+12)) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (angles₁ angles₂ : Fin 2 → Fin (m+12) → ℝ) (t : Fin q → ℝ) (a : Fin 2) (ha : enabled a) :
    let weight := fun j => D (name.symm j) * t (name.symm j)
    (tableFormal layout enabled old fallback name receiver D z δ C V angles₁ angles₂ t).submatrix
      (bankVertex a) (bankVertex a) =
    register (layout a) (fun q τ => weight (.inr (a,.inl (q,τ)))) (fun i p => weight (.inr (a,.inr (i,p))))
      (C.mulVec (actualMasterOutput receiver z V δ t a)) (angles₁ a) (angles₂ a) := by
  intro weight
  rw [← rawRegister_eq]
  ext x y
  let f := tableFirst layout enabled old fallback
  let actualCode := fun b => C.mulVec (actualMasterOutput receiver z V δ t b)
  have hsum : (∑ i, (D i * t i) * (f (name i) (bankVertex a x) * f (name i) (bankVertex a y))) =
      ∑ j, weight j * f j (bankVertex a x) * f j (bankVertex a y) := by
    simpa [weight,mul_assoc] using name.sum_comp (fun j => weight j * f j (bankVertex a x) * f j (bankVertex a y))
  simp only [Matrix.submatrix_apply,tableFormal,combination,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Funded.covectorSquare, Matrix.of_apply,raw_entry]
  change (∑ i, (D i * t i) * (f (name i) (bankVertex a x) * f (name i) (bankVertex a y))) +
    (∑ b, ∑ g, actualCode b g * tableHessian angles₁ angles₂ b g (bankVertex a x) (bankVertex a y)) = _
  rw [hsum, principal_baseline layout enabled old fallback weight a ha x y,
    principal_master a actualCode angles₁ angles₂ x y]
  ring

/-- The actual material master table on a single matrix of genuine firsts.
Computing a principal-register identification and both output exclusions is
internal to the proof. What remains are the two independent geometric
elections from the manuscript: detection of the baseline null lines, and
rank at most two for evaluated full formal nulls. -/
theorem actual_table_independent (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ)
    (name : Fin q ≃ FullName N Q T) (receiver : Fin q → Fin 2) (D z : Fin q → ℝ)
    (δ : ℝ) (hδ : δ ≠ 0) (C : Matrix (Fin (m+12)) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (angles₁ angles₂ : Fin 2 → Fin (m+12) → ℝ)
    (P : Matrix (Fin n) (FullVertex O (Fin (m+12)) Q T) ℝ) :
    let baseline := fun i => Funded.covectorSquare (tableFirst layout enabled old fallback (name i))
    let H := tableHessian (Q := Q) (T := T) (O := O) angles₁ angles₂
    let rows := coordinateMasterRows P baseline receiver D z δ C V H
    let formal := tableFormal layout enabled old fallback name receiver D z δ C V angles₁ angles₂
    CodeHasDistance C → DetectsRelations (actualRows P baseline) receiver D z V →
    (∀ a, ¬ enabled a → ∀ i, receiver i = a → z i = 0) →
    (∀ t, evaluate P (formal t) = 0 → (formal t).rank ≤ 2) →
      Function.Injective (combinationLinearMap rows) := by
  intro baseline H rows formal hdist hdetect hoff hrank
  let ev : Matrix (FullVertex O (Fin (m+12)) Q T) (FullVertex O (Fin (m+12)) Q T) ℝ →ₗ[ℝ]
      Matrix (Fin n) (Fin n) ℝ := {
    toFun := evaluate P
    map_add' := fun x y => by simp [evaluate, Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c x => by simp [evaluate, Matrix.mul_smul, Matrix.smul_mul] }
  have actual (t : Fin q → ℝ) : ev (formal t) = combination rows t := by
    change ev (combination baseline (fun i => D i * t i) +
      ∑ b, combination (H b) (C.mulVec (actualMasterOutput receiver z V δ t b))) =
      combination (masterRows (actualRows P baseline) receiver D z δ C V (fun a g => evaluate P (H a g))) t
    rw [combination_masterRows_eq]
    simp only [map_add,map_sum,combination,map_smul,actualRows] <;> rfl
  apply masterRows_independent_of_funded_registers (actualRows P baseline) receiver D z δ hδ C V
    (fun a g => evaluate P (H a g)) hdist hdetect enabled hoff formal (fun t ht => hrank t ((actual t).trans ht))
    layout (fun a => bankVertex a)
    (fun t a q τ => let k := name.symm (.inr (a,.inl (q,τ))); D k * t k)
    (fun t a i p => let k := name.symm (.inr (a,.inr (i,p))); D k * t k) angles₁ angles₂
  exact fun t a ha => tableFormal_principal layout enabled old fallback name receiver D z δ C V angles₁ angles₂ t a ha

end CriticalEmbedding.Incidence.MasterGroup
