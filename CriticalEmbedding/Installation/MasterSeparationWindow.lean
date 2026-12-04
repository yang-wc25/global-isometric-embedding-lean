import CriticalEmbedding.Installation.ElectedHarmonics

/-! # A nonempty master-separation window for the same numerical election

Each forbidden equality or opposition is tested on a concrete coefficient
coordinate of the elementary public slots. The free raw arrays are varied
with the old array and final shifts held fixed, always rebuilding the named
template rows from the new elementary array.
-/

noncomputable section
open Set Matrix
open scoped BigOperators Classical
open CriticalEmbedding.Coefficients.Continuation
namespace CriticalEmbedding.Installation
namespace MasterSeparationWindow
open ElectedHarmonics

/-- Paper register lengths and the two disjoint blocks inside the common torus. -/
abbrev Width (n : ℕ) := (n/20)/5

def register {n : ℕ} (m : Fin 2) : Fin (Width n) ↪ Register n where
  toFun j := ⟨m.val * Width n + j.val, by
    have hj := j.isLt
    fin_cases m <;> simp [Width] at hj ⊢ <;> omega⟩
  inj' := by intro i j h; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val h)

theorem register_disjoint {n : ℕ} : Disjoint (range (register (n := n) 0)) (range (register (n := n) 1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  have eq := congrArg Fin.val h
  have hi := i.isLt
  simp [register] at eq
  omega

def registerCoordinate {n : ℕ} (hn : 100 ≤ n) : Fin (Width n) := ⟨0, by unfold Width; omega⟩

private def codeValue (N t : ℕ) (k : Fin 3) : ℕ :=
  ![2*N+t, 5*N+t, 7*N+2*t] k

private theorem code_pos (N : ℕ) (t : Fin N) (k : Fin 3) : 0 < codeValue N t.val k := by
  have ht := t.isLt
  fin_cases k <;> simp [codeValue] <;> omega

private theorem code_injective (N : ℕ) :
    Function.Injective (fun q : Fin N × Fin 3 => codeValue N q.1.val q.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi := i.isLt
  have hj := j.isLt
  fin_cases b <;> fin_cases c <;> simp [codeValue] at h ⊢ <;> try omega

variable {Master L : Type*} {Row Axis : Master → Type*}
  (owner : L → Master) (U V : (l : L) → Row (owner l))
  (j₀ : (m : Master) → Axis m)

abbrev Raw (Row Axis : Master → Type*) := (m : Master) → Row m × Axis m → ℝ

/-- The actual two elementary slot names on the active group list. -/
def slot (s : Finset L) (x : s × Fin 2) : Sigma Row :=
  ⟨owner x.1.val, ![U x.1.val,V x.1.val] x.2⟩

/-- Scalar evaluations of the two elementary rows and their public sum at
one fixed coordinate of their own register. -/
def reading (q : L × Fin 3) : Raw Row Axis →L[ℝ] ℝ :=
  let m := owner q.1
  let base : Raw Row Axis →L[ℝ] (Row m × Axis m → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun t => Row t × Axis t → ℝ) m
  let coord (r : Row m) : Raw Row Axis →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row m × Axis m => ℝ) (r,j₀ m)).comp base
  ![coord (U q.1), coord (V q.1), coord (U q.1) + coord (V q.1)] q.2

/-- A direction for the true coordinate projections. Across one active
axis the values on the u, v and u+v slots occupy three disjoint positive
integer intervals, including the exact sum identity. -/
theorem exists_distinguishing_direction (s : Finset L)
    (hs : Function.Injective (slot owner U V s)) :
    ∃ z : Raw Row Axis, Function.Injective (fun q : s × Fin 3 =>
      reading owner U V j₀ (q.1.val,q.2) z) ∧
      ∀ q : s × Fin 3, 0 < reading owner U V j₀ (q.1.val,q.2) z := by
  let N := Fintype.card s + 1
  let idx (l : s) : Fin N := (Fintype.equivFin s l).castSucc
  let c (q : s × Fin 2) : ℝ :=
    ![((2*N+(idx q.1).val : ℕ) : ℝ), ((5*N+(idx q.1).val : ℕ) : ℝ)] q.2
  let num := Function.extend (slot owner U V s) c (fun _ => 0)
  let z : Raw Row Axis := fun m t => num ⟨m,t.1⟩
  have hU (l : s) : z _ (U l.val, j₀ _) = ((2*N+(idx l).val : ℕ) : ℝ) :=
    hs.extend_apply c (fun _ => 0) (l,0)
  have hV (l : s) : z _ (V l.val, j₀ _) = ((5*N+(idx l).val : ℕ) : ℝ) :=
    hs.extend_apply c (fun _ => 0) (l,1)
  have value (l : s) (k : Fin 3) :
      reading owner U V j₀ (l.val,k) z = (codeValue N (idx l).val k : ℝ) := by
    fin_cases k
    · exact hU l
    · exact hV l
    · change z _ (U l.val,j₀ _) + z _ (V l.val,j₀ _) = _
      rw [hU,hV]
      change _ = ((7*N+2*(idx l).val : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨z,?_,?_⟩
  · rintro ⟨l,k⟩ ⟨t,b⟩ eq
    change reading _ _ _ _ (_,_) _ = reading _ _ _ _ (_,_) _ at eq
    rw [value, value] at eq
    have he : codeValue N (idx l).val k = codeValue N (idx t).val b := by exact_mod_cast eq
    have hf := @code_injective N (idx l,k) (idx t,b) he
    refine Prod.ext ((Fintype.equivFin s).injective ?_) (congrArg (fun q : Fin N × Fin 3 => q.2) hf)
    apply Fin.ext
    exact congrArg (fun q : Fin N × Fin 3 => q.1.val) hf
  · rintro ⟨l,k⟩
    rw [value]
    exact_mod_cast code_pos N (idx l) k

abbrev Triple (s : Finset L) := ↥s × Fin 3
abbrev Wall (s : Finset L) := {p : Triple s × Triple s // p.1 ≠ p.2} ⊕ (Triple s × Triple s)

def wall (s : Finset L) : Wall s → Raw Row Axis →L[ℝ] ℝ :=
  let r := fun q : Triple s => reading owner U V j₀ (q.1.val,q.2)
  Sum.elim (fun p => r p.val.1 - r p.val.2) (fun p => r p.1 + r p.2)

/-- The nonidentity check holds for each literal equality and opposition
of the specified labels, including the opposite of a label with itself. -/
theorem wall_ne_zero (s : Finset L) (hslots : Function.Injective (slot owner U V s))
    (i : Wall s) : wall owner U V j₀ s i ≠ 0 := by
  obtain ⟨z,hinj,hpos⟩ := exists_distinguishing_direction owner U V j₀ s hslots
  intro h
  have hz := DFunLike.congr_fun h z
  cases i with
  | inl p =>
    exact p.property (hinj (sub_eq_zero.mp hz))
  | inr p =>
    exact (add_pos (hpos p.1) (hpos p.2)).ne' hz

variable {n : ℕ} {O R I S M : Type*}
    (D : SlowDebit.FourPartData O R I L S M)
    (reg : (m : Master) → Axis m ↪ Register n)

def axisModes (i : I) : Finset L := D.modes.filter (fun l => D.code i l ≠ 0)

theorem active_iff (i : I) (q : L × Fin 3) :
    q ∈ TerminalFourierData.activeMasterLabels D i ↔ q.1 ∈ axisModes D i := by
  simp [TerminalFourierData.activeMasterLabels,axisModes]

theorem normalizedTriple_registerCoordinate (z : Raw Row Axis) (q : L × Fin 3) :
    normalizedTriple owner U V reg z q (reg (owner q.1) (j₀ _)) = reading owner U V j₀ q z := by
  rcases q with ⟨l,k⟩
  fin_cases k <;> simp [normalizedTriple,reading,extendRegister_apply]

/-- The finite scalar tests imply the vector-valued tests on actual
extended master registers, comparing both readings at the same point. -/
theorem normalized_separation (z : Raw Row Axis)
    (sameOwner : ∀ i ∈ D.axes, ∀ p ∈ TerminalFourierData.activeMasterLabels D i,
      ∀ q ∈ TerminalFourierData.activeMasterLabels D i, owner p.1 = owner q.1)
    (hz : ∀ (i : D.axes) (t : Wall (axisModes D i.val)), wall owner U V j₀ _ t z ≠ 0) :
    let f := normalizedTriple owner U V reg z
    ∀ i ∈ D.axes, Set.InjOn f (TerminalFourierData.activeMasterLabels D i) ∧
      ∀ l ∈ TerminalFourierData.activeMasterLabels D i, ∀ q ∈ TerminalFourierData.activeMasterLabels D i,
        f l + f q ≠ 0 := by
  intro f i hi
  let test (q : L × Fin 3) (hq : q ∈ TerminalFourierData.activeMasterLabels D i) :
      Triple (axisModes D i) := (⟨q.1,(active_iff D i q).mp hq⟩,q.2)
  have val := normalizedTriple_registerCoordinate owner U V j₀ reg z
  constructor
  · intro p hp q hq eq
    by_contra ne
    have hne : test p hp ≠ test q hq := fun h => ne (congrArg
      (fun u : Triple (axisModes D i) => (u.1.val,u.2)) h)
    apply hz ⟨i,hi⟩ (Sum.inl ⟨(test p hp,test q hq),hne⟩)
    apply sub_eq_zero.mpr
    change reading owner U V j₀ p z = reading owner U V j₀ q z
    rw [← val p, ← val q, sameOwner i hi p hp q hq]
    exact congrFun eq _
  · intro p hp q hq eq
    apply hz ⟨i,hi⟩ (Sum.inr (test p hp,test q hq))
    change reading owner U V j₀ p z + reading owner U V j₀ q z = 0
    rw [← val p, ← val q, sameOwner i hi p hp q hq]
    exact congrFun eq _

/-- The support condition on the actual code gives the common master of
all the live modes on an axis, without inspecting material derivatives. -/
theorem same_owner_of_code (assignment : I → Master)
    (hcode : ∀ i ∈ D.axes, ∀ l ∈ D.modes, D.code i l ≠ 0 → owner l = assignment i)
    (i : I) (hi : i ∈ D.axes) (p : L × Fin 3) (hp : p ∈ TerminalFourierData.activeMasterLabels D i)
    (q : L × Fin 3) (hq : q ∈ TerminalFourierData.activeMasterLabels D i) :
    owner p.1 = owner q.1 := by
  have live (t : L × Fin 3) (ht : t ∈ TerminalFourierData.activeMasterLabels D i) :=
    Finset.mem_filter.mp ((active_iff D i t).mp ht)
  exact (hcode i hi _ (live p hp).1 (live p hp).2).trans
    (hcode i hi _ (live q hq).1 (live q hq).2).symm

/-- A public group contributes two distinct elementary names, alongside
any additional private elementary names belonging to its master. -/
abbrev ElementarySlot (Group Private : Master → Type*) (m : Master) :=
  (Group m × Fin 2) ⊕ Private m

def firstSlot {Group Private : Master → Type*} (l : Sigma Group) : ElementarySlot Group Private l.1 :=
  Sum.inl (l.2,0)

def secondSlot {Group Private : Master → Type*} (l : Sigma Group) : ElementarySlot Group Private l.1 :=
  Sum.inl (l.2,1)

/-- For the explicit public/private inventory, distinct labels really do
give distinct slots in the same dependent array fed to the election. -/
theorem public_slot_injective {Group Private : Master → Type*} (s : Finset (Sigma Group)) :
    Function.Injective (slot Sigma.fst (firstSlot (Private := Private)) secondSlot s) := by
  let decode : Sigma (ElementarySlot Group Private) → Option (Sigma Group × Fin 2) :=
    fun x => match x.2 with
      | .inl (g,k) => some (⟨x.1,g⟩,k)
      | .inr _ => none
  have back (q : ↥s × Fin 2) :
      decode (slot Sigma.fst firstSlot secondSlot s q) = some (q.1.val,q.2) := by
    rcases q with ⟨l,k⟩
    fin_cases k <;> rfl
  intro p q h
  have e := congrArg decode h
  rw [back,back,Option.some.injEq] at e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun x : Sigma Group × Fin 2 => x.2) e)

section Windows
include j₀
variable {Name : Master → Type*} [Fintype Master] [∀ m, Fintype (Row m)]
    [∀ m, Fintype (Axis m)] [∀ m, Fintype (Name m)] {Shift : Type*}

omit [∀ m, Fintype (Name m)] in
/-- Restrict the given open numerical window, with a new witness still on
the graph of the same numerical template. Noncollision of the restored
characters follows for every point in the new window. -/
theorem exists_good_window [TopologicalSpace Shift]
    (template : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift))
    (hW : IsOpen W) (seed : HasNumericalSeed n template W)
    (hslot : ∀ i ∈ D.axes, Function.Injective (slot owner U V (axisModes D i)))
    (sameOwner : ∀ i ∈ D.axes, ∀ p ∈ TerminalFourierData.activeMasterLabels D i,
      ∀ q ∈ TerminalFourierData.activeMasterLabels D i, owner p.1 = owner q.1) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ HasNumericalSeed n template W' ∧
      ∀ w ∈ W', ∀ i ∈ D.axes, let f := normalizedTriple owner U V reg w.2.1.1
        Set.InjOn f (TerminalFourierData.activeMasterLabels D i) ∧
        ∀ p ∈ TerminalFourierData.activeMasterLabels D i, ∀ q ∈ TerminalFourierData.activeMasterLabels D i,
          f p + f q ≠ 0 := by
  classical
  obtain ⟨old,z₀,shift,hw₀⟩ := seed
  let Graph (z : Raw Row Axis) : OldRealArray n × MasterRealArrays Row Name Axis × Shift :=
    (old,(z,fun m ij => ∑ k, (template m ij.1 k : ℝ)*z m (k,ij.2)),shift)
  have hgraph : Continuous Graph := by unfold Graph; fun_prop
  let Index := (i : D.axes) × Wall (axisModes D i.val)
  let H (p : Index) : Raw Row Axis →L[ℝ] ℝ := wall owner U V j₀ _ p.2
  have hH (p : Index) : H p ≠ 0 := wall_ne_zero owner U V j₀ _
    (hslot p.1.val p.1.property) p.2
  obtain ⟨z,hz,ht⟩ := existsAvoidingFiniteLinearZeros H hH (Graph ⁻¹' W)
    (hW.preimage hgraph) ⟨z₀,hw₀⟩
  let Good : Set (Raw Row Axis) := ⋂ p : Index, {a | H p a ≠ 0}
  let W' := W ∩ (fun w : OldRealArray n × MasterRealArrays Row Name Axis × Shift => w.2.1.1) ⁻¹' Good
  have hGood : IsOpen Good := isOpen_iInter_of_finite (fun p => (nonzeroLinearFormOpenDense (H p) (hH p)).1)
  have hW' : IsOpen W' := hW.inter (hGood.preimage (by fun_prop))
  have hz' : Graph z ∈ W' := ⟨hz,Set.mem_iInter.mpr ht⟩
  refine ⟨W',Set.inter_subset_left,hW',⟨_,hz'⟩,⟨old,z,shift,hz'⟩,?_⟩
  intro w hw
  apply normalized_separation owner U V j₀ D reg _ sameOwner
  intro i t
  exact Set.mem_iInter.mp hw.2 ⟨i,t⟩

/-- Run the actual upstream integer election in the refined window.
The original real window, all original row tests, exact named master
template identities, final shifts, and the installed separation concern
the very same elected tuple. -/
theorem elect_separated_rows [NormedAddCommGroup Shift] [NormedSpace ℝ Shift]
    {B : Type*} [Fintype B] {Fib : M → Type*}
    (hn : 40 ≤ n) (base : TerminalFourierData (Register n) (OldLabel n) L M Fib)
    (debit : SlowDebit.FourPartData O (OldLabel n) I L S M)
    (template : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift))
    (hW : IsOpen W) (seed : HasNumericalSeed n template W) (Nmin : Master → ℕ)
    (den : B → Shift →L[ℝ] ℝ) (hden : ∀ b, den b ≠ 0)
    (hslot : ∀ i ∈ debit.axes, Function.Injective (slot owner U V (axisModes debit i)))
    (sameOwner : ∀ i ∈ debit.axes, ∀ p ∈ TerminalFourierData.activeMasterLabels debit i,
      ∀ q ∈ TerminalFourierData.activeMasterLabels debit i, owner p.1 = owner q.1) :
    ∃ (N₁ N₂ : ℕ) (A : Matrix (OldLabel n) (Register n) ℤ) (N : Master → ℕ)
      (a : ∀ m, Row m × Axis m → ℤ) (b : ∀ m, Matrix (Name m) (Axis m) ℤ) (s : Shift),
      0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧ (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
      ((fun i j => (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i),
        ((fun m => scaledIntegerVector (a m) (N m)),
          fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m), s) ∈ W ∧
      (∀ m t j, (b m t j : ℚ) / N m = ∑ k, template m t k * ((a m (k,j) : ℚ) / N m)) ∧
      (∀ b, den b s ≠ 0) ∧ Function.Injective (fun q : OldLabel n × {c : ℤ // c ≠ 0} => q.2.val • A q.1) ∧
      (withElectedRows base owner U V reg A a).RowSeparation debit := by
  obtain ⟨W',hsub,hopen,_,hseed,hrows⟩ := exists_good_window owner U V j₀ debit reg
    template W hW seed hslot sameOwner
  have elect := commonNumericalElection (n := n) (by omega) template W' hopen hseed Nmin den hden
  obtain ⟨N₁,N₂,A,N,a,b,s,h₁,h₂,hA,hN,hmem,hexact,hshift,_,hsigned,_,_,hsep⟩ :=
    with_common_election hn template W' Nmin _ elect base debit owner U V reg
  exact ⟨N₁,N₂,A,N,a,b,s,h₁,h₂,hA,hN,hsub hmem,hexact,hshift,hsigned,hsep sameOwner hrows⟩

end Windows

#print axioms register_disjoint
#print axioms exists_distinguishing_direction
#print axioms wall_ne_zero
#print axioms active_iff
#print axioms normalizedTriple_registerCoordinate
#print axioms normalized_separation
#print axioms same_owner_of_code
#print axioms public_slot_injective
#print axioms exists_good_window
#print axioms elect_separated_rows
end MasterSeparationWindow
end CriticalEmbedding.Installation
