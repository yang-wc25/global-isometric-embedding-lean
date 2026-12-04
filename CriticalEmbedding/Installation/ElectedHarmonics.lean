import CriticalEmbedding.Installation.FourPartMeanInitialGraph
import CriticalEmbedding.Coefficients.Continuation.CommonNumericalElection
import Mathlib.Logic.Equiv.Fintype

/-! # Harmonic separation for the rows of the numerical election

The old row matrix has two batches of `2*n` integer rows. Its nonzero
maximal minors control the signed harmonics of every actual row without
changing the common election, its open window or its saved shifts.
-/

noncomputable section
open Set Matrix
open CriticalEmbedding.Coefficients.Continuation
open scoped BigOperators
namespace CriticalEmbedding.Installation

namespace ElectedHarmonics
abbrev OldLabel (n : ℕ) := Fin (2*n) ⊕ Fin (2*n)
abbrev Register (n : ℕ) := Fin (n/20)

variable {n : ℕ} {A : Matrix (OldLabel n) (Register n) ℤ}

/-- Extend the given short list inside the same original row supply, and
restrict one of the invertible full-size minors to its prescribed rows. -/
theorem oldRows_independent (hA : ElectedOldRowTests n A)
    {k : ℕ} (hk : k ≤ n/20) (e : Fin k ↪ OldLabel n) :
    LinearIndependent ℤ (fun t => A (e t)) := by
  let take : Register n ↪ OldLabel n :=
    (Fin.castLEEmb (show n/20 ≤ 2*n by omega)).trans Function.Embedding.inl
  let first := Fin.castLEEmb hk
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (first.trans take) e
    (first.trans take).injective e.injective
  let full := take.trans σ.toEmbedding
  have hf := Matrix.linearIndependent_rows_of_det_ne_zero (hA.fullMinor full)
  have sub := hf.comp first first.injective
  convert sub using 1
  ext t j
  exact congrArg (fun i => A i j) (hσ t).symm

/-- A single physical old row cannot disappear. -/
theorem oldRow_ne_zero (hn : 20 ≤ n) (hA : ElectedOldRowTests n A) (i : OldLabel n) :
    A i ≠ 0 := by
  let e : Fin 1 ↪ OldLabel n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  exact (oldRows_independent hA (show 1 ≤ n/20 by omega) e).ne_zero 0

theorem oldRow_pair_independent (hn : 40 ≤ n) (hA : ElectedOldRowTests n A)
    {i j : OldLabel n} (hij : i ≠ j) : LinearIndependent ℤ ![A i, A j] := by
  let e : Fin 2 ↪ OldLabel n := ⟨![i,j], by
    intro s t he
    fin_cases s <;> fin_cases t <;> simp_all⟩
  have h := oldRows_independent hA (show 2 ≤ n/20 by omega) e
  convert h using 1
  funext t
  fin_cases t <;> rfl

/-- Every nonzero signed integer harmonic remembers both its elected row
and its order, across both original batches. -/
theorem signedHarmonic_injective (hn : 40 ≤ n) (hA : ElectedOldRowTests n A) :
    Function.Injective (fun q : OldLabel n × {z : ℤ // z ≠ 0} => q.2.val • A q.1) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ heq
  change u.val • A i = v.val • A j at heq
  by_cases hij : i = j
  · subst j
    have hrow := oldRow_ne_zero (by omega) hA i
    obtain ⟨c, hc⟩ : ∃ c, A i c ≠ 0 := by
      by_contra! h
      exact hrow (funext h)
    have hc' : u.val * A i c = v.val * A i c := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun heq c
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ hc hc'))
  · exact (u.property ((oldRow_pair_independent hn hA hij).eq_zero_of_pair' heq).1).elim

/-- The two positive orders and their negatives meet the exact separation
interface of the four-part formal Gram computation. -/
theorem oldHarmonics_separated (hn : 40 ≤ n) (hA : ElectedOldRowTests n A) :
    let k := fun q : OldLabel n × Fin 2 => TerminalFourierData.harmonicOrder q.2 • A q.1
    Function.Injective k ∧ ∀ i j, k i + k j ≠ 0 := by
  intro k
  have hpos (a : Fin 2) : 0 < TerminalFourierData.harmonicOrder a := by
    unfold TerminalFourierData.harmonicOrder
    positivity
  have signed := signedHarmonic_injective hn hA
  constructor
  · intro x y h
    have pair := @signed (x.1, ⟨_, (hpos x.2).ne'⟩) (y.1, ⟨_, (hpos y.2).ne'⟩) h
    refine Prod.ext (congrArg (fun q : OldLabel n × {z : ℤ // z ≠ 0} => q.1) pair) (Fin.ext ?_)
    have ord := congrArg (fun q : OldLabel n × {z : ℤ // z ≠ 0} => q.2.val) pair
    change (x.2.val : ℤ) + 1 = (y.2.val : ℤ) + 1 at ord
    omega
  · intro x y h
    have eq : TerminalFourierData.harmonicOrder x.2 • A x.1 =
        (-TerminalFourierData.harmonicOrder y.2) • A y.1 := by
      simpa only [neg_smul] using (eq_neg_of_add_eq_zero_left h)
    have pair := @signed (x.1, ⟨_, (hpos x.2).ne'⟩)
      (y.1, ⟨_, neg_ne_zero.mpr (hpos y.2).ne'⟩) eq
    have ord := congrArg (fun q : OldLabel n × {z : ℤ // z ≠ 0} => q.2.val) pair
    change TerminalFourierData.harmonicOrder x.2 = -TerminalFourierData.harmonicOrder y.2 at ord
    linarith [hpos x.2, hpos y.2]

section Master
variable {Master L M : Type*} {Row Axis : Master → Type*} {V : M → Type*}
    (T : TerminalFourierData (Register n) (OldLabel n) L M V)
    (owner : L → Master) (U V' : (l : L) → Row (owner l))
    (reg : (m : Master) → Axis m ↪ Register n)

/-- Insert one master's register into the common torus, filling the other
coordinates with zero. -/
def extendRegister {Q P S : Type*} [Zero S] (e : Q ↪ P) (v : Q → S) (p : P) : S :=
  ((Function.partialInv e p).map v).getD 0

theorem extendRegister_apply {Q P S : Type*} [Zero S] (e : Q ↪ P) (v : Q → S) (j : Q) :
    extendRegister e v (e j) = v j := by simp [extendRegister, Function.partialInv_left e.injective]

/-- Read the elementary public rows of the actual elected master array,
in the same torus coordinates as the two batches of old rows. -/
def withElectedRows (A : Matrix (OldLabel n) (Register n) ℤ)
    (a : ∀ m, Row m × Axis m → ℤ) : TerminalFourierData (Register n) (OldLabel n) L M V :=
  { T with residualRow := A
           primaryU := fun l => extendRegister (reg (owner l)) (fun j => a _ (U l,j))
           primaryV := fun l => extendRegister (reg (owner l)) (fun j => a _ (V' l,j)) }

/-- The three actual public comparison rows in the normalized real window. -/
def normalizedTriple (z : ∀ m, Row m × Axis m → ℝ) (q : L × Fin 3) : Register n → ℝ :=
  let u := extendRegister (reg (owner q.1)) (fun j => z _ (U q.1,j))
  let v := extendRegister (reg (owner q.1)) (fun j => z _ (V' q.1,j))
  ![u,v,u+v] q.2

theorem normalizedTriple_elected (a : ∀ m, Row m × Axis m → ℤ) (N : Master → ℕ)
    (q : L × Fin 3) (j : Register n) :
    normalizedTriple owner U V' reg (fun m => scaledIntegerVector (a m) (N m)) q j =
      (((withElectedRows T owner U V' reg A a).masterRow q j : ℤ) : ℝ) / N (owner q.1) := by
  rcases q with ⟨l,i⟩
  fin_cases i <;> cases he : Function.partialInv (reg (owner l)) j <;>
    simp [normalizedTriple, TerminalFourierData.masterRow, withElectedRows,
      extendRegister, he, scaledIntegerVector, add_div]

variable {O I S : Type*}
  (D : SlowDebit.FourPartData O (OldLabel n) I L S M)

/-- Only active modes on a single actual axis must share a denominator.
Tests inside the real window transfer to its restored integer master
rows. Old-row separation is supplied by the same elected full minor. -/
theorem rowSeparation_of_normalized_window (hn : 40 ≤ n) (hA : ElectedOldRowTests n A)
    (a : ∀ m, Row m × Axis m → ℤ) (N : Master → ℕ)
    (sameOwner : ∀ i ∈ D.axes, ∀ l ∈ TerminalFourierData.activeMasterLabels D i,
      ∀ q ∈ TerminalFourierData.activeMasterLabels D i, owner l.1 = owner q.1)
    (window : let f := normalizedTriple owner U V' reg (fun m => scaledIntegerVector (a m) (N m))
      ∀ i ∈ D.axes, Set.InjOn f (TerminalFourierData.activeMasterLabels D i) ∧
        ∀ l ∈ TerminalFourierData.activeMasterLabels D i,
        ∀ q ∈ TerminalFourierData.activeMasterLabels D i, f l + f q ≠ 0) :
    (withElectedRows T owner U V' reg A a).RowSeparation D := by
  let T' := withElectedRows T owner U V' reg A a
  have h := normalizedTriple_elected (A := A) T owner U V' reg a N
  have old := oldHarmonics_separated hn hA
  refine ⟨?_, ?_, old.1.injOn, fun l _ q _ => old.2 l q⟩
  · intro i hi l hl q hq eq
    apply (window i hi).1 hl hq
    ext j
    rw [h, h, sameOwner i hi l hl q hq]
    change T'.masterRow l = T'.masterRow q at eq
    rw [show T'.masterRow l j = T'.masterRow q j from congrFun eq j]
  · intro i hi l hl q hq eq
    apply (window i hi).2 l hl q hq
    ext j
    simp only [Pi.add_apply, Pi.zero_apply, h, sameOwner i hi l hl q hq, ← add_div, ← Int.cast_add]
    have coordinate : T'.masterRow l j + T'.masterRow q j = 0 := congrFun eq j
    rw [coordinate]
    simp

end Master

section Election
variable {Master Shift L M O I S : Type*} {Name Row Axis : Master → Type*}
    [∀ m, Fintype (Row m)]
    {V : M → Type*}

/-- Extract all the original witnesses together, with the old harmonic
conclusions unconditionally and the four-part interface whenever the
particular elected real window imposes its per-axis master tests. -/
theorem with_common_election (hn : 40 ≤ n)
    (template : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift))
    (Nmin : Master → ℕ) (test : Shift → Prop)
    (elect : HasCommonNumericalElection n template W Nmin test)
    (T : TerminalFourierData (Register n) (OldLabel n) L M V)
    (D : SlowDebit.FourPartData O (OldLabel n) I L S M)
    (owner : L → Master) (U V' : (l : L) → Row (owner l))
    (reg : (m : Master) → Axis m ↪ Register n) :
    ∃ (N₁ N₂ : ℕ) (A : Matrix (OldLabel n) (Register n) ℤ) (N : Master → ℕ)
      (a : ∀ m, Row m × Axis m → ℤ) (b : ∀ m, Matrix (Name m) (Axis m) ℤ) (s : Shift),
      0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧ (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
      ((fun i j => (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i),
        ((fun m => scaledIntegerVector (a m) (N m)),
          fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m), s) ∈ W ∧
      (∀ m i j, (b m i j : ℚ) / N m = ∑ k, template m i k * ((a m (k,j) : ℚ) / N m)) ∧
      test s ∧ (∀ i, A i ≠ 0) ∧
      Function.Injective (fun q : OldLabel n × {c : ℤ // c ≠ 0} => q.2.val • A q.1) ∧
      let T' := withElectedRows T owner U V' reg A a
      Function.Injective T'.harmonicRow ∧ (∀ i j, T'.harmonicRow i + T'.harmonicRow j ≠ 0) ∧
      ((∀ i ∈ D.axes, ∀ l ∈ TerminalFourierData.activeMasterLabels D i,
        ∀ q ∈ TerminalFourierData.activeMasterLabels D i, owner l.1 = owner q.1) →
       (∀ w ∈ W, ∀ i ∈ D.axes,
        let f := normalizedTriple owner U V' reg w.2.1.1
        Set.InjOn f (TerminalFourierData.activeMasterLabels D i) ∧
          ∀ l ∈ TerminalFourierData.activeMasterLabels D i,
          ∀ q ∈ TerminalFourierData.activeMasterLabels D i, f l + f q ≠ 0) →
       T'.RowSeparation D) := by
  obtain ⟨N₁,N₂,A,N,a,b,s,h₁,h₂,hA,hN,hW,hexact,hs⟩ := elect
  have hold := oldHarmonics_separated hn hA
  refine ⟨N₁,N₂,A,N,a,b,s,h₁,h₂,hA,hN,hW,hexact,hs,oldRow_ne_zero (by omega) hA,
    signedHarmonic_injective hn hA,hold.1,hold.2,?_⟩
  intro howner hwindow
  exact rowSeparation_of_normalized_window T owner U V' reg D hn hA a N howner (hwindow _ hW)

end Election

#print axioms oldRows_independent
#print axioms oldRow_ne_zero
#print axioms oldRow_pair_independent
#print axioms signedHarmonic_injective
#print axioms oldHarmonics_separated
#print axioms extendRegister_apply
#print axioms normalizedTriple_elected
#print axioms rowSeparation_of_normalized_window
#print axioms with_common_election
end ElectedHarmonics
end CriticalEmbedding.Installation
