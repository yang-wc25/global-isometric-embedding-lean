import CriticalEmbedding.Coefficients.Continuation.CommonNumericalElection
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Restoration of the directed shifts after the two old integer scales are
known, manuscript lines 1165–1182. Every directed slot uses the scale of its
own old row. The real window is expressed in normalized comparison coordinates. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped Classical

/-- Scale of an actual old row according to its integral batch. -/
def oldBatchScale {n : ℕ} (N₁ N₂ : ℕ) (i : Fin (2 * n) ⊕ Fin (2 * n)) : ℝ :=
  Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i

theorem oldBatchScale_pos {n : ℕ} {N₁ N₂ : ℕ} (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (i : Fin (2 * n) ⊕ Fin (2 * n)) : 0 < oldBatchScale N₁ N₂ i := by
  cases i with
  | inl _ =>
    change (0 : ℝ) < (N₁ : ℝ)
    exact_mod_cast h₁
  | inr _ =>
    change (0 : ℝ) < (N₂ : ℝ)
    exact_mod_cast h₂

/-- Diagonal continuous linear equivalence from normalized shifts to the actual
directed shifts used by the restored integer readings. -/
noncomputable def directedShiftScaleEquiv {n : ℕ} {Slot : Type*}
    (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n)) (N₁ N₂ : ℕ) (h₁ : 0 < N₁) (h₂ : 0 < N₂) :
    (Slot → ℝ) ≃L[ℝ] (Slot → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (oldBatchScale N₁ N₂ (owner i)) (oldBatchScale_pos h₁ h₂ (owner i)).ne')

theorem directedShiftScaleEquiv_apply {n : ℕ} {Slot : Type*}
    (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n)) (N₁ N₂ : ℕ) (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (c : Slot → ℝ) (i : Slot) :
    directedShiftScaleEquiv owner N₁ N₂ h₁ h₂ c i = oldBatchScale N₁ N₂ (owner i) * c i := by
  simp [directedShiftScaleEquiv, mul_comm]

/-- Scaling the whole normalized reading, including the shift times the same
unscaled incident scalar, gives the integer-row reading with its restored shift. -/
theorem restoredDirectedReading {n : ℕ} {Slot : Type*}
    (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n)) (N₁ N₂ : ℕ) (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ)
    (c : Slot → ℝ) (i : Slot) (u : Fin (n / 20) → ℝ) (x : ℝ) :
    oldBatchScale N₁ N₂ (owner i) *
      (dotProduct (fun j => (A (owner i) j : ℝ) / oldBatchScale N₁ N₂ (owner i)) u + c i * x) =
      dotProduct (fun j => (A (owner i) j : ℝ)) u + directedShiftScaleEquiv owner N₁ N₂ h₁ h₂ c i * x := by
  let k := oldBatchScale N₁ N₂ (owner i)
  have hk : k ≠ 0 := (oldBatchScale_pos h₁ h₂ (owner i)).ne'
  have hrow : k * dotProduct (fun j => (A (owner i) j : ℝ) / k) u =
      dotProduct (fun j => (A (owner i) j : ℝ)) u := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [directedShiftScaleEquiv_apply, mul_add, hrow]
  ring

variable {Master Slot : Type*} [Fintype Master] [Fintype Slot] {Row Name Axis : Master → Type*}
  [∀ m, Fintype (Row m)] [∀ m, Fintype (Name m)] [∀ m, Fintype (Axis m)]

/-- The normalized cover and the restored shift share the old matrix, its two
scales and the same integral master representation. -/
def HasRestoredNumericalElection (n : ℕ) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × (Slot → ℝ)))
    (Nmin : Master → ℕ) (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n)) (test : (Slot → ℝ) → Prop) : Prop :=
  ∃ (N₁ N₂ : ℕ) (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ)
    (N : Master → ℕ) (a : ∀ m, Row m × Axis m → ℤ) (b : ∀ m, Matrix (Name m) (Axis m) ℤ)
    (normalized actual : Slot → ℝ), 0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧
    (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
    ((fun i j => (A i j : ℝ) / oldBatchScale N₁ N₂ i),
      ((fun m => scaledIntegerVector (a m) (N m)),
        fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m), normalized) ∈ W ∧
    (∀ m i j, (b m i j : ℚ) / N m = ∑ k, T m i k * ((a m (k, j) : ℚ) / N m)) ∧
    (∀ i, actual i = oldBatchScale N₁ N₂ (owner i) * normalized i) ∧ test actual

/-- Precompose the actual denominator forms with the diagonal equivalence once
the integral row scales are known, then finish in the original normalized shift
fiber with all integer entries unchanged. -/
theorem commonNumericalElectionRestored {D : Type*} [Fintype D] {n : ℕ} (hn : 0 < n)
    (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × (Slot → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ)
    (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n))
    (L : D → (Slot → ℝ) →L[ℝ] ℝ) (hL : ∀ d, L d ≠ 0) :
    HasRestoredNumericalElection n T W Nmin owner (fun actual => ∀ d, L d actual ≠ 0) := by
  obtain ⟨N₁, N₂, A, N, a, b, s₀, h₁, h₂, hA, hN, hwindow, hmaster, _⟩ :=
    commonNumericalElection (D := Fin 0) hn T W hW hseed Nmin (fun _ => 0) (fun i => Fin.elim0 i)
  let old : OldRealArray n := fun i j => (A i j : ℝ) / oldBatchScale N₁ N₂ i
  let pair : MasterRealArrays Row Name Axis := ((fun m => scaledIntegerVector (a m) (N m)),
    fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m)
  let U := (fun s : Slot → ℝ => (old, pair, s)) ⁻¹' W
  have hU : IsOpen U :=
    hW.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let e := directedShiftScaleEquiv owner N₁ N₂ h₁ h₂
  let pulled (d : D) := (L d).comp e.toContinuousLinearMap
  have hpulled (d : D) : pulled d ≠ 0 := by
    intro hz
    apply hL d
    ext y
    have h := DFunLike.congr_fun hz (e.symm y)
    simpa [pulled] using h
  obtain ⟨s, hs, havoids⟩ := existsAvoidingFiniteLinearZeros pulled hpulled U hU ⟨s₀, hwindow⟩
  exact ⟨N₁, N₂, A, N, a, b, s, e s, h₁, h₂, hA, hN, hs, hmaster,
    directedShiftScaleEquiv_apply owner N₁ N₂ h₁ h₂ s, havoids⟩

/-- In particular all genuine directed two-slot denominators may be tested
on the restored shifts, regardless of the two slots' batch memberships. -/
theorem commonNumericalElectionRestoredDirected {D : Type*} [Fintype D] {n : ℕ} (hn : 0 < n)
    (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × (Slot → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ)
    (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n))
    (left right : D → Slot) (hdistinct : ∀ d, left d ≠ right d)
    (u v : D → ℝ) (hnonzero : ∀ d, u d ≠ 0 ∨ v d ≠ 0) :
    HasRestoredNumericalElection n T W Nmin owner
      (fun actual => ∀ d, u d * actual (left d) + v d * actual (right d) ≠ 0) := by
  let L (d : D) : (Slot → ℝ) →L[ℝ] ℝ :=
    u d • ContinuousLinearMap.proj (left d) + v d • ContinuousLinearMap.proj (right d)
  obtain ⟨probe, _, hprobe⟩ := existsDirectedShiftsWithNonzeroDenominators left right hdistinct u v
    hnonzero univ isOpen_univ ⟨0, mem_univ _⟩
  have hL (d : D) : L d ≠ 0 := by
    intro h
    exact hprobe d (by simpa [L] using DFunLike.congr_fun h probe)
  exact commonNumericalElectionRestored hn T W hW hseed Nmin owner L hL

#print axioms oldBatchScale_pos
#print axioms directedShiftScaleEquiv_apply
#print axioms restoredDirectedReading
#print axioms commonNumericalElectionRestored
#print axioms commonNumericalElectionRestoredDirected

end CriticalEmbedding.Coefficients.Continuation
