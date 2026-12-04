import CriticalEmbedding.Coefficients.Continuation.TangentCharacterDetection
import CriticalEmbedding.Coefficients.Continuation.MasterTemplateElection
import CriticalEmbedding.Coefficients.Continuation.ShiftHyperplaneElection

/-! One numerical election in the joint real window of manuscript lines
1123–1196. A feasible point uses named master rows computed from its elementary
rows. The old integer rows, the integral masters and the final real shifts are
selected successively in open slices of that same window. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped Classical

/-- One integer array carries the full minor, prime, angular and real tangent
conclusions. The bounds refer to its original unscaled integer rows. -/
structure ElectedOldRowTests (n : ℕ)
    (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ) : Prop where
  fullMinor : ∀ e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n)), (A.submatrix e id).det ≠ 0
  primeCount : ∀ p : ℕ, p.Prime → ∀ v : Fin (n / 20) → ZMod p, v ≠ 0 →
    7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod p)) v ≠ 0).card
  angleCount : ∀ θ φ : Fin (n / 20) → AddCircle (2 * Real.pi), θ ≠ φ →
    7 * n / 5 ≤ (Finset.univ.filter fun i => integerRowCharacter (A i) θ ≠ integerRowCharacter (A i) φ).card
  tangentCounts : ∀ v : Fin (n / 20) → ℝ, v ≠ 0 →
    (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v = 0).card < n / 20 ∧
    7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v ≠ 0).card

variable {Master Shift : Type*} {Name Row Axis : Master → Type*}
  [Fintype Master] [∀ m, Fintype (Name m)] [∀ m, Fintype (Row m)] [∀ m, Fintype (Axis m)]

abbrev OldRealArray (n : ℕ) := Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℝ

abbrev MasterRealArrays (Row Name Axis : Master → Type*) :=
  (∀ m, Row m × Axis m → ℝ) × (∀ m, Name m × Axis m → ℝ)

/-- Feasibility in the numerical window is tested on the actual rational
template graph, including all named rows in the ambient condition. -/
def HasNumericalSeed (n : ℕ) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift)) : Prop :=
  ∃ (old : OldRealArray n) (v : ∀ m, Row m × Axis m → ℝ) (s : Shift),
    (old, (v, fun m (ij : Name m × Axis m) => ∑ k, (T m ij.1 k : ℝ) * v m (k, ij.2)), s) ∈ W

/-- One tuple of witnesses realizes all the conditions, including the exact
normalized master row identities and the final predicate on the real shifts. -/
def HasCommonNumericalElection (n : ℕ) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift))
    (Nmin : Master → ℕ) (shiftTest : Shift → Prop) : Prop :=
  ∃ (N₁ N₂ : ℕ) (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ)
    (N : Master → ℕ) (a : ∀ m, Row m × Axis m → ℤ)
    (b : ∀ m, Matrix (Name m) (Axis m) ℤ) (s : Shift),
    0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧ (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
    ((fun i j => (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i),
      ((fun m => scaledIntegerVector (a m) (N m)),
        fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m), s) ∈ W ∧
    (∀ m i j, (b m i j : ℚ) / N m = ∑ k, T m i k * ((a m (k, j) : ℚ) / N m)) ∧ shiftTest s

private theorem electNumericalWithShiftTest [TopologicalSpace Shift] {n : ℕ} (hn : 0 < n)
    (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ)
    (test : Shift → Prop) (htest : ∀ U : Set Shift, IsOpen U → U.Nonempty → ∃ s ∈ U, test s) :
    HasCommonNumericalElection n T W Nmin test := by
  obtain ⟨old₀, v, s₀, h₀⟩ := hseed
  let master₀ : MasterRealArrays Row Name Axis :=
    (v, fun m (ij : Name m × Axis m) => ∑ k, (T m ij.1 k : ℝ) * v m (k, ij.2))
  let O := (fun old : OldRealArray n => (old, master₀, s₀)) ⁻¹' W
  have hO : IsOpen O := hW.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨N₁, N₂, h₁, h₂, A, hA, hminor, hprime, hangle, htangent⟩ :=
    integralRowsSeparateAnglesAndTangentsInOpen hn O hO ⟨old₀, h₀⟩
  let old : OldRealArray n := fun i j =>
    (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i
  let V := (fun pair : MasterRealArrays Row Name Axis => (old, pair, s₀)) ⁻¹' W
  have hV : IsOpen V :=
    hW.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  obtain ⟨N, a, b, hN, hmaster, hexact⟩ := electMasterTemplatesInJointOpen T v V hV hA Nmin
  let pair : MasterRealArrays Row Name Axis :=
    ((fun m => scaledIntegerVector (a m) (N m)),
      fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m)
  let U := (fun s : Shift => (old, pair, s)) ⁻¹' W
  have hU : IsOpen U :=
    hW.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨s, hsW, hgood⟩ := htest U hU ⟨s₀, hmaster⟩
  exact ⟨N₁, N₂, A, N, a, b, s, h₁, h₂, ⟨hminor, hprime, hangle, htangent⟩, hN,
    hsW, hexact, hgood⟩

/-- All fixed nonzero real linear denominators are avoided after the old and
master integer arrays have been elected in the same joint window. -/
theorem commonNumericalElection [NormedAddCommGroup Shift] [NormedSpace ℝ Shift]
    {D : Type*} [Fintype D] {n : ℕ} (hn : 0 < n) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × Shift))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ)
    (L : D → Shift →L[ℝ] ℝ) (hL : ∀ d, L d ≠ 0) :
    HasCommonNumericalElection n T W Nmin (fun s => ∀ d, L d s ≠ 0) :=
  electNumericalWithShiftTest hn T W hW hseed Nmin _ (existsAvoidingFiniteLinearZeros L hL)

/-- The directed pair denominators may be supplied by their actual two slots
and coefficients. Distinct slots and a nonzero coefficient pair certify all
the forms used by this single election. -/
theorem commonNumericalElectionDirected {Slot D : Type*} [Fintype Slot] [Fintype D]
    {n : ℕ} (hn : 0 < n) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × (Slot → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ)
    (left right : D → Slot) (hdistinct : ∀ d, left d ≠ right d)
    (u v : D → ℝ) (hnonzero : ∀ d, u d ≠ 0 ∨ v d ≠ 0) :
    HasCommonNumericalElection n T W Nmin (fun s => ∀ d, u d * s (left d) + v d * s (right d) ≠ 0) :=
  electNumericalWithShiftTest hn T W hW hseed Nmin _
    (existsDirectedShiftsWithNonzeroDenominators left right hdistinct u v hnonzero)

#print axioms commonNumericalElection
#print axioms commonNumericalElectionDirected

end CriticalEmbedding.Coefficients.Continuation
