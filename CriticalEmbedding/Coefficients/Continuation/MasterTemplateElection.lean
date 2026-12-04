import CriticalEmbedding.Coefficients.Continuation.FiniteResidueCRT
import CriticalEmbedding.Incidence.AlgebraTargets
import Mathlib.LinearAlgebra.Matrix.Integer

/-! One common denominator per master in the numerical election at lines 1165–1177.
Public sums and the five-slot and shifted-pair rows are evaluated from the same
elementary array as in lines 409–435. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric CriticalEmbedding.Incidence

/-- Every sufficiently large choice of one scale per master is realized in the same
prescribed joint neighborhood. The coordinate type of each master can be a product
of its elementary name type and its register-axis type. -/
theorem commonMasterScalesInOpen {Master : Type*} [Fintype Master] {Coord : Master → Type*}
    [∀ m, Fintype (Coord m)] (v : ∀ m, Coord m → ℝ) (U : Set (∀ m, Coord m → ℝ))
    (hU : IsOpen U) (hv : v ∈ U) :
    ∃ N₀ : Master → ℕ, ∀ N : Master → ℕ, (∀ m, N₀ m ≤ N m) →
      (∀ m, 0 < N m) ∧ ∃ a : ∀ m, Coord m → ℤ, (fun m => scaledIntegerVector (a m) (N m)) ∈ U := by
  classical
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU v hv
  have perMaster (m : Master) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n ∧
      ∃ a : Coord m → ℤ, ‖scaledIntegerVector a n - v m‖ < η := by
    obtain ⟨n₀, h⟩ := finiteCoprimeResiduesAtAllLargeScales (P := Fin 0)
      (fun _ => 1) (fun _ => zero_lt_one) (fun p => Fin.elim0 p)
      (fun _ _ => 0) (v m) η hη
    refine ⟨n₀, ?_⟩
    intro n hn
    obtain ⟨hpos, a, _, hnear⟩ := h n hn
    exact ⟨hpos, a, hnear⟩
  choose N₀ hN₀ using perMaster
  refine ⟨N₀, ?_⟩
  intro N hN
  choose hpos a ha using fun m => hN₀ m (N m) (hN m)
  refine ⟨hpos, a, hball ?_⟩
  rw [mem_ball, dist_eq_norm]
  exact (pi_norm_lt_iff hη).mpr ha

/-- The third public reading is exactly the sum of the two elementary readings
after division by their shared denominator. -/
theorem commonScalePublicSum {Axis : Type*} (u v : Axis → ℤ) (N : ℕ) :
    scaledIntegerVector (u + v) N = scaledIntegerVector u N + scaledIntegerVector v N := by
  funext i
  simp [scaledIntegerVector, add_div]

/-- All five zero-coupling measured firsts are the existing funded quintuple
formula, with the single integer numerator constructed from the same rows. -/
theorem commonScaleQuintupleFirst {Axis : Type*} (B D β : Axis → ℤ) (N : ℕ) (t : Fin 5) :
    scaledIntegerVector (fun i => B i + (t.val : ℤ) * D i + (t.val : ℤ) ^ 3 * β i) N =
      Funded.quintupleFirst (scaledIntegerVector B N) (scaledIntegerVector D N) (fun _ => 0)
        (scaledIntegerVector β N) 0 (t.val : ℝ) := by
  funext i
  simp [scaledIntegerVector, Funded.quintupleFirst, div_eq_mul_inv]
  <;> ring

/-- The two shifted names in the funded triple retain their common private
elementary row and their respective fixed real shifts. -/
theorem commonScaleTripleFirsts {Axis : Type*} (u v e : Axis → ℤ) (N : ℕ) (c d : ℝ) (i : Axis) :
    ((u i : ℝ) - c * (e i : ℝ)) / N = scaledIntegerVector u N i - c * scaledIntegerVector e N i ∧
    ((v i : ℝ) - d * (e i : ℝ)) / N = scaledIntegerVector v N i - d * scaledIntegerVector e N i := by
  dsimp [scaledIntegerVector]
  constructor <;> ring

/-- The same common scale acts quadratically on the paper's actual covector square. -/
theorem commonScaleFundedSquare {Axis : Type*} (a : Axis → ℤ) (N : ℕ) :
    Funded.covectorSquare (scaledIntegerVector a N) =
      (N : ℝ)⁻¹ ^ 2 • Funded.covectorSquare (fun i => (a i : ℝ)) := by
  ext i j
  simp [Funded.covectorSquare, scaledIntegerVector, div_eq_mul_inv]
  <;> ring

/-- Clearing all coefficients of one rational template matrix at once preserves
every elementary rational row. Every derived row has an integer numerator at that
very denominator. Empty matrices are included. -/
theorem commonRationalTemplateDenominator {Name Row Axis : Type*}
    [Fintype Name] [Fintype Row] (T : Matrix Name Row ℚ) (a : Matrix Row Axis ℤ)
    (N : ℕ) (hN : 0 < N) :
    0 < T.den * N ∧
      (∀ i j, (((T.den : ℤ) * a i j : ℤ) : ℚ) / (T.den * N : ℕ) = (a i j : ℚ) / N) ∧
      ∀ i j, (((T.num * a) i j : ℤ) : ℚ) / (T.den * N : ℕ) =
        (T * a.map (fun z => (z : ℚ) / N)) i j := by
  have hd : 0 < T.den := Nat.pos_of_ne_zero T.den_ne_zero
  have hdq : (T.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr T.den_ne_zero
  refine ⟨Nat.mul_pos hd hN, ?_, ?_⟩
  · intro i j
    push_cast
    field_simp [hdq, Nat.cast_ne_zero.mpr hN.ne']
  · intro i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Nat.cast_mul,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← T.num_div_den i k]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- Elect a single set of integer elementary and named arrays across all masters.
The normalized elementary data lie in the prescribed joint open set. Every
rational template evaluates *exactly* to its named numerator divided by the
same master denominator as its elementary inputs. -/
theorem electIntegralMasterTemplatesInOpen {Master : Type*} [Fintype Master]
    {Name Row Axis : Master → Type*} [∀ m, Fintype (Name m)] [∀ m, Fintype (Row m)]
    [∀ m, Fintype (Axis m)] (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (v : ∀ m, Row m × Axis m → ℝ) (U : Set (∀ m, Row m × Axis m → ℝ))
    (hU : IsOpen U) (hv : v ∈ U) (Nmin : Master → ℕ) :
    ∃ (N : Master → ℕ) (a : ∀ m, Row m × Axis m → ℤ)
      (derived : ∀ m, Matrix (Name m) (Axis m) ℤ),
      (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧ (fun m => scaledIntegerVector (a m) (N m)) ∈ U ∧
      ∀ m i j, (derived m i j : ℚ) / N m =
        ∑ k, T m i k * ((a m (k, j) : ℚ) / N m) := by
  obtain ⟨N₀, hlarge⟩ := commonMasterScalesInOpen v U hU hv
  let n (m : Master) := max (N₀ m) (Nmin m)
  obtain ⟨hn, raw, hraw⟩ := hlarge n (fun m => le_max_left _ _)
  let A (m : Master) : Matrix (Row m) (Axis m) ℤ := fun i j => raw m (i, j)
  let N (m : Master) := (T m).den * n m
  let a (m : Master) (ij : Row m × Axis m) := ((T m).den : ℤ) * raw m ij
  have hcleared (m : Master) := commonRationalTemplateDenominator (T m) (A m) (n m) (hn m)
  have hscale (m : Master) (ij : Row m × Axis m) :
      (a m ij : ℚ) / N m = (raw m ij : ℚ) / n m := by
    rcases ij with ⟨i, j⟩
    exact (hcleared m).2.1 i j
  refine ⟨N, a, fun m => (T m).num * A m, ?_, ?_, ?_⟩
  · intro m
    exact ⟨(hcleared m).1, (le_max_right (N₀ m) (Nmin m)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (T m).den_ne_zero))⟩
  · have heq : (fun m => scaledIntegerVector (a m) (N m)) =
        (fun m => scaledIntegerVector (raw m) (n m)) := by
      funext m ij
      have h := congrArg (fun q : ℚ => (q : ℝ)) (hscale m ij)
      simpa [scaledIntegerVector] using h
    rwa [heq]
  · intro m i j
    calc
      (((T m).num * A m) i j : ℚ) / N m = (T m * (A m).map (fun z => (z : ℚ) / n m)) i j :=
        (hcleared m).2.2 i j
      _ = ∑ k, T m i k * ((a m (k, j) : ℚ) / N m) := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun q : ℚ => T m i k * q) (hscale m (k, j)).symm

/-- The same election may be made inside an open set prescribing *both* the
elementary entries and all of the genuinely derived named entries in every master. -/
theorem electMasterTemplatesInJointOpen {Master : Type*} [Fintype Master]
    {Name Row Axis : Master → Type*} [∀ m, Fintype (Name m)] [∀ m, Fintype (Row m)]
    [∀ m, Fintype (Axis m)] (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (v : ∀ m, Row m × Axis m → ℝ)
    (W : Set ((∀ m, Row m × Axis m → ℝ) × (∀ m, Name m × Axis m → ℝ))) (hW : IsOpen W)
    (hv : (v, fun m (ij : Name m × Axis m) => ∑ k, (T m ij.1 k : ℝ) * v m (k, ij.2)) ∈ W)
    (Nmin : Master → ℕ) :
    ∃ (N : Master → ℕ) (a : ∀ m, Row m × Axis m → ℤ) (b : ∀ m, Matrix (Name m) (Axis m) ℤ),
      (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
      ((fun m => scaledIntegerVector (a m) (N m)),
       fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m) ∈ W ∧
      ∀ m i j, (b m i j : ℚ) / N m = ∑ k, T m i k * ((a m (k, j) : ℚ) / N m) := by
  let read (data : ∀ m, Row m × Axis m → ℝ) (m : Master) (ij : Name m × Axis m) :=
    ∑ k, (T m ij.1 k : ℝ) * data m (k, ij.2)
  have hread : Continuous read := by
    apply continuous_pi
    intro m
    apply continuous_pi
    intro ij
    exact continuous_finsetSum _ fun k _ => continuous_const.mul
      ((continuous_apply (k, ij.2)).comp (continuous_apply m))
  let graph (data : ∀ m, Row m × Axis m → ℝ) := (data, read data)
  obtain ⟨N, a, b, hN, hnear, hnames⟩ := electIntegralMasterTemplatesInOpen T v
    (graph ⁻¹' W) (hW.preimage (continuous_id.prodMk hread)) hv Nmin
  refine ⟨N, a, b, hN, ?_, hnames⟩
  have hderived : (fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m) =
      read (fun m => scaledIntegerVector (a m) (N m)) := by
    funext m ij
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hnames m ij.1 ij.2)
    simpa [read, scaledIntegerVector] using h
  rw [hderived]
  exact hnear

#print axioms commonMasterScalesInOpen
#print axioms commonScalePublicSum
#print axioms commonScaleQuintupleFirst
#print axioms commonScaleTripleFirsts
#print axioms commonScaleFundedSquare
#print axioms commonRationalTemplateDenominator
#print axioms electIntegralMasterTemplatesInOpen
#print axioms electMasterTemplatesInJointOpen

end CriticalEmbedding.Coefficients.Continuation
