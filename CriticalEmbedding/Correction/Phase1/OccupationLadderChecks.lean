module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted square sums for a creation and annihilation operator

In the occupation basis at TeX 2661–2672, one coordinate is the active
occupation and the remaining coordinates are included in the spectator
index. An energy of exponent k is a squared norm of grade k/2.
-/

public section
noncomputable section
namespace CriticalEmbedding.Correction.Phase1

variable {ι : Type*}

def occupationEnergy (spectatorDegree : ι → ℕ) (k : ℕ) (f : ℕ × ι → ℂ) (i : ℕ × ι) : ℝ :=
  ((i.1 : ℝ) + spectatorDegree i.2 + 1)^k * ‖f i‖^2

/-- The standard Gaussian annihilation operator in one active coordinate. -/
@[expose] def lowerOccupationCoeff (f : ℕ × ι → ℂ) (i : ℕ × ι) : ℂ :=
  (Real.sqrt ((i.1 : ℝ) + 1) : ℂ) * f (i.1 + 1, i.2)

/-- The standard creation operator, with zero output on the active vacuum. -/
@[expose] def raiseOccupationCoeff (f : ℕ × ι → ℂ) : ℕ × ι → ℂ
  | (0, _) => 0
  | (p+1, r) => (Real.sqrt ((p : ℝ) + 1) : ℂ) * f (p, r)

/-- Evaluation of the annihilated coefficient on an active occupation. -/
theorem lowerOccupationCoeff_apply (f : ℕ × ι → ℂ) (p : ℕ) (r : ι) :
    lowerOccupationCoeff f (p, r) = (Real.sqrt ((p : ℝ)+1) : ℂ) * f (p+1, r) := rfl

/-- The creation operator has zero output on the active vacuum. -/
theorem raiseOccupationCoeff_zero (f : ℕ × ι → ℂ) (r : ι) :
    raiseOccupationCoeff f (0, r) = 0 := rfl

/-- Evaluation of the created coefficient above the active vacuum. -/
theorem raiseOccupationCoeff_succ (f : ℕ × ι → ℂ) (p : ℕ) (r : ι) :
    raiseOccupationCoeff f (p+1, r) = (Real.sqrt ((p : ℝ)+1) : ℂ) * f (p, r) := rfl

private def raiseIndex (i : ℕ × ι) : ℕ × ι := (i.1 + 1, i.2)

private theorem raiseIndex_injective : Function.Injective (raiseIndex (ι := ι)) := by
  rintro ⟨p,s⟩ ⟨q,t⟩ h
  have hp : p + 1 = q + 1 := congrArg Prod.fst h
  have hs : s = t := congrArg Prod.snd h
  exact Prod.ext (Nat.succ.inj hp) hs

private theorem spectrum_energy_nonneg (d : ι → ℕ) (k : ℕ) (f : ℕ × ι → ℂ) (i : ℕ × ι) :
    0 ≤ occupationEnergy d k f i := by
  unfold occupationEnergy
  positivity

private theorem norm_sq_ladder_factor (p : ℕ) (z : ℂ) :
    ‖(Real.sqrt ((p : ℝ) + 1) : ℂ) * z‖ ^ 2 = ((p : ℝ) + 1) * ‖z‖^2 := by
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]

private theorem ladder_weight_bounds {x n : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hxn : x ≤ n) (k : ℕ) :
    n^k*x ≤ (n+1)^(k+1) ∧ (n+1)^k*x ≤ 2^k*n^(k+1) := by
  have hn0 : 0 ≤ n := by linarith
  have hn1 : n ≤ n+1 := by linarith
  have htwo : n+1 ≤ 2*n := by linarith
  constructor
  · rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hn0 hn1 k) (hxn.trans hn1) hx (by positivity)
  · calc
      (n+1)^k*x ≤ (2*n)^k*n :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) htwo k) hxn hx (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring

private theorem ladder_energy_bounds (d : ι → ℕ) (k : ℕ) (f : ℕ × ι → ℂ) (i : ℕ × ι) :
    occupationEnergy d k (lowerOccupationCoeff f) i ≤ occupationEnergy d (k+1) f (raiseIndex i) ∧
    occupationEnergy d k (raiseOccupationCoeff f) (raiseIndex i) ≤
      (2:ℝ)^k * occupationEnergy d (k+1) f i := by
  rcases i with ⟨p,r⟩
  let n := (p : ℝ) + d r + 1
  have hds : (0 : ℝ) ≤ d r := Nat.cast_nonneg _
  have hn : (1 : ℝ) ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hp : (p : ℝ) + 1 ≤ n := by dsimp [n]; linarith
  obtain ⟨hlo, hhi⟩ := ladder_weight_bounds hn (by positivity) hp k
  have hr : (p : ℝ) + 1 + d r + 1 = n+1 := by dsimp [n]; ring
  simp only [occupationEnergy, lowerOccupationCoeff, raiseIndex, raiseOccupationCoeff,
    Nat.cast_add, Nat.cast_one, hr, norm_sq_ladder_factor]
  constructor
  · calc
      _ = (n^k * ((p:ℝ)+1)) * ‖f (p+1,r)‖^2 := by dsimp [n]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
  · calc
      _ = ((n+1)^k * ((p:ℝ)+1)) * ‖f (p,r)‖^2 := by ring
      _ ≤ ((2:ℝ)^k*n^(k+1))*‖f (p,r)‖^2 := mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      _ = _ := by dsimp [n]; ring

/-- Both ladder operators cost half a grade. The squared annihilation estimate
has constant one. The squared creation estimate has constant 2^k, independent
of the sequence, its support and the spectator occupations. -/
theorem occupationLadders_weighted_square_sum (d : ι → ℕ) (k : ℕ) (f : ℕ × ι → ℂ)
    (hf : Summable (occupationEnergy d (k+1) f)) :
    let L := occupationEnergy d k (lowerOccupationCoeff f)
    let C := occupationEnergy d k (raiseOccupationCoeff f)
    Summable L ∧ (∑' i, L i) ≤ (∑' i, occupationEnergy d (k+1) f i) ∧
    Summable C ∧ (∑' i, C i) ≤ (2:ℝ)^k * ∑' i, occupationEnergy d (k+1) f i := by
  let W := occupationEnergy d (k+1) f
  let L := occupationEnergy d k (lowerOccupationCoeff f)
  let C := occupationEnergy d k (raiseOccupationCoeff f)
  have hshift := raiseIndex_injective (ι := ι)
  have hcomp : Summable (W ∘ raiseIndex) := hf.comp_injective hshift
  have hlo (i : ℕ × ι) : L i ≤ (W ∘ raiseIndex) i := (ladder_energy_bounds d k f i).1
  have hL : Summable L := .of_nonneg_of_le (spectrum_energy_nonneg _ _ _) hlo hcomp
  have hhi (i : ℕ × ι) : (C ∘ raiseIndex) i ≤ (2:ℝ)^k * W i := (ladder_energy_bounds d k f i).2
  have hmajor : Summable (fun i ↦ (2:ℝ)^k * W i) := hf.mul_left _
  have hC : Summable (C ∘ raiseIndex) := .of_nonneg_of_le
    (fun i ↦ spectrum_energy_nonneg _ _ _ (raiseIndex i)) hhi hmajor
  have hzero (i : ℕ × ι) (hi : i ∉ Set.range raiseIndex) : C i = 0 := by
    rcases i with ⟨p,r⟩
    cases p with
    | zero => simp [C, occupationEnergy, raiseOccupationCoeff]
    | succ p => exact (hi ⟨(p,r), rfl⟩).elim
  have hsum : HasSum C (tsum (C ∘ raiseIndex)) := (hshift.hasSum_iff hzero).mp hC.hasSum
  refine ⟨hL, (hL.tsum_le_tsum hlo hcomp).trans
    (tsum_comp_le_tsum_of_inj hf (spectrum_energy_nonneg _ _ _) hshift), hsum.summable, ?_⟩
  exact hsum.tsum_eq.trans_le ((hC.tsum_le_tsum hhi hmajor).trans_eq (hf.tsum_mul_left _))

private theorem ladder_factor_twice (p : ℕ) (z : ℂ) :
    (Real.sqrt ((p : ℝ) + 1) : ℂ) * ((Real.sqrt ((p : ℝ) + 1) : ℂ) * z) =
      (((p : ℝ) + 1 : ℝ) : ℂ) * z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

/-- The number operator has eigenvalue p on a coefficient in the active
occupation p, and the reverse composition shifts that eigenvalue by one. -/
theorem occupationLadders_number_operators (f : ℕ × ι → ℂ) (i : ℕ × ι) :
    lowerOccupationCoeff (raiseOccupationCoeff f) i = ((i.1 : ℂ) + 1) * f i ∧
    raiseOccupationCoeff (lowerOccupationCoeff f) i = (i.1 : ℂ) * f i := by
  rcases i with ⟨p,r⟩
  constructor
  · simpa [lowerOccupationCoeff, raiseOccupationCoeff] using ladder_factor_twice p (f (p,r))
  · cases p with
    | zero => simp [raiseOccupationCoeff]
    | succ p =>
      simpa [lowerOccupationCoeff, raiseOccupationCoeff] using ladder_factor_twice p (f (p+1,r))

/-- The actual single-coordinate coefficient operators obey the canonical
commutator on every array, including the vacuum and arbitrary spectator modes. -/
theorem occupationLadders_commutator (f : ℕ × ι → ℂ) :
    lowerOccupationCoeff (raiseOccupationCoeff f) -
      raiseOccupationCoeff (lowerOccupationCoeff f) = f := by
  funext i
  obtain ⟨h₁,h₂⟩ := occupationLadders_number_operators f i
  change lowerOccupationCoeff (raiseOccupationCoeff f) i -
    raiseOccupationCoeff (lowerOccupationCoeff f) i = f i
  rw [h₁,h₂]
  ring

/-- For forcing supported in total degrees at most D, annihilation kills
degrees at least D, while creation is supported through D+1. -/
theorem occupationLadders_degree_support (d : ι → ℕ) (D : ℕ) (f : ℕ × ι → ℂ)
    (hf : ∀ i : ℕ × ι, D < i.1 + d i.2 → f i = 0) :
    (∀ i : ℕ × ι, D ≤ i.1 + d i.2 → lowerOccupationCoeff f i = 0) ∧
    (∀ i : ℕ × ι, D+1 < i.1 + d i.2 → raiseOccupationCoeff f i = 0) := by
  constructor
  · rintro ⟨p,r⟩ hp
    have h : D < (p+1) + d r := by change D ≤ p + d r at hp; omega
    simp [lowerOccupationCoeff, hf (p+1,r) h]
  · rintro ⟨p,r⟩ hp
    cases p with
    | zero => rfl
    | succ p =>
      have h : D < p + d r := by change D+1 < (p+1) + d r at hp; omega
      simp [raiseOccupationCoeff, hf (p,r) h]

#print axioms lowerOccupationCoeff_apply
#print axioms raiseOccupationCoeff_zero
#print axioms raiseOccupationCoeff_succ
#print axioms occupationLadders_number_operators
#print axioms occupationLadders_commutator
#print axioms occupationLadders_degree_support
#print axioms occupationLadders_weighted_square_sum

end CriticalEmbedding.Correction.Phase1
