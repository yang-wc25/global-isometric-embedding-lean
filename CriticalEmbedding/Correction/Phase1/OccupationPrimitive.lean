module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single compatible primitive on two occupation directions

This is the standard two-annihilation-operator model used after the fixed
Gaussian change of basis in TeX 2693–2706. Spectator occupations are kept
as an arbitrary index. The chosen primitive is complex-linear and vanishes
when both active occupations are zero, including nonzero spectator modes.
The weighted estimate is a bound on every polynomially weighted coefficient
seminorm; identifying these coefficients with physical Schwartz functions
remains a separate analytic theorem.
-/

public section
noncomputable section

namespace CriticalEmbedding.Correction.Phase1

variable {ι : Type*}

def occupationStep (p : ℕ) : ℂ := (Real.sqrt ((p : ℝ) + 1) : ℂ)

private theorem occupationStep_ne_zero (p : ℕ) : occupationStep p ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private theorem occupationStep_norm_ge_one (p : ℕ) : 1 ≤ ‖occupationStep p‖ := by
  rw [occupationStep, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) p])

def firstOccupationAnnihilation :
    (ℕ → ℕ → ι → ℂ) →ₗ[ℂ] (ℕ → ℕ → ι → ℂ) where
  toFun f p q r := occupationStep p * f (p+1) q r
  map_add' f g := by ext p q r; simp [mul_add]
  map_smul' a f := by ext p q r; simp [mul_assoc, mul_comm]

def secondOccupationAnnihilation :
    (ℕ → ℕ → ι → ℂ) →ₗ[ℂ] (ℕ → ℕ → ι → ℂ) where
  toFun f p q r := occupationStep q * f p (q+1) r
  map_add' f g := by ext p q r; simp [mul_add]
  map_smul' a f := by ext p q r; simp [mul_assoc, mul_comm]

def occupationPrimitiveCoeff (a b : ℕ → ℕ → ι → ℂ) : ℕ → ℕ → ι → ℂ
  | 0, 0, _ => 0
  | 0, q+1, r => b 0 q r / occupationStep q
  | p+1, q, r => a p q r / occupationStep p

/-- One fixed linear choice, used for every compatible forcing pair. -/
def occupationPrimitive :
    ((ℕ → ℕ → ι → ℂ) × (ℕ → ℕ → ι → ℂ)) →ₗ[ℂ] (ℕ → ℕ → ι → ℂ) where
  toFun f := occupationPrimitiveCoeff f.1 f.2
  map_add' f g := by
    ext p q r
    cases p <;> cases q <;> simp [occupationPrimitiveCoeff, add_div]
  map_smul' a f := by
    ext p q r
    cases p <;> cases q <;> simp [occupationPrimitiveCoeff, mul_div_assoc]

/-- Exact compatible integration in the two standard Gaussian directions. -/
theorem occupationPrimitive_spec (a b : ℕ → ℕ → ι → ℂ)
    (hcompat : secondOccupationAnnihilation a = firstOccupationAnnihilation b) :
    firstOccupationAnnihilation (occupationPrimitive (a, b)) = a ∧
    secondOccupationAnnihilation (occupationPrimitive (a, b)) = b ∧
    (∀ r, occupationPrimitive (a, b) 0 0 r = 0) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · ext p q r
    change occupationStep p * (a p q r / occupationStep p) = a p q r
    exact mul_div_cancel₀ _ (occupationStep_ne_zero p)
  · ext p q r
    cases p with
    | zero =>
      change occupationStep q * (b 0 q r / occupationStep q) = b 0 q r
      exact mul_div_cancel₀ _ (occupationStep_ne_zero q)
    | succ p =>
      have hc := congrFun (congrFun (congrFun hcompat p) q) r
      change occupationStep q * a p (q+1) r =
        occupationStep p * b (p+1) q r at hc
      change occupationStep q * (a p (q+1) r / occupationStep p) = b (p+1) q r
      rw [← mul_div_assoc, hc]
      exact mul_div_cancel_left₀ _ (occupationStep_ne_zero p)

private theorem weighted_occupation_step (k n p : ℕ) (C : ℝ) (z : ℂ)
    (hz : ((n : ℝ) + 1)^k * ‖z‖ ≤ C) :
    (((n+1 : ℕ) : ℝ) + 1)^k * ‖z / occupationStep p‖ ≤ (2 : ℝ)^k * C := by
  have hd : ‖z / occupationStep p‖ ≤ ‖z‖ := by
    rw [Complex.norm_div]
    exact div_le_self (norm_nonneg _) (occupationStep_norm_ge_one p)
  have hw : (((n+1 : ℕ) : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  calc
    (((n+1 : ℕ) : ℝ) + 1)^k * ‖z / occupationStep p‖ ≤
        (((n+1 : ℕ) : ℝ) + 1)^k * ‖z‖ :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (2 * ((n : ℝ) + 1))^k * ‖z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw k) (norm_nonneg _)
    _ = (2 : ℝ)^k * (((n : ℝ) + 1)^k * ‖z‖) := by rw [mul_pow]; ring
    _ ≤ (2 : ℝ)^k * C := mul_le_mul_of_nonneg_left hz (by positivity)

/-- Every fixed weighted coefficient grade is preserved by the same primitive.
The factor `2^k` is the cost of shifting one occupation, not a new input grade. -/
theorem occupationPrimitive_grade_bound (a b : ℕ → ℕ → ι → ℂ)
    (spectatorDegree : ι → ℕ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ p q r, (((p + q + spectatorDegree r : ℕ) : ℝ) + 1)^k * ‖a p q r‖ ≤ C)
    (hb : ∀ p q r, (((p + q + spectatorDegree r : ℕ) : ℝ) + 1)^k * ‖b p q r‖ ≤ C) :
    ∀ p q r, (((p + q + spectatorDegree r : ℕ) : ℝ) + 1)^k *
      ‖occupationPrimitive (a,b) p q r‖ ≤ (2 : ℝ)^k * C := by
  intro p q r
  cases p with
  | zero =>
    cases q with
    | zero =>
      change _ * ‖(0 : ℂ)‖ ≤ _
      simp only [norm_zero, mul_zero]
      exact mul_nonneg (by positivity) hC
    | succ q =>
      simpa [occupationPrimitive, occupationPrimitiveCoeff,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        weighted_occupation_step k (0+q+spectatorDegree r) q C (b 0 q r) (hb 0 q r)
  | succ p =>
    simpa [occupationPrimitive, occupationPrimitiveCoeff,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      weighted_occupation_step k (p+q+spectatorDegree r) p C (a p q r) (ha p q r)

private def occupationParent : (ℕ × ℕ × ι) →
    (ℕ × ℕ × ι) ⊕ ((ℕ × ℕ × ι) ⊕ ι)
  | (0, 0, r) => .inr (.inr r)
  | (0, q+1, r) => .inr (.inl (0, q, r))
  | (p+1, q, r) => .inl (p, q, r)

private theorem occupationParent_injective :
    Function.Injective (occupationParent (ι := ι)) := by
  rintro ⟨p,q,r⟩ ⟨p',q',r'⟩ h
  cases p <;> cases p' <;> cases q <;> cases q' <;>
    simp_all [occupationParent]

/-- The same linear primitive is bounded on every weighted occupation ℓ²
grade. The choice of a parent occupation is injective into two copies of the
forcing indices, so summation does not introduce a dimension or multiplicity
loss. Compatibility is only needed for the right-inverse equation above. -/
theorem occupationPrimitive_weighted_square_sum (a b : ℕ → ℕ → ι → ℂ)
    (spectatorDegree : ι → ℕ) (k : ℕ)
    (ha : Summable fun i : ℕ × ℕ × ι ↦
      ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
        ‖a i.1 i.2.1 i.2.2‖)^2)
    (hb : Summable fun i : ℕ × ℕ × ι ↦
      ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
        ‖b i.1 i.2.1 i.2.2‖)^2) :
    let A := fun i : ℕ × ℕ × ι ↦
      ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
        ‖a i.1 i.2.1 i.2.2‖)^2
    let B := fun i : ℕ × ℕ × ι ↦
      ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
        ‖b i.1 i.2.1 i.2.2‖)^2
    let U := fun i : ℕ × ℕ × ι ↦
      ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
        ‖occupationPrimitive (a,b) i.1 i.2.1 i.2.2‖)^2
    Summable U ∧ (∑' i, U i) ≤ ((2 : ℝ)^k)^2 * ((∑' i, A i) + ∑' i, B i) := by
  let A := fun i : ℕ × ℕ × ι ↦
    ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
      ‖a i.1 i.2.1 i.2.2‖)^2
  let B := fun i : ℕ × ℕ × ι ↦
    ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
      ‖b i.1 i.2.1 i.2.2‖)^2
  let U := fun i : ℕ × ℕ × ι ↦
    ((((i.1 + i.2.1 + spectatorDegree i.2.2 : ℕ) : ℝ) + 1)^k *
      ‖occupationPrimitive (a,b) i.1 i.2.1 i.2.2‖)^2
  let W : (ℕ × ℕ × ι) ⊕ ((ℕ × ℕ × ι) ⊕ ι) → ℝ :=
    Sum.elim A (Sum.elim B (fun _ => 0))
  have hW : HasSum W ((∑' i, A i) + ((∑' i, B i) + 0)) := by
    apply HasSum.sum
    · exact ha.hasSum
    · apply HasSum.sum
      · exact hb.hasSum
      · exact hasSum_zero
  have hWnonneg (i) : 0 ≤ W i := by
    rcases i with i | i
    · exact sq_nonneg _
    · rcases i with i | i
      · exact sq_nonneg _
      · exact le_rfl
  have hpoint (i : ℕ × ℕ × ι) :
      U i ≤ ((2 : ℝ)^k)^2 * W (occupationParent i) := by
    rcases i with ⟨p,q,r⟩
    cases p with
    | zero =>
      cases q with
      | zero => simp [U, W, occupationParent, occupationPrimitive, occupationPrimitiveCoeff]
      | succ q =>
        have hs := weighted_occupation_step k (q+spectatorDegree r) q
          ((((q+spectatorDegree r : ℕ) : ℝ)+1)^k * ‖b 0 q r‖) (b 0 q r) le_rfl
        have hs2 := pow_le_pow_left₀ (by positivity) hs 2
        simpa [U, W, B, occupationParent, occupationPrimitive, occupationPrimitiveCoeff,
          mul_pow, mul_assoc, add_assoc, add_comm, add_left_comm] using hs2
    | succ p =>
      have hs := weighted_occupation_step k (p+q+spectatorDegree r) p
        ((((p+q+spectatorDegree r : ℕ) : ℝ)+1)^k * ‖a p q r‖) (a p q r) le_rfl
      have hs2 := pow_le_pow_left₀ (by positivity) hs 2
      simpa [U, W, A, occupationParent, occupationPrimitive, occupationPrimitiveCoeff,
        mul_pow, mul_assoc, add_assoc, add_comm, add_left_comm] using hs2
  have hcomp := hW.summable.comp_injective occupationParent_injective
  have hmajor := hcomp.mul_left (((2 : ℝ)^k)^2)
  have hU : Summable U := .of_nonneg_of_le (fun i => sq_nonneg _) hpoint hmajor
  change Summable U ∧ (∑' i, U i) ≤ ((2 : ℝ)^k)^2 * ((∑' i, A i) + ∑' i, B i)
  refine ⟨hU, ?_⟩
  calc
    (∑' i, U i) ≤ ∑' i, ((2 : ℝ)^k)^2 * W (occupationParent i) :=
      hU.tsum_le_tsum hpoint hmajor
    _ = ((2 : ℝ)^k)^2 * ∑' i, W (occupationParent i) := hcomp.tsum_mul_left _
    _ ≤ ((2 : ℝ)^k)^2 * ∑' i, W i :=
      mul_le_mul_of_nonneg_left
        (tsum_comp_le_tsum_of_inj hW.summable hWnonneg occupationParent_injective)
        (sq_nonneg _)
    _ = ((2 : ℝ)^k)^2 * ((∑' i, A i) + ∑' i, B i) := by rw [hW.tsum_eq, add_zero]

/-- The factor in the actual Gaussian derivatives after orthonormalizing the
two rows is retained. This is a single linear primitive for the chosen m. -/
def gaussianOccupationPrimitive (m : ℝ) :
    ((ℕ → ℕ → ι → ℂ) × (ℕ → ℕ → ι → ℂ)) →ₗ[ℂ] (ℕ → ℕ → ι → ℂ) :=
  ((Real.sqrt (2*m) : ℂ)⁻¹) • occupationPrimitive

/-- The same primitive solves both √(2m) a_j equations, including their
shared spectator vacuum. No forcing-dependent choice is made. -/
theorem gaussianOccupationPrimitive_spec (m : ℝ) (hm : 0 < m)
    (a b : ℕ → ℕ → ι → ℂ)
    (hcompat : secondOccupationAnnihilation a = firstOccupationAnnihilation b) :
    (Real.sqrt (2*m) : ℂ) • firstOccupationAnnihilation
        (gaussianOccupationPrimitive m (a,b)) = a ∧
    (Real.sqrt (2*m) : ℂ) • secondOccupationAnnihilation
        (gaussianOccupationPrimitive m (a,b)) = b ∧
    (∀ r, gaussianOccupationPrimitive m (a,b) 0 0 r = 0) := by
  let c : ℂ := Real.sqrt (2*m)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨ha,hb,hzero⟩ := occupationPrimitive_spec a b hcompat
  refine ⟨?_, ?_, ?_⟩
  · change c • firstOccupationAnnihilation (c⁻¹ • occupationPrimitive (a,b)) = a
    rw [map_smul, ha, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · change c • secondOccupationAnnihilation (c⁻¹ • occupationPrimitive (a,b)) = b
    rw [map_smul, hb, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · intro r
    change c⁻¹ * occupationPrimitive (a,b) 0 0 r = 0
    rw [hzero r, mul_zero]

#print axioms occupationPrimitive_spec
#print axioms occupationPrimitive_grade_bound
#print axioms occupationPrimitive_weighted_square_sum
#print axioms gaussianOccupationPrimitive_spec

end CriticalEmbedding.Correction.Phase1
