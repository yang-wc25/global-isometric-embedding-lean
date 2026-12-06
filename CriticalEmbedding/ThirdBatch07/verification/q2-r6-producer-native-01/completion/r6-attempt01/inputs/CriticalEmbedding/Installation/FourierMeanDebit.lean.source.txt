import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Formal zero characters in physical Fourier debits

A real trigonometric polynomial has a cosine and a sine coefficient at
each formal character. Products of actual real waves produce terms at
both the sum and difference of their integer rows. The coefficient at
zero is extracted before any material phase is substituted.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open Finset

namespace CriticalEmbedding.Installation

variable {G L V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The constant Fourier term, since cosine at zero is one and sine is zero. -/
def formalTrigMean {W : Type*} [Zero W] (p : (G →₀ W) × (G →₀ W)) : W := p.1 0

/-- Fourier coefficient lists combine every summand carrying the same row. -/
def trigCoefficients {W : Type*} [AddCommMonoid W] (S : Finset L) (k : L → G)
    (A B : L → W) : (G →₀ W) × (G →₀ W) :=
  (∑ i ∈ S, Finsupp.single (k i) (A i), ∑ i ∈ S, Finsupp.single (k i) (B i))

/-- Realization of a finite vector Fourier wave at lifted angles. -/
def trigWave (S : Finset L) (k : L → G) (A B : L → V) (θ : G → ℝ) : V :=
  ∑ i ∈ S, (Real.cos (θ (k i)) • A i + Real.sin (θ (k i)) • B i)

omit [AddCommGroup G] in
/-- Evaluating the aggregated coefficients reconstructs the actual vector
wave, even when multiple labels share one frequency. -/
theorem trigWave_eq_coefficient_sum (S : Finset L) (k : L → G) (A B : L → V) (θ : G → ℝ) :
    trigWave S k A B θ =
      Finsupp.lsum ℝ (fun g => Real.cos (θ g) • (LinearMap.id : V →ₗ[ℝ] V))
        (trigCoefficients S k A B).1 +
      Finsupp.lsum ℝ (fun g => Real.sin (θ g) • (LinearMap.id : V →ₗ[ℝ] V))
        (trigCoefficients S k A B).2 := by
  simp only [trigWave, trigCoefficients, map_sum, Finsupp.lsum_single, LinearMap.smul_apply,
    LinearMap.id_apply, Finset.sum_add_distrib]

/-- Linear evaluation of a scalar trigonometric polynomial. -/
def trigRealize (θ : G →+ ℝ) : ((G →₀ ℝ) × (G →₀ ℝ)) →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun g => Real.cos (θ g))).coprod
    (Finsupp.linearCombination ℝ (fun g => Real.sin (θ g)))

/-- Actual product-to-sum coefficients, with the two tangent slots
represented by independently chosen pairs of vectors `A,B` and `C,D`. -/
def trigGramCoefficients (S : Finset L) (k : L → G) (A B C D : L → V) :
    (G →₀ ℝ) × (G →₀ ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S,
    (Finsupp.single (k i-k j) ((⟪A i,C j⟫_ℝ + ⟪B i,D j⟫_ℝ)/2) +
       Finsupp.single (k i+k j) ((⟪A i,C j⟫_ℝ - ⟪B i,D j⟫_ℝ)/2),
     Finsupp.single (k i-k j) ((⟪B i,C j⟫_ℝ - ⟪A i,D j⟫_ℝ)/2) +
       Finsupp.single (k i+k j) ((⟪B i,C j⟫_ℝ + ⟪A i,D j⟫_ℝ)/2))

/-- Evaluating the formal Gram polynomial is the actual inner product for
every additive reading, including zero and resonant material readings. -/
theorem trigRealize_gram (S : Finset L) (k : L → G) (A B C D : L → V) (θ : G →+ ℝ) :
    trigRealize θ (trigGramCoefficients S k A B C D) =
      ⟪trigWave S k A B θ, trigWave S k C D θ⟫_ℝ := by
  unfold trigGramCoefficients trigWave
  simp only [map_sum, sum_inner]
  simp only [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [trigRealize, LinearMap.coprod_apply, map_add, map_sub,
    Finsupp.linearCombination_single, smul_eq_mul, Real.cos_sub, Real.cos_add, Real.sin_sub,
    Real.sin_add, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Both ordered pair sums survive. In particular, equal and opposite
rows from different sites contribute without an independence hypothesis. -/
theorem formalTrigMean_gram (S : Finset L) (k : L → G) (A B C D : L → V) [DecidableEq G] :
    formalTrigMean (trigGramCoefficients S k A B C D) =
      ∑ i ∈ S, ∑ j ∈ S,
        ((if k i = k j then (⟪A i,C j⟫_ℝ + ⟪B i,D j⟫_ℝ)/2 else 0) +
         (if k i + k j = 0 then (⟪A i,C j⟫_ℝ - ⟪B i,D j⟫_ℝ)/2 else 0)) := by
  simp only [formalTrigMean, trigGramCoefficients, Prod.fst_sum, Finsupp.finsetSum_apply,
    Finsupp.add_apply, Finsupp.single_apply, sub_eq_zero]

/-- With distinct rows up to sign and no zero/opposite pair, only the
ordinary diagonal terms remain in the zero character. -/
theorem formalTrigMean_gram_of_separated (S : Finset L) (k : L → G) (A B C D : L → V)
    (hk : Set.InjOn k S) (hopp : ∀ i ∈ S, ∀ j ∈ S, k i + k j ≠ 0) :
    formalTrigMean (trigGramCoefficients S k A B C D) =
      ∑ i ∈ S, (⟪A i,C i⟫_ℝ + ⟪B i,D i⟫_ℝ)/2 := by
  classical
  rw [formalTrigMean_gram]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [hopp i hi i hi]
  · intro j hj hji
    have hne : k i ≠ k j := fun h => hji (hk hi hj h).symm
    simp [hne, hopp i hi j hj]
  · simp [hi]

/-- Injective relabelling of the formal frequency group preserves every
zero-character coincidence, including the opposite rows. -/
theorem formalTrigMean_gram_injective_reindex {H : Type*} [AddCommGroup H]
    (f : G →+ H) (hf : Function.Injective f) (S : Finset L) (k : L → G) (A B C D : L → V) :
    formalTrigMean (trigGramCoefficients S (fun i => f (k i)) A B C D) =
      formalTrigMean (trigGramCoefficients S k A B C D) := by
  classical
  have hz (x : G) : f x = 0 ↔ x = 0 := by rw [← f.map_zero, hf.eq_iff]
  simp only [formalTrigMean_gram, hf.eq_iff, ← map_add, hz]

/-- Placing all harmonics on a nonzero integral torus row preserves
their univariate energy. The row can have a common integer divisor. -/
theorem formalTrigMean_gram_integer_row {I : Type*} (b : I → ℤ) (hb : b ≠ 0)
    (S : Finset L) (k : L → ℤ) (A B C D : L → V) :
    formalTrigMean (trigGramCoefficients S (fun i => k i • b) A B C D) =
      formalTrigMean (trigGramCoefficients S k A B C D) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! hz
    exact hb (funext hz)
  apply formalTrigMean_gram_injective_reindex (zmultiplesHom (I → ℤ) b)
  intro n m h
  have hh : n * b i = m * b i := by
    simpa [zmultiplesHom_apply, zsmul_eq_mul] using congrFun h i
  exact mul_right_cancel₀ hi hh

/-- A finite wave with no zero row has zero formal mean, including the
vector-valued integration constants of the periodic primitive. -/
theorem formalTrigMean_coefficients_of_nonzero {W : Type*} [AddCommMonoid W] (S : Finset L) (k : L → G)
    (A B : L → W) (hk : ∀ i ∈ S, k i ≠ 0) :
    formalTrigMean (trigCoefficients S k A B) = 0 := by
  classical
  simp only [formalTrigMean, trigCoefficients, Finsupp.finsetSum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero (fun i hi => by simp [hk i hi])

/-- Taking an actual angular derivative interchanges sine and cosine
coefficients with the signed integer frequency factor. -/
theorem harmonicWave_hasDerivAt (S : Finset L) (k : L → ℤ) (A B : L → V) (t : ℝ) :
    HasDerivAt (fun x : ℝ => trigWave S k A B (fun n => (n : ℝ)*x))
      (trigWave S k (fun i => (k i : ℝ) • B i) (fun i => -(k i : ℝ) • A i)
        (fun n => (n : ℝ)*t)) t := by
  unfold trigWave
  apply HasDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun x : ℝ => (k i : ℝ) * x) (k i : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (k i : ℝ)
  apply ((((Real.hasDerivAt_cos _).comp t h).smul_const (A i)).add
    (((Real.hasDerivAt_sin _).comp t h).smul_const (B i))).congr_deriv
  module

/-- The first and second angular primitives use the same acceleration
coefficients. The first is the velocity of the zero-mean second primitive. -/
def harmonicPrimitive (S : Finset L) (k : L → ℤ) (A B : L → V) (t : ℝ) : V :=
  trigWave S k (fun i => -((k i : ℝ)⁻¹ ^ 2) • A i)
    (fun i => -((k i : ℝ)⁻¹ ^ 2) • B i) (fun n => (n : ℝ)*t)

def harmonicPrimitiveVelocity (S : Finset L) (k : L → ℤ) (A B : L → V) (t : ℝ) : V :=
  trigWave S k (fun i => -((k i : ℝ)⁻¹) • B i)
    (fun i => ((k i : ℝ)⁻¹) • A i) (fun n => (n : ℝ)*t)

theorem harmonicPrimitive_hasDerivAt (S : Finset L) (k : L → ℤ) (A B : L → V)
    (hk : ∀ i ∈ S, k i ≠ 0) (t : ℝ) :
    HasDerivAt (harmonicPrimitive S k A B) (harmonicPrimitiveVelocity S k A B t) t := by
  apply (harmonicWave_hasDerivAt S k _ _ t).congr_deriv
  unfold harmonicPrimitiveVelocity trigWave
  apply Finset.sum_congr rfl
  intro i hi
  have hn : (k i : ℝ) ≠ 0 := by exact_mod_cast hk i hi
  have h1 : (k i : ℝ) * -((k i : ℝ)⁻¹ ^ 2) = -((k i : ℝ)⁻¹) := by field_simp
  have h2 : -(k i : ℝ) * -((k i : ℝ)⁻¹ ^ 2) = (k i : ℝ)⁻¹ := by field_simp
  simp only [smul_smul, h1, h2]

theorem harmonicPrimitiveVelocity_hasDerivAt (S : Finset L) (k : L → ℤ) (A B : L → V)
    (hk : ∀ i ∈ S, k i ≠ 0) (t : ℝ) :
    HasDerivAt (harmonicPrimitiveVelocity S k A B)
      (trigWave S k A B (fun n => (n : ℝ)*t)) t := by
  apply (harmonicWave_hasDerivAt S k _ _ t).congr_deriv
  unfold trigWave
  apply Finset.sum_congr rfl
  intro i hi
  have hn : (k i : ℝ) ≠ 0 := by exact_mod_cast hk i hi
  simp only [smul_smul, neg_mul_neg, mul_inv_cancel₀ hn, mul_one]

theorem harmonicWave_periodic (S : Finset L) (k : L → ℤ) (A B : L → V) :
    Function.Periodic (fun x : ℝ => trigWave S k A B (fun n => (n : ℝ)*x)) (2 * Real.pi) := by
  intro t
  unfold trigWave
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- This coefficient polynomial realizes the squared norm of the actual
derivative of the primitive at each angle. -/
theorem harmonicPrimitive_velocity_gram (S : Finset L) (k : L → ℤ) (A B : L → V)
    (hk : ∀ i ∈ S, k i ≠ 0) (t : ℝ) :
    let U := fun i => -((k i : ℝ)⁻¹) • B i
    let W := fun i => (k i : ℝ)⁻¹ • A i
    trigRealize (zmultiplesHom ℝ t) (trigGramCoefficients S k U W U W) =
      ‖deriv (harmonicPrimitive S k A B) t‖^2 := by
  intro U W
  rw [trigRealize_gram, real_inner_self_eq_norm_sq, (harmonicPrimitive_hasDerivAt S k A B hk t).deriv]
  have ht : ((zmultiplesHom ℝ t) : ℤ → ℝ) = fun n : ℤ => (n : ℝ)*t :=
    funext fun n => by simp only [zmultiplesHom_apply, zsmul_eq_mul]
  rw [ht]
  rfl

/-- Frequencies one and two give the four prescribed real acceleration
modes. `P` is periodic with zero formal mean, its actual second derivative
is `G`, and the zero character of the Gram of its actual velocity carries
the factor `1/a²` in each harmonic. -/
theorem fourModePrimitive_debit (A B : Fin 2 → V) :
    let S : Finset (Fin 2) := Finset.univ
    let k := fun i : Fin 2 => (i.val : ℤ)+1
    let U := fun i => -((k i : ℝ)⁻¹) • B i
    let W := fun i => (k i : ℝ)⁻¹ • A i
    Function.Periodic (harmonicPrimitive S k A B) (2 * Real.pi) ∧
    formalTrigMean (trigCoefficients S k (fun i => -((k i : ℝ)⁻¹ ^ 2) • A i)
      (fun i => -((k i : ℝ)⁻¹ ^ 2) • B i)) = 0 ∧
    (∀ t, deriv (harmonicPrimitive S k A B) t = harmonicPrimitiveVelocity S k A B t) ∧
    (∀ t, deriv (deriv (harmonicPrimitive S k A B)) t =
      trigWave S k A B (fun n => (n : ℝ)*t)) ∧
    formalTrigMean (trigGramCoefficients S k U W U W) =
      (1/2 : ℝ) * ∑ i ∈ S, (‖A i‖^2 + ‖B i‖^2)/(k i : ℝ)^2 := by
  intro S k U W
  have hpos (i : Fin 2) : 0 < k i := by dsimp [k]; omega
  have hn (i : Fin 2) (_ : i ∈ S) := (hpos i).ne'
  have hd : deriv (harmonicPrimitive S k A B) = harmonicPrimitiveVelocity S k A B :=
    funext fun t => (harmonicPrimitive_hasDerivAt S k A B hn t).deriv
  refine ⟨harmonicWave_periodic _ _ _ _, formalTrigMean_coefficients_of_nonzero _ _ _ _ hn,
    congrFun hd, ?_, ?_⟩
  · rw [hd]
    exact fun t => (harmonicPrimitiveVelocity_hasDerivAt S k A B hn t).deriv
  · have hk : Set.InjOn k S := by
      intro i _ j _ h
      apply Fin.ext
      dsimp [k] at h
      omega
    rw [formalTrigMean_gram_of_separated _ _ _ _ _ _ hk
      (fun i _ j _ => (add_pos (hpos i) (hpos j)).ne'), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [U, W, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq]
    ring

omit [AddCommGroup G] in
/-- The actual sum on one physical master axis first adds the site
amplitudes. All site cross products are therefore present in the Gram. -/
theorem sharedAxis_site_velocity {T X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (sites : Finset T) (χ : T → ℝ) (S : Finset L) (k : L → G) (δ : ℝ)
    (d : L → ℝ) (β : L → X →L[ℝ] ℝ) (v : X) (θ : G → ℝ) :
    (∑ t ∈ sites, χ t * ∑ i ∈ S, -(δ * d i * β i v) * Real.sin (θ (k i))) =
      trigWave S k (fun _ => (0 : ℝ))
        (fun i => -(δ * (∑ t ∈ sites, χ t) * d i * β i v)) θ := by
  rw [← Finset.sum_mul, Finset.mul_sum]
  unfold trigWave
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul, mul_zero, zero_add]
  ring

/-- The separated diagonal of the master Gram, with its two actual
covector arguments. The off-diagonal site pairs occur even for one
harmonic and survive whenever their switch values overlap. -/
theorem sharedAxis_zeroCharacter_debit {T X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (sites : Finset T) (χ : T → ℝ) (S : Finset L) (k : L → G) (δ : ℝ)
    (d : L → ℝ) (β : L → X →L[ℝ] ℝ) (v w : X)
    (hk : Set.InjOn k S) (hopp : ∀ i ∈ S, ∀ j ∈ S, k i + k j ≠ 0) :
    let z := ∑ t ∈ sites, χ t
    let b := fun (x : X) i => -(δ*z*d i*β i x)
    formalTrigMean (trigGramCoefficients S k (fun _ => (0 : ℝ)) (b v) (fun _ => 0) (b w)) =
      δ^2 * z^2 / 2 * ∑ i ∈ S, d i ^ 2 * β i v * β i w ∧
    z^2 = ∑ t ∈ sites, ∑ u ∈ sites, χ t * χ u := by
  intro z b
  constructor
  · rw [formalTrigMean_gram_of_separated _ _ _ _ _ _ hk hopp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [b, Real.inner_apply]
    ring
  · simp only [z, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

#print axioms trigWave_eq_coefficient_sum
#print axioms trigRealize_gram
#print axioms formalTrigMean_gram
#print axioms formalTrigMean_gram_of_separated
#print axioms formalTrigMean_gram_injective_reindex
#print axioms formalTrigMean_gram_integer_row
#print axioms formalTrigMean_coefficients_of_nonzero
#print axioms harmonicWave_hasDerivAt
#print axioms harmonicPrimitive_hasDerivAt
#print axioms harmonicPrimitiveVelocity_hasDerivAt
#print axioms harmonicWave_periodic
#print axioms harmonicPrimitive_velocity_gram
#print axioms fourModePrimitive_debit
#print axioms sharedAxis_site_velocity
#print axioms sharedAxis_zeroCharacter_debit

end CriticalEmbedding.Installation
