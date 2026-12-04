module

public import CriticalEmbedding.Correction.Phase1.HermitePolynomialChecks
public import CriticalEmbedding.Correction.Phase1.OccupationLadderChecks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorial-normalized Hermite modes

These identities connect the polynomial operators in a whitened coordinate
to the exact coefficients of the Gaussian occupation ladders.
-/

public section
noncomputable section
namespace CriticalEmbedding.Correction.Phase1

open Polynomial

/-- The positive real square root of n!, as a complex scalar. -/
@[expose] def hermiteFactorialNormalizer (n : ℕ) : ℂ := (Real.sqrt (n.factorial : ℝ) : ℂ)
/-- Standard raising or lowering coefficient for a transition between n and n+1. -/
@[expose] def hermiteStepCoeff (n : ℕ) : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ)

private theorem normalizer_pos (n : ℕ) : hermiteFactorialNormalizer n ≠ 0 := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'

private theorem step_ne_zero (n : ℕ) : hermiteStepCoeff n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem normalizer_step (n : ℕ) :
    hermiteFactorialNormalizer (n+1) = hermiteStepCoeff n * hermiteFactorialNormalizer n := by
  simp only [hermiteFactorialNormalizer, hermiteStepCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    Real.sqrt_mul (show 0 ≤ (n:ℝ)+1 by positivity), Complex.ofReal_mul]

private theorem step_sq (n : ℕ) : hermiteStepCoeff n * hermiteStepCoeff n = (n : ℂ) + 1 := by
  unfold hermiteStepCoeff
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

/-- The Hermite polynomial divided by √(n!). -/
@[expose] def normalizedHermite (n : ℕ) : ℂ[X] := C (hermiteFactorialNormalizer n)⁻¹ * hermiteMode n

theorem normalizedHermite_ladders (n : ℕ) :
    hermiteCreation (normalizedHermite n) = C (hermiteStepCoeff n) * normalizedHermite (n+1) ∧
    (normalizedHermite (n+1)).derivative = C (hermiteStepCoeff n) * normalizedHermite n := by
  have h1 : hermiteStepCoeff n * (hermiteFactorialNormalizer (n+1))⁻¹ = (hermiteFactorialNormalizer n)⁻¹ := by
    rw [normalizer_step]
    field_simp [step_ne_zero, normalizer_pos]
  have h2 : (hermiteFactorialNormalizer (n+1))⁻¹ * ((n:ℂ)+1) = hermiteStepCoeff n * (hermiteFactorialNormalizer n)⁻¹ := by
    rw [normalizer_step, ← step_sq n]
    field_simp [step_ne_zero, normalizer_pos]
  constructor
  · unfold normalizedHermite
    rw [hermiteCreation_apply]
    rw [derivative_C_mul]
    calc
      _ = C (hermiteFactorialNormalizer n)⁻¹ * hermiteCreation (hermiteMode n) := by rw [hermiteCreation_apply]; ring
      _ = _ := by rw [hermiteCreation_mode, ← mul_assoc, ← map_mul, h1]
  · unfold normalizedHermite
    rw [derivative_C_mul, derivative_hermiteMode_succ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, h2]

/-- Synthesis of the first N coefficients in the one-coordinate normalized
Hermite family. The vacuum occurs when N > 0. -/
@[expose] def finiteHermiteSynthesis (N : ℕ) (f : ℕ × Unit → ℂ) : ℂ[X] :=
  ∑ n ∈ Finset.range N, C (f (n, ())) * normalizedHermite n

private theorem synthesis_succ (N : ℕ) (f : ℕ × Unit → ℂ) :
    finiteHermiteSynthesis (N+1) f =
      finiteHermiteSynthesis N f + C (f (N, ())) * normalizedHermite N :=
  Finset.sum_range_succ ..

private theorem creation_add (P Q : ℂ[X]) :
    hermiteCreation (P+Q) = hermiteCreation P + hermiteCreation Q := by
  simp only [hermiteCreation_apply, map_add]
  ring

private theorem creation_C_mul (c : ℂ) (P : ℂ[X]) :
    hermiteCreation (C c * P) = C c * hermiteCreation P := by
  simp only [hermiteCreation_apply, derivative_C_mul]
  ring

/-- The actual polynomial creation of a finite synthesis uses the previously
defined raised coefficient array, with the cutoff advanced by one. -/
theorem hermiteCreation_finiteSynthesis (N : ℕ) (f : ℕ × Unit → ℂ) :
    hermiteCreation (finiteHermiteSynthesis N f) =
      finiteHermiteSynthesis (N+1) (raiseOccupationCoeff f) := by
  induction N with
  | zero => simp [finiteHermiteSynthesis, hermiteCreation_apply, raiseOccupationCoeff_zero]
  | succ N ih =>
    rw [synthesis_succ N f, creation_add, ih, creation_C_mul, (normalizedHermite_ladders N).1,
      synthesis_succ (N+1) (raiseOccupationCoeff f)]
    congr 1
    rw [raiseOccupationCoeff_succ]
    change C (f (N, ())) * (C (hermiteStepCoeff N) * _) = C (hermiteStepCoeff N * f (N, ())) * _
    rw [map_mul]
    ring

/-- Differentiating a synthesis through occupation N lowers its cutoff and
uses the actual annihilated coefficient array. This includes the vacuum case. -/
theorem derivative_finiteHermiteSynthesis (N : ℕ) (f : ℕ × Unit → ℂ) :
    (finiteHermiteSynthesis (N+1) f).derivative =
      finiteHermiteSynthesis N (lowerOccupationCoeff f) := by
  induction N with
  | zero =>
    simp [finiteHermiteSynthesis, normalizedHermite, hermiteFactorialNormalizer, hermiteMode_zero]
  | succ N ih =>
    rw [synthesis_succ (N+1) f, map_add, ih, derivative_C_mul, (normalizedHermite_ladders N).2,
      synthesis_succ N (lowerOccupationCoeff f)]
    congr 1
    rw [lowerOccupationCoeff_apply]
    change C (f (N+1, ())) * (C (hermiteStepCoeff N) * _) = C (hermiteStepCoeff N * f (N+1, ())) * _
    rw [map_mul]
    ring

/-- A complex polynomial admits a normalized Hermite synthesis through
occupation D exactly when its ordinary degree is at most D. -/
theorem exists_finiteHermiteSynthesis_iff (D : ℕ) (P : ℂ[X]) :
    (∃ f, finiteHermiteSynthesis (D+1) f = P) ↔ P ∈ Polynomial.degreeLE ℂ D := by
  have hspan : Submodule.span ℂ (hermiteMode '' (Finset.range (D+1) : Set ℕ)) =
      Polynomial.degreeLE ℂ D := by
    have hcut : Set.Iio (D+1) = Set.Iic D := Set.ext fun _ ↦ Nat.lt_succ_iff
    rw [Finset.coe_range, hcut, hermiteMode_span_degreeLE]
  rw [← hspan, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun n ↦ f (n, ()) * (hermiteFactorialNormalizer n)⁻¹, ?_⟩
    apply Finset.sum_congr rfl
    intro n _
    rw [Polynomial.smul_eq_C_mul, map_mul, mul_assoc]
    rfl
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ c i.1 * hermiteFactorialNormalizer i.1, ?_⟩
    rw [← hc]
    apply Finset.sum_congr rfl
    intro n _
    simp only [normalizedHermite, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel_right₀ (normalizer_pos n)]

#print axioms exists_finiteHermiteSynthesis_iff
#print axioms normalizedHermite_ladders
#print axioms hermiteCreation_finiteSynthesis
#print axioms derivative_finiteHermiteSynthesis

end CriticalEmbedding.Correction.Phase1
