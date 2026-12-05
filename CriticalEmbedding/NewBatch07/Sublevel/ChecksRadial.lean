import CriticalEmbedding.NewBatch07.Sublevel.BivariateSpecializationDegree
import CriticalEmbedding.NewBatch07.Sublevel.UniformRadialSublevel
import Mathlib.Tactic.NormNum

/-! Independent consumers for the degree and uniform radial area estimates. -/

#check @CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate_natDegrees_le_totalDegree
#print axioms CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate_natDegrees_le_totalDegree
#check @CriticalEmbedding.NewBatch07.Sublevel.volume_partialEvalBivariate_sublevel_le_uniform
#print axioms CriticalEmbedding.NewBatch07.Sublevel.volume_partialEvalBivariate_sublevel_le_uniform

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set

example {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (v : Fin 1 → S) :
    (partialEvalBivariate (0 : MvPolynomial (Fin 3) R) φ v).natDegree = 0 ∧
      ∀ j, ((partialEvalBivariate (0 : MvPolynomial (Fin 3) R) φ v).coeff j).natDegree = 0 := by
  simpa only [MvPolynomial.totalDegree_zero, Nat.le_zero] using
    partialEvalBivariate_natDegrees_le_totalDegree (0 : MvPolynomial (Fin 3) R) φ v

example {R S : Type*} [CommSemiring R] [Subsingleton R] [CommSemiring S]
    (Q : MvPolynomial (Fin 3) R) (φ : R →+* S) (v : Fin 1 → S) :
    (partialEvalBivariate Q φ v).natDegree = 0 ∧
      ∀ j, ((partialEvalBivariate Q φ v).coeff j).natDegree = 0 := by
  have hz : Q = 0 := MvPolynomial.ext _ _ (fun _ => Subsingleton.elim _ _)
  have hd : Q.totalDegree = 0 := by rw [hz, MvPolynomial.totalDegree_zero]
  simpa only [hd, Nat.le_zero] using partialEvalBivariate_natDegrees_le_totalDegree Q φ v

/- The actual family is 2y + x + s.  Its vertical slope is two, its horizontal
   slope is one, and its lower coefficient ranges over the whole real line. -/
private noncomputable def tiltedRadial : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 0 + MvPolynomial.X (0 : Fin 2).succ +
    MvPolynomial.X ((0 : Fin 1).succ.succ)

private theorem tiltedRadial_degree : tiltedRadial.totalDegree ≤ 1 := by
  have hsum {a b : MvPolynomial (Fin 3) ℝ} (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
      (a + b).totalDegree ≤ 1 := (MvPolynomial.totalDegree_add a b).trans (max_le ha hb)
  unfold tiltedRadial
  exact hsum (hsum (hsum (by simp) (by simp)) (by simp)) (by simp)

private theorem tiltedRadial_vertical_coeff :
    ((partialEvalBivariate tiltedRadial (RingHom.id ℝ) (0 : Fin 1 → ℝ)).coeff 1).coeff 0 = 2 := by
  rw [coeff_partialEvalBivariate]
  simp only [tiltedRadial, map_add, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ]
  norm_num [Polynomial.coeff_C, map_ofNat]

example (s t : ℝ) (ht : 0 ≤ t) :
    (volume.prod volume)
      {z : ℝ × ℝ | z ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 ∧ |z.2 + z.2 + z.1 + s| ≤ t} ≤
      ENNReal.ofReal
        ((bivariateCoefficientLengthConstant 1 1 1 / 2) ^ ((2 : ℝ)⁻¹) * t ^ ((2 : ℝ)⁻¹)) := by
  have hcoeff : (2 : ℝ) ≤
      |((partialEvalBivariate tiltedRadial (RingHom.id ℝ) (0 : Fin 1 → ℝ)).coeff 1).coeff 0| := by
    rw [tiltedRadial_vertical_coeff, abs_of_pos zero_lt_two]
  have h := volume_partialEvalBivariate_sublevel_le_uniform (n := 1) (j := 1) (i := 0)
    tiltedRadial tiltedRadial_degree (by decide) (by decide) zero_lt_one zero_lt_one zero_lt_two
    hcoeff (fun _ => s) t ht
  simp only [tiltedRadial, map_add, MvPolynomial.eval_X, Fin.cons_succ, Fin.cons_zero] at h
  simpa using h

/- The top horizontal coefficient is one at tail zero.  Removing the total
   degree bound lets the entire radial polynomial vanish at tail one. -/
example (x y : ℝ) :
    let Q : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (0 : Fin 2).succ -
      MvPolynomial.X (0 : Fin 2).succ * MvPolynomial.X ((0 : Fin 1).succ.succ)
    MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _ : Fin 1 => (0 : ℝ)))) Q = x ∧
      MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _ : Fin 1 => (1 : ℝ)))) Q = 0 := by
  dsimp only
  simp only [map_sub, map_mul, MvPolynomial.eval_X, Fin.cons_succ, Fin.cons_zero]
  simp

end CriticalEmbedding.NewBatch07.Sublevel
