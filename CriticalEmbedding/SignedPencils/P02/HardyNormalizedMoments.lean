import CriticalEmbedding.SignedPencils.P02.HardyMonomialMoments
import Mathlib.Data.Nat.Factorial.Basic

/-! # Normalized complex-sphere monomial integrals

The differentiated rotation identity determines every moment, including
its normalization. For the probability surface measure this gives exactly
the factorial formula at TeX 1681–1685.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open MeasureTheory Set

theorem sphereMonomialMoment_integral {m : ℕ} (a : Fin m → ℕ) :
    sphereMonomialMoment a = ∫ z, ‖sphereMonomial a z‖^2 ∂(hardySurfaceMeasure m) := by
  let L := ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (sphereMonomial a)
  change ‖L‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (hardySurfaceMeasure m) (sphereMonomial a)]
    with z hz
  change inner ℝ (L z) (L z) = _
  rw [show L z = sphereMonomial a z from hz,real_inner_self_eq_norm_sq]

theorem sphereMonomialMoment_zero (m : ℕ) : sphereMonomialMoment (0 : Fin m → ℕ) = (hardySurfaceMeasure m).real univ := by
  simp [sphereMonomialMoment_integral,sphereMonomial,integral_const]

private def monoFactorial {m : ℕ} (a : Fin m → ℕ) : ℝ := ∏ i, (Nat.factorial (a i) : ℝ)
private def totalDegree {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ i, a i

private theorem totalDegree_succ {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    totalDegree (monomialUnitIndex i+a) = totalDegree a + 1 := by
  simp [totalDegree,monomialUnitIndex,Finset.sum_add_distrib,add_comm]

private theorem monoFactorial_succ {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    monoFactorial (monomialUnitIndex i+a) = (a i + 1 : ℝ) * monoFactorial a := by
  let S := (Finset.univ : Finset (Fin m)).erase i
  have hs : ∏ j ∈ S, (Nat.factorial ((monomialUnitIndex i+a) j) : ℝ) =
      ∏ j ∈ S, (Nat.factorial (a j) : ℝ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [monomialUnitIndex,Finset.ne_of_mem_erase hj]
  have split (b : Fin m → ℕ) : monoFactorial b = (Nat.factorial (b i) : ℝ) *
      ∏ j ∈ S, (Nat.factorial (b j) : ℝ) := (Finset.univ.mul_prod_erase _ (Finset.mem_univ i)).symm
  rw [split,split a,hs]
  simp [monomialUnitIndex,Nat.factorial_succ,add_comm,mul_assoc]

private theorem moment_factorial_product {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    (Nat.factorial (totalDegree a + (m-1)) : ℝ) * sphereMonomialMoment a =
      monoFactorial a * (Nat.factorial (m-1) : ℝ) * sphereMonomialMoment (0 : Fin m → ℕ) := by
  induction hn₀ : totalDegree a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      rw [← hn₀]
      simp [totalDegree,monoFactorial]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    let b (j : Fin m) := if j = i then a j-1 else a j
    have hb : a = monomialUnitIndex i + b := by
      funext j
      by_cases hj : j = i
      · subst j
        change a i ≠ 0 at hi
        simpa [monomialUnitIndex,b] using (show a i = 1 + (a i-1) by omega)
      · simp [b,monomialUnitIndex,hj]
    have hn : n = totalDegree b+1 := hn₀.symm.trans (by rw [hb,totalDegree_succ])
    have hh := ih (totalDegree b) (by omega) b rfl
    have hcast : ((totalDegree b + (m-1) + 1 : ℕ) : ℝ) = (m : ℝ) + ∑ j, (b j : ℝ) := by
      rw [show totalDegree b + (m-1) + 1 = m + totalDegree b by omega]
      simp [totalDegree]
    let p : ℝ := Nat.factorial (totalDegree b + (m-1))
    let d : ℝ := m + ∑ j, (b j : ℝ)
    have hden : (Nat.factorial (totalDegree a + (m-1)) : ℝ) = d*p := by
      rw [hb,totalDegree_succ,show totalDegree b + 1 + (m-1) = totalDegree b + (m-1) + 1 by omega,
        Nat.factorial_succ,Nat.cast_mul,hcast]
    rw [← hn₀,hden,hb,monoFactorial_succ]
    calc
      _ = p * (d * sphereMonomialMoment (monomialUnitIndex i+b)) := by ring
      _ = (b i + 1 : ℝ) * (p * sphereMonomialMoment b) := by 
        rw [show d * sphereMonomialMoment (monomialUnitIndex i+b) =
          (b i + 1 : ℝ) * sphereMonomialMoment b from sphereMonomialMoment_succ b i]
        ring
      _ = _ := by rw [show p * sphereMonomialMoment b = _ from hh]; ring

def normalizedHardySurfaceMeasure (m : ℕ) : Measure (HardySphere m) :=
  ((hardySurfaceMeasure m) univ)⁻¹ • hardySurfaceMeasure m

theorem normalizedHardySurfaceMeasure_probability {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (normalizedHardySurfaceMeasure m) := by
  have h0 : 0 < (hardySurfaceMeasure m).real univ := by
    rw [← sphereMonomialMoment_zero,sphereMonomialMoment]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hardyMonomial_ne_zero hm 0))
  have hμ : (hardySurfaceMeasure m) univ ≠ 0 := by
    intro hz
    simp [Measure.real,hz] at h0
  constructor
  rw [normalizedHardySurfaceMeasure, Measure.smul_apply]
  exact ENNReal.inv_mul_cancel hμ (measure_ne_top (hardySurfaceMeasure m) univ)

theorem normalizedHardySphere_monomial_integral {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    ∫ z, ‖sphereMonomial a z‖^2 ∂(normalizedHardySurfaceMeasure m) =
      ((∏ i, (Nat.factorial (a i) : ℝ)) * (Nat.factorial (m-1) : ℝ)) /
        (Nat.factorial ((∑ i, a i) + (m-1)) : ℝ) := by
  have h0 : sphereMonomialMoment (0 : Fin m → ℕ) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hardyMonomial_ne_zero hm 0))
  have hd : (Nat.factorial (totalDegree a + (m-1)) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [normalizedHardySurfaceMeasure,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← sphereMonomialMoment_integral,← show (hardySurfaceMeasure m).real univ =
      ((hardySurfaceMeasure m) univ).toReal from rfl,← sphereMonomialMoment_zero]
  change (sphereMonomialMoment (0 : Fin m → ℕ))⁻¹ * sphereMonomialMoment a =
    monoFactorial a * (Nat.factorial (m-1) : ℝ) / (Nat.factorial (totalDegree a + (m-1)) : ℝ)
  field_simp [h0,hd] <;> linear_combination moment_factorial_product hm a

end CriticalEmbedding.SignedPencils.P02

