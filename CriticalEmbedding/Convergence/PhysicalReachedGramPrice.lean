import CriticalEmbedding.NewBatch06.PhysicalGram
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

/-! Charge the Cartesian rows and the measured primitive using the same
two-column Gram. The compactness argument never assumes continuity of
a chosen basis for the two-plane, or of a chart-dependent square root. -/
noncomputable section
open Set Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder Classical ComplexConjugate
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch06

local notation "Gram₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1500000

private def lowerMode (G : Gram₂) := spectralMinus (G 0 1).im G.det.re

private def gramMajorant (G : Gram₂) : ℝ :=
  1 + ‖G‖ + ‖G⁻¹‖ + |lowerMode G|⁻¹

private theorem gramMajorant_continuous {H : Set Gram₂} (good : ∀ G∈H, G.PosDef) :
    ContinuousOn gramMajorant H := by
  intro G hG
  have pos : 0 < G.det.re := (Complex.pos_iff.mp (good G hG).det_pos).1
  have unit : G.det ≠ 0 := (good G hG).det_pos.ne'
  have inv : ContinuousAt (fun A : Gram₂ => A⁻¹) G := continuousAt_matrix_inv G
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ unit)
  have cross : Continuous (fun A : Gram₂ => (A 0 1).im) :=
    Complex.continuous_im.comp (continuous_id.matrix_elem _ _)
  have det : Continuous (fun A : Gram₂ => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have cont : Continuous lowerMode :=
    continuous_const.mul (cross.sub ((cross.pow 2).add det).sqrt)
  have hn : |lowerMode G| ≠ 0 := abs_ne_zero.mpr (spectralMinus_neg pos).ne
  have sum : Continuous (fun A : Gram₂ => 1+‖A‖) := continuous_const.add continuous_id.norm
  exact ((sum.continuousAt.add inv.norm).add
    (cont.continuousAt.abs.inv₀ hn)).continuousWithinAt

private theorem gramColumn_le {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℂ) (i : Fin n) (j : Fin 2) :
    ‖U i j‖ ≤ 1+‖twoColumnGram U‖ := by
  have normsq : (twoColumnGram U j j).re = ∑ k, ‖U k j‖^2 := by
    rw [twoColumnGram,Matrix.mul_apply]
    change Complex.reCLM (∑ k, Uᴴ j k * U k j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (Uᴴ j k * U k j).re = _
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.sq_norm,Complex.normSq_apply]
    ring
  have entry : (twoColumnGram U j j).re ≤ ‖twoColumnGram U‖ :=
    (Complex.re_le_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm _)
  rw [normsq] at entry
  have one := (Finset.single_le_sum (s:=Finset.univ) (f:=fun k => ‖U k j‖^2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans entry
  nlinarith [sq_nonneg (‖U i j‖ - 1)]

def ordinaryDoubleLoss {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℂ) (ε : ℝ) : ℝ :=
  let primitive := (1 + ∑ i : Fin 2, ∑ l : Fin n, ‖(((twoColumnGram U)⁻¹*Uᴴ) i l)‖)/Real.sqrt (2*2)
  let physical := Real.sqrt (2*2) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖
  let gap := 2 * (|spectralMinus (gramCross U) (gramDet U)| * ε)
  (1+primitive)*(1+physical)^2*(1+gap⁻¹)

/-- The last factor isolates the *only* dependence on the cost of
the actual simultaneous signed spectral exclusion. The price is fixed
before applying the finite draw or choosing its separation parameter. -/
theorem exists_ordinary_gram_price (n : ℕ) {H : Set Gram₂} (hc : IsCompact H)
    (good : ∀ G∈H, G.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ U : Matrix (Fin n) (Fin 2) ℂ, twoColumnGram U ∈ H → ∀ ε : ℝ, 0 < ε →
      ordinaryDoubleLoss U ε ≤ C*(1+ε⁻¹) := by
  obtain ⟨B,bound⟩ := hc.exists_bound_of_continuousOn (gramMajorant_continuous good)
  let b := max 1 B
  let p := (1 + ∑ _j : Fin 2, ∑ _i : Fin n, ∑ _k : Fin 2, b*b)/Real.sqrt (2*2)
  let r := Real.sqrt (2*2) * ∑ _j : Fin 2, ∑ _i : Fin n, b
  have b1 : 1 ≤ b := le_max_left _ _
  have bb := zero_le_one.trans b1
  have hp : 0 ≤ p := by unfold p; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨(1+p)*(1+r)^2*(1+b),by positivity,?_⟩
  intro U hu ε ep
  let primitive := (1 + ∑ i : Fin 2, ∑ l : Fin n, ‖(((twoColumnGram U)⁻¹*Uᴴ) i l)‖)/Real.sqrt (2*2)
  let physical := Real.sqrt (2*2) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖
  let gap := 2 * (|spectralMinus (gramCross U) (gramDet U)| * ε)
  change (1+primitive)*(1+physical)^2*(1+gap⁻¹) ≤ _
  let G := twoColumnGram U
  have total : 1+‖G‖+‖G⁻¹‖+|lowerMode G|⁻¹ ≤ b :=
    (le_abs_self _).trans ((bound _ hu).trans (le_max_right _ _))
  have nn : 0 ≤ |lowerMode G|⁻¹ := by positivity
  have raw : 1+‖G‖ ≤ b := by linarith only [total,nn,norm_nonneg G⁻¹]
  have inv : ‖G⁻¹‖ ≤ b := by linarith only [total,nn,norm_nonneg G]
  have spec : |lowerMode G|⁻¹ ≤ b := by linarith only [total,norm_nonneg G,norm_nonneg G⁻¹]
  have cols (i : Fin n) (j : Fin 2) : ‖U i j‖ ≤ b := (gramColumn_le U i j).trans raw
  have prim : primitive ≤ p := by
    refine div_le_div_of_nonneg_right (add_le_add_right ?_ _) (Real.sqrt_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    rw [Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul,Matrix.conjTranspose_apply,norm_star]
    exact mul_le_mul ((Matrix.norm_entry_le_entrywise_sup_norm _).trans inv)
      (cols i k) (norm_nonneg _) bb
  have row : physical ≤ r :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => cols i j) (Real.sqrt_nonneg _)
  have g : 1+gap⁻¹ ≤ (1+b)*(1+ε⁻¹) := by
    change 1+((2:ℝ)*(|lowerMode G| * ε))⁻¹ ≤ _
    simp only [_root_.mul_inv_rev]
    rw [inv_eq_one_div (2:ℝ)]
    nlinarith only [bb,inv_nonneg.mpr ep.le,
      mul_nonneg (sub_nonneg.mpr spec) (inv_nonneg.mpr ep.le),
      mul_nonneg bb (inv_nonneg.mpr ep.le)]
  have pp : 0 ≤ primitive := by unfold primitive; positivity
  have rr : 0 ≤ physical := by unfold physical; positivity
  have gg : 0 ≤ gap := by unfold gap; positivity
  rw [mul_assoc ((1+p)*(1+r)^2)]
  exact mul_le_mul (mul_le_mul (by linarith only [prim]) (pow_le_pow_left₀
    (by positivity) (by linarith only [row]) 2) (sq_nonneg _) (by positivity)) g
      (by positivity) (by positivity)

#print axioms exists_ordinary_gram_price
end CriticalEmbedding.Convergence.ReachedNormal
end
