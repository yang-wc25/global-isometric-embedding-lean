import CriticalEmbedding.Feedback.ColumnSumJet

/-! A positive rule of total mass one preserves the offset
envelope. Its number of atoms is immaterial to the mask estimate. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function MeasureTheory
open scoped BigOperators ContDiff Topology Classical NNReal
open Endpoint Convergence Convergence.Smoothing Installation Endpoint.GaussianPrimary
open Installation.NativeAccelerationJets
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 200000
variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {t : ℝ // 0 < t}


variable {σ Θ V : Type*} [Fintype σ] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Θ} {φ : Θ → V} {L : ℕ}
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X


def centreAverage (R : PositiveMomentRule μ φ L) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (x y : X) : B :=
  χ x • ∑ l, R.weight l • F ((key (R.node l),x),y)

theorem centre_average_smooth (R : PositiveMomentRule μ φ L) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (x : X) :
    ContDiff ℝ ∞ (centreAverage R key χ F x) :=
  (ContDiff.sum (s:=Finset.univ) (fun l _ =>
    (sf.comp (contDiff_const.prodMk contDiff_id)).const_smul (R.weight l))).const_smul _

theorem centre_average_jet (R : PositiveMomentRule μ φ L) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (w : Pos)
    (x y : X) (k : ℕ) (U C : ℝ) (cut : |χ x| ≤ U)
    (paid : ∀ θ, ‖iteratedFDeriv ℝ k
        (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) ((w:ℝ)⁻¹ • x,y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (centreAverage R key χ F x) y‖ ≤ U*C := by
  let term := fun l : Fin L => fun v : X => F ((key (R.node l),x),v)
  have smooth (l) : ContDiff ℝ ∞ (term l) := sf.comp (contDiff_const.prodMk contDiff_id)
  have sig (l) : ‖iteratedFDeriv ℝ k (term l) y‖ ≤ C := by
    let H := fun p : X × X => F ((key (R.node l),(w:ℝ) • p.1),p.2)
    have sh : ContDiff ℝ ∞ H := sf.comp
      ((contDiff_const.prodMk (contDiff_fst.const_smul _)).prodMk contDiff_snd)
    have h := (packetOffset_norm H sh k ((w:ℝ)⁻¹ • x) y).trans (paid (R.node l))
    simp only [H,smul_inv_smul₀ w.property.ne'] at h
    exact h
  have sr : ContDiff ℝ ∞ (fun v => ∑ l, R.weight l • term l v) :=
    ContDiff.sum (fun l _ => (smooth l).const_smul _)
  change ‖iteratedFDeriv ℝ k (fun v => χ x • ∑ l, R.weight l • term l v) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (sr.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    iteratedFDeriv_fun_sum_apply (fun l _ => ((smooth l).const_smul _).contDiffAt.of_le (by simp))]
  apply mul_le_mul cut _ (norm_nonneg _) ((abs_nonneg _).trans cut)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l, R.weight l * C := by
      apply Finset.sum_le_sum
      intro l _
      rw [iteratedFDeriv_const_smul_apply' ((smooth l).contDiffAt.of_le (by simp)),
        norm_smul,Real.norm_eq_abs,abs_of_pos (R.positive l)]
      exact mul_le_mul_of_nonneg_left (sig l) (R.positive l).le
    _ = C := by rw [← Finset.sum_mul,R.total,one_mul]

#print axioms centre_average_smooth
#print axioms centre_average_jet
end CriticalEmbedding.Feedback
