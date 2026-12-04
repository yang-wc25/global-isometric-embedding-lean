import CriticalEmbedding.Installation.PulseMetric
import CriticalEmbedding.Installation.PulseLinearTransport

/-! # The true old normal charge of a pulse

The old Hessian is read on the actual acceleration at every angle. Its
small row budget passes through the literal twice primitive. Only this
contracted row is priced; the full old tangential Hessian need not be small.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NormalStrain
open CriticalEmbedding.Installation.PulsePrimitive

namespace CriticalEmbedding.Installation.PulseNormalCharge

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

def charge (P : E → V) (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ)
    (μ : ℝ) (x v w : E) : ℝ :=
  let Z := μ • PulseStage.normalPosition T K a θ
  coordinateGram (P+Z) x v w-coordinateGram P x v w-coordinateGram Z x v w

theorem charge_eq (P : E → V) (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (a θ : E → ℝ) (μ : ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hK : ContDiff ℝ ∞ K)
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (hn : ∀ᶠ y in 𝓝 x, ∀ t, K (y,t) ∈
      (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) :
    charge P T K a θ μ x v w =
      -2*μ*a x*inner ℝ (fderiv ℝ (fderiv ℝ P) x v w)
        (twicePrimitive T (fun t => K (x,t)) (θ x)) := by
  have hu := (PulseStage.profiles_contDiff T hT K hK (fun _ => 0) contDiff_const).1
  have hz := PulseStage.normalPosition_differentiableAt T K a θ x
    (hu.differentiable (by simp) _) ha hθ
  have hnormal := PulseMetric.normalPosition_normal P T K a θ x hn
  have hscaled : ∀ᶠ y in 𝓝 x, (μ • PulseStage.normalPosition T K a θ) y ∈
      (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ := by
    filter_upwards [hnormal] with y hy
    exact Submodule.smul_mem _ μ hy
  dsimp only [charge]
  rw [metric_increment_hessian P _ x v w hP (hz.const_smul μ) hscaled]
  simp only [Pi.smul_apply,PulseStage.normalPosition,PulseStage.profile,
    real_inner_smul_right]
  ring

/-- A small old unused row gives a quadratic charge for every signed μ.
The numerical coefficient is fixed by the period and actual amplitude. -/
theorem charge_bound (P : E → V) (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (a θ : E → ℝ) (μ err : ℝ) (herr : 0 ≤ err) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hK : ContDiff ℝ ∞ K)
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (hp : Function.Periodic (fun t => K (x,t)) T)
    (hn : ∀ᶠ y in 𝓝 x, ∀ t, K (y,t) ∈
      (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ)
    (hrow : ∀ t, |inner ℝ (fderiv ℝ (fderiv ℝ P) x v w) (K (x,t))| ≤ |μ| * err) :
    |charge P T K a θ μ x v w| ≤ μ^2*(2* |a x| * |T|^2)*err := by
  have hkc : Continuous (fun t => K (x,t)) :=
    hK.continuous.comp (continuous_const.prodMk continuous_id)
  have hb := PulseLinearTransport.inner_twicePrimitive_bound
    (fderiv ℝ (fderiv ℝ P) x v w) T (|μ| * err) hT
    (mul_nonneg (abs_nonneg μ) herr) (fun t => K (x,t)) hkc hp hrow (θ x)
  rw [charge_eq P T hT K a θ μ x v w hP hK ha hθ hn]
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2* |μ| * |a x|)).trans_eq
  calc
    _ = |μ|^2*(2* |a x| * |T|^2)*err := by ring
    _ = _ := by rw [sq_abs]

#print axioms charge_eq
#print axioms charge_bound

end CriticalEmbedding.Installation.PulseNormalCharge
