import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.Convergence.Smoothing.ChartTensorSmoothing
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The radial change of the original Gaussian parameters

The same positive radial factor scales the frequency and both Hessian
forms. Its determinant fixes the gain of both ground polarizations.
These identities and finite-order bounds are independent of the election
and of the subsequent choice of a physical material room.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence.Smoothing Continuation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) radialDualNorm {d : ℕ} :
    NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) radialDualSpace {d : ℕ} :
    NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] ℝ) := inferInstance

private local instance (priority := 2300) radialFormNorm {d : ℕ} :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E d)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) radialFormSpace {d : ℕ} :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E d)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] ℝ))

/-- Common real and imaginary ground-amplitude change under a positive
radial dilation. The fourth root comes from the determinant of the
actual imaginary Hessian in the Gaussian mass. -/
def radialGroundGain (n:ℕ) (α:ℝ) : ℝ := Real.sqrt (Real.sqrt (α^n))/α

theorem radialGroundGain_pos (n:ℕ) {α:ℝ} (pos:0<α) : 0<radialGroundGain n α :=
  div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (pow_pos pos n))) pos

theorem radialGroundGain_smooth (n:ℕ) : ContDiffOn ℝ ∞ (radialGroundGain n) (Ioi 0) := by
  exact (((contDiffOn_id.pow n).sqrt (fun x hx=>(pow_pos hx n).ne')).sqrt
    (fun x hx=>(Real.sqrt_pos.mpr (pow_pos hx n)).ne')).div contDiffOn_id
      (fun x hx => (show (0:ℝ) < x from hx).ne')

/-- The square of the product of the radial factor and either ground
gain is the square root of the determinant scaling. This includes
zero-dimensional coordinate models. -/
theorem radialGroundGain_sq (n : ℕ) {α : ℝ} (positive : 0 < α) :
    (α * radialGroundGain n α)^2 = Real.sqrt (α^n) := by
  rw [radialGroundGain, mul_div_cancel₀ _ positive.ne',
    Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- Every contracted sample of the fixed radial interval has a positive
factor in the same original range. The contraction may be zero. -/
theorem radial_sampled_factor_mem_Icc {r s t : ℝ}
    (scale : s ∈ Icc 0 r) (radial : t ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ)) :
    1 + r/2 + s*t ∈ Icc 1 (1+r) := by
  have lower := mul_le_mul_of_nonneg_left radial.1 scale.1
  have upper := mul_le_mul_of_nonneg_left radial.2 scale.1
  constructor <;> linarith only [lower, upper, scale.2]

abbrev RadialGaussianTuple (m:ℕ) :=
  StrongDual ℝ (CriticalEmbedding.E m) ×
    (ChartForm (CriticalEmbedding.E m) × (ChartForm (CriticalEmbedding.E m) ×
      (CriticalEmbedding.E (criticalDim m) × CriticalEmbedding.E (criticalDim m))))

def radialGaussianParameters (n:ℕ) (α:ℝ) (v:RadialGaussianTuple n) : RadialGaussianTuple n :=
  (α • v.1,(α • v.2.1,(α • v.2.2.1,
    (radialGroundGain n α • v.2.2.2.1,radialGroundGain n α • v.2.2.2.2))))

theorem radialGaussianParameters_smooth (n:ℕ) :
    ContDiffOn ℝ ∞ (fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)
      ((Ioi 0)×ˢuniv) := by
  have smooth : ContDiffOn ℝ ∞
      (fun p : ℝ × RadialGaussianTuple n => radialGroundGain n p.1)
      ((Ioi 0) ×ˢ univ) :=
    (radialGroundGain_smooth n).comp contDiffOn_fst (fun _ h => h.1)
  exact (contDiffOn_fst.smul (contDiff_fst.comp contDiff_snd).contDiffOn).prodMk
    ((contDiffOn_fst.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).prodMk
      ((contDiffOn_fst.smul (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn).prodMk
        ((smooth.smul (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn).prodMk
          (smooth.smul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn))))

/-- Early bounds for the dilation map itself. Its argument contains all
five Gaussian coefficients and the positive radial factor. -/
theorem radialGaussianParameters_compact_price (n J:ℕ) (r value:ℝ) :
    ∃price>0,∀α∈Icc 1 (1+r),∀q:RadialGaussianTuple n,‖q‖≤value→∀l≤J,
      ‖iteratedFDeriv ℝ l (fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)
        (α,q)‖≤price := by
  letI : ProperSpace (RadialGaussianTuple n) := FiniteDimensional.proper ℝ _
  let K:=Icc 1 (1+r) ×ˢ Metric.closedBall (0:RadialGaussianTuple n) value
  let Ω:=(Ioi 0: Set ℝ) ×ˢ (univ:Set (RadialGaussianTuple n))
  have inside : K⊆Ω := fun _ h=>⟨zero_lt_one.trans_le h.1.1,mem_univ _⟩
  obtain ⟨price,pos,bound⟩:=compactChartFiniteOrders J
    (fun _:Unit=>(fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)) (fun _=>K) (fun _=>Ω)
    (fun _=>isCompact_Icc.prod (isCompact_closedBall _ _)) (fun _=>isOpen_Ioi.prod isOpen_univ)
    (fun _=>inside) (fun _=>(radialGaussianParameters_smooth n).of_le (by simp))
  exact ⟨price,pos,fun α ha q hq l hl=>bound () l hl (α,q) ⟨ha,by rw [Metric.mem_closedBall, dist_zero_right]; exact hq⟩⟩

variable {n : ℕ}

/-- A single bound applies to the Gaussian tuple at every actual
positive label radius through the original book radius. -/
theorem radialGaussianParameters_norm_le {r α value:ℝ} (rpos:0≤r)
    (scale:α∈Icc 1 (1+r)) (v:RadialGaussianTuple n) (upper:‖v‖≤value) :
    ‖radialGaussianParameters n α v‖≤((1+r)+(1+r)^n)*value := by
  let a:=1+r
  have ha : 1≤a := by dsimp [a]; linarith
  have hα : 0<α := zero_lt_one.trans_le scale.1
  have one : 1≤α^n := one_le_pow₀ scale.1
  have sqrtOne : 1≤Real.sqrt (α^n) := by simpa using Real.sqrt_le_sqrt one
  have sqle {c:ℝ} (hc:1≤c) : Real.sqrt c≤c := by
    have sq:=Real.sq_sqrt (zero_le_one.trans hc)
    have root:=Real.sqrt_nonneg c
    nlinarith only [sq,root,hc,sq_nonneg (Real.sqrt c-1)]
  have maxGround : radialGroundGain n α≤a^n := by
    unfold radialGroundGain
    apply (div_le_iff₀ hα).mpr
    calc
      _ ≤ α^n := (sqle sqrtOne).trans (sqle one)
      _ ≤ a^n := pow_le_pow_left₀ hα.le scale.2 _
      _ ≤ a^n*α := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans ha) _) scale.1
  have gain : ‖radialGroundGain n α‖≤a+a^n := by
    rw [Real.norm_eq_abs,abs_of_pos (radialGroundGain_pos n hα)]
    exact maxGround.trans (le_add_of_nonneg_left (zero_le_one.trans ha))
  have unit : ‖α‖≤a+a^n := by
    rw [Real.norm_eq_abs,abs_of_pos hα]
    exact scale.2.trans (le_add_of_nonneg_right (pow_nonneg (zero_le_one.trans ha) _))
  have first : ‖v.1‖≤value := (le_max_left _ _).trans upper
  have rest : ‖v.2‖≤value := (le_max_right _ _).trans upper
  have second : ‖v.2.1‖≤value := (le_max_left _ _).trans rest
  have tail : ‖v.2.2‖≤value := (le_max_right _ _).trans rest
  have third : ‖v.2.2.1‖≤value := (le_max_left _ _).trans tail
  have ground : ‖v.2.2.2‖≤value := (le_max_right _ _).trans tail
  have upper₁ {s b:ℝ} (xs:s≤a+a^n) (ys:b≤value) (pos:0≤b) :=
    mul_le_mul xs ys pos (add_nonneg (zero_le_one.trans ha) (pow_nonneg (zero_le_one.trans ha) _))
  simp only [radialGaussianParameters,Prod.norm_def,norm_smul,max_le_iff]
  exact ⟨upper₁ unit first (norm_nonneg _),upper₁ unit second (norm_nonneg _),
    upper₁ unit third (norm_nonneg _),upper₁ gain ((le_max_left _ _).trans ground) (norm_nonneg _),
    upper₁ gain ((le_max_right _ _).trans ground) (norm_nonneg _)⟩

#print axioms radialGroundGain_pos
#print axioms radialGroundGain_smooth
#print axioms radialGroundGain_sq
#print axioms radial_sampled_factor_mem_Icc
#print axioms radialGaussianParameters_smooth
#print axioms radialGaussianParameters_compact_price
#print axioms radialGaussianParameters_norm_le

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
