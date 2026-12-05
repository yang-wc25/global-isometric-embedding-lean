import CriticalEmbedding.NewBatch08.SchwartzPacketJets
import CriticalEmbedding.NewBatch08.SampledPacketPrices
import CriticalEmbedding.NewBatch08.SampledDiagonalJets
import CriticalEmbedding.NewBatch08.ObservationMultiplierJets
import CriticalEmbedding.NewBatch08.GuardedSqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! Nonconstant smooth Schwartz packets for the independent multiplier checks. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators ContDiff SchwartzMap Topology

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

private def testBump : ContDiffBump (0 : ℝ) := default

-- A single compactly supported profile is exactly 1+x near the origin.
private def unitSlopeProfile : 𝓢(ℝ, ℝ) :=
  (testBump.hasCompactSupport.mul_left (f := fun y : ℝ => y + 1)).toSchwartzMap
    ((contDiff_id.add contDiff_const).mul testBump.contDiff)

private theorem unitSlopeProfile_near :
    (unitSlopeProfile : ℝ → ℝ) =ᶠ[𝓝 0] (fun x : ℝ => x + 1) := by
  filter_upwards [testBump.eventuallyEq_one] with y hy
  change (y + 1) * testBump y = y + 1
  rw [show testBump y = 1 from hy, mul_one]

private theorem centered_unitSlopeProfile_deriv :
    HasDerivAt (centeredPosition 1 0 unitSlopeProfile) 1 0 := by
  have heq : centeredPosition 1 0 unitSlopeProfile =ᶠ[𝓝 0] (fun x : ℝ => x + 1) := by
    filter_upwards [unitSlopeProfile_near] with y hy
    simpa [centeredPosition, centeredProfile] using hy
  exact ((hasDerivAt_id' (0 : ℝ)).add_const 1).congr_of_eventuallyEq heq

-- An arbitrary nonnegative guard on the site space yields a fixed
-- number after sampling at z. Its value can be zero; no site derivatives
-- are required for the observation derivative of the actual position.
example (ζ : ℝ → ℝ) (hζ : ∀ y, 0 ≤ ζ y) (z : ℝ) :
    let t := guardedIntensity ζ (fun _ => 1) (fun _ => 0)
    sampledPacketCoefficient 1 (t z) 1 = ζ z ∧
      fderiv ℝ (fun x : ℝ => sampledPacketCoefficient 1 (t z) 1 •
        centeredPosition 1 0 unitSlopeProfile x) 0 1 = ζ z := by
  intro t
  have hs : (ζ z)^2 = t z := by simp [t, guardedIntensity]
  have hc : sampledPacketCoefficient 1 (t z) 1 = ζ z := by
    simpa using sampledPacketCoefficient_eq_of_root 1 1 (hζ z) hs
  refine ⟨hc, ?_⟩
  rw [hc, fderiv_apply_one_eq_deriv]
  simpa only [smul_eq_mul, mul_one] using
    (centered_unitSlopeProfile_deriv.const_mul (ζ z)).deriv

-- Spatial mass 1/4 and angular intensity 9·(4/9) yield a unit self-pair.
example :
    let P := sampledPacketCoefficient (1/4) 9 (4/9) • centeredPosition 1 0 unitSlopeProfile
    nativeMetricPairOn Set.univ P P 1 1 0 = 1 := by
  intro P
  calc
    _ = ((1/4 : ℝ) * 9 * (4/9)) * nativeMetricPairOn Set.univ
        (centeredPosition 1 0 unitSlopeProfile) (centeredPosition 1 0 unitSlopeProfile) 1 1 0 :=
      congrFun (sampled_metric_self_eq (mass := 1/4) (t := 9) («ω» := 4/9)
        (by norm_num) (by norm_num) (by norm_num) 1 0 unitSlopeProfile 1 1) 0
    _ = 1 := by
      norm_num [nativeMetricPairOn, nativeVelocityOn, fderivWithin_univ,
        fderiv_apply_one_eq_deriv, Real.inner_apply, centered_unitSlopeProfile_deriv.deriv]

-- The sampled multiplier a(0)=0 is constant in the observation variable.
-- Applying a(x)=x before differentiating gives the entire missing term d.
example (d : ℝ) (hd : 0 < d) :
    let P := centeredPosition d 0 unitSlopeProfile
    fderiv ℝ (observationPosition d 0 id unitSlopeProfile) 0 1 = d ∧
      fderiv ℝ (fun x : ℝ => (0 : ℝ) • P x) 0 1 = 0 ∧ d ≠ 0 := by
  intro P
  have hf0 : unitSlopeProfile 0 = 1 := by simpa using unitSlopeProfile_near.eq_of_nhds
  have hP0 : P 0 = d := by simp [P, centeredPosition, centeredProfile, hf0, smul_eq_mul]
  have hP : DifferentiableAt ℝ P 0 :=
    ((centeredProfile_contDiff d 0 unitSlopeProfile 1).const_smul d).contDiffAt.differentiableAt (by simp)
  refine ⟨?_, by simp, hd.ne'⟩
  have hprod := (hasDerivAt_id' (0 : ℝ)).mul hP.hasDerivAt
  change fderiv ℝ (fun x : ℝ => x • P x) 0 1 = d
  simpa [hP0, Pi.mul_def, smul_eq_mul, fderiv_apply_one_eq_deriv] using hprod.deriv

-- Even a globally nonnegative multiplier can contribute a derivative at
-- a point of positive amplitude. Here its first derivative contributes two.
example :
    let P := centeredPosition 1 0 unitSlopeProfile
    fderiv ℝ (fun x : ℝ => (x + 1)^2 • P x) 0 1 = 3 ∧
      fderiv ℝ (fun x : ℝ => (1 : ℝ) • P x) 0 1 = 1 := by
  intro P
  have hP : HasDerivAt P 1 0 := centered_unitSlopeProfile_deriv
  have hf0 : unitSlopeProfile 0 = 1 := by simpa using unitSlopeProfile_near.eq_of_nhds
  have hP0 : P 0 = 1 := by simp [P, centeredPosition, centeredProfile, hf0]
  have ha : HasDerivAt (fun x : ℝ => (x + 1)^2) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).add_const 1).fun_pow 2
  constructor
  · simpa [Pi.mul_def, hP0, smul_eq_mul, fderiv_apply_one_eq_deriv,
      show (2 : ℝ) + 1 = 3 by norm_num] using (ha.mul hP).deriv
  · simpa only [one_smul, fderiv_apply_one_eq_deriv] using hP.deriv

-- The shell count in the sampled diagonal theorem is a count of labels.
-- Distinct angular strata can share a site (TeX 2801–2807, 2812–2826);
-- a count of sites alone needs the multiplicity factor or an independent
-- grouping identity using the angular weights. With two labels at one
-- site the complete Gram equals four and the sum of self-pairs equals two.
example :
    let P := centeredPosition 1 0 unitSlopeProfile
    let T := fun x : ℝ => ∑ _i : Fin 2, P x
    nativeMetricPairOn Set.univ T T 1 1 0 = 4 ∧
      (∑ _i : Fin 2, nativeMetricPairOn Set.univ P P 1 1 0) = 2 := by
  intro P T
  have hP : HasDerivAt P 1 0 := centered_unitSlopeProfile_deriv
  have hT : HasDerivAt T 2 0 := by
    simpa only [T, Fin.sum_univ_two, Pi.add_def, one_add_one_eq_two] using hP.add hP
  have hgram (G : ℝ → ℝ) : nativeMetricPairOn Set.univ G G 1 1 0 = (deriv G 0)^2 := by
    simp only [nativeMetricPairOn, nativeVelocityOn, fderivWithin_univ, fderiv_apply_one_eq_deriv,
      Real.inner_apply, pow_two]
  norm_num [hgram, hT.deriv, hP.deriv, Fin.sum_univ_two]

#check @sampled_metric_self_eq
#check @observationMultiplier_velocity_jet_le
#check @sampled_metric_diagonal_jet_le_of_shell_counts

#print axioms schwartzPacketPrice_smul
#print axioms centeredPosition_smul
#print axioms sampledPacketCoefficient
#print axioms sampledPacketCoefficient_sq
#print axioms sampledPacketCoefficient_eq_of_root
#print axioms schwartzPacketPrice_sampled
#print axioms sampled_metric_self_eq
#print axioms observationPosition
#print axioms observationMultiplier_position_jet_le
#print axioms observationMultiplier_velocity_jet_le
#print axioms observationMultiplier_velocityWithin_jet_le
#print axioms sampled_metric_diagonal_jet_le_of_shell_counts

end CriticalEmbedding.NewBatch08
