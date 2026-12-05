import CriticalEmbedding.Installation.PulseLocalMaterialCost
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open scoped ContDiff Topology
open CriticalEmbedding.Installation PulseLocalMaterialCost PulseJointHessian PulsePrimitive
local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- The material field can be arbitrary off the observed open ball. Even
-- without global regularity its genuine angular acceleration is recovered.
example (F : X×ℝ→V) (e:V) :
    let T := 2*Real.pi
    let g := fun t:ℝ => Real.cos t • e
    let U := fun q:X×ℝ => if ‖q.1‖<1 then twicePrimitive T g q.2 else F q
    second U (0,0) (0,1) (0,1) = e := by
  intro T g U
  have ht : T≠0 := by positivity
  have hg : ContDiff ℝ ∞ g := Real.contDiff_cos.smul contDiff_const
  have hu : ContDiffAt ℝ 2 U (0,0) := by
    have eq : U =ᶠ[nhds ((0:X),(0:ℝ))] (fun q=> twicePrimitive T g q.2) := by
      have n := (isOpen_lt (continuous_fst.norm) (continuous_const (y:=(1:ℝ)))).mem_nhds
        (x:=((0:X),(0:ℝ))) (by simp)
      filter_upwards [n] with z hz
      exact ite_eq_left hz
    exact (((twicePrimitive_contDiff T g hg).comp contDiff_snd).of_le (by simp)).contDiffAt.congr_of_eventuallyEq eq
  have hp : Function.Periodic g T := by intro t; simp [g,T,Real.cos_periodic t]
  have hm : periodMean T g=0 := by
    unfold periodMean
    change (∫ t in (0:ℝ)..1, Real.cos ((2*Real.pi)*t) • e) = 0
    rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_comp_mul_left _ (by positivity)]
    simp
  have h := vertical_slice U 0 0 T 1 ht g hu hg (fun b=>by simp [U]) hp hm
  simpa [g] using h

#print axioms CriticalEmbedding.Installation.PulseLocalMaterialCost.vertical_slice
#print axioms CriticalEmbedding.Installation.PulseLocalMaterialCost.local_normal_price
