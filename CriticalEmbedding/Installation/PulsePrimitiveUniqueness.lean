import CriticalEmbedding.Installation.PulseCompanion
import Mathlib.Analysis.Calculus.MeanValue

/-! # Recognition of the literal normalized periodic primitives

Equality follows from the actual derivatives and the actual period mean.
This permits explicit profiles to be identified with the integral operator,
without replacing its definition by an arbitrary antiderivative.
-/

noncomputable section
open MeasureTheory
open scoped Topology
open CriticalEmbedding.Installation.PulsePrimitive

namespace CriticalEmbedding.Installation.PulsePrimitiveUniqueness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem eq_of_deriv_eq_of_mean_eq (T : ℝ) (f g : ℝ → V)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hd : ∀ t, deriv f t = deriv g t) (hm : periodMean T f = periodMean T g) : f = g := by
  have hzero (t : ℝ) : deriv (fun x => f x-g x) t = 0 := by
    rw [deriv_fun_sub (hf t) (hg t),hd t,sub_self]
  have hc (t : ℝ) : f t-g t = f 0-g 0 :=
    is_const_of_deriv_eq_zero (hf.sub hg) hzero t 0
  have hsplit : periodMean T (fun t => f t-g t) = periodMean T f-periodMean T g := by
    unfold periodMean
    exact intervalIntegral.integral_sub
      ((hf.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((hg.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hconst : periodMean T (fun t => f t-g t) = f 0-g 0 := by
    unfold periodMean
    simp only [hc,intervalIntegral.integral_const,sub_zero,one_smul]
  have hbase : f 0-g 0 = 0 := by rw [← hconst,hsplit,hm,sub_self]
  funext t
  exact sub_eq_zero.mp ((hc t).trans hbase)

theorem periodicPrimitive_eq_of_hasDerivAt (T : ℝ) (hT : T ≠ 0) (f g : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (hm : periodMean T f = 0)
    (hg : ∀ t, HasDerivAt g (f t) t) (hgm : periodMean T g = 0) :
    periodicPrimitive T f = g := by
  have hd (t : ℝ) : HasDerivAt (periodicPrimitive T f) (f t) t := by
    simpa only [hm,sub_zero] using periodicPrimitive_hasDerivAt T hT f hf hp t
  apply eq_of_deriv_eq_of_mean_eq T _ _
    (fun t => (hd t).differentiableAt) (fun t => (hg t).differentiableAt)
  · intro t
    rw [(hd t).deriv,(hg t).deriv]
  · rw [periodicPrimitive_average_zero T hT f hf hp hm,hgm]

theorem twicePrimitive_eq_of_two_derivatives (T : ℝ) (hT : T ≠ 0) (f h g : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (hm : periodMean T f = 0)
    (hh : ∀ t, HasDerivAt h (f t) t) (hhm : periodMean T h = 0)
    (hg : ∀ t, HasDerivAt g (h t) t) (hgm : periodMean T g = 0) :
    twicePrimitive T f = g := by
  have he := periodicPrimitive_eq_of_hasDerivAt T hT f h hf hp hm hh hhm
  have hper : Function.Periodic h T := by
    rw [← he]
    exact periodicPrimitive_periodic T hT f hp
  unfold twicePrimitive
  rw [he]
  exact periodicPrimitive_eq_of_hasDerivAt T hT h g
    (continuous_iff_continuousAt.mpr (fun t => (hh t).continuousAt)) hper hhm hg hgm

#print axioms eq_of_deriv_eq_of_mean_eq
#print axioms periodicPrimitive_eq_of_hasDerivAt
#print axioms twicePrimitive_eq_of_two_derivatives

end CriticalEmbedding.Installation.PulsePrimitiveUniqueness
