import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Reference.InterfaceDraft
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth metric after a small tensor debit

The debit is relative to the caller's metric on the actual tangent fibers.
The construction supplies the metric record needed in H2, TeX 295–315, for
the smooth symmetric debit of H5, TeX 2080–2097. -/

noncomputable section

open Set Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.Installation

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The unit sublevel set of a form dominating a positive multiple of the
given metric is bounded in the existing tangent fiber topology. -/
private theorem bounded_unit_sublevel_of_metric_lower
    (g : Reference.Draft.Metric n M) (x : M)
    (b : TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hlower : ∀ v, d * g.inner x v v ≤ b v v) :
    Bornology.IsVonNBounded ℝ {v | b v v < 1} := by
  let expand := d⁻¹ • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E n) x)
  refine Bornology.IsVonNBounded.subset ?_ ((g.isVonNBounded x).image expand)
  intro v hv
  have hsmall : d * g.inner x v v < 1 := lt_of_le_of_lt (hlower v) hv
  have hg : 0 ≤ g.inner x v v := by
    by_cases h : v = 0
    · subst v
      simp
    · exact (g.pos x v h).le
  refine ⟨d • v, ?_, ?_⟩
  · change g.inner x (d • v) (d • v) < 1
    calc
      g.inner x (d • v) (d • v) = d * (d * g.inner x v v) := by
        simp [map_smul, smul_eq_mul]
      _ ≤ 1 * (d * g.inner x v v) :=
        mul_le_mul_of_nonneg_right hd1 (mul_nonneg hd.le hg)
      _ < 1 := by simpa using hsmall
  · simp [expand, smul_smul, hd.ne']

/-- The same relative constant controls both sides at every point. -/
private theorem subDebit_comparison (g : Reference.Draft.Metric n M)
    (H : Phase1.CovariantTwoTensorField n M) {ρ : ℝ}
    (hbound : ∀ x v, |H x v v| ≤ ρ * g.inner x v v)
    (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    (1 - ρ) * g.inner x v v ≤ (g.inner x - H x) v v ∧
      (g.inner x - H x) v v ≤ (1 + ρ) * g.inner x v v := by
  change (1 - ρ) * g.inner x v v ≤ g.inner x v v - H x v v ∧
    g.inner x v v - H x v v ≤ (1 + ρ) * g.inner x v v
  obtain ⟨hneg, hpos⟩ := abs_le.mp (hbound x v)
  constructor <;> nlinarith only [hneg, hpos]

/-- Subtract a smooth symmetric debit with a uniform relative diagonal bound
strictly below one. This defines a smooth positive metric on the whole
original tangent bundle. -/
def metricSubDebit (g : Reference.Draft.Metric n M)
    (H : Phase1.CovariantTwoTensorField n M) (hH : Phase1.IsSmoothSymmetricTensor H)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hbound : ∀ x v, |H x v v| ≤ ρ * g.inner x v v) :
    Reference.Draft.Metric n M := by
  have hlower (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :=
    (subDebit_comparison g H hbound x v).1
  exact {
    inner := fun x => g.inner x - H x
    symm := by
      intro x v w
      change g.inner x v w - H x v w = g.inner x w v - H x w v
      have hsym : H x v w = H x w v := (hH.1 x).eq v w
      rw [g.symm x v w, hsym]
    pos := fun x v hv => lt_of_lt_of_le
      (mul_pos (sub_pos.mpr hρ) (g.pos x v hv)) (hlower x v)
    isVonNBounded := fun x => bounded_unit_sublevel_of_metric_lower
      g x (g.inner x - H x) (sub_pos.mpr hρ) (by linarith) (hlower x)
    contMDiff := g.contMDiff.sub_section hH.2
  }

variable (g : Reference.Draft.Metric n M) (H : Phase1.CovariantTwoTensorField n M)
  (hH : Phase1.IsSmoothSymmetricTensor H) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
  (hbound : ∀ x v, |H x v v| ≤ ρ * g.inner x v v)

@[simp] theorem metricSubDebit_inner_apply (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    (metricSubDebit g H hH hρ₀ hρ hbound).inner x v w =
      g.inner x v w - H x v w := rfl

/-- The constructed metric has the uniform coercivity margin (1 - ρ) and
upper comparison (1 + ρ) relative to the original metric. -/
theorem metricSubDebit_comparison (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    (1 - ρ) * g.inner x v v ≤ (metricSubDebit g H hH hρ₀ hρ hbound).inner x v v ∧
      (metricSubDebit g H hH hρ₀ hρ hbound).inner x v v ≤ (1 + ρ) * g.inner x v v :=
  subDebit_comparison g H hbound x v

/-- The H2 small-perturbation hypothesis holds for the constructed metric,
with the very same relative constant as the H5 debit. -/
theorem metricSubDebit_relative_bound (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    |g.inner x v v - (metricSubDebit g H hH hρ₀ hρ hbound).inner x v v| ≤
      ρ * g.inner x v v := by
  rw [metricSubDebit_inner_apply]
  have hdiff : g.inner x v v - (g.inner x v v - H x v v) = H x v v := by ring
  rw [hdiff]
  exact hbound x v

/-- Add the debit back to the deficit on the very same map to recover the
original metric's full bilinear residual. -/
theorem originalResidual_eq_debit_add (F : M → E (criticalDim n))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    originalResidual g F x v w = H x v w +
      originalResidual (metricSubDebit g H hH hρ₀ hρ hbound) F x v w := by
  change g.inner x v w - _ = H x v w + ((g.inner x v w - H x v w) - _)
  ring

end CriticalEmbedding.Installation
