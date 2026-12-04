import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Installation.NativeMetricBounds

/-! Two endpoint checks on the all-orders native identity in TeX 2288–2301.
The same inverse chart and its spatially varying tangent slots are used
on both sides. The second check exposes the actual three physical Grams. -/

set_option autoImplicit false
noncomputable section

open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Installation.I04ConsumerChecks

open ActualMetricHistory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- With no stages, the native divided metric deficit and the pullback of
the original prescribed residual have equal derivatives of every order. -/
theorem zero_stage_native_jets (g : Reference.Draft.Metric n M) (F : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (μ : ℝ) (hμ : 0 < μ) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (v w : E n) (j : ℕ) :
    let z := fun q : E n => c + (s : ℝ) • q
    let D := fun q : E n => inverseChartDifferential e (z q)
    let DF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s)
    iteratedFDeriv ℝ j (fun q =>
      (g.inner (e.symm (z q)) (D q v) (D q w) - inner ℝ (DF q v) (DF q w)) / μ^2) y =
      iteratedFDeriv ℝ j (fun q => originalResidual g F (e.symm (z q)) (D q v) (D q w) / μ^2) y := by
  have h := normalized_native_residual_all_jets g (fun _ => F) (fun _ => 0) (fun _ => 0)
    0 μ hμ (by intro i hi; omega) hF e he c s y hy v w j
  simpa only [Finset.sum_range_zero, sub_zero, inverseChartDifferential,
    Convergence.Smoothing.backwardChartFrame] using h

/-- For two stages, their own positive slopes weight the two errors. The
same middle physical Gram is the first increment's new Gram and the second
increment's old Gram. The chart may be selected after the physical history. -/
theorem two_stage_native_jets (g : Reference.Draft.Metric n M)
    (F : ℕ → M → E (criticalDim n)) (H : ℕ → Phase1.CovariantTwoTensorField n M)
    (slope : ℕ → ℝ) (h₀ : 0 < slope 0) (h₁ : 0 < slope 1)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F 2))
    (μ : ℝ) (hμ : 0 < μ) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (v w : E n) (j : ℕ) :
    let z := fun q : E n => c + (s : ℝ) • q
    let D := fun q : E n => inverseChartDifferential e (z q)
    let DF := fderiv ℝ (nativePosition (F 2 ∘ (e.symm : E n → M)) c s)
    let γ := fun (i : ℕ) (q : E n) =>
      inducedMetric (I := 𝓘(ℝ, E n)) (F i) (e.symm (z q)) (D q v) (D q w)
    let h := fun (i : ℕ) (q : E n) => H i (e.symm (z q)) (D q v) (D q w)
    iteratedFDeriv ℝ j (fun q =>
      (g.inner (e.symm (z q)) (D q v) (D q w) - inner ℝ (DF q v) (DF q w)) / μ^2) y =
      iteratedFDeriv ℝ j (fun q =>
        (originalResidual g (F 0) (e.symm (z q)) (D q v) (D q w) - (h 0 q + h 1 q)) / μ^2 -
        ((slope 0 / μ)^2 * (((slope 0)^2)⁻¹ * (γ 1 q - γ 0 q - h 0 q)) +
         (slope 1 / μ)^2 * (((slope 1)^2)⁻¹ * (γ 2 q - γ 1 q - h 1 q)))) y := by
  have hs (i : ℕ) (hi : i < 2) : 0 < slope i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h₀
    · exact h₁
  have h := normalized_native_residual_all_jets g F H slope 2 μ hμ hs hF e he c s y hy v w j
  have eval (i : ℕ) (x : M) (p q : TangentSpace 𝓘(ℝ, E n) x) :
      stageError F H slope i x p q = ((slope i)^2)⁻¹ *
        (inducedMetric (I := 𝓘(ℝ, E n)) (F (i+1)) x p q -
          inducedMetric (I := 𝓘(ℝ, E n)) (F i) x p q - H i x p q) := rfl
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eval,
    inverseChartDifferential, Convergence.Smoothing.backwardChartFrame] using h

#print axioms zero_stage_native_jets
#print axioms two_stage_native_jets

end CriticalEmbedding.Installation.I04ConsumerChecks
