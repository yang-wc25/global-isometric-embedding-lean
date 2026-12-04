import CriticalEmbedding.Installation.NativeResidual
import CriticalEmbedding.Installation.NormalStrain
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.Reference.InterfaceDraft

/-!
# The original metric through the same finite history of physical maps

TeX 2288–2301.  Stage errors below are defined using the actual differentials
of the two successive global maps.  They are charged at their own positive
scales before division by the terminal scale.  The terminal native identity
uses the true derivative of the inverse chart on both tangent slots.

The family of slow debits and the maps are explicit inputs.  This file proves
the exact identities, not the H5 construction or H6/H7 estimates for them.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Filter Set GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Installation.ActualMetricHistory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The complete physical Gram increment minus the supplied slow debit,
divided by that stage's own square.  This uses the actual map at both ends. -/
def stageError (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (i : ℕ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E n) x) :=
  ((slope i)^2)⁻¹ • (inducedMetric (I := 𝓘(ℝ, E n)) (F (i+1)) x -
    inducedMetric (I := 𝓘(ℝ, E n)) (F i) x - (H i x).toLinearMap₁₂)

/-- A true normal step has the full second-form term and the full quadratic
Gram of its displacement, with the deficit sign fixed by the actual maps. -/
theorem stageError_of_normal_step [BoundarylessManifold 𝓘(ℝ, E n) M]
    (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (i : ℕ) (Z : M → E (criticalDim n)) (hstep : F (i+1) = F i + Z)
    (x : M) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F i))
    (hZ : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) 1 Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ normalSpace (I := 𝓘(ℝ, E n)) (F i) y)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    stageError F H slope i x v w = ((slope i)^2)⁻¹ *
      (-2 * inner ℝ ((trueSecondForm (I := 𝓘(ℝ, E n)) (F i) hF x
        (symmetricSquareProduct (TangentSpace 𝓘(ℝ, E n) x) v w) : E (criticalDim n))) (Z x) +
        inducedMetric (I := 𝓘(ℝ, E n)) Z x v w - H i x v w) := by
  change ((slope i)^2)⁻¹ *
    (inducedMetric (I := 𝓘(ℝ, E n)) (F (i+1)) x v w -
      inducedMetric (I := 𝓘(ℝ, E n)) (F i) x v w - H i x v w) = _
  rw [hstep, NormalStrain.inducedMetric_increment_trueSecondForm (F i) Z x hF hZ hn v w]
  ring

/-- The complete original residual of the actual final map is the initial
original residual minus all purchased debits and all rescaled stage errors.
Only the stages before m need positive scales.  The empty history is allowed. -/
theorem normalized_original_residual
    (g : Reference.Draft.Metric n M) (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (m : ℕ) (μ : ℝ) (hμ : 0 < μ) (hs : ∀ i < m, 0 < slope i)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    originalResidual g (F m) x v w / μ^2 =
      (originalResidual g (F 0) x v w - ∑ i ∈ Finset.range m, H i x v w) / μ^2 -
        ∑ i ∈ Finset.range m, (slope i / μ)^2 * stageError F H slope i x v w := by
  let γ := fun i => inducedMetric (I := 𝓘(ℝ, E n)) (F i) x v w
  have hreweight (i : ℕ) (hi : i ∈ Finset.range m) :
      (slope i / μ)^2 * stageError F H slope i x v w =
        (γ (i+1) - γ i - H i x v w) / μ^2 := by
    have hsi : slope i ≠ 0 := (hs i (Finset.mem_range.mp hi)).ne'
    change (slope i / μ)^2 * (((slope i)^2)⁻¹ * (γ (i+1) - γ i - H i x v w)) = _
    field_simp [hsi, hμ.ne']
  have htelescope : (∑ i ∈ Finset.range m, (γ (i+1) - γ i - H i x v w)) =
      γ m - γ 0 - ∑ i ∈ Finset.range m, H i x v w := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub]
  have hsum : (∑ i ∈ Finset.range m, (slope i / μ)^2 * stageError F H slope i x v w) =
      (γ m - γ 0 - ∑ i ∈ Finset.range m, H i x v w) / μ^2 := by
    rw [Finset.sum_congr rfl hreweight, ← Finset.sum_div, htelescope]
  rw [hsum]
  change (g.inner x v w - γ m) / μ^2 =
    ((g.inner x v w - γ 0) - ∑ i ∈ Finset.range m, H i x v w) / μ^2 - _
  ring

/-- The exact H8 balance in any later native chart of the actual terminal
map.  The two inverse-chart tangent arguments are identical in every term. -/
theorem normalized_native_residual
    (g : Reference.Draft.Metric n M) (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (m : ℕ) (μ : ℝ) (hμ : 0 < μ) (hs : ∀ i < m, 0 < slope i)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F m))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) (v w : E n) :
    let z := c + (s : ℝ) • y
    let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let DF := fderiv ℝ (nativePosition (F m ∘ (e.symm : E n → M)) c s) y
    (g.inner (e.symm z) (D v) (D w) - inner ℝ (DF v) (DF w)) / μ^2 =
      (originalResidual g (F 0) (e.symm z) (D v) (D w) -
        ∑ i ∈ Finset.range m, H i (e.symm z) (D v) (D w)) / μ^2 -
      ∑ i ∈ Finset.range m, (slope i / μ)^2 *
        stageError F H slope i (e.symm z) (D v) (D w) := by
  dsimp only
  rw [native_originalResidual_apply g (F m) hF e he c s y hy v w]
  exact normalized_original_residual g F H slope m μ hμ hs _ _ _

/-- The terminal identity is an equality of actual coordinate germs.  Hence
every derivative order agrees, including derivatives of the inverse-chart
tangent arguments themselves.  No slot is frozen while differentiating. -/
theorem normalized_native_residual_all_jets
    (g : Reference.Draft.Metric n M) (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (m : ℕ) (μ : ℝ) (hμ : 0 < μ) (hs : ∀ i < m, 0 < slope i)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F m))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) (v w : E n) (j : ℕ) :
    let D := fun z : E n =>
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let L := fun q : E n =>
      let z := c + (s : ℝ) • q
      let DF := fderiv ℝ (nativePosition (F m ∘ (e.symm : E n → M)) c s) q
      (g.inner (e.symm z) (D z v) (D z w) - inner ℝ (DF v) (DF w)) / μ^2
    let R := fun q : E n =>
      let z := c + (s : ℝ) • q
      (originalResidual g (F 0) (e.symm z) (D z v) (D z w) -
        ∑ i ∈ Finset.range m, H i (e.symm z) (D z v) (D z w)) / μ^2 -
      ∑ i ∈ Finset.range m, (slope i / μ)^2 *
        stageError F H slope i (e.symm z) (D z v) (D z w)
    iteratedFDeriv ℝ j L y = iteratedFDeriv ℝ j R y := by
  intro D L R
  have hc : Continuous (fun q : E n => c + (s : ℝ) • q) := by fun_prop
  have hU : IsOpen {q : E n | c + (s : ℝ) • q ∈ e.target} :=
    e.open_target.preimage hc
  have hgerm : L =ᶠ[𝓝 y] R := by
    filter_upwards [hU.mem_nhds hy] with q hq
    exact normalized_native_residual g F H slope m μ hμ hs hF e he c s q hq v w
  exact (hgerm.iteratedFDeriv ℝ j).eq_of_nhds

#print axioms stageError_of_normal_step
#print axioms normalized_original_residual
#print axioms normalized_native_residual
#print axioms normalized_native_residual_all_jets

end CriticalEmbedding.Installation.ActualMetricHistory
