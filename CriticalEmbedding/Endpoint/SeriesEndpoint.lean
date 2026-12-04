import CriticalEmbedding.Endpoint.GradeControl
import CriticalEmbedding.Endpoint.HeightSeparation
import CriticalEmbedding.Endpoint.InterfaceChecks
import CriticalEmbedding.Endpoint.SequenceIdentity
import GlobalEmbedding.Offline.ChartSeriesLimit

/-!
# The endpoint of the physical correction series

The increments and residual are measured on the actual recursive iterates.
The bases used to measure metric errors may be chosen separately at each point.
The height bounds are needed eventually at each fixed point or pair of points.
The resulting smoothness, embedding and original metric equation concern the
explicit pointwise sum of the same increments (manuscript lines 3664–3715).
-/

noncomputable section

open Filter Manifold Bundle Topology
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- The full prescribed-metric conclusion for the explicit sum of a physical series
whose chart derivatives, true metric defects and projected heights obey the
stated estimates. The strict margins themselves are independent of the iterate. -/
theorem physicalSeries_embedding
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F U : ℕ → M → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (hF0 : ContMDiff IM IV ∞ (F 0))
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (widthExponent : ℕ → ℝ) (hwidth0 : widthExponent 0 = 1 / 32768)
    (hwidthNext : ∀ r, widthExponent (r + 1) = (129 / 130 : ℝ) * widthExponent r)
    (ht0 : 0 ≤ t) (hquota : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hgraded : ∀ x : M, ∃ O : Set (E n),
      IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (widthExponent r) →
        ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (μ : ℝ) (hμ : 0 < μ) (h : ℕ → ℝ) (hpos0 : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = (h j) ^ (65 / 32 : ℝ))
    (hres : ∀ x : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace IM x),
      ∀ i k, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Installation.originalResidual g (F j) x (e i) (e k)‖ ≤ (μ ^ 2 * h j) * C)
    {a : ℕ} (project : V → E a) (hproject : Continuous project) (b : M → E a)
    (d : M → M → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x → ∀ᶠ j in atTop,
      ‖(project (F j x) - b x) - (project (F j y) - b y)‖ ≤ L * d x y)
    (hval : ∀ x, ∀ᶠ j in atTop, ‖project (F j x) - b x‖ ≤ η) :
    let P := fun x ↦ F 0 x + ∑' j, U j x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x => (g.inner x).toLinearMap₁₂) := by
  let P : M → V := fun x ↦ F 0 x + ∑' j, U j x
  obtain ⟨ht, hchart⟩ :=
    chartControl_of_finiteBlocks U t quota B (fun r ↦ Convergence.Checks.observedGrade (widthExponent r))
      (observedGrade_tendsto_of_blockScale widthExponent hwidth0 hwidthNext)
      ht0 hquota hcover hblock hgraded
  obtain ⟨_, hpos, hh⟩ :=
    amplitude_of_power_recurrence h (65 / 32) (by norm_num) hpos0 hsmall hnext
  let D := fun j ↦ normalizedPhysicalResidual g (F j) μ (h j)
  have hD (x : M) (v w : TangentSpace IM x) : ∃ C : ℝ, ∀ᶠ j in atTop, ‖D j x v w‖ ≤ C := by
    obtain ⟨e, he⟩ := hres x
    obtain ⟨C, hC⟩ :=
      originalResidual_bound_of_basis g F (fun j ↦ μ ^ 2 * h j) x e he v w
    exact ⟨C, hC.mono fun j hj ↦
      norm_normalizedPhysicalResidual_apply_le g (F j) μ (h j) hμ (hpos j) x v w hj⟩
  obtain ⟨hsum, hsmooth, hmetric⟩ :=
    GlobalEmbedding.Offline.smooth_repair_series_metric_limit (I := IM)
      (F 0) U t (fun j ↦ μ * Real.sqrt (h j)) (fun x ↦ (g.inner x).toLinearMap₁₂)
      D hF0 ht hchart (physicalDefectScale_tendsto_zero μ h hh) hD
      (originalDefect_eq_scaled_partialSum g F U hstep μ h D (fun j ↦ (hpos j).le)
        (fun j ↦ originalResidual_eq_smul_normalized g (F j) μ (h j) hμ (hpos j)))
  have hErr (x : M) :
      Tendsto (fun j ↦ project (F j x) - b x) atTop (𝓝 (project (P x) - b x)) :=
    ((hproject.tendsto (P x)).comp
      (actualIterate_tendsto_series F U hstep x (hsum x))).sub tendsto_const_nhds
  have hinj : Function.Injective P :=
    injective_of_projectedHeight P project b d hb hL hη
      (fun x y hxy ↦ le_of_tendsto ((hErr x).sub (hErr y)).norm (hLip x y hxy))
      (fun x ↦ le_of_tendsto (hErr x).norm (hval x))
  exact sameMap_conclusion g P hsmooth hinj hmetric

#print axioms physicalSeries_embedding

end CriticalEmbedding.Endpoint
