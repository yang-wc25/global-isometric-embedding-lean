import CriticalEmbedding.Convergence.PhysicalResidualBounds
import CriticalEmbedding.Endpoint.DerivativeSeries

/-!
# Original metric defects measured in physical charts

At each observation point a single material chart compares all iterates. The
two chart directions evaluate the given metric and the derivative of the actual
native position. A positive spatial scale is fixed for the history. Center
coordinates may change with the operation while their physical observation
point stays fixed. The centers belong to the material chart target (TeX 3664–3694).
-/

noncomputable section

open Filter Manifold Bundle Topology
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- Bounds for the actual divided defect on coordinate vectors in one fixed
material chart at each point. Each slot may have its own eventual bound. -/
def FixedChartResidualBounds
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → V) (μ : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ x : M, ∃ e : OpenPartialHomeomorph M (E n),
    e ∈ IsManifold.maximalAtlas IM ∞ M ∧ x ∈ e.source ∧
    ∀ k l : Fin n, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Convergence.chartBilinCoefficient e (Convergence.physicalDividedResidual g F μ h j)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (e x)‖ ≤ C

/-- Native Gram coefficient bounds at the same point provide the residual
bounds. Smoothness of each iterate follows from its actual update and the
smooth chart representatives of its increments. -/
theorem fixedChartResidualBounds_of_native_gram
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F U : ℕ → M → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (hF0 : ContMDiff IM IV ∞ (F 0))
    (hbuffers : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      ∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O)
    (μ : ℝ) (h : ℕ → ℝ) (s : {r : ℝ // 0 < r})
    (hgram : ∀ x : M, ∃ e : OpenPartialHomeomorph M (E n),
      e ∈ IsManifold.maximalAtlas IM ∞ M ∧ x ∈ e.source ∧
      ∃ (c : ℕ → e.target) (y : ℕ → E n), (∀ j, (c j : E n) + (s : ℝ) • y j = e x) ∧
      ∀ k l : Fin n, ∃ C : ℝ, ∀ᶠ j in atTop,
        let v := EuclideanSpace.single k (1 : ℝ)
        let w := EuclideanSpace.single l (1 : ℝ)
        let J := Convergence.inverseChartTangent e (e x)
        let D := fderiv ℝ (Installation.nativePosition (F j ∘ (e.symm : E n → M)) (c j) s) (y j)
        ‖(μ ^ 2 * h j)⁻¹ * (g.inner (e.symm (e x)) (J v) (J w) - inner ℝ (D v) (D w))‖ ≤ C) :
    FixedChartResidualBounds g F μ h := by
  have hU := contMDiff_of_chart_buffers U hbuffers
  have hF (j : ℕ) : ContMDiff IM IV ∞ (F j) := by
    induction j with
    | zero => exact hF0
    | succ j ih =>
      rw [show F (j + 1) = fun x ↦ F j x + U j x from funext (hstep j)]
      exact ih.add (hU j)
  intro x
  obtain ⟨e, he, hx, c, y, hpoint, hb⟩ := hgram x
  refine ⟨e, he, hx, ?_⟩
  intro k l
  obtain ⟨C, hC⟩ := hb k l
  refine ⟨C, hC.mono fun j hj ↦ ?_⟩
  have hy : (c j : E n) + (s : ℝ) • y j ∈ e.target := by
    rw [hpoint j]
    exact e.map_source hx
  have hcomponent := Convergence.physicalDividedResidual_native_component g F μ h j (hF j)
    e he (c j) s (y j) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) hy
  dsimp only at hcomponent
  rw [hpoint j] at hcomponent
  rw [hcomponent]
  exact hj

/-- An eventual outgoing L03 estimate pays for the next divided residual.
The coefficient may vary across operations and blocks. Its product with the
remaining power of the incoming amplitude supplies the eventual bound. -/
theorem fixedChartResidualBounds_of_outgoing_estimates
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → V) (μ : ℝ) (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j)
    (hnext : ∀ j, h (j + 1) = (h j) ^ (65 / 32 : ℝ))
    (hout : ∀ x : M, ∃ e : OpenPartialHomeomorph M (E n),
      e ∈ IsManifold.maximalAtlas IM ∞ M ∧ x ∈ e.source ∧
      ∀ k l : Fin n, ∃ C : ℝ, ∀ᶠ j in atTop, ∃ A : ℝ,
        ‖Convergence.chartBilinCoefficient e
          (fun z ↦ (μ ^ 2)⁻¹ • Installation.originalResidual g (F (j + 1)) z)
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (e x)‖ ≤
            A * (h j) ^ (65 / 32 + 1 / 64 : ℝ) ∧ A * (h j) ^ (1 / 64 : ℝ) ≤ C) :
    FixedChartResidualBounds g F μ h := by
  intro x
  obtain ⟨e, he, hx, hbounds⟩ := hout x
  refine ⟨e, he, hx, ?_⟩
  intro k l
  obtain ⟨C, hC⟩ := hbounds k l
  obtain ⟨K, hK⟩ := eventually_atTop.1 hC
  refine ⟨C, eventually_atTop.2 ⟨K + 1, ?_⟩⟩
  rintro (_ | j) hj
  · omega
  · obtain ⟨A, hraw, hpaid⟩ := hK j (by omega)
    exact (Convergence.physicalDividedResidual_next_component_le g F μ h j (hpos j) (hnext j)
      e (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (e x) A hraw).trans hpaid

/-- The series of the same physical increments is a smooth isometric embedding
once their block estimates, normalized chart residuals and height margins hold. -/
theorem physicalSeries_embedding_of_chart_residuals [CompactSpace M]
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F U : ℕ → M → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (hF0 : ContMDiff IM IV ∞ (F 0))
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ) (hgrade : Tendsto grade atTop atTop)
    (ht0 : 0 ≤ t) (hquota : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hgraded : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (μ : ℝ) (hμ : 0 < μ) (h : ℕ → ℝ) (hpos0 : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = (h j) ^ (65 / 32 : ℝ))
    (hres : FixedChartResidualBounds g F μ h)
    {a : ℕ} (project : V → E a) (hproject : Continuous project) (b : M → E a)
    (d : M → M → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x → ∀ᶠ j in atTop,
      ‖(project (F j x) - b x) - (project (F j y) - b y)‖ ≤ L * d x y)
    (hval : ∀ x, ∀ᶠ j in atTop, ‖project (F j x) - b x‖ ≤ η) :
    let P := fun x ↦ F 0 x + ∑' j, U j x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P = (fun x ↦ (g.inner x).toLinearMap₁₂) := by
  let P : M → V := fun x ↦ F 0 x + ∑' j, U j x
  obtain ⟨ht, hchart⟩ := chartControl_of_finiteBlocks U t quota B grade hgrade
    ht0 hquota hcover hblock hgraded
  obtain ⟨_, hpos, hlim⟩ := amplitude_of_power_recurrence h (65 / 32) (by norm_num) hpos0 hsmall hnext
  obtain ⟨hδ, hD, hdefect⟩ := Convergence.physical_residual_limit_inputs g F hμ.ne' h hpos hlim hres
  obtain ⟨hsum, hsmooth, hmetric⟩ := GlobalEmbedding.Offline.smooth_repair_series_metric_limit (I := IM)
    (F 0) U t (fun j ↦ μ * Real.sqrt (h j)) (fun x ↦ (g.inner x).toLinearMap₁₂)
    (Convergence.physicalDividedResidual g F μ h) hF0 ht hchart hδ hD (fun j x ↦ by
      rw [← actualIterate_eq_partialSum F U hstep j]
      exact hdefect j x)
  have hErr (x : M) :
      Tendsto (fun j ↦ project (F j x) - b x) atTop (𝓝 (project (P x) - b x)) :=
    ((hproject.tendsto (P x)).comp (actualIterate_tendsto_series F U hstep x (hsum x))).sub
      tendsto_const_nhds
  apply sameMap_conclusion g P hsmooth _ hmetric
  exact injective_of_projectedHeight P project b d hb hL hη
    (fun x y hxy ↦ le_of_tendsto ((hErr x).sub (hErr y)).norm (hLip x y hxy))
    (fun x ↦ le_of_tendsto (hErr x).norm (hval x))

#print axioms FixedChartResidualBounds
#print axioms fixedChartResidualBounds_of_native_gram
#print axioms fixedChartResidualBounds_of_outgoing_estimates
#print axioms physicalSeries_embedding_of_chart_residuals

end CriticalEmbedding.Endpoint
