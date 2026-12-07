import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import CriticalEmbedding.Convergence.UnsmoothedPhysicalMetricLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The actual correction pair under a common native dilation

The pullback of a covariant two-tensor acquires two copies of the
source dilation. Reconstructing the smoothed coefficients in their original
tangent fibers removes the same two factors. Thus the tensor and ambient
outputs in the finite correction agree simultaneously with the outputs at
physical width `s*b`. All charts use the same `s`, while the origins may be
chosen independently. The outer cutoff handles coordinates outside the chart.

On the compact observation windows the physical atlas determines the prices
of the full tensor and position remainders before the scales and inputs are
chosen (TeX 3444–3455, 3520–3561).
-/

noncomputable section
open Function Set Filter Metric Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Smoothing Correction.Phase1 Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) bufferedPairFormNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

section Transport

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]

private theorem chartForm_dilation (B : ChartForm X) (t : ℝ) :
    B.bilinearComp (t • ContinuousLinearMap.id ℝ X) (t • ContinuousLinearMap.id ℝ X) = t^2 • B := by
  ext p q
  change B (t • p) (t • q) = t^2 * B p q
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, pow_two] <;> ring

/-- The derivative of the actual chart change to physical coordinates is
scalar multiplication, even when the chart maps are extended off their domains. -/
theorem fderiv_chart_from_native (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r})
    {z : X} (hz : z ∈ (nativeChart e c s).target) :
    fderiv ℝ ((e : M → X) ∘ (nativeChart e c s).symm) z = (s : ℝ) • ContinuousLinearMap.id ℝ X := by
  have hg : (e : M → X) ∘ (nativeChart e c s).symm =ᶠ[𝓝 z] (fun w => c + (s : ℝ) • w) :=
    Filter.eventuallyEq_of_mem ((nativeChart e c s).open_target.mem_nhds hz)
      (fun _ hw => e.right_inv hw)
  rw [hg.fderiv_eq]
  exact (((hasFDerivAt_id z).const_smul (s : ℝ)).const_add c).fderiv

/-- The genuine chart components of a two-covariant tensor scale by `s²`.
The base point is the physical image of the native coordinate. -/
theorem maximalTensorCoordinates_nativeChart (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) (c : X) (s : {r : ℝ // 0 < r})
    (D : (x : M) → TangentForm X x) {z : X} (hz : z ∈ (nativeChart e c s).target) :
    maximalTensorCoordinates (nativeChart e c s) D z =
      (s : ℝ)^2 • maximalTensorCoordinates e D (c + (s : ℝ) • z) := by
  have hphys : c + (s : ℝ) • z ∈ e.target := hz
  rw [maximalTensorCoordinates_transition he (nativeChart_mem_maximalAtlas he c s) D hz
    ((nativeChart e c s).map_target hz), fderiv_chart_from_native e c s hz,
    chartForm_dilation, nativeChart_symm_apply, e.right_inv hphys]

/-- Localization makes the transformation formula valid on the entire model
space. Only points in the physical chart require a change of tangent frame. -/
theorem maximalTensorInput_nativeChart (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) (θ : X → ℝ) (hθ : tsupport θ ⊆ e.target)
    (c : X) (s : {r : ℝ // 0 < r}) (D : (x : M) → TangentForm X x) :
    maximalTensorInput (nativeChart e c s) (nativeOuterCutoff θ c s) D =
      fun z => (s : ℝ)^2 • maximalTensorInput e θ D (c + (s : ℝ) • z) := by
  funext z
  change θ (c + (s : ℝ) • z) • maximalTensorCoordinates (nativeChart e c s) D z =
    (s : ℝ)^2 • θ (c + (s : ℝ) • z) • maximalTensorCoordinates e D (c + (s : ℝ) • z)
  by_cases hz : c + (s : ℝ) • z ∈ e.target
  · rw [maximalTensorCoordinates_nativeChart e he c s D hz, smul_comm]
  · have hzero : θ (c + (s : ℝ) • z) = 0 := by
      by_contra ha
      exact hz (hθ (subset_tsupport _ ha))
    rw [hzero]
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousLinearMap.ext
    intro q
    change (0 : ℝ) * _ = (s : ℝ)^2 * (0 * _)
    simp only [zero_mul,mul_zero]

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- Convolution at width `b` retains both covariant factors and changes the
physical integration width to `s*b`. -/
theorem chartKernelIntegral_nativeTensor (μ : Measure X) [μ.IsAddHaarMeasure]
    (K : X → ℝ) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    (θ : X → ℝ) (hθ : tsupport θ ⊆ e.target) (c : X) (s : {r : ℝ // 0 < r})
    {b : ℝ} (hb : 0 < b) (D : (x : M) → TangentForm X x) (z : X) :
    chartKernelIntegral μ (scaledMomentKernel b K)
      (maximalTensorInput (nativeChart e c s) (nativeOuterCutoff θ c s) D) z =
      (s : ℝ)^2 • chartKernelIntegral μ (scaledMomentKernel ((s : ℝ)*b) K)
        (maximalTensorInput e θ D) (c + (s : ℝ) • z) := by
  rw [maximalTensorInput_nativeChart e he θ hθ c s D]
  exact nativeConvolution_affine_transport μ K (maximalTensorInput e θ D) c z ((s : ℝ)^2) s.property hb

/-- Reconstruction in the native chart gives exactly the same fiber tensor as
reconstruction after smoothing at physical width, wherever this term is active. -/
theorem maximalChartTensorTerm_nativeChart (μ : Measure X) [μ.IsAddHaarMeasure]
    (K : X → ℝ) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    (θ : X → ℝ) (hθ : tsupport θ ⊆ e.target) (c : X) (s : {r : ℝ // 0 < r})
    {b : ℝ} (hb : 0 < b) (D : (x : M) → TangentForm X x) {x : M} (hx : x ∈ e.source) :
    maximalChartTensorTerm μ (scaledMomentKernel b K) (nativeChart e c s) (nativeOuterCutoff θ c s) D x =
      maximalChartTensorTerm μ (scaledMomentKernel ((s : ℝ)*b) K) e θ D x := by
  let a := nativeChart e c s
  have ha := nativeChart_mem_maximalAtlas he c s
  let Q := maximalChartTensorTerm μ (scaledMomentKernel b K) a (nativeOuterCutoff θ c s) D
  let R := maximalChartTensorTerm μ (scaledMomentKernel ((s : ℝ)*b) K) e θ D
  have same (z : X) (hz : z ∈ a.target) : maximalTensorCoordinates a Q z = maximalTensorCoordinates a R z := by
    have hphys : c + (s : ℝ) • z ∈ e.target := hz
    have hpoint : e (a.symm z) = c + (s : ℝ) • z := e.right_inv hphys
    calc
      maximalTensorCoordinates a Q z = chartKernelIntegral μ (scaledMomentKernel b K)
          (maximalTensorInput a (nativeOuterCutoff θ c s) D) z :=
        maximalTensorCoordinates_reconstruct_self ha hz _
      _ = (s : ℝ)^2 • chartKernelIntegral μ (scaledMomentKernel ((s : ℝ)*b) K)
          (maximalTensorInput e θ D) (c + (s : ℝ) • z) :=
        chartKernelIntegral_nativeTensor μ K e he θ hθ c s hb D z
      _ = maximalTensorCoordinates a R z := by
        change _ = maximalTensorCoordinates a (maximalChartTensorTerm μ _ e θ D) z
        rw [maximalChartTensorTerm_observed μ _ he ha θ D hz (a.map_target hz),
          fderiv_chart_from_native e c s hz, chartForm_dilation, hpoint]
  have hz := a.map_source (show x ∈ a.source from hx)
  have h := maximalTensorCoordinates_injective ha hz Q R (same (a x) hz)
  rwa [a.left_inv (show x ∈ a.source from hx)] at h

/-- Each active summand represents the same tensor in its actual tangent fiber.
This equality uses the same partition weights in both sums. -/
theorem maximalChartTensorSmoothing_nativeChart {ι : Type*} [Fintype ι]
    (μ : Measure X) [μ.IsAddHaarMeasure] (K : X → ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) M univ)
    (e : ι → OpenPartialHomeomorph M X) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (c : ι → X) (s : {r : ℝ // 0 < r}) {b : ℝ} (hb : 0 < b) (D : (x : M) → TangentForm X x) :
    maximalChartTensorSmoothing μ (scaledMomentKernel b K) part (fun i => nativeChart (e i) (c i) s)
      (fun i => nativeOuterCutoff (θ i) (c i) s) D =
      maximalChartTensorSmoothing μ (scaledMomentKernel ((s : ℝ)*b) K) part e θ D := by
  funext x
  unfold maximalChartTensorSmoothing
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : part i x = 0
  · rw [hi]
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousLinearMap.ext
    intro q
    change (0 : ℝ) * _ = 0 * _
    simp only [zero_mul]
  · exact congrArg (fun v : TangentForm X x => part i x • v)
      (maximalChartTensorTerm_nativeChart μ K (e i) (he i) (θ i) (hθ i) (c i) s hb D
        (hpart i (subset_tsupport (part i) hi)))

end Transport

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Both entries agree simultaneously. The tensor equality is an equality of
symmetric sections in the original physical tangent fibers, with no regularity
assumption on either input. -/
theorem smoothedCorrectionPair_eq_physical (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (m : ℕ) {b : ℝ} (hb : 0 < b)
    (W : M → Y) (D : SymmetricTensorSection (I := IM) (M := M)) :
    smoothedCorrectionPair m b A.part (A.nativeCharts c s) (A.nativeCutoffs c s) W D =
      smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D := by
  apply Prod.ext
  · exact A.smoothMap_eq_physical c s m hb W
  · apply Subtype.ext
    funext x
    exact congrArg (fun B : TangentForm X x => B.toLinearMap₁₂)
      (congrFun (maximalChartTensorSmoothing_nativeChart volume (smoothingKernel n m) A.part A.chart
        A.smoothChart A.subordinate A.cutoff A.supportCutoff c s hb (continuousTensorSection D.val)) x)

/-- Choose a finite atlas with actual cutoffs valued in the unit interval.
This strengthens the scale-independent atlas choice by retaining the bound
needed for gain estimates on the tensor component. -/
theorem exists_unit_bufferedScalarAtlas [CompactSpace M] [T2Space M] :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M), ∀ i w, |A.cutoff i w| ≤ 1 := by
  classical
  obtain ⟨I,⟨A⟩⟩ := exists_bufferedScalarAtlas (n := n) (M := M)
  let θ i := Real.smoothTransition ∘ A.cutoff i
  have hsupport (i : I) : tsupport (θ i) ⊆ tsupport (A.cutoff i) :=
    tsupport_comp_subset Real.smoothTransition.zero (A.cutoff i)
  let A' : BufferedScalarAtlas I n M := {
    A with
    cutoff := θ
    smoothCutoff := fun i => Real.smoothTransition.contDiff.comp (A.smoothCutoff i)
    compactCutoff := fun i => (A.compactCutoff i).of_isClosed_subset (isClosed_tsupport _) (hsupport i)
    supportCutoff := fun i => (hsupport i).trans (A.supportCutoff i)
    plateau := fun i x hx y hy => by
      change Real.smoothTransition (A.cutoff i y) = 1
      rw [A.plateau i x hx hy, Real.smoothTransition.one]
  }
  refine ⟨I,A',?_⟩
  intro i w
  change |Real.smoothTransition (A.cutoff i w)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The correction and unfiltered transfer use exactly the native chart,
partition, cutoff and radius constructed from the fixed physical atlas. -/
def TransferAtlas.ofBufferedScalarAtlas (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) : TransferAtlas n M ι where
  chart := A.nativeCharts c s
  maximal := fun i => nativeChart_mem_maximalAtlas (A.smoothChart i) _ _
  part := A.part
  subordinate := A.subordinate
  cutoff := A.nativeCutoffs c s
  radius := A.radius
  radius_pos := A.radius_pos
  regular := fun i => ⟨nativeOuterCutoff_contDiff (A.smoothCutoff i) _ _,
    nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) _ _,
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _⟩
  plateau := fun i x hx => nativeOuterCutoff_plateau (A.chart i) (A.cutoff i) (c i) s hs x (A.plateau i x hx)

theorem TransferAtlas.ofBufferedScalarAtlas_cutoff_le_one (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) :
    ∀ i w, |(TransferAtlas.ofBufferedScalarAtlas A c s hs).cutoff i w| ≤ 1 :=
  fun i w => hA i (c i + (s : ℝ) • w)

/-- The fixed physical atlas and elected grade produce all three geometry
fields of the unfiltered transfer theorem, uniformly in the physical scale.
The finite correction contributes its own comparison and velocity constants. -/
theorem exists_nativeTransferBlock_observations (A : BufferedScalarAtlas ι n M)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hgrade : 4.88 ≤ ε * (m : ℝ)) (R V : ℝ≥0) :
    ∃ B : TransferBlock, B.grade = m ∧ B.ε = ε ∧ B.comparisonPrice = R ∧ B.velocityPrice = V ∧
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
        ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l),
          TransferObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) B (A.nativeCharts c s l) z := by
  obtain ⟨P,T,hP,hT,hprice⟩ := A.exists_native_observation_prices (m+1)
  let B : TransferBlock := ⟨m,Fintype.card ι,ε,hε,hgrade,⟨P,hP⟩,⟨T,zero_le_one.trans hT⟩,R,V⟩
  refine ⟨B,rfl,rfl,rfl,rfl,?_⟩
  intro c s hs l z hz
  have active := hprice c s hs l z hz
  exact ⟨Finset.card_le_univ _,fun i hi => (active i hi).1,fun i hi => (active i hi).2⟩

local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- Simultaneously price the two real discrepancies on the whole observation
support. The constant and width threshold precede the native scale, chart
origins, amplitude, input metric, placement, and observing chart. The pair
on the right of the subtraction is evaluated in the fixed physical charts. -/
theorem exists_physicalPair_moment_bound (A : BufferedScalarAtlas ι n M)
    (m : ℕ) (BD BW : ℝ) (hBD : 0 ≤ BD) (hBW : 0 ≤ BW) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (h u v μ : ℝ), 0 < h → h ≤ η → 0 < u → u ≤ 1 → 0 ≤ v →
      ∀ (g : MetricData) (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
      ∀ D : SymmetricTensorSection (I := IM) (M := M),
        (∀ x, (μ^2)⁻¹ • originalResidual g F x = h • D.val x) →
        (∀ i, ∀ y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
          u^m * ‖iteratedFDeriv ℝ m (chartTensorField (A.nativeCharts c s i) D.val) y‖ ≤ BD) →
        (∀ i, ∀ y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
          u^m * ‖iteratedFDeriv ℝ (m+3) (W ∘ (A.nativeCharts c s i).symm) y‖ ≤ BW) →
        ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l),
        let ob := A.nativeCharts c s l
        let pair := smoothedCorrectionPair m ((s : ℝ)*(u*h^ε)) A.part A.chart A.cutoff W D
        ∀ k ≤ m,
          (v^k * ‖iteratedFDeriv ℝ k (chartTensorField ob (D.val - pair.2.val)) z‖ ≤
            C * (v/u)^k * h^(ε * ((m-k : ℕ) : ℝ))) ∧
          (∀ p q : X, v^k * ‖iteratedFDeriv ℝ k (chartBilinCoefficient ob (D.val - pair.2.val) p q) z‖ ≤
            C * (v/u)^k * h^(ε * ((m-k : ℕ) : ℝ)) * ‖p‖ * ‖q‖) ∧
          v^k * ‖iteratedFDeriv ℝ (k+1) ((W - pair.1) ∘ (ob.symm : X → M)) z‖ ≤
            C * u^2 * (v/u)^k * h^(ε * ((m+2-k : ℕ) : ℝ)) := by
  let O := Fintype.card ι
  obtain ⟨P,T,hP,hT₁,hprices⟩ := A.exists_native_observation_prices (m+1)
  have hT := zero_le_one.trans hT₁
  let C := uniformMomentCost m O P T BD BW
  refine ⟨C,uniformMomentCost_pos m O hP hT hBD hBW,?_⟩
  intro ε hε
  obtain ⟨η,hη,hη1,hsmall⟩ := atlasTaylorWidth_threshold A.radius_pos hε
  refine ⟨η,hη,hη1,?_⟩
  intro c s hs h u v μ hh hη' hu hu1 hv g F W hF hW D hdef hsrcD hsrcW l z hz ob physical k hk
  let b := u*h^ε
  obtain ⟨hb,hb1,hbr⟩ := hsmall h u hh hη' hu hu1
  let B := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let pair := smoothedCorrectionPair m b B.part B.chart B.cutoff W D
  have heq : physical = pair := (smoothedCorrectionPair_eq_physical A c s m hb W D).symm
  rw [heq]
  have hob : ob ∈ maximalAtlas IM ∞ M := B.maximal l
  have hz' : z ∈ ob.target := (B.regular l).2.2 hz
  have active := hprices c s hs l z hz
  have card : (B.part.fintsupport (ob.symm z)).card ≤ O := Finset.card_le_univ _
  let U i := atlasTaylorWindow B.part B.chart i (A.radius/2)
  let V i := atlasTaylorWindow B.part B.chart i A.radius
  have hactive i (hi : i ∈ B.part.fintsupport (ob.symm z)) := (B.part.mem_fintsupport_iff _ i).mp hi
  obtain ⟨hU,hV,hUV,htarget,hone,hmem,hball,hseg⟩ :=
    atlasTaylorWindow_spec B.part B.chart B.cutoff B.radius_pos (fun i => (B.regular i).2.2) B.plateau
  have hVchart i : V i ⊆ (B.chart i).target := subset_closure.trans (htarget i)
  have hball' i (hi : i ∈ B.part.fintsupport (ob.symm z)) :
      ball (B.chart i (ob.symm z)) (2*b) ⊆ V i := hball i _ (hactive i hi) _ hbr
  let D₀ := continuousTensorSection D.val
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D hdef
  have hraw i y (hy : y ∈ V i) : u^m * ‖iteratedFDeriv ℝ m (maximalTensorCoordinates (B.chart i) D₀) y‖ ≤ BD := by
    rw [← chartTensorField_eq_maximalCoordinates]
    exact hsrcD i y hy
  let S := maximalChartTensorSmoothing volume (scaledMomentKernel b (smoothingKernel n m)) B.part B.chart B.cutoff D₀
  have tensor := maximalChartTensorSmoothing_weighted_mom1 m k hk hb hb1 u v h ε hu hv hh rfl
    B.part B.chart B.maximal B.subordinate B.cutoff (fun i => (B.regular i).1)
    (fun i => (B.regular i).2.1) (fun i => (B.regular i).2.2) D₀ hD ob hob hz' O hBD hP hT card
    U V hU hV hUV hVchart (fun i hi => hmem i _ (hactive i hi))
    (hseg _ (smoothingKernel_spec n m).2.2.1 b hb hbr) hone hraw
    (fun i hi a ha => (active i hi).1 a (by omega)) (fun i hi a ha hak => (active i hi).2 a ha (by omega))
  have position := chartSmoothing_weighted_mom2 n m k hk B.part B.chart B.maximal B.subordinate B.cutoff
    (fun i => (B.regular i).1) (fun i => (B.regular i).2.1) (fun i => (B.regular i).2.2)
    W hW ob hob hz' hb hb1 hu hv hh rfl O hP hBW hT card (fun i hi a ha => (active i hi).1 a (by omega))
    (fun i hi a ha hak => (active i hi).2 a ha (by omega))
    (fun i hi => (hball' i hi).trans (hVchart i)) (fun i hi => (hone i).mono (hball' i hi))
    (fun i hi y hy => hsrcW i y (hball' i hi hy))
  have cd := tensor_moment_cost_le_uniform m O k hk hP hT hBD hBW
  have cw := displacement_moment_cost_le_uniform m O k hk hP hT hBD hBW
  have hratio := pow_nonneg (div_nonneg hv hu.le) k
  have td := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd hratio)
    (Real.rpow_nonneg hh.le (ε*((m-k:ℕ):ℝ)))
  have tw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cw (sq_nonneg u)) hratio) (Real.rpow_nonneg hh.le (ε*((m+2-k:ℕ):ℝ)))
  have sign : chartTensorField ob (D.val - pair.2.val) =
      -(maximalTensorCoordinates ob S - maximalTensorCoordinates ob D₀) := by
    funext y
    ext p q
    exact (neg_sub _ _).symm
  refine ⟨?_,fun p q => (tensor.2 p q).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right td (norm_nonneg p)) (norm_nonneg q)),position.trans tw⟩
  rw [sign, iteratedFDeriv_neg_apply, norm_neg]
  exact tensor.1.trans td

/-- Finite correction data evaluated on the pair in the fixed physical atlas.
`V` is the same map in the comparison residual and in its velocity estimate. -/
def PhysicalPairCorrectionAt (A : BufferedScalarAtlas ι n M) (s : {r : ℝ // 0 < r})
    (B : TransferBlock) (g : MetricData) (Fstar W V : M → Y) (μ h u v : ℝ)
    (ob : OpenPartialHomeomorph M X) (z : X) : Prop :=
  let D := originalTransferDemand g (installedPosition Fstar W μ) μ h
  let pair := smoothedCorrectionPair B.grade ((s : ℝ)*(u*h^B.ε)) A.part A.chart A.cutoff W D
  (∀ k ≤ B.grade, v^k * ‖iteratedFDeriv ℝ k (chartTensorField ob
    (comparisonResidual (I := IM) h μ pair.2 (installedPosition Fstar pair.1 μ) V)) z‖ ≤
      (B.comparisonPrice : ℝ) * h^(2 + 1/8 : ℝ)) ∧
  ∀ k ≤ B.grade, v^k * ‖iteratedFDeriv ℝ (k+1) (V ∘ (ob.symm : X → M)) z‖ ≤
    (B.velocityPrice : ℝ) * h^(2/5 : ℝ)

/-- The finite-correction return can use either realization of the same pair
without changing the demand tensor, increment, or any of its numerical prices. -/
theorem transferCorrectionAt_iff_physicalPair (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (B : TransferBlock)
    (g : MetricData) (Fstar W V : M → Y) (μ h u v : ℝ) (hb : 0 < u*h^B.ε)
    (ob : OpenPartialHomeomorph M X) (z : X) :
    TransferCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) B g Fstar W V μ h u v ob z ↔
      PhysicalPairCorrectionAt A s B g Fstar W V μ h u v ob z := by
  unfold TransferCorrectionAt PhysicalPairCorrectionAt
  dsimp only [TransferAtlas.ofBufferedScalarAtlas]
  rw [smoothedCorrectionPair_eq_physical A c s B.grade hb W]

/-- From a finite correction on the physical pair and the original input
tables, obtain the true unfiltered tensor estimate. Compactness produces all
observation data on every receiving chart support. The block is elected
before the common physical scale, chart origins and actual correction maps. -/
theorem exists_buffered_physicalPair_transfer (A : BufferedScalarAtlas ι n M)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hgrade : 4.88 ≤ ε * (m : ℝ)) (R S : ℝ≥0) :
    ∃ B : TransferBlock, B.grade = m ∧ B.ε = ε ∧ B.comparisonPrice = R ∧ B.velocityPrice = S ∧
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
      let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
      ∀ (g : MetricData) (Fstar W V : M → Y),
        ContMDiff IM IY ∞ Fstar → ContMDiff IM IY ∞ W → ContMDiff IM IY ∞ V →
        ∀ μ h u v : ℝ, μ ≠ 0 → 0 < h → h ≤ unsmoothedTransferThreshold G B →
        0 < u → u ≤ 1 → 0 < v → v/u ≤ h^B.ε → TransferSourceTables G B g Fstar W μ h u →
        ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l),
        let ob := A.nativeCharts c s l
        PhysicalPairCorrectionAt A s B g Fstar W V μ h u v ob z → ∀ k ≤ B.grade,
          v^k * ‖iteratedFDeriv ℝ k (chartTensorField ob
            (fun x => (μ^2)⁻¹ • originalResidual g (installedPosition Fstar W μ + μ • V) x)) z‖ ≤
            unsmoothedTransferPrice G B * h^(65/32 + 1/64 : ℝ) := by
  obtain ⟨B,hm,he,hR,hS,hobs⟩ := exists_nativeTransferBlock_observations A m ε hε hgrade R S
  refine ⟨B,hm,he,hR,hS,?_⟩
  intro c s hs G g Fstar W V hstar hW hV μ h u v hμ hh hentry hu hu1 hv hratio src l z hz ob corr k hk
  have hb := mul_pos hu (Real.rpow_pos_of_pos hh B.ε)
  have nativeCorrection := (transferCorrectionAt_iff_physicalPair A c s hs B g Fstar W V μ h u v hb ob z).mpr corr
  exact unsmoothedTransfer_full_jet G B g Fstar W V hstar hW hV hμ hh hentry hu hu1 hv hratio src
    ob (G.maximal l) z ((G.regular l).2.2 hz) (hobs c s hs l z hz) nativeCorrection k hk

end CriticalEmbedding.Convergence
end
