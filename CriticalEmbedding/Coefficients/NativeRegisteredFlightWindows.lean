import CriticalEmbedding.Coefficients.NativePrepaidFlight

/-!
# The doubled observation ball on a registered flight

The request fixes its entry before the transfer family, amplitude, and
physical state.  At that entry one uses the actual row and frame of the
same smoothed chart.  The derivative cost comes from the 512 moments and
the extra order in the high row table.
-/

noncomputable section
open Set Function Manifold MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.TerminalMetricBudget

/-- Order for the elected three-band truncation. This count is independent
of any larger angular or integral order demanded by a later menu. -/
def registeredFlightOrder (n r m : ℕ) : ℕ :=
  let L := nativeGridFeedbackDepth n r
  quarticFeedbackBase (m + (L-520) + 3) L (0 : Fin 2).castSucc + 3

theorem registered_flight_order_bounds (n r m : ℕ) :
    let L := nativeGridFeedbackDepth n r
    let J := registeredFlightOrder n r m
    520 ≤ L ∧ 1 ≤ J ∧ J+514 = m+3*L+2 ∧
      max 1 (J+513)+1 ≤ quarticFeedbackOrder m L ∧
      quarticFeedbackBase m L 0 + (L-520) + 5 ≤ J := by
  intro L J
  have room : 520 ≤ L := by
    have depth : 4 < ((L+1:ℕ):ℝ)*physicalFeedbackMargin r :=
      (nativeGridFeedbackDepth_spec n r).1
    have small : physicalFeedbackMargin r ≤ (1:ℝ)/1024 := by
      unfold physicalFeedbackMargin
      linarith only [blockExponent_le r]
    by_contra! insufficient
    have bound : ((L+1:ℕ):ℝ) ≤ 520 := by exact_mod_cast (show L+1 ≤ 520 by omega)
    have failed := mul_le_mul bound small (physicalFeedbackMargin_pos r).le
      (by norm_num : (0:ℝ) ≤ 520)
    linarith only [depth,failed]
  have exactOrder : J = m+(L-520)+3+2*(L+1)+3 := rfl
  have first : quarticFeedbackBase m L 0 = m+2*(L+1) := rfl
  rw [first]
  unfold quarticFeedbackOrder
  omega

private theorem flight_window_mono {n J : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : CriticalEmbedding.E n → Y} {A : ℝ} {v w : Scale}
    {U Z : Set (CriticalEmbedding.E n)} (inside : Z ⊆ U) (narrow : (v:ℝ) ≤ (w:ℝ))
    (paid : WeightedJetBound J w U f A) : WeightedJetBound J v Z f A := by
  refine ⟨paid.1,?_⟩
  intro l hl y hy
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le narrow l)
    (norm_nonneg _)).trans (paid.2 l hl y (inside hy))

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype idx]
  {count : ℕ} {patchIndex : Type*} {patch : patchIndex → Set M}
  {atlas : BufferedScalarAtlas idx n M} {U : PrefixChartCollars atlas count}
  (rooms : FundedPolarChartCover atlas U patch)
  (g : Reference.Draft.Metric n M)
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {q : ℕ}

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- The same entry admits every chart and every admissible physical state.
The observation width is twice the radius of the room.  Its affine row and
frame are read on the same transfer pair with the same smoothing width. -/
theorem FundedPolarChartCover.registered_double_flight (r J : ℕ) (order : 1 ≤ J)
    (rowLow rowHigh frameFirst frameHigh K limit η : ℝ)
    (f₁ : 0 ≤ frameFirst) (f₂ : 0 ≤ frameHigh) (hLimit : 0 < limit) (hη : 0 < η) :
    let motion := min η (min limit ((1/8)/(1+|K|)))
    ∃ entry > (0:ℝ), entry ≤ 1 ∧
    ∀ (B : PhysicalTransferBlocks atlas) (centers : idx → Model)
      (s : Installation.FiniteInstallationFamily.Scale) (unit : (s:ℝ) ≤ 1)
      (F : M → Target) (μ : ℝ) (state : State),
      PhysicalIterationStandard atlas centers s unit B.block g F ((s:ℝ)*μ) r state →
      (B.block r).ε = blockExponent r/2048 → state.amplitude ≤ entry →
      ∀ par : PhysicalFeedbackParameters n r,
      let loss := blockExponent r/640-par.β
      let z := blockExponent r-2*par.β-2*loss
      let t := 33*state.amplitude^(blockExponent r/2-blockExponent r/640)
      let w := state.width*state.amplitude^(B.block r).ε
      let u := w*state.amplitude^(blockExponent r/1024)
      t = 33*Real.sqrt (state.amplitude^z) ∧
      ∃ wp : 0 < w, w ≤ 1 ∧ 0 < u ∧ 4*u ≤ w ∧ 2*w ≤ atlas.radius ∧
        0 < t ∧ 2*t ≤ u ∧ 2*t ≤ limit ∧ frameFirst*(2*t) ≤ η ∧
      ∀ a ∈ rooms.centers, let i := rooms.chart a
        let point := fun v : Model ↦ centers i+(s:ℝ) • v
        let native := TransferAtlas.ofBufferedScalarAtlas atlas centers s unit
        let σ := (s:ℝ)*μ
        let demand := originalTransferDemand g (installedPosition F state.position σ) σ state.amplitude
        let pair := smoothedCorrectionPair (B.block r).grade w native.part native.chart native.cutoff
          state.position demand
        let Fbar := installedPosition F pair.1 σ
        ∀ y : Model, point y ∈ Metric.ball (atlas.chart i a) (rooms.radius a/8) →
          Metric.closedBall y (4*u) ⊆ point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
          Metric.closedBall y (4*u) ⊆ atlas.observationSet centers s i ∩ (native.chart i).target ∧
          ∀ (N : NormalMeanChart S q Fbar (native.chart i) σ) (A firstCost : ℝ),
            let O := Metric.ball y (4*u)
            ContDiffOn ℝ ∞ N.row O → ContDiffOn ℝ ∞ N.frame O →
            WeightedJetBound 1 ⟨1,zero_lt_one⟩ O N.row rowLow →
            WeightedJetBound (J+513) ⟨w,wp⟩ O N.row rowHigh →
            WeightedJetBound (max 1 J) ⟨w,wp⟩ O N.frame frameHigh →
            ‖N.row y‖ ≤ A → ‖fderiv ℝ N.row y‖ ≤ firstCost → ‖N.frame y‖ ≤ 1 →
            let E := Metric.closedBall y (2*t)
            (∀ x ∈ E, ‖N.row x-N.row y‖ ≤ motion) ∧
            (∀ x ∈ E, ‖fderiv ℝ N.row x-fderiv ℝ N.row y‖ ≤ motion) ∧
            (∀ x ∈ E, ‖N.frame x-N.frame y‖ ≤ min 1 η) ∧
            ∀ (v : Scale), (v:ℝ) ≤ 2*t → ∀ Z ⊆ E,
              WeightedJetBound J v Z N.row (A+motion) ∧
              WeightedJetBound J v Z (fderiv ℝ N.row) (firstCost+motion) ∧
              WeightedJetBound J v Z N.frame (1+min 1 η) := by
  intro motion
  obtain ⟨entry,ep,eu,applyAt⟩ := rooms.integral_gaussian_flight_threshold g r J
    rowLow rowHigh frameFirst frameHigh K limit η 33 f₁ f₂ hLimit hη (by norm_num)
  refine ⟨entry,ep,eu,?_⟩
  intro B centers s unit F μ state std exp under par loss z t w u
  have floor : blockExponent r-blockExponent r/256 ≤ z := by
    dsimp only [z,loss]
    linarith only [blockExponent_pos r]
  have clock : t = 33*Real.sqrt (state.amplitude^z) := by
    have exactPower : z*(1/2) = blockExponent r/2-blockExponent r/640 := by
      dsimp only [z,loss]
      ring
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul state.positive.le,exactPower]
  obtain ⟨wp,wu,up,uw,_,_,_,_,moments,_⟩ :=
    native_flight_interpolation_window std exp par z floor
  obtain ⟨_,four,buffer,serve⟩ := applyAt B centers s unit F μ state std exp under
  have admission := serve par z floor
  dsimp only at admission
  rw [←clock] at admission
  obtain ⟨tp,tu,_,fee,first,frame,charts⟩ := admission
  have twice : 0 < 2*t := mul_pos (by norm_num) tp
  have positiveMotion : 0 < motion :=
    lt_min hη (lt_min hLimit (div_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  let κ := fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
  let R := rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512
  have paid : (1+|R|+|rowHigh|)*((2*t)/u) ≤ motion := fee
  have small : 2*t ≤ limit := by
    have unitU : u ≤ 1 := uw.trans wu
    have base : 1 ≤ 1+|R|+|rowHigh| :=
      le_trans (le_add_of_nonneg_right (abs_nonneg R)) (le_add_of_nonneg_right (abs_nonneg rowHigh))
    calc
      2*t = (2*t/u)*u := (div_mul_cancel₀ _ up.ne').symm
      _ ≤ 2*t/u := mul_le_of_le_one_right (div_nonneg twice.le up.le) unitU
      _ ≤ (1+|R|+|rowHigh|)*(2*t/u) := le_mul_of_one_le_left (div_nonneg twice.le up.le) base
      _ ≤ motion := paid
      _ ≤ limit := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨clock,wp,wu,up,four,buffer,tp,tu,small,first,?_⟩
  intro a ha i point native σ demand pair Fbar y hy
  obtain ⟨room,observed⟩ := charts a ha y hy
  refine ⟨room,observed,?_⟩
  intro N A firstCost O smooth regular low high frameHighAt value firstAt frameAt E
  obtain ⟨drift,shift,move,rowCost,jetCost,frameCost⟩ :=
    first_flight_spatial_fields N.row N.frame y J order ⟨w,wp⟩ ⟨u,up⟩ ⟨2*t,twice⟩
      tu uw moments rowLow rowHigh frameHigh A firstCost motion (min 1 η) positiveMotion
      (lt_min zero_lt_one hη) smooth regular low high frameHighAt value firstAt frameAt paid frame
  refine ⟨drift,shift,move,?_⟩
  intro v narrow Z inside
  exact ⟨flight_window_mono inside narrow rowCost,flight_window_mono inside narrow jetCost,
    flight_window_mono inside narrow frameCost⟩

#print axioms registeredFlightOrder
#print axioms registered_flight_order_bounds
#print axioms FundedPolarChartCover.registered_double_flight

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
