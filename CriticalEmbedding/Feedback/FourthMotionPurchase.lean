import CriticalEmbedding.Feedback.FourthAffineCell
import CriticalEmbedding.Feedback.FourthSecondaryMotion

/-! Direct purchase of the observed fourth displacement on the precise
family of measured affine rooms of the selected source. Neither the
sample nor the normal nor its right inverse is reselected. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMeasuredCellDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeMeasuredCellDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeMeasuredCellChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeMeasuredCellChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» M : Type*} {S : Type} {n : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}



local notation "Field" => QuarticMeanField n M
/-- Every coefficient of this tariff is taken before the chart partition.
The number of occupied grid cells does not appear. -/
def measuredMotionTariff (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (k m : ℕ) (A B F K : ℝ) : ℝ :=
  fourth_geometry_cap atlas windows j m (zero_synthesis_floor j K)
    (∑ l : Fin k, ‖zero_component j l‖*A) F (fixed_graph_fee met positive n k m B K)

/-- Direct use of the selected affine rooms.  There is no pointwise
hypothesis on the size of the inverse-polarization constants.  The only
fees supplied are the preselected upper bounds on the actual normal row,
its derivative, the frame and a pointwise right inverse of the row.
In particular the geometric loss exponent is *zero*. -/
theorem affine_secondary_motion
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (k m : ℕ) (A B F K : ℝ)
    (e β ν sampleFee C : ℝ)
    (ep : 0 < e) (beta : 0 ≤ β) (loss : ν ∈ Icc (0:ℝ) (1/40))
    (an : 0 ≤ sampleFee) (cp : 0 < C) :
    ∃ old : Pos, ∀ (L : MixedPhysicalSite κ «ι» n M),
      L.atlas = atlas → L.window = windows.window → L.exponent = e+2*β →
      L.amplitude ≤ (old:ℝ) →
      ∀ (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ)),
      (∀ i z, z ∈ tsupport (L.atlas.part i) →
        gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box) →
      ∀ {count : ℕ} (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box)),
      (∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
        (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty → ∃ a, slot a = c) →
      (b:ℝ) ≤ 1 → L.δ ≤ (b:ℝ) → (∀ a, tsupport (L.atlas.part a) ⊆ L.window a) →
      let own := fun a ↦ (slot a).val.1
      let ix := fun a ↦ (slot a).val.2
      let cell := fun a ↦ physicalGridSourceBody L.atlas L.center L.scale o b (own a) (ix a)
      ∀ (y : Fin count → X) (inside : ∀ a, y a ∈ cell a)
        (N : ∀ a, NormalMeanChart S k L.reference (L.chart (own a)) L.σ) (t : Fin count → Pos)
        (spread : ∀ a, 2*materialGridRadius n b ≤ (t a:ℝ))
        (good : ∀ a, Metric.closedBall (y a) (t a:ℝ) ⊆ (N a).domain),
      (∀ a, (t a:ℝ) ≤ 1) → (∀ a, (N a).stress = j) →
      (∀ a, let U := Metric.closedBall (y a) (t a:ℝ)
        (∀ z ∈ U, ∃ P : E k →L[ℝ] S,
          ((N a).row z).comp P = ContinuousLinearMap.id ℝ (E k) ∧ ‖P‖ ≤ K) ∧
        WeightedJetBound (m+3) (t a) U (N a).row A ∧
        WeightedJetBound (m+3) (t a) U (fderiv ℝ (N a).row) B ∧
        WeightedJetBound (m+3) (t a) U (N a).frame F) →
      ∀ (U V Z W H : Weight) (quad : «ι» → X → X → X → ℝ),
      let R := fun a ↦ rescaled_ball L o b (own a) (ix a) (N a) met positive
        (inside a) (t a) (spread a) (good a)
      let seed := mixedFourthZeroTensor L U V Z
      let T := mixedFourthZeroTensor L U (V.appendModes W) (Z.appendModes H)
      let g₀ := (L.amplitude^e)^(-3:ℝ)*L.amplitude^(-(e/32))
      let v : Pos := ⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩
      (∀ a z, z ∈ L.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (m+3) v O {z} (g₀⁻¹ • chartTensorField (L.chart a) seed.val) 1) →
      (∀ a z, z ∈ (L.chart a).target → ∀ u v,
        chartTensorField (L.chart a) T.val z u v = chartTensorField (L.chart a) seed.val z u v - quad a u v z) →
      (∀ a z, z ∈ L.obs a → ∀ u r, ForcingJet (m+3) v (L.chart a).target {z} (quad a u r)
        (sampleFee*g₀*L.amplitude^(-ν)*‖u‖*‖r‖)) →
      ∃ P : Field,
        (∀ a z, z ∈ L.obs a →
          meanObservationPrice (P.field ∘ ((L.chart a).symm : X → M)) z m L.δ ≤
            (((m+3:ℕ):ℝ)*(((Fintype.card «ι»*2^n:ℕ):ℝ)*C))*L.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)) ∧
        (∀ a z, z ∈ (L.chart a).target →
          P.field ((L.chart a).symm z) ∈ (fderiv ℝ (L.G ∘ ((L.chart a).symm : X → M)) z).toLinearMap.rangeᗮ) ∧
        ∀ a u r z, z ∈ (L.chart a).target →
          quarticPacketComponent (L.chart a) u r T.val z -
            quarticPacketComponent (L.chart a) u r (linearStrain (I:=IM) L.slope L.G P.field) z =
              ∑ l, zeroCellRemainder L o b box slot (fun _ ↦ k) R T l (L.chart a) u r z := by
  let ceiling := measuredMotionTariff atlas windows j met positive k m A B F K
  have hn : 0 ≤ ceiling := abs_nonneg _
  have room : ν + 0 < 1/40 + 15*e/32 + 7*β := by linarith only [loss.2,ep,beta]
  refine ⟨(secondary_motion_cap e β ν 0 sampleFee ceiling C an hn cp room).choose,?_⟩
  intro L agree body width cap o b box enough count slot covered small fit carry
    own ix cell y inside N t spread good below same account U V Z W H quad R seed T g₀ v old observed sample
  let cost := fun a (l : Fin k) ↦ ‖zero_component (N a).stress l‖*A
  let upper := fun a ↦ ‖bilinearEntries n‖ * ∑ l,cost a l
  let lower := fun a ↦ ((zero_synthesis_floor (N a).stress K):ℝ)
  let graph := fixed_graph_fee met positive n k m B K
  have wired (a : Fin count) := (same_support_geometry L o b (own a) (ix a) (N a) met positive
      m B K).2 v (t a) fit (spread a) (below a) (y a) (inside a) (good a) (account a).1
      A F (account a).2.1 (account a).2.2.1 (account a).2.2.2
  have keeps (a : Fin count) : cell a ⊆ (R a).support :=
    (rescaled_ball_source L o b (own a) (ix a) (N a) met positive
      (inside a) (t a) (spread a) (good a)).2.2.2.2.2.symm.subset
  refine secondary_grid_motion L o b box enough slot (fun _ ↦ k) R U V Z W H quad m
    e β ν 0 sampleFee ceiling C an hn cp loss.1 room width cap covered keeps small fit carry
    upper lower (fun _ ↦ F) (fun _ ↦ graph) cost
    (fun a ↦ (zero_synthesis_floor (N a).stress K).property)
    (fun a ↦ (wired a).2.2.1)
    (fun a ↦ (wired a).2.2.2.1)
    (fun a ↦ (wired a).2.2.2.2.1)
    (fun a ↦ (wired a).2.2.2.2.2) ?_ old observed sample
  intro a
  have lowerEq : lower a = ((zero_synthesis_floor j K):ℝ) := by
    dsimp only [lower]
    rw [same a]
  have rowEq : (∑ l,cost a l) = ∑ l : Fin k,‖zero_component j l‖*A := by
    dsimp only [cost]
    rw [same a]
  have actual : (R a).stress = j := (rescaled_ball_source L o b (own a) (ix a) (N a) met positive
    (inside a) (t a) (spread a) (good a)).2.1.trans (same a)
  change (normalMeanChartPrice L (m+2):ℝ)*
      (normalMeanGeometryPrice n (m+2) (lower a) (∑ l,cost a l) F*
        ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice L.atlas (m+3):ℝ))*‖normalMeanStressReader (R a).stress‖)*
      (‖integerFeedbackStressRead (R a).stress‖+2^(m+3)*‖integerFeedbackStressRead (R a).stress‖*graph) ≤
    ceiling * L.amplitude ^ (-(0:ℝ))
  rw [neg_zero,Real.rpow_zero,mul_one,lowerEq,rowEq]
  exact early_common_geometry atlas windows j m (zero_synthesis_floor j K)
    (∑ l : Fin k, ‖zero_component j l‖ * A) F graph L agree body (R a).stress actual

end CriticalEmbedding.Convergence.FourthPolarization
end
