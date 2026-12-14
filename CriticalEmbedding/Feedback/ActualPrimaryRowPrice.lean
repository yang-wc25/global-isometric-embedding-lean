import CriticalEmbedding.Feedback.ActualPrimaryRows
import CriticalEmbedding.Feedback.ActualPrimaryProjection
import CriticalEmbedding.Feedback.JoinedSlots

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

/-- Both folded rows at a doubled letter use just that slot's two
velocity jets. Changing the sign or exchanging the quadratures leaves
the original velocity bound unchanged. -/
theorem registered_actual_double_row_price {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (T : Site) (W V Z : Weight) (named : W.label = sampledPrimaryLabel)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin W.weight.count) (o : L)
    (m : ℕ) (width : Pos) (O : Set X) (op : IsOpen O) (inside : O ⊆ (T.chart o).target)
    (mask : X → ℝ) {C K : ℝ} (cut : ForcingJet m width O O mask C)
    (pairJet : RegisteredClockJet m width O
      (fun y => fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o))
        (T.chart o) y (some i)) K) :
    let ka := W.carriers (T.phase o) (T.wavelength o)
    let kb := V.carriers (T.phase o) (T.wavelength o)
    let kc := Z.carriers (T.phase o) (T.wavelength o)
    let label := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows j ka kb kc (T.chart o) (T.chart o) label 0 mask
    let fee := (2:ℝ)^m*C*(‖integerFeedbackStressRead j‖*((2:ℝ)^m*K*K))
    ForcingJet m width O O rows.1 fee ∧ ForcingJet m width O O rows.2 fee := by
  intro ka kb kc label rows fee
  let tab := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
  let P := fun y => fullIntegerVelocityOperators tab (T.chart o) y (some i)
  have price (Q : X → RegisteredClockPair n) (paid : RegisteredClockJet m width O Q K) :
      ForcingJet m width O O
        (fun y => mask y • integerFeedbackStressRead j (registeredClockForm (P y) (Q y))) fee :=
    ForcingJet.product op Subset.rfl cut (ForcingJet.linear op Subset.rfl
      (integerFeedbackStressRead j) (registered_clock_form_jet m width O op P Q K K pairJet paid))
  have realRow := price (fun y => (-(P y).1,(P y).2))
    ⟨ForcingJet.neg op Subset.rfl pairJet.1,pairJet.2⟩
  have imagRow := price (fun y => ((P y).2,(P y).1)) ⟨pairJet.2,pairJet.1⟩
  exact ⟨ForcingJet.congr op Subset.rfl realRow
      (fun y hy => (registered_actual_double_rows T W V Z named j i o mask y (inside hy)).1),
    ForcingJet.congr op Subset.rfl imagRow
      (fun y hy => (registered_actual_double_rows T W V Z named j i o mask y (inside hy)).2)⟩

#print axioms registered_actual_double_row_price

variable [DecidableEq L]

/-- The owner reads the chosen slot on the same small projection ball
as the transported mask. Both the observation order and the purchased
mask order bound the grades available for the two folded rows. -/
abbrev RegisteredActualDoubleRowPrices
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J N : ℕ)
    (slot : Fin W.weight.count) (o : L) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) : Prop :=
    let actual := site.withMaterialPhases phase wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let O := Metric.ball (chart anchor) (2*r)
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
    let pair := fun y => fullIntegerVelocityOperators tab chart y (some slot)
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    ∀ m : ℕ, m ≤ N → m ≤ J → ∀ j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X,
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ m:ℝ) *
      rate.value site.amplitude site.δ (par.β+par.η) 0
    let rows := quarticFoldedSourceRows j ka ka ka chart chart label 0 source
    let rowFee := (2:ℝ)^m*C*(‖integerFeedbackStressRead j‖*((2:ℝ)^m*fee*fee))
    RegisteredClockJet m mesh O pair fee ∧
      ForcingJet m mesh O O rows.1 rowFee ∧ ForcingJet m mesh O O rows.2 rowFee

/-- Transport the paid observations to the projection ball. Restriction
to a lower grade keeps the mask at its original mesh and price. -/
theorem registered_actual_primary_row_prices
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J N : ℕ)
    (slot : Fin W.weight.count) (o : L) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (named : W.label = sampledPrimaryLabel)
    (carry : ∀ p, tsupport (site.atlas.part p) ⊆ site.window p)
    {θ : M → ℝ} {V₀ : Set M} {w : Pos} {center : X} {width : ℝ} {packetWindow : Set X} :
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (mesh:ℝ) ≤ 1 →
    RegisteredActualOwnerPrice site N mesh V₀ mask θ o →
    RegisteredActualProjectionWindow site par w o center width packetWindow V₀ mask anchor →
    (∀ p, ∀ y ∈ site.obs p, (site.withMaterialPhases phase wave).observedVelocityWindow
      W p J mesh rate (par.β+par.η) 0 y) →
    RegisteredActualDoubleRowPrices site phase wave W par J N slot o mask anchor rate := by
  classical
  intro mesh₀ small price projection observed
  unfold RegisteredActualDoubleRowPrices
  intro actual chart source mesh cmp r O C tab pair ka label m maskOrder velocityOrder j fee rows rowFee
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cut,_,_⟩ := price
  obtain ⟨_,_,_,_,_,_,_,_,_,window,interior,_⟩ := projection
  have inside : O ⊆ chart.target := window.trans inter_subset_right
  have table := (registered_owner_folded_velocity (rate:=rate) (τ:=par.β+par.η)
    (v:=mesh) (b:=mesh) site phase wave W carry o interior velocityOrder le_rfl small
    j source maskOrder cut observed).1
  have clock : RegisteredClockJet m mesh O pair fee := table (some slot)
  have paid : ForcingJet N mesh univ univ source C := cut
  have localCut : ForcingJet m mesh O O source C := by
    simpa only [div_self mesh.property.ne',max_self,one_pow,one_mul] using
      paid.change_width (v:=mesh) maskOrder (subset_univ O) (subset_univ O)
  exact ⟨clock,registered_actual_double_row_price actual W W W named j slot o
    m mesh O Metric.isOpen_ball inside source localCut clock⟩

#print axioms registered_actual_primary_row_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
