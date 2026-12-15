import CriticalEmbedding.Coefficients.NativeRegisteredMenuReceiver
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation

/-!
# Spatial prices paid on the installed transfer blocks

The history fixes all four coefficients before the blocks are bought.
Each observation and each source test uses that same block family.
A physical state is read at its issued amplitude and actual smoothing
width. The registered weights then pay the original packet on that state.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

def registeredBlockComparison (book : SpatialGridPriceBook) (r : ℕ) : ℝ≥0 :=
  quarticBlockComparisonPrice (samplingGrade r) (registeredMenuMove book r)
    (registeredMenuError book r)

def registeredBlockVelocity (book : SpatialGridPriceBook) (r : ℕ) : ℝ≥0 :=
  quarticBlockVelocityPrice (registeredMenuMove book r)

/-- The observation at the next output grade and the larger source
observation come from one choice of exit block at each index. -/
theorem registered_physical_blocks (atlas : BufferedScalarAtlas L n M)
    (book : SpatialGridPriceBook) :
    ∃ chosen : PhysicalTransferBlocks atlas,
      ObservedQuarticBlockPrices chosen (registeredBlockComparison book)
        (registeredBlockVelocity book) ∧
      ∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) := by
  let comparison := registeredBlockComparison book
  let velocity := registeredBlockVelocity book
  choose family grades exps comps vels paid using fun r:ℕ=>exists_correctionOrder_block atlas r
    (physicalQuarticFeedbackOrder r (nativeGridFeedbackDepth n r)) (comparison r) (velocity r)
  have source (r:ℕ):CorrectionSourceObservation atlas (family r)
      (quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r)):=by
    rw [grades (r+1)]
    exact paid r
  have observe (c:L→X) (e:Installation.FiniteInstallationFamily.Scale) (hs:(e:ℝ)≤1) (r:ℕ) (i:L) (y:X)
      (hy:y∈atlas.observationSet c e i) := (source r c e hs i y hy).lower_grade
        (show (family (r+1)).grade≤quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r) by
          dsimp only [quarticFeedbackOrder]; omega)
  let chosen:=physicalTransferBlocksOfExitFamily atlas family grades observe
  have priced:QuarticBlockPrices chosen comparison velocity:=fun r=>⟨grades r,exps r,comps r,vels r⟩
  exact ⟨chosen, ⟨priced, observe⟩, source⟩

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)
  (ag : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry ag)

section Installed

variable (book : SpatialGridPriceBook) (B : PhysicalTransferBlocks ag)
    (c : L → CriticalEmbedding.E n) (s : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n:=n) (M:=M))

/-- Site of the installed pair before any phase names are attached. -/
def registeredBookSite : MixedPhysicalSite (ℕ ⊕ ℕ) L n M :=
  let par := samplingAt (q:=q) j dual basis ag geo book r
  physicalMixedSite ag geo c s hs (B.block r) g F smooth μ hμ unit
    r par.β par.beta_pos.le par.fine_width p
    (fun (_ : L) (_ : ℕ ⊕ ℕ) (_ : X) ↦ 0) (fun _ _ ↦ 1)

local notation "baseₘ" => registeredBookSite (q:=q) j dual basis ag geo book B c s hs g F
  smooth μ hμ unit r p

/-- No reconstruction from a bound on the sum of the weights is needed.
Each of the four prices is read on the same original chart and forcing. -/
theorem registered_priced_on_site
    (ticket : ObservedQuarticBlockPrices B (registeredBlockComparison book)
      (registeredBlockVelocity book))
    (parts : FeedbackComponentWeights baseₘ (samplingGrade r)
      (registeredMenuMove book r) (registeredMenuError book r)) :
    PricedQuarticWeights ag c s hs B.block g F ((s:ℝ)*μ) r
      (samplingAt (q:=q) j dual basis ag geo book r).β p
      (registeredMenuMove book r) (registeredMenuError book r) parts.weights := by
  intro i a z hz
  rw [(ticket.prices (r+1)).1]
  exact parts.prices i a z hz

/-- The ticket actually pays for the packet on this state. -/
theorem registered_packet_on_site
    (ticket : ObservedQuarticBlockPrices B (registeredBlockComparison book)
      (registeredBlockVelocity book))
    (parts : FeedbackComponentWeights baseₘ (samplingGrade r)
      (registeredMenuMove book r) (registeredMenuError book r)) :
    PhysicalQuarticPacketSolve ag c s hs B.block g F ((s:ℝ)*μ) r
      (samplingAt (q:=q) j dual basis ag geo book r).β p := by
  have paid := registered_priced_on_site (q:=q) j dual basis ag geo book B c s hs
    g F smooth μ hμ unit r p ticket parts
  have velocity : quarticBlockVelocityPrice (registeredMenuMove book r) ≤
      (B.block r).velocityPrice := (ticket.prices r).2.2.2.ge
  have comparison : quarticBlockComparisonPrice (B.block (r+1)).grade
      (registeredMenuMove book r) (registeredMenuError book r) ≤ (B.block r).comparisonPrice := by
    rw [(ticket.prices (r+1)).1]
    exact (ticket.prices r).2.2.1.ge
  exact ⟨QuarticPacketFamily.ofWeights parts.weights,
    PricedQuarticWeights.packet ag c s hs B.block g F ((s:ℝ)*μ) paid velocity comparison⟩

variable {Test Tag : Type*} [Fintype Test] [Fintype Tag]
    (collar : MaterialPhaseCollar ag geo.window)
    (loss : ℕ → SamplingLosses Test) (menu : HistoryMenu Tag Test)
    (k : ℕ) (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0)
    (gap : Fin 3 → {t : ℝ // 0 < t})

/-- The quantitative data use the selected menu index, including the
two physical primary prices. The successful alternative retains the
individual registered fields. On failure every designation is allowed. -/
def registeredSpatialReading : Prop :=
  let par := samplingAt (q:=q) j dual basis ag geo book r
  let base := baseₘ
  let m := samplingGrade r
  let N := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
  PaidModes (q:=q) j dual basis ag geo r m (book.inverse r) (book.seed r)
    (fundedCap (q:=q) j dual basis ag geo collar book r) ∧
  (∀ tag : Tag,
    let price := menu r (book.quoteHistory r) k tag
    let total := spatialPrimaryTotalPrice n (price.multiplicity*price.nodes) 1 2
      (price.mass*price.intensity)
    total*(packetTransitionPrice (base.transition N) N *
      spatialPrimaryNativePrice N price.frequency price.shape) ≤ (registeredMenuMove book r 0:ℝ) ∧
    total*(gaussianProjectionFactor base.atlas base.window base.closed base.inside m *
      price.projection) ≤ (registeredMenuError book r 0:ℝ) ∧
    samplingBounds ag geo collar (loss r) price par p.amplitude ∧
    ((fourthAt (q:=q) j dual basis ag geo book r).coefficient:ℝ)*
      p.amplitude^(blockExponent r/64) ≤ min (price.target:ℝ) 1 ∧
    (commonMaterialDeterminantPrice (book.seed r).buffered.determinant:ℝ)*
      p.amplitude^physicalFeedbackGain r ≤ (price.target:ℝ)) ∧
  ((∃ parts : FeedbackComponentWeights base m (registeredMenuMove book r) (registeredMenuError book r),
    PricedQuarticWeights ag c s hs B.block g F ((s:ℝ)*μ) r par.β p
      (registeredMenuMove book r) (registeredMenuError book r) parts.weights ∧
    PhysicalQuarticPacketSolve ag c s hs B.block g F ((s:ℝ)*μ) r par.β p) ∨
  (∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
    registeredTaggedReceiver (q:=q) j dual basis book r base phase wave packet owner gap
      (loss r) (menu r (book.quoteHistory r) k tag)))

theorem registered_reading_of_receipt
    {orders : ℕ → SamplingOrders} {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos}
    {required : HistoryFloor}
    (receipt : MenuReceipt (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      menu required r k book)
    (positive : 1 ≤ minimum r)
    (ticket : ObservedQuarticBlockPrices B (registeredBlockComparison book)
      (registeredBlockVelocity book))
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (std : PhysicalIterationStandard ag c s hs B.block g F ((s:ℝ)*μ) r p)
    (entered : p.amplitude ≤ registeredReceiverCap (q:=q) j dual basis ag geo collar
      book r packet owner gap) :
    registeredSpatialReading (q:=q) j dual basis ag geo book B c s hs g F smooth μ hμ unit
      r p collar loss menu k packet owner gap := by
  let base := baseₘ
  have funded := ((registered_receiver_cap_spec (q:=q) j dual basis ag geo collar book r
    packet owner gap).2 p.amplitude p.positive entered).1
  refine ⟨receipt.2.2.1.2, ?_, ?_⟩
  · intro tag
    have charged := receipt.2.2.2.2.2 tag
    obtain ⟨move, err, rest⟩ := ChargedSamplingPrice.on_site (q:=q) j dual basis ag geo
      collar charged base rfl rfl funded
    have moveBound : (book.primaryK r:ℝ) ≤ (registeredMenuMove book r 0:ℝ) := by
      change (book.primaryK r:ℝ) ≤ ((max 1 (book.primaryK r) : ℝ≥0):ℝ)
      exact_mod_cast (le_max_right (1:ℝ≥0) (book.primaryK r))
    have errBound : (book.primaryFee r:ℝ) ≤ (registeredMenuError book r 0:ℝ) := by
      change (book.primaryFee r:ℝ) ≤ ((max 1 (book.primaryFee r) : ℝ≥0):ℝ)
      exact_mod_cast (le_max_right (1:ℝ≥0) (book.primaryFee r))
    exact ⟨move.trans moveBound,err.trans errBound,rest⟩
  · by_cases success : Nonempty (FeedbackComponentWeights base (samplingGrade r)
        (registeredMenuMove book r) (registeredMenuError book r))
    · obtain ⟨parts⟩ := success
      exact Or.inl ⟨parts, registered_priced_on_site (q:=q) j dual basis ag geo book B c s hs
        g F smooth μ hμ unit r p ticket parts, registered_packet_on_site (q:=q) j dual basis
        ag geo book B c s hs g F smooth μ hμ unit r p ticket parts⟩
    · right
      intro phase wave
      exact registered_tagged_receiver_of_failure (q:=q) j dual basis book r base phase wave
        packet owner gap collar (blocks:=B.block) (g:=g) (Fstar:=F) (σ:=(s:ℝ)*μ) (state:=p)
        std rfl (ticket.prices r).2.1 carry positive receipt rfl entered success

/-- An actual negative four-weight test excludes the paid branch.
The test uses the prices of this same book at this same state. -/
theorem registered_reading_at_negative_test
    (read : registeredSpatialReading (q:=q) j dual basis ag geo book B c s hs g F smooth μ hμ unit
      r p collar loss menu k packet owner gap)
    (failed : ¬∃ W, PricedQuarticWeights ag c s hs B.block g F ((s:ℝ)*μ) r
      (samplingAt (q:=q) j dual basis ag geo book r).β p
      (registeredMenuMove book r) (registeredMenuError book r) W) :
    ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
      registeredTaggedReceiver (q:=q) j dual basis book r baseₘ phase wave packet owner gap
        (loss r) (menu r (book.quoteHistory r) k tag) := by
  rcases read.2.2 with ⟨parts,paid,_⟩ | received
  · exact (failed ⟨parts.weights,paid⟩).elim
  · exact received

end Installed

universe u

/-- Elect the order from the loss table, then accept a menu and its
history-dependent floor. Fix its index and buy the blocks before the
request. The user can tighten any stage of the request and choose the
installation afterwards. A reached state must meet the accepted limit. -/
theorem exists_registered_spatial_book {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (loss : ℕ → SamplingLosses Test)
    (floor : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    let minimum := fun i ↦ max 1 (floor i)
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type u} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let allowed := QuotedModeEntry (q:=q) j dual basis ag geo collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=q) j dual basis ag geo plan r =
        earlySampling (q:=q) j dual basis ag geo r (loss r)) ∧
      ∃ B : PhysicalTransferBlocks ag,
        ObservedQuarticBlockPrices B (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
        (∀ r, CorrectionSourceObservation ag (B.block r)
          (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
        (gap : ℕ → Fin 3 → Pos) (request : ℕ → Pos),
        let limit := fun r ↦ registeredReceiverCap (q:=q) j dual basis ag geo collar
          plan r (packet r) (owner r) (gap r)
        let submit := fun r ↦ min (request r : ℝ) (limit r)
        (∀ r, 0 < submit r ∧ submit r ≤ request r ∧ submit r ≤ limit r) ∧
        ∀ (accepted : ℕ → ℝ), (∀ t, accepted t ≤ submit t) →
        ∀ (c : L → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
          (g : Reference.Draft.Metric n M) (F : M → Y)
          (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
          (r : ℕ) (p : State),
          PhysicalIterationStandard ag c s hs B.block g F ((s:ℝ)*μ) r p →
          p.amplitude ≤ accepted r →
          registeredSpatialReading (q:=q) j dual basis ag geo plan B c s hs g F smooth μ hμ unit
            r p collar loss menu (index r) (packet r) (owner r) (gap r) := by
  intro minimum
  obtain ⟨orders, buyAt⟩ := exists_menu_history_plan (q:=q) j dual basis ag geo collar
    loss minimum raw metric
  refine ⟨orders, ?_⟩
  intro Tag finite menu required allowed paid receipt
  obtain ⟨plan,initial,possible,marked,index,receipts,stable⟩ := buyAt menu required
  have early (r : ℕ) : samplingAt (q:=q) j dual basis ag geo plan r =
      earlySampling (q:=q) j dual basis ag geo r (loss r) := by
    obtain ⟨_,_,mode,_,_,_⟩ := receipts r
    obtain ⟨k,_,_,_,_,seed,inv,_⟩ := mode.1
    unfold samplingAt
    rw [seed,inv]
    exact earlySampling_eq (q:=q) j dual basis ag geo r (loss r) _
  obtain ⟨B,ticket,source⟩ := registered_physical_blocks ag plan
  refine ⟨plan,initial,possible,marked,index,receipts,stable,early,B,ticket,source,?_⟩
  intro packet owner gap request limit submit
  have within (r : ℕ) : 0 < submit r ∧ submit r ≤ request r ∧ submit r ≤ limit r :=
    ⟨lt_min (request r).property (registered_receiver_cap_spec (q:=q) j dual basis ag geo
       collar plan r (packet r) (owner r) (gap r)).1,min_le_left _ _,min_le_right _ _⟩
  refine ⟨within,?_⟩
  intro accepted lower c s hs g F smooth μ hμ unit r p std fits
  have small : p.amplitude ≤ limit r := (fits.trans (lower r)).trans (within r).2.2
  exact registered_reading_of_receipt (q:=q) j dual basis ag geo plan B c s hs
    g F smooth μ hμ unit r p collar loss menu (index r) (packet r) (owner r) (gap r)
    (receipts r) (le_max_left 1 (floor r)) ticket carry std small

#print axioms registeredBlockComparison
#print axioms registeredBlockVelocity
#print axioms registered_physical_blocks
#print axioms registeredBookSite
#print axioms registered_priced_on_site
#print axioms registered_packet_on_site
#print axioms registeredSpatialReading
#print axioms registered_reading_of_receipt
#print axioms registered_reading_at_negative_test
#print axioms exists_registered_spatial_book

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
