import CriticalEmbedding.Feedback.NativeHarmonicSampledMixed
import CriticalEmbedding.Feedback.NativeHarmonicSampledSecond
import CriticalEmbedding.Feedback.FineFlight
import CriticalEmbedding.Feedback.RadialPaidObstruction
import CriticalEmbedding.Feedback.JoinedReference
import CriticalEmbedding.Feedback.RegisteredTickets
import CriticalEmbedding.Feedback.ActualPrimaryWindow

/-!
# Mixed sources at the purchased physical centers

Each return has its own order and polynomial degree. The three inverse
rates and the sum of their determinant gains are fixed before choosing
the mesh, the smoothed map or the samples. A selected letter reads the
actual frozen column on its active owner and uses that same column on
the smaller grid.
-/
noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


universe uM uL
variable {n : ℕ} {M : Type uM} {L : Type uL} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Convergence.RegisteredGridSpectrum SpatialGridPriceBook GaussianPrimary Metric
open scoped MeasureTheory
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

/-- A primary letter keeps the exact square of the registered speed.
Secondary letters retain the later packet's own wavelength. -/
private theorem sampled_squared_register {k : ℕ} (a : ℝ) (ha : 0 ≤ a) (later : Letter → ℝ) :
    chargedWavelengthRegister (k:=k) (fun _ => a) later =
      chargedWaveRegister k (Real.sqrt a) later := by
  funext l
  rcases l with j | j
  · by_cases hj : j < k <;>
      simp [chargedWavelengthRegister, chargedWaveRegister, hj, Real.sq_sqrt ha]
  · rfl

/-- The order and degree of each return are charged at its own slot.
All three slots use one mesh entry and one center test. The material
columns below are read from the original buffered cover. -/
theorem native_sampled_mixed_source
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (stage material : ℕ) (C α₀ : Pos) (L₀ rowCost inverseCost value : ℝ) (nonneg : 0 ≤ value)
    (enough : quarticFeedbackOrder (samplingGrade stage) (nativeGridFeedbackDepth n stage) ≤ material) :
    ∃ inverse : Fin 3 → MixedInverseRates, ∃ kernel : Fin 3 → MaterialGridKernelCosts,
    ∃ charge : ℝ, 0 ≤ charge ∧
    let tensor := registeredMaterialTensor n
    let metric := registeredStressCoordinateMetric n
    let grade := samplingGrade stage
    let depth := nativeGridFeedbackDepth n stage
    let order := quarticFeedbackSourceOrder grade depth
    let full := quarticFeedbackOrder grade depth
    ∀ (par : PhysicalFeedbackParameters n stage) (B δ : ℝ), 1 ≤ B → 0 < δ →
    ChargedAtlasComparisonNear atlas windows δ B →
    (∀ o : L, tsupport (atlas.part o) ⊆ windows.window o) →
    ∃ entry : ℝ, 0 < entry ∧
    ∀ (c:L→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
      (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
      (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage full state →
      PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
      (blocks stage).ε=blockExponent stage/2048 →
    ∀(ph:L→(ℕ⊕ℕ)→Model→ℝ) (wv:L→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
        stage par.β par.beta_pos.le par.fine_width state ph wv
      ∀ (owner:M→L) (H:L→Type) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
        (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
        (R:∀x:M,OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
        (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
        (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let exp₀:=blockExponent stage
        let d₀ := Real.sqrt (state.amplitude^(exp₀+2*par.β))
        let waves := chargedWaveRegister U.weight.count d₀ later
        let phase:=chargedPhaseRegister src other
        let installed:=site.withMaterialPhases phase waves
        ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
          (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
          (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) →
        ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
          E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          (∀ j : ↥E₀.labels, RegisteredMaterialWindow true (R j.val).normal
            (R j.val).packet.window (R j.val).center (128*(w:ℝ)) (128*(w:ℝ))
            material rowCost inverseCost) →
        ∀ {Node : Type uM} [Fintype Node] [DecidableEq Node]
          (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
          (center : Node → Model) (tag : Node → ↥E₀.labels)
          (field : Node → Node → StrongDual ℝ Model),
        let own := fun a => owner (tag a).val
        (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
          cover.body (number a) ⊆ Metric.closedBall (center a)
            (Real.sqrt (n:ℝ)*(d₀*(2/state.amplitude^par.β))) ∧
          center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
          (geometry (number a)).1 = own a ∧ ‖(geometry (number a)).2.2‖ ≤ value) →
        let ref := fun a k => site.chart (own k) ((site.chart (own a)).symm (center a))
        let clock := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
        (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
          (some sg,letters) ∈ registeredClusterTests zone →
          let u := quarticOccurrenceWord sg letters
          let fast := decide (∃ _k ∈ u.support, true = true)
          ∃ a ∈ u.support, ∃ visible : ref a a ∈ (R (tag a).val).packet.window,
            let frame := (R (tag a).val).packet.actualKernelCoordinates (ref a a) visible
            charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
              ((R (tag a).val).normal.row (ref a a)) frame
              (∑ k ∈ u.support, ((u k:ℝ)*(clock fast/clock true)) • field a k)).det|) →
        let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
        ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →
        ∀ (i : Fin 3) (origins : L → Model) (o : L) (idx : Fin n → ℤ) (word : Letter →₀ ℤ),
        let z := nativeGridCenter (origins o) b idx
        let shifted := fun _ : L => z
        let zero := fun _ : Fin n => (0:ℤ)
        let O := nativeGridPaletteWindow installed shifted large o zero
        nativeGridCenter (shifted o) large zero = z →
        (physicalGridSourceBody atlas c s shifted large o zero).Nonempty →
        word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) →
        2 ≤ word.support.card →
        let hit := fun a : Node => ∃ y ∈ O, (site.chart o).symm y ∈
          (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let changeChart := fun a => fderiv ℝ
          (((site.chart (own a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z
        (∀ a k, hit a → hit k → k ∈ zone a ∧ ref a a = center a ∧
          ‖(geometry (number k)).2.2.comp (changeChart k) - (field a k).comp (changeChart a)‖ ≤
            state.amplitude^par.detLoss/4) →
        ∃ x Δ : ℝ, (x = exp₀ ∨ x = exp₀+2*par.β) ∧
          0 < Δ ∧ Δ ≤ 1 ∧ state.amplitude^par.detLoss ≤ (C:ℝ)*Δ ∧
          ∃ data : MaterialGridCarrierSource (q:=criticalDim n-n) installed tensor dual basis
            (inverse i) (kernel i) (order i) o word z (materialGridRadius n b) x Δ,
            materialGridCenterCarrier installed o word x z = Complex.ofRealCLM.comp data.nominal := by
  let j₀ := registeredMaterialTensor n
  let m₀ := registeredStressCoordinateMetric n
  let g := samplingGrade stage
  let d := nativeGridFeedbackDepth n stage
  let J := quarticFeedbackSourceOrder g d
  have orderPos (i : Fin 3) : 1 ≤ J i := by unfold J quarticFeedbackSourceOrder; omega
  have limit (i : Fin 3) : i.val+2 ≤ 4 := by omega
  let K := registeredMaterialInversePrice n material rowCost inverseCost
  let R₀ := rowCost+1
  let raw := fun i : Fin 3 => registered_joined_mixed_inverse_higher j₀ m₀ dual basis
    atlas windows (J i) (i.val+2) (criticalDim n-n) (orderPos i) (limit i)
      C α₀ L₀ R₀ K value nonneg
  let transition := fun i => atlas.integerPacketTransitionCost windows.window
    windows.closed windows.inside (J i)
  let A := fun i => (raw i).choose
  let P := fun i => (raw i).choose_spec.2.choose
  let cost := fun i (k : ℕ) => ∑ l : Fin (criticalDim n-n),
    materialTensorPullbackPrice k (A i)*(‖physicalNormalColumnRead j₀ l‖*R₀)
  let inverse := fun i => measuredGridInverseRates α₀ L₀ (cost i (J i))
    (1+P i*K) (((J i).factorial:ℝ)*(A i)^(J i)*2) value (transition i) (J i)
  let kernel := fun i => measuredGridKernelCosts (cost i 1) value (transition i) (i.val+2)
  have debit := fun i => (raw i).choose_spec.2.choose_spec.2
  let gain := fun i => (debit i).choose
  have gainNN (i : Fin 3) : 0 ≤ gain i := (debit i).choose_spec.1
  let total := ∑ i, gain i
  have bought (i : Fin 3) : gain i ≤ total :=
    Finset.single_le_sum (f:=gain) (fun i _ => gainNN i) (Finset.mem_univ i)
  refine ⟨inverse,kernel,total,Finset.sum_nonneg (fun i _ => gainNN i),?_⟩
  intro tensor metric grade depth order full par B δ hB hd compare carried
  let fractions := fun i => (kernel i).spectralFraction tensor dual basis (inverse i)
  let spectral := commonMaterialSpectralFraction fractions
  obtain ⟨meshCap,positive,_,fund⟩ :=
    exists_original_charged_radial_mesh_entry atlas windows par spectral C
  let anchor := registered_anchor_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos
  have loss : 0 < par.detLoss := by
    unfold PhysicalFeedbackParameters.detLoss
    exact add_pos_of_pos_of_nonneg par.eta_pos
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)
  let floorCap := (C:ℝ)^par.detLoss⁻¹
  let entry := min meshCap (min anchor.choose (min (originalChargedGridRowCap par C) floorCap))
  refine ⟨entry,lt_min positive (lt_min anchor.choose_spec.1
    (lt_min (originalChargedGridRowCap_spec par C).1 (Real.rpow_pos_of_pos C.property _))),?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state entered source std exp ph wv
    site owner H laws bodies r R E₀ U src other later exp₀ d₀ waves phase installed cover
    geometry room layout named w width bumps wide materialWindow Node finite dec number
    zone center tag field own matched ref clock passed b large big i origins o idx word
    z shifted zero O eqZ occupied admitted mixed hit changeChart comparison
  obtain ⟨mesh,rest⟩ := le_min_iff.mp entered
  obtain ⟨early,last⟩ := le_min_iff.mp rest
  obtain ⟨row,floorPaid⟩ := le_min_iff.mp last
  have floorBound : state.amplitude^par.detLoss ≤ (C:ℝ) := by
    have paid := Real.rpow_le_rpow state.positive.le floorPaid loss.le
    unfold floorCap at paid
    rwa [Real.rpow_inv_rpow C.property.le loss.ne'] at paid
  have charged (a : Fin U.weight.count) : ‖(geometry a).2.2‖ ≤ value := by
    simpa only [Equiv.apply_symm_apply] using (matched (number.symm a)).2.2.2.2.2
  have normal (j : ↥E₀.labels) : PurchasedNormalRowBounds (R j.val).normal metric
      (order i) (R j.val).packet.window (128*(w:ℝ)) R₀ K :=
    (materialWindow j).2.2.2 _ ((quarticFeedbackSourceOrder_le grade depth i).trans enough)
  let fine := fun _ : Fin U.weight.count => true
  let band := fun _ : Node => exp₀+2*par.β
  have go := (debit i).choose_spec.2 stage par c s small blocks g₁ F regular μ low
    hμ one state full (quarticFeedbackSourceOrder_le grade depth i) source std exp row
    floorBound ph wv owner H laws bodies r R E₀ U src other fine later
  have sameWave : chargedWavelengthRegister (k:=U.weight.count)
      (fun _ => state.amplitude^(exp₀+2*par.β)) later = waves :=
    sampled_squared_register _ (Real.rpow_nonneg state.positive.le _) later
  dsimp only [fine, if_true] at go
  rw [sameWave] at go
  have paid := go cover geometry room layout named charged w width bumps wide δ B hB hd
    compare carried early spectral C total (commonMaterialSpectralFraction_le fractions i)
    le_rfl (bought i) (fund _ state.positive mesh) normal number zone center tag band field
    (fun _ => Or.inr rfl) (fun a => ⟨(matched a).1,(matched a).2.1,(matched a).2.2.1,
      (matched a).2.2.2.1,(matched a).2.2.2.2.1⟩)
    large big origins o idx word eqZ occupied admitted mixed
  let valid := fun (a : Node) (frequency : StrongDual ℝ Model) =>
    ∃ visible : ref a a ∈ (R (tag a).val).packet.window,
      let frame := (R (tag a).val).packet.actualKernelCoordinates (ref a a) visible
      total*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
        ((R (tag a).val).normal.row (ref a a)) frame frequency).det|
  obtain ⟨sg,letters,test,readings⟩ := registered_chosen_frequency_receipt
    cover named number zone o O (i.val+2) (limit i) word mixed admitted fine later
    exp₀ par.β par.detLoss par.beta_pos.le geometry other z own field
    (fun k => (matched k).2.2.2.2.1) valid passed
    (fun a k ha hk => ⟨(comparison a k ha hk).1,(comparison a k ha hk).2.2⟩)
  have received := paid (fun _ => by
    refine ⟨sg,letters,test,?_⟩
    let u := quarticOccurrenceWord sg letters
    let fast := decide (∃ a ∈ u.support, fine (number a) = true)
    obtain ⟨same,active,exactWave,k,hk,separation,error,_⟩ := readings
    refine ⟨same,active,exactWave,k,hk,?_⟩
    let reference := ∑ a ∈ u.support,
      ((u a:ℝ)*(clock fast/clock (fine (number a)))) • field k a
    refine ⟨?_,?_⟩
    · -- The clock register agrees on all letters, including the tail.
      have registered : chargedWavelengthRegister (fun a => clock (fine a)) later = waves :=
        sameWave
      change ‖reference.comp (changeChart k) -
        ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^
          (if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀) /
          chargedWavelengthRegister (fun a => clock (fine a)) later l)) •
            chargedObservedFrequency site.chart geometry other (site.chart o) z l‖ ≤
              state.amplitude^par.detLoss at error
      rw [registered] at error
      exact error
    · have self : ref k k = center k := (comparison k k (active k hk) (active k hk)).2.1
      change valid k reference at separation
      dsimp only [valid] at separation
      rw [self] at separation
      exact separation)
  obtain ⟨positiveΔ,smallΔ,realForm,data,nominal,_⟩ := received
  let x := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
  have bandPaid : x = exp₀ ∨ x = exp₀+2*par.β := by unfold x; split <;> simp
  refine ⟨x,_,bandPaid,positiveΔ,smallΔ,?_,data,?_⟩
  · rw [mul_comm (C:ℝ), div_mul_cancel₀ _ C.property.ne']
  · rw [nominal]
    exact realForm

#print axioms native_sampled_mixed_source

/-- Charge the visit rectangles in the second mean and the full fine
projection in the moment goal. The latter uses the parameter selected
by these losses, before buying any of the order-dependent coefficients. -/
def nativeSampledMenuLoss {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → Pos)
    (dim : ℕ) (power : Pos) (other : ℕ → SamplingLosses Unit)
    (required : ℕ → ℝ) (k : ℕ) : SamplingLosses Unit :=
  let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
    (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
  let J := fun i => quarticFeedbackBase (samplingGrade i) (nativeGridFeedbackDepth n i) 0+3
  let steps := fun i => 2*nativeGridFeedbackDepth n i+1
  let top := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7
    (J i) (steps i+1+1)
  let reserve := registeredPrimaryReserve ids 7 (J k) (steps k+1)
  let P := registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
    dual basis geometry k (samplingGrade k) (early k) (registeredReservedSeed (det k) reserve)
    dim power
  let demand := registeredStageDemand (some top) k (required k)
  let need := registeredFineNeed (M:=M) P+1
  { other k with
    dimension := fun _ => dim
    exponent := fun _ => power
    secondLoss := reserve
    fineExtra := max (other k).fineExtra demand
    momentGoal := max (other k).momentGoal (max (9/8) ((need:ℝ)*P.β)) }

/-- Depth for the inverse transport and its extra derivative. The
positive truncation, the moment and the raw angular degree are fixed
before any row tariff or state. -/
def nativeSampledMaterialOrder (n : ℕ) (orders : ℕ → SamplingOrders)
    (trunc₀ reserve : ℕ → ℕ) (k : ℕ) : ℕ :=
  let depth := nativeGridFeedbackDepth n k
  let tail := quarticFeedbackOrder (samplingGrade k) depth
  let target := (orders k).moment
  let height := registeredIntegralDepth n target (tail+target+5) (trunc₀ k+1)
  max (reserve k) (height + max (depth-520) 1)

/-- In a menu receipt the actual calibrated parameter only sees the
four losses. The selected slot's determinant and every measured price
can therefore stay in the installed receipt. -/
private theorem sampled_receipt_parameter {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (k : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (dim : ℕ) (power : Pos) (reserve : ℕ)
    (loss : SamplingLosses Unit) (price : SamplingPrices Unit) (book : SpatialGridPriceBook)
    (seed : book.seed k = sampledSeed atlas geometry k loss price)
    (dimension : loss.dimension = fun _ => dim) (exponent : loss.exponent = fun _ => power)
    (second : loss.secondLoss = (reserve:ℝ≥0)) :
    samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis atlas geometry book k =
      registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (samplingGrade k) early (registeredReservedSeed det reserve) dim power := by
  let tensor := registeredMaterialTensor n
  let rates := fun i => MaterialGridKernelCosts.rates basis (book.inverse k i)
  have matchStart := (registered_physical_election_from (q:=criticalDim n-n) tensor dual basis
    geometry k (samplingGrade k) 1 1 (registeredReservedSeed det reserve)
    dim power 1 1 1 1 1 early rates).1
  rw [← matchStart]
  unfold samplingAt
  rw [seed]
  unfold sampledSeed
  rw [dimension, exponent]
  dsimp only [pricedGridParameters]
  apply original_native_grid_parameters_of_losses
    (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=criticalDim n-n) (Manifold₁:=M) tensor dual basis k
      (samplingGrade k)
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    fin_cases i
    · cases reserve <;> rfl
    · have adjusted := second.trans (registered_reserved_seed_loss det reserve).symm
      first | exact adjusted | exact congrArg (fun x : ℝ≥0 => (x:ℝ)) adjusted

/-- The elected moment supplies the fine projection derivative, and
the angular degree covers the original seven-moment rectangles. The
extra fine slots use their own schedule. -/
theorem native_sampled_menu_orders {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → Pos)
    (dim : ℕ) (power : Pos) (other : ℕ → SamplingLosses Unit) (required : ℕ → ℝ)
    (collar : MaterialPhaseCollar atlas geometry.window)
    {orders : ℕ → SamplingOrders} {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {metric : Pos}
    {menu : HistoryMenu Unit Unit} {reserveFloor : HistoryFloor} {k index₀ : ℕ}
    {book : SpatialGridPriceBook}
    (quoted : MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
      atlas geometry collar orders
        (nativeSampledMenuLoss geometry dual basis early det dim power other required)
          minimum rawPrice metric menu reserveFloor k index₀ book)
    (trunc₀ extra : ℕ) :
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let depth := nativeGridFeedbackDepth n k
    let J := quarticFeedbackBase (samplingGrade k) depth 0+3
    let steps := 2*depth+1
    let debit := registeredPrimaryReserve ids 7 J (steps+1)
    let P := samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis atlas geometry book k
    let q := (orders k).moment
    let degree := (orders k).angle
    let tail := quarticFeedbackOrder (samplingGrade k) depth
    let material := nativeSampledMaterialOrder n orders (fun _ => trunc₀) (fun _ => extra) k
    P = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (samplingGrade k) (early k) (registeredReservedSeed (det k) debit)
      dim power ∧
    RegisteredHermiteBudget ids 7 J steps P dim power q material degree ∧
    ((9/8:ℝ) < P.β*((q:ℝ)+1) ∧
      RegisteredSourceFields true (0 < trunc₀+1) (registeredFineNeed (M:=M) P+1 ≤ q) ∧
      registeredIntegralDepth n q (tail+q+5) (trunc₀+1) + (depth-520) ≤ material ∧
      registeredIntegralDepth n q (tail+q+5) (trunc₀+1) + 1 ≤ material) ∧
    required k < ((degree+1:ℕ):ℝ)*P.β := by
  intro ids depth J steps debit P q degree tail material
  let start := fun i => quarticFeedbackBase (samplingGrade i) (nativeGridFeedbackDepth n i) 0+3
  let count := fun i => 2*nativeGridFeedbackDepth n i+1
  let top := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
    7 (start i) (count i+1+1)
  let demand := registeredStageDemand (some top) k (required k)
  let loss := nativeSampledMenuLoss geometry dual basis early det dim power other required k
  obtain ⟨_,_,_,seed,_,all⟩ := quoted
  have rate := sampled_receipt_parameter geometry dual basis k (early k) (det k) dim power
    debit loss _ book seed rfl rfl rfl
  have cover : (orders k).Covers loss P := (all ()).1
  have moment : max (9/8:ℝ) (((registeredFineNeed (M:=M) P+1:ℕ):ℝ)*P.β) <
      ((q+1:ℕ):ℝ)*P.β := by
    let live := registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (samplingGrade k) (early k) (registeredReservedSeed (det k) debit)
      dim power
    have paid : max (9/8:ℝ) (((registeredFineNeed (M:=M) live+1:ℕ):ℝ)*live.β) <
        ((q+1:ℕ):ℝ)*P.β :=
      (le_max_right (other k).momentGoal _).trans_lt cover.2.1
    have same : live = P := rate.symm
    rwa [same] at paid
  have enough : (9/8:ℝ) < P.β*((q:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_comm P.β] using (le_max_left _ _).trans_lt moment
  have fit : registeredFineNeed (M:=M) P+1 ≤ q := by
    have bound := lt_of_mul_lt_mul_right ((le_max_right _ _).trans_lt moment) P.beta_pos.le
    have strict : registeredFineNeed (M:=M) P+1 < q+1 := by exact_mod_cast bound
    exact Nat.le_of_lt_succ strict
  let height := registeredIntegralDepth n q (tail+q+5) (trunc₀+1)
  have limit : height + max (depth-520) 1 ≤ material := le_max_right _ _
  have jet : height+1 ≤ material := (Nat.add_le_add (Nat.le_refl height) (le_max_right _ _)).trans limit
  have gap : demand < ((degree+1:ℕ):ℝ)*P.β := by
    have enlarged : demand ≤ loss.fineExtra := le_max_right _ _
    have threshold : demand ≤ 1/8 + 3*blockExponent k + loss.fineExtra := by
      linarith only [enlarged,blockExponent_pos k]
    exact (threshold.trans (le_max_right _ _)).trans_lt cover.2.2.2.2.1
  refine ⟨rate,?_,⟨enough,⟨Nat.succ_pos _,fit⟩,?_,jet⟩,
    (registered_stage_demand_ge _ _ _).trans_lt gap⟩
  · rw [rate] at enough gap ⊢
    exact registered_guarded_stage geometry dual basis ids (fun _ => 7) start count k
      (samplingGrade k) (early k) (det k) dim power q (trunc₀+1) tail material degree
        (required k) enough jet gap
  · exact (Nat.add_le_add (Nat.le_refl height) (le_max_left _ _)).trans limit

#print axioms nativeSampledMenuLoss
#print axioms nativeSampledMaterialOrder
#print axioms native_sampled_menu_orders

/-- A carried return in the paid observation ball also lies in the
window of the selected-word lemma. An empty source uses the empty
window, without requiring any support to be nonempty. -/
private theorem sampled_wide_carry {Cut : Type*}
    (site : MixedPhysicalSite Letter L n M) (origins : L → Model) (mesh : Pos)
    (chart : Cut → L) (index : Cut → Fin n → ℤ) (W : Weight)
    (P : Cut → Finset Letter)
    (small : W.carriedByRooms
      (fun c => nativeHarmonicWindow site origins mesh (chart c) (index c)) P) :
    W.carriedByRooms (fun c => registeredWideWindow site origins mesh (chart c) (index c)) P := by
  intro a
  obtain ⟨c,letters,placed⟩ := small a
  refine ⟨c,letters,placed.trans ?_⟩
  change nativeHarmonicWindow site origins mesh (chart c) (index c) ⊆
    registeredWideWindow site origins mesh (chart c) (index c)
  unfold nativeHarmonicWindow
  split
  · unfold nativeHarmonicBall registeredWideWindow
    exact Set.image_mono Set.subset_union_right
  · exact Set.empty_subset _

/-- The selected word is read on the original mask and transported
through the occupied-letter inclusion, without moving its actual center.
This gives the installed mixed readings for every return on this box. -/
theorem native_sampled_mixed_returns
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (stage material : ℕ) (C α₀ : Pos) (L₀ rowCost inverseCost value : ℝ) (nonneg : 0 ≤ value)
    (enough : quarticFeedbackOrder (samplingGrade stage) (nativeGridFeedbackDepth n stage) ≤ material)
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Unit}
    {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {met : Pos}
    {menu : HistoryMenu Unit Unit} {required : HistoryFloor}
    {collar : MaterialPhaseCollar atlas windows.window} {index₀ : ℕ} {book : SpatialGridPriceBook}
    (quoted : MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
      atlas windows collar orders loss minimum rawPrice met menu required stage index₀ book)
    (B δ : ℝ) (hB : 1 ≤ B) (hd : 0 < δ)
    (compare : ChargedAtlasComparisonNear atlas windows δ B)
    (carried : ∀ o : L, tsupport (atlas.part o) ⊆ windows.window o)
    (chart : L → M)
    (charted : ∀ o, (atlas.chart o).toPartialEquiv = extChartAt IM (chart o))
    (covered : ∀ o, originalCutoffBody atlas chart o ⊆ interior (windows.window o)) :
    let offer := native_sampled_mixed_source atlas windows dual basis stage material C α₀
      L₀ rowCost inverseCost value nonneg enough
    let charge := offer.choose_spec.choose_spec.choose
    let price := menu stage (book.quoteHistory stage) index₀ ()
    price.inverse = offer.choose → price.kernel = offer.choose_spec.choose →
    price.determinant = (fun _ => C) →
    let tensor := registeredMaterialTensor n
    let metric := registeredStressCoordinateMetric n
    let grade := samplingGrade stage
    let depth := nativeGridFeedbackDepth n stage
    let order := quarticFeedbackSourceOrder grade depth
    let full := quarticFeedbackOrder grade depth
    let par := samplingAt (q:=criticalDim n-n) tensor dual basis atlas windows book stage
    ∃ entry : ℝ, 0 < entry ∧
    ∀ (c:L→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
      (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
      (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage full state →
      PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
      (blocks stage).ε=blockExponent stage/2048 →
    ∀(ph:L→(ℕ⊕ℕ)→Model→ℝ) (wv:L→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
        stage par.β par.beta_pos.le par.fine_width state ph wv
      ∀ (owner:M→L) (H:L→Type) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
        (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
        (R:∀x:M,OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
        (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
        (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let exp₀:=blockExponent stage
        let d₀ := Real.sqrt (state.amplitude^(exp₀+2*par.β))
        let waves := chargedWaveRegister U.weight.count d₀ later
        let phase:=chargedPhaseRegister src other
        let installed:=site.withMaterialPhases phase waves
        ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
          (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
          (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) →
        ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
          E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          (∀ j : ↥E₀.labels, RegisteredMaterialWindow true (R j.val).normal
            (R j.val).packet.window (R j.val).center (128*(w:ℝ)) (128*(w:ℝ))
            material rowCost inverseCost) →
        ∀ {Node : Type uM} [Fintype Node] [DecidableEq Node]
          (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
          (center : Node → Model) (tag : Node → ↥E₀.labels)
          (field : Node → Node → StrongDual ℝ Model),
        let own := fun a => owner (tag a).val
        (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
          cover.body (number a) ⊆ Metric.closedBall (center a)
            (Real.sqrt (n:ℝ)*(d₀*(2/state.amplitude^par.β))) ∧
          center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
          (geometry (number a)).1 = own a ∧ ‖(geometry (number a)).2.2‖ ≤ value) →
        let ref := fun a k => site.chart (own k) ((site.chart (own a)).symm (center a))
        let clock := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
        (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
          (some sg,letters) ∈ registeredClusterTests zone →
          let u := quarticOccurrenceWord sg letters
          let fast := decide (∃ _k ∈ u.support, true = true)
          ∃ a ∈ u.support, ∃ visible : ref a a ∈ (R (tag a).val).packet.window,
            let frame := (R (tag a).val).packet.actualKernelCoordinates (ref a a) visible
            charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
              ((R (tag a).val).normal.row (ref a a)) frame
              (∑ k ∈ u.support, ((u k:ℝ)*(clock fast/clock true)) • field a k)).det|) →
        let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
        ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →
        (∀ (shift : L → Model) (o : L) (idx : Fin n → ℤ),
          (physicalGridSourceBody atlas c s shift large o idx).Nonempty →
          let z := nativeGridCenter (shift o) large idx
          let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site shift large o idx,
            (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
          let changeChart := fun a => fderiv ℝ
            (((site.chart (own a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z
          ∀ a k, hit a → hit k → k ∈ zone a ∧ ref a a = center a ∧
            ‖(geometry (number k)).2.2.comp (changeChart k) - (field a k).comp (changeChart a)‖ ≤
              state.amplitude^par.detLoss/4) →
        ∀ (W : Weight) (elected : MixedPrimaryCover installed W),
          (∀ a, W.label a = Finsupp.single (Sum.inl a.val) 1) →
        ∀ (origins : L → Model) (box : Finset (Fin n → ℤ))
          (stencil : ∀ i y, y ∈ tsupport (atlas.part i) →
            gridCardinalStencil (nativeChart (site.chart i) (origins i) b y) ⊆ box),
          let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          let idx := fun c : ↥cuts => c.val.2
          let origin := fun c : ↥cuts => c.val.1
          let partition := physicalGridPartition atlas c s origins b box stencil
          let inside : ∀ t, tsupport (partition t) ⊆ (site.chart (origin t)).source :=
            fun t ↦ ((physicalGridPartition_spec atlas c s origins b box stencil).2.2.2 t).trans
              (atlas.subordinate (origin t))
          let roomAt := fun t : ↥cuts =>
            tsupport (physicalGridMask atlas c s origins b (origin t) (idx t))
          let wideAt := fun t : ↥cuts => registeredWideWindow site origins b (origin t) (idx t)
          (∀ T : Set M, W.occupiedLetters T ⊆ U.occupiedLetters (returnSourceRegion roomAt wideAt T)) →
          let masks := fun t => tsupport (partition t)
          let balls := fun t => nativeHarmonicWindow site origins b (origin t) (idx t)
          ∀ (V Z : Weight) (i : Fin 3) (two : 1 ≤ i.val → V.hasLetterOrder 2)
            (three : 2 ≤ i.val → Z.hasLetterOrder 3),
            (1 ≤ i.val → V.carriedByRooms balls (fun t ↦ W.occupiedLetters (masks t))) →
            (2 ≤ i.val → Z.carriedByRooms balls
              (fun t ↦ W.occupiedLetters (masks t) ∪ V.occupiedLetters (masks t))) →
            let G := on_rooms installed W V Z i elected.hasLetterOrder two three origin partition inside
            registeredMixedReadings (q:=criticalDim n-n) tensor dual basis site phase waves stage grade
              (book.seed stage) (book.inverse stage) (book.kernel stage) origins b idx G := by
  intro offer charge price sameInverse sameKernel sameDet tensor metric grade depth order full par
  obtain ⟨rawEntry,posRaw,buy⟩ := offer.choose_spec.choose_spec.choose_spec.2
    par B δ hB hd compare carried
  obtain ⟨_,_,gate,hGate,_,reach⟩ := registered_wide_word_entry par B δ atlas.radius 0
    hB hd atlas.radius_pos le_rfl
  refine ⟨min rawEntry gate,lt_min posRaw hGate,?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state entered source std exp ph wv
    site owner H laws bodies r R E₀ U src other later exp₀ d₀ waves phase installed cover
    geometry room layout named w width bumps wide materialWindow Node finite dec number
    zone center tag field own matched ref clock passed b large big comparisons W elected
    labels origins box stencil cuts idx origin partition inside roomAt wideAt bridge masks balls
    V Z i two three second third G
  obtain ⟨rawPaid,gatePaid⟩ := le_min_iff.mp entered
  have registered := buy c s small blocks g₁ F regular μ low hμ one state rawPaid
    source std exp ph wv owner H laws bodies r R E₀ U src other later cover geometry room layout
    named w width bumps wide materialWindow number zone center tag field matched passed large big
  obtain ⟨le,spread,radius,_,_,close⟩ := reach _ state.positive gatePaid
  have fits : 2*materialGridRadius n b ≤ atlas.radius :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
      (add_nonneg (Real.sqrt_nonneg _) zero_le_one)) (by norm_num : (0:ℝ) ≤ 2)).trans radius
  have fitsWide : 2*materialGridRadius n large ≤ atlas.radius := by
    unfold materialGridRadius
    rw [big]
    exact radius
  let d := ((n:ℝ)+1)*(b:ℝ)
  have widthOK : 4*(d+B*(B*(2*d)+2*d)) ≤ (large:ℝ) := spread.trans_eq big.symm
  have path := (close s s.property.le small exp₀ exp₀ (Or.inl rfl) (Or.inl rfl)).1
  have maskOn := (physicalGridPartition_spec atlas c s origins b box stencil).1
  have identity : masks = roomAt := by
    funext t
    change tsupport (partition t : M → ℝ) = _
    exact congrArg (fun f : M → ℝ => tsupport f) (maskOn t)
  have carried₂ (h : 1 ≤ i.val) : V.carriedByRooms wideAt
      (fun t => W.occupiedLetters (roomAt t)) := by
    rw [← identity]
    exact sampled_wide_carry site origins b origin idx V _ (second h)
  have carried₃ (h : 2 ≤ i.val) : Z.carriedByRooms wideAt
      (fun t => W.occupiedLetters (roomAt t) ∪ V.occupiedLetters (roomAt t)) := by
    rw [← identity]
    exact sampled_wide_carry site origins b origin idx Z _ (third h)
  refine native_mixed_readings_on_menu (q:=criticalDim n-n) tensor dual basis
    site phase waves quoted () origins b idx G ?_
  intro a mixed cell l center₀ label seen
  have palette : G.palette cell = occupiedFeedbackPalette W V Z i (roomAt cell) := by
    rw [← identity]
    exact ((on_rooms_spec installed W V Z i elected.hasLetterOrder two three
      origin partition inside).2.2 cell).2
  have body : G.body cell = physicalGridSourceBody atlas c s origins b l (idx cell) := by
    change (site.chart (origin cell)) '' tsupport (partition cell : M → ℝ) = _
    rw [maskOn cell] <;> rfl
  have selected : label ∈ selectedReturnWordSet (G.palette cell) (i.val+2) (G.body cell)
      (installed.forcing W V Z i l) := (mixedGridIndex G.labels a).2.property
  rw [palette,body] at selected
  obtain ⟨eqZ,occupied,admitted⟩ := registered_actual_selected_word_window installed U W V Z
    cover elected labels carried origins b origin idx fits δ B hB compare chart charted covered
    large fitsWide i cell path widthOK bridge carried₂ carried₃ label selected
  let shift := fun _ : L => center₀
  let zero := fun _ : Fin n => (0:ℤ)
  have comparison := comparisons shift l zero occupied
  rw [show nativeGridCenter (shift l) large zero = center₀ from eqZ] at comparison
  obtain ⟨x,Δ,band,positive,unit,reserve,data,same⟩ :=
    registered i origins l (idx cell) label eqZ occupied admitted mixed comparison
  refine ⟨x,Δ,band,positive,unit,?_,order i,le_rfl,?_⟩
  · change state.amplitude^par.detLoss ≤ (price.determinant i:ℝ)*Δ
    rw [sameDet]
    exact reserve
  · change ∃ supplied : MaterialGridCarrierSource (q:=criticalDim n-n)
        installed tensor dual basis (price.inverse i) (price.kernel i)
        (order i) l label center₀ (materialGridRadius n b) x Δ,
      materialGridCenterCarrier installed l label x center₀ = Complex.ofRealCLM.comp supplied.nominal
    rw [sameInverse,sameKernel]
    exact ⟨data,same⟩

#print axioms native_sampled_mixed_returns

/-- Restrict the registered four-letter tests to the first sheet, using
the very same finite tower of nodes. The result covers all mixed slots
of all three returns. In particular only the single-letter readings of
the first return are still needed to pass the second solve. -/
theorem native_sampled_chosen_second
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (stage material : ℕ) (C α₀ : Pos) (L₀ rowCost inverseCost value : ℝ) (nonneg : 0 ≤ value)
    (enough : quarticFeedbackOrder (samplingGrade stage) (nativeGridFeedbackDepth n stage) ≤ material)
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Unit}
    {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {met : Pos}
    {menu : HistoryMenu Unit Unit} {required : HistoryFloor}
    {collar : MaterialPhaseCollar atlas windows.window} {index₀ : ℕ} {book : SpatialGridPriceBook}
    (quoted : MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
      atlas windows collar orders loss minimum rawPrice met menu required stage index₀ book)
    (B δ : ℝ) (hB : 1 ≤ B) (hd : 0 < δ)
    (compare : ChargedAtlasComparisonNear atlas windows δ B)
    (carried : ∀ o : L, tsupport (atlas.part o) ⊆ windows.window o)
    (chart : L → M)
    (charted : ∀ o, (atlas.chart o).toPartialEquiv = extChartAt IM (chart o))
    (covered : ∀ o, originalCutoffBody atlas chart o ⊆ interior (windows.window o))
    (packet : Fin 3 → ℝ≥0) (ownerRate : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos) :
    let offer := native_sampled_mixed_source atlas windows dual basis stage material C α₀
      L₀ rowCost inverseCost value nonneg enough
    let charge := offer.choose_spec.choose_spec.choose
    let price := menu stage (book.quoteHistory stage) index₀ ()
    price.inverse = offer.choose → price.kernel = offer.choose_spec.choose →
    price.determinant = (fun _ => C) →
    let tensor := registeredMaterialTensor n
    let metric := registeredStressCoordinateMetric n
    let grade := samplingGrade stage
    let depth := nativeGridFeedbackDepth n stage
    let order := quarticFeedbackSourceOrder grade depth
    let full := quarticFeedbackOrder grade depth
    let par := samplingAt (q:=criticalDim n-n) tensor dual basis atlas windows book stage
    ∃ entry : ℝ, 0 < entry ∧
    ∀ (c:L→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
      (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
      (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage full state →
      PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
      (blocks stage).ε=blockExponent stage/2048 →
    ∀(ph:L→(ℕ⊕ℕ)→Model→ℝ) (wv:L→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
        stage par.β par.beta_pos.le par.fine_width state ph wv
      ∀ (owner:M→L) (H:L→Type) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
        (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
        (R:∀x:M,OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
        (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
        (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let exp₀:=blockExponent stage
        let d₀ := Real.sqrt (state.amplitude^(exp₀+2*par.β))
        let waves := chargedWaveRegister U.weight.count d₀ later
        let phase:=chargedPhaseRegister src other
        let installed:=site.withMaterialPhases phase waves
        ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
          (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
          (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) →
        ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
          E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          (∀ j : ↥E₀.labels, RegisteredMaterialWindow true (R j.val).normal
            (R j.val).packet.window (R j.val).center (128*(w:ℝ)) (128*(w:ℝ))
            material rowCost inverseCost) →
        ∀ {Node : Type uM} [Fintype Node] [DecidableEq Node]
          (number : Node ≃ Fin U.weight.count) (center : Node → Model)
          (tag : Node → ↥E₀.labels),
        let Key := Σ _ : Fin 2, Node
        let emb : Node → Key := fun a => ⟨0,a⟩
        ∀ (zone : Key → Finset Key) (field : Key → Key → StrongDual ℝ Model),
        let own := fun a => owner (tag a).val
        (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
          cover.body (number a) ⊆ Metric.closedBall (center a)
            (Real.sqrt (n:ℝ)*(d₀*(2/state.amplitude^par.β))) ∧
          center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
          (geometry (number a)).1 = own a ∧ ‖(geometry (number a)).2.2‖ ≤ value) →
        let ref := fun a k => site.chart (own k) ((site.chart (own a)).symm (center a))
        let clock := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
        (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
          (some sg,letters) ∈ registeredClusterTests zone →
          let u := quarticOccurrenceWord sg letters
          let fast := decide (∃ _k ∈ u.support, true = true)
          ∃ a ∈ u.support, ∃ visible : ref a.2 a.2 ∈ (R (tag a.2).val).packet.window,
            let frame := (R (tag a.2).val).packet.actualKernelCoordinates (ref a.2 a.2) visible
            charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
              ((R (tag a.2).val).normal.row (ref a.2 a.2)) frame
              (∑ k ∈ u.support, ((u k:ℝ)*(clock fast/clock true)) • field a k)).det|) →
        let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
        ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →
        (∀ (shift : L → Model) (o : L) (idx : Fin n → ℤ),
          (physicalGridSourceBody atlas c s shift large o idx).Nonempty →
          let z := nativeGridCenter (shift o) large idx
          let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site shift large o idx,
            (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
          let changeChart := fun a => fderiv ℝ
            (((site.chart (own a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z
          ∀ a k, hit a → hit k → emb k ∈ zone (emb a) ∧ ref a a = center a ∧
            ‖(geometry (number k)).2.2.comp (changeChart k) - (field (emb a) (emb k)).comp (changeChart a)‖ ≤
              state.amplitude^par.detLoss/4) →
        registeredTaggedReceiver (q:=criticalDim n-n) tensor dual basis book stage site phase waves
          packet ownerRate gap (loss stage) price →
        ∀ (W : Weight) (elected : MixedPrimaryCover installed W),
          (∀ a, W.label a = Finsupp.single (Sum.inl a.val) 1) →
        (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W) →
        W.weight.mean = 0 →
        elected.countRate ≤ (book.seed stage).primaryCount.coefficient →
        (elected.loss:ℝ) ≤ ((book.seed stage).primaryCount.loss:ℝ)*(par.β+par.η) →
        (∀ k : Fin 3, ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β →
          let d : Pos := ⟨Real.sqrt (state.amplitude^y),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ s, ∀ z ∈ site.obs s, installed.observedVelocityWindow W s
            (order k) d (book.seed stage).primary (par.β+par.η) 0 z) →
        ∀ (origins : L → Model) (box : Finset (Fin n → ℤ))
          (stencil : ∀ i y, y ∈ tsupport (atlas.part i) →
            gridCardinalStencil (nativeChart (site.chart i) (origins i) b y) ⊆ box),
          let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          let idx := fun c : ↥cuts => c.val.2
          let origin := fun c : ↥cuts => c.val.1
          let partition := physicalGridPartition atlas c s origins b box stencil
          let inside : ∀ t, tsupport (partition t) ⊆ (site.chart (origin t)).source :=
            fun t ↦ ((physicalGridPartition_spec atlas c s origins b box stencil).2.2.2 t).trans
              (atlas.subordinate (origin t))
          let roomAt := fun t : ↥cuts =>
            tsupport (physicalGridMask atlas c s origins b (origin t) (idx t))
          let wideAt := fun t : ↥cuts => registeredWideWindow site origins b (origin t) (idx t)
          (∀ T : Set M, W.occupiedLetters T ⊆ U.occupiedLetters (returnSourceRegion roomAt wideAt T)) →
          registeredRoomPalettes site phase waves elected origin partition inside wideAt →
          ∀ first : MaterialGridMeanData (q:=criticalDim n-n) tensor dual basis site phase waves
            stage grade (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse stage t))
            (book.seed stage) W W W 0,
          let G₂ := secondPriceGrid installed W elected origin partition inside
          (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
            nativeSampledSlot (q:=criticalDim n-n) tensor dual basis site phase waves stage book
              origins b idx G₂ a (packet 0) (ownerRate 0) (gap 0)) →
          nativeSampledSecondResult (q:=criticalDim n-n) tensor dual basis site phase waves stage
            book origins b idx elected origin partition inside packet ownerRate gap first ∧
          nativeSampledPacketFailure (q:=criticalDim n-n) tensor dual basis site phase waves stage
            book origins b idx elected origin partition inside packet ownerRate gap first := by
  intro offer charge price sameInverse sameKernel sameDet tensor metric grade depth order full par
  obtain ⟨entry,positive,serve⟩ := native_sampled_mixed_returns
    atlas windows dual basis stage material C α₀ L₀ rowCost inverseCost value nonneg enough
    quoted B δ hB hd compare carried chart charted covered sameInverse sameKernel sameDet
  refine ⟨entry,positive,?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state entered source std exp ph wv
    site owner H laws bodies r R E₀ U src other later exp₀ d₀ waves phase installed cover
    geometry room layout named w width bumps wide materialWindow Node finite dec number
    center tag Key emb zone field own matched ref clock passed b large big comparisons
    tagged W elected labels selected zero count lossPaid velocity origins box stencil cuts
    idx origin partition inside roomAt wideAt bridge rooms first G₂ pure
  have injective : Function.Injective emb := by
    intro a k eq
    exact congrArg (fun p : Key => p.2) eq
  let valid := fun (a : Key) (f : StrongDual ℝ Model) =>
    ∃ visible : ref a.2 a.2 ∈ (R (tag a.2).val).packet.window,
      let frame := (R (tag a.2).val).packet.actualKernelCoordinates (ref a.2 a.2) visible
      charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
        ((R (tag a.2).val).normal.row (ref a.2 a.2)) frame f).det|
  have tests := registered_actual_restrict emb injective zone (fun _ => true)
    clock field valid passed
  have provider := serve c s small blocks g₁ F regular μ low hμ one state entered source std exp
    ph wv owner H laws bodies r R E₀ U src other later cover geometry room layout named w width
    bumps wide materialWindow number (registeredActualZone emb zone) center tag
    (fun a k => field (emb a) (emb k)) matched tests large big
  refine native_sampled_second_paid (q:=criticalDim n-n) tensor dual basis book stage site phase
    waves packet ownerRate gap quoted tagged origins box stencil W elected selected zero count
    lossPaid velocity rooms first ?_ pure
  refine provider ?_ W elected labels origins box stencil bridge
  intro shift o index seen z hit changeChart a k ha hk
  obtain ⟨belongs,diagonal,estimate⟩ := comparisons shift o index seen a k ha hk
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,belongs⟩,diagonal,estimate⟩

#print axioms native_sampled_chosen_second

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
