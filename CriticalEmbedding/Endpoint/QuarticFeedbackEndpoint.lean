import CriticalEmbedding.Endpoint.UniformFeedbackEndpoint
import CriticalEmbedding.Convergence.PhysicalQuarticFeedbackOrders

/-!
# Source orders for the three successive mixed weights

The return depth belongs to the physical feedback scheme on each block. The
single installation has to supply the source of the second weight while that
weight still has to supply the third, and the third still has to supply the
fourth. The price is therefore taken at the common order before the first
amplitude is installed. The finite loss table uses the actual three source
orders and supplies the sampling exponent used by the same continuation.
-/

noncomputable section
open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1
open Installation.FiniteStageMetricBudget Installation.TerminalShapeBudget
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket

universe u v w
variable {n aDim : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance qfeFirstNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance qfeFirstSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E k) := inferInstance
private local instance qfeSecondNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance qfeSecondSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E k) := inferInstance

/-- Extra rows above the generic block request of next grade plus three. -/
def quarticAdditionalRows (depth : ℕ) : ℕ := 2+3*depth

theorem quarticAdditionalRows_spec (m depth : ℕ) :
    m+3+quarticAdditionalRows depth = quarticFeedbackOrder m depth := by
  unfold quarticAdditionalRows quarticFeedbackOrder
  omega

/-- Actual common source on the elected blocks. The physical kernel of
the original block and the next output grade have distinct roles. -/
def allQuarticOrders {A : BufferedScalarAtlas «ι» n M} (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (r : ℕ) : ℕ := quarticFeedbackOrder (B.block (r+1)).grade (depth r)

/-- The depth is fixed before any loss is evaluated. The same pair of
exponents pays all three finite price tables and is used for every
return on its own block. -/
theorem exists_full_quartic_sampling_parameters (n : ℕ) («D» : Type w) :
    ∃ depth : ℕ → ℕ,
      (∀ r, 4 < ((depth r+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
        3 ≤ physicalFeedbackGain r*((depth r+1 : ℕ) : ℝ)) ∧
      ∀ (pieces : ℕ → Finset «D») (loss : ℕ → Fin 3 → ℕ → «D» → ℝ),
        ∃ P : (r : ℕ) → PhysicalFeedbackParameters n r, ∀ r i d, d ∈ pieces r →
          loss r i (quarticFeedbackSourceOrder (Convergence.Checks.outputGrade (blockExponent (r+1)))
            (depth r) i) d*((P r).β+(P r).η) ≤ 1/160 := by
  classical
  have buy (r : ℕ) :
      ∃ ell : ℕ, (4 < ((ell+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
        3 ≤ physicalFeedbackGain r*((ell+1 : ℕ) : ℝ)) ∧
        ∀ (I : Finset «D») (loss : Fin 3 → ℕ → «D» → ℝ),
          ∃ P : PhysicalFeedbackParameters n r, ∀ i d, d ∈ I →
            loss i (quarticFeedbackSourceOrder (Convergence.Checks.outputGrade (blockExponent (r+1))) ell i)
              d*(P.β+P.η) ≤ 1/160 := by
    obtain ⟨ell,margin,gain,pay⟩ := exists_quarticFeedback_parameters n r
      (Convergence.Checks.outputGrade (blockExponent (r+1)))
    exact ⟨ell,⟨margin,gain⟩,fun I loss ↦ pay I loss⟩
  choose depth deep select using buy
  refine ⟨depth,deep,?_⟩
  intro pieces loss
  choose P paid using fun r ↦ select r (pieces r) (loss r)
  exact ⟨P,paid⟩

section Waveform
variable [CompactSpace M] [T2Space M]
variable {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves Pulses : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves] [Fintype Pulses]
variable {W : CriticalEmbedding.E n → Type*} [∀ x : CriticalEmbedding.E n, NormedAddCommGroup (W x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ (W x)] [∀ x : CriticalEmbedding.E n, CompleteSpace (W x)]

/-- At each attained site the block observation can be restricted to
the source order of each weight and to the rows of each actual pass. -/
theorem observed_quartic_feedback_passes {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {depth : ℕ → ℕ} (obs : ∀ r, CorrectionSourceObservation A (B.block r) (allQuarticOrders B depth r)) :
    ∀ r (i : Fin 3),
      CorrectionSourceObservation A (B.block r) (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) ∧
      ∀ q : Fin (depth r+1), CorrectionSourceObservation A (B.block r)
        (integerReturnGrade (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) q+1) := by
  intro r i
  constructor
  · intro c s hs a z hz
    exact (obs r c s hs a z hz).lower_grade (quarticFeedbackSourceOrder_le _ _ i)
  · intro q c s hs a z hz
    exact (obs r c s hs a z hz).lower_grade (quarticFeedback_pass_orders _ _ i q).1

/-- Elect all three source orders and both sampling exponents before the
terminal strength, histories, backward ratios and first amplitude. The
performed source, smooth terminal map and priced continuation all refer
to the installation at this common order and its original amplitude. -/
theorem exists_full_quartic_feedback_endpoint_with_slope_jets (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) («D» : Type w) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (projection : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖projection‖*price)*radius < cb/2 ∧
        2*((‖projection‖*price)*radius) < db/2 ∧
      ∃ depth : ℕ → ℕ, (∀ r, 4 < ((depth r+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
        3 ≤ physicalFeedbackGain r*((depth r+1 : ℕ) : ℝ)) ∧
      ∀ (pieces : ℕ → Finset «D») (loss : ℕ → Fin 3 → ℕ → «D» → ℝ),
      ∃ P : (r : ℕ) → PhysicalFeedbackParameters n r,
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
          (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r i d, d ∈ pieces r → loss r i (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) d*
          ((P r).β+(P r).η) ≤ 1/160) ∧
        (∀ r, CorrectionSourceObservation A (B.block r) (allQuarticOrders B depth r)) ∧
        (∀ r (i : Fin 3), CorrectionSourceObservation A (B.block r)
          (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) ∧
          ∀ q : Fin (depth r+1), CorrectionSourceObservation A (B.block r)
            (integerReturnGrade (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) q+1)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request : ℕ → ℝ) (requestPos : ∀ r, 0 < request r),
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W)
            (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackPricedInstallationWithSlopeJets (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B (allQuarticOrders B depth) projection cb db L α
              K fee initial (fun r ↦ (P r).β) positive ρ hρ T base S q m shapeTol gainPrice gainTol := by
  obtain ⟨price,L,α,hprice,hL,hα,serve⟩ :=
    exists_uniform_priced_feedback_endpoint_with_slope_jets (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) (Labels:=Labels) (Reg:=Reg) (Res:=Res) (Mode:=Mode)
      (W:=W) (Ord:=Ord) (Ax:=Ax) (Site:=Site) g auxiliary A hA
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro aDim projection cb db hcb hdb
  obtain ⟨radius,hradius,chord,value,blocks⟩ := serve projection hcb hdb
  obtain ⟨depth,deep,exponents⟩ := exists_full_quartic_sampling_parameters n «D»
  refine ⟨radius,hradius,chord,value,depth,deep,?_⟩
  intro pieces loss
  obtain ⟨P,paid⟩ := exponents pieces loss
  refine ⟨P,?_⟩
  intro K fee
  obtain ⟨B,shape,obs,use⟩ := blocks (fun r ↦ quarticAdditionalRows (depth r)) K fee
  simp only [quarticAdditionalRows_spec] at use
  have observed : ∀ r, CorrectionSourceObservation A (B.block r) (allQuarticOrders B depth r) := by
    intro r
    simpa only [allQuarticOrders,quarticAdditionalRows_spec] using obs r
  refine ⟨B,shape,?_,observed,observed_quartic_feedback_passes observed,?_⟩
  · intro r i d hd
    rw [(shape (r+1)).1]
    exact paid r i d hd
  intro ρ hρ allowed
  obtain ⟨firstCap,hfirst,install⟩ := use ρ hρ allowed
  refine ⟨firstCap,hfirst,?_⟩
  intro request pos
  exact install request (fun r ↦ (P r).β) pos (fun r ↦ (P r).beta_pos.le) (fun r ↦ (P r).fine_width)

/-- Drop the derivative price after following the same material election,
widths and performed terminal stage. -/
theorem UniformFeedbackPricedInstallationWithSlopeJets.withSource
    {g auxiliary : MetricData} {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {projection : V →L[ℝ] E aDim} {cb db L α : ℝ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {T : Labels → TerminalFourierData Reg Res Mode X W}
    {base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X}
    {S : ∀ l, FourPartEntryMaterial (T l) (base l)} {q m : ℕ} {shapeTol gainPrice gainTol : ℝ}
    (held : UniformFeedbackPricedInstallationWithSlopeJets (Donor:=Donor) (Copy:=Copy) (Harm:=Harm)
      (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders projection cb db L α
      K fee initial β positive ρ hρ T base S q m shapeTol gainPrice gainTol) :
    UniformFeedbackPricedInstallationWithSource (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders projection cb db L α
      K fee initial β positive ρ hρ T base S q m shapeTol gainPrice gainTol := by
  obtain ⟨C,hC,gain,quote⟩ := held
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,small,late⟩ := quote hist shapeHist
  refine ⟨δ,hδ,small,?_⟩
  intro pulse other
  obtain ⟨stagePrice,priced,ordinary,τ,hτ,unit,below,t,ratios,hr,book⟩ := late pulse other
  refine ⟨stagePrice,priced,ordinary,τ,hτ,unit,below,t,ratios,hr,?_⟩
  intro p anchorFee strong
  obtain ⟨jetPrice,nonnegative,a₀,ha₀,scales⟩ := book p anchorFee strong
  refine ⟨a₀,ha₀,?_⟩
  intro a ha size r₀ hr₀
  obtain ⟨width,s,hs,own,finalWidth,read⟩ := scales a ha size r₀ hr₀
  refine ⟨width,s,hs,own,finalWidth,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height first recur earlier last
  have result := read hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height first recur earlier last
  exact ⟨result.1,result.2.1⟩

/-- Project the performed source and priced continuation of the same
four-weight installation and the same sampling exponents. -/
theorem exists_full_quartic_feedback_endpoint_with_source (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) («D» : Type w) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (projection : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖projection‖*price)*radius < cb/2 ∧
        2*((‖projection‖*price)*radius) < db/2 ∧
      ∃ depth : ℕ → ℕ, (∀ r, 4 < ((depth r+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
        3 ≤ physicalFeedbackGain r*((depth r+1 : ℕ) : ℝ)) ∧
      ∀ (pieces : ℕ → Finset «D») (loss : ℕ → Fin 3 → ℕ → «D» → ℝ),
      ∃ P : (r : ℕ) → PhysicalFeedbackParameters n r,
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
          (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r i d, d ∈ pieces r → loss r i (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) d*
          ((P r).β+(P r).η) ≤ 1/160) ∧
        (∀ r, CorrectionSourceObservation A (B.block r) (allQuarticOrders B depth r)) ∧
        (∀ r (i : Fin 3), CorrectionSourceObservation A (B.block r)
          (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) ∧
          ∀ q : Fin (depth r+1), CorrectionSourceObservation A (B.block r)
            (integerReturnGrade (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) q+1)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request : ℕ → ℝ) (requestPos : ∀ r, 0 < request r),
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W)
            (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackPricedInstallationWithSource (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B (allQuarticOrders B depth) projection cb db L α
              K fee initial (fun r ↦ (P r).β) positive ρ hρ T base S q m shapeTol gainPrice gainTol := by
  obtain ⟨price,L,α,hprice,hL,hα,serve⟩ :=
    exists_full_quartic_feedback_endpoint_with_slope_jets (Donor:=Donor) (Copy:=Copy) (Harm:=Harm)
      (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses) (Labels:=Labels) (Reg:=Reg) (Res:=Res)
      (Mode:=Mode) (W:=W) (Ord:=Ord) (Ax:=Ax) (Site:=Site) g auxiliary A hA «D»
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro aDim projection cb db hcb hdb
  obtain ⟨radius,hradius,chord,value,depth,deep,chooseSampling⟩ := serve projection hcb hdb
  refine ⟨radius,hradius,chord,value,depth,deep,?_⟩
  intro pieces loss
  obtain ⟨P,blocks⟩ := chooseSampling pieces loss
  refine ⟨P,?_⟩
  intro K fee
  obtain ⟨B,shape,losses,observed,passes,use⟩ := blocks K fee
  refine ⟨B,shape,losses,observed,passes,?_⟩
  intro ρ hρ allowed
  obtain ⟨firstCap,hfirst,install⟩ := use ρ hρ allowed
  refine ⟨firstCap,hfirst,?_⟩
  intro request pos
  obtain ⟨positive,material⟩ := install request pos
  refine ⟨positive,?_⟩
  intro T base S q m shapeTol gainPrice gainTol hshape hgain
  exact UniformFeedbackPricedInstallationWithSlopeJets.withSource
    (material T base S q m shapeTol gainPrice gainTol hshape hgain)

/-- Keep the individual material choices of a performed installation and
use its priced continuation to serve the component-solve interface. -/
theorem UniformFeedbackPricedInstallationWithSource.components
    {g auxiliary : MetricData} {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {projection : V →L[ℝ] E aDim} {cb db L α : ℝ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {T : Labels → TerminalFourierData Reg Res Mode X W}
    {base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X}
    {S : ∀ l, FourPartEntryMaterial (T l) (base l)} {q m : ℕ} {shapeTol gainPrice gainTol : ℝ}
    (held : UniformFeedbackPricedInstallationWithSource (Donor:=Donor) (Copy:=Copy) (Harm:=Harm)
      (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders projection cb db L α
      K fee initial β positive ρ hρ T base S q m shapeTol gainPrice gainTol) :
    UniformFeedbackInstallation (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders projection cb db L α
      K fee initial β positive ρ hρ T base S q m shapeTol gainPrice gainTol := by
  obtain ⟨C,hC,gain,quote⟩ := held
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,small,late⟩ := quote hist shapeHist
  refine ⟨δ,hδ,small,?_⟩
  intro pulse other
  obtain ⟨stagePrice,priced,ordinary,τ,hτ,unit,below,t,ratios,hr,book⟩ := late pulse other
  refine ⟨stagePrice,priced,ordinary,τ,hτ,unit,below,t,ratios,hr,?_⟩
  intro p anchorFee strong
  obtain ⟨a₀,ha₀,scales⟩ := book p anchorFee strong
  refine ⟨a₀,ha₀,?_⟩
  intro a ha size r₀ hr₀
  obtain ⟨width,s,hs,own,finalWidth,read⟩ := scales a ha size r₀ hr₀
  refine ⟨width,s,hs,own,finalWidth,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height first recur earlier last
  have result := read hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height first recur earlier last
  exact ⟨result.1,UniformFeedbackPricedContinuation.components result.2.2⟩

/-- The component-solve endpoint uses the same block family, sampling
exponents, material choices and terminal map as the performed installation. -/
theorem exists_full_quartic_feedback_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) («D» : Type w) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (projection : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖projection‖*price)*radius < cb/2 ∧
        2*((‖projection‖*price)*radius) < db/2 ∧
      ∃ depth : ℕ → ℕ, (∀ r, 4 < ((depth r+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
        3 ≤ physicalFeedbackGain r*((depth r+1 : ℕ) : ℝ)) ∧
      ∀ (pieces : ℕ → Finset «D») (loss : ℕ → Fin 3 → ℕ → «D» → ℝ),
      ∃ P : (r : ℕ) → PhysicalFeedbackParameters n r,
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
          (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r i d, d ∈ pieces r → loss r i (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) d*
          ((P r).β+(P r).η) ≤ 1/160) ∧
        (∀ r, CorrectionSourceObservation A (B.block r) (allQuarticOrders B depth r)) ∧
        (∀ r (i : Fin 3), CorrectionSourceObservation A (B.block r)
          (quarticFeedbackSourceOrder (B.block (r+1)).grade (depth r) i) ∧
          ∀ q : Fin (depth r+1), CorrectionSourceObservation A (B.block r)
            (integerReturnGrade (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) q+1)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request : ℕ → ℝ) (requestPos : ∀ r, 0 < request r),
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W)
            (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackInstallation (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B (allQuarticOrders B depth) projection cb db L α
              K fee initial (fun r ↦ (P r).β) positive ρ hρ T base S q m shapeTol gainPrice gainTol := by
  obtain ⟨price,L,α,hprice,hL,hα,serve⟩ :=
    exists_full_quartic_feedback_endpoint_with_source (Donor:=Donor) (Copy:=Copy) (Harm:=Harm)
      (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses) (Labels:=Labels) (Reg:=Reg) (Res:=Res)
      (Mode:=Mode) (W:=W) (Ord:=Ord) (Ax:=Ax) (Site:=Site) g auxiliary A hA «D»
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro aDim projection cb db hcb hdb
  obtain ⟨radius,hradius,chord,value,depth,deep,chooseSampling⟩ := serve projection hcb hdb
  refine ⟨radius,hradius,chord,value,depth,deep,?_⟩
  intro pieces loss
  obtain ⟨P,blocks⟩ := chooseSampling pieces loss
  refine ⟨P,?_⟩
  intro K fee
  obtain ⟨B,shape,losses,observed,passes,use⟩ := blocks K fee
  refine ⟨B,shape,losses,observed,passes,?_⟩
  intro ρ hρ allowed
  obtain ⟨firstCap,hfirst,install⟩ := use ρ hρ allowed
  refine ⟨firstCap,hfirst,?_⟩
  intro request pos
  obtain ⟨positive,material⟩ := install request pos
  refine ⟨positive,?_⟩
  intro T base S q m shapeTol gainPrice gainTol hshape hgain
  exact UniformFeedbackPricedInstallationWithSource.components
    (material T base S q m shapeTol gainPrice gainTol hshape hgain)

#print axioms exists_full_quartic_feedback_endpoint_with_slope_jets
#print axioms UniformFeedbackPricedInstallationWithSlopeJets.withSource

end Waveform

section Reads

local instance (priority := 2100) feedbackPassChartForm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The rows used by every return of every weight, with the fee of the
source that was actually purchased. In particular the smoothed position
and demand belong to the same operation on the incoming state. -/
def QuarticFeedbackPassRows (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (F : M → V) (μ ρ : ℝ) (r : ℕ) (p : State) : Prop :=
  let width := p.width*p.amplitude^(B.block r).ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let pair := smoothedCorrectionPair (B.block r).grade width G.part G.chart G.cutoff p.position «D»
  let Fbar := installedPosition F pair.1 σ
  ∀ i : Fin 3, ∀ a z, z ∈ A.observationSet c s a → ∀ pass : Fin (depth r+1),
    let grade := integerReturnGrade (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) pass
    let f := nativePosition (Fbar ∘ ((A.chart a).symm : X → M)) (c a) s
    (∀ k : ℕ, 2 ≤ k → k ≤ grade+1 → width^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ 1) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ grade+2 → width^(k-2)*‖iteratedFDeriv ℝ k f z‖ ≤ 1) ∧
    ∀ k ≤ grade+1, width^k*‖iteratedFDeriv ℝ k
      (fun y ↦ chartComparisonDemand p.amplitude (G.chart a) pair.2 y) z‖ ≤
      p.amplitude*exitGainPrice (n := n) (B.block r) (allQuarticOrders B depth r) ρ

theorem quarticFeedbackPassRows_of_source {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {depth : ℕ → ℕ} {c : «ι» → X} {s : Scale} (hs : (s : ℝ) ≤ 1)
    {g : MetricData} {F : M → V} {μ L α ρ : ℝ} {r : ℕ} {p : State}
    (source : PhysicalCorrectionOrderAt A c s B.block g F μ L α ρ r (allQuarticOrders B depth r) p) :
    QuarticFeedbackPassRows A B depth c s hs g F μ ρ r p :=
  PhysicalCorrectionOrderAt.quartic_feedback_rows hs source

/-- The first-block Hessian from the installed waveform is paid at each
pass with its actual incoming width. There is no choice of a new initial
amplitude between the second, third and fourth weights. -/
theorem firstBlockFeedbackHessianAt.pass {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {depth : ℕ → ℕ} {c : «ι» → X} {s : Scale} {F : M → V} {r : ℕ} {p : State}
    (held : FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s F r p)
    (i : Fin 3) (pass : Fin (depth r+1)) (first : r = 0) :
    let grade := integerReturnGrade (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) pass
    let width := p.width*p.amplitude^(B.block r).ε
    ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ grade+1,
      (2 ≤ k → width^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s F j)) z‖ ≤ 1/2) ∧
      width^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart j).symm : X → M)) (c j) s)) z‖ ≤ 1/2 := by
  intro grade width j z hz k hk
  exact held first j z hz k (hk.trans (quarticFeedback_pass_orders _ _ i pass).1)

/-- The weighted source tables are read on the same states that execute the
physical displacements. The final witness is for the recorded four-field
series and its original metric. -/
theorem quarticFeedbackPassRows_of_recorded_series [CompactSpace M] [T2Space M]
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic β : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (series : UniformFeedbackPhysicalSeries A B (allQuarticOrders B depth) g Fstar μ c s hs
      K fee analytic β ρ hρ h hp hsmall L α rowPrice) :
    let σ := (s : ℝ)*μ
    let cap := finiteExitCap A B analytic ρ hρ
    let system := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    ∃ (H : AttainedLocalRun system cap ρ (PhysicalIterationState.first h hp hsmall))
      (fields : ℕ → Fin 4 → QuarticWeight n M),
      (∀ j, let r := stageIndex H.entry j
        QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r (H.state j) ∧
        FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r (H.state j) ∧
        PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) (H.state j) (K r) (fee r) (fields j)) ∧
      (∀ j, (H.state j).move (H.state (j+1)) =
        (QuarticPacketFamily.ofWeights (fields j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
      PrescribedMetricWitness g (fun x ↦ Fstar x + ∑' j, σ •
        (QuarticPacketFamily.ofWeights (fields j)).displacement (Real.sqrt (H.state j).amplitude) x) := by
  intro σ cap system
  obtain ⟨H,fields,paid,moves,witness⟩ := series
  refine ⟨H,fields,?_,moves,witness⟩
  intro j
  obtain ⟨source,_,hessian,prices⟩ := paid j
  exact ⟨quarticFeedbackPassRows_of_source hs source,hessian,prices⟩

end Reads

end CriticalEmbedding.Endpoint
