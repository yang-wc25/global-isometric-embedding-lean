import CriticalEmbedding.Feedback.ActualGridShift
import CriticalEmbedding.Feedback.ActualGroupedPrimary
import CriticalEmbedding.Feedback.ActualSlopePrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredJointCharges

variable {L : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "JointSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "JointWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "JointLetter" => (ℕ ⊕ ℕ)

variable {site : JointSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 42000000 in
/-- The changed aggregate and its placed fields are the ones in the
paid shift window. In particular no comparison of the old and new
Grams at the full observing order is required. -/
def ReachedGaussianPartition.RegisteredRenewedFirst [DecidableEq L] {codim : ℕ}
    {Idx F : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q N : ℕ) (scalar : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (total : ℝ) (grade : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) : Prop :=
  let x := blockExponent stage+2*par.β
  let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
  let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let d := Real.sqrt (site.amplitude^x)
  let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p scalar par band i d step
  ∀ T : ReachedGaussianTarget R E₀,
    (∀ i, WeightedJetBound (N+q+5) w (E₀.equation R i).domain (T.chartRead i) total) →
    ∀ fields : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
    (∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i)) →
    (∀ j, E₀.PlacedMaterialGerms R order 1 0
      (T.registeredSignedStage R E₀ order j.val).tensorField (fields j)) →
    let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
      registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (fields j)))
    let W := fun m => T.registeredWeightedStage R E₀ order d m
    ∀ applied : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M,
    (∀ o : L, let ob := site.chart o
      let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms applied).val
      let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
      let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
        (registeredSignedMeanScale (d^2) normal).field)
      let residual := fun z => d^2 • ∑ m : Fin (q+1), ∑ i : ↥E₀.labels,
        (W m.val).registeredOwnerDifference R E₀ order p (q-m.val) scalar par band step i (atoms i) ob z
      EqOn (changed - original + strain) residual ob.target) →
    let U : JointWeight := ⟨originalSiteLatticeWeight atoms applied (fun _ => d^2),sampledPrimaryLabel⟩
    ∀ (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ),
      Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave stage grade rates
        (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc) ∧
      ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave
        stage grade rates cost U V Z (0:Fin 2).castSucc)

#print axioms ReachedGaussianPartition.RegisteredRenewedFirst


set_option maxHeartbeats 86000000 in
/-- Solve the physical balance after choosing the angular representatives.
The placement, first mean, primary and both source bands below have the
same gain and the actual same lattice. No Gram comparison at the full
observation order or previously chosen alternative gains are needed. -/
theorem ReachedGaussianPartition.registered_first_angular_purchase
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (u : E₀.registeredSheetIndex R step → ℝ) (N : ℕ)
    (signal : ℕ → ℝ) (value right mass entry total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    E₀.RegisteredReplacementWindow R order step atoms prim p q C par band
      (site.amplitude^(blockExponent stage/2)) u →
    E₀.RegisteredPaidShiftWindow R order step atoms prim p q C par band u last v
      signal value right mass entry total →
    E₀.RegisteredRenewedFirst (codim:=codim) R dual basis order step atoms p q N C par total grade rates cost →
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    ∀ nextGrid : Family,
    (E₀.RegisteredMaskedGrid R order p C step atoms par band nextGrid F ∨
      (E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid q (column q) ∧
       E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid last (column last)) ∨
      (∃ Live : I₀ → Set M, (∀ j, IsClosed (Live j)) ∧
        (∀ size : ℕ, (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) →
          ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
            (registeredReturnCount n M L size:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))) ∧
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen nextGrid Live q (column q) ∧
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen nextGrid Live last (column last))) →
    let Δ := response prim nextGrid
    let physical := E₀.registeredShiftRead R order step atoms prim nextGrid u
    (((∀ i, registeredWindowCost q v (O i) (physical i) ≤ a*target) ∧
      (∀ i, registeredWindowCost last v (O i) (physical i) ≤ a*(1/2))) ∨
      (q ≤ last ∧ ∀ i, registeredWindowCost last width (O i) (physical i) ≤
        a * (τ^(last+q) * min (1/2) (column q/(1+8*η*column last))))) →
    let installed := site.withMaterialPhases phase wave
    let revised := fun gain : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => gain ⟨i,l⟩)
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (revised gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (h₁^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∀ gain : I₀ → ℝ, (∀ i, gain i ≤ 2) → data (selected gain)) →
    ∃ gain : I₀ → ℝ, (∀ i, 0 < gain i) ∧ (∀ i, gain i ≤ 2) ∧
      (∀ i, |gain i-1| ≤ η/(1-η)) ∧
      (∀ i, gain i*B i = B i - ∑ j, gain j*response frozen nextGrid i j) ∧
      let W := selected gain
      data W ∧
      Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave stage grade rates
        (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
      ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave
        stage grade rates cost W V Z (0:Fin 2).castSucc) := by
  classical
  intro x band v last window shift renew width d a frozen I₀ loc c B Family seed Hⱼ density
    response h₁ η τ O F unitPrice column wide factor target nextGrid columns Δ physical measured
    installed revised selected data lattice
  obtain ⟨_,⟨gain,pos,upper,close,balance,aggregate,fields,support,germs,identity⟩,_⟩ :=
    shift window nextGrid columns measured
  let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) gain
  refine ⟨gain,pos,upper,close,balance,?_⟩
  intro W
  exact ⟨lattice gain upper,renew T aggregate fields support germs (revised gain)
    (fun o => (identity o).1) phase wave⟩

#print axioms ReachedGaussianPartition.registered_first_angular_purchase

end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
