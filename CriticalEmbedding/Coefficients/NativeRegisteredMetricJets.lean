import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance

/-!
# The original registered metric residual through the purchased order

The terminal payment, prefix Gram error and raw horizontal measurement
are used at one order, before any part of the installation is restricted
to the initial transfer block. The centers, slope, terminal map and
observation body are the original ones.
-/

noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) measuredFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- Choose the shared leading strength before either history toll is
known. Once the two tolls of this history are read, the same old error,
terminal ratio and final slope pay both orders. -/
theorem registered_metric_common_allowance (first high accuracy : ℝ) (positive : 0 < accuracy) :
    ∃ minimum : ℝ, 1 ≤ minimum ∧ ∀ held : ℝ, minimum ≤ held →
      ∀ lowTail highTail : ℝ, 0 < lowTail → 0 < highTail →
      ∃ budget : ℝ, 0 < budget ∧ ∀ e ≤ budget,
        first/held^2 + lowTail*e ≤ accuracy/4 ∧ high/held^2 + highTail*e ≤ accuracy/4 := by
  obtain ⟨lowFloor,lowOne,low⟩ := terminal_receipt_error_allowance first accuracy positive
  obtain ⟨highFloor,_,upper⟩ := terminal_receipt_error_allowance high accuracy positive
  refine ⟨max lowFloor highFloor,lowOne.trans (le_max_left _ _),?_⟩
  intro held chosen lowTail highTail pl ph
  obtain ⟨l,hl,below⟩ := low held ((le_max_left _ _).trans chosen) lowTail pl
  obtain ⟨u,hu,above⟩ := upper held ((le_max_right _ _).trans chosen) highTail ph
  refine ⟨min l u,lt_min hl hu,?_⟩
  intro e he
  exact ⟨below e (he.trans (min_le_left _ _)),above e (he.trans (min_le_right _ _))⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev measuredRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (measuredRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev measuredWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => measuredWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev measuredChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => measuredChartPull atlas i
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (J : ℕ)
local notation "Prefix" a:arg => fundedPrefixGramError innerData paid physical width α pulseWidth αp (atlas.chart a)
local notation "receipt" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := measuredRawDecode (n:=n) q)
    (atlas := atlas) i J U (fun _ => charge) hist c₀ c₁ held

private theorem measuredMeanBook
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (x : M) (v w : TangentSpace IM x) :
    (H₁).family (n:=n) A x v w -
      (∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData paid physical width α pulseWidth αp j x v w) =
      formalTrigMean ((table).residualGram H₁ A x v w) +
        ∑ i∈(H₁).axes,formalTrigMean ((table).masterGram H₁ A i x v w) := by
  have paidAt := original_elected_terminal_means (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) width pulseWidth doors hn hz x v w
  have transfer :
      (∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData paid physical width α pulseWidth αp j x v w) =
      ∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData columns initial width α pulseWidth αp j x v w := by
    apply Finset.sum_congr rfl
    intro j _
    rw [critical_history_debit «D» h₇ innerData columns u height s width α pulseWidth αp j]
  rw [transfer]
  exact paidAt

variable (centers : «ι» → CriticalEmbedding.E n) (U : «ι» → Set (CriticalEmbedding.E n))
local notation "aligned" src:arg i:arg => alignNativeWindow (src i) (centers i) terminalWidth αt strength (U i)
  (tsupport (atlas.cutoff i))
local notation "work" src:arg rates:arg radii:arg i:arg => workAt i (aligned src i) (rates i) (radii i)

/-- Every jet of the actual tensor through order J is paid on the same
terminal chart, including the extra orders needed by the next block. -/
theorem registered_metric_samples_at_order
    (base : «ι» → Local) (fund : ∀ i,(chartBill i).Entry → ℝ)
    (rad : ∀ i,(chartBill i).Entry → Installation.FiniteInstallationFamily.Scale)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (accuracy : ℝ)
    (slopePos : 0<αt) (unit : αt≤1) (down : (terminalWidth:ℝ)≤pulseWidth)
    (slowRadius : ℝ) (within : (terminalWidth:ℝ)≤slowRadius)
    (tables : RawHorizontalNativeTables atlas g₀ ((H₁).family A) u αt accuracy J slowRadius)
    (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a) (target : ∀ a,U a⊆(atlas.chart a).target)
    (cost : ℝ) (low : cost≤accuracy/4) (early : ∀ a,JetBudget J pulseWidth (U a) (U a) (Prefix a) (cost*αt^2))
    (hist : «ι» → HistoryPrices) (charge budget c₀ c₁ : ℝ)
    (reserved : ∀ a,receipt a (U a) charge (hist a) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤accuracy/4)
    (validWindow : ∀ a,(work base fund rad a).Valid J (tsupport (atlas.cutoff a)) (U a) (fun _ => charge))
    (covered : ∀ a,(hist a).Covers (work base fund rad a)) (lastError : ∀ a,(work base fund rad a).eOld+(work base fund rad a).t+(work base fund rad a).μ≤budget) :
    ∀ a y,y∈atlas.observationSet centers terminalWidth a → ∀ j≤J,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout (atlas.nativeCharts centers terminalWidth a)) y‖≤accuracy := by
  have finalReg : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout := (original_funded_terminal_map_smooth.{_, _, 0} (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (width := width) (pulseWidth := pulseWidth)
    (doors := doors) (terminalWidth := terminalWidth) (atlas := atlas)
    refSmooth refImm regular ranged hsf hds hd hs solved slopePos.le unit U opened seen target (fun _ _ => charge)
    (fun a => (base a).mainPrices) (fun a => (base a).tangentPrices) (fun a => (hist a).columnPositive)).2.2.2.1
  have prefixReg := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  have sep : (table).RowSeparation H₁ :=
    (HistoryCoordinates.innerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
      (fun _ _ => 1) ratios rp rt strength orderₚ B spray (measuredRawDecode (n:=n) q) time hn hz).1
  have timed : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have phases := contMDiff_pi_module_iff.mp solved.2.1
  have book := measuredMeanBook (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    width pulseWidth doors hn hz
  have samples (a : «ι») (y : Model) (hy : y∈atlas.observationSet centers terminalWidth a)
      (j : ℕ) (hj : j≤J) :
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
        (atlas.nativeCharts centers terminalWidth a)) y‖≤accuracy := by
    have mem : centers a+(terminalWidth:ℝ) • y ∈ tsupport (atlas.cutoff a) := by
      change y∈tsupport (nativeOuterCutoff (atlas.cutoff a) (centers a) terminalWidth) at hy
      rwa [nativeOuterCutoff_tsupport] at hy
    let w := work base fund rad a
    have good : w.Valid J (tsupport (atlas.cutoff a)) (U a) (fun _ => charge) := validWindow a
    have read := original_working_window_readings (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (place:=place)
      (width:=width) (pulseWidth:=pulseWidth) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (terminalWidth:=terminalWidth) (atlas:=atlas) (a:=a)
      (window:=aligned base a) (fund:=fund a) (paint:=rad a) refSmooth refImm regular ranged hs solved
      J (U a) (opened a) (target a) (fun _ => charge) (hist a) c₀ c₁ (reserved a) rfl rfl rfl good (covered a)
    obtain ⟨_,_,old,_,offset,jets,mean⟩ := read
    let shift := (w.scale:ℝ)⁻¹ • (Fout-pre) ((pull a) w.center)
    have balance := RegisteredChart.windowBalance table H₁ sep timed innerData paid physical
      width α pulseWidth αp A (fun i => phases i.castSucc) (phases (Fin.last bCount)) book
      g g₀ u place.graph_smooth place.tensor (atlas.chart a) (atlas.smoothChart a) w Fout shift
      finalReg good.openDomain (fun _ hz => target a (good.material hz)) slopePos mean
      prefixReg.1 (fun z _ => congrFun old.symm z) offset
    let S := fun z => (αt^2)⁻¹ • initialSlowDefectCoordinates g₀ ((H₁).family A) u (atlas.chart a) z
    let tail := c₀/strength^2+c₁*(w.eOld+w.t+w.μ)
    have paidTail : tail≤accuracy/4 := allowance _ (lastError a)
    have priceAt := RegisteredChart.priceAtCenter g Fout finalReg (atlas.chart a) (atlas.smoothChart a)
      αt slopePos (centers a) y terminalWidth pulseWidth down (U a) w.domain w.observations
      (opened a) good.openDomain mem good.observed (seen a mem) (target a (seen a mem)) S
      (Prefix a) w.residual J j hj cost tail (accuracy/2)
      (tables.tensor a (centers a) terminalWidth within y mem j hj) (early a) jets balance
    exact priceAt.trans (by linarith only [low,paidTail])
  exact samples

#print axioms registered_metric_common_allowance
#print axioms registered_metric_samples_at_order

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
