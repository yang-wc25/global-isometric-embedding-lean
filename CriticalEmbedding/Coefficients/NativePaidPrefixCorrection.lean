import CriticalEmbedding.Coefficients.NativeOriginalPreterminalPayment
import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance

/-! The native ordinary and pulse history supplies the prefix term,
horizontal table and projection doors in the actual correction entrance.
The normalized pulse-to-terminal width, the cap on the old fitted
shape and the terminal slope are paid before the absolute radius. -/

noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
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
private local instance (priority := 2100) registeredFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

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
private abbrev paidRawDecode :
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
  seed orderₚ radius₁ B spray (paidRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (paidRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "ThEnergy" t:arg => TreadEnergy B energySpray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev paidWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => paidWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
local notation "tableEnergy" => ThEnergy time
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
local notation "invoiceEnergy" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  tableEnergy lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "FoutEnergy" => terminalInstalledMap tableEnergy H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoiceEnergy pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev paidChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => paidChartPull atlas i
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))
local notation "workAtEnergy" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableEnergy (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev paidFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "grade" => paidFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
local notation "receipt" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := paidRawDecode (n:=n) q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held
local notation "receiptEnergy" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAtOfEnergy («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (energySpray := energySpray) (q := paidRawDecode (n:=n) q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

/-- A terminal ratio small enough for the sum of all three late
errors. The factor retained in the old-shape estimate is the one
actually paid by the preterminal chart construction. -/
theorem terminal_ratio_for_paid_prefix (m : ℕ) (goal budget : ℝ) (hg : 0<goal) (hb : 0<budget) :
    ∃ τ∈Ioc (0:ℝ) 1,∀ (t : Fin (m+1) → ℝ), (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ A∈Ioc (0:ℝ) 1,∀ old≤τ^2*goal/((m:ℝ)+2),old+τ+A*totalRatio τ t≤budget := by
  let τ := min 1 (budget/(goal+2))
  have den : 0<goal+2 := by linarith only [hg]
  have pos : 0<τ := lt_min zero_lt_one (div_pos hb den)
  have unit : τ≤1 := min_le_left _ _
  have small : τ*(goal+2)≤budget := (le_div_iff₀ den).mp (min_le_right _ _)
  refine ⟨τ,⟨pos,unit⟩,?_⟩
  intro t ht A hA old hOld
  have square : τ^2≤τ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left unit pos.le
  have denom : 1≤(m:ℝ)+2 := by exact_mod_cast (show 1≤m+2 by omega)
  have divided : τ^2*goal/((m:ℝ)+2)≤τ^2*goal :=
    div_le_self (mul_nonneg (sq_nonneg _) hg.le) denom
  have past := (hOld.trans divided).trans (mul_le_mul_of_nonneg_right square hg.le)
  have ratioPos : 0≤totalRatio τ t := mul_nonneg pos.le (Finset.prod_nonneg fun i _ => (ht i).1.le)
  have ratioSmall : totalRatio τ t≤τ :=
    mul_le_of_le_one_right pos.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))
  have last := (mul_le_of_le_one_left ratioPos hA.2).trans ratioSmall
  linarith only [past,last,small]

/-- Only validity of the actual funded and carried local windows and
their inclusion in the previously purchased history prices remain at
this entrance. The old error and the relative width are taken from the
realized prefix. Each window uses the current source and its last map. -/
def RegisteredFinalEntrance (U : «ι» → Set Model) (τ cap charge : ℝ) (hist : «ι» → HistoryPrices) : Prop :=
  ∀ (centers : «ι» → Model) (start : «ι» → Local)
    (fund : ∀ i,(chartBill i).Entry → ℝ) (rad : ∀ i,(chartBill i).Entry → Installation.FiniteInstallationFamily.Scale),
    let equipped := fun i => {start i with t := τ,eOld := cap}
    let base := fun i => alignNativeWindow (equipped i) (centers i) terminalWidth αt strength
      (U i) (tsupport (atlas.cutoff i))
    let w := fun i => workAt i (base i) (fund i) (rad i)
    (∀ i,(w i).Valid grade (tsupport (atlas.cutoff i)) (U i) (fun _ => charge)) →
    (∀ i,(hist i).Covers (w i)) →
    ∃ narrow : (terminalWidth:ℝ)≤1,
      (∀ i y,y∈atlas.observationSet centers terminalWidth i → ∀ j≤grade,
        ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
          (atlas.nativeCharts centers terminalWidth i)) y‖≤entry) ∧
      BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth narrow blocks.block g Fout ((terminalWidth:ℝ)*αt))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
      CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 ∧
        ‖(start₀).low atlas centers terminalWidth‖<guard

/-- Consume the Gram account of this prefix in the original correction
entry without another tolerance choice or another horizontal map. -/
theorem paid_prefix_registered_entrance (t : Fin (bCount+1) → ℝ) (τ cap budget charge c₀ c₁ : ℝ)
    (base : Installation.FiniteInstallationFamily.Scale) (hbase : (base:ℝ)≤1) (hist : «ι» → HistoryPrices)
    (payment : NativePrefixPayment U innerData paid physical grade t τ (entry/4) A base width pulseWidth terminalWidth)
    (rat : ratios=ord t) (pr : rp=pulseR t) (tr : rt=termR τ t)
    (tables : RawHorizontalNativeTables atlas g₀ ((H₁).family A) u αt entry grade base)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1)
    (reserved : ∀ i,receipt i (U.patch i) charge (hist i) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤entry/4)
    (smallError : cap+τ+αt≤budget) :
    RegisteredFinalEntrance (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
      (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
      (rawSmooth := rawSmooth) (core := core) (copies := copies)
      (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
      U.patch τ cap charge hist := by
  subst ratios
  subst rp
  subst rt
  intro centers start fund rad equipped baseWindow work validWindow covered
  have narrow := payment.terminal_below_base.trans hbase
  refine ⟨narrow,?_⟩
  exact registered_original_correction_entry (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
    (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (atlas := atlas)
    (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
    (centers := centers) (U := U.patch) (base := equipped) (fund := fund) (rad := rad)
    refSmooth refImm regular ranged hsf hds hd hs hn hz solved metricCap geom first slopePos unit
    payment.terminal_below_pulse narrow base payment.terminal_below_base tables
    U.patch_open U.observes U.patch_target (entry/4) le_rfl payment.prefix_gram
    hist charge budget c₀ c₁ reserved allowance validWindow covered (fun _ => smallError)

def RegisteredFinalEntranceOfEnergy (U : «ι» → Set Model) (τ cap charge : ℝ) (hist : «ι» → HistoryPrices) : Prop :=
  ∀ (centers : «ι» → Model) (start : «ι» → Local)
    (fund : ∀ i,(chartBill i).Entry → ℝ) (rad : ∀ i,(chartBill i).Entry → Installation.FiniteInstallationFamily.Scale),
    let equipped := fun i => {start i with t := τ,eOld := cap}
    let base := fun i => alignNativeWindow (equipped i) (centers i) terminalWidth αt strength
      (U i) (tsupport (atlas.cutoff i))
    let w := fun i => workAtEnergy i (base i) (fund i) (rad i)
    (∀ i,(w i).Valid grade (tsupport (atlas.cutoff i)) (U i) (fun _ => charge)) →
    (∀ i,(hist i).Covers (w i)) →
    ∃ narrow : (terminalWidth:ℝ)≤1,
      (∀ i y,y∈atlas.observationSet centers terminalWidth i → ∀ j≤grade,
        ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) FoutEnergy
          (atlas.nativeCharts centers terminalWidth i)) y‖≤entry) ∧
      BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth narrow blocks.block g FoutEnergy ((terminalWidth:ℝ)*αt))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
      CurrentPhysicalEllipticity g FoutEnergy ∧ (start₀).low atlas centers terminalWidth=0 ∧
        ‖(start₀).low atlas centers terminalWidth‖<guard

/-- Consume the Gram account of this prefix in the original correction
entry without another tolerance choice or another horizontal map. -/
theorem paid_prefix_registered_entranceOfEnergy (t : Fin (bCount+1) → ℝ) (τ cap budget charge c₀ c₁ : ℝ)
    (base : Installation.FiniteInstallationFamily.Scale) (hbase : (base:ℝ)≤1) (hist : «ι» → HistoryPrices)
    (payment : NativePrefixPayment U innerData paid physical grade t τ (entry/4) A base width pulseWidth terminalWidth)
    (rat : ratios=ord t) (pr : rp=pulseR t) (tr : rt=termR τ t)
    (tables : RawHorizontalNativeTables atlas g₀ ((H₁).family A) u αt entry grade base)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1)
    (reserved : ∀ i,receiptEnergy i (U.patch i) charge (hist i) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤entry/4)
    (smallError : cap+τ+αt≤budget) :
    RegisteredFinalEntranceOfEnergy (hh := hh) (place := place) (seed := seed) (q := q) (energySpray := energySpray)
      (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
      (rawSmooth := rawSmooth) (core := core) (copies := copies)
      (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
      U.patch τ cap charge hist := by
  subst ratios
  subst rp
  subst rt
  intro centers start fund rad equipped baseWindow work validWindow covered
  have narrow := payment.terminal_below_base.trans hbase
  refine ⟨narrow,?_⟩
  exact registered_original_correction_entryOfEnergy (hh := hh) (place := place) (seed := seed) (q := q) (energySpray := energySpray)
    (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (atlas := atlas)
    (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
    (centers := centers) (U := U.patch) (base := equipped) (fund := fund) (rad := rad)
    refSmooth refImm regular ranged hsf hds hd hs hn hz solved metricCap geom first slopePos unit
    payment.terminal_below_pulse narrow base payment.terminal_below_base tables
    U.patch_open U.observes U.patch_target (entry/4) le_rfl payment.prefix_gram
    hist charge budget c₀ c₁ reserved allowance validWindow covered (fun _ => smallError)

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => paidWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)

/-- The elected ratio and fitted-chart cap determine the actual base
window fields in every patch. The target is the original physical
iteration state, including its current ellipticity and zero low mode. -/
def ElectedPrefixCorrectionAt (held charge upper lower stages columnPrice error : ℝ) (hist : «ι» → HistoryPrices) (τ : ℝ)
    (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n := n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n := n) (run j).F (run (j+1)).F,
      FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p
        upper lower stages columnPrice error ∧ ∃ cap : ℝ,
        (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) grade
          width p (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower columnPrice cap) ∧
        RegisteredFinalEntrance (hh := hh) (place := pl) (seed := seed) (q := q) (spray := spray)
          (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := held)
          (width := width) (pulseWidth := p) (terminalWidth := e) (doors := doors)
          (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := blocks)
          (analytic := analytic) (hα := hα) (guard := guard) (hg := hg) U.patch τ cap charge hist

/-- Buy the event charges first. The held strength fixes the chart
ellipticity and ordinary and pulse prices. Those prices are available
when the history prices are set. Then choose the terminal ratio, the
ordinary ratios, the amplitude and the responding horizontal map. -/
theorem elected_paid_prefix_correction
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),
      ∀ held≥minimum,∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ columnPrice>(0:ℝ),
      ∀ hist : «ι» → HistoryPrices,∃ τ∈Ioc (0:ℝ) 1,
        ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ maxA>(0:ℝ),∃ fee>(0:ℝ),∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          ElectedPrefixCorrectionAt (hh := hh) (seed := seed) (spray := spray) (q := q) (rawSmooth := rawSmooth)
            (core := core) (copies := copies) (blocks := blocks) (analytic := analytic) (hα := hα)
            (guard := guard) (hg := hg) U held charge upper lower stages columnPrice error hist τ t A fee η u pl := by
  classical
  obtain ⟨U⟩ := exists_prefix_chart_collars atlas bCount
  obtain ⟨charge,hcharge,minimum,one,reserve⟩ := original_funded_entry_allowance (atlas := atlas)
    (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
    (seed := seed) (spray := spray) (q := q) (rawSmooth := rawSmooth) (core := core) (copies := copies)
    (weight := weight) (weak := weak) (fields := fields)
    hsf hds hd layer hn hz U.patch U.patch_open U.observes U.patch_target
  refine ⟨U,charge,hcharge,minimum,one,?_⟩
  intro held hheld
  have hheld' : 0<held := zero_lt_one.trans_le (one.trans hheld)
  obtain ⟨upper,hu,lower,hl,stages,hp,columnPrice,hc,early⟩ := original_preterminal_early
    (hh := hh) (seed := seed) (spray := spray) (q := q) U grade
    refSmooth refImm regular ranged hheld' solved prices hn hz
  refine ⟨upper,hu,lower,hl,stages,hp,columnPrice,hc,?_⟩
  intro hist
  obtain ⟨budget,hbud,c₀,c₁,receipts,allow⟩ := reserve held hheld hist
  have he : 0<entry/4 := div_pos (entrySpec).1 (by norm_num)
  obtain ⟨τ,htau,error⟩ := terminal_ratio_for_paid_prefix bCount (entry/4) budget he hbud
  obtain ⟨t,ht,fit,hfit,amax,hmax,fee,hfee,response⟩ := early (entry/4) he τ htau entry (entrySpec).1
  refine ⟨τ,htau,t,ht,fit,hfit,min amax 1,lt_min hmax zero_lt_one,fee,hfee,?_⟩
  intro A hA
  have orig : A∈Ioo 0 amax := ⟨hA.1,hA.2.trans_le (min_le_left _ _)⟩
  have unitA : A∈Ioc (0:ℝ) 1 := ⟨hA.1,hA.2.le.trans (min_le_right _ _)⟩
  obtain ⟨positive,unit,η,hη,u,pl,fitted⟩ := response A orig
  refine ⟨η,hη,u,pl,?_⟩
  intro bound positiveBound
  obtain ⟨base,hbase,small,rawTables,width,p,e,payment,chartPrices,doors⟩ := fitted.2 bound positiveBound
  obtain ⟨old,read⟩ := chartPrices.2
  let cap := min old (τ^2*(entry/4)/((bCount:ℝ)+2))
  refine ⟨base,hbase,small,rawTables,width,p,e,payment,doors,chartPrices,cap,?_,?_⟩
  · intro i
    have eqn : cap=old := min_eq_left (read i).1
    rw [eqn]
    exact (read i).2
  · exact paid_prefix_registered_entrance (hh := hh) (place := pl) (seed := seed) (spray := spray)
      (q := q) (width := width) (pulseWidth := p) (terminalWidth := e) (doors := doors)
      (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := blocks)
      (analytic := analytic) (hα := hα) (guard := guard) (hg := hg) (U := U)
      t τ cap budget charge c₀ c₁ base small hist payment rfl rfl rfl rawTables refSmooth refImm
      regular ranged hsf hds hd hheld' hn hz solved metricCap geom first positive unit receipts allow
      (error t ht A unitA cap (min_le_right _ _))

#print axioms terminal_ratio_for_paid_prefix
#print axioms paid_prefix_registered_entrance
#print axioms elected_paid_prefix_correction
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
