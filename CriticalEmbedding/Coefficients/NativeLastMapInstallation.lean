import CriticalEmbedding.Coefficients.NativePhysicalChartRates
import CriticalEmbedding.Coefficients.NativeElectedTerminalDisplacement
import CriticalEmbedding.Coefficients.NativePrefixHeightBudget
import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow
import CriticalEmbedding.Coefficients.NativeFundedTerminalMapRegularity

/-! Covariant and coordinate estimates on the actual last map of
the elected terminal invoice. The horizontal map, all prefixes,
and the original metric are fixed throughout this installation. -/

noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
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
private abbrev lastMapRawDecode :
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
  seed orderₚ radius₁ B spray (lastMapRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (lastMapRawDecode (n := n) q) pulse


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

private abbrev lastMapWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => lastMapWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
private abbrev lastMapChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => lastMapChartPull atlas i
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
private abbrev lastMapAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

local notation "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=lastMapRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength
local notation "ReceiptEnergy" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=lastMapRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => lastMapAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
local notation "fundedEnergy" i:arg y:arg start:arg => workAtEnergy i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

local notation "Pheight" => criticalHeightReadout n h₇
local notation "heightSequence" => nativeInstalledHistory (n:=n) innerData paid physical width α pulseWidth αp Fout
local notation "heightSequenceEnergy" => nativeInstalledHistory (n:=n) innerData paid physical width α pulseWidth αp FoutEnergy

section InstalledMetric
/-- The operator norms in the material histories use the prescribed fiber metric.
On Euclidean targets this is the standard tangent metric of the vector space. -/
private local instance (priority := 2100) lastMapRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

/-- The projected height, all consecutive increments and the installed
length refer to the original map entering the metric correction. The
geometric clause specializes the given distance to that of the original
metric, as in the choice of the Whitney height. -/
def OriginalInstalledHeight : Prop :=
  ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
  (∃ I : FiniteInstallationTo g (Pheight ∘ physical) Pheight Fout (cb/2) (db/4),
    I.K=bCount+2 ∧ I.F=heightSequence ∧ I.U=(fun j => heightSequence (j+1)-heightSequence j)) ∧
  (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
   let d₀ := fun x y : M => (riemannianEDist IM x y).toReal
   dist=d₀ → Reference.Draft.heightMargins (Pheight ∘ Fout) d₀ (cb/2) (db/2) ∧ Topology.IsClosedEmbedding Fout)

def OriginalInstalledHeightOfEnergy : Prop :=
  ContMDiff IM 𝓘(ℝ,Target) ∞ FoutEnergy ∧
  (∃ I : FiniteInstallationTo g (Pheight ∘ physical) Pheight FoutEnergy (cb/2) (db/4),
    I.K=bCount+2 ∧ I.F=heightSequenceEnergy ∧ I.U=(fun j => heightSequenceEnergy (j+1)-heightSequenceEnergy j)) ∧
  (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
   let d₀ := fun x y : M => (riemannianEDist IM x y).toReal
   dist=d₀ → Reference.Draft.heightMargins (Pheight ∘ FoutEnergy) d₀ (cb/2) (db/2) ∧ Topology.IsClosedEmbedding FoutEnergy)

end InstalledMetric

local notation "PositionPrice" i:arg init:arg hist:arg bill:arg =>
  ElectedTerminalDisplacementAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=lastMapRawDecode (n:=n) q)
    (atlas:=atlas) i (U.patch i) (fun _ => init) hist bill
local notation "PositionPriceEnergy" i:arg init:arg hist:arg bill:arg =>
  ElectedTerminalDisplacementAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=lastMapRawDecode (n:=n) q)
    (atlas:=atlas) i (U.patch i) (fun _ => init) hist bill

/-- The derivative of the entire terminal displacement in an original
chart is bought on the observed point itself. Shifting the center to
that point allows evaluation at the rescaled origin for every cutoff. -/
theorem funded_chart_terminal_bounds (i : «ι») (y : Model) (hy : y∈tsupport (atlas.cutoff i))
    (start : Local) (hist : HistoryPrices) (lead tail K : ℝ)
    (price : PositionPrice i charge hist K) (receiptCost : Receipt i J (U.patch i) charge hist lead tail)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (validWindow : (funded i y start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge))
    (covered : hist.Covers (funded i y start)) :
    ‖(Fout-pre) ((pull i) y)‖≤(terminalWidth:ℝ)*αt*K ∧
      ‖fderiv ℝ ((Fout-pre) ∘ (pull i)) y‖≤αt*K := by
  let w := funded i y start
  have read := original_working_window_readings (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (a:=i)
    (window:=prepared i y start) (fund:=fun _ => fund) (paint:=fun _ => pulseWidth)
    refSmooth refImm regular ranged hs solve J (U.patch i) (U.patch_open i) (U.patch_target i)
    (fun _ => charge) hist lead tail receiptCost rfl rfl rfl validWindow covered
  have zero : (0:Model)∈w.observations := by
    change y+(terminalWidth:ℝ) • (0:Model)∈tsupport (atlas.cutoff i)
    simpa only [smul_zero,add_zero] using hy
  have center : w.point 0=y := by
    change y+(terminalWidth:ℝ) • (0:Model)=y
    simp
  have rowsAt := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun z => lastLift ((pull i) z)) (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth))
  have atZero := price ratios rp rt strength time lastLift w J (Fout-pre) rowsAt.1 validWindow covered
    read.2.2.2.1 0 zero
  rw [center] at atZero
  exact ⟨atZero.1.trans_eq (mul_assoc _ _ _).symm,atZero.2⟩

theorem funded_chart_terminal_boundsOfEnergy (i : «ι») (y : Model) (hy : y∈tsupport (atlas.cutoff i))
    (start : Local) (hist : HistoryPrices) (lead tail K : ℝ)
    (price : PositionPriceEnergy i charge hist K) (receiptCost : ReceiptEnergy i J (U.patch i) charge hist lead tail)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (validWindow : (fundedEnergy i y start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge))
    (covered : hist.Covers (fundedEnergy i y start)) :
    ‖(FoutEnergy-pre) ((pull i) y)‖≤(terminalWidth:ℝ)*αt*K ∧
      ‖fderiv ℝ ((FoutEnergy-pre) ∘ (pull i)) y‖≤αt*K := by
  let w := fundedEnergy i y start
  have read := original_working_window_readingsOfEnergy (hh:=hh) (place:=place) (seed:=seed) (q:=q) (energySpray:=energySpray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (a:=i)
    (window:=prepared i y start) (fund:=fun _ => fund) (paint:=fun _ => pulseWidth)
    refSmooth refImm regular ranged hs solve J (U.patch i) (U.patch_open i) (U.patch_target i)
    (fun _ => charge) hist lead tail receiptCost rfl rfl rfl validWindow covered
  have zero : (0:Model)∈w.observations := by
    change y+(terminalWidth:ℝ) • (0:Model)∈tsupport (atlas.cutoff i)
    simpa only [smul_zero,add_zero] using hy
  have center : w.point 0=y := by
    change y+(terminalWidth:ℝ) • (0:Model)=y
    simp
  have rowsAt := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData tableEnergy (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun z => lastLift ((pull i) z)) (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth))
  have atZero := price ratios rp rt strength time lastLift w J (FoutEnergy-pre) rowsAt.1 validWindow covered
    read.2.2.2.1 0 zero
  rw [center] at atZero
  exact ⟨atZero.1.trans_eq (mul_assoc _ _ _).symm,atZero.2⟩

local notation "Ksup" i:arg => tsupport (atlas.cutoff i)

/-- Use exactly the purchased cutoff windows for the derivative. The
same finite schedule enters the native height account in the original
critical-dimensional target. -/
theorem funded_last_map_height (t : Fin (bCount+1) → ℝ) (base : Installation.FiniteInstallationFamily.Scale)
    (Kpre Kterm lower lead tail : ℝ) (hist : «ι» → HistoryPrices)
    (hp : 0≤Kpre) (ht : 0≤Kterm) (hl : 0<lower) (hA : 0<A)
    (hbase : (base:ℝ)≤1) (short : (terminalWidth:ℝ)≤base) (μpos : 0≤αt) (unit : αt≤1) (small : αt≤A)
    (rat : ratios=fun i => prefixRatio t i.castSucc) (pr : rp=prefixRatio t (Fin.last bCount))
    (paidD : ((bCount+2:ℕ):ℝ)*(2*((2/lower)*((Kpre+Kterm)*A)))≤cb/2)
    (paidV : ((bCount+2:ℕ):ℝ)*(2*((Kpre+Kterm)*A))≤db/4)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (half : ∀ x v,|originalResidual g physical x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U.patch i → ∀ v : Model,lower*‖v‖≤‖fderiv ℝ (physical ∘ (pull i)) z v‖)
    (prefixCost : PrefixC1Displacement U innerData paid physical t A base width pulseWidth Kpre)
    (prices : ∀ i,PositionPrice i charge (hist i) Kterm)
    (receiptCost : ∀ i,Receipt i J (U.patch i) charge (hist i) lead tail)
    (windows : ∀ i (y : Model),∃ start : Local,
      (funded i y start).Valid J (Ksup i) (U.patch i) (fun _ => charge) ∧ (hist i).Covers (funded i y start)) :
    OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) := by
  have matchRates (j : ℕ) :
      historyMap (n:=n) innerData paid physical width α pulseWidth αp j =
      historyMap (n:=n) innerData paid physical width (fun i => A*prefixRatio t i.castSucc)
        pulseWidth (A*prefixRatio t (Fin.last bCount)) j :=
    congrArg₂ (fun (o : Fin bCount → ℝ) (p : ℝ) =>
      historyMap (n:=n) innerData paid physical width (fun i => A*o i) pulseWidth (A*p) j) rat pr
  classical
  choose start good using windows
  have atPoint (i : «ι») (y : Model) (hy : y∈Ksup i) :=
    funded_chart_terminal_bounds (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J) (charge:=charge)
      (fund:=fund) (cap:=cap) (τ:=τ) i y hy (start i y) (hist i) lead tail Kterm
      (prices i) (receiptCost i) refSmooth refImm regular ranged hs solve (good i y).1 (good i y).2
  have smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout := (original_funded_terminal_map_smooth.{_, _, 0} (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    refSmooth refImm regular ranged hsf hds hd hs solve μpos unit U.patch U.patch_open U.observes U.patch_target
    (fun _ _ => charge) (fun i => (start i 0).mainPrices) (fun i => (start i 0).tangentPrices)
    (fun i => (hist i).columnPositive)).2.2.2.1
  have prefixReg := original_prefix_smooth_immersions (hh:=hh) (place:=place) width pulseWidth doors
    refSmooth refImm regular ranged hs solve
  have pos (x : M) : ‖(Fout-pre) x‖≤(terminalWidth:ℝ)*αt*Kterm := by
    obtain ⟨i,y,hy,rfl⟩ := buffered_cutoff_cover atlas x
    exact (atPoint i y hy).1
  obtain ⟨ins,len,maps,diff⟩ := install_projected_history g Pheight (criticalHeightReadout_norm_le n h₇)
    innerData paid physical Fout width α pulseWidth αp base terminalWidth αt A Kpre Kterm lower cb db
    hA hl hp ht hbase short μpos small atlas.chart (fun i => Ksup i) atlas.smoothChart
    (fun i => (U.observes i).trans (U.patch_target i)) (buffered_cutoff_cover atlas) half
    (fun i y hy => floor i y (U.observes i hy)) ⟨paidD,paidV⟩
    (fun j hj => (prefixReg j hj).1) (fun j _ => by rw [matchRates j]; exact (prefixCost j).1)
    (fun j _ i y hy => by rw [matchRates j]; exact (prefixCost j).2 i y (U.observes i hy)) smooth pos (fun i y hy => (atPoint i y hy).2)
  refine ⟨smooth,⟨ins,len,maps,diff⟩,fun hd => ?_⟩
  refine installed_projected_height g Pheight (Pheight ∘ physical) Fout cb db ins smooth ?_
  exact Eq.mp (congrArg (fun d₁ : M → M → ℝ =>
    Reference.Draft.heightMargins (Pheight ∘ physical) d₁ cb db) hd) place.height_margin

theorem funded_last_map_heightOfEnergy (t : Fin (bCount+1) → ℝ) (base : Installation.FiniteInstallationFamily.Scale)
    (Kpre Kterm lower lead tail : ℝ) (hist : «ι» → HistoryPrices)
    (hp : 0≤Kpre) (ht : 0≤Kterm) (hl : 0<lower) (hA : 0<A)
    (hbase : (base:ℝ)≤1) (short : (terminalWidth:ℝ)≤base) (μpos : 0≤αt) (unit : αt≤1) (small : αt≤A)
    (rat : ratios=fun i => prefixRatio t i.castSucc) (pr : rp=prefixRatio t (Fin.last bCount))
    (paidD : ((bCount+2:ℕ):ℝ)*(2*((2/lower)*((Kpre+Kterm)*A)))≤cb/2)
    (paidV : ((bCount+2:ℕ):ℝ)*(2*((Kpre+Kterm)*A))≤db/4)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (half : ∀ x v,|originalResidual g physical x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U.patch i → ∀ v : Model,lower*‖v‖≤‖fderiv ℝ (physical ∘ (pull i)) z v‖)
    (prefixCost : PrefixC1Displacement U innerData paid physical t A base width pulseWidth Kpre)
    (prices : ∀ i,PositionPriceEnergy i charge (hist i) Kterm)
    (receiptCost : ∀ i,ReceiptEnergy i J (U.patch i) charge (hist i) lead tail)
    (windows : ∀ i (y : Model),∃ start : Local,
      (fundedEnergy i y start).Valid J (Ksup i) (U.patch i) (fun _ => charge) ∧ (hist i).Covers (fundedEnergy i y start)) :
    OriginalInstalledHeightOfEnergy (hh:=hh) (place:=place) (seed:=seed) (q:=q) (energySpray:=energySpray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) := by
  have matchRates (j : ℕ) :
      historyMap (n:=n) innerData paid physical width α pulseWidth αp j =
      historyMap (n:=n) innerData paid physical width (fun i => A*prefixRatio t i.castSucc)
        pulseWidth (A*prefixRatio t (Fin.last bCount)) j :=
    congrArg₂ (fun (o : Fin bCount → ℝ) (p : ℝ) =>
      historyMap (n:=n) innerData paid physical width (fun i => A*o i) pulseWidth (A*p) j) rat pr
  classical
  choose start good using windows
  have atPoint (i : «ι») (y : Model) (hy : y∈Ksup i) :=
    funded_chart_terminal_boundsOfEnergy (hh:=hh) (place:=place) (seed:=seed) (q:=q) (energySpray:=energySpray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J) (charge:=charge)
      (fund:=fund) (cap:=cap) (τ:=τ) i y hy (start i y) (hist i) lead tail Kterm
      (prices i) (receiptCost i) refSmooth refImm regular ranged hs solve (good i y).1 (good i y).2
  have smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ FoutEnergy := (original_funded_terminal_map_smoothOfEnergy.{_, _, 0} (hh:=hh) (place:=place) (seed:=seed) (q:=q) (energySpray:=energySpray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    refSmooth refImm regular ranged hsf hds hd hs solve μpos unit U.patch U.patch_open U.observes U.patch_target
    (fun _ _ => charge) (fun i => (start i 0).mainPrices) (fun i => (start i 0).tangentPrices)
    (fun i => (hist i).columnPositive)).2.2.2.1
  have prefixReg := original_prefix_smooth_immersions (hh:=hh) (place:=place) width pulseWidth doors
    refSmooth refImm regular ranged hs solve
  have pos (x : M) : ‖(FoutEnergy-pre) x‖≤(terminalWidth:ℝ)*αt*Kterm := by
    obtain ⟨i,y,hy,rfl⟩ := buffered_cutoff_cover atlas x
    exact (atPoint i y hy).1
  obtain ⟨ins,len,maps,diff⟩ := install_projected_history g Pheight (criticalHeightReadout_norm_le n h₇)
    innerData paid physical FoutEnergy width α pulseWidth αp base terminalWidth αt A Kpre Kterm lower cb db
    hA hl hp ht hbase short μpos small atlas.chart (fun i => Ksup i) atlas.smoothChart
    (fun i => (U.observes i).trans (U.patch_target i)) (buffered_cutoff_cover atlas) half
    (fun i y hy => floor i y (U.observes i hy)) ⟨paidD,paidV⟩
    (fun j hj => (prefixReg j hj).1) (fun j _ => by rw [matchRates j]; exact (prefixCost j).1)
    (fun j _ i y hy => by rw [matchRates j]; exact (prefixCost j).2 i y (U.observes i hy)) smooth pos (fun i y hy => (atPoint i y hy).2)
  refine ⟨smooth,⟨ins,len,maps,diff⟩,fun hd => ?_⟩
  refine installed_projected_height g Pheight (Pheight ∘ physical) FoutEnergy cb db ins smooth ?_
  exact Eq.mp (congrArg (fun d₁ : M → M → ℝ =>
    Reference.Draft.heightMargins (Pheight ∘ physical) d₁ cb db) hd) place.height_margin

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
