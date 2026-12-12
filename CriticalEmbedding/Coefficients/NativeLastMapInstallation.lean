import CriticalEmbedding.Coefficients.NativeCarriedHarmonicElection
import CriticalEmbedding.Coefficients.NativeHarmonicIndexTransport
import CriticalEmbedding.Coefficients.NativeFundedCovectorPrices
import CriticalEmbedding.Coefficients.NativeFundedPrefixElection
import CriticalEmbedding.Coefficients.NativeFundedReferenceGrade
import CriticalEmbedding.Coefficients.NativeComponentReferenceWindow
import CriticalEmbedding.Coefficients.NativePolarSeedElection
import CriticalEmbedding.Coefficients.NativeElectedWindowCoordinates
import CriticalEmbedding.Endpoint.FundedPairInvoices
import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail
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

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => lastMapAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

local notation "Pheight" => criticalHeightReadout n h₇
local notation "heightSequence" => nativeInstalledHistory (n:=n) innerData paid physical width α pulseWidth αp Fout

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

end InstalledMetric

local notation "PositionPrice" i:arg init:arg hist:arg bill:arg =>
  ElectedTerminalDisplacementAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=lastMapRawDecode (n:=n) q)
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

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance chart0_relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance chart0_sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance chart0_compactAngle : CompactSpace Real.Angle := by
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
private local instance chart0_oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance chart0_oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance chart0_oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

section
open Installation.PolarGap Installation.FiniteInstallationFamily Installation.NativeAccelerationJets
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
local notation "Target" => CriticalEmbedding.E (criticalDim n)

-- The width recursion needs only the nesting inequalities.
private theorem bufferedPreviousWidth {m : ℕ}
    (base₀ : Installation.FiniteInstallationFamily.Scale)
    (r₀ : Fin m → Installation.FiniteInstallationFamily.Scale)
    (nest : ∀ i, (r₀ i : ℝ) ≤ previousWidth base₀ r₀ i.val)
    (j : ℕ) (hj : j ≤ m) : (previousWidth base₀ r₀ j : ℝ) ≤ base₀ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let i : Fin m := ⟨j,hj⟩
    rw [show j+1=i.val+1 from rfl,previousWidth_succ]
    exact (nest i).trans (ih (Nat.le_of_lt i.isLt))

-- Transport a slot bill without rewriting under the concrete chart reader.
private theorem bufferedReadAtMark {X Z : Type*} {a b : X}
    (slotAt : X → Z) (same : a = b) {P Q : Z → Prop}
    (slotEquiv : ∀ z, P z ↔ Q z) (bound : P (slotAt a)) : Q (slotAt b) :=
  (slotEquiv (slotAt b)).mp ((congrArg (fun x => P (slotAt x)) same).mp bound)

private theorem bufferedCutBounds {b₀ pulse₀ term₀ slotMax feeMax covMax : ℝ}
    (small : b₀ ≤ min slotMax (min feeMax covMax)) (slotOne : slotMax ≤ 1)
    (pulseBase : pulse₀ ≤ b₀) (termPulse : term₀ ≤ pulse₀) :
    (b₀ ≤ slotMax ∧ b₀ ≤ feeMax ∧ b₀ ≤ covMax) ∧ pulse₀ ≤ 1 ∧ term₀ ≤ 1 := by
  have hs : b₀ ≤ slotMax := small.trans (min_le_left _ _)
  have hv : b₀ ≤ min feeMax covMax := small.trans (min_le_right _ _)
  have hp : pulse₀ ≤ 1 := pulseBase.trans (hs.trans slotOne)
  exact ⟨⟨hs,hv.trans (min_le_left _ _),hv.trans (min_le_right _ _)⟩,hp,termPulse.trans hp⟩

private theorem bufferedPrefixTransfer {m k : ℕ} (U : PrefixChartCollars atlas m)
    (recipe₀ : Recipe M m k) (bank₀ bank₁ : InitialColumns M (criticalDim n) m k)
    (init₀ init₁ : M → Target) (hb : bank₀ = bank₁) (hg : init₀ = init₁)
    {J : ℕ} {t : Fin (m+1) → ℝ} {τ target A : ℝ}
    {base : Installation.FiniteInstallationFamily.Scale}
    {width : Fin m → Installation.FiniteInstallationFamily.Scale}
    {p e : Installation.FiniteInstallationFamily.Scale} {upper lower stages price err : ℝ}
    (hp : NativePrefixPayment U recipe₀ bank₁ init₁ J t τ target A base width p e)
    (hf : FixedPrefixChartPrices U recipe₀ bank₁ init₁ J t τ target A base width p upper lower stages price err) :
    NativePrefixPayment U recipe₀ bank₀ init₀ J t τ target A base width p e ∧
    FixedPrefixChartPrices U recipe₀ bank₀ init₀ J t τ target A base width p upper lower stages price err := by
  cases hb
  cases hg
  exact ⟨hp,hf⟩

end

#print axioms bufferedPreviousWidth
#print axioms bufferedReadAtMark
#print axioms bufferedCutBounds
#print axioms bufferedPrefixTransfer

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

set_option quotPrecheck false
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
private local instance chart1_relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance chart1_sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance chart1_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) installedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

section
open Installation.PolarGap

private theorem installedCapSplit {a b c d y : ℝ} (hb : b ≤ 1)
    (h : y ∈ Ioo (0 : ℝ) (min (min (min a b) c) d)) :
    y ∈ Ioo (0 : ℝ) a ∧ y < b ∧ y ∈ Ioo (0 : ℝ) c ∧ y ∈ Ioc (0 : ℝ) 1 := by
  have first : y < min (min a b) c := h.2.trans_le (min_le_left _ _)
  have pair : y < min a b := first.trans_le (min_le_left _ _)
  have yb : y < b := pair.trans_le (min_le_right _ _)
  exact ⟨⟨h.1,pair.trans_le (min_le_left _ _)⟩,yb,
    ⟨h.1,first.trans_le (min_le_right _ _)⟩,h.1,yb.le.trans hb⟩

private theorem installedScaleBound {m : ℕ} {A τ : ℝ} {t : Fin (m+1) → ℝ}
    (hA : 0 < A) (ht : τ ∈ Ioc (0:ℝ) 1) (ratios : ∀ i, t i ∈ Ioc (0:ℝ) 1) :
    A * totalRatio τ t ≤ A := by
  unfold totalRatio
  exact mul_le_of_le_one_right hA.le
    ((mul_le_of_le_one_right ht.1.le
      (Finset.prod_le_one₀ (fun i _ => (ratios i).1.le) (fun i _ => (ratios i).2))).trans ht.2)

private theorem installedResponseAmplitude (count : ℕ) (a K cb db : ℝ) (ha : 0<a)
    (nn : 0≤K) (hc : 0<cb) (hd : 0<db) :
    ∃ embeddingRadius>0, embeddingRadius≤1 ∧ ∀ A : ℝ, 0<A → A<embeddingRadius →
      (count:ℝ)*(2*((2/a)*(K*A)))≤cb/2 ∧ (count:ℝ)*(2*(K*A))≤db/4 := by
  let horizontalCost := (count:ℝ)*(2*((2/a)*K))
  let V := (count:ℝ)*(2*K)
  have d : 0≤horizontalCost := by dsimp only [horizontalCost]; positivity
  have v : 0≤V := by dsimp only [V]; positivity
  have denD : 0<1+horizontalCost := by linarith
  have denV : 0<1+V := by linarith
  let embeddingRadius := min 1 (min ((cb/2)/(1+horizontalCost)) ((db/4)/(1+V)))
  refine ⟨embeddingRadius,lt_min zero_lt_one (lt_min (div_pos (half_pos hc) denD) (div_pos (by linarith) denV)),
    min_le_left _ _,?_⟩
  intro A hp small
  have inner := small.trans_le (min_le_right _ _)
  have dpaid := (lt_div_iff₀ denD).mp (inner.trans_le (min_le_left _ _))
  have vpaid := (lt_div_iff₀ denV).mp (inner.trans_le (min_le_right _ _))
  dsimp only [horizontalCost] at dpaid
  dsimp only [V] at vpaid
  constructor <;> nlinarith only [dpaid,vpaid,hp]

private theorem installedPrefixRates {Charts : Type*} {Rates : Type*}
    (R : Charts → Rates → ℝ → ℝ → Prop)
    {r₀ r₁ : Rates} {p₀ p₁ ceiling : ℝ}
    (ratesEq : r₀ = r₁) (pulseEq : p₀ = p₁)
    (charts : ∃ old : ℝ, ∀ i, old ≤ ceiling ∧ R i r₀ p₀ old) :
    ∃ cap : ℝ, cap ≤ ceiling ∧ (∀ i, R i r₀ p₀ cap) ∧ (∀ i, R i r₁ p₁ cap) := by
  obtain ⟨old,h⟩ := charts
  have atCap (i : Charts) : R i r₀ p₀ (min old ceiling) := by
    rw [min_eq_left (h i).1]
    exact (h i).2
  refine ⟨min old ceiling,min_le_right _ _,atCap,?_⟩
  rw [← ratesEq,← pulseEq]
  exact atCap

private theorem installedTerminalRates {a₀ a₁ r₀ r₁ bound column : ℝ}
    (ampEq : a₀ = a₁) (ratioEq : r₀ = r₁)
    (narrow : r₀ ≤ bound) (unit : a₀ ≤ 1) (short : r₀ ≤ 1) (quarter : r₀*column ≤ 1/4) :
    r₁ ≤ bound ∧ a₁ ≤ 1 ∧ r₁ ≤ 1 ∧ r₁*column ≤ 1/4 := by
  rw [← ratioEq,← ampEq]
  exact ⟨narrow,unit,short,quarter⟩


-- Purchase the common history before choosing a ratio or amplitude.
-- The two additional estimates must use that same history.
private theorem installedPaidPrices {H : Type*} {F : Type*}
    {Early : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    {Windows : ℝ → ℝ → ℝ → ℝ → ℝ → H → F → Prop}
    {Move Jets : H → ℝ → Prop}
    {Result : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → H → F → ℝ → Prop}
    (start : ∃ initialPrice≥(2:ℝ), ∃ upper>(0:ℝ), ∃ lower>(0:ℝ), ∃ stages>(0:ℝ),
      ∃ column>(0:ℝ), ∃ pre>(0:ℝ), Early initialPrice upper lower stages column pre)
    (book : ∀ upper lower stages column : ℝ, 0<lower → 0≤stages → 0≤column →
      ∃ fund>(0:ℝ), ∃ hist fees, Windows upper lower stages column fund hist fees)
    (motion : ∀ hist, ∃ cost≥(0:ℝ), Move hist cost)
    (position : ∀ hist, ∃ bill≥(0:ℝ), Jets hist bill)
    (finish : ∀ initialPrice upper lower stages column pre, 0<lower → 0<stages → 0<column →
      0<pre → Early initialPrice upper lower stages column pre →
      ∀ fund hist fees, 0<fund → Windows upper lower stages column fund hist fees →
      ∀ cost, 0≤cost → Move hist cost → ∀ bill, 0≤bill → Jets hist bill →
      Result initialPrice upper lower stages column fund hist fees bill) :
    ∃ initialPrice≥(2:ℝ), ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist fees, ∃ bill≥(0:ℝ),
      Result initialPrice upper lower stages column fund hist fees bill := by
  obtain ⟨price,hprice,upper,_,lower,low,stages,hs,column,hc,pre,hpre,early⟩ := start
  obtain ⟨fund,hf,hist,fees,windows⟩ := book upper lower stages column low hs.le hc.le
  obtain ⟨cost,hcost,move⟩ := motion hist
  obtain ⟨bill,hbill,jets⟩ := position hist
  exact ⟨price,hprice,upper,lower,low,stages,hs,column,hc,fund,hf,hist,fees,bill,hbill,
    finish price upper lower stages column pre low hs hc hpre early fund hist fees hf windows
      cost hcost move bill hbill jets⟩

-- The initial price can be retained or forgotten after selecting the same
-- collar, charge and threshold for the incoming request.
private theorem projectInstalledSeed {X : Type*}
    {P : X → ℝ → ℝ → ℝ → Prop} {R : X → ℝ → ℝ → Prop}
    (source : ∃ U : X, ∃ charge>(0:ℝ), ∃ minimum≥(1:ℝ), ∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ), P U charge held initialPrice)
    (project : ∀ U charge held price, 2≤price → P U charge held price → R U charge held) :
    ∃ U : X, ∃ charge>(0:ℝ), ∃ minimum≥(1:ℝ), ∀ held≥minimum, R U charge held := by
  obtain ⟨U,charge,hcharge,minimum,hmin,buy⟩ := source
  refine ⟨U,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨price,hprice,choice⟩ := buy held large
  exact project U charge held price hprice choice

-- Keep the full sequence of prices and both arbitrary caps, changing
-- only the receipt attached to the graph returned for each amplitude.
private theorem projectInstalledPrices {I : Type*} {V : Type*} {H : Type*} {F : Type*}
    {Graph : ℝ → (I → ℝ) → ℝ → ℝ → ℝ → V → Prop}
    {P R : ∀ (upper lower stages column fund : ℝ) (_ : H) (_ : F) (bill τ : ℝ)
      (t : I → ℝ) (A fee η : ℝ) (u : V), Graph τ t A fee η u → Prop}
    (source : ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist : H, ∃ fees : F, ∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ), ∀ amplitudeCap>(0:ℝ), ∃ τ∈Ioc (0:ℝ) 1, τ≤ratioCap ∧
      ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), maxA≤amplitudeCap ∧ ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4), ∃ (u : V) (pl : Graph τ t A fee η u),
        P upper lower stages column fund hist fees bill τ t A fee η u pl)
    (project : ∀ upper lower stages column fund hist fees bill τ t A fee η u pl,
      P upper lower stages column fund hist fees bill τ t A fee η u pl →
      R upper lower stages column fund hist fees bill τ t A fee η u pl) :
    ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist : H, ∃ fees : F, ∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ), ∀ amplitudeCap>(0:ℝ), ∃ τ∈Ioc (0:ℝ) 1, τ≤ratioCap ∧
      ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), maxA≤amplitudeCap ∧ ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4), ∃ (u : V) (pl : Graph τ t A fee η u),
        R upper lower stages column fund hist fees bill τ t A fee η u pl := by
  obtain ⟨upper,lower,low,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,pick⟩ := source
  refine ⟨upper,lower,low,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,hcap,t,ht,maximum,hmax,within,fee,hfee,move⟩ := pick ratioCap hr amplitudeCap ha
  refine ⟨τ,hτ,hcap,t,ht,maximum,hmax,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,actual⟩ := move A hA
  exact ⟨η,hη,u,pl,project upper lower stages column fund hist fees bill τ t A fee η u pl actual⟩

-- The first table only needs the response at unit caps. Its threshold,
-- graph and widths are those of the full component purchase.
private theorem selectInstalledTable {X : Type*} {I : Type*} {V : Type*} {H : Type*} {F : Type*}
    {Graph : ℝ → ℝ → (I → ℝ) → ℝ → ℝ → ℝ → V → Prop}
    {P : ∀ (_ : X) (charge held upper lower stages column fund : ℝ) (_ : H) (_ : F)
      (bill τ : ℝ) (t : I → ℝ) (A fee η : ℝ) (u : V), Graph held τ t A fee η u → Prop}
    {R : ∀ (_ : X) (held τ : ℝ) (t : I → ℝ) (A fee η : ℝ) (u : V),
      Graph held τ t A fee η u → Prop}
    (source : ∃ U : X, ∃ charge>(0:ℝ), ∃ minimum≥(1:ℝ), ∀ held≥minimum,
      ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist : H, ∃ fees : F, ∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ), ∀ amplitudeCap>(0:ℝ), ∃ τ∈Ioc (0:ℝ) 1, τ≤ratioCap ∧
      ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), maxA≤amplitudeCap ∧ ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4), ∃ (u : V) (pl : Graph held τ t A fee η u),
        P U charge held upper lower stages column fund hist fees bill τ t A fee η u pl)
    (project : ∀ U charge held upper lower stages column fund hist fees bill τ t A fee η u pl,
      P U charge held upper lower stages column fund hist fees bill τ t A fee η u pl →
      R U held τ t A fee η u pl) :
    ∃ U : X, ∃ minimum≥(1:ℝ), ∀ held≥minimum,
      ∃ τ∈Ioc (0:ℝ) 1, ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA, ∃ η∈Ioc (0:ℝ) (1/4),
      ∃ (u : V) (pl : Graph held τ t A fee η u), R U held τ t A fee η u pl := by
  obtain ⟨U,charge,_,minimum,unit,choosePrices⟩ := source
  refine ⟨U,minimum,unit,?_⟩
  intro held lower
  obtain ⟨upper,lo,_,stages,_,column,_,fund,_,hist,fees,bill,_,chooseRates⟩ := choosePrices held lower
  obtain ⟨τ,hτ,_,t,ht,amax,hmax,_,fee,hfee,buy⟩ := chooseRates 1 zero_lt_one 1 zero_lt_one
  refine ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,actual⟩ := buy A hA
  exact ⟨η,hη,u,pl,project U charge held upper lo stages column fund hist fees bill τ t A fee η u pl actual⟩

private abbrev InstalledWidth := Installation.FiniteInstallationFamily.Scale

-- The graph determines the doors from the ordinary and pulse widths.
-- No projection below may change them or the paid terminal width.
private theorem projectInstalledRun {m : ℕ}
    {Table : InstalledWidth → Prop}
    {Pay : InstalledWidth → (Fin m → InstalledWidth) → InstalledWidth → InstalledWidth → Prop}
    {Doors : (Fin m → InstalledWidth) → InstalledWidth → Prop}
    {P R : ∀ (_ : InstalledWidth) (width : Fin m → InstalledWidth) (p e : InstalledWidth),
      Doors width p → Prop}
    (source : ∀ bound>(0:ℝ), ∃ base : InstalledWidth, (base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      Table base ∧ ∃ (width : Fin m → InstalledWidth) (p e : InstalledWidth),
      Pay base width p e ∧ ∃ doors : Doors width p, P base width p e doors)
    (project : ∀ base width p e doors, P base width p e doors → R base width p e doors) :
    ∀ bound>(0:ℝ), ∃ base : InstalledWidth, (base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      Table base ∧ ∃ (width : Fin m → InstalledWidth) (p e : InstalledWidth),
      Pay base width p e ∧ ∃ doors : Doors width p, R base width p e doors := by
  intro bound positive
  obtain ⟨base,hbase,unit,table,width,p,e,pay,doors,rows⟩ := source bound positive
  exact ⟨base,hbase,unit,table,width,p,e,pay,doors,project base width p e doors rows⟩

-- Project the history on the selected graph while preserving every earlier choice.
private theorem projectInstalledHistories {X : Type*} {I : Type*} {V : Type*}
    {Graph : ℝ → ℝ → (I → ℝ) → ℝ → ℝ → ℝ → V → Sort _}
    {P R : ∀ (_ : X) (held τ : ℝ) (t : I → ℝ) (A fee η : ℝ) (u : V),
      Graph held τ t A fee η u → Prop}
    (source : ∃ U : X, ∃ minimum ≥ (1:ℝ), ∀ held ≥ minimum,
      ∃ τ ∈ Ioc (0:ℝ) 1, ∃ t : I → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) 1) ∧
      ∃ maxA > (0:ℝ), ∃ fee > 0, ∀ A ∈ Ioo (0:ℝ) maxA, ∃ η ∈ Ioc (0:ℝ) (1/4),
      ∃ (u : V) (pl : Graph held τ t A fee η u), P U held τ t A fee η u pl)
    (project : ∀ U held τ t A fee η u pl,
      P U held τ t A fee η u pl → R U held τ t A fee η u pl) :
    ∃ U : X, ∃ minimum ≥ (1:ℝ), ∀ held ≥ minimum,
      ∃ τ ∈ Ioc (0:ℝ) 1, ∃ t : I → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) 1) ∧
      ∃ maxA > (0:ℝ), ∃ fee > 0, ∀ A ∈ Ioo (0:ℝ) maxA, ∃ η ∈ Ioc (0:ℝ) (1/4),
      ∃ (u : V) (pl : Graph held τ t A fee η u), R U held τ t A fee η u pl := by
  obtain ⟨U,minimum,ge,buy⟩ := source
  refine ⟨U,minimum,ge,?_⟩
  intro held big
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,run⟩ := buy held big
  refine ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,chosen⟩ := run A hA
  exact ⟨η,hη,u,pl,project U held τ t A fee η u pl chosen⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance chart1_oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance chart1_oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance chart1_oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
private abbrev installedRawDecode :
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
  seed orderₚ radius₁ B spray (installedRawDecode (n := n) q) pulse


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

private abbrev installedWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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

private local instance chart1_normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev installedChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => installedChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev installedFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "grade" => installedFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

/-- The unweighted rows bought at the first installation, including every
observation center and the actual terminal width. -/
def OriginalInstalledPositiveRows (G : ℕ) : Prop :=
  ∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers terminalWidth i →
    ∀ j : ℕ, 1≤j → j≤G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth) y‖≤1/2

/-- The first corrected block, including the full physical tensor bound
at this width and the ellipticity of this particular installed map. -/
def OriginalInstalledCorrectionAt : Prop :=
  ∀ centers : «ι» → Model,∃ narrow : (terminalWidth:ℝ)≤1,
      (∀ i y,y∈atlas.observationSet centers terminalWidth i → ∀ j≤grade,
        ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
          (atlas.nativeCharts centers terminalWidth i)) y‖≤entry) ∧
      BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth narrow blocks.block g Fout ((terminalWidth:ℝ)*αt))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
      CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 ∧
        ‖(start₀).low atlas centers terminalWidth‖<guard

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

/-- The absolute scale can be placed inside every prescribed positive
bound without moving the integer, the rotation, or the horizontal map. -/
def OriginalCorrectionHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)

/-- The same arbitrarily narrow schedule certifies both its correction
entrance and its complete projected-height installation. -/
def OriginalCorrectionHeightHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)

/-- The derivative observations, the height projection and the first
metric block are certified for one and the same finite installation. -/
def OriginalCorrectionReferenceHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        (2≤grade →
          OriginalInstalledReference (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))

/-- The succeeding block receives its full requested reference grade
on the map and width already returned for the first metric block. -/
def OriginalCorrectionFirstTableHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry

/-- The chart costs precede the selected ratios, scalar amplitude and
horizontal map. Its held pulse, terminal map and window starts agree
in the reference, Gram and localized component accounts. -/
def OriginalCorrectionComponentHistory (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        ∃ err : ℝ,FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The radius-independent initial price and the actual initial
tensor at the one width used by the whole terminal family. -/
def OriginalSeedComponentHistory (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The old-error bound applies to the cap inserted into the
particular window attached to each selected start. -/
def OriginalTightSeedHistory (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The same first run with the positive reference rows before discarding their excess order. -/
def OriginalTightSeedHistoryWithAllRows (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            G ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

#print axioms installedCapSplit
#print axioms installedScaleBound
#print axioms installedResponseAmplitude
#print axioms installedPrefixRates
#print axioms installedTerminalRates
#print axioms installedPaidPrices
#print axioms projectInstalledSeed
#print axioms projectInstalledPrices
#print axioms selectInstalledTable
#print axioms projectInstalledRun
#print axioms projectInstalledHistories
#print axioms OriginalInstalledPositiveRows
#print axioms OriginalInstalledCorrectionAt
#print axioms OriginalCorrectionHistory
#print axioms OriginalCorrectionHeightHistory
#print axioms OriginalCorrectionReferenceHistory
#print axioms OriginalCorrectionFirstTableHistory
#print axioms OriginalCorrectionComponentHistory
#print axioms OriginalSeedComponentHistory
#print axioms OriginalTightSeedHistory
#print axioms OriginalTightSeedHistoryWithAllRows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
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
private local instance chart2_relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance chart2_sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance chart2_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline

section PaymentReduction
open scoped BigOperators Classical
local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
universe uExtendedOrd uExtendedFiber

private abbrev PaymentFiber (B : Type) :=
  PiLp 2 (fun _ : PUnit.{uExtendedFiber+1} => B)

private def paymentFiberEquiv {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    PaymentFiber.{uExtendedFiber} B ≃ₗᵢ[ℝ] B where
  toFun x := x PUnit.unit
  invFun b := WithLp.toLp 2 (fun _ => b)
  left_inv x := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique] <;> rfl

private def paymentRead {k : ℕ} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    WithLp 2 (Eu k × PaymentFiber.{uExtendedFiber} B) →ₗᵢ[ℝ] WithLp 2 (Eu k × B) :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (Eu k))
    (paymentFiberEquiv.{uExtendedFiber} (B := B))).toLinearIsometry

/-- Reparametrizing the weak fibre by an isometry preserves its projection. -/
private theorem paymentProjection {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] {k N : ℕ} (L : WithLp 2 (Eu k × B) →ₗᵢ[ℝ] Eu N) :
    let Q := (terminalWeakReader L).toContinuousLinearMap
    let R := (terminalWeakReader (L.comp paymentRead.{uExtendedFiber})).toContinuousLinearMap
    R.comp R.adjoint = Q.comp Q.adjoint := by
  intro Q R
  let e := paymentFiberEquiv.{uExtendedFiber} (B := B)
  apply ContinuousLinearMap.ext
  intro x
  change Q (e ((Q.comp (e : PaymentFiber.{uExtendedFiber} B →L[ℝ] B)).adjoint x)) =
    Q (Q.adjoint x)
  rw [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm] <;>
    exact congrArg Q (e.apply_symm_apply (Q.adjoint x))

private def paymentFourier {Reg Res Mode X : Type} {W : X → Type}
    (T : TerminalFourierData Reg Res Mode X W) :
    TerminalFourierData Reg Res Mode X (fun x => PaymentFiber.{uExtendedFiber} (W x)) :=
  ⟨T.slow,T.primaryU,T.primaryV,T.residualRow,
    fun i x j => WithLp.toLp 2 (fun _ => T.cosAccel i x j),
    fun i x j => WithLp.toLp 2 (fun _ => T.sinAccel i x j)⟩

private def paymentDebit {Ord Res Axis Mode Site X : Type}
    (debit : SlowDebit.FourPartData Ord Res Axis Mode Site X) :
    SlowDebit.FourPartData (ULift.{uExtendedOrd} Ord) Res Axis Mode Site X :=
  ⟨debit.ordinary.map ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩,
    debit.residual,debit.axes,debit.modes,debit.sites,
    debit.ordinaryRatio ∘ ULift.down,debit.pulseRatio,debit.terminalRatio,debit.masterAmplitude,
    debit.ordinaryWeight ∘ ULift.down,debit.ordinaryPhase ∘ ULift.down,
    debit.pulseAmplitude,debit.pulseEnergy,debit.pulsePhase,debit.residualMask,
    debit.residualEnergy,debit.residualPhase,debit.cutoff,debit.code,debit.primaryU,debit.primaryV⟩

private theorem paymentPacketEq.{uOrd,uFiber} {n N m : ℕ} {Reg Ord Res Axis Mode Site : Type} [Fintype Reg]
    {W : Eu n → Type} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [∀ x, CompleteSpace (W x)] (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Axis Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Axis → Fin (m+1)) :
    carriedMainPacket (paymentFourier.{uFiber} T) (paymentDebit.{uOrd} data)
      (fun x => (L x).comp paymentRead.{uFiber}) receive = carriedMainPacket T data L receive := by
  unfold carriedMainPacket Installation.TerminalMetricBudget.InstalledPacket.packet
  congr 1
  all_goals first
    | rfl
    | (funext i; cases i <;> rfl)
    | (funext i x; cases i <;> first | rfl | exact paymentProjection.{uFiber} (L x))

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
local notation "Groups" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- Restrict a polymorphic payment statement to the finite installation.
The lifted ordinary labels are absent from the event table. A single copy of
the weak fibre keeps every actual acceleration and projection. -/
theorem finiteInstallationPaymentFirsts {Nmin : Fin 2 → ℕ}
    {z : NativeInteger n pos Nmin} {choices : MasterChoices n}
    {raw : «D».Inputs → M → ℝ} {sf : OldLine n → M → ℝ} {cut η : Site → M → ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
    {ψ : Groups → Fin 2 → M → ℝ} {ε : ℝ} {Φ : M → Ax → ℝ}
    (h : WholePaymentFirsts.{_,uExtendedOrd,uExtendedFiber} «D» z choices raw sf cut η C code ψ ε Φ) :
    WholePaymentFirsts.{_,0,0} «D» z choices raw sf cut η C code ψ ε Φ := by
  classical
  unfold WholePaymentFirsts
  intro G V N Ord W nw iw cw T debit L strength e chart inv data F old pairs recvs physical initial price width v y hy target evt c
  let W' (x : Src) := PaymentFiber.{uExtendedFiber} (W x)
  let T' := paymentFourier.{uExtendedFiber} T
  let debit' := paymentDebit.{uExtendedOrd} debit
  let L' (x : Src) : WithLp 2 (Eu («D».beforePulse+1) × W' x) →ₗᵢ[ℝ] Eu N :=
    (L x).comp paymentRead.{uExtendedFiber}
  let data' := nativeSiteMenu «D» (withNativeResidualMasks «D» debit' sf η inv) cut inv C V
  let F' := registeredTerminalFourier «D» T' z raw inv
  have mainEq : carriedMainPacket F' data' L' id = carriedMainPacket F data L id :=
    paymentPacketEq.{uExtendedOrd,uExtendedFiber} F data L id
  have paid := h T' debit' L' strength e chart physical initial price width y hy target evt c
  dsimp only [carriedTerminalWindow] at paid
  rw [mainEq] at paid
  exact paid

end PaymentReduction

private theorem analytic_total_ratio {m : ℕ} {τ A : ℝ} {t : Fin m → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ j, t j ∈ Ioc (0:ℝ) 1) (hA : A ∈ Ioc (0:ℝ) 1) :
    0 < A * totalRatio τ t ∧ A * totalRatio τ t ≤ 1 := by
  have pos : 0 < ∏ j, t j := Finset.prod_pos fun j _ => (ht j).1
  have unit : (∏ j, t j) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  exact ⟨mul_pos hA.1 (mul_pos hτ.1 pos),
    (mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le unit).trans hτ.2)).trans hA.2⟩

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) analyticHistoryFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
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
private local instance chart2_oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance chart2_oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance chart2_oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
private abbrev analyticHistoryRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (analyticHistoryRawDecode (n := n) q) pulse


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

private abbrev analyticHistoryWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => analyticHistoryWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "ordinaryRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp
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
local notation "carry" => realize_carries innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initialGraphₚ prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width ordinaryRatesₚ pulseWidth αp doors x))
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
local notation "pre" => historyMap (n := n) innerData paidColumnsₚ physical width ordinaryRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance chart2_normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev analyticHistoryChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => analyticHistoryChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev analyticHistoryFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "firstGradeₚ" => analyticHistoryFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (And.left entrySpec) (And.left (And.right entrySpec))
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => analyticHistoryWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

/-- Analytic data for the very map and scale of this concrete
terminal history. The center may still be selected afterwards. -/
def OriginalMeasuredAnalyticAt (L α : ℝ) : Prop :=
  ∀ c : «ι» → Model,∃ small : (terminalWidth:ℝ)≤1,
    OriginalAnalyticRefinement atlas blocks g Fout c terminalWidth small αt L α guard hg analytic

/-- One chart can reuse the measured entrance independently of the
chosen origins without buying a different raw file or width. -/
theorem original_measured_analytic_at (L α : ℝ)
    (entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg))
    (full : OriginalInstalledFirstTable (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
        (blocks.block 1).grade (blocks.block 0).ε entry)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (hp : 0<αt) (unit : αt≤1)
    (receipt : ∀ (F : M → Target) (c : «ι» → Model) (e : Installation.FiniteInstallationFamily.Scale) (small : (e:ℝ)≤1)
      (μ : ℝ),0<μ → μ≤1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      BlockEntrance (PhysicalIterationStandard atlas c e small blocks.block g F ((e:ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c e) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ →
      NativeReferenceSecondThird atlas c e (1/2) F →
      (∀ i j,2≤j → j≤(blocks.block 1).grade → ∀ y∈atlas.observationSet c e i,
        (entry^(blocks.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖≤1/2) →
      OriginalAnalyticRefinement atlas blocks g F c e small μ L α guard hg analytic) :
    OriginalMeasuredAnalyticAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) L α := by
  intro c
  obtain ⟨small,_,first,_,_,_⟩ := entrance c
  exact ⟨small,receipt _ c terminalWidth small αt hp unit smooth first (full c).1 (full c).2⟩

/-- The chart costs precede the selected ratios, scalar amplitude and
horizontal map. Its held pulse, terminal map and window starts agree
in the reference, Gram and localized component accounts. -/
def OriginalAnalyticComponentHistory (L α : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L α ∧
        ∃ err : ℝ,FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Enhance the same chosen passive material starts at every cap.
The analytic receipt acts directly on the displayed last map. -/
theorem OriginalCorrectionComponentHistory.measured_refinement {shapeOrder G : ℕ}
    {charge fund upper lower stages column bill held τ A fee η : ℝ}
    {hist : «ι» → HistoryPrices} {fees : «ι» → FundedShapeCaps} {t : Fin (bCount+1) → ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u}
    (L α : ℝ)
    (source : OriginalCorrectionComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) U shapeOrder G charge fund upper lower stages column bill hist fees
      held τ t A fee η u pl)
    (hτ : τ∈Ioc (0:ℝ) 1) (ht : ∀ j,t j∈Ioc (0:ℝ) 1) (hA : A∈Ioc (0:ℝ) 1)
    (receipt : ∀ (F : M → Target) (c : «ι» → Model) (e : Installation.FiniteInstallationFamily.Scale) (small : (e:ℝ)≤1)
      (μ : ℝ),0<μ → μ≤1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      BlockEntrance (PhysicalIterationStandard atlas c e small blocks.block g F ((e:ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c e) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ →
      NativeReferenceSecondThird atlas c e (1/2) F →
      (∀ i j,2≤j → j≤(blocks.block 1).grade → ∀ y∈atlas.observationSet c e i,
        (entry^(blocks.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖≤1/2) →
      OriginalAnalyticRefinement atlas blocks g F c e small μ L α guard hg analytic) :
    OriginalAnalyticComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) U L α shapeOrder G charge fund upper lower stages column bill hist fees
      held τ t A fee η u pl := by
  obtain ⟨pos,unit⟩ := analytic_total_ratio hτ ht hA
  intro bound hb
  obtain ⟨base,hit,unitBase,tables,width,p,e,paid,doors,entrance,heightData,firstTable,components⟩ :=
    source bound hb
  refine ⟨base,hit,unitBase,tables,width,p,e,paid,doors,entrance,heightData,firstTable,?_,components⟩
  exact original_measured_analytic_at (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
    (hα:=hα) (guard:=guard) (hg:=hg) L α entrance firstTable heightData.1 pos unit receipt

#print axioms paymentFiberEquiv
#print axioms paymentRead
#print axioms paymentProjection
#print axioms paymentFourier
#print axioms paymentDebit
#print axioms paymentPacketEq
#print axioms finiteInstallationPaymentFirsts
#print axioms analytic_total_ratio
#print axioms OriginalMeasuredAnalyticAt
#print axioms original_measured_analytic_at
#print axioms OriginalAnalyticComponentHistory
#print axioms OriginalCorrectionComponentHistory.measured_refinement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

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
private local instance chart3_relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance chart3_sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance chart3_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
private theorem polar_total_ratio {m : ℕ} {τ A : ℝ} {t : Fin m → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ j, t j ∈ Ioc (0:ℝ) 1) (hA : A ∈ Ioc (0:ℝ) 1) :
    0 < A * totalRatio τ t ∧ A * totalRatio τ t ≤ 1 := by
  have pos : 0 < ∏ j, t j := Finset.prod_pos fun j _ => (ht j).1
  have unit : (∏ j, t j) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  exact ⟨mul_pos hA.1 (mul_pos hτ.1 pos),
    (mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le unit).trans hτ.2)).trans hA.2⟩

private theorem polar_last_width {m : ℕ} (base : Installation.FiniteInstallationFamily.Scale)
    (width : Fin m → Installation.FiniteInstallationFamily.Scale)
    (nested : ∀ i, (width i : ℝ) ≤ previousWidth base width i.val) :
    (previousWidth base width m : ℝ) ≤ base := by
  have step (j : ℕ) (hj : j ≤ m) : (previousWidth base width j : ℝ) ≤ base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin m := ⟨j, hj⟩
      rw [show j+1 = l.val+1 from rfl, previousWidth_succ base width l]
      exact (nested l).trans (ih (Nat.le_of_succ_le hj))
  exact step m le_rfl

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) axisFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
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
private local instance chart3_oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance chart3_oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance chart3_oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
private abbrev axisRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (axisRawDecode (n := n) q) pulse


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

private abbrev axisWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => axisWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "graphValidₚ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "ordinaryRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "graphStageₚ" => realize (n := n) innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp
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
local notation "carry" => realize_carries innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp graphValidₚ doors bCount
local notation "priorStateₚ" => graphStageₚ bCount
local notation "speed" => incomingPulseMark innerData columns initialGraphₚ priorStateₚ graphValidₚ carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "pulseTableₚ" => Th time
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width ordinaryRatesₚ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  pulseTableₚ lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paidColumnsₚ physical width ordinaryRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap pulseTableₚ H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance chart3_normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev axisChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => axisChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "firstEntryₚ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev axisFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "firstGradeₚ" => axisFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) firstEntryₚ (And.left entrySpec) (And.left (And.right entrySpec))
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => axisWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held:arg u:arg smoothPl:arg immersivePl:arg doorPl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    smoothPl hh immersivePl doorPl rooms names
local notation "fraction" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)

/-- The local frame in these bounds is the original carried frame of
the already selected base, widths and horizontal map. -/
def OriginalPolarAxisRows (J : ℕ) (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ)
    (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p : Installation.FiniteInstallationFamily.Scale) (bill : ℝ) : Prop :=
  ∀ a∈rooms.centers,let e := atlas.chart (rooms.chart a)
    let cd := (recipe held).inChart e
    let cb := (criticalHistoryColumns «D» h₇ (col held u pl)).inChart e
    let init := (criticalF u) ∘ (e.symm : Model→M)
    let axis := fun (i : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) i)).val
    let prior := ordinaryPrefix (n:=n) cd cb init width (fun i => A*prefixRatio t i.castSucc) bCount
    let post := pulseStep (n:=n) cd cb prior p (A*(pulseR t))
    (∀ i,ContDiffOn ℝ ∞ (post.read (axis i)) (ballAt a) ∧
      WeightedJetBound J p (ballAt a) (post.read (axis i)) bill) ∧
    ∀ j (S : Set Model),S⊆ballAt a →
      JetBudget J p (ballAt a) S (fraction j ∘ (e.symm : Model→M)) 2

def OriginalMeasuredPolarHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Preserve the numerical bound for the very old error carried into
the physical shape window and the analytic entrance. -/
def OriginalTightPolarHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The feedback source member carries the attained positive rows and a common
high-order tail for every choice of chart centers. -/
def OriginalMeasuredFeedbackAt (G:ℕ) (L α:ℝ) : Prop :=
  OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) G ∧
  ∀ c:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,
    OriginalFeedbackRefinement atlas blocks g Fout c terminalWidth small αt L α guard hg analytic G

variable {place width pulseWidth terminalWidth doors rawSmooth core copies blocks analytic hα guard hg} in
/-- The zeroth state of the actual installation can be used with the
budget of any later Gaussian refinement retaining the zeroth allowance.
The standard, ellipticity and low tensor are those of the purchased map. -/
theorem OriginalInstalledCorrectionAt.first_state_arguments
    (installed : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg))
    (centers:«ι»→Model) (small:(terminalWidth:ℝ)≤1) (budget:ℕ→ℝ) (same:budget 0=analytic 0) :
    PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
      ((terminalWidth:ℝ)*αt) 0 start₀ ∧
      (start₀).amplitude=firstEntryₚ ∧ (start₀).amplitude≤finiteExitCap atlas blocks budget guard hg 0 ∧
      ‖(start₀).low atlas centers terminalWidth‖≤guard ∧
      CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 := by
  obtain ⟨_,_,entered,elliptic,zero,low⟩:=installed centers
  have exit: (start₀).amplitude≤finiteExitCap atlas blocks budget guard hg 0 := by
    rw [finiteExitCap_congr_at atlas blocks budget analytic guard hg 0 same]
    exact entered.2.2.2.1
  exact ⟨entered.1,rfl,exit,low.le,elliptic,zero⟩

variable {place width pulseWidth terminalWidth doors rawSmooth core copies blocks analytic hα guard hg} in
/-- At the original zeroth state, both the ordinary bounds and the
complete quartic-order correction table are available on the same
reference and projection doors, for every choice of chart centers. -/
theorem OriginalMeasuredFeedbackAt.installed_first_quartic
    {G₁:ℕ} {L₁ α₁:ℝ}
    (feedback : OriginalMeasuredFeedbackAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (guard:=guard) (hg:=hg) G₁ L₁ α₁)
    (installed : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg))
    (grade₀:firstMeasuredFeedbackOrder blocks G₁ 0=
      quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) :
    OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) G₁ ∧
    ∀ centers:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤analytic k) ∧ budget 0=analytic 0 ∧
      installedQuarticAmplitude atlas blocks budget guard hg=firstEntryₚ ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard hg ∧
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 start₀ ∧
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L₁ α₁ guard 0
        (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) start₀ := by
  refine ⟨feedback.1,?_⟩
  intro centers
  obtain ⟨small,budget,under,zero,amplitude,table,states⟩:=feedback.2 centers
  obtain ⟨standard,height,exit,low,_,_⟩:=OriginalInstalledCorrectionAt.first_state_arguments installed centers small budget zero
  refine ⟨small,budget,under,zero,amplitude,table,standard,?_⟩
  simpa only [grade₀] using states 0 start₀ standard height.le exit low

/-- The rows and analytic refinement refer to the same seeds, widths, doors
and chart windows throughout the original installed history. -/
def OriginalTightFeedbackHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

#print axioms polar_total_ratio
#print axioms polar_last_width
#print axioms OriginalPolarAxisRows
#print axioms OriginalMeasuredPolarHistory
#print axioms OriginalTightPolarHistory
#print axioms OriginalMeasuredFeedbackAt
#print axioms OriginalInstalledCorrectionAt.first_state_arguments
#print axioms OriginalMeasuredFeedbackAt.installed_first_quartic
#print axioms OriginalTightFeedbackHistory

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
