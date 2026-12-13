import CriticalEmbedding.Coefficients.NativeMeasuredShapeJet
import CriticalEmbedding.Coefficients.NativeTwoColumnSchedule
import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance

/-! The elected measured room controls the actual strength-weighted
columns, their first derivatives, and the entire terminal shape jet. -/

noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives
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

section Columns
open Installation.PolarGap Installation.FiniteInstallationFamily Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget
variable {q m k n p : ℕ} {M Rest : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" => 𝓘(ℝ,Eu n)

/-- Replacing the initial columns also transports both proofs about the recursion. -/
private theorem terminalColumnsFrame_withColumns (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k)
    (χ : Fin m → M → ℝ) (C : ℝ) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (weak : Fin k → M → Eu p) (cols : InitialColumns M p m k)
    (same : recipeInitialColumns names F seed weak = cols)
    (r : Fin m → FiniteInstallationFamily.Scale) (slope : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (up : ℝ) (inv : Eu n → M) (point : Eu n → Eu n)
    (valid : cols.Valid (n := n) (strengthRecipe base χ C) F)
    (doors : ∀ i ≤ m, ProjectionDoor (n := n)
      (realize (n := n) (strengthRecipe base χ C) cols F r slope rp up i).F
      (realize (n := n) (strengthRecipe base χ C) cols F r slope rp up (i+1)).F) :
    let data := strengthRecipe base χ C
    let st := realize (n := n) data cols F r slope rp up
    let carried := realize_carries data cols F r slope rp up valid doors (m+1)
    realizedRecipeFrame names base χ C F seed weak r slope rp up inv point
      (by change (recipeInitialColumns names F seed weak).Valid (n := n) data F
          rw [same]; exact valid)
      (by change ∀ i ≤ m, ProjectionDoor (n := n)
            (realize (n := n) data (recipeInitialColumns names F seed weak) F r slope rp up i).F
            (realize (n := n) data (recipeInitialColumns names F seed weak) F r slope rp up (i+1)).F
          rw [same]; exact doors) =
    recipeTerminalFrame names data χ inv point
      (fun y => recipeCarriedAxes F seed (st (m+1)) carried (inv (point y)))
      (fun x => pulseK data cols (st m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)) := by
  subst cols
  rfl

end Columns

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
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev terminalColumnRawDecode :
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
  seed orderₚ radius₁ B spray (terminalColumnRawDecode (n := n) q) pulse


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

private abbrev terminalColumnWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => terminalColumnWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev terminalColumnChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => terminalColumnChartPull atlas i
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
private abbrev terminalColumnAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => terminalColumnAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
open SignedPencils.P04 Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation "actualFrame" a:arg i:arg pointFn:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) pointFn
local notation "critValid" => Iff.mpr (critical_history_valid «D» h₇ innerData columns u height s) valid
local notation "critDoors" => Iff.mpr (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp) doors
open Correction.Phase1
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame


/-- Norms and derivatives of the terminal columns in the actual
critical map, on precisely the room where its position was paid. -/
def OriginalPolarColumnsAt (i : «ι») (a : M) (center : Model) (start : Local) : Prop :=
  let w₀ := funded i center start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i (w.point)
  let F := nativePosition (Fout ∘ (pull i)) center terminalWidth
  let ν := physicalShapeColumns (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
  ∀ k y,y∈V → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ F y) ∧
    ‖ν k y‖≤2 ∧ ‖fderiv ℝ (ν k) y‖≤2


/-- The old normal and the centered derivative are read from the same
window that supplied the named column jets. Both are independent of
the later smoothed map and its stress chart. -/
def OriginalPolarInitialNormalsAt (i : «ι») (a : M) (center : Model) (start : Local) : Prop :=
  let w₀ := funded i center start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i (w.point)
  let F := nativePosition (Fout ∘ (pull i)) center terminalWidth
  w.C=strength ∧ 1≤w.C ∧ ∀ y∈V,
    LinearMap.range (frame.frame y).toLinearMap=firstJetNormal (fderiv ℝ w.old y) ∧
    (∀ k,frame.kind k=.ordinary → 0≤frame.cutoff k y ∧ frame.cutoff k y≤1) ∧
    fderiv ℝ F y=fderiv ℝ (w.old+w.Z) y

local notation "shapeFit" i:arg a:arg j:arg charge:arg tol:arg price:arg η:arg late:arg => ElectedShapeChartRoom
  («D»:=«D») (seed:=seed) (spray:=spray) (q:=terminalColumnRawDecode (n:=n) q)
  (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (h:=qFrame)
  material (atlas.chart i) rawSmooth j (coreAt a) (roomAt a) charge tol strength price η late

local notation "lowFit" prices:arg threshold:arg reader:arg => TwoColumnRoom (n:=n) (d:=criticalDim n)
  (p:=criticalDim n) (q:=qFrame) (Reg:=Register n) (Lab:=Cells)
  (Donor:=Fin bCount) (Copy:=Fin 2) prices threshold reader

include hh in
/-- Buy the shape input once, spend the same held-reader receipt on its
actual seed axes, and compare the true installed jet with its four-part
model on that same room. -/
theorem funded_measured_columns_and_jet_with_normals (a : M) (center : Model) (start : Local)
    (j : ℕ) (one : 1≤j) (order : j+1≤J) (L B₀ low : ℝ) (hL : 0<L) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (radius tiny late threshold reader : ℝ)
    (regular : ∀ s,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) (ranged : ∀ s,range (χ s)⊆Icc 0 1)
    (outer : ∀ s,tsupport (d s)⊆interior {x | ds s x=1})
    (layer : ∀ s,tsupport (d s)⊆interior {x | χ s x=1} ∧ tsupport (χ s)⊆interior {x | ds s x=1})
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre) (injPre : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) pre x))
    (rateO : α=(fun k => L*(width k:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) (limit : τ*(2*(1+(2:ℝ))*(axes:ℝ))≤1)
    (size : αt≤tiny) (err : cap+τ+αt≤late) (amp : αt≤threshold) (readerPaid : αt*reader≤1) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (paid).inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) (x : Model) =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (physical ∘ (e.symm : Model→M)) width α bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    let cost := fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2
    shapeFit i a j charge radius cost tiny late → lowFit cost threshold reader →
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
      (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i center start j hist fees divided →
    PrefixChartReadings innerData paid physical e (U.patch i) J width pulseWidth α αp L B₀ low column cap →
    (∀ r,ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis r)) axes) →
    (∀ r (S : Set Model),S⊆Ω → JetBudget J pulseWidth Ω S (fraction r ∘ (e.symm : Model→M)) 2) →
    OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start ∧
    OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start ∧
    OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) material i a center start radius := by
  intro i e cd cb Ω K w₀ V w axis past post cost shapeRoom lowRoom receipt reads axisPrice cutPrice
  obtain ⟨H⟩ := funded_measured_shape_in_room (hh:=hh) (place:=place) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (J:=J) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    a center start j order L B₀ low hL hlow column divided axes hist fees
    regular ranged outer layer solve smoothEnd rateO rateP rateT ratio oneP receipt reads axisPrice cutPrice
  have sub : Ω⊆U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4≤rooms.radius a by linarith only [rooms.positive a]) hx))).1
  have domain : V⊆w₀.domain := fun _ hy => sub (H.valid.material hy)
  let F := nativePosition (Fout ∘ (pull i)) center terminalWidth
  let offset := (w₀.scale:ℝ)⁻¹ • (Fout-pre) ((pull i) center)
  have centered : EqOn F (fun y => (w.old+w.Z) y-offset) w.domain :=
    receipt.2.2.2.2.2.2.1.mono domain
  have normals : OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start := by
    refine ⟨rfl,H.valid.C_ge,?_⟩
    intro y hy
    have germ : F=ᶠ[𝓝 y] (fun z=>(w.old+w.Z) z-offset) :=
      Filter.mem_of_superset (H.valid.openDomain.mem_nhds hy) (fun z hz=>centered hz)
    exact ⟨H.frameImage y hy,fun k hk => H.cutoff_range k y hy hk,
      germ.fderiv_eq.trans (fderiv_sub_const offset)⟩
  refine ⟨normals,?_,funded_measured_jet_in_room (i:=i) (hh:=hh) (place:=place) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (q:=q)
    (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    material a center start j cost radius tiny late shapeRoom smoothPre injPre solve size err domain ⟨H⟩⟩
  have observed : w.point '' w.observations⊆Ω := by
    rintro _ ⟨y,hy,rfl⟩
    exact H.valid.material (H.valid.observed hy)
  have ax₁ (k : Fin qFrame) : JetBudget 1 pulseWidth Ω (w.point '' w.observations)
      (post.read (axis k)) axes := by
    have row := axisPrice k
    refine ⟨row.1.of_le (by simp),axes.property,?_⟩
    intro l hl y hy
    exact row.2.2 l (by omega) y (observed hy)
  have cut₁ (k : Fin bCount) : JetBudget 1 pulseWidth Ω (w.point '' w.observations)
      (fraction k ∘ (e.symm : Model→M)) 2 := by
    have cut := cutPrice k _ observed
    refine ⟨cut.1.of_le (by exact_mod_cast (show 1≤J by omega)),cut.2.1,?_⟩
    exact fun l hl y hy => cut.2.2 l (by omega) y hy
  let traj := realize (n:=n) innerData paid physical width α pulseWidth αp
  let carried := realize_carries innerData paid physical width α pulseWidth αp critValid critDoors (bCount+1)
  let wave := fun x => pulseK innerData paid (traj bCount) (x,(pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x)
  have oldCols := funded_recipe_old_columns w names innerData fraction wave physical (seeds.critical a)
    (traj (bCount+1)) carried post e Ω ((prefix_readings_in_room reads sub).after) pulseWidth ratio
    H.valid.C_ge Metric.isOpen_ball H.valid.material H.valid.openDomain H.valid.observed axes 2
    (by norm_num) ax₁ cut₁ limit
  have identity₁ := terminalColumnsFrame_withColumns names (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    fraction strength physical (seeds.critical a) (paid).weak paid (seeds.critical_columns a)
    width α pulseWidth αp (pull i) w.point critValid critDoors
  dsimp only at identity₁
  change actualFrame a i (w.point)=_ at identity₁
  have old : ∀ k y,y∈w.observations → DifferentiableAt ℝ (gainedOldColumn (actualFrame a i (w.point)) w.C k) y ∧
      ‖fderiv ℝ (gainedOldColumn (actualFrame a i (w.point)) w.C k) y‖≤1 := by
    rw [identity₁]
    exact oldCols
  exact lowRoom one H amp readerPaid old F offset centered

include hh in
/-- The original column and shape-jet conclusions use the same funded choice. -/
theorem funded_measured_columns_and_jet (a : M) (center : Model) (start : Local)
    (j : ℕ) (one : 1≤j) (order : j+1≤J) (L B₀ low : ℝ) (hL : 0<L) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (radius tiny late threshold reader : ℝ)
    (regular : ∀ s,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) (ranged : ∀ s,range (χ s)⊆Icc 0 1)
    (outer : ∀ s,tsupport (d s)⊆interior {x | ds s x=1})
    (layer : ∀ s,tsupport (d s)⊆interior {x | χ s x=1} ∧ tsupport (χ s)⊆interior {x | ds s x=1})
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre) (injPre : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) pre x))
    (rateO : α=(fun k => L*(width k:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) (limit : τ*(2*(1+(2:ℝ))*(axes:ℝ))≤1)
    (size : αt≤tiny) (err : cap+τ+αt≤late) (amp : αt≤threshold) (readerPaid : αt*reader≤1) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (paid).inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) (x : Model) =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (physical ∘ (e.symm : Model→M)) width α bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    let cost := fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2
    shapeFit i a j charge radius cost tiny late → lowFit cost threshold reader →
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
      (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i center start j hist fees divided →
    PrefixChartReadings innerData paid physical e (U.patch i) J width pulseWidth α αp L B₀ low column cap →
    (∀ r,ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis r)) axes) →
    (∀ r (S : Set Model),S⊆Ω → JetBudget J pulseWidth Ω S (fraction r ∘ (e.symm : Model→M)) 2) →
    OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start ∧
    OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) material i a center start radius := by
  intro i e cd cb Ω K w₀ V w axis past post cost shapeRoom lowRoom receipt reads axisPrice cutPrice
  exact (funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=place)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds)
    (doors:=doors) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (J:=J) (charge:=charge) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    material a center start j one order L B₀ low hL hlow column divided axes hist fees radius
    tiny late threshold reader regular ranged outer layer solve smoothEnd smoothPre injPre rateO rateP
    rateT ratio oneP limit size err amp readerPaid shapeRoom lowRoom receipt reads axisPrice cutPrice).2

#print axioms funded_measured_columns_and_jet_with_normals
#print axioms funded_measured_columns_and_jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
