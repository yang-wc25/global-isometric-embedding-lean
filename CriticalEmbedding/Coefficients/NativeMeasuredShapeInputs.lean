import CriticalEmbedding.Coefficients.NativeComponentReferenceWindow
import CriticalEmbedding.Coefficients.NativeElectedWindowCoordinates
import CriticalEmbedding.Coefficients.NativeFundedRecipeShapeInputs
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.NativePolarPayerIdentity

/-! Shape inputs of the particular terminal map and the material
window in which its displacement and genuine pre-pulse frame were paid. -/

noncomputable section
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section MeasuredRecipeTransport

open Endpoint Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget Convergence Convergence.Smoothing

variable {n m k N J q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E N
local notation "IM" => 𝓘(ℝ,X)

variable {Reg Lab Copy Rest : Type*} [Fintype Lab] [Fintype Copy] [Fintype Rest] {d : ℕ}

set_option maxHeartbeats 2400000 in
/-- Transport the realized columns and rates while the window and chart are still arbitrary. -/
private def measuredShapeAtActualRates
    (w₀ : Window Reg Lab (Fin m) Copy n d N) (V : Set X)
    (K₀ Ω₀ K Ω : Set X) (init : MainPacket.Event Lab d → ℝ)
    (fees : FundedShapeCaps) (hist : HistoryPrices)
    (wvalid : w₀.Valid (J+1) K₀ Ω₀ init) (wfees : fees.Holds w₀) (wcovers : hist.Covers w₀)
    (openV : IsOpen V) (vobs : V ⊆ w₀.observations)
    (subset : Ω ⊆ Ω₀) (within : MapsTo w₀.point V Ω) (withinK : MapsTo w₀.point V K)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (recipe : Recipe M m k) (χ : Fin m→M→ℝ)
    (initial : M→Y) (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) initial x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (p : FiniteInstallationFamily.Scale) (L B a : ℝ)
    (ha : 0<a) (column divided axes cut : ℝ≥0)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (op : IsOpen Ω) (target : Ω ⊆ e.target) (rle : (p:ℝ)≤1)
    (ratio : w₀.t=(w₀.scale:ℝ)/(p:ℝ)) (hL : 0<L) (amp : w₀.μ=L*(w₀.scale:ℝ))
    (dim : q+n=N) (bounded : ∀ i x, χ i x∈Icc (0:ℝ) 1)
    (position : JetBudget (J+2) nativeScale w₀.domain w₀.observations (w₀.μ⁻¹ • w₀.Z) divided)
    (bank : InitialColumns M N m k) (height : Fin m → ℝ) (u : ℝ)
    (bankEq : recipeInitialColumns names initial S weak = bank)
    (ordinaryEq : height = fun i => L*(width i:ℝ)) (pulseEq : u=L*(p:ℝ)) :
    let w := workingShapeWindow w₀ V V
    let data := strengthRecipe recipe χ w.C
    let st := realize (n:=n) data bank initial width height p u
    let physical := (st (m+1)).F ∘ (e.symm : X → M)
    let cd := data.inChart e
    let cb := bank.inChart e
    let prior := ordinaryPrefix (n:=n) cd cb (initial ∘ (e.symm : X → M)) width height m
    let post := pulseStep (n:=n) cd cb prior p u
    let seedAxis := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
    ∀ (ok : bank.Valid (n:=n) data initial)
      (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
    let frame := realizedRecipeFrame names recipe χ w.C initial S weak width height p u e.symm w.point
      (by change (recipeInitialColumns names initial S weak).Valid (n:=n) data initial
          rw [bankEq]; exact ok)
      (by change ∀ j≤m, ProjectionDoor (n:=n)
            (realize data (recipeInitialColumns names initial S weak) initial width height p u j).F
            (realize data (recipeInitialColumns names initial S weak) initial width height p u (j+1)).F
          rw [bankEq]; exact doors)
    let payer : Fin m → Fin q := fun j => names.symm (.inl j)
    PrefixChartReadings data bank initial e Ω J width p height u L B a column w.eOld →
    recipeMaterialWindow w physical frame payer = w →
    (∀ j y, y∈V ∩ tsupport (w.b j) → χ j (e.symm (w.point y))=1) →
    (∀ i,ContDiffOn ℝ ∞ (post.read (seedAxis i)) Ω ∧
      WeightedJetBound J p Ω (post.read (seedAxis i)) axes) →
    (∀ i,JetBudget J p Ω (w.point '' w.observations) (χ i ∘ (e.symm : X→M)) cut) →
    (∀ i,ContDiffOn ℝ ∞ (cd.phase i) Ω) → ContDiffOn ℝ ∞ cd.pulsePhase Ω →
    ∀ (reached : X→Y) (offset : Y),
    EqOn reached (fun y => (w₀.old+w₀.Z) y-offset) w₀.domain →
    ContDiffOn ℝ ∞ reached V →
    ShapeInputs J K Ω init (fundedShapePrices fees hist J m q B a ha column divided axes cut) w frame := by
  subst bank
  subst height
  subst u
  exact funded_recipe_shape_inputs (J:=J) w₀ V K₀ Ω₀ K Ω init fees hist wvalid wfees wcovers
    openV vobs subset within withinK names recipe χ initial S weak width p L B a ha column divided
    axes cut e he op target rle ratio hL amp dim bounded position

end MeasuredRecipeTransport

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
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev measuredChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => measuredChartPull atlas i
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
private abbrev measuredAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => measuredAlignment start τ cap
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
local notation "actualFrame" a:arg i:arg pt:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) pt
local notation "critValid" => Iff.mpr (critical_history_valid «D» h₇ innerData columns u height s) valid
local notation "critDoors" => Iff.mpr (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp) doors

set_option maxHeartbeats 2400000 in
include hh in
/-- The copy chosen by the installed integer layout pays the full
cutoff on the original closed donor support at this exact start. -/
theorem funded_reference_payer_plateau (i : «ι») (center : Model) (start : Local)
    (smooth : ∀ s,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s))
    (outer : ∀ s,tsupport (d s)⊆interior {x | ds s x=1})
    (layer : ∀ s,tsupport (d s)⊆interior {x | χ s x=1} ∧ tsupport (χ s)⊆interior {x | ds s x=1})
    (points : MapsTo (funded i center start).point (funded i center start).domain (atlas.chart i).target) :
    ∀ j y, y∈(funded i center start).domain ∩ tsupport ((funded i center start).b j) →
      fraction j ((pull i) ((funded i center start).point y))=1 := by
  let partition := ClosedCopyPrograms.partitions (I:=IM) «D».name core d ds copies
  let base := terminalDebitChartData H₁ (pull i)
  let localTable := terminalFourierChartData table (pull i)
  let axisForm := solvedScalarFamily (CoupledQuint.measuring pos «D».name
    (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
    restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
  have paidFields := funded_payer_cutoff_on_support «D» z m raw sf d ds χ outer smooth layer
    partition.choose (fun g => (partition.choose_spec g).1) C code ε axisForm strength (fun x => (speed x).val)
    localTable base (atlas.chart i) (fun y => lastLift ((pull i) y)) (pre ∘ (pull i))
    (prepared i center start) (fun _ => fund) (fun _ => pulseWidth)
  have phases : (fun i' => (fun x => axisForm x i') ∘ (pull i))=(fun j => paidPhase j ∘ (pull i)) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.lastCases_last] <;> rfl
    · simp only [Fin.lastCases_castSucc] <;> rfl
  rw [phases] at paidFields
  exact paidFields points

set_option maxHeartbeats 2400000 in
include hh in
/-- The chart family used by the shape receipt is the one chosen for
the true incoming pulse, including its pulse phase, radial strength,
last critical map and complete transported frame. -/
theorem funded_reference_recipe_eq (i : «ι») (a : M) (center : Model) (start : Local) (V : Set Model) :
    let w := workingShapeWindow (funded i center start) V V
    recipeMaterialWindow w (pre ∘ (pull i)) (actualFrame a i (w.point)) (fun j => names.symm (.inl j))=w := by
  let windowStart := startAt i (prepared i center start) (fun _ => fund) (fun _ => pulseWidth)
  have fields₁ := inner_history_chart_fields («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
    (ε:=ε) (ds:=ds) (σ:=χ) (weight:=weight) strength (pull i) columns initial prior pulseWidth valid carry
  have phase : (fun j => paidPhase j ∘ (pull i)) =
      (fun j : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData ∘ (pull i))
        (fun k => Recipe.phase innerData k ∘ (pull i)) j) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
  have h := measured_polar_window_is_recipe «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rooms names seeds
    width α pulseWidth αp doors a (pull i)
    (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i)) windowStart V V
  have strengthEq : (fun j => paidStrength j ∘ (pull i)) =
      (fun j : Fin (bCount+1) => Fin.lastCases (fun y => Recipe.pulseAmplitude innerData ((pull i) y) *
        ‖pulseK innerData columns prior ((pull i) y,(pulseWidth:ℝ)⁻¹ * Recipe.pulsePhase innerData ((pull i) y))‖)
        (fun k => Recipe.amplitude innerData k ∘ (pull i)) j) := fields₁.2
  let mk (P S : Fin (bCount+1) → Model → ℝ) : Local :=
    workingShapeWindow (jetWithNativeTangentLift
      (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
        (fun y => lastLift ((pull i) y)) id id P S (pre ∘ (pull i)) windowStart)) V V
  let agrees (v : Local) : Prop :=
    recipeMaterialWindow v (pre ∘ (pull i)) (actualFrame a i (v.point)) (fun j => names.symm (.inl j)) = v
  change agrees (mk (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i)))
  rw [phase, strengthEq]
  exact h

private theorem localized_centered_smooth {i : «ι»} {F : M→Target} (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (center : Model) (e : FiniteInstallationFamily.Scale) {V : Set Model}
    (maps : MapsTo (fun y : Model => center+(e:ℝ) • y) V (atlas.chart i).target) :
    ContDiffOn ℝ ∞ (nativePosition (F ∘ (pull i)) center e) V := by
  let g := fun y : Model => center+(e:ℝ) • y
  have aff : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_id.const_smul _)
  have material : ContDiffOn ℝ ∞ (F ∘ (pull i)) (atlas.chart i).target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i))).contDiffOn
  exact (((material.comp aff.contDiffOn maps).sub contDiffOn_const).const_smul _)


set_option maxHeartbeats 10000000 in
include hh in
/-- The funded reference map supplies the shape inputs at the actual
finite polar room. All terms on the right are evaluated at the
selected start, terminal scale and the true complete critical frame. -/
theorem funded_measured_shape_in_room (a : M) (center : Model) (start : Local) (j : ℕ)
    (order : j+1≤J) (L B₀ low : ℝ) (hL : 0<L) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (regular : ∀ s,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) (ranged : ∀ s,range (χ s)⊆Icc 0 1)
    (outer : ∀ s,tsupport (d s)⊆interior {x | ds s x=1})
    (layer : ∀ s,tsupport (d s)⊆interior {x | χ s x=1} ∧ tsupport (χ s)⊆interior {x | ds s x=1})
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (rateO : α=(fun j => L*(width j:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (paid).inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ : Local := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) (x : Model) =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (physical ∘ (e.symm : Model→M)) width α bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
      (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i center start j hist fees divided →
    PrefixChartReadings innerData paid physical e (U.patch i) J width pulseWidth α αp L B₀ low column cap →
    (∀ r,ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis r)) axes) →
    (∀ r (S : Set Model),S⊆Ω → JetBudget J pulseWidth Ω S (fraction r ∘ (e.symm : Model→M)) 2) →
    Nonempty (ShapeInputs j K Ω (fun _ => charge)
      (fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2) w (actualFrame a i (w.point))) := by
  intro i e cd cb Ω K w₀ V w axis past post receipt reads axisPrice cutPrice
  rcases receipt with ⟨hValid, hCovered, hFees, cost, _, _, hCenter, _⟩
  have hj : j ≤ J := (Nat.le_succ j).trans order
  have hj₂ : j+2 ≤ J+1 := Nat.succ_le_succ order
  have rpos := rooms.positive a
  have shrink : rooms.radius a/4 ≤ rooms.radius a := by linarith only [rpos]
  have normRoom : K⊆Ω := Metric.closedBall_subset_ball (by linarith only [rpos] : rooms.radius a/8<rooms.radius a/4)
  have sub : Ω⊆U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball shrink hx))).1
  have mapsK : MapsTo w₀.point V K := fun _ hx => Metric.ball_subset_closedBall hx
  have mapsO : MapsTo w₀.point V Ω := fun _ hy => normRoom (mapsK hy)
  have cutRoom : Ω ⊆ tsupport (atlas.cutoff i) := by
    intro x hx
    have h := rooms.supported a x
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball shrink hx))
    exact subset_tsupport _ (h.2.1.trans_ne one_ne_zero)
  have seen : V ⊆ w₀.observations := by
    change V ⊆ w₀.point ⁻¹' tsupport (atlas.cutoff i)
    exact fun _ hy => cutRoom (mapsO hy)
  have pointCont : Continuous w₀.point := by
    change Continuous (fun y : Model => w₀.center + (w₀.scale:ℝ) • y)
    have aff : ContDiff ℝ ∞ (fun y : Model => w₀.center + (w₀.scale:ℝ) • y) :=
      contDiff_const.add (contDiff_id.const_smul _)
    exact aff.continuous
  have openV : IsOpen V := Metric.isOpen_ball.preimage pointCont
  have smoothC := (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)).mono (sub.trans (U.patch_target i))
  have phasePaid := contMDiff_pi_module_iff.mp solve.2.1
  have φ (r : Fin bCount) : ContDiffOn ℝ ∞ (cd.phase r) Ω :=
    ((phasePaid r.castSucc).comp_contMDiffOn smoothC).contDiffOn
  have pulseRegular : ContDiffOn ℝ ∞ cd.pulsePhase Ω :=
    ((phasePaid (Fin.last bCount)).comp_contMDiffOn smoothC).contDiffOn
  have cost₀ : JetBudget (j+2) nativeScale w₀.domain w₀.observations (w₀.μ⁻¹ • w₀.Z) divided :=
    ⟨cost.1.of_le (by exact_mod_cast hj₂),cost.2.1,
      fun l hl y hy => cost.2.2 l (hl.trans hj₂) y hy⟩
  have dim := (funded_frame_dimension pos names).trans (inventory_target_size (M:=M) (n:=n) (pos:=pos) «D»)
  have lowerReads := prefix_readings_in_room (reads.lower_order hj) sub
  have obsRoom : w.point '' w.observations⊆Ω := by
    rintro _ ⟨y,hy,rfl⟩
    exact mapsO hy
  have cut (r : Fin bCount) : JetBudget j pulseWidth Ω (w.point '' w.observations)
      (fraction r ∘ (e.symm : Model→M)) 2 := by
    have h := cutPrice r _ obsRoom
    exact ⟨h.1.of_le (by exact_mod_cast hj),h.2.1,fun l hl y hy => h.2.2 l (hl.trans hj) y hy⟩
  have ax (r : Fin qFrame) : ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧
      WeightedJetBound j pulseWidth Ω (post.read (axis r)) axes := by
    have h := axisPrice r
    exact ⟨h.1,h.2.1,fun l hl y hy => h.2.2 l (hl.trans hj) y hy⟩
  have plateau := funded_reference_payer_plateau (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    i center start regular outer layer (fun _ hy => U.patch_target i (hValid.material hy))
  have fixed := funded_reference_recipe_eq (hh:=hh) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (terminalWidth:=terminalWidth) (doors:=doors) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center start V
  have nativeSm := localized_centered_smooth (atlas:=atlas) (i:=i) smoothEnd center terminalWidth
    (fun x hx => U.patch_target i (sub (mapsO hx)))
  refine ⟨measuredShapeAtActualRates (J:=j) w₀ V (tsupport (atlas.cutoff i)) (U.patch i) K Ω
    (fun _ => charge) fees hist (original_window_lower_order hValid order) hFees hCovered
    openV seen sub mapsO mapsK names (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) fraction
    physical (seeds.critical a) (paid).weak width pulseWidth L B₀ low hlow column divided axes 2
    e (atlas.smoothChart i) Metric.isOpen_ball (sub.trans (U.patch_target i)) oneP ratio hL rateT dim
    (fun r x => donorFraction_range χ ranged upperSiteLabel r.castSucc x) cost₀
    paid α αp (seeds.critical_columns a) rateO rateP critValid critDoors
    lowerReads fixed ?_ ax cut φ pulseRegular (nativePosition (Fout ∘ (pull i)) center terminalWidth)
    ((w₀.scale:ℝ)⁻¹ • (Fout-pre) ((pull i) center)) hCenter nativeSm⟩
  intro r y hy
  exact plateau r y ⟨hValid.observed (seen hy.1),hy.2⟩

#print axioms funded_reference_payer_plateau
#print axioms funded_reference_recipe_eq
#print axioms funded_measured_shape_in_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
