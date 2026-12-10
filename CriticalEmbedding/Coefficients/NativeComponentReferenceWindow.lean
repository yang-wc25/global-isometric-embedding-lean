import CriticalEmbedding.Coefficients.NativeComponentChartRates
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Coefficients.NativeElectedPositionJets
import CriticalEmbedding.Coefficients.NativePositionOrderTransfer
import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow

/-! The physical prefix, complete terminal window and each original
chart's local component costs on a single chosen family of starts. -/

noncomputable section
set_option maxHeartbeats 6000000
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
private abbrev componentRawDecode :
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
  seed orderₚ radius₁ B spray (componentRawDecode (n := n) q) pulse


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

private abbrev componentWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => componentWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
private abbrev componentChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => componentChartPull atlas i
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget
private abbrev componentAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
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
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=componentRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => componentAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

local notation "JetPrice" i:arg J:arg init:arg history:arg bill:arg =>
  ElectedPositionJetsAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=componentRawDecode (n:=n) q)
    (atlas:=atlas) i J (U.patch i) (fun _ => init) history bill

section WindowFacts

variable {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy] {d₀ N₀ : ℕ}

private def componentWindowFacts (w : Window Reg Lab Donor Copy n d₀ N₀)
    (K Ω : Set Model) (chartBack : Model → M) (previous installed : M → CriticalEmbedding.E N₀)
    (center : Model) (scale₀ : FiniteInstallationFamily.Scale) (grade shapeOrder : ℕ)
    (initialCharge : ℝ) (hist : HistoryPrices) (fees : FundedShapeCaps) (bill : ℝ) : Prop :=
  w.Valid grade K Ω (fun _ => initialCharge) ∧ hist.Covers w ∧ fees.Holds w ∧
  JetBudget (grade+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill ∧
  w.old=nativePosition (previous ∘ chartBack) center scale₀ ∧
  (∀ y∈w.domain,(installed-previous) (chartBack (w.point y))=(w.scale:ℝ) • w.Z y) ∧
  EqOn (nativePosition (installed ∘ chartBack) center scale₀)
    (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (installed-previous) (chartBack center)) w.domain ∧
  ∀ V : Set Model,IsOpen V → V⊆w.observations →
    (workingShapeWindow w V V).Valid (shapeOrder+1) K Ω (fun _ => initialCharge) ∧
    WeightedJetBound (shapeOrder+1) nativeScale V (fderiv ℝ w.old) w.oldPrice ∧
    WeightedJetBound (shapeOrder+1) nativeScale V (fderiv ℝ (w.μ⁻¹ • w.Z)) bill

private theorem componentWindowFirsts {w : Window Reg Lab Donor Copy n d₀ N₀}
    {K Ω : Set Model} {grade shapeOrder : ℕ} {initialCharge bill : ℝ}
    (order : shapeOrder+1≤grade)
    (validWindow : w.Valid grade K Ω (fun _ => initialCharge))
    (cost : JetBudget (grade+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill) :
  ∀ V : Set Model,IsOpen V → V⊆w.observations →
    (workingShapeWindow w V V).Valid (shapeOrder+1) K Ω (fun _ => initialCharge) ∧
    WeightedJetBound (shapeOrder+1) nativeScale V (fderiv ℝ w.old) w.oldPrice ∧
    WeightedJetBound (shapeOrder+1) nativeScale V (fderiv ℝ (w.μ⁻¹ • w.Z)) bill := by
  intro V opened seen
  have lower : JetBudget (shapeOrder+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill :=
    ⟨cost.1.of_le (by exact_mod_cast (show shapeOrder+2≤grade+1 by omega)),cost.2.1,
      fun a ha y hy => cost.2.2 a (by omega) y hy⟩
  exact workingShapeWindow_firsts (original_window_lower_order validWindow order) lower opened seen

end WindowFacts

private abbrev componentInstalledWindow (i : «ι») (c : Model) (sourceWindow : Local) : Local :=
  funded i c sourceWindow

private abbrev componentInstalledMap : M → Target := Fout

#print axioms componentInstalledWindow
#print axioms componentInstalledMap
#print axioms componentWindowFacts

/-- The full material accounting at one elected start. The two
position identities are on its entire true domain. Only its observed
subdomains are charged for the derivative of the divided displacement. -/
def FundedReferenceWindowAt (i : «ι») (center : Model) (start : Local) (shapeOrder : ℕ)
    (hist : HistoryPrices) (fees : FundedShapeCaps) (bill : ℝ) : Prop :=
  let w : Local := componentInstalledWindow (hh:=hh) (place:=place) (seed:=seed) (q:=q)
    (spray:=spray) (width:=width) (pulseWidth:=pulseWidth) (doors:=doors)
    (terminalWidth:=terminalWidth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i center start
  let installed : M → Target := componentInstalledMap (hh:=hh) (place:=place) (seed:=seed)
    (q:=q) (spray:=spray) (width:=width) (pulseWidth:=pulseWidth) (doors:=doors)
    (terminalWidth:=terminalWidth) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
  componentWindowFacts w (tsupport (atlas.cutoff i)) (U.patch i)
    (pull i) pre installed center terminalWidth J shapeOrder charge hist fees bill

include hh doors in
theorem funded_reference_window_at (i : «ι») (center : Model) (start : Local) (shapeOrder : ℕ)
    (order : shapeOrder+1≤J) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (bill lead tail : ℝ)
    (price : JetPrice i J charge hist bill) («rec» : Receipt i J (U.patch i) charge hist lead tail)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (validWindow : (funded i center start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge))
    (covered : hist.Covers (funded i center start)) (components : fees.Holds (funded i center start)) :
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray) (width:=width)
      (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (J:=J) (charge:=charge) (fund:=fund) (cap:=cap)
      (τ:=τ) i center start shapeOrder hist fees bill := by
  let w := funded i center start
  have read := original_working_window_readings (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (a:=i)
    (window:=prepared i center start) (fund:=fun _ => fund) (paint:=fun _ => pulseWidth)
    refSmooth refImm regular ranged hs solve J (U.patch i) (U.patch_open i) (U.patch_target i)
    (fun _ => charge) hist lead tail «rec» rfl rfl rfl validWindow covered
  have rowsAt := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) (fun j => paidPhase j ∘ (pull i))
    (fun j => paidStrength j ∘ (pull i)) (pre ∘ (pull i))
    (startAt i (prepared i center start) (fun _ => fund) (fun _ => pulseWidth))
  have cost := price ratios rp rt strength time lastLift w rowsAt.1 validWindow covered
  exact ⟨validWindow,covered,components,cost,read.2.2.1,read.2.2.2.1,read.2.2.2.2.1,
    componentWindowFirsts order validWindow cost⟩

/-- Arbitrarily small additional ratio ceilings can be chosen after all
chartwise component prices have been fixed and before the first pulse
or horizontal witness. -/
theorem terminal_ratio_under_paid_cap (m : ℕ) (goal budget fund column ceiling : ℝ)
    (hg : 0<goal) (hb : 0<budget) (hf : 0<fund) (hc : 0≤column) (hp : 0<ceiling) :
    ∃ τ∈Ioc (0:ℝ) 1,τ≤ceiling ∧ τ≤(1+fund)⁻¹ ∧ τ*column≤1/4 ∧
      ∀ (t : Fin (m+1) → ℝ),(∀ i,t i∈Ioc (0:ℝ) 1) →
        ∀ A∈Ioc (0:ℝ) 1,∀ old≤τ^2*goal/((m:ℝ)+2),old+τ+A*totalRatio τ t≤budget := by
  let τ := min (min 1 (budget/(goal+2))) (min ceiling (1/(1+fund+4*column)))
  have den : 0<goal+2 := by linarith only [hg]
  have posDen : 0<1+fund+4*column := by positivity
  have pos : 0<τ := lt_min (lt_min zero_lt_one (div_pos hb den)) (lt_min hp (one_div_pos.mpr posDen))
  have unit : τ≤1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have small : τ*(goal+2)≤budget :=
    (le_div_iff₀ den).mp (le_trans (min_le_left _ _) (min_le_right _ _))
  have bounded : τ≤ceiling := le_trans (min_le_right _ _) (min_le_left _ _)
  have joint : τ*(1+fund+4*column)≤1 :=
    (le_div_iff₀ posDen).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  have paidFund : τ≤(1+fund)⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ (by positivity : 0<1+fund)).mpr
    exact (mul_le_mul_of_nonneg_left (show 1+fund≤1+fund+4*column from le_add_of_nonneg_right (by positivity)) pos.le).trans joint
  have quarter : τ*column≤1/4 := by
    have le : τ*(4*column)≤1 := (mul_le_mul_of_nonneg_left
      (show 4*column≤1+fund+4*column by linarith only [hf]) pos.le).trans joint
    linarith only [le]
  refine ⟨τ,⟨pos,unit⟩,bounded,paidFund,quarter,?_⟩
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

#print axioms funded_reference_window_at
#print axioms terminal_ratio_under_paid_cap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
