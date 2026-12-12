import CriticalEmbedding.Coefficients.NativePositionOrderTransfer
import CriticalEmbedding.Coefficients.NativeFundedReferenceJets

/-! All paid positive native reference rows of the actual final map,
including the weighted first-array table for the following block. -/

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
private abbrev gradeJetRawDecode :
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
  seed orderₚ radius₁ B spray (gradeJetRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (gradeJetRawDecode (n := n) q) pulse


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

private abbrev gradeJetWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => gradeJetWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
private abbrev gradeJetChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => gradeJetChartPull atlas i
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
private abbrev gradeJetAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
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
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=gradeJetRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength
local notation "ReceiptEnergy" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=gradeJetRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => gradeJetAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
local notation "fundedEnergy" i:arg y:arg start:arg => workAtEnergy i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

local notation "JetPrice" i:arg J:arg init:arg history:arg bill:arg =>
  ElectedPositionJetsAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=gradeJetRawDecode (n:=n) q)
    (atlas:=atlas) i J (U.patch i) (fun _ => init) history bill
local notation "JetPriceEnergy" i:arg J:arg init:arg history:arg bill:arg =>
  ElectedPositionJetsAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=gradeJetRawDecode (n:=n) q)
    (atlas:=atlas) i J (U.patch i) (fun _ => init) history bill

/-- At any positive order the post-pulse chart gains at least one
power of the terminal-to-pulse ratio. This uses the same two scalar
quarters independent of the order and all observations. -/
theorem funded_all_positive_reference_rows (L upper lower column bill lead tail : ℝ)
    (nn : 0≤column) (unit : (terminalWidth:ℝ)/(pulseWidth:ℝ)≤1)
    (oldQuarter : ((terminalWidth:ℝ)/(pulseWidth:ℝ))*column≤1/4) (newQuarter : αt*bill≤1/4)
    (hist : «ι» → HistoryPrices) (prices : ∀ i,JetPrice i J charge (hist i) bill)
    (receipts : ∀ i,Receipt i J (U.patch i) charge (hist i) lead tail)
    (prefixes : ∀ i,PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width
      pulseWidth α αp L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (windows : ∀ i c,∃ start : Local,
      (funded i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge) ∧
      (hist i).Covers (funded i c start)) :
    ∀ (centers : «ι» → Model) (i : «ι») (y : Model),y∈atlas.observationSet centers terminalWidth i →
      ∀ j : ℕ,1≤j → j≤J → ‖iteratedFDeriv ℝ (j+1)
        (nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth) y‖≤1/2 := by
  intro centers i y hy j positive order
  have observed : centers i+(terminalWidth:ℝ) • y∈tsupport (atlas.cutoff i) := by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) terminalWidth) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  obtain ⟨start,good,covered⟩ := windows i (centers i)
  have estimate := funded_last_reference_jets (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J) (τ:=τ) (cap:=cap)
    (fund:=fund) (charge:=charge) i (centers i) y observed start (hist i) lead tail bill column L upper lower
    (prices i) (receipts i) (prefixes i) refSmooth refImm regular ranged hs solve good covered
  let r : ℝ := (terminalWidth:ℝ)/(pulseWidth:ℝ)
  have hr : 0≤r := div_nonneg terminalWidth.property.le pulseWidth.property.le
  have jet := estimate j order
  have power : r^j≤r := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [pow_succ]
    exact mul_le_of_le_one_left hr (pow_le_one₀ hr unit)
  have bounded : r^j*column+αt*bill≤r*column+αt*bill :=
    add_le_add (mul_le_mul_of_nonneg_right power nn) le_rfl
  have limJet : r*column+αt*bill≤(1/2:ℝ) := by linarith only [oldQuarter,newQuarter]
  exact jet.trans (bounded.trans limJet)

/-- Exactly the first high rows of the installed quartic reference
in its uncentered native chart. The second and third unweighted
position derivatives share their receipt and physical radius. -/
def OriginalInstalledFirstTable (grade : ℕ) (ε₀ h : ℝ) : Prop :=
  ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout ∧
    ∀ i j,2≤j → j≤grade → ∀ y∈atlas.observationSet centers terminalWidth i,
      (h^ε₀)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas centers terminalWidth Fout i)) y‖≤1/2

/-- Recover both the unweighted and weighted tables from the single
positive-order budget at the higher purchased order. -/
theorem positive_rows_to_first_table (nextGrade G : ℕ) (ε₀ h : ℝ) (nonneg : 0≤h) (unit : h≤1)
    (he : 0≤ε₀) (two : 2≤G) (enough : nextGrade≤G) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (rows : ∀ (centers : «ι» → Model) (i : «ι») (y : Model),y∈atlas.observationSet centers terminalWidth i →
      ∀ j : ℕ,1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
        (nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth) y‖≤1/2) :
    OriginalInstalledFirstTable (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) nextGrade ε₀ h := by
  intro centers
  constructor
  · intro i y hy
    exact ⟨rows centers i y hy 1 le_rfl (by omega),rows centers i y hy 2 (by omega) two⟩
  · intro i j low maxJ y hy
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet atlas centers terminalWidth
      Fout smooth i y hy (j+1) (by omega)]
    have w : (h^ε₀)^(j-1) ≤ 1 := pow_le_one₀ (Real.rpow_nonneg nonneg ε₀) (Real.rpow_le_one nonneg unit he)
    exact (mul_le_of_le_one_left (norm_nonneg _) w).trans (rows centers i y hy j (by omega) (maxJ.trans enough))

theorem funded_all_positive_reference_rowsOfEnergy (L upper lower column bill lead tail : ℝ)
    (nn : 0≤column) (unit : (terminalWidth:ℝ)/(pulseWidth:ℝ)≤1)
    (oldQuarter : ((terminalWidth:ℝ)/(pulseWidth:ℝ))*column≤1/4) (newQuarter : αt*bill≤1/4)
    (hist : «ι» → HistoryPrices) (prices : ∀ i,JetPriceEnergy i J charge (hist i) bill)
    (receipts : ∀ i,ReceiptEnergy i J (U.patch i) charge (hist i) lead tail)
    (prefixes : ∀ i,PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width
      pulseWidth α αp L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (windows : ∀ i c,∃ start : Local,
      (fundedEnergy i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge) ∧
      (hist i).Covers (fundedEnergy i c start)) :
    ∀ (centers : «ι» → Model) (i : «ι») (y : Model),y∈atlas.observationSet centers terminalWidth i →
      ∀ j : ℕ,1≤j → j≤J → ‖iteratedFDeriv ℝ (j+1)
        (nativePosition (FoutEnergy ∘ (pull i)) (centers i) terminalWidth) y‖≤1/2 := by
  intro centers i y hy j positive order
  have observed : centers i+(terminalWidth:ℝ) • y∈tsupport (atlas.cutoff i) := by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) terminalWidth) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  obtain ⟨start,good,covered⟩ := windows i (centers i)
  have estimate := funded_last_reference_jetsOfEnergy (hh:=hh) (place:=place) (seed:=seed) (energySpray:=energySpray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J) (τ:=τ) (cap:=cap)
    (fund:=fund) (charge:=charge) i (centers i) y observed start (hist i) lead tail bill column L upper lower
    (prices i) (receipts i) (prefixes i) refSmooth refImm regular ranged hs solve good covered
  let r : ℝ := (terminalWidth:ℝ)/(pulseWidth:ℝ)
  have hr : 0≤r := div_nonneg terminalWidth.property.le pulseWidth.property.le
  have jet := estimate j order
  have power : r^j≤r := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [pow_succ]
    exact mul_le_of_le_one_left hr (pow_le_one₀ hr unit)
  have bounded : r^j*column+αt*bill≤r*column+αt*bill :=
    add_le_add (mul_le_mul_of_nonneg_right power nn) le_rfl
  have limJet : r*column+αt*bill≤(1/2:ℝ) := by linarith only [oldQuarter,newQuarter]
  exact jet.trans (bounded.trans limJet)

/-- Exactly the first high rows of the installed quartic reference
in its uncentered native chart. The second and third unweighted
position derivatives share their receipt and physical radius. -/
def OriginalInstalledFirstTableOfEnergy (grade : ℕ) (ε₀ h : ℝ) : Prop :=
  ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers terminalWidth (1/2) FoutEnergy ∧
    ∀ i j,2≤j → j≤grade → ∀ y∈atlas.observationSet centers terminalWidth i,
      (h^ε₀)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas centers terminalWidth FoutEnergy i)) y‖≤1/2

/-- Recover both the unweighted and weighted tables from the single
positive-order budget at the higher purchased order. -/
theorem positive_rows_to_first_tableOfEnergy (nextGrade G : ℕ) (ε₀ h : ℝ) (nonneg : 0≤h) (unit : h≤1)
    (he : 0≤ε₀) (two : 2≤G) (enough : nextGrade≤G) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ FoutEnergy)
    (rows : ∀ (centers : «ι» → Model) (i : «ι») (y : Model),y∈atlas.observationSet centers terminalWidth i →
      ∀ j : ℕ,1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
        (nativePosition (FoutEnergy ∘ (pull i)) (centers i) terminalWidth) y‖≤1/2) :
    OriginalInstalledFirstTableOfEnergy (hh:=hh) (place:=place) (seed:=seed) (q:=q) (energySpray:=energySpray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) nextGrade ε₀ h := by
  intro centers
  constructor
  · intro i y hy
    exact ⟨rows centers i y hy 1 le_rfl (by omega),rows centers i y hy 2 (by omega) two⟩
  · intro i j low maxJ y hy
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet atlas centers terminalWidth
      FoutEnergy smooth i y hy (j+1) (by omega)]
    have w : (h^ε₀)^(j-1) ≤ 1 := pow_le_one₀ (Real.rpow_nonneg nonneg ε₀) (Real.rpow_le_one nonneg unit he)
    exact (mul_le_of_le_one_left (norm_nonneg _) w).trans (rows centers i y hy j (by omega) (maxJ.trans enough))

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
