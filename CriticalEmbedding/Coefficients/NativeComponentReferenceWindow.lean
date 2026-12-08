import CriticalEmbedding.Coefficients.NativeFundedReferenceGrade
import CriticalEmbedding.Coefficients.NativeComponentChartRates
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains

/-! The physical prefix, complete terminal window and each original
chart's local component costs on a single chosen family of starts. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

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
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B q y i => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit D raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable D raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse


variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin D.beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=H₁.family a x v w)

variable {b D raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe D raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight D height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth D hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "α" => (fun i : Fin D.beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => D.beforePulse
variable (width : Fin D.beforePulse → Scale) (pulseWidth : Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤bCount,ProjectionDoor (n := n) (st j).F (st (j+1)).F)
local notation "rows" => historyDebit (n := n) innerData columns initial width α pulseWidth αp
local notation "slope" => historySlope α αp
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time
local notation "zeroValue" x v w => (formalTrigMean ((table).residualGram H₁ A x v w) +
  ∑ i∈H₁.axes,formalTrigMean ((table).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates D h₇ ∘ (st j).F)
local notation "errs" => ActualMetricHistory.stageError moves rows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates D h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth D hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms D.name core d ds) (terminalWidth : Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength D χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) D H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns D h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i => ((atlas.chart i).symm : Model → M)
local notation "chartBill" i => nativeInvoicePlan (N := criticalDim n) D z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i win fund rad => withRegisteredNativeInvoice (N := criticalDim n) D H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i win fund rad => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))


variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
local notation "Pheight" => criticalHeightReadout n h₇
local notation "path" => nativeInstalledHistory innerData paid physical width α pulseWidth αp Fout

local notation "Receipt" i J U₀ init history lead tail =>
  ElectedTerminalReceiptAt (D:=D) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i y start => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i y start => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

local notation "JetPrice" i J init history bill =>
  ElectedPositionJetsAt (D:=D) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i J (U.patch i) (fun _ => init) history bill

/-- The full material accounting at one elected start. The two
position identities are on its entire true domain. Only its observed
subdomains are charged for the derivative of the divided displacement. -/
def FundedReferenceWindowAt (i : ι) (center : Model) (start : Local) (shapeOrder : ℕ)
    (hist : HistoryPrices) (fees : FundedShapeCaps) (bill : ℝ) : Prop :=
  let w := funded i center start
  w.Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge) ∧ hist.Covers w ∧ fees.Holds w ∧
  JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill ∧
  w.old=nativePosition (pre ∘ (pull i)) center terminalWidth ∧
  (∀ y∈w.domain,(Fout-pre) ((pull i) (w.point y))=(w.scale:ℝ) • w.Z y) ∧
  EqOn (nativePosition (Fout ∘ (pull i)) center terminalWidth)
    (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (Fout-pre) ((pull i) center)) w.domain ∧
  ∀ V : Set Model,IsOpen V → V⊆w.observations →
    (workingShapeWindow w V V).Valid (shapeOrder+1) (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge) ∧
    WeightedJetBound (shapeOrder+1) nativeScale V (fderiv ℝ w.old) w.oldPrice ∧
    WeightedJetBound (shapeOrder+1) nativeScale V (fderiv ℝ (w.μ⁻¹ • w.Z)) bill

include hh in
theorem funded_reference_window_at (i : ι) (center : Model) (start : Local) (shapeOrder : ℕ)
    (order : shapeOrder+1≤J) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (bill lead tail : ℝ)
    (price : JetPrice i J charge hist bill) (rec : Receipt i J (U.patch i) charge hist lead tail)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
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
    (fun _ => charge) hist lead tail rec rfl rfl rfl validWindow covered
  have cost := price ratios rp rt strength time lastLift w rfl validWindow covered
  refine ⟨validWindow,covered,components,cost,read.2.2.1,read.2.2.2.1,read.2.2.2.2.1,?_⟩
  intro V opened seen
  have lower : JetBudget (shapeOrder+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill :=
    ⟨cost.1.of_le (by exact_mod_cast (show shapeOrder+2≤J+1 by omega)),cost.2.1,
      fun a ha y hy => cost.2.2 a (by omega) y hy⟩
  exact workingShapeWindow_firsts (original_window_lower_order validWindow order) lower opened seen

/-- Arbitrarily small additional ratio ceilings can be chosen after all
chartwise component prices have been fixed and before the first pulse
or horizontal witness. -/
theorem terminal_ratio_under_paid_cap (m : ℕ) (goal budget fund column ceiling : ℝ)
    (hg : 0<goal) (hb : 0<budget) (hf : 0<fund) (hc : 0≤column) (hp : 0<ceiling) :
    ∃ τ∈Ioc (0:ℝ) 1,τ≤ceiling ∧ τ≤(1+fund)⁻¹ ∧ τ*column≤1/4 ∧
      ∀ (t : Fin (m+1) → ℝ),(∀ i,t i∈Ioc (0:ℝ) 1) →
        ∀ A∈Ioc (0:ℝ) 1,∀ old≤τ^2*goal/((m:ℝ)+2),old+τ+A*totalRatio τ t≤budget := by
  obtain ⟨τ,pos,small,price,paid⟩ := terminal_ratio_and_reference_quarter m goal (min budget ceiling)
    fund column hg (lt_min hb hp) hf hc
  have nonneg : 0≤τ^2*goal/((m:ℝ)+2) := by positivity
  have eps := paid (fun _ => 1) (fun _ => ⟨zero_lt_one,le_rfl⟩) 1 ⟨zero_lt_one,le_rfl⟩ 0 nonneg
  have products : 0≤totalRatio τ (fun _ : Fin (m+1) => 1) := by simpa [totalRatio] using pos.1.le
  have total : τ≤min budget ceiling := (show τ≤0+τ+1*totalRatio τ (fun _ : Fin (m+1) => 1) by linarith).trans eps
  exact ⟨τ,pos,total.trans (min_le_right _ _),small,price,
    fun t ratios A hA old bound => (paid t ratios A hA old bound).trans (min_le_left _ _)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
