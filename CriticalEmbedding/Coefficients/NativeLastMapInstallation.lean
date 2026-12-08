import CriticalEmbedding.Coefficients.NativePhysicalChartRates
import CriticalEmbedding.Coefficients.NativeElectedTerminalDisplacement
import CriticalEmbedding.Coefficients.NativePrefixHeightBudget

/-! Covariant and coordinate estimates on the actual last map of
the elected terminal invoice. The horizontal map, all prefixes,
and the original metric are fixed throughout this installation. -/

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

/-- The projected height, all consecutive increments and the installed
length refer to the original map entering the metric correction. The
geometric clause specializes the given distance to that of the original
metric, as in the choice of the Whitney height. -/
def OriginalInstalledHeight : Prop :=
  ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
  (∃ I : FiniteInstallationTo g (Pheight ∘ physical) Pheight Fout (cb/2) (db/4),
    I.K=bCount+2 ∧ I.F=path ∧ I.U=(fun j => path (j+1)-path j)) ∧
  (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
   let d₀ := fun x y : M => (riemannianEDist IM x y).toReal
   dist=d₀ → Draft.heightMargins (Pheight ∘ Fout) d₀ (cb/2) (db/2) ∧ IsClosedEmbedding Fout)

local notation "PositionPrice" i init hist bill =>
  ElectedTerminalDisplacementAt (D:=D) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i (U.patch i) (fun _ => init) hist bill

local notation "Receipt" i J U₀ init history lead tail =>
  ElectedTerminalReceiptAt (D:=D) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i y start => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i y start => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

include hh in
/-- The derivative of the entire terminal displacement in an original
chart is bought on the observed point itself. Shifting the center to
that point allows evaluation at the rescaled origin for every cutoff. -/
theorem funded_chart_terminal_bounds (i : ι) (y : Model) (hy : y∈tsupport (atlas.cutoff i))
    (start : Local) (hist : HistoryPrices) (lead tail K : ℝ)
    (price : PositionPrice i charge hist K) (rec : Receipt i J (U.patch i) charge hist lead tail)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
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
    (fun _ => charge) hist lead tail rec rfl rfl rfl validWindow covered
  have zero : (0:Model)∈w.observations := by
    change y+(terminalWidth:ℝ) • (0:Model)∈tsupport (atlas.cutoff i)
    simpa only [smul_zero,add_zero] using hy
  have center : w.point 0=y := by
    change y+(terminalWidth:ℝ) • (0:Model)=y
    simp
  have atZero := price ratios rp rt strength time lastLift w J (Fout-pre) rfl validWindow covered
    read.2.2.2.1 0 zero
  rw [center] at atZero
  exact ⟨atZero.1.trans_eq (mul_assoc _ _ _).symm,atZero.2⟩

local notation "Ksup" i => tsupport (atlas.cutoff i)

include hh in
/-- Use exactly the purchased cutoff windows for the derivative. The
same finite schedule enters the native height account in the original
critical-dimensional target. -/
theorem funded_last_map_height (t : Fin (bCount+1) → ℝ) (base : Scale)
    (Kpre Kterm lower lead tail : ℝ) (hist : ι → HistoryPrices)
    (hp : 0≤Kpre) (ht : 0≤Kterm) (hl : 0<lower) (hA : 0<A)
    (hbase : (base:ℝ)≤1) (short : (terminalWidth:ℝ)≤base) (μpos : 0≤αt) (unit : αt≤1) (small : αt≤A)
    (rat : ratios=fun i => prefixRatio t i.castSucc) (pr : rp=prefixRatio t (Fin.last bCount))
    (paidD : ((bCount+2:ℕ):ℝ)*(2*((2/lower)*((Kpre+Kterm)*A)))≤cb/2)
    (paidV : ((bCount+2:ℕ):ℝ)*(2*((Kpre+Kterm)*A))≤db/4)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solve : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (half : ∀ x v,|originalResidual g physical x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U.patch i → ∀ v : Model,lower*‖v‖≤‖fderiv ℝ (physical ∘ (pull i)) z v‖)
    (prefixCost : PrefixC1Displacement U innerData paid physical t A base width pulseWidth Kpre)
    (prices : ∀ i,PositionPrice i charge (hist i) Kterm)
    (rec : ∀ i,Receipt i J (U.patch i) charge (hist i) lead tail)
    (windows : ∀ i (y : Model),∃ start : Local,
      (funded i y start).Valid J (Ksup i) (U.patch i) (fun _ => charge) ∧ (hist i).Covers (funded i y start)) :
    OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) := by
  subst ratios
  subst rp
  classical
  choose start good using windows
  have atPoint (i : ι) (y : Model) (hy : y∈Ksup i) :=
    funded_chart_terminal_bounds (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J) (charge:=charge)
      (fund:=fund) (cap:=cap) (τ:=τ) i y hy (start i y) (hist i) lead tail Kterm
      (prices i) (rec i) refSmooth refImm regular ranged hs solve (good i y).1 (good i y).2
  have all := original_funded_terminal_map_smooth (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    refSmooth refImm regular ranged hsf hds hd hs solve μpos unit U.patch U.patch_open U.observes U.patch_target
    (fun _ _ => charge) (fun i => (start i 0).mainPrices) (fun i => (start i 0).tangentPrices)
    (fun i => (hist i).columnPositive)
  have smooth := all.2.2.2.1
  have prefixReg := original_prefix_smooth_immersions (hh:=hh) (place:=place) width pulseWidth doors
    refSmooth refImm regular ranged hs solve
  have pos (x : M) : ‖(Fout-pre) x‖≤(terminalWidth:ℝ)*αt*Kterm := by
    obtain ⟨i,y,hy,rfl⟩ := buffered_cutoff_cover atlas x
    exact (atPoint i y hy).1
  obtain ⟨ins,len,maps,diff⟩ := install_projected_history g Pheight (criticalHeightReadout_norm_le n h₇)
    innerData paid physical Fout width α pulseWidth αp base terminalWidth αt A Kpre Kterm lower cb db
    hA hl hp ht hbase short μpos small atlas.chart (fun i => Ksup i) atlas.smoothChart
    (fun i h => U.patch_target i (U.observes i h)) (buffered_cutoff_cover atlas) half
    (fun i y hy => floor i y (U.observes i hy)) ⟨paidD,paidV⟩
    (fun j hj => (prefixReg j hj).1) (fun j _ => (prefixCost j).1)
    (fun j _ i y hy => (prefixCost j).2 i y (U.observes i hy)) smooth pos (fun i y hy => (atPoint i y hy).2)
  refine ⟨smooth,⟨ins,len,maps,diff⟩,?_⟩
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d₀ hd₀
  have margin := place.height_margin
  rw [hd₀] at margin
  exact installed_projected_height g Pheight (Pheight ∘ physical) Fout cb db ins smooth margin

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
