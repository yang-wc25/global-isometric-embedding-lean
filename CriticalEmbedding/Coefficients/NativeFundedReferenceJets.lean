import CriticalEmbedding.Coefficients.NativeLastMapInstallation
import CriticalEmbedding.Coefficients.NativeElectedPositionJets

/-! The low positive jets of the selected last map on its actual
observation set. The old and new terms are charged at the same
terminal-to-pulse ratio and the same physical amplitude. -/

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

/-- The full quartic family elected on this atlas requests at least
two derivative orders already in its initial block. -/
theorem priced_block_two (blocks : PhysicalTransferBlocks atlas) {comparison velocity : ℕ → ℝ≥0}
    (prices : QuarticBlockPrices blocks comparison velocity) : 2≤(blocks.block 0).grade := by
  rw [(prices 0).1]
  unfold Convergence.Checks.outputGrade
  omega

/-- Both scalar quarters are fixed without choosing a graph, a
physical window or any absolute width. -/
theorem terminal_ratio_and_reference_quarter (m : ℕ) (goal budget fund column : ℝ)
    (hg : 0<goal) (hb : 0<budget) (hf : 0<fund) (hc : 0≤column) :
    ∃ τ∈Ioc (0:ℝ) 1,τ≤(1+fund)⁻¹ ∧ τ*column≤1/4 ∧
      ∀ (t : Fin (m+1) → ℝ),(∀ i,t i∈Ioc (0:ℝ) 1) →
        ∀ A∈Ioc (0:ℝ) 1,∀ old≤τ^2*goal/((m:ℝ)+2),old+τ+A*totalRatio τ t≤budget := by
  let b := max fund (4*column)
  have f : fund≤b := le_max_left _ _
  have c : 4*column≤b := le_max_right _ _
  have pos := hf.trans_le f
  obtain ⟨τ,hτ,small,paid⟩ := terminal_ratio_for_funded_occurrences m goal budget b hg hb pos
  have rec : τ≤1/(1+b) := by simpa only [one_div] using small
  have eq := (le_div_iff₀ (show 0<1+b by linarith)).mp rec
  have fundBound : τ≤(1+fund)⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ (show 0<1+fund by linarith)).mpr
    exact (mul_le_mul_of_nonneg_left (add_le_add_left f 1) hτ.1.le).trans eq
  have paidColumn := mul_le_mul_of_nonneg_left c hτ.1.le
  refine ⟨τ,hτ,fundBound,?_,paid⟩
  nlinarith only [eq,paidColumn,hτ.1.le]

theorem terminal_amplitude_reference_quarter (bill : ℝ) (nn : 0≤bill) :
    ∃ cap>(0:ℝ),∀ A∈Ioo (0:ℝ) cap,∀ μ≤A,μ*bill≤1/4 := by
  let cap := 1/(4*(1+bill))
  have hp : 0<4*(1+bill) := by positivity
  refine ⟨cap,one_div_pos.mpr hp,?_⟩
  intro A hA μ hμ
  have e := (le_div_iff₀ hp).mp hA.2.le
  exact (mul_le_mul_of_nonneg_right hμ nn).trans (by nlinarith only [e,hA.1.le])

/-- The reference rows of this same map at every later origin. -/
def OriginalInstalledReference : Prop :=
  ∀ centers : ι → Model,NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout

include hh in
/-- The realized post-pulse derivative and the full terminal increment
are read in a single window centered at the prescribed origin. All
positive orders through the registered grade use these two prices. -/
theorem funded_last_reference_jets (i : ι) (c y : Model)
    (observed : c+(terminalWidth:ℝ) • y∈tsupport (atlas.cutoff i))
    (start : Local) (hist : HistoryPrices) (lead tail bill column L upper lower : ℝ)
    (price : JetPrice i J charge hist bill) (rec : Receipt i J (U.patch i) charge hist lead tail)
    (old : PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width pulseWidth α αp
      L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (validWindow : (funded i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge))
    (covered : hist.Covers (funded i c start)) (j : ℕ) (order : j≤J) :
    ‖iteratedFDeriv ℝ (j+1) (nativePosition (Fout ∘ (pull i)) c terminalWidth) y‖ ≤
      ((terminalWidth:ℝ)/(pulseWidth:ℝ))^j*column+αt*bill := by
  let w := funded i c start
  have seen : y∈w.observations := observed
  have inside := validWindow.observed seen
  have visible := U.observes i observed
  have read := original_working_window_readings (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (a:=i)
    (window:=prepared i c start) (fund:=fun _ => fund) (paint:=fun _ => pulseWidth)
    refSmooth refImm regular ranged hs solve J (U.patch i) (U.patch_open i) (U.patch_target i)
    (fun _ => charge) hist lead tail rec rfl rfl rfl validWindow covered
  have cost := price ratios rp rt strength time lastLift w rfl validWindow covered
  have past : ContDiffOn ℝ ∞ (pre ∘ (pull i)) (U.patch i) :=
    old.post_smooth.congr (fun x hx => old.after.map_eq hx)
  have reg : ContDiffAt ℝ (j+1:ℕ) w.old y := by
    rw [read.2.2.1]
    exact centered_native_smooth _ c terminalWidth y
      ((past.contDiffAt ((U.patch_open i).mem_nhds visible)).of_le (by simp))
  have prior : ‖iteratedFDeriv ℝ (j+1) w.old y‖≤((terminalWidth:ℝ)/(pulseWidth:ℝ))^j*column := by
    rw [read.2.2.1]
    exact old.terminal_positive (U.patch_open i) terminalWidth c y visible j (by omega)
  exact final_native_jet_addition _ w.old w.Z w.domain w.observations y seen inside validWindow.openDomain
    _ j (J+1) (by omega) w.μ bill _ validWindow.μ_pos read.2.2.2.2.1 reg cost prior

include hh in
/-- The absolute unweighted second and third reference derivatives
are simultaneously bounded on every cutoff of this installed map. -/
theorem funded_last_native_reference (order : 2≤J) (L upper lower column bill lead tail : ℝ)
    (nn : 0≤column) (unit : (terminalWidth:ℝ)/(pulseWidth:ℝ)≤1)
    (oldQuarter : ((terminalWidth:ℝ)/(pulseWidth:ℝ))*column≤1/4) (newQuarter : αt*bill≤1/4)
    (hist : ι → HistoryPrices) (prices : ∀ i,JetPrice i J charge (hist i) bill)
    (receipts : ∀ i,Receipt i J (U.patch i) charge (hist i) lead tail)
    (prefixes : ∀ i,PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width
      pulseWidth α αp L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (windows : ∀ i c,∃ start : Local,
      (funded i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge) ∧
      (hist i).Covers (funded i c start)) :
    ∀ centers : ι → Model,NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout := by
  intro centers i y hy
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
  have second := estimate 1 (by omega)
  have third := estimate 2 (by omega)
  change _≤r^1*column+αt*bill at second
  change _≤r^2*column+αt*bill at third
  have sq : r^2*column≤r*column :=
    mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_of_le_one_right hr unit) nn
  have sumSmall : r*column+αt*bill≤(1/2:ℝ) := by linarith only [oldQuarter,newQuarter]
  exact ⟨second.trans (by simpa only [pow_one] using sumSmall),
    third.trans ((add_le_add_right sq _).trans sumSmall)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
