import CriticalEmbedding.Endpoint.NativeInstallationEntry
import CriticalEmbedding.Coefficients.NativePrefixHeightBudget
import CriticalEmbedding.Coefficients.NativePolarPayerIdentity
import CriticalEmbedding.Coefficients.NativePolarTerminalBudgets

noncomputable section

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff InnerProductSpace Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Convergence Convergence.Smoothing Installation.FirstJetClass Correction.Phase1 GlobalEmbedding.Offline
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

variable {n m k h : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold (IM n) ∞ M] [CompactSpace M] [T2Space M]

/-- Price all the consecutive changes of the vertical height from
relative bounds on the original full maps. The installed length and
each of its steps are the ones in the physical schedule. -/
theorem install_projected_history (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (normP : ‖P‖≤1)
    (data : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw last : M → Eu (criticalDim n)) (r : Fin m → Installation.FiniteInstallationFamily.Scale) (σ : Fin m → ℝ)
    (pulse : Installation.FiniteInstallationFamily.Scale) (μp : ℝ) (r₀ term : Installation.FiniteInstallationFamily.Scale) (μ A Kpre Kterm a cb db : ℝ)
    (hA : 0<A) (ha : 0<a) (np : 0≤Kpre) (nt : 0≤Kterm)
    (unit : (r₀:ℝ)≤1) (width : (term:ℝ)≤r₀) (μnn : 0≤μ) (slope : μ≤A)
    (e : «ι» → OpenPartialHomeomorph M (Eu n)) (U : «ι» → Set (Eu n))
    (he : ∀ i,e i∈IsManifold.maximalAtlas (IM n) ∞ M) (target : ∀ i,U i⊆(e i).target)
    (covers : ∀ x,∃ i,∃ y∈U i,(e i).symm y=x)
    (half : ∀ x v,|originalResidual g raw x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U i → ∀ v : Eu n,a*‖v‖≤‖fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z v‖) :
    let K := Kpre+Kterm
    let maps := historyMap (n:=n) data bank raw r σ pulse μp
    let pre := maps (m+1)
    let F := nativeInstalledHistory data bank raw r σ pulse μp last
    (((m+2:ℕ):ℝ)*(2*((2/a)*(K*A)))≤cb/2 ∧ ((m+2:ℕ):ℝ)*(2*(K*A))≤db/4) →
    (∀ j≤m+1,ContMDiff (IM n) (IM (criticalDim n)) ∞ (maps j)) →
    (∀ j≤m+1,∀ x,‖maps j x-raw x‖≤Kpre*A*(r₀:ℝ)) →
    (∀ j≤m+1,∀ i z,z∈U i → ‖fderiv ℝ (maps j ∘ ((e i).symm : Eu n → M)) z-
      fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤Kpre*A) →
    ContMDiff (IM n) (IM (criticalDim n)) ∞ last →
    (∀ x,‖(last-pre) x‖≤(term:ℝ)*μ*Kterm) →
    (∀ i z,z∈U i → ‖fderiv ℝ ((last-pre) ∘ ((e i).symm : Eu n → M)) z‖≤μ*Kterm) →
    ∃ I : FiniteInstallationTo g (P ∘ raw) P last (cb/2) (db/4),
      I.K=m+2 ∧ I.F=F ∧ I.U=(fun j => F (j+1)-F j) := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro K maps pre F paid reg val der lastReg lastVal lastDer
  have begins : F 0=raw := nativeInstalledHistory_first data bank raw r σ pulse μp last
  have atPre (j : ℕ) (hj : j≤m+1) : F j=maps j := if_pos hj
  have atEnd : F (m+2)=last := if_neg (by omega)
  have rawReg : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw := by
    rw [← begins,atPre 0 (Nat.zero_le _)]; exact reg _ (Nat.zero_le _)
  have regF (j : ℕ) (hj : j≤m+2) : ContMDiff (IM n) (IM (criticalDim n)) ∞ (F j) := by
    by_cases old : j≤m+1
    · rw [atPre j old]; exact reg j old
    · rw [show j=m+2 by omega,atEnd]; exact lastReg
  have lastPaid := terminal_prefix_combined_c1 raw pre last e he U target (reg (m+1) le_rfl) lastReg
    Kpre Kterm A μ nt μnn slope r₀ term width (val (m+1) le_rfl) (der (m+1) le_rfl) lastVal lastDer
  have preCost : Kpre*A≤K*A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right nt) hA.le
  have kn : 0≤K*A := mul_nonneg (add_nonneg np nt) hA.le
  have vals (j : ℕ) (hj : j≤m+2) (x : M) : ‖F j x-raw x‖≤K*A := by
    apply le_trans _ (mul_le_of_le_one_right kn unit)
    by_cases h : j≤m+1
    · rw [atPre j h]; exact (val j h x).trans (mul_le_mul_of_nonneg_right preCost r₀.property.le)
    · rw [show j=m+2 by omega,atEnd]; exact lastPaid.1 x
  have derivatives (j : ℕ) (hj : j≤m+2) :
      ∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (F j-raw) x‖≤(2/a)*(K*A) := by
    apply prefix_intrinsic_difference g raw (F j) rawReg (regF j hj) e he U target covers a (K*A) ha kn half floor
    intro i z hz
    by_cases h : j≤m+1
    · rw [atPre j h]; exact (der j h i z hz).trans preCost
    · rw [show j=m+2 by omega,atEnd]; exact lastPaid.2 i z hz
  have cert := native_finite_installation_of_prefixes g P
    normP F (m+2) raw begins _ _ _ _
    (mul_nonneg (div_nonneg (by norm_num) ha.le) kn) regF vals (paid).1 (paid).2 derivatives
  rw [atEnd] at cert
  exact cert

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

/-! Shape inputs of the particular terminal map and the material
window in which its displacement and genuine pre-pulse frame were paid. -/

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

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse


variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (_root_.CriticalEmbedding.Installation.SlowDebit.FourPartData.family (n := n) H₁ A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  _root_.CriticalEmbedding.Installation.TerminalFourierData.RowSeparation (Th τ) H₁ ∧ _root_.CriticalEmbedding.Installation.TerminalFourierData.install (Th τ) H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),_root_.CriticalEmbedding.Installation.TerminalFourierData.meanValue (n := n) (Th τ) H₁ a x v w=_root_.CriticalEmbedding.Installation.SlowDebit.FourPartData.family (n := n) H₁ a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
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
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (st j).F)
local notation "errs" => ActualMetricHistory.stageError moves rows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Installation.FiniteInstallationFamily.Recipe.pulsePhase innerData) (Installation.FiniteInstallationFamily.Recipe.phase innerData) i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i => ((atlas.chart i).symm : Model → M)
local notation "chartBill" i => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i win fund rad => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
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
  ElectedTerminalReceiptAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i y start => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i y start => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)


open SignedPencils.P04 Installation.TerminalShapeBudget
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "actualFrame" a i w => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) (Window.point w)
local notation "critValid" => Iff.mpr (critical_history_valid «D» h₇ innerData columns u height s) valid
local notation "critDoors" => Iff.mpr (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp) doors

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
  let T := terminalFourierChartData table (pull i)
  let axisForm := solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
    restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
  have paidFields := funded_payer_cutoff_on_support «D» z m raw sf d ds χ outer smooth layer
    partition.choose (fun g => (partition.choose_spec g).1) C code ε axisForm strength (fun x => (speed x).val)
    T base (atlas.chart i) (fun y => lastLift ((pull i) y)) (pre ∘ (pull i))
    (prepared i center start) (fun _ => fund) (fun _ => pulseWidth)
  have phases : (fun i' => (fun x => axisForm x i') ∘ (pull i))=(fun j => paidPhase j ∘ (pull i)) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.lastCases_last] <;> rfl
    · simp only [Fin.lastCases_castSucc] <;> rfl
  rw [phases] at paidFields
  exact paidFields points

include hh in
/-- The chart family used by the shape receipt is the one chosen for
the true incoming pulse, including its pulse phase, radial strength,
last critical map and complete transported frame. -/
theorem funded_reference_recipe_eq (i : «ι») (a : M) (center : Model) (start : Local) (V : Set Model) :
    let w := workingShapeWindow (funded i center start) V V
    recipeMaterialWindow w (pre ∘ (pull i)) (actualFrame a i w) (fun j => names.symm (.inl j))=w := by
  let windowStart := startAt i (prepared i center start) (fun _ => fund) (fun _ => pulseWidth)
  have fields₁ := inner_history_chart_fields («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
    (ds:=ds) (σ:=χ) (weight:=weight) strength (pull i) columns initial prior pulseWidth valid carry
  have phase : (fun j => paidPhase j ∘ (pull i))=terminalHistoryPhase innerData (pull i) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> rfl
  have h := measured_polar_window_is_recipe «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rooms names seeds
    width α pulseWidth αp doors a (pull i)
    (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i)) windowStart V V
  rw [←phase,←fields₁.2] at h
  exact h

private theorem localized_centered_smooth {i : «ι»} {F : M→Target} (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (center : Model) (e : Installation.FiniteInstallationFamily.Scale) {V : Set Model}
    (maps : MapsTo (fun y : Model => center+(e:ℝ) • y) V (atlas.chart i).target) :
    ContDiffOn ℝ ∞ (nativePosition (F ∘ (pull i)) center e) V := by
  let g := fun y : Model => center+(e:ℝ) • y
  have aff : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_id.const_smul (e : ℝ))
  have material : ContDiffOn ℝ ∞ (F ∘ (pull i)) (atlas.chart i).target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i))).contDiffOn
  exact (((material.comp aff.contDiffOn maps).sub contDiffOn_const).const_smul ((e : ℝ)⁻¹))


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
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (rateO : α=(fun j => L*(width j:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := innerData.inChart e
    let cb := paid.inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) x =>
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
      (fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2) w (actualFrame a i w)) := by
  intro i e cd cb Ω K w₀ V w axis past post rec reads axisPrice cutPrice
  have rpos := rooms.positive a
  have normRoom : K⊆Ω := Metric.closedBall_subset_ball (by linarith : rooms.radius a/8<rooms.radius a/4)
  have sub : Ω⊆U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4≤rooms.radius a by linarith) hx))).1
  have mapsK : MapsTo w₀.point V K := fun _ hx => Metric.ball_subset_closedBall hx
  have mapsO : MapsTo w₀.point V Ω := fun _ hy => normRoom (mapsK hy)
  have seen : V⊆w₀.observations := by
    intro y hy
    have hy' := mapsO hy
    have paid₀ := rooms.supported a (w₀.point y) (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4≤rooms.radius a by linarith) hy'))
    exact subset_tsupport _ (paid₀.2.1.trans_ne one_ne_zero)
  have openV : IsOpen V :=
    Metric.isOpen_ball.preimage (continuous_const.add (continuous_const.smul continuous_id))
  have smoothC := (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)).mono (sub.trans (U.patch_target i))
  have phasePaid := contMDiff_pi_module_iff.mp solve.2.1
  have φ (r : Fin bCount) : ContDiffOn ℝ ∞ (cd.phase r) Ω :=
    ((phasePaid r.castSucc).comp_contMDiffOn smoothC).contDiffOn
  have pulsePhaseSmooth : ContDiffOn ℝ ∞ cd.pulsePhase Ω :=
    ((phasePaid (Fin.last bCount)).comp_contMDiffOn smoothC).contDiffOn
  have cost := rec.2.2.2.1
  have cost₀ : JetBudget (j+2) nativeScale w₀.domain w₀.observations (w₀.μ⁻¹ • w₀.Z) divided :=
    ⟨cost.1.of_le (by exact_mod_cast (show j+2≤J+1 by omega)),cost.2.1,
      fun l hl y hy => cost.2.2 l (by omega) y hy⟩
  have dim : qFrame + n = criticalDim n :=
    (funded_frame_dimension pos names).trans
      ((congrArg (fun t : ℕ => (2*n-1)+t) (inventory_height_count «D»)).trans
        (Phase1Check.reference_inventory n h₇).1)
  have lowerReads := prefix_readings_in_room (reads.lower_order (show j≤J by omega)) sub
  have obsRoom : w.point '' w.observations⊆Ω := by
    rintro _ ⟨y,hy,rfl⟩
    exact mapsO hy
  have cut (r : Fin bCount) : JetBudget j pulseWidth Ω (w.point '' w.observations)
      (fraction r ∘ (e.symm : Model→M)) 2 := by
    have h := cutPrice r _ obsRoom
    exact ⟨h.1.of_le (by exact_mod_cast (show j≤J by omega)),h.2.1,fun l hl y hy => h.2.2 l (by omega) y hy⟩
  have ax (r : Fin qFrame) : ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧
      WeightedJetBound j pulseWidth Ω (post.read (axis r)) axes := by
    have h := axisPrice r
    exact ⟨h.1,h.2.1,fun l hl y hy => h.2.2 l (by omega) y hy⟩
  have plateau := funded_reference_payer_plateau (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    i center start regular outer layer (fun _ hy => U.patch_target i (rec.1.material hy))
  have fixed := funded_reference_recipe_eq (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (terminalWidth:=terminalWidth) (doors:=doors) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center start V
  have nativeSm := localized_centered_smooth (atlas:=atlas) (i:=i) smoothEnd center terminalWidth
    (fun x hx => U.patch_target i (sub (mapsO hx)))
  have use := funded_recipe_shape_inputs (J:=j) w₀ V (tsupport (atlas.cutoff i)) (U.patch i) K Ω
    (fun _ => charge) fees hist (original_window_lower_order rec.1 order) rec.2.2.1 rec.2.1
    openV seen sub mapsO mapsK names (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) fraction
    physical (seeds.critical a) paid.weak width pulseWidth L B₀ low hlow column divided axes 2
    e (atlas.smoothChart i) Metric.isOpen_ball (sub.trans (U.patch_target i)) oneP ratio hL rateT dim
    (fun r x => donorFraction_range χ ranged upperSiteLabel r.castSucc x) cost₀
  change Nonempty (ShapeInputs j K Ω _ _ w (measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) w.point))
  have same := seeds.critical_columns a
  dsimp only at use
  rw [←rateO,←rateP] at use
  have ok : (recipeInitialColumns names physical (seeds.critical a) paid.weak).Valid (n:=n) innerData physical := by
    rw [same]
    exact critValid
  have doorAt : ∀ l≤bCount,ProjectionDoor (n:=n)
      (realize innerData (recipeInitialColumns names physical (seeds.critical a) paid.weak)
        physical width α pulseWidth αp l).F
      (realize innerData (recipeInitialColumns names physical (seeds.critical a) paid.weak)
        physical width α pulseWidth αp (l+1)).F := by
    rw [same]
    exact critDoors
  have after := use ok doorAt
  unfold measuredPolarFrame at fixed ⊢
  refine ⟨after ?_ ?_ ?_ ?_ cut φ pulsePhaseSmooth (nativePosition (Fout ∘ (pull i)) center terminalWidth)
    ((w₀.scale:ℝ)⁻¹ • (Fout-pre) ((pull i) center)) rec.2.2.2.2.2.2.1 nativeSm⟩
  · simpa only [same] using lowerReads
  · simpa only [same] using fixed
  · intro r y hy
    exact plateau r y ⟨rec.1.observed (seen hy.1),hy.2⟩
  · simpa only [same] using ax

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
