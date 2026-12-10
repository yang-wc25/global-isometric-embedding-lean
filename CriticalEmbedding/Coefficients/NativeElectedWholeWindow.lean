import CriticalEmbedding.Coefficients.NativeElectedWindowCoordinates
import CriticalEmbedding.Coefficients.NativeFundedShapePrices

/-! The chart ledger for the elected integer and its four physical
columns. Its six entries can be purchased before the graph, the
ordinary ratios and both late widths. The conclusion is validity of
the actual registered window on the original graph and its coverage by
that same ledger. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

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
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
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
open Endpoint CriticalEmbedding.SignedPencils.P04

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))

variable (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Table" t:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "Debit" o:arg p:arg t:arg s:arg => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "reference" => Debit (fun _ => 1) 1 1 1


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Split" => (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype


variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}

local notation "N" => criticalDim n
local notation "Rows" => physicalTerminalLabels reference
local notation "Win" => Window (Register n) Rows (Fin «D».beforePulse) (Fin 2) n N N

open CriticalEmbedding.Reference Installation.PolarGap Installation.FirstJetClass
open Installation.TerminalMetricBudget.InstalledPacket Installation.FiniteStageMetricBudget
open GlobalEmbedding.NormalPolar Incidence.ActualCopies

variable (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

variable (held : ℝ)
local notation "data" => innerPulseRecipe «D» raw z m ρ θ ds σ ε held weight
local notation "memWeak" => (fun (j : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) j x)
local notation "bounded" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unitWeak" => (And.left (And.right (And.right (And.right (And.right fields)))))

variable (h₇ : 7≤n) (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (U K : Set (CriticalEmbedding.E n))
  (J : ℕ) (upper lower price fund : ℝ)
local notation "pull" => (chart.symm : Model → M)
local notation "room" => inventory_target_size «D»
local notation "H₀" => terminalDebitChartData (Debit (fun _ => 1) 1 1 held) pull
local notation "fundPlan" => nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ H₀
local notation "invRate" => (2^(J+1)*price*GlobalEmbedding.Continuation.slowInverseMajorant
  ((ordinaryReserves upper lower («D».beforePulse+1)).2^2)⁻¹ (2^(J+1)*price^2) (J+1))

variable (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u) (hv : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (hi : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n:=n) f u)
  (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ)
local notation "v" => inventoryHeight «D» height
local notation "cols" => actualGraphColumns data f u v s hi door weak memWeak
local notation "F" => referenceGraph u v s
local notation "α" => (fun j : Fin «D».beforePulse => slope*(width j:ℝ))
local notation "up" => (slope*(p:ℝ))
local notation "run" => realize (n:=n) data cols F width α p up
local notation "prior" => run «D».beforePulse
local notation "valid" => actualGraphColumns_valid data f u v s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ := innerPulseRecipe «D» raw z m ρ θ ds σ ε held weight
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    hi door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => slope*(width i:ℝ)) p (slope*(p:ℝ))
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries data cols F width α p up valid doors «D».beforePulse
local notation "speed" => incomingPulseMark data cols F prior valid carry p
local notation "time" => fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x)
local notation "T" => terminalFourierChartData (Table time) pull
local notation "L" => fun x : M => LinearIsometry.comp (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (realizedTerminalSplit data f u v s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak width α p up doors x)
local notation "axisPhase" => (fun i : Ax => Fin.lastCases (Recipe.pulsePhase data) (Recipe.phase data) i)
local notation "size" => paidHistoryStrength «D» σ held (fun x => Subtype.val (speed x))
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "paid" => criticalHistoryColumns «D» h₇ cols
local notation "lastMap" => historyMap (n:=n) data paid physical width α p up («D».beforePulse+1)
local notation "preChart" => ordinaryPrefix (n:=n) (Recipe.inChart data chart) (InitialColumns.inChart cols chart)
  (F ∘ pull) width α «D».beforePulse
local notation "post" => pulseStep (n:=n) (Recipe.inChart data chart) (InitialColumns.inChart cols chart) preChart p up

variable {h₇ chart U K J upper lower price fund core copies held}
variable {u height s hu hv hi door width p e slope cap doors}

private theorem shrink_observations {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {r : Installation.FiniteInstallationFamily.Scale} {U K S : Set Model} {f : Model → Y} {C : ℝ} (small : S⊆K) (h : JetBudget J r U K f C) :
    JetBudget J r U S f C := ⟨h.1,h.2.1,fun i hi y hy => h.2.2 i hi y (small hy)⟩

/-- Test the three genuine derivative bills on the fixed chart
support. All receiver sizes and covectors use the same nonconstant
pulse mark as the actual graph. -/
def ElectedChartBills (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ)
    (slot : ℝ) (cov : Ev → ℝ) (initial : ℝ) : Prop :=
  let D' := terminalDebitChartData (Debit o pr tr held) pull
  let P' := nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ D'
  let packet := carriedMainPacket T D' (fun y => L (pull y)) id
  let axes := fun i y => terminalNamedAxis (L (pull y)) i
  let sizes := receivingScale D' axes (fun i => size i ∘ pull)
  let recv := receivingFirst D' (fun i => fderiv ℝ ((fun x => Φ x i) ∘ pull))
  (∀ i : P'.Entry,JetBudget (J+1) p U K (P'.slowCharge (packet.amplitude sizes) i) fund) ∧
  (∀ i : P'.Entry,∀ y∈K,|P'.slowCharge (packet.amplitude sizes) i y|≤initial) ∧
  (∀ (i : OldLine n) (tag : Bool × Fin 2),JetBudget (J+1) p U K
    (fun y => blockIndexIsometry room (post.read (fun x => graphHorizontalReader («D».beforePulse+1)
      (horizontalPolarReader f u door (pull x)) (if tag.1 then T.sinAccel i x tag.2 else T.cosAccel i x tag.2)) y)) slot) ∧
  ∀ i,JetBudget (J+1) p U K (packet.paidCovector P' sizes recv i) (cov i)

/-- A single starting window records the price fields before alignment
at the chosen center. Its installed version uses the true late
Fourier table and the complete original funded invoice. -/
def ElectedChartInstallation (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : Model) : Prop :=
  ∃ start : Win,
    let equipped := {start with t:=(e:ℝ)/(p:ℝ),eOld:=cap}
    let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
    let reg₀ := withRegisteredNativeInvoice («N»:=N) «D» (Debit o pr tr held) z m raw ε ψ pull aligned
      (fun _ => fund) (fun _ => p)
    let w := withNativeTangentLift (carriedTerminalWindow T (terminalDebitChartData (Debit o pr tr held) pull)
      (fun y => L (pull y)) id id (fun i => axisPhase i ∘ pull) (fun i => size i ∘ pull) (lastMap ∘ pull) reg₀)
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w

/-- Retain the seven physical packet bounds on the same installed starting window. -/
def ElectedShapeChartInstallation (fees : FundedShapeCaps) (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : Model) : Prop :=
  ∃ start : Win,
    let equipped := {start with t:=(e:ℝ)/(p:ℝ),eOld:=cap}
    let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
    let reg₀ := withRegisteredNativeInvoice («N»:=N) «D» (Debit o pr tr held) z m raw ε ψ pull aligned
      (fun _ => fund) (fun _ => p)
    let w := withNativeTangentLift (carriedTerminalWindow T (terminalDebitChartData (Debit o pr tr held) pull)
      (fun y => L (pull y)) id id (fun i => axisPhase i ∘ pull) (fun i => size i ∘ pull) (lastMap ∘ pull) reg₀)
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w ∧ fees.Holds w

local notation "Bills" o:arg pr:arg tr:arg slot:arg cov:arg init:arg =>
  ElectedChartBills («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
    (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (h₇:=h₇)
    (hu:=hu) (hv:=hv) (doors:=doors) o pr tr slot cov init
local notation "Installed" o:arg pr:arg tr:arg init:arg hist:arg center:arg =>
  ElectedChartInstallation («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
    (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap) (h₇:=h₇)
    (hu:=hu) (hv:=hv) (doors:=doors) o pr tr init hist center

local notation "ShapeInstalled" fees:arg o:arg pr:arg tr:arg init:arg hist:arg center:arg =>
  ElectedShapeChartInstallation («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
    (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap) (h₇:=h₇)
    (hu:=hu) (hv:=hv) (doors:=doors) fees o pr tr init hist center

/-- Purchase the six history prices before all three frequency ratios,
the responding graph, any chart center and all widths. The supplied
jet estimates are for the physical functions on the original chart. -/
theorem elected_chart_component_book (h₇ : 7≤n) (chart : OpenPartialHomeomorph M Model)
    (he : chart∈IsManifold.maximalAtlas IM ∞ M) (U K : Set Model) (compact : IsCompact K)
    (opened : IsOpen U) (obs : K⊆U) (into : U⊆chart.target) (J : ℕ)
    (hr : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (inner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i)⊆Icc 0 1)
    (layer : ∀ i,tsupport (d i)⊆interior {x | σ i x=1} ∧ tsupport (σ i)⊆interior {x | ds i x=1})
    (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (held : ℝ) (hheld : 1≤held)
    (phase : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((Recipe.phase data) i)) (pulse : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Recipe.pulsePhase data))
    (upper lower price fund slot : ℝ) (positive : 0<lower) (priced : 0≤price) (pf : 0<fund)
    (cov : Ev → ℝ) :
    ∃ hist : HistoryPrices, ∃ fees : FundedShapeCaps, ∀ (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
      (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u)
      (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ), (p:ℝ)≤1 → 0<slope →
      ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        PrefixChartReadings data paid physical chart U J width p α up slope upper lower price cap →
        Bills o pr tr slot cov initial → (e:ℝ)/(p:ℝ)≤(1+fund)⁻¹ →
        (e:ℝ)≤p → (e:ℝ)≤1 → slope*(e:ℝ)≤1 → ∀ center : Model,ShapeInstalled fees o pr tr initial hist center := by
  classical
  let program := ClosedCopyPrograms.partitions (I:=IM) «D».name core d ds copies
  have available := indexed_funded_chart_window «D» (inventory_target_size «D») z m raw hr ρ sf θ d ds σ
    hsf hds hd outer inner layer program.choose (fun i => (program.choose_spec i).1) code C ε held hheld
    weight f inj weak memWeak bounded unitWeak chart he K U compact opened obs into H₀ J upper lower price positive priced
    firsts phase pulse (fun _ => fund) (fun _ => pf)
  obtain ⟨coef,_,proj,_,mask,act⟩ := available
  let slots := fun (_ : ↥(H₀).residual) (_ : Bool × Fin 2) => slot
  let hist := explicitWindowPrices H₀ J «D».beforePulse N mask coef proj price invRate slots cov
  let fees := FundedShapeCaps.ofNative H₀ J «D».beforePulse N mask proj price invRate slots cov
  refine ⟨hist,fees,?_⟩
  intro o pr tr initial u height s hu hv hi door width p e slope cap hp hs doors chartPaid bill ratio below narrow heightSmall center
  let D' := terminalDebitChartData (Debit o pr tr held) pull
  let P' := nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ H₀
  let mainPrice := nativeMainPrices H₀ p mask slots price proj J N «D».beforePulse
  let base : Win := fundedChartWindow (Reg:=Register n) P' center e U K
    (slope*(e:ℝ)) ((e:ℝ)/(p:ℝ)) held cap price mainPrice
    (nativeTangentPrices (n:=n) p cov invRate) coef (fun _ => fund) p J
  have read := (critical_prefix_chart_readings «D» h₇ data cols u height s chart U J width p α up slope upper lower price cap).mp chartPaid
  have hsize := inner_history_chart_fields («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
    (ε:=ε) (ds:=ds) (σ:=σ) (weight:=weight) held pull cols F prior p valid carry
  have axial (i : Ax) : (fun x => Φ x i) = axisPhase i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last] <;> rfl
    · simp only [Fin.lastCases_castSucc] <;> rfl
  have phi : (fun i => axisPhase i ∘ pull)=terminalHistoryPhase data pull := by
    simpa only [←axial] using hsize.1
  have old := critical_chart_last_physical («D»:=«D») h₇ data cols u height s width α p up pull
  let A := fun y => terminalNamedAxis (L (pull y))
  let L₀ := fun y => (blockIndexIsometry room).toLinearIsometry.comp
    (realizedTerminalSplit data f u v s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak
      width α p up doors (pull y))
  have pl : (fun y => L (pull y))=L₀ := by rw [inventoryGraphCoordinates_index] <;> rfl
  let Pkt := carriedMainPacket T H₀ (fun y => L (pull y)) id
  let V := receivingScale H₀ (fun i y => A y i) (fun i => size i ∘ pull)
  let actualRecv := receivingFirst H₀ (fun i => fderiv ℝ ((fun x => Φ x i) ∘ pull))
  change (∀ i : P'.Entry,JetBudget (J+1) p U K (P'.slowCharge (Pkt.amplitude V) i) fund) ∧
    (∀ i : P'.Entry,∀ y∈K,|P'.slowCharge (Pkt.amplitude V) i y|≤initial) ∧ _ ∧
    (∀ i,JetBudget (J+1) p U K (Pkt.paidCovector P' V actualRecv i) (cov i)) at bill
  have paid' := act slots cov (fun _ => initial) u v s hu (inventoryHeight_smooth «D» hv) hi door T
    width p slope cap hp hs doors read
  rw [←pl,←hsize.2,←phi] at paid'
  have settled₀ := paid' bill.1 bill.2.1 center e (fun _ => ratio) below narrow heightSmall
  have covered : fees.Holds base := FundedShapeCaps.ofNative_holds H₀ J «D».beforePulse N mask proj price invRate
    slots cov p base rfl rfl (fun _ => rfl)
  let actual := withNativeTangentLift (carriedTerminalWindow T D' (fun y => L (pull y)) id id
    (fun i => axisPhase i ∘ pull) (fun i => size i ∘ pull) (lastMap ∘ pull) base)
  have pair : actual.Valid J K U (fun _ => initial) ∧ hist.Covers actual := by
    dsimp only [actual]
    rw [old]
    have obsK : ∀ y∈base.point '' base.observations,y∈K := by rintro _ ⟨y,hy,rfl⟩; exact hy
    apply settled₀
    · intro i tag
      exact shrink_observations obsK (bill.2.2.1 i.val tag)
    · intro i
      have rr := shrink_observations obsK (bill.2.2.2 i)
      simpa only [actualRecv,axial] using rr
  exact ⟨base,pair.1,pair.2,covered⟩


/-- The metric-only form of the same chart election. -/
theorem elected_chart_installation_book (h₇ : 7≤n) (chart : OpenPartialHomeomorph M Model)
    (he : chart∈IsManifold.maximalAtlas IM ∞ M) (U K : Set Model) (compact : IsCompact K)
    (opened : IsOpen U) (obs : K⊆U) (into : U⊆chart.target) (J : ℕ)
    (hr : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (inner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i)⊆Icc 0 1)
    (layer : ∀ i,tsupport (d i)⊆interior {x | σ i x=1} ∧ tsupport (σ i)⊆interior {x | ds i x=1})
    (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (held : ℝ) (hheld : 1≤held)
    (phase : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((Recipe.phase data) i)) (pulse : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Recipe.pulsePhase data))
    (upper lower price fund slot : ℝ) (positive : 0<lower) (priced : 0≤price) (pf : 0<fund)
    (cov : Ev → ℝ) :
    ∃ hist : HistoryPrices,∀ (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
      (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u)
      (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ), (p:ℝ)≤1 → 0<slope →
      ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        PrefixChartReadings data paid physical chart U J width p α up slope upper lower price cap →
        Bills o pr tr slot cov initial → (e:ℝ)/(p:ℝ)≤(1+fund)⁻¹ →
        (e:ℝ)≤p → (e:ℝ)≤1 → slope*(e:ℝ)≤1 → ∀ center : Model,Installed o pr tr initial hist center := by
  obtain ⟨hist,fees,buy⟩ := elected_chart_component_book («D»:=«D») (seed:=seed) (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) h₇ chart he U K compact opened obs into J hr inj
    hsf hds hd outer inner layer core copies firsts held hheld phase pulse upper lower price fund slot
    positive priced pf cov
  refine ⟨hist,?_⟩
  intro o pr tr initial u height s hu hv hi door width p e slope cap hp hs doors chartPaid bill ratio below narrow small center
  obtain ⟨start,ok₀,covered,_⟩ := buy o pr tr initial u height s hu hv hi door width p e slope cap hp hs
    doors chartPaid bill ratio below narrow small center
  exact ⟨start,ok₀,covered⟩

#print axioms elected_chart_installation_book
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
