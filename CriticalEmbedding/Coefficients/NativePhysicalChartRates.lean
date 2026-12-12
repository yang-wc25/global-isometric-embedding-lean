import CriticalEmbedding.Coefficients.NativePreterminalGramElection
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt

/-! Move the funded window between the two expressions for the actual
positive widths. This transports the door, normalized incoming mark,
paid terminal split, source position and both chart estimates together. -/

noncomputable section
set_option maxHeartbeats 4000000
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

open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable («D» : NativeInventory (𝓘(ℝ,(CriticalEmbedding.E n))) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily Endpoint Endpoint.InvoicePrimitives
open Incidence.ActualCopies DirectedMasterFunding

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))

variable (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B) (q : ((Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))))
local notation "Table" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "reference" => Debit (fun _ => 1) 1 1 1

local notation "Target" => CriticalEmbedding.E (criticalDim n)

private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (pj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j pj)) :=
  Fintype.ofFinite _

open CriticalEmbedding.Reference Installation.PolarGap Installation.FiniteStageMetricBudget
open GlobalEmbedding.NormalPolar

/-- Use the actual price and observation domains at the supplied center.
This alignment depends on no existence theorem for a window. -/
private abbrev rateAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {energySpray}
variable {core : RetainedSite n («D».beforePulse+1) → Set M}
  {copies : ClosedCopyPrograms «D».name core d ds}
  {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
  {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
  {hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
  {hv : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
  {hi : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x)}
  {door : ProjectionDoor (n:=n) f u}
  {width : Fin «D».beforePulse → FiniteInstallationFamily.Scale}
  {p e : FiniteInstallationFamily.Scale} {cap : ℝ}

local notation "axisOf" => (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
private abbrev rateRecipe (c : ℝ) : Recipe M «D».beforePulse 4 :=
  { (originalPulseRecipe «D» raw z m ρ θ ds ε c weight) with
    amplitude := fun i => physicalDonorWeight σ axisOf c i.castSucc }

local notation "rateData" => rateRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m)
  (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (weight:=weight) (σ:=σ) held
local notation "rateHeight" => inventoryHeight «D» height
local notation "rateGraph" => referenceGraph u rateHeight s
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "rateCols" => actualGraphColumns rateData f u rateHeight s hi door weak member₄
local notation "rateBound" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "rateUnit" => (And.left (And.right (And.right (And.right (And.right fields)))))
local notation "rateValid" => actualGraphColumns_valid rateData f u rateHeight s hu
  (inventoryHeight_smooth «D» hv) hi door weak member₄ rateBound rateUnit
local notation "rateWindow" => Window (Register n) (physicalTerminalLabels reference)
  (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)

variable (amount : Fin «D».beforePulse → ℝ) (pulseAmount terminalAmount ratio : ℝ)
variable (doorAt : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε held weight) with
        amplitude := fun i => physicalDonorWeight σ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          held i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    hi door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width amount p pulseAmount
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)

/-- The installed window for arbitrary rates. The input state and the
normal isometry are evaluated in the same recursion at these rates. -/
def chartWindowAtRates (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (center : Model)
    (start : rateWindow) : rateWindow :=
  let foot := (chart.symm : Model → M)
  let priorState := realize (n:=n) rateData rateCols rateGraph width amount p pulseAmount «D».beforePulse
  let carry := realize_carries rateData rateCols rateGraph width amount p pulseAmount rateValid doorAt «D».beforePulse
  let pulse := incomingPulseMark rateData rateCols rateGraph priorState rateValid carry p
  let table := terminalFourierChartData
    (Table (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))) foot
  let frame : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target :=
    fun x => LinearIsometry.comp
      (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
      (HistoryCoordinates.realizedTerminalSplit rateData f u rateHeight s hu (inventoryHeight_smooth «D» hv)
        hi door weak member₄ rateBound rateUnit width amount p pulseAmount doorAt x)
  let sizes : Ax → M → ℝ := fun i : Ax => Fin.lastCases (fun x => (pulse x).val)
    (fun j : Fin «D».beforePulse => physicalDonorWeight σ axisOf held j.castSucc) i
  let phases : Ax → M → ℝ := fun i : Ax => Fin.lastCases (rateData).pulsePhase (rateData).phase i
  let initial := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid := criticalHistoryColumns «D» h₇ rateCols
  let lastMap := historyMap (n:=n) rateData paid initial width amount p pulseAmount («D».beforePulse+1)
  let aligned := rateAlignment {start with t:=ratio,eOld:=cap} center e terminalAmount held U K
  let bill := withRegisteredNativeInvoice (N:=criticalDim n) «D» (Debit o pr tr held) z m raw ε
    (originalPaidCopyWeight core copies) foot aligned (fun _ => fund) (fun _ => p)
  jetWithNativeTangentLift (receiptCarriedWindow table (terminalDebitChartData (Debit o pr tr held) foot)
    (fun y => frame (foot y)) id id (fun i => phases i ∘ foot) (fun i => sizes i ∘ foot) (lastMap ∘ foot) bill)

def chartWindowAtRatesOfEnergy (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (center : Model)
    (start : rateWindow) : rateWindow :=
  let foot := (chart.symm : Model → M)
  let priorState := realize (n:=n) rateData rateCols rateGraph width amount p pulseAmount «D».beforePulse
  let carry := realize_carries rateData rateCols rateGraph width amount p pulseAmount rateValid doorAt «D».beforePulse
  let pulse := incomingPulseMark rateData rateCols rateGraph priorState rateValid carry p
  let table := terminalFourierChartData
    (TableEnergy (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))) foot
  let frame : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target :=
    fun x => LinearIsometry.comp
      (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
      (HistoryCoordinates.realizedTerminalSplit rateData f u rateHeight s hu (inventoryHeight_smooth «D» hv)
        hi door weak member₄ rateBound rateUnit width amount p pulseAmount doorAt x)
  let sizes : Ax → M → ℝ := fun i : Ax => Fin.lastCases (fun x => (pulse x).val)
    (fun j : Fin «D».beforePulse => physicalDonorWeight σ axisOf held j.castSucc) i
  let phases : Ax → M → ℝ := fun i : Ax => Fin.lastCases (rateData).pulsePhase (rateData).phase i
  let initial := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid := criticalHistoryColumns «D» h₇ rateCols
  let lastMap := historyMap (n:=n) rateData paid initial width amount p pulseAmount («D».beforePulse+1)
  let aligned := rateAlignment {start with t:=ratio,eOld:=cap} center e terminalAmount held U K
  let bill := withRegisteredNativeInvoice (N:=criticalDim n) «D» (Debit o pr tr held) z m raw ε
    (originalPaidCopyWeight core copies) foot aligned (fun _ => fund) (fun _ => p)
  jetWithNativeTangentLift (receiptCarriedWindow table (terminalDebitChartData (Debit o pr tr held) foot)
    (fun y => frame (foot y)) id id (fun i => phases i ∘ foot) (fun i => sizes i ∘ foot) (lastMap ∘ foot) bill)

local notation "RateWindowAt" => chartWindowAtRates («D»:=«D») (seed:=seed) (spray:=spray) (q:=q)
  (core:=core) (copies:=copies) (held:=held) (h₇:=h₇) (chart:=chart) (K:=K) (U:=U)
  (fund:=fund) (e:=e) (cap:=cap) (hu:=hu) (hv:=hv)
  (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (σ:=σ)
  (weight:=weight) (weak:=weak) (fields:=fields) (B:=B)
local notation "RateWindowAtEnergy" => chartWindowAtRatesOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q)
  (core:=core) (copies:=copies) (held:=held) (h₇:=h₇) (chart:=chart) (K:=K) (U:=U)
  (fund:=fund) (e:=e) (cap:=cap) (hu:=hu) (hv:=hv)
  (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (σ:=σ)
  (weight:=weight) (weak:=weak) (fields:=fields) (B:=B)

/-- All physical bounds refer to the same starting window. -/
def ElectedChartAtRates (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : Model) : Prop :=
  ∃ start : rateWindow,
    let w := RateWindowAt amount pulseAmount terminalAmount ratio doorAt o pr tr center start
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w

def ElectedChartAtRatesOfEnergy (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : Model) : Prop :=
  ∃ start : rateWindow,
    let w := RateWindowAtEnergy amount pulseAmount terminalAmount ratio doorAt o pr tr center start
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w

local notation "RateCondition" => ElectedChartAtRates («D»:=«D») (seed:=seed) (spray:=spray) (q:=q)
  (core:=core) (copies:=copies) (held:=held) (h₇:=h₇) (chart:=chart) (K:=K) (U:=U)
  (fund:=fund) (J:=J) (e:=e) (cap:=cap) (hu:=hu) (hv:=hv)
  (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (σ:=σ)
  (weight:=weight) (weak:=weak) (fields:=fields) (B:=B)
local notation "RateConditionEnergy" => ElectedChartAtRatesOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q)
  (core:=core) (copies:=copies) (held:=held) (h₇:=h₇) (chart:=chart) (K:=K) (U:=U)
  (fund:=fund) (J:=J) (e:=e) (cap:=cap) (hu:=hu) (hv:=hv)
  (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (σ:=σ)
  (weight:=weight) (weak:=weak) (fields:=fields) (B:=B)

/-- At normalized rates the hypothesis is the installed chart with
ordinary and pulse slopes equal to the common slope times their widths.
Substitution also transports the proof of every adjacent projection door. -/
theorem elected_chart_change_rates (slope : ℝ) (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
    (hist : HistoryPrices) (center : Model)
    (ha : amount=(fun j => slope*(width j:ℝ))) (hp : pulseAmount=slope*(p:ℝ))
    (he : terminalAmount=slope*(e:ℝ)) (hr : ratio=(e:ℝ)/(p:ℝ))
    (solve : ∀ ds' : ∀ j≤«D».beforePulse,
      let run := realize (n:=n) rateData rateCols rateGraph width (fun j => slope*(width j:ℝ)) p (slope*(p:ℝ))
      ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
      RateCondition (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) (slope*(e:ℝ)) ((e:ℝ)/(p:ℝ)) ds'
        o pr tr initial hist center) :
    RateCondition amount pulseAmount terminalAmount ratio doorAt o pr tr initial hist center := by
  subst amount
  subst pulseAmount
  subst terminalAmount
  subst ratio
  exact solve doorAt

theorem elected_chart_change_ratesOfEnergy (slope : ℝ) (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
    (hist : HistoryPrices) (center : Model)
    (ha : amount=(fun j => slope*(width j:ℝ))) (hp : pulseAmount=slope*(p:ℝ))
    (he : terminalAmount=slope*(e:ℝ)) (hr : ratio=(e:ℝ)/(p:ℝ))
    (solve : ∀ ds' : ∀ j≤«D».beforePulse,
      let run := realize (n:=n) rateData rateCols rateGraph width (fun j => slope*(width j:ℝ)) p (slope*(p:ℝ))
      ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
      RateConditionEnergy (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) (slope*(e:ℝ)) ((e:ℝ)/(p:ℝ)) ds'
        o pr tr initial hist center) :
    RateConditionEnergy amount pulseAmount terminalAmount ratio doorAt o pr tr initial hist center := by
  subst amount
  subst pulseAmount
  subst terminalAmount
  subst ratio
  exact solve doorAt

/-- The four identities are derived from the native prefix, including
the last ratio when the retained material consists of an empty
ordinary family. -/
theorem paid_chart_rate_identities {«ι» : Type*} [Fintype «ι»] {atlas' : BufferedScalarAtlas «ι» n M} {m' k : ℕ}
    (U : PrefixChartCollars atlas' m')
    (data : Recipe M m' k) (bank : InitialColumns M (criticalDim n) m' k) (F : M → Target)
    (J : ℕ) (t : Fin (m'+1) → ℝ) (τ target A : ℝ) (base : FiniteInstallationFamily.Scale)
    (r : Fin m' → FiniteInstallationFamily.Scale) (p e : FiniteInstallationFamily.Scale) (paid : NativePrefixPayment U data bank F J t τ target A base r p e) :
    let L := A/(base:ℝ)
    (fun i : Fin m' => A*prefixRatio t i.castSucc)=(fun i => L*(r i:ℝ)) ∧
    A*prefixRatio t (Fin.last m')=L*(p:ℝ) ∧ A*totalRatio τ t=L*(e:ℝ) ∧ τ=(e:ℝ)/(p:ℝ) := by
  intro L
  have scale (x : ℝ) : A*x=L*((base:ℝ)*x) := by
    dsimp only [L]
    rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  refine ⟨funext (fun i => ?_),?_,?_,?_⟩
  · rw [paid.ordinary_width]; exact scale _
  · rw [paid.pulse_width]; exact scale _
  · rw [paid.terminal_width]; exact scale _
  · rw [paid.terminal_to_pulse]
    field_simp [p.property.ne'] <;> ring

#print axioms elected_chart_change_rates
#print axioms paid_chart_rate_identities
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
