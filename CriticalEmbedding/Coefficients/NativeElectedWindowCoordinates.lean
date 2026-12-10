import CriticalEmbedding.Coefficients.NativeCriticalWindowValidity
import CriticalEmbedding.Coefficients.NativeFundedCovectorPrices
import CriticalEmbedding.Coefficients.NativeFundedPrefixElection

/-! Identify the early menu, integer rows, pulse readings and price data
with the terminal window of the responding graph. The ordinary and pulse
ratios may be chosen after the prices. -/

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

/-- Only the three frequency ratios vary. In particular this
identifies the two finite label types, including their private copies. -/
theorem elected_chart_ratios (pull : Model → M) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ) :
    terminalDebitChartData (Debit o p t s) pull =
      {terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull with
        ordinaryRatio := o, pulseRatio := p, terminalRatio := t} := rfl

/-- The same material amplitudes and codes are used by the native
payment program and the Fourier debit. -/
theorem elected_chart_menu (pull : Model → M) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ) :
    let H := terminalDebitChartData (Debit o p t s) pull
    nativeSiteMenu «D» (withNativeResidualMasks «D» H sf ds pull) d pull C
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))=H := rfl

/-- Registering the already elected Fourier table retains the original
four moved acceleration slots and all additive integer characters. -/
theorem elected_chart_rows (pull : Model → M) (pulse : M → Pulse) :
    let T := terminalFourierChartData (Table pulse) pull
    registeredTerminalFourier «D» T z raw pull=T := rfl

/-- Insertion of the actual terminal ratio does not change the charged
event or its copy partition. -/
theorem elected_chart_plan (pull : Model → M) (ψ : Group → Fin 2 → M → ℝ)
    (o : Fin «D».beforePulse → ℝ) (p t s : ℝ) :
    nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ (terminalDebitChartData (Debit o p t s) pull)=
      nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ (terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull) := rfl

/-- The actual whole window, including tangent position and all donor
columns, reads the early mask, named coordinates and integer phases.
The starting window carries the displayed ratios in either expression. -/
theorem elected_chart_working_window (pull : Model → M) (pulse : M → Pulse)
    (L : Split) (phase size : Ax → M → ℝ) (physical : M → Target)
    (ψ : Group → Fin 2 → M → ℝ) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ)
    (fund : ℝ) (r : Installation.FiniteInstallationFamily.Scale) (start : Win) :
    let Ha := terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull
    let H := terminalDebitChartData (Debit o p t s) pull
    let T := terminalFourierChartData (Table pulse) pull
    let plan := nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ Ha
    let base := {start with plan:=plan,amplitudePrice:=fun _ => fund,amplitudeWidth:=fun _ => r}
    let actual := withRegisteredNativeInvoice («N»:=N) «D» (Debit o p t s) z m raw ε ψ pull start
      (fun _ => fund) (fun _ => r)
    withNativeTangentLift (carriedTerminalWindow T H (fun y => L (pull y)) id id
      (fun i => phase i ∘ pull) (fun i => size i ∘ pull) (physical ∘ pull) actual)=
    withNativeTangentLift (carriedTerminalWindow T Ha (fun y => L (pull y)) id id
      (fun i => phase i ∘ pull) (fun i => size i ∘ pull) (physical ∘ pull) base) := rfl

/-- The six scalar prices charged to the history are fixed before
either the pulse or the terminal width is taken. -/
theorem elected_chart_price_book (pull : Model → M) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ)
    (J : ℕ) (mask coef : Rows → ℝ) (proj price inverse : ℝ)
    (slot : ↥(reference).residual → Bool × Fin 2 → ℝ) (cov : Ev → ℝ) :
    explicitWindowPrices (terminalDebitChartData (Debit o p t s) pull) J «D».beforePulse N
        mask coef proj price inverse slot cov =
      explicitWindowPrices (terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull) J «D».beforePulse N
        mask coef proj price inverse slot cov := rfl

/-- On an arbitrary realized graph the normalized radial value appearing
in each selected event is the last entry of the actual history strength. -/
theorem inner_history_chart_fields {horizontal : ℕ} (strength : ℝ) (pull : Model → M)
    (cols : InitialColumns M (horizontal+(«D».beforePulse+1)) «D».beforePulse 4)
    (F : M → CriticalEmbedding.E (horizontal+(«D».beforePulse+1)))
    (st : State M (horizontal+(«D».beforePulse+1))) (rp : Installation.FiniteInstallationFamily.Scale)
    (valid : cols.Valid (n:=n) (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) F)
    (carry : Carries (n:=n) F st) :
    let data := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let speed := incomingPulseMark data cols F st valid carry rp
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
      restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
    (fun i => (fun x => Φ x i) ∘ pull)=terminalHistoryPhase data pull ∧
      (fun i => paidHistoryStrength «D» σ strength (fun x => (speed x).val) i ∘ pull)=
        terminalHistoryStrength data cols st rp pull := by
  intro data speed Φ
  constructor
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [terminalHistoryPhase,Fin.lastCases_last] <;> rfl
    · simp only [terminalHistoryPhase,Fin.lastCases_castSucc] <;> rfl
  · funext i y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [paidHistoryStrength,terminalHistoryStrength,Fin.lastCases_last,Function.comp_apply]
      change (speed (pull y)).val=1*(speed (pull y)).val
      rw [one_mul]
    · simp only [paidHistoryStrength,terminalHistoryStrength,Fin.lastCases_castSucc,Function.comp_apply] <;> rfl

/-- The last physical field in the price theorem is the literal old map
accepted by the native critical-dimensional correction entrance. -/
theorem critical_chart_last_physical (h₇ : 7≤n) {k : ℕ} (data : Recipe M «D».beforePulse k)
    (cols : InitialColumns M ((2*n-1)+(«D».beforePulse+1)) «D».beforePulse k)
    (u : M → Amb) (v : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
    (r : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (α : Fin «D».beforePulse → ℝ) (rp : Installation.FiniteInstallationFamily.Scale) (a : ℝ) (pull : Model → M) :
    let paid := criticalHistoryColumns «D» h₇ cols
    let old := Reference.referenceGraph u (inventoryHeight «D» v) s
    let actual := Reference.criticalGraphCoordinates n h₇ ∘ Reference.referenceGraph u v s
    let j := «D».beforePulse+1
    (historyMap (n:=n) data paid actual r α rp a j ∘ pull)=
      fun y => blockIndexIsometry (inventory_target_size «D») ((realize (n:=n) data cols old r α rp a j).F (pull y)) := by
  intro paid old actual j
  funext y
  simpa only [Function.comp_apply,inventoryGraphCoordinates_index «D» h₇] using
    congrFun (critical_history_map «D» h₇ data cols u v s r α rp a j) (pull y)

#print axioms elected_chart_working_window
#print axioms inner_history_chart_fields
#print axioms critical_chart_last_physical

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
