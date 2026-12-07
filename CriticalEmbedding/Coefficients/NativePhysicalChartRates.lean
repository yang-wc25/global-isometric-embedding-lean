import CriticalEmbedding.Coefficients.NativeBufferedWindowBook

/-! Move the funded window between the two expressions for the actual
positive widths. This transports the door, normalized incoming mark,
paid terminal split, source position and both chart estimates together. -/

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
open Installation.FiniteInstallationFamily
open Endpoint CriticalEmbedding.SignedPencils.P04

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin (D.beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord₄ Radius B) (q : Raw)
local notation "Table" t => electedFourierTable D raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "Debit" o p t s => electedInnerDebit D raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Split" => (∀ x : M,WithLp 2 (CriticalEmbedding.E (D.beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype


variable {D raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}

local notation "N" => criticalDim n
local notation "Rows" => physicalTerminalLabels reference
local notation "Win" => Window (Register n) Rows (Fin D.beforePulse) (Fin 2) n N N


open CriticalEmbedding.Reference Installation.PolarGap Installation.FirstJetClass
open Installation.TerminalMetricBudget.InstalledPacket Installation.FiniteStageMetricBudget
open GlobalEmbedding.NormalPolar

variable (core : Site → Set M) (copies : ClosedCopyPrograms D.name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Φ" => solvedScalarFamily (nativeMeasuring D) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x) ε

variable (held : ℝ)
local notation "data" => innerPulseRecipe D raw z m ρ θ ds σ ε held weight
local notation "memWeak" => (fun (j : Fin 4) (x : M) _ => fields.2.2.2.1 j x)
local notation "bounded" => (fun i x => (fields.2.1 i x).2)
local notation "unitWeak" => fields.2.2.2.2.1

variable (h₇ : 7≤n) (chart : OpenPartialHomeomorph M Model) (U K : Set Model)
  (J : ℕ) (upper lower price fund : ℝ)
local notation "pull" => (chart.symm : Model → M)
local notation "room" => inventory_target_size D h₇
local notation "H₀" => terminalDebitChartData (Debit (fun _ => 1) 1 1 held) pull
local notation "fundPlan" => nativeInvoicePlan (N:=N) D z m raw pull ε ψ H₀
local notation "invRate" => (2^(J+1)*price*GlobalEmbedding.Continuation.slowInverseMajorant
  ((ordinaryReserves upper lower (D.beforePulse+1)).2^2)⁻¹ (2^(J+1)*price^2) (J+1))

variable (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u)
  (width : Fin D.beforePulse → Scale) (p e : Scale) (slope cap : ℝ)
local notation "v" => inventoryHeight D height
local notation "cols" => actualGraphColumns data f u v s hi door weak memWeak
local notation "F" => referenceGraph u v s
local notation "α" => (fun j : Fin D.beforePulse => slope*(width j:ℝ))
local notation "up" => (slope*(p:ℝ))
local notation "run" => realize (n:=n) data cols F width α p up
local notation "prior" => run D.beforePulse
local notation "valid" => actualGraphColumns_valid data f u v s hu (inventoryHeight_smooth D hv) hi door weak memWeak bounded unitWeak
variable (doors : ∀ j≤D.beforePulse, ProjectionDoor (n:=n) (run j).F (run (j+1)).F)
local notation "carry" => realize_carries data cols F width α p up valid doors D.beforePulse
local notation "speed" => incomingPulseMark data cols F prior valid carry p
local notation "time" => fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x)
local notation "T" => terminalFourierChartData (Table time) pull
local notation "L" => fun x : M => (inventoryGraphCoordinates D h₇).toLinearIsometry.comp
  (realizedTerminalSplit data f u v s hu (inventoryHeight_smooth D hv) hi door weak memWeak bounded unitWeak width α p up doors x)
local notation "axisPhase" => (fun i : Ax => Fin.lastCases (data).pulsePhase (data).phase i)
local notation "size" => paidHistoryStrength D σ held (fun x => (speed x).val)
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "paid" => criticalHistoryColumns D h₇ cols
local notation "lastMap" => historyMap (n:=n) data paid physical width α p up (D.beforePulse+1)
local notation "preChart" => ordinaryPrefix (n:=n) (data.inChart chart) (cols.inChart chart)
  (F ∘ pull) width α D.beforePulse
local notation "post" => pulseStep (n:=n) (data.inChart chart) (cols.inChart chart) preChart p up

variable {h₇ chart U K J upper lower price fund core copies held}
variable {u height s hu hv hi door width p e slope cap doors}


variable (amount : Fin D.beforePulse → ℝ) (pulseAmount terminalAmount ratio : ℝ)
local notation "stage" => realize (n:=n) data cols F width amount p pulseAmount
variable (doorAt : ∀ j≤D.beforePulse, ProjectionDoor (n:=n) (stage j).F (stage (j+1)).F)
local notation "beforePulse" => stage D.beforePulse
local notation "carryAt" => realize_carries data cols F width amount p pulseAmount valid doorAt D.beforePulse
local notation "pulseAt" => incomingPulseMark data cols F beforePulse valid carryAt p
local notation "atTime" => fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulseAt x)
local notation "tableAt" => terminalFourierChartData (Table atTime) pull
local notation "LAt" => fun x : M => (inventoryGraphCoordinates D h₇).toLinearIsometry.comp
  (realizedTerminalSplit data f u v s hu (inventoryHeight_smooth D hv) hi door weak memWeak bounded unitWeak
    width amount p pulseAmount doorAt x)
local notation "sizeAt" => paidHistoryStrength D σ held (fun x => (pulseAt x).val)
local notation "lastAt" => historyMap (n:=n) data paid physical width amount p pulseAmount (D.beforePulse+1)

/-- Each of the four rates comes from the original ordinary, pulse and
terminal positive widths. The alignment is carried out before the
native invoice is installed, in exactly the order of the entry
theorem. -/
def ElectedChartAtRates (o : Fin D.beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : Model) : Prop :=
  ∃ start : Win,
    let equipped := {start with t:=ratio,eOld:=cap}
    let aligned := alignNativeWindow equipped center e terminalAmount held U K
    let register := withRegisteredNativeInvoice (N:=N) D (Debit o pr tr held) z m raw ε ψ pull aligned
      (fun _ => fund) (fun _ => p)
    let w := withNativeTangentLift (carriedTerminalWindow tableAt (terminalDebitChartData (Debit o pr tr held) pull)
      (fun y => LAt (pull y)) id id (fun i => axisPhase i ∘ pull) (fun i => sizeAt i ∘ pull) (lastAt ∘ pull) register)
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w

local notation "AtRates" => ElectedChartAtRates (D:=D) (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
  (held:=held) (h₇:=h₇) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap)
  (hu:=hu) (hv:=hv) amount pulseAmount terminalAmount ratio doorAt
local notation "NormedAt" ds => ElectedChartInstallation (D:=D) (seed:=seed) (spray:=spray) (q:=q)
  (core:=core) (copies:=copies) (held:=held) (h₇:=h₇) (chart:=chart) (K:=K) (U:=U) (J:=J)
  (fund:=fund) (e:=e) (cap:=cap) (hu:=hu) (hv:=hv) (doors:=ds)

theorem elected_chart_change_rates (slope : ℝ) (o : Fin D.beforePulse → ℝ) (pr tr initial : ℝ)
    (hist : HistoryPrices) (center : Model)
    (ha : amount=α) (hp : pulseAmount=up) (he : terminalAmount=slope*(e:ℝ))
    (hr : ratio=(e:ℝ)/(p:ℝ))
    (solve : ∀ ds : ∀ j≤D.beforePulse,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
      NormedAt ds o pr tr initial hist center) : AtRates o pr tr initial hist center := by
  subst amount
  subst pulseAmount
  subst terminalAmount
  subst ratio
  exact solve doorAt

/-- The four identities are derived from the native prefix, including
the last ratio when the retained material consists of an empty
ordinary family. -/
theorem paid_chart_rate_identities {ι : Type*} [Fintype ι] {atlas' : BufferedScalarAtlas ι n M} {m' k : ℕ}
    (U : PrefixChartCollars atlas' m')
    (data : Recipe M m' k) (bank : InitialColumns M (criticalDim n) m' k) (F : M → Target)
    (J : ℕ) (t : Fin (m'+1) → ℝ) (τ target A : ℝ) (base : Scale)
    (r : Fin m' → Scale) (p e : Scale) (paid : NativePrefixPayment U data bank F J t τ target A base r p e) :
    let L := A/(base:ℝ)
    (fun i : Fin m' => A*prefixRatio t i.castSucc)=(fun i => L*(r i:ℝ)) ∧
    A*prefixRatio t (Fin.last m')=L*(p:ℝ) ∧ A*totalRatio τ t=L*(e:ℝ) ∧ τ=(e:ℝ)/(p:ℝ) := by
  intro L
  have scale (x : ℝ) : A*x=L*((base:ℝ)*x) := by dsimp [L]; field_simp [base.property.ne'] <;> ring
  refine ⟨funext (fun i => ?_),?_,?_,?_⟩
  · rw [paid.ordinary_width]; exact scale _
  · rw [paid.pulse_width]; exact scale _
  · rw [paid.terminal_width]; exact scale _
  · rw [paid.terminal_to_pulse]; field_simp [p.property.ne'] <;> ring

#print axioms elected_chart_change_rates
#print axioms paid_chart_rate_identities
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
