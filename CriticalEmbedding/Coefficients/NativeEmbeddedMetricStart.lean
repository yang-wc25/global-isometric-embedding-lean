import CriticalEmbedding.Coefficients.NativeGaussianInstalledBlocks
import CriticalEmbedding.Coefficients.NativeBufferedGaussianHistory
import CriticalEmbedding.Coefficients.NativeNamedAnalyticWindow
import CriticalEmbedding.Coefficients.NativeFixedCopyFirsts

/-! The smooth embedded representative in the installed physical metric
block, with its projected height and actual finite-order tensor bound. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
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
open scoped AtlasParameterInstances
open DirectedMasterFunding CriticalEmbedding.Endpoint.InvoicePrimitives
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget.InstalledPacket

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open Installation.FiniteInstallationFamily Installation.TerminalMetricBudget Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem embeddedStartAmplitude {k : ℕ} {t : Fin (k+1) → ℝ} {τ a : ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ i, t i ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    let x := min a 1 / 2
    x ∈ Ioo (0:ℝ) a ∧ x * Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
  intro x
  have hmin : 0 < min a (1:ℝ) := lt_min ha zero_lt_one
  have hx : 0 < x := half_pos hmin
  have small : x ≤ 1 := (half_lt_self hmin).le.trans (min_le_right _ _)
  have ratio : Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
    unfold Installation.FiniteStageMetricBudget.totalRatio
    exact ⟨mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1),
      (mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2⟩
  exact ⟨⟨hx,(half_lt_self hmin).trans_le (min_le_left _ _)⟩,mul_pos hx ratio.1,
    (mul_le_of_le_one_right hx.le ratio.2).trans small⟩

end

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)) (u : M → (ReferenceAmbient n))

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁).family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family (n := n) a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (rawSmooth : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Convergence Convergence.Smoothing
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas)
local notation "bCount" => «D».beforePulse
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => Installation.FiniteStageMetricBudget.totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "Φ" => solvedScalarFamily (CriticalEmbedding.Endpoint.nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε


open Correction.Phase1 GlobalEmbedding.Offline
attribute [local instance 2000] _root_.finiteInstallationRiemannianTangentNorm
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
variable (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j) («guard» : ℝ) (hg : 0<«guard»)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic «guard» hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα «guard» hg
private abbrev embeddedFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ :=
  (b₀.block 0).grade
local notation "grade" => embeddedFirstOrder blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
variable (U : PrefixChartCollars atlas «D».beforePulse)
section
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) embeddedFormNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

private theorem embeddedTransportHeight {w₀ w₁ : M → CriticalEmbedding.E Q}
    {last : M → Target} {c₀ d₀ : ℝ} {steps₀ : ℕ} (same : w₀ = w₁)
    (installed : FiniteInstallationTo g w₀ (criticalHeightReadout n h₇) last c₀ d₀)
    (len : installed.K = steps₀+2) :
    ∃ I : FiniteInstallationTo g w₁ (criticalHeightReadout n h₇) last c₀ d₀, 2 ≤ I.K := by
  subst w₁
  refine ⟨installed,?_⟩
  rw [len]
  exact Nat.le_add_left 2 steps₀

/-- The original chart tensor, the initial state of block zero and the
vertical margins of the very same smooth closed embedding. -/
def EmbeddedMetricStart (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ)
    (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale) (slope₀ : ℝ) : Prop :=
  ContMDiff IM 𝓘(ℝ,Target) ∞ last ∧ Topology.IsClosedEmbedding last ∧
  (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
   Draft.heightMargins (criticalHeightReadout n h₇ ∘ last)
     (fun x y : M => (riemannianEDist IM x y).toReal) (cb₀/2) (db₀/2)) ∧
  (∃ I : FiniteInstallationTo g height₀ (criticalHeightReadout n h₇) last (cb₀/2) (db₀/4),2≤I.K) ∧
  ∀ centers : «ι» → Model,∃ narrow : (r₀:ℝ)≤1,
    (∀ i y,y∈atlas.observationSet centers r₀ i → ∀ j≤grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((r₀:ℝ)*slope₀) last
        (atlas.nativeCharts centers r₀ i)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers r₀ narrow blocks.block g last ((r₀:ℝ)*slope₀))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers r₀) 0
      (finiteExitCap atlas blocks analytic «guard» hg) «guard» 0 start₀ ∧
    CurrentPhysicalEllipticity g last ∧ (start₀).low atlas centers r₀=0 ∧ ‖(start₀).low atlas centers r₀‖<«guard»

end

local notation "StartAt" F:arg r:arg μ:arg =>
  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
    («guard»:=«guard») (hg:=hg) (fun x => s • height x) cb db F r μ

/-- The stored prefix and terminal maps in the priced history already
supply the immersed and separated representative of the metric class. -/
theorem OriginalCorrectionHeightHistory.embedded_start {held τ : ℝ} {t : Fin (bCount+1) → ℝ}
    {A fee η : ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family (n := n) A) A fee η u}
    (hist : OriginalCorrectionHeightHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα) («guard»:=«guard») (hg:=hg)
      U held τ t A fee η u pl)
    (bound : ℝ) (positive : 0<bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale),(r₀:ℝ)≤bound ∧ StartAt last r₀ (A*(termR τ t)) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine fun hd => ?_
  obtain ⟨base,within,small,rawTable,width,p,e,paid,doors,metric,geometry⟩ := hist bound positive
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  have installedBound := embeddedTransportHeight (g:=g) (h₇:=h₇) (steps₀:=bCount) exactHeight installed len
  exact ⟨_,e,paid.terminal_below_base.trans within,smooth,closed,margin,installedBound,metric⟩

/-- All requested absolute bounds are imposed after the initial
amplitude and graph have been selected. -/
def EmbeddedBlockStarts {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∃ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap ∧
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        EmbeddedMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          («guard»:=room) (hg:=positive) height₀ cb₀ db₀ F r μ

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

/-- The map at the end of the chosen history is the terminal map of its
own widths and projection doors. The material parameter is kept in that
history so that its Fourier table can still be inspected after a block is
purchased. -/
def InstalledRotationHistories : Prop :=
  ∃ cap>(0:ℝ), WeightMetricAllowance g atlas cap ∧
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j, ∃ (collar : PrefixChartCollars atlas bCount) (held τ : ℝ)
        (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb),
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
          ((debit held τ t).family (n := n) A) A fee η u,
        1 ≤ held ∧ τ∈Ioc (0:ℝ) 1 ∧ (∀ i,t i∈Ioc 0 1) ∧
        0<A ∧ 0<fee ∧ η∈Ioc (0:ℝ) (1/4) ∧ 0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧
        OriginalCorrectionHeightHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive) collar held τ t A fee η u pl ∧
        ∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale),(r:ℝ)≤bound ∧
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=allow) (hα:=hp)
            («guard»:=room) (hg:=positive) (fun x => s • height x) cb db F r (A*(termR τ t))

theorem elect_installed_rotation_histories
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    InstalledRotationHistories (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) := by
  classical
  obtain ⟨mc,hm,_,geom,_⟩ := exists_prepaid_weight_geometry g atlas
  refine ⟨mc,hm,geom,?_⟩
  intro request req room positive allow
  have hp := weightInitialAllowance_pos req hm
  -- Only the finite installation uses the small label and fibre universes.
  obtain ⟨collar,C,one,stages⟩ := elect_original_installed_correction_with_height
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive)
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer
    (finiteInstallationPaymentFirsts «D» (@firsts))
    hn hz solved prices mc geom (min_le_right _ _)
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,buy⟩ := stages C le_rfl
  let A := (min amax 1)/2
  have bounds := embeddedStartAmplitude hτ ht hmax
  have hA : A ∈ Ioo (0:ℝ) amax := bounds.1
  obtain ⟨η,hη,u,pl,history⟩ := buy A hA
  refine ⟨hp,collar,C,τ,t,A,fee,η,u,pl,one,hτ,ht,hA.1,hfee,hη,bounds.2.1,bounds.2.2,history,?_⟩
  intro bound hb
  exact OriginalCorrectionHeightHistory.embedded_start (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive) (U:=collar) history bound hb hdist

include hh seed spray q rawSmooth in
theorem elect_embedded_block_starts
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    EmbeddedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  obtain ⟨cap,pos,allow,buy⟩ := elect_installed_rotation_histories (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices hdist
  refine ⟨cap,pos,allow,?_⟩
  intro request req room positive budget
  obtain ⟨hp,_,_,τ,t,A,_,_,_,_,_,_,_,_,_,_,μpos,μunit,_,start⟩ := buy request req room positive
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨F,r,hr,installed⟩ := start bound hb
  exact ⟨F,r,A*(termR τ t),hr,μpos,μunit,installed⟩

include hh rawSmooth in
theorem GaussianMaterialProgram.to_embedded_starts (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (rotation : GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∃ (B' : M×ℝ → Arr) (live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B'),
    ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
      ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
        MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
        (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B' imm q sign y) ∧
        EmbeddedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  obtain ⟨_,_,B',_,_,_,_,_,live,pick⟩ := rotation
  refine ⟨B',live,?_⟩
  intro extra ae W op zero
  obtain ⟨q,hq,p,hit,test,groups,rot,unit,read,pair,gauss⟩ := pick extra ae W op zero
  refine ⟨q,hq,p,hit,test,groups,rot,pair,gauss,?_⟩
  exact elect_embedded_block_starts (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices hdist

include hh rawSmooth in
/-- The strong height history and its embedded terminal map use the
already selected material field and rotation. The complex pencil data
are read on that rotation before the same block history is spent. -/
theorem GaussianMaterialProgram.to_complex_embedded_starts (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
          ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B' imm q sign y) ∧
            (17*96 ≤ n → OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p) ∧
            EmbeddedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  obtain ⟨E,V,B',op,slab,sm,norm,comparison,live,pick⟩ := rotation
  refine ⟨E,V,B',op,slab,sm,norm,comparison,live,?_⟩
  intro extra ae W opened zero
  obtain ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both⟩ := pick extra ae W opened zero
  have charts (large : 17*96 ≤ n) := ElectedPulseGeometry.complex_charts_at_installed_rotation
    (rawSmooth := rawSmooth) imm geom large groups
  refine ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,charts,?_⟩
  exact elect_embedded_block_starts (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (blocks:=blocks) href imm inner hsf hds hd outer layer
    (@firsts) hn hz solved prices hdist

/-- The finite two-sign room prices and the purchased embedded metric starts
for the same material field, rotation, and pulse means. -/
def BufferedEmbeddedPencilProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
          ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) («ord»:=orderₚ) y) ∧
            (∀ order : ℕ,∃ r κ cap : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B' imm q p sign order r κ cap) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            InstalledRotationHistories (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
              (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)

theorem BufferedGaussianProgram.to_embedded_pencil_program (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (large : physicalSchurThreshold≤n) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    BufferedEmbeddedPencilProgram (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (seed:=seed) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (cb:=cb) (db:=db)
      (g₀:=g₀) (dist:=dist) (lim:=lim) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (blocks:=blocks) imm := by
  obtain ⟨E,V,B',op,slab,sm,norm,comparison,live,pick⟩ := rotation
  refine ⟨E,V,B',op,slab,sm,norm,comparison,live,?_⟩
  intro extra ae W opened zero
  obtain ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,rooms⟩ := pick extra ae W opened zero
  have hasGroup : 17*96≤n := (show 17*96≤1000000000000 by decide).trans
    (physicalSchurThreshold_spec large).1
  have charts := ElectedPulseGeometry.complex_charts_at_installed_rotation
    (rawSmooth := rawSmooth) imm geom hasGroup groups
  refine ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,rooms,charts,?_⟩
  exact elect_installed_rotation_histories (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (blocks:=blocks) href imm inner hsf hds hd outer layer
    (@firsts) hn hz solved prices hdist


/-- Keep the chosen integer tuple and its one pulse parameter through the
copy-first election, the finite Gaussian room purchase and the installed
height history. -/
theorem NamedBufferedGaussianGraphFiber.elect_embedded_pencil (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : (RetainedSite n («D».beforePulse+1)) → Set M) (d ds : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ),∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (CriticalEmbedding.Endpoint.nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedEmbeddedPencilProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (blocks:=blocks) imm := by
  classical
  intro raw' smoothRaw base'
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,copies,χ,code,inCode,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ := pick δ posδ J opened «near»
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  refine ⟨z,m,member,candidate,?_⟩
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,buffer,prices⟩,firsts⟩ := buy upper positive
  refine ⟨ε,interval,solved,geom,(@firsts),prices,?_⟩
  exact BufferedGaussianProgram.to_embedded_pencil_program (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (blocks:=blocks)
    href imm inner prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
    sites.layout.selector_plateau layer (@firsts) hn hz solved prices large geom buffer hdist

include hh in
theorem NamedGaussianGraphFiber.embedded_starts (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    EmbeddedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  have rawSmooth (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have pay := original_copy_firsts_and_election.{_,0,0} «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ 1
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨ε,interval,⟨solved,geom,rotation,prices⟩,firsts⟩ := pay 1 zero_lt_one
  obtain ⟨B',live,acquire⟩ := GaussianMaterialProgram.to_embedded_starts (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=rawSmooth) (core:=K) (copies:=copies) (blocks:=blocks) href imm inner prog.switch_smooth
    sites.layout.selector_smooth sites.layout.donor_smooth sites.layout.selector_plateau layer
    (@firsts) hn hz solved prices rotation hdist
  obtain ⟨q₀,_,p,_,_,groups,hrot,pair,both,starts⟩ :=
    acquire (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) univ isOpen_univ (mem_univ _)
  exact starts

include hh in
theorem GaussianGraphMaterialData.embedded_starts {F : M → Amb}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) F x)} (sm : ContMDiff IM 𝓘(ℝ,Amb) ∞ F)
    {regions : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : GaussianGraphMaterialData F imm g regions Nmin g₀ h₇ height s dist cb db lim)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    EmbeddedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,distance,old,ho,bank,hb,lib,num,t,original,basic,choose⟩ := material
  have room : 0<volume (univ : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  exact NamedGaussianGraphFiber.embedded_starts («D»:=«D») (seed:=seed) (C:=C) (b:=_) (g:=g)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=w) (weak:=weak) (fields:=fields) (hh:=hh) (blocks:=blocks)
    sm imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank lib num univ (choose univ room) hdist

#print axioms embeddedFirstOrder
#print axioms embeddedTransportHeight
#print axioms embeddedStartAmplitude
#print axioms EmbeddedMetricStart
#print axioms OriginalCorrectionHeightHistory.embedded_start
#print axioms EmbeddedBlockStarts
#print axioms InstalledRotationHistories
#print axioms elect_installed_rotation_histories
#print axioms elect_embedded_block_starts
#print axioms GaussianMaterialProgram.to_embedded_starts
#print axioms GaussianMaterialProgram.to_complex_embedded_starts
#print axioms BufferedEmbeddedPencilProgram
#print axioms BufferedGaussianProgram.to_embedded_pencil_program
#print axioms NamedBufferedGaussianGraphFiber.elect_embedded_pencil
#print axioms NamedGaussianGraphFiber.embedded_starts
#print axioms GaussianGraphMaterialData.embedded_starts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
