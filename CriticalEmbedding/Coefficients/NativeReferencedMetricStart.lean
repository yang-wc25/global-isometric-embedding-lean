import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart
import CriticalEmbedding.Coefficients.NativeFixedCopyFirsts
import CriticalEmbedding.Coefficients.NativeOriginalInstalledCorrection
import CriticalEmbedding.Coefficients.NativePrefixHeightBudget
import CriticalEmbedding.Convergence.PhysicalReferenceJetBudget
import CriticalEmbedding.Convergence.PhysicalStandardEllipticity
import CriticalEmbedding.Endpoint.ImmersedWeightEndpoint

/-! The embedded initial correction state with the two absolute
reference rows at its attained radius. The successful Gaussian
parameter is retained through the physical window election. -/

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

section OriginalGraphTables

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Reference CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open scoped ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) originalGraphTableFormSeminorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- One relative error tolerance is chosen before the map. The scale is then
chosen below the requested bound and works for every choice of chart centers. -/
private theorem original_graph_first_tables
    {n : ℕ} {M : Type*} {ι₀ : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype ι₀]
    (A : BufferedScalarAtlas ι₀ n M) (B : PhysicalTransferBlocks A) (g : Draft.Metric n M)
    (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ρ : ℝ) (hρ : 0 < ρ) :
    let h := installedQuarticAmplitude A B a ρ hρ
    let seed := installedQuarticAmplitude_spec A B a ha ρ hρ
    let p := PhysicalIterationState.first (n := n) (M := M) h seed.1 seed.2.1
    ∃ η : ℝ, 0 < η ∧ ∀ F : M → CriticalEmbedding.E (criticalDim n),
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F →
      (∀ x v, |originalResidual g F x v v| ≤ η * g.inner x v v) →
      ∀ bound : ℝ, 0 < bound → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ bound ∧
        (∀ c : ι₀ → CriticalEmbedding.E n, ∃ hs : (s : ℝ) ≤ 1,
          (∀ i y, y ∈ A.observationSet c s i → ∀ j ≤ (B.block 0).grade,
            ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((s : ℝ)*1) F
              (A.nativeCharts c s i)) y‖ ≤ h) ∧
          BlockEntrance (PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*1))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
            (finiteExitCap A B a ρ hρ) ρ 0 p ∧
          CurrentPhysicalEllipticity g F ∧ p.low A c s = 0 ∧ ‖p.low A c s‖ < ρ) ∧
        ∀ c : ι₀ → CriticalEmbedding.E n, NativeReferenceSecondThird A c s (1/2) F ∧
          ∀ i j, 2 ≤ j → j ≤ (B.block 1).grade → ∀ y ∈ A.observationSet c s i,
            (h^(B.block 0).ε)^(j-1) *
              ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F i)) y‖ ≤ 1/2 := by
  intro h seed p
  obtain ⟨K,hK,price⟩ := exists_initial_physical_metric_price A g
  have half : h ≤ 1/2 := by
    unfold h installedQuarticAmplitude physicalInitialAmplitude
    exact min_le_left _ _
  let η := min (1/2 : ℝ) (h / K^2)
  have hη : 0 < η := lt_min (by norm_num) (div_pos seed.1 (sq_pos_of_pos hK))
  refine ⟨η,hη,?_⟩
  intro F smooth relative bound hbound
  have elliptic : CurrentPhysicalEllipticity g F := by
    apply currentPhysicalEllipticity_of_relative
    intro x v
    have nn : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos x v hv).le
    exact (relative x v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nn)
  have paid : η * K^2 ≤ h := (le_div_iff₀ (sq_pos_of_pos hK)).mp (min_le_right _ _)
  have zeroth := price F 1 η h hη.le seed.1.le paid (by
    intro x v
    simpa only [one_pow,div_one] using relative x v)
  let J := max (B.block 0).grade (max 3 ((B.block 1).grade + 1))
  have grade₀ : (B.block 0).grade ≤ J := le_max_left _ _
  have grade₁ : (B.block 1).grade + 1 ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have three : 3 ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨r,hr,within,unit,serve⟩ := exists_radius_physicalBlockEntrance A B.block g F smooth
    1 h zero_lt_one seed.1 seed.2.1 (finiteExitCap A B a ρ hρ) ρ seed.2.2 J grade₀ zeroth bound hbound
  let s : {t : ℝ // 0 < t} := ⟨r,hr⟩
  have atScale (c : ι₀ → CriticalEmbedding.E n) := serve s le_rfl c unit
  refine ⟨s,within,?_,?_⟩
  · intro c
    have low : p.low A c s = 0 :=
      PhysicalIterationState.first_low A c s h seed.1 seed.2.1
    refine ⟨unit,?_,(atScale c).entrance,elliptic,low,?_⟩
    · exact fun i y hy j hj => (atScale c).tensor i y hy j (hj.trans grade₀)
    · rw [low,norm_zero]
      exact hρ
  · intro c
    have row (i : ι₀) (y : CriticalEmbedding.E n) (hy : y ∈ A.observationSet c s i)
        (k : ℕ) (hk : 2 ≤ k) (kJ : k ≤ J) :
        ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M))
          (c i) s) y‖ ≤ 1/2 := by
      have boundAt := (atScale c).referencePosition i y hy k hk kJ
      rw [div_one] at boundAt
      exact boundAt.trans half
    constructor
    · intro i y hy
      exact ⟨row i y hy 2 le_rfl ((show 2 ≤ 3 by decide).trans three),
        row i y hy 3 (by decide) three⟩
    · intro i j hj upper y hy
      have nonneg : 0 ≤ h^(B.block 0).ε := Real.rpow_nonneg seed.1.le _
      have small : h^(B.block 0).ε ≤ 1 :=
        Real.rpow_le_one seed.1.le seed.2.1.le (B.block 0).ε_pos.le
      rw [norm_iteratedFDeriv_fderiv,
        nativeReferenceMap_eq_centered_jet A c s F smooth i y hy (j+1) (by omega)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ nonneg small)).trans
        (row i y hy (j+1) (by omega) ((Nat.add_le_add_right upper 1).trans grade₁))

end OriginalGraphTables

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
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem referencedStartAmplitude {k : ℕ} {t : Fin (k+1) → ℝ} {τ a : ℝ}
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
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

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

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ))

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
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
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "StartAt" F:arg r:arg μ:arg =>
  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
    («guard»:=«guard») (hg:=hg) (fun x => s • height x) cb db F r μ

section
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem referencedTransportHeight {w₀ w₁ : M → CriticalEmbedding.E Q}
    {last : M → Target} {c₀ d₀ : ℝ} {steps₀ : ℕ} (same : w₀ = w₁)
    (installed : FiniteInstallationTo g w₀ (criticalHeightReadout n h₇) last c₀ d₀)
    (len : installed.K = steps₀+2) :
    ∃ I : FiniteInstallationTo g w₁ (criticalHeightReadout n h₇) last c₀ d₀, 2 ≤ I.K := by
  subst w₁
  exact ⟨installed,by rw [len]; exact Nat.le_add_left 2 steps₀⟩

end

/-- The stored prefix and terminal maps in the priced history already
supply the immersed and separated representative of the metric class. -/
theorem OriginalCorrectionReferenceHistory.embedded_reference_start {held τ : ℝ} {t : Fin (bCount+1) → ℝ}
    {A fee η : ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family (n := n) A) A fee η u}
    (hist : OriginalCorrectionReferenceHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα) («guard»:=«guard») (hg:=hg)
      U held τ t A fee η u pl)
    (gradePaid : 2≤(blocks.block 0).grade) (bound : ℝ) (positive : 0<bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale),(r₀:ℝ)≤bound ∧ StartAt last r₀ (A*(termR τ t)) ∧
      ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers r₀ (1/2) last := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine fun hd => ?_
  obtain ⟨base,within,small,rawTable,width,p,e,paid,doors,metric,geometry,reference⟩ := hist bound positive
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨_,e,paid.terminal_below_base.trans within,?_,reference gradePaid⟩
  have installedBound := referencedTransportHeight (g:=g) (h₇:=h₇) (steps₀:=bCount) exactHeight installed len
  exact ⟨smooth,closed,margin,installedBound,metric⟩

/-- All requested absolute bounds are imposed after the initial
amplitude and graph have been selected. -/
def ReferencedBlockStarts {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∀ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap →
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        EmbeddedMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          («guard»:=room) (hg:=positive) height₀ cb₀ db₀ F r μ ∧
        ∀ centers : ι₀ → CriticalEmbedding.E n,NativeReferenceSecondThird atlas₀ centers r (1/2) F

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y
set_option quotPrecheck true

private theorem referenceSmoothHeight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {height : M → V} {s : ℝ}
    (smooth : ContMDiff IM 𝓘(ℝ,V) ∞ (fun x => s • height x))
    (separates : Injective (fun x => s • height x)) :
    ContMDiff IM 𝓘(ℝ,V) ∞ height := by
  by_cases hs : s = 0
  · intro x
    have eq : height = fun _ : M => height x := by
      funext y
      exact congrArg height (show y = x from separates (by simp [hs]))
    rw [eq]
    exact (show ContMDiff IM 𝓘(ℝ,V) ∞ (fun _ : M => height x) from contMDiff_const) x
  · let L := s⁻¹ • ContinuousLinearMap.id ℝ V
    have back : L ∘ (fun x => s • height x) = height := by
      funext x
      change s⁻¹ • (s • height x) = height x
      rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    rw [← back]
    exact L.contMDiff.comp smooth

section
open GlobalEmbedding.NormalPolar

private theorem graphDebit_choose_amplitude {K limit tol : ℝ} (hK : 0 < K)
    (hlim : 0 < limit) (htol : 0 < tol) :
    ∃ A ∈ Ioo (0 : ℝ) limit, K * A ^ 2 ≤ tol / 2 := by
  let A := min (limit / 2) (min 1 ((tol / 2) / K))
  have hA : 0 < A :=
    lt_min (half_pos hlim) (lt_min zero_lt_one (div_pos (half_pos htol) hK))
  have small : A ≤ min 1 ((tol / 2) / K) := min_le_right _ _
  refine ⟨A, ⟨hA, (min_le_left _ _).trans_lt (half_lt_self hlim)⟩, ?_⟩
  have sqBound : A ^ 2 ≤ A := by
    rw [sq]
    exact mul_le_of_le_one_right hA.le (small.trans (min_le_left _ _))
  rw [mul_comm]
  exact (le_div_iff₀ hK).mp (sqBound.trans (small.trans (min_le_right _ _)))

private theorem graphDebit_diagonal {K A d r t t₀ tol : ℝ}
    (htol : 0 < tol) (paid : K * A ^ 2 ≤ tol / 2) (ht : 0 ≤ t) (smaller : t₀ ≤ t)
    (bill : |d| ≤ K * A ^ 2 * t) (err : 0 < r - d ∧ r - d < tol / 2 * t₀) :
    |r| ≤ tol * t := by
  have hd := abs_le.mp (bill.trans (mul_le_mul_of_nonneg_right paid ht))
  have upper := err.2.trans_le (mul_le_mul_of_nonneg_left smaller (half_pos htol).le)
  have nonneg := mul_nonneg htol.le ht
  exact abs_le.mpr ⟨by linarith only [hd.1,err.1,nonneg], by linarith only [hd.2,upper]⟩

/-- The tensor identity on the purchased graph recovers the height debit.
The comparison holds even when the nominated height scale is zero. -/
private theorem graphDebit_metric_le (u : M → Amb)
    (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u)
    (hh₀ : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (tensor : ∀ x v w, g.inner x v w - inducedMetric (I := IM) (criticalF u) x v w =
      g₀.inner x v w - inducedMetric (I := IM) u x v w)
    (x : M) (v : TangentSpace IM x) : g₀.inner x v v ≤ g.inner x v v := by
  have eq := tensor x v v
  let P := referenceGraph u height s
  have sm := contMDiff_referenceGraph hu hh₀ s
  change g.inner x v v -
    inducedMetric (I := IM) ((criticalGraphCoordinates n h₇).toLinearIsometry ∘ P) x v v =
      g₀.inner x v v - inducedMetric (I := IM) u x v v at eq
  rw [inducedMetric_linear_isometry _ (sm.mdifferentiableAt (by simp))] at eq
  change g.inner x v v - inducedMetric (I := IM) (referenceGraph u height s) x v v =
    g₀.inner x v v - inducedMetric (I := IM) u x v v at eq
  rw [inducedMetric_referenceGraph (hu.mdifferentiableAt (by simp))
    (hh₀.mdifferentiableAt (by simp))] at eq
  have nonneg : 0 ≤ inducedMetric (I := IM) height x v v := by
    change 0 ≤ inner ℝ (mvfderiv IM height x v) (mvfderiv IM height x v)
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  linarith only [eq, mul_nonneg (sq_nonneg s) nonneg]

/-- Choose the amplitude within the same price window and realize a small
original residual with the responding graph and its given height readout. -/
private theorem graphDebit_small_originalResidual
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ u : M → Amb,
      let F := criticalF u
      ContMDiff IM 𝓘(ℝ,Target) ∞ F ∧
      Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db ∧
      (∀ x v, |originalResidual g F x v v| ≤ tol * g.inner x v v) ∧
      ∀ x v, g₀.inner x v v ≤ g.inner x v v := by
  obtain ⟨K,A₀,c,hK,ha,_,budget,buy⟩ := (prices (fun _ => 1) 1 1 1 zero_lt_one).2
  obtain ⟨A,inside,paid⟩ := graphDebit_choose_amplitude hK ha htol
  obtain ⟨u,hu,_,_,_,_,_,smooth,_,_,margin,_,tensor,accuracy,_⟩ :=
    buy A inside (tol / 2) (half_pos htol)
  have read : criticalHeightReadout n h₇ ∘ (criticalF u) = (fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  have hh₀ : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := by
    apply referenceSmoothHeight (s := s)
    · rw [← read]
      exact (criticalHeightReadout n h₇).contMDiff.comp smooth
    · rw [← read]
      exact CriticalEmbedding.Reference.injective_of_heightMargins margin
  have smaller := graphDebit_metric_le (g := g) (g₀ := g₀) (h₇ := h₇)
    (height := height) (s := s) u hu hh₀ tensor
  refine ⟨u,smooth,margin,?_,smaller⟩
  intro x v
  change |g.inner x v v - inducedMetric (I := IM) (criticalF u) x v v| ≤ tol * g.inner x v v
  by_cases hv : v = 0
  · subst v
    simp
  · exact graphDebit_diagonal htol paid (g.pos x v hv).le (smaller x v)
      ((budget A).2 x v) (accuracy x v hv)

end

/-- Move the reference graph to the purchased graph in two equal horizontal
increments. The projection, its derivative and both charges are computed for
these increments. The terminal map is the graph from the same purchase. -/
private theorem purchased_graph_installation
    (refMap : M → Amb) {u : M → Amb}
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ (criticalF u))
    (height_margin : Draft.heightMargins (criticalHeightReadout n h₇ ∘ (criticalF u)) dist cb db)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist IM x y).toReal)) :
    (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
     Draft.heightMargins (criticalHeightReadout n h₇ ∘ (criticalF u))
       (fun x y : M => (riemannianEDist IM x y).toReal) (cb/2) (db/2)) ∧
    Topology.IsClosedEmbedding (criticalF u) ∧
    ∃ I : FiniteInstallationTo g (fun x => s • height x) (criticalHeightReadout n h₇)
      (criticalF u) (cb/2) (db/4), 2 ≤ I.K := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let P := criticalHeightReadout n h₇
  let first : M → Target := criticalF refMap
  let last : M → Target := criticalF u
  let inc (x : M) : Target := (1/2 : ℝ) • (last x - first x)
  let path (j : ℕ) (x : M) : Target := first x + j • inc x
  have originalHeight (x : M) : P (first x) = s • height x := criticalHeightReadout_graph h₇ refMap height s x
  have afterStep (x : M) : P (last x) = s • height x := criticalHeightReadout_graph h₇ u height s x
  have vanish (x : M) : P (inc x) = 0 := by
    unfold inc
    rw [map_smul, map_sub, afterStep, originalHeight, sub_self, smul_zero]
  have stepSum (x : M) : first x + (inc x + inc x) = last x := by
    have doubled : inc x + inc x = last x - first x := by
      exact Convex.combo_self (show (1/2 : ℝ) + 1/2 = 1 by norm_num) (last x - first x)
    rw [doubled, add_comm, sub_add_cancel]
  have projected : (fun y => P (inc y)) = (fun _ : M => (0 : CriticalEmbedding.E Q)) :=
    funext vanish
  have hc : 0 < cb := height_margin.1
  have hd : 0 < db := height_margin.2.1
  let cert : FiniteInstallationTo g (fun x => s • height x) P last (cb/2) (db/4) := {
    K := 2
    F := path
    U := fun _ => inc
    lip := fun _ => 0
    value := fun _ => 0
    rawHeight := by
      intro x
      change P (first x + (0 : ℕ) • inc x) = _
      rw [zero_smul, add_zero, originalHeight]
    installed := by
      funext x
      change first x + (2 : ℕ) • inc x = last x
      rw [two_smul ℕ]
      exact stepSum x
    step := by
      intro j _ x
      change first x + (j + 1) • inc x = first x + j • inc x + inc x
      rw [add_smul j 1 (inc x), one_smul, add_assoc]
    regular := by
      intro j _
      rw [projected]
      exact contMDiff_const
    derivativeBound := fun _ _ x => by
      rw [projected, mfderiv_const]
      exact norm_zero.le
    valueBound := by
      intro j _ x
      rw [vanish]
      exact norm_zero.le
    derivativeBudget := by
      simpa using (half_pos hc).le
    valueBudget := by
      simpa using (show 0 ≤ db/4 by positivity) }
  have margin : Draft.heightMargins (fun x => s • height x)
      (fun x y : M => (riemannianEDist IM x y).toReal) cb db := by
    have eq : P ∘ last = (fun x => s • height x) := funext afterStep
    rw [← eq]
    exact Eq.mp (congrArg (fun d' : M → M → ℝ => Draft.heightMargins (P ∘ last) d' cb db)
      hdist) height_margin
  obtain ⟨retained, closed⟩ := installed_projected_height g P (fun x => s • height x)
    last cb db cert smooth margin
  exact ⟨retained, closed, cert, le_rfl⟩

section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The price is uniform over the admissible amplitudes. First choose the
physical tolerance for this atlas, then purchase one graph. Only its viewing
radius changes when the absolute bound or the chart centers are varied. -/
theorem GraphDebitPrices.initial_table_graph
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∃ u : M → Amb, ∀ bound > (0 : ℝ),
      ∃ r : Installation.FiniteInstallationFamily.Scale, (r : ℝ) ≤ bound ∧
        StartAt (criticalF u) r 1 ∧
        ∀ centers : «ι» → Model, NativeReferenceSecondThird atlas centers r (1/2) (criticalF u) ∧
          ∀ i j, 2 ≤ j → j ≤ (blocks.block 1).grade → ∀ y ∈ atlas.observationSet centers r i,
            ((installedQuarticAmplitude atlas blocks analytic «guard» hg)^(blocks.block 0).ε)^(j-1) *
              ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas centers r (criticalF u) i)) y‖ ≤ 1/2 := by
  obtain ⟨tol,htol,scaleAt⟩ := original_graph_first_tables atlas blocks g analytic hα «guard» hg
  obtain ⟨u,smooth,margin,relative,_⟩ := graphDebit_small_originalResidual prices tol htol
  obtain ⟨kept,closed,installed⟩ := purchased_graph_installation (g:=g) (h₇:=h₇)
    (height:=height) (s:=s) f (u:=u) smooth margin hdist
  refine ⟨u,?_⟩
  intro bound hb
  obtain ⟨r,within,metric,refs⟩ := scaleAt (criticalF u) smooth relative bound hb
  exact ⟨r,within,⟨smooth,closed,kept,installed,metric⟩,refs⟩

end

include seed spray q rawSmooth in
private theorem elect_referenced_block_starts_at (gradePaid : 2≤(blocks.block 0).grade)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := by
    obtain ⟨K,A₀,c,_,ha,_,_,buy⟩ := (prices (fun _ => 1) 1 1 1 zero_lt_one).2
    obtain ⟨u,_,_,_,_,_,_,smooth,_,_,margin,_⟩ :=
      buy (A₀/2) ⟨half_pos ha,half_lt_self ha⟩ 1 zero_lt_one
    have read : criticalHeightReadout n h₇ ∘ (criticalF u) = (fun x => s • height x) :=
      funext (criticalHeightReadout_graph h₇ u height s)
    apply referenceSmoothHeight (s:=s)
    · rw [← read]
      exact (criticalHeightReadout n h₇).contMDiff.comp smooth
    · rw [← read]
      exact CriticalEmbedding.Reference.injective_of_heightMargins margin
  intro mc hm geom request req room positive allow
  have hp := weightInitialAllowance_pos req hm
  obtain ⟨collar,minimum,one,stages⟩ := elect_original_installed_correction_with_reference
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive)
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer (@firsts)
    hn hz solved prices mc geom (min_le_right _ _)
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,buy⟩ := stages minimum le_rfl
  let A := (min amax 1)/2
  have bounds := referencedStartAmplitude hτ ht hmax
  have hA : A ∈ Ioo (0:ℝ) amax := bounds.1
  obtain ⟨η,hη,u,pl,history⟩ := buy A hA
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨F,r,inBound,installed,refs⟩ := OriginalCorrectionReferenceHistory.embedded_reference_start
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp)
    («guard»:=room) (hg:=positive) (U:=collar) (held:=minimum) (τ:=τ) (t:=t)
    (A:=A) (fee:=fee) (η:=η) (u:=u) (pl:=pl) history gradePaid bound hb hdist
  exact ⟨F,r,A*(termR τ t),inBound,bounds.2.1,bounds.2.2,installed,refs⟩

theorem elect_referenced_block_starts (gradePaid : 2≤(blocks.block 0).grade)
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
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  intro cap hc _ request hreq room positive allow
  have hp : ∀ j, 0 < allow j := weightInitialAllowance_pos hreq hc
  obtain ⟨u,scaleAt⟩ := GraphDebitPrices.initial_table_graph
    (blocks:=blocks) (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive) prices hdist
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨r,within,start,refs⟩ := scaleAt bound hb
  exact ⟨criticalF u,r,1,within,zero_lt_one,le_rfl,start,fun c => (refs c).1⟩

theorem GaussianMaterialProgram.to_referenced_starts (gradePaid : 2≤(blocks.block 0).grade) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    ∃ (B' : M×ℝ → Arr) (live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B'),
    ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
      ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
        MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
        (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B' imm q sign y) ∧
        ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  obtain ⟨_,_,B',_,_,_,_,_,live,pick⟩ := rotation
  refine ⟨B',live,?_⟩
  intro extra ae W op zero
  obtain ⟨q,hq,p,hit,test,groups,rot,unit,read,pair,gauss⟩ := pick extra ae W op zero
  refine ⟨q,hq,p,hit,test,groups,rot,pair,gauss,?_⟩
  exact elect_referenced_block_starts (core:=core) (copies:=copies) (blocks:=blocks)
    gradePaid href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices hdist

theorem NamedGaussianGraphFiber.referenced_starts (gradePaid : 2≤(blocks.block 0).grade) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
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
  obtain ⟨_,_,B',_,_,_,_,_,live,pickG⟩ := rotation
  obtain ⟨q₀,_,p,_,_,groups,hrot,unit,read,pair,both⟩ :=
    pickG (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) univ isOpen_univ (mem_univ _)
  exact elect_referenced_block_starts_at (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=K) (copies:=copies) (blocks:=blocks) gradePaid href imm inner prog.switch_smooth
    sites.layout.selector_smooth sites.layout.donor_smooth sites.layout.selector_plateau layer
    (@firsts) hn hz solved prices hdist

theorem GaussianGraphMaterialData.referenced_starts (gradePaid : 2≤(blocks.block 0).grade) {F : M → Amb}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) F x)} (sm : ContMDiff IM 𝓘(ℝ,Amb) ∞ F)
    {regions : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : GaussianGraphMaterialData F imm g regions Nmin g₀ h₇ height s dist cb db lim)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,distance,old,ho,bank,hb,lib,num,t,original,basic,choose⟩ := material
  have room : 0<volume (univ : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  exact NamedGaussianGraphFiber.referenced_starts («D»:=«D») (seed:=seed) (C:=C) (b:=_) (g:=g)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=w) (weak:=weak) (fields:=fields) (blocks:=blocks)
    gradePaid sm imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank lib num univ (choose univ room) hdist

#print axioms GraphDebitPrices.initial_table_graph
#print axioms elect_referenced_block_starts_at
#print axioms referencedStartAmplitude
#print axioms referencedTransportHeight
#print axioms OriginalCorrectionReferenceHistory.embedded_reference_start
#print axioms ReferencedBlockStarts
#print axioms elect_referenced_block_starts
#print axioms GaussianMaterialProgram.to_referenced_starts
#print axioms NamedGaussianGraphFiber.referenced_starts
#print axioms GaussianGraphMaterialData.referenced_starts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
