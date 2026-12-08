import CriticalEmbedding.Endpoint.LocalConstruction
import CriticalEmbedding.Convergence.UniformPhysicalThresholds
import CriticalEmbedding.Convergence.PhysicalComparisonUnits
import CriticalEmbedding.Convergence.PhysicalQuarticContinuation
import CriticalEmbedding.Convergence.PhysicalEntryScale

/-!
# From the finite quartic return and its measured exits to the endpoint

The chart prices are elected at the order needed on a finite prolongation,
while the smoother itself stays at the current block order. The actual
normalized residual and the actual higher position derivatives define the
two tests. The native velocity and these tests use the same quartic update.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Correction.Phase1 Installation

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, X)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) exitSeriesFormSeminorm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

private theorem native_cutoff_covers (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (x : M) :
    ∃ i, x ∈ (A.nativeCharts c s i).source ∧ A.nativeCharts c s i x ∈ A.observationSet c s i := by
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  obtain ⟨i, hi⟩ := G.part.exists_pos_of_mem (mem_univ x)
  have hx : x ∈ tsupport (G.part i) := subset_tsupport _ hi.ne'
  have hone : G.cutoff i (G.chart i x) = 1 :=
    G.plateau i x hx (Metric.mem_ball_self G.radius_pos)
  exact ⟨i, G.subordinate i hx, subset_tsupport _ (hone.trans_ne one_ne_zero)⟩

local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The high observation prices of the elected physical block family also
price the low-order unsmoothed comparison at the endpoint. The kernel and
the declared comparison and velocity prices belong to that same family. -/
def physicalTransferBlocksOfExitFamily (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (observe : ∀ (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) r i z,
      z ∈ A.observationSet c s i → ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs)
        (b r) (b (r + 1)).grade (A.nativeCharts c s i) z) : PhysicalTransferBlocks A := by
  refine ⟨b, ?_⟩
  intro r c s hs g Fstar W U hstar hW hU μ h u v hμ hh hcap hu hu₁ hv ratio source i z hz ret k hk
  let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let e := A.nativeCharts c s i
  have hm : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades r, grades (r + 1)]
    exact physicalOutputGrade_mono r
  have corr := (transferCorrectionAt_iff_physicalPair A c s hs (b r)
    g Fstar W U μ h u v (mul_pos hu (Real.rpow_pos_of_pos hh _)) e z).mpr ret
  exact unsmoothedTransfer_full_jet T (b r) g Fstar W U hstar hW hU hμ hh hcap hu hu₁ hv ratio
    source e (T.maximal i) z ((T.regular i).2.2 hz)
    ((observe c s hs r i z hz).current T (b r) hm) corr k hk

/-- Native coordinates of the actual difference of two states. The physical
increment is μ times the spatially rescaled difference. Changing chart or
point never changes this physical map. -/
def movingGerm_of_physicalFiniteStep
    {A : BufferedScalarAtlas ι n M} {c : ι → E n} {s : {a : ℝ // 0 < a}}
    {hs : (s : ℝ) ≤ 1} {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {Fstar : M → E (criticalDim n)} {μ : ℝ} {β threshold : ℕ → ℝ} {ρ : ℝ} {r : ℕ}
    {p q : PhysicalIterationState (n := n) (M := M)}
    (op : PhysicalFiniteStep A c s hs b g Fstar ((s : ℝ) * μ) β threshold ρ r p q)
    (grades : ∀ j, (b j).grade = Convergence.Checks.outputGrade (blockExponent j)) (x : M) :
    MovingVelocityGerm A.chart A.observationBody (μ • ((s : ℝ) • p.move q)) s μ r p.amplitude
      (b r).velocityPrice (β r) x := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let selected := A.part.exists_pos_of_mem (mem_univ x)
  let i := selected.choose
  have hi : 0 < A.part i x := selected.choose_spec
  have hx : x ∈ tsupport (A.part i) := subset_tsupport _ hi.ne'
  have hsrc : x ∈ (A.chart i).source := A.subordinate i hx
  have hbody : x ∈ A.observationBody i := by
    have hone : A.cutoff i (A.chart i x) = 1 := A.plateau i x hx (Metric.mem_ball_self A.radius_pos)
    exact ⟨A.chart i x, subset_tsupport _ (hone.trans_ne one_ne_zero), (A.chart i).left_inv hsrc⟩
  let e := A.nativeCharts c s i
  have hxe : x ∈ e.source := hsrc
  have hone : atlas.cutoff i (e x) = 1 := atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
  have hz : e x ∈ A.observationSet c s i := subset_tsupport _ (hone.trans_ne one_ne_zero)
  let f := p.move q ∘ (e.symm : X → M)
  have hnorm : ‖f (e x)‖ ≤ (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ) := by
    simpa only [f, Function.comp_apply, e.left_inv hxe] using op.value x
  refine ⟨i, hbody, c i, f, e.target, e.open_target, e.map_source hxe,
    ((p.move_smooth q).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.maximal i))).contDiffOn,
    ?_, hnorm, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hxe] with y hy
    change μ • ((s : ℝ) • p.move q y) = ((s : ℝ) * μ) • p.move q (e.symm (e y))
    rw [e.left_inv hy, smul_smul, mul_comm μ]
  · intro k hk
    have paid := (op.correction i (e x) hz).2 k (by simpa only [grades] using hk)
    rw [op.outgoing] at paid
    have chart : (TransferAtlas.ofBufferedScalarAtlas A c s hs).chart i = e := rfl
    rw [chart] at paid
    change (p.amplitude ^ (blockExponent r + 2 * β r)) ^ k *
      ‖iteratedFDeriv ℝ k (fderiv ℝ f) (e x)‖ ≤ (b r).velocityPrice * p.amplitude ^ (2/5 : ℝ)
    simpa only [norm_iteratedFDeriv_fderiv,f] using paid

/-- The endpoint views the exact relation produced by the finite physical
theorem. The low coordinate and both scalar tests still concern the
dimensionless state and its actual original-metric observations. -/
def finiteExitSystem (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {a : ℝ // 0 < a})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : MetricData) (Fstar : M → V)
    (σ : ℝ) (β cap : ℕ → ℝ) (ρ : ℝ) : LocalCorrectionSystem State (A.JetSpace c s 0 3 V) where
  raw := PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ
  standard := PhysicalIterationStandard A c s hs b g Fstar σ
  amplitude := PhysicalIterationState.amplitude
  position := PhysicalIterationState.low A c s
  reference := 0
  cost := fun r ↦ (b r).velocityPrice
  cost_nonneg := fun r ↦ (b r).velocityPrice.property
  residual := physicalIterationResidual A c s hs b g Fstar σ
  placement := physicalIterationPlacement A c s hs b

/-- The cap is fixed before choosing spatial scales and centers. Choosing
the neutral centers and scale one in the transfer price is valid since all
native realizations have the same radius and the same moment price. -/
def finiteExitCap (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : ℕ → ℝ :=
  let c₀ : ι → X := fun _ ↦ 0
  let s₀ : {a : ℝ // 0 < a} := ⟨1, zero_lt_one⟩
  let uniform := physicalUniformThreshold A B.block analytic ρ hρ
  localConstructionCap (B.analyticCap c₀ s₀ le_rfl uniform)
    (fun r ↦ (B.block r).velocityPrice) (B.loss c₀ s₀ le_rfl) ρ hρ

theorem finiteExitCap_native (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    finiteExitCap A B analytic ρ hρ =
      localConstructionCap (B.analyticCap c s hs (physicalUniformThreshold A B.block analytic ρ hρ))
        (fun r ↦ (B.block r).velocityPrice) (B.loss c s hs) ρ hρ := rfl

theorem finiteExitCap_spec (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let cap := finiteExitCap A B analytic ρ hρ r
    0 < cap ∧ cap ≤ analytic r ∧ cap ≤ classPropagationThreshold T (B.block r) ∧
      cap ≤ physicalExitThreshold T (B.block r) := by
  intro T cap
  let α := physicalUniformThreshold A B.block analytic ρ hρ
  have uniform := physicalUniformThreshold_spec A B.block analytic ρ hρ ha
  have native := physicalUniformThreshold_native A B.block analytic ρ hρ c s hs r
  have hα (j : ℕ) : 0 < B.analyticCap c s hs α j :=
    lt_min (uniform j).1 (unsmoothedTransferThreshold_spec T _).1
  have spec := localConstructionCap_spec (B.analyticCap c s hs α) (fun j ↦ (B.block j).velocityPrice)
    (B.loss c s hs) ρ hρ hα r
  have h : cap ≤ α r := spec.2.1.trans (min_le_left _ _)
  exact ⟨spec.1, h.trans (uniform r).2.2.1, h.trans native.1, h.trans native.2⟩

/-- All remaining corrections are requested at an actual admissible finite
state. Each request is a four-field coefficient problem for its smoothed
pair, at the current centers, amplitude and inherited width. -/
def QuarticReturnAvailable (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {a : ℝ // 0 < a})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : MetricData) (Fstar : M → V)
    (σ : ℝ) (β cap : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs b g Fstar σ r p →
    p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalQuarticPacketSolve A c s hs b g Fstar σ r (β r) p

/-- Produce the actual continuation from the four-field return. In
particular the proof reads the existing high estimate on arbitrary finite
prolongations and the true closed-observation upgrade in their native units. -/
theorem finiteExitContinuation_of_quartic (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (B : PhysicalTransferBlocks A)
    (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (B.block r).ε = blockExponent r / 2048) (c : ι → X)
    (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r + 1)).grade
      (A.nativeCharts c s i) z)
    (g : MetricData) (Fstar : M → V) (hstar : ContMDiff IM IV ∞ Fstar) (σ : ℝ) (hσ : σ ≠ 0)
    (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r) (hβ₀ : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) (ρ : ℝ) (hρ : 0 < ρ) :
    let cap := finiteExitCap A B analytic ρ hρ
    QuarticReturnAvailable A c s hs B.block g Fstar σ β cap ρ →
    (finiteExitSystem A c s hs B.block g Fstar σ β cap ρ).Continuation cap ρ := by
  intro cap produce
  have hcap := finiteExitCap_spec A B c s hs analytic hα ρ hρ
  exact physicalFiniteContinuation_of_quarticPackets A c s hs B.block g Fstar σ hA hstar hσ
    grades heps β cap ρ hρ hβ₀ hβ (fun r ↦ (hcap r).2.2.1) (fun r ↦ (hcap r).2.2.2) observe produce

/-- The four-field endpoint has the same spatial and amplitude dilation at
every edge. The chart-dependent centers enter only after the block prices.
The hypothesis at the initial state is its actual normalized metric error. -/
def FiniteQuarticEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (price : ℝ) : Prop :=
  ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖ * price) * reserve < cb ∧
      2 * ((‖project‖ * price) * reserve) < db ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r) ∧
          (B.block r).ε = blockExponent r / 2048 ∧ (B.block r).comparisonPrice = comparison r ∧
          (B.block r).velocityPrice = velocity r) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
        ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) →
          (∀ r, 2 * β r ≤ blockExponent r / 4096) →
        ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
        ∀ (Fstar : M → V) (hstar : ContMDiff IM IV ∞ Fstar)
          (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
          let cap := finiteExitCap A B analytic ρ hρ
          h ≤ cap 0 →
          (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ Fstar (A.chart i) z‖ ≤ h) →
          ∀ upper : ℝ, 0 < upper → ∃ δ : ℝ, 0 < δ ∧ δ ≤ upper ∧ δ ≤ 1 ∧
          ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ δ → ∀ (c : ι → X) (hs : (s : ℝ) ≤ 1),
          let σ := (s : ℝ) * μ
          let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
          let D := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
          QuarticReturnAvailable A c s hs B.block g Fstar σ β cap ρ →
          letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
          Reference.Draft.heightMargins (fun x ↦ project (Fstar x))
            (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
          ∃ H : AttainedLocalRun D cap ρ start, PrescribedMetricWitness g
            (H.physicalSeries (fun p ↦ installedPosition Fstar ((s : ℝ) • p.position) μ)
              (fun _ p q ↦ μ • ((s : ℝ) • p.move q)))

/-- Reuse the same successor, outgoing width and chosen native chart after
passing from the dimensionless state to its physical displacement. -/
def physicalPairEdge_of_finite_return
    {A : BufferedScalarAtlas ι n M} {c : ι → E n} {s : {a : ℝ // 0 < a}}
    {hs : (s : ℝ) ≤ 1} {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {Fstar : M → E (criticalDim n)} {μ : ℝ} {β threshold : ℕ → ℝ} {ρ : ℝ} {r : ℕ}
    {p q : PhysicalIterationState (n := n) (M := M)}
    (op : PhysicalFiniteStep A c s hs b g Fstar ((s : ℝ) * μ) β threshold ρ r p q)
    (grades : ∀ j, (b j).grade = Convergence.Checks.outputGrade (blockExponent j))
    (heps : (b r).ε = blockExponent r / 2048) (hβ₀ : 0 ≤ β r)
    (hβ : 2 * β r ≤ blockExponent r / 4096)
    (source : TransferSourceTables (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) g Fstar ((s : ℝ) • p.position) μ p.amplitude p.width)
    (physical : ∀ i, ∀ z ∈ A.observationSet c s i,
      PhysicalPairCorrectionAt A s (b r) g Fstar ((s : ℝ) • p.position) ((s : ℝ) • p.move q)
        μ p.amplitude p.width q.width ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart i) z) :
    LocalPhysicalPairEdge A (b r) g Fstar ((s : ℝ) • p.position) ((s : ℝ) • q.position)
      ((s : ℝ) • p.move q) r c s hs μ p.amplitude (b r).velocityPrice (β r) := by
  have ratio : q.width / p.width ≤ p.amplitude ^ (b r).ε := by
    have decay := operation_decay_powers p.positive p.small.le hβ₀ hβ op.input.2
    rw [op.outgoing, heps]
    apply (show p.amplitude ^ (blockExponent r + 2 * β r) / p.width ≤
      p.amplitude ^ (blockExponent r / 2) by simpa only [PhysicalIterationState.width,pow_one] using decay.1 1 (by omega)).trans
    apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    linarith only [blockExponent_pos r]
  refine ⟨(congrArg (fun W : M → V ↦ (s : ℝ) • W) (p.install q)).trans (smul_add _ _ _),
    (show ContDiff ℝ ∞ (fun v : V ↦ (s : ℝ) • v) from contDiff_id.const_smul _).contMDiff.comp
      (p.move_smooth q), p.width, q.width, p.width_pos, p.width_le_one, q.width_pos,
    ratio, source, movingGerm_of_physicalFiniteStep op grades, ?_⟩
  intro x
  obtain ⟨i, hx, hz⟩ := native_cutoff_covers A c s hs x
  exact ⟨i, hx, hz, physical i _ hz⟩

private theorem weighted_jet_contraction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} {z : X} {k : ℕ} {α w : ℝ} (hα : 0 ≤ α) (h₁ : α ≤ 1) (hw : 0 ≤ w)
    (regular : ContDiffAt ℝ k f z) :
    w * ‖iteratedFDeriv ℝ k (α • f) z‖ ≤ w * ‖iteratedFDeriv ℝ k f z‖ := by
  rw [iteratedFDeriv_const_smul_apply regular, norm_smul, Real.norm_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h₁) hw

/-- The two local rescalings needed by the finite-state consumer. Each is a
jet estimate on the same position and the same realized increment. -/
theorem physicalPairBounds_of_finite_step (A : BufferedScalarAtlas ι n M) (g : MetricData) :
  ∀ (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
      (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
    ∀ (μ : ℝ), 0 < μ → ∀ (β cap : ℕ → ℝ) (ρ : ℝ) (r : ℕ) (p q : State),
    (b r).grade ≤ (b (r + 1)).grade →
    PhysicalFiniteStep A c s hs b g Fstar ((s : ℝ) * μ) β cap ρ r p q →
    let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
    TransferSourceTables T (b r) g Fstar ((s : ℝ) • p.position) μ p.amplitude p.width ∧
      ∀ i, ∀ z ∈ A.observationSet c s i, PhysicalPairCorrectionAt A s (b r)
        g Fstar ((s : ℝ) • p.position) ((s : ℝ) • p.move q)
          μ p.amplitude p.width q.width (T.chart i) z := by
  intro c s hs b Fstar hstar μ hμ β cap ρ r p q hm op T
  let σ := (s : ℝ) * μ
  let U := p.move q
  let d := p.width * p.amplitude ^ (b r).ε
  let F := installedPosition Fstar p.position σ
  let Dn := originalTransferDemand g F σ p.amplitude
  let Qn := smoothedCorrectionPair (b r).grade ((s : ℝ) * d)
    A.part A.chart A.cutoff p.position Dn
  let Fs := installedPosition Fstar Qn.1 σ
  let Cn := comparisonResidual (I := IM) p.amplitude σ Qn.2 Fs U
  let Dp := originalTransferDemand g (installedPosition Fstar ((s : ℝ) • p.position) μ) μ p.amplitude
  let Qp := smoothedCorrectionPair (b r).grade ((s : ℝ) * d)
    A.part A.chart A.cutoff ((s : ℝ) • p.position) Dp
  let Cp := comparisonResidual (I := IM) p.amplitude μ Qp.2 (installedPosition Fstar Qp.1 μ) ((s : ℝ) • U)
  have hD : Dp = rescaleDemand ((s : ℝ)^2) Dn :=
    (physicalComparison_same_operation A g Fstar p.position U (p.move_smooth q)
      s hμ.ne' p.amplitude d (b r).grade).2.1
  have hC : Cp = (s : ℝ)^2 • Cn :=
    (physicalComparison_same_operation A g Fstar p.position U (p.move_smooth q)
      s hμ.ne' p.amplitude d (b r).grade).2.2.2.2
  have hF : ContMDiff IM IV ∞ F := hstar.add (contMDiff_const_rescale _ p.smooth σ)
  have hDn := incoming_tensor_total_contMDiff g F hF p.positive.ne' Dn
    (fun x ↦ originalTransferDemand_spec g F σ p.amplitude p.positive x)
  have spec := smoothedCorrectionPair_spec (b r).grade ((s : ℝ) * d) A.part A.chart A.smoothChart
    A.subordinate A.cutoff A.smoothCutoff A.compactCutoff A.supportCutoff p.position p.smooth Dn hDn
  have hFs : ContMDiff IM IV ∞ Fs := hstar.add (contMDiff_const_rescale _ spec.2.2.1 σ)
  have hs₂ : (s : ℝ)^2 ≤ 1 := pow_le_one₀ s.property.le hs
  have hd : 0 < d := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have source := op.input.1.sourceTables T (b r)
  constructor
  · constructor
    · intro i z hz
      let e := T.chart i
      have htarget := T.outer_window_subset_target i hz
      have regular := (chartTensorField_contDiffOn e (T.maximal i) Dn.val hDn).contDiffAt
        (e.open_target.mem_nhds htarget)
      have scaled : chartTensorField e Dp.val = (s : ℝ)^2 • chartTensorField e Dn.val := by
        rw [hD]
        exact chartTensorField_smul e _ _
      change p.width ^ (b r).grade * ‖iteratedFDeriv ℝ (b r).grade (chartTensorField e Dp.val) z‖ ≤ 1
      rw [scaled]
      exact (weighted_jet_contraction (sq_nonneg _) hs₂ (pow_nonneg p.width_pos.le _)
        (regular.of_le (by simp))).trans (source.tensor i z hz)
    · intro i z hz
      let e := T.chart i
      have coord := contMDiffAt_symm_of_mem_maximalAtlas (T.maximal i) (T.outer_window_subset_target i hz)
      have reg := (p.smooth.contMDiffAt.comp z coord).contDiffAt
      change p.width ^ (b r).grade *
        ‖iteratedFDeriv ℝ ((b r).grade + 3) ((s : ℝ) • (p.position ∘ (e.symm : X → M))) z‖ ≤ 1
      exact (weighted_jet_contraction s.property.le hs (pow_nonneg p.width_pos.le _)
        (reg.of_le (by simp))).trans (source.position i z hz)
  · intro i z hz
    let e := T.chart i
    have htarget := (T.regular i).2.2 hz
    have raw := (op.correction i z hz).current T (b r) hm
    have native := (transferCorrectionAt_iff_physicalPair A c s hs (b r) g Fstar p.position U σ
      p.amplitude p.width q.width hd e z).mp raw
    constructor
    · intro k hk
      have tensor := chartTensorField_contDiffOn e (T.maximal i) Qn.2.val spec.2.2.2
      have regular := (chartTensorField_comparisonResidual_contDiffOn e (T.maximal i)
        p.amplitude σ Qn.2 tensor Fs U hFs (p.move_smooth q)).contDiffAt (e.open_target.mem_nhds htarget)
      change q.width ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e Cp) z‖ ≤ _
      rw [hC, chartTensorField_smul]
      exact (weighted_jet_contraction (sq_nonneg _) hs₂ (pow_nonneg q.width_pos.le _)
        (regular.of_le (by simp))).trans (native.1 k hk)
    · intro k hk
      have coord := contMDiffAt_symm_of_mem_maximalAtlas (T.maximal i) htarget
      have regular := ((p.move_smooth q).contMDiffAt.comp z coord).contDiffAt
      change q.width ^ k * ‖iteratedFDeriv ℝ (k + 1) ((s : ℝ) • (U ∘ (e.symm : X → M))) z‖ ≤ _
      exact (weighted_jet_contraction s.property.le hs (pow_nonneg q.width_pos.le _)
        (regular.of_le (by simp))).trans (native.2 k hk)

/-- The two rescaled jet estimates and the moving germ give one edge of
the actual finite return. Fixing the family here retains its original
successor and both widths throughout the endpoint construction. -/
private theorem finite_exit_edges (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → V) (hstar : ContMDiff IM IV ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (β cap : ℕ → ℝ) (ρ : ℝ)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048) (hβ₀ : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (r : ℕ) (p q : State)
    (op : PhysicalFiniteStep A c s hs b g Fstar ((s : ℝ)*μ) β cap ρ r p q) :
    Nonempty (LocalPhysicalPairEdge A (b r) g Fstar ((s : ℝ) • p.position)
      ((s : ℝ) • q.position) ((s : ℝ) • p.move q) r c s hs μ p.amplitude (b r).velocityPrice (β r)) := by
  have hm : (b r).grade ≤ (b (r+1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  obtain ⟨source,pair⟩ :=
    physicalPairBounds_of_finite_step A g c s hs b Fstar hstar μ hμ β cap ρ r p q hm op
  exact ⟨physicalPairEdge_of_finite_return (A := A) (c := c) (s := s) (hs := hs) (b := b)
    (g := g) (Fstar := Fstar) (μ := μ) (β := β) (threshold := cap) (ρ := ρ)
    (r := r) (p := p) (q := q) op grades (heps r) (hβ₀ r) (hβ r) source pair⟩

/-- The same attained run determines the smooth, isometric, topologically embedded
physical series. All finite exit and germ inputs come from its actual edges. -/
theorem exists_finite_quartic_endpoint [CompactSpace M] [T2Space M]
    (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ FiniteQuarticEndpoint g auxiliary A price := by
  obtain ⟨price, hp, uniform⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price, hp, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hr, hc, hv, serve⟩ := uniform project hcb hdb
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro comparison velocity
  obtain ⟨b, chosen, observe⟩ := exists_physicalBlockFamily A comparison velocity
  have grades := fun r ↦ (chosen r).1
  have heps := fun r ↦ (chosen r).2.1
  let B := physicalTransferBlocksOfExitFamily A b grades observe
  refine ⟨B, chosen, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ μ hμ hμ₁ Fstar hstar h hpos hsmall
    cap entry zeroOrder upper hupper
  obtain ⟨δ, hδ, hδupper, hδ₁, starts⟩ := exists_radius_physicalBlockEntrance A b g Fstar hstar
    μ h hμ hpos hsmall cap ρ entry (b 0).grade le_rfl zeroOrder upper hupper
  refine ⟨δ, hδ, hδupper, hδ₁, ?_⟩
  intro s hsize c hs σ start D produce
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let α := physicalUniformThreshold A b analytic ρ hρ
  have hσ : σ ≠ 0 := (mul_pos s.property hμ).ne'
  have cont := finiteExitContinuation_of_quartic A hA B grades heps c s hs (observe c s hs)
    g Fstar hstar σ hσ analytic β hα hβ₀ hβ ρ hρ produce
  have std := (starts s hsize c hs).entrance.1
  have href : D.position start = D.reference := PhysicalIterationState.first_low A c s h hpos hsmall
  have edges := finite_exit_edges A c s hs B.block g Fstar hstar μ hμ β cap ρ grades heps hβ₀ hβ
  have hstart : ContMDiff IM IV ∞ ((s : ℝ) • start.position) := by
    change ContMDiff IM IV ∞ ((s : ℝ) • (0 : M → V))
    rw [smul_zero]
    exact contMDiff_const
  apply serve B State (A.JetSpace c s 0 3 V) ρ hρ hreserve D α β
    (fun r ↦ (physicalUniformThreshold_spec A b analytic ρ hρ hα r).1) hβ₀ hβ c s hs μ hμ hμ₁
    start std hpos hsmall entry href cont Fstar (fun p ↦ (s : ℝ) • p.position)
    (fun _ p q ↦ (s : ℝ) • p.move q) hstar hstart edges
  simpa only [start, PhysicalIterationState.first, smul_zero, installedPosition, add_zero, Pi.add_apply, Pi.zero_apply] using height

/-- A compact manifold supplies its own finite buffered atlas with bounded
cutoffs. The same selected atlas serves all block grades and scales. -/
theorem exists_atlas_finite_quartic_endpoint [CompactSpace M] [T2Space M] (g auxiliary : MetricData) :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (price : ℝ),
      0 < price ∧ FiniteQuarticEndpoint g auxiliary A price := by
  obtain ⟨I, A, hA⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  obtain ⟨price, hp, endpoint⟩ := exists_finite_quartic_endpoint g auxiliary A hA
  exact ⟨I, A, price, hp, endpoint⟩

#print axioms physicalTransferBlocksOfExitFamily
#print axioms movingGerm_of_physicalFiniteStep
#print axioms physicalPairBounds_of_finite_step
#print axioms finiteExitCap_native
#print axioms finiteExitContinuation_of_quartic
#print axioms exists_finite_quartic_endpoint
#print axioms exists_atlas_finite_quartic_endpoint

end CriticalEmbedding.Endpoint
end
