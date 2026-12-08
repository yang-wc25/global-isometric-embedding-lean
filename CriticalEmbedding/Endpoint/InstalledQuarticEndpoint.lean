import CriticalEmbedding.Endpoint.FiniteExitAssembly
import CriticalEmbedding.Endpoint.FiniteInstallationAssembly
import CriticalEmbedding.Reference.CriticalSeed

/-!
# The installed terminal map and its quartic continuation at one scale

The installation chooses the common physical scale, its native origins
and the actual finite history together. Its terminal normalized tensor
is measured at exactly these origins and this scale. The continuation
takes this measured entrance directly. Both its initial value and the
height reserves belong to the last map of that very installation.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

universe u v

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) installedQuarticFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- A block family priced at the physical smoothing grade with the actual
comparison and velocity prices of the proposed finite solves. -/
def QuarticBlockPrices {A : BufferedScalarAtlas ι n M} (B : PhysicalTransferBlocks A)
    (comparison velocity : ℕ → ℝ≥0) : Prop :=
  ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r) ∧
    (B.block r).ε = blockExponent r / 2048 ∧ (B.block r).comparisonPrice = comparison r ∧
    (B.block r).velocityPrice = velocity r

/-- Every summand is the difference of positions of two consecutive
attained states, in the physical units of the one observed scale.
The initial map is the actual installed map in the critical target. -/
def installedQuarticSeries (Fstar : M → V) (state : ℕ → State) (s μ : ℝ) (x : M) : V :=
  Fstar x + ∑' j, (s * μ) • ((state (j + 1)).position x - (state j).position x)

/-- Identify the scheduled physical series with the explicit series of
successive actual position differences, including the initial zero state. -/
theorem physicalSeries_first_eq_installedQuarticSeries {L : Type*} [PseudoMetricSpace L]
    {D : LocalCorrectionSystem State L} {cap : ℕ → ℝ} {ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    (H : AttainedLocalRun D cap ρ (PhysicalIterationState.first h hp hsmall))
    (Fstar : M → V) (s μ : ℝ) :
    H.physicalSeries (fun p ↦ installedPosition Fstar (s • p.position) μ)
      (fun _ p q ↦ μ • (s • p.move q)) = installedQuarticSeries Fstar H.state s μ := by
  funext x
  simp only [AttainedLocalRun.physicalSeries, installedQuarticSeries, PhysicalIterationState.first,
    PhysicalIterationState.move, installedPosition, smul_zero, add_zero, Pi.smul_apply,
    Pi.sub_apply, smul_smul, mul_comm μ s]

/-- All four conclusions concern the same displayed physical series.
The raw edges, measurable exits, strict entrances and low bounds remain
available on its witnessing run. -/
def FixedScaleQuarticResult (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → V) (c : ι → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (β cap : ℕ → ℝ) (ρ h : ℝ) (hp : 0 < h) (hsmall : h < 1) : Prop :=
  let D := finiteExitSystem A c s hs b g Fstar ((s : ℝ) * μ) β cap ρ
  ∃ H : AttainedLocalRun D cap ρ (PhysicalIterationState.first h hp hsmall),
    let P : M → E (criticalDim n) := installedQuarticSeries Fstar H.state s μ
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x, Function.Injective (mfderiv IM IV P x)) ∧
        GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂

/-- The measured start version of the finite continuation. The installation
may already have committed to the scale and the origins when it supplies
the entrance. No subsequent choice of a smaller radius is made. -/
def FixedScaleQuarticEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (price : ℝ) : Prop :=
  ∀ {a : ℕ} (P : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb ∧
      2 * ((‖P‖ * price) * reserve) < db ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B comparison velocity ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
        ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) →
          (∀ r, 2 * β r ≤ blockExponent r / 4096) →
        ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
        ∀ (c : ι → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 →
        ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
          let σ := (s : ℝ) * μ
          let cap := finiteExitCap A B analytic ρ hρ
          let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
          PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start → h ≤ cap 0 →
          QuarticReturnAvailable A c s hs B.block g Fstar σ β cap ρ →
          letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
          Reference.Draft.heightMargins (P ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
          FixedScaleQuarticResult A B.block g Fstar c s hs μ β cap ρ h hp hsmall

theorem exists_fixed_scale_quartic_endpoint (g auxiliary : MetricData)
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ FixedScaleQuarticEndpoint g auxiliary A price := by
  obtain ⟨price, hp, uniform⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price, hp, ?_⟩
  intro a P cb db hcb hdb
  obtain ⟨reserve, hr, hc, hv, use⟩ := uniform P hcb hdb
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro comparison velocity
  obtain ⟨b, chosen, observe⟩ := exists_physicalBlockFamily A comparison velocity
  have grades := fun r ↦ (chosen r).1
  let B := physicalTransferBlocksOfExitFamily A b grades observe
  refine ⟨B, chosen, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ Fstar hF c s hs μ hμ hμ₁ h hpos hsmall
    σ cap start standard hentry produce
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
  let α := physicalUniformThreshold A b analytic ρ hρ
  have continuation := finiteExitContinuation_of_quartic A hA B grades (fun r ↦ (chosen r).2.1)
    c s hs (observe c s hs) g Fstar hF σ (mul_pos s.property hμ).ne' analytic β hα hβ₀ hβ ρ hρ produce
  have edges (r : ℕ) (p q : State) (op : D.raw r p q) :
      Nonempty (LocalPhysicalPairEdge A (b r) g Fstar ((s : ℝ) • p.position)
        ((s : ℝ) • q.position) ((s : ℝ) • p.move q) r c s hs μ p.amplitude (b r).velocityPrice (β r)) := by
    have hi : (b r).grade ≤ (b (r + 1)).grade := by
      rw [grades r, grades (r + 1)]
      exact physicalOutputGrade_mono r
    have paid := physicalPairBounds_of_finite_step A g c s hs b Fstar hF μ hμ β cap ρ r p q hi op
    exact ⟨physicalPairEdge_of_finite_return op grades (chosen r).2.1 (hβ₀ r) (hβ r) paid.1 paid.2⟩
  have href : D.position start = D.reference := PhysicalIterationState.first_low A c s h hpos hsmall
  have hstart : ContMDiff IM IV ∞ ((s : ℝ) • start.position) := by
    change ContMDiff IM IV ∞ ((s : ℝ) • (0 : M → V))
    rw [smul_zero]
    exact contMDiff_const
  have height₀ : Reference.Draft.heightMargins
      (fun x ↦ P (installedPosition Fstar ((s : ℝ) • start.position) μ x))
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by
    have projected : (fun x : M ↦ P (installedPosition Fstar ((s : ℝ) • start.position) μ x)) =
        (P : V → CriticalEmbedding.E a) ∘ Fstar := by
      funext x
      simp only [start, PhysicalIterationState.first, Pi.smul_apply, Pi.zero_apply,
        smul_zero, installedPosition, add_zero, Function.comp_apply]
    rw [projected]
    exact height
  obtain ⟨H, hw⟩ := use B State (A.JetSpace c s 0 3 V) ρ hρ hreserve D α β
    (fun r ↦ (physicalUniformThreshold_spec A b analytic ρ hρ hα r).1) hβ₀ hβ c s hs μ hμ hμ₁
    start standard hpos hsmall hentry href continuation Fstar (fun p ↦ (s : ℝ) • p.position)
    (fun _ p q ↦ (s : ℝ) • p.move q) hF hstart edges height₀
  refine ⟨H, ?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries H Fstar s μ] at hw

/-- When the scale is free, the physical zeroth-order error alone permits
the usual later election of a common radius. This is the radius-selecting
case of the fixed-entrance consumer above. -/
theorem finiteQuarticEndpoint_of_fixed_scale (g auxiliary : MetricData)
    (A : BufferedScalarAtlas ι n M) {price : ℝ} (fixed : FixedScaleQuarticEndpoint g auxiliary A price) :
    FiniteQuarticEndpoint g auxiliary A price := by
  intro a P cb db hcb hdb
  obtain ⟨reserve, hr, hc, hv, family⟩ := fixed P hcb hdb
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro comparison velocity
  obtain ⟨B, chosen, use⟩ := family comparison velocity
  refine ⟨B, chosen, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ μ hμ hμ₁ Fstar hF h hp hsmall cap entry zero upper hupper
  obtain ⟨δ, hδ, hδupper, hδ₁, every⟩ := exists_radius_physicalBlockEntrance A B.block g Fstar hF μ h
    hμ hp hsmall cap ρ entry (B.block 0).grade le_rfl zero upper hupper
  refine ⟨δ, hδ, hδupper, hδ₁, ?_⟩
  intro s hsize c hs σ start D packets
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  have std := (every s hsize c hs).entrance.1
  obtain ⟨H, metric⟩ := use ρ hρ hreserve analytic β hα hβ₀ hβ Fstar hF c s hs μ hμ hμ₁
    h hp hsmall std entry packets height
  refine ⟨H, ?_⟩
  rw [physicalSeries_first_eq_installedQuarticSeries H Fstar s μ]
  exact metric

/-- Finite physical installation operations and their measured prices at
the chosen common scale. The two tensor measurements are the remainder
of the original prescribed metric and the errors of the performed stages.
The data contain neither a terminal metric bound nor a projected terminal height. -/
structure QuarticInstallationPath (A : BufferedScalarAtlas ι n M) (g : MetricData)
    (raw : M → V) (grade : ℕ) (h allowance : ℝ) where
  F : ℕ → M → V
  first : F 0 = raw
  m : ℕ
  debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M
  debit_smooth : ∀ j < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (debit j)
  width : ℕ → {r : ℝ // 0 < r}
  slope : ℕ → ℝ
  slope_pos : ∀ j < m, 0 < slope j
  cost : ℕ → ℝ
  steps : FiniteInstallationNativeSteps A F m width slope cost
  derivative : installationDerivativeCost slope cost m ≤ allowance
  value : installationValueCost width slope cost m ≤ allowance
  μ : ℝ
  μ_pos : 0 < μ
  μ_le_one : μ ≤ 1
  c : ι → X
  s : {r : ℝ // 0 < r}
  scale_le_one : (s : ℝ) ≤ 1
  remainder : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k ≤ grade,
    ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) debit m μ (A.chart i) (c i) s) y‖ ≤ h / 2
  stage : ∀ j < m, ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k ≤ grade,
    ‖iteratedFDeriv ℝ k (nativeInstallationStage F debit slope j (A.chart i) (c i) s) y‖ ≤
      initialStageTolerance μ slope m (h / 2) j

/-- Pay the finite installation at an amplitude allowed by the *joint*
endpoint cap. The finite installer's own threshold includes this cap as
its prescribed analytic term; taking its initial amplitude therefore
pays every endpoint entry requirement as well. -/
def installedQuarticAmplitude (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : ℝ :=
  physicalInitialAmplitude A B.block (finiteExitCap A B analytic ρ hρ) ρ hρ

theorem installedQuarticAmplitude_spec (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (analytic : ℕ → ℝ) (hα : ∀ r, 0 < analytic r) (ρ : ℝ) (hρ : 0 < ρ) :
    let h := installedQuarticAmplitude A B analytic ρ hρ
    0 < h ∧ h < 1 ∧ h ≤ finiteExitCap A B analytic ρ hρ 0 := by
  intro h
  have pos := fun r ↦ (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl analytic hα ρ hρ r).1
  have seed := physicalInitialAmplitude_spec A B.block (finiteExitCap A B analytic ρ hρ) ρ hρ pos
  exact ⟨seed.1, seed.2.1.trans_lt (by norm_num), seed.2.2.trans (min_le_left _ _)⟩

/-- The installed path and the correction meet on the same physical terminal
map. The path kept in the height proof is identified on its entire actual
map sequence and all its increments. -/
def InstalledQuarticResult (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (P : V →L[ℝ] E a) (raw : M → V)
    (cb db : ℝ) (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r)
    (ρ : ℝ) (hρ : 0 < ρ) (allowance : ℝ)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B analytic ρ hρ)
      allowance) : Prop :=
  let h := installedQuarticAmplitude A B analytic ρ hρ
  let hp := installedQuarticAmplitude_spec A B analytic hα ρ hρ
  let cap := finiteExitCap A B analytic ρ hρ
  ∃ I : FiniteInstallationTo auxiliary (P ∘ T.F 0) P (T.F T.m) (cb / 2) (db / 4),
    I.K = T.m ∧ I.F = T.F ∧ I.U = (fun j ↦ T.F (j + 1) - T.F j) ∧
      FixedScaleQuarticResult A B.block g (T.F T.m) T.c T.s T.scale_le_one T.μ β cap ρ h hp.1 hp.2.1

/-- This statement lets a finite installation and its packet solves use all
earlier choices. The reserve is fixed by the raw projected margins before
the block prices. The installation height allowance and the entry amplitude
precede the choice of path, and the solver observes its actual terminal map. -/
def InstalledQuarticEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
    ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧
      2 * ((‖P‖ * price) * reserve) < db / 2 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B comparison velocity ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
        ∀ (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r),
          (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
          let h := installedQuarticAmplitude A B analytic ρ hρ
          let cap := finiteExitCap A B analytic ρ hρ
          ∃ allowance : ℝ, 0 < allowance ∧
            ∀ T : QuarticInstallationPath A g raw (B.block 0).grade h allowance,
            QuarticReturnAvailable A T.c T.s T.scale_le_one B.block g (T.F T.m)
              ((T.s : ℝ) * T.μ) β cap ρ →
            InstalledQuarticResult g auxiliary A B P raw cb db analytic β hα ρ hρ allowance T

/-- Use the initial class and the two halves of the height reserve returned
by the same finite installation. The terminal height and metric table are
derived from the actual increments and debits. -/
theorem installedQuarticEndpoint_of_fixed_scale (g auxiliary : MetricData)
    (A : BufferedScalarAtlas ι n M) {price : ℝ} (fixed : FixedScaleQuarticEndpoint g auxiliary A price) :
    InstalledQuarticEndpoint g auxiliary A price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro a P raw hraw cb db height
  have hcb := height.1
  have hdb := height.2.1
  obtain ⟨reserve, hr, hchord, hvalue, family⟩ := fixed P (half_pos hcb) (half_pos hdb)
  refine ⟨reserve, hr, hchord, hvalue, ?_⟩
  intro comparison velocity
  obtain ⟨B, prices, use⟩ := family comparison velocity
  refine ⟨B, prices, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ h cap
  have capPos (r : ℕ) : 0 < cap r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl analytic hα ρ hρ r).1
  obtain ⟨C, _, install⟩ :=
    exists_finite_installation_height_and_entry_at_scale g auxiliary A B.block cap ρ hρ capPos a
  obtain ⟨allowance, ha, _, _, applyInstall⟩ := install P cb db hcb hdb
  refine ⟨allowance, ha, ?_⟩
  intro T packets
  have smooth₀ : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact hraw
  have height₀ : Reference.Draft.heightMargins (P ∘ T.F 0)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by rw [T.first]; exact height
  obtain ⟨I, stages, same, increments, smooth, terminalHeight, entrance⟩ :=
    applyInstall T.F T.debit T.width T.slope T.cost T.m T.μ T.c T.s T.scale_le_one
      smooth₀ height₀ T.μ_pos T.slope_pos T.debit_smooth T.steps T.derivative T.value T.remainder T.stage
  have seed := installedQuarticAmplitude_spec A B analytic hα ρ hρ
  have terminal : Reference.Draft.heightMargins (P ∘ T.F T.m)
      (fun x y ↦ (riemannianEDist IM x y).toReal) (cb / 2) (db / 2) := by
    have sameMap : installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) = T.F T.m := by
      funext x
      simp [installedPosition]
    have projected :
        (fun x : M ↦ P (installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) x)) =
          (P : V → CriticalEmbedding.E a) ∘ T.F T.m := by
      funext x
      exact congrArg P (congrFun sameMap x)
    rw [← projected]
    exact terminalHeight
  refine ⟨I, stages, same, increments, ?_⟩
  exact use ρ hρ hreserve analytic β hα hβ₀ hβ (T.F T.m) smooth T.c T.s
    T.scale_le_one T.μ T.μ_pos T.μ_le_one h seed.1 seed.2.1 entrance.1 seed.2.2 packets terminal

theorem exists_installed_quartic_endpoint (g auxiliary : MetricData)
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ InstalledQuarticEndpoint g auxiliary A price := by
  obtain ⟨price, hp, fixed⟩ := exists_fixed_scale_quartic_endpoint g auxiliary A hA
  exact ⟨price, hp, installedQuarticEndpoint_of_fixed_scale g auxiliary A fixed⟩

/-- The pointwise limit of the *executed* physical iterates, together with
its actual value movement from the installed terminal map. The movement
price is charged to the same finite blocks as in the exit test. -/
theorem installedQuarticSeries_of_run (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (g : MetricData) (Fstar : M → V) (c : ι → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 ≤ μ) (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1) :
    let cap := finiteExitCap A B analytic ρ hρ
    let D := finiteExitSystem A c s hs B.block g Fstar ((s : ℝ) * μ) β cap ρ
    ∀ H : AttainedLocalRun D cap ρ (PhysicalIterationState.first h hp hsmall), ∀ x : M,
      let U := fun j ↦ ((s : ℝ) * μ) • ((H.state (j + 1)).position x - (H.state j).position x)
      Summable U ∧
        Tendsto (fun j ↦ installedPosition Fstar ((s : ℝ) • (H.state j).position) μ x) atTop
          (𝓝 (installedQuarticSeries Fstar H.state s μ x)) ∧
        ‖installedQuarticSeries Fstar H.state s μ x - Fstar x‖ ≤ ((s : ℝ) * μ) * (ρ / 4) := by
  intro cap D H x U
  let σ := (s : ℝ) * μ
  let a := fun j ↦ (H.state j).amplitude
  let cost := fun r ↦ ((B.block r).velocityPrice : ℝ)
  let α := physicalUniformThreshold A B.block analytic ρ hρ
  have σ₀ : 0 ≤ σ := mul_nonneg s.property.le hμ
  have positive (r : ℕ) : 0 < B.analyticCap c s hs α r :=
    lt_min (physicalUniformThreshold_spec A B.block analytic ρ hρ hα r).1
      (unsmoothedTransferThreshold_spec _ _).1
  have caps := localConstructionCap_spec (B.analyticCap c s hs α) cost (B.loss c s hs) ρ hρ positive
  have entry (r : ℕ) : a (H.entry r) ≤ movementThreshold (cost r) ρ hρ r :=
    (H.entrance r).2.2.2.1.trans (caps r).2.2.1
  obtain ⟨_, _, sum, total⟩ := scheduled_movement_budget H.entry H.strict H.zero a cost
    (H.state 0).positive (H.state 0).small H.next (fun r ↦ (B.block r).velocityPrice.property) ρ hρ entry
  let t := fun j ↦ cost (stageIndex H.entry j) * a j ^ (1 / 3 : ℝ)
  have bound (j : ℕ) : ‖U j‖ ≤ σ * t j := by
    have op : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ (stageIndex H.entry j)
        (H.state j) (H.state (j + 1)) := H.edge j
    have value := op.value x
    have power := Real.rpow_le_rpow_of_exponent_ge (H.state j).positive (H.state j).small.le
      (show (1 / 3 : ℝ) ≤ 2 / 5 by norm_num)
    change ‖σ • ((H.state j).move (H.state (j + 1)) x)‖ ≤ σ * t j
    rw [norm_smul, Real.norm_of_nonneg σ₀]
    exact mul_le_mul_of_nonneg_left (value.trans (mul_le_mul_of_nonneg_left power
      (B.block (stageIndex H.entry j)).velocityPrice.property)) σ₀
  have major : HasSum (fun j ↦ σ * t j) (σ * ∑' j, t j) := sum.hasSum.mul_left σ
  have summable : Summable U := major.summable.of_norm_bounded bound
  refine ⟨summable, ?_, ?_⟩
  · have pointSum_eq (N : ℕ) : Fstar x + ∑ j ∈ Finset.range N, U j =
        installedPosition Fstar ((s : ℝ) • (H.state N).position) μ x := by
      change Fstar x + ∑ j ∈ Finset.range N, σ • ((H.state (j + 1)).position x - (H.state j).position x) = _
      rw [← Finset.smul_sum, Finset.sum_range_sub (fun j : ℕ ↦ (H.state j).position x) N, H.initial]
      simp only [PhysicalIterationState.first, Pi.zero_apply, sub_zero, installedPosition, Pi.add_apply,
        Pi.smul_apply, smul_smul, mul_comm μ (s : ℝ), σ]
    exact (summable.hasSum.tendsto_sum_nat.const_add (Fstar x)).congr'
      (Eventually.of_forall fun N ↦ pointSum_eq N)
  · change ‖Fstar x + ∑' j, U j - Fstar x‖ ≤ _
    rw [add_sub_cancel_left]
    exact (tsum_of_norm_bounded major bound).trans (mul_le_mul_of_nonneg_left total σ₀)

/-- Read off the map given by the two genuine finite providers. Besides its
four endpoint properties, every spatial point is the limit of the same
sequence of installed physical maps, with a common value bound. -/
theorem InstalledQuarticResult.realizes {g auxiliary : MetricData} {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ}
    {analytic β : ℕ → ℝ} {hα : ∀ r, 0 < analytic r} {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    {T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B analytic ρ hρ) allowance}
    (result : InstalledQuarticResult g auxiliary A B P raw cb db analytic β hα ρ hρ allowance T) :
    let h := installedQuarticAmplitude A B analytic ρ hρ
    let seed := installedQuarticAmplitude_spec A B analytic hα ρ hρ
    let cap := finiteExitCap A B analytic ρ hρ
    let D := finiteExitSystem A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ) * T.μ) β cap ρ
    ∃ run : AttainedLocalRun D cap ρ (PhysicalIterationState.first h seed.1 seed.2.1),
      let F : M → E (criticalDim n) := installedQuarticSeries (T.F T.m) run.state T.s T.μ
      ContMDiff IM IV ∞ F ∧ IsEmbedding F ∧ (∀ x, Function.Injective (mfderiv IM IV F x)) ∧
        GlobalEmbedding.Paper.inducedMetric (I := IM) F = (fun x ↦ (g.inner x).toLinearMap₁₂) ∧
        ∀ x : M, Tendsto (fun j ↦ installedPosition (T.F T.m) ((T.s : ℝ) • (run.state j).position) T.μ x)
          atTop (𝓝 (F x)) ∧ ‖F x - T.F T.m x‖ ≤ ((T.s : ℝ) * T.μ) * (ρ / 4) := by
  intro h seed cap D
  obtain ⟨_, _, _, _, run, smooth, embedded, injective, metric⟩ := result
  refine ⟨run, smooth, embedded, injective, metric, ?_⟩
  exact fun x ↦ (installedQuarticSeries_of_run A B g (T.F T.m) T.c T.s T.scale_le_one
    T.μ T.μ_pos.le analytic β hα ρ hρ h seed.1 seed.2.1 run x).2

/-- The reference's exact critical readout supplies the raw height margins.
The sole geometric premise at the reference stage is its horizontal start.
Once the two finite producers supply their outputs under the elected
budgets, the physical series realizes the original metric. -/
theorem exists_critical_reference_installed_quartic_endpoint (hn : 7 ≤ n) (g : MetricData)
    (horizontal : Reference.Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let P := Reference.criticalHeightReadout n hn
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (raw : M → E (criticalDim n)),
      ContMDiff IM IV ∞ raw ∧ IsClosedEmbedding raw ∧
      (∀ x, Function.Injective (mfderiv IM IV raw x)) ∧
      (∀ x v, (1 / 4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := IM) raw x v v) ∧
      ∃ cb db price reserve : ℝ, Reference.Draft.heightMargins (P ∘ raw) d cb db ∧
        0 < price ∧ 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧
        2 * ((‖P‖ * price) * reserve) < db / 2 ∧
        ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
          QuarticBlockPrices B comparison velocity ∧
          ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
          ∀ (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r),
            (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
            let h := installedQuarticAmplitude A B analytic ρ hρ
            let cap := finiteExitCap A B analytic ρ hρ
            ∃ allowance : ℝ, 0 < allowance ∧
              ∀ T : QuarticInstallationPath A g raw (B.block 0).grade h allowance,
              QuarticReturnAvailable A T.c T.s T.scale_le_one B.block g (T.F T.m)
                ((T.s : ℝ) * T.μ) β cap ρ →
              InstalledQuarticResult g g A B P raw cb db analytic β hα ρ hρ allowance T := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro P d
  obtain ⟨I, A, hA⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  obtain ⟨raw, smooth, embedded, injective, short, cb, db, height, _⟩ :=
    Reference.exists_strictly_short_critical_embedding_of_horizontalStart hn g horizontal
  obtain ⟨price, hp, endpoint⟩ := exists_installed_quartic_endpoint g g A hA
  obtain ⟨reserve, hr, chord, value, serve⟩ := endpoint P raw smooth cb db height
  exact ⟨I, A, raw, smooth, embedded, injective, short, cb, db, price, reserve,
    height, hp, hr, chord, value, serve⟩

#print axioms exists_fixed_scale_quartic_endpoint
#print axioms finiteQuarticEndpoint_of_fixed_scale
#print axioms installedQuarticAmplitude_spec
#print axioms exists_installed_quartic_endpoint
#print axioms installedQuarticSeries_of_run
#print axioms InstalledQuarticResult.realizes
#print axioms exists_critical_reference_installed_quartic_endpoint

end CriticalEmbedding.Endpoint
end
