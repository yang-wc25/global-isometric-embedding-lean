import CriticalEmbedding.Installation.FiniteStageMetricBudget
import CriticalEmbedding.Installation.PulseStageMetricBudget
import CriticalEmbedding.Convergence.PhysicalTerminalEntry

/-!
# Finite stage metric budgets on the endpoint's physical history

The backward ratios set each performed radius and slope together. A pulse
is evaluated relative to its preceding radius. Its actual consecutive Gram
increment and its purchased debit are measured on its own open chart. At
an endpoint observation the finitely many such buffers have a common open
neighbourhood, even when the windows depend on the point. Their weighted
sum and the original horizontal debit give the first physical class at the
same final radius.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation
open Installation.FiniteStageMetricBudget Installation.NativeAccelerationJets Installation.DonorGramJets

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) finiteStageChartNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- Product strictly before a stage. This is the radius controlling the
slow input to that stage, including the original radius at stage zero. -/
def stagePrecedingRatio {m : ℕ} (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j ↦ j < i), t j

theorem prefixRatio_eq_preceding_mul {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    prefixRatio t i = stagePrecedingRatio t i * t i := by
  classical
  let S := Finset.univ.filter (fun j : Fin m ↦ j ≤ i)
  have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
  have erase : S.erase i = Finset.univ.filter (fun j : Fin m ↦ j < i) := by
    ext j
    simp only [Finset.mem_erase,S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun v ↦ lt_of_le_of_ne v.2 v.1,fun v ↦ ⟨v.ne,v.le⟩⟩
  have split := (Finset.prod_erase_mul S t mem).symm
  rwa [erase] at split

/-- An upper bound on the original input radius bounds all the old slow
radii, including an empty preceding product. -/
def stagePrecedingWidth {m : ℕ} (t : Fin m → ℝ) (positive : ∀ i, 0 < t i) (r₀ : Scale) (i : Fin m) : Scale :=
  ⟨(r₀ : ℝ)*stagePrecedingRatio t i,mul_pos r₀.property (Finset.prod_pos (fun j _ ↦ positive j))⟩

/-- The old/new ratios and both width-to-slope multipliers follow from
the one prefix product. These equalities are also valid for the first
pulse in a nonempty installation. -/
theorem backward_stage_physical_units {m : ℕ} (t : Fin m → ℝ) (positive : ∀ i, 0 < t i)
    (unit : ∀ i, t i ≤ 1) (r₀ : Scale) (oldUnit : (r₀ : ℝ) ≤ 1) (A : ℝ) (width : Fin m → Scale)
    (ofPrefix : ∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) (i : Fin m) :
    let old := stagePrecedingWidth t positive r₀ i
    (old : ℝ) ≤ 1 ∧ (width i : ℝ) ≤ old ∧ (width i : ℝ)/(old : ℝ) = t i ∧
      A*prefixRatio t i = (A/(r₀ : ℝ))*(width i : ℝ) := by
  intro old
  have scale : (width i : ℝ) = (old : ℝ)*t i := by
    rw [ofPrefix,prefixRatio_eq_preceding_mul]
    change (r₀ : ℝ)*(stagePrecedingRatio t i*t i) = ((r₀ : ℝ)*stagePrecedingRatio t i)*t i
    ring
  have before : stagePrecedingRatio t i ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (positive j).le) (fun j _ ↦ unit j)
  refine ⟨(mul_le_of_le_one_right r₀.property.le before).trans oldUnit,?_,?_,?_⟩
  · rw [scale]
    exact mul_le_of_le_one_right old.property.le (unit i)
  · apply (div_eq_iff old.property.ne').mpr
    simpa only [mul_comm] using scale
  · rw [ofPrefix]
    field_simp [r₀.property.ne'] <;> ring

/-- A native material chart for one actual consecutive stage, at one
terminal sample. Each stage can use its own centre and open buffer. -/
structure NativeStageMetricWindow (J : ℕ) (F : ℕ → M → V) (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ)
    (chart : OpenPartialHomeomorph M X) (c : X) (s r : Scale) (z : X) (price : ℝ) where
  origin : X
  domain : Set X
  observed : Set X
  openDomain : IsOpen domain
  included : observed ⊆ domain
  sample : terminalObservation origin r c s z ∈ observed
  metric : JetBudget J nativeScale domain observed (nativeInstallationStage F H slope i chart origin r) price

/-- The finite stage table in the final observation coordinates carries
both individual rows and the norm of the actual signed tensor sum. -/
structure InstalledStageMetricRows (A : BufferedScalarAtlas «ι» n M) (J m : ℕ) (c : «ι» → X) (s : Scale)
    (F : ℕ → M → V) (H : ℕ → Debit) (slope : ℕ → ℝ) (μ η : ℝ) : Prop where
  stage : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ k ≤ J,
    ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i (A.chart a) (c a) s) z‖ ≤
      initialStageTolerance μ slope m η i
  total : ∀ a, ∀ z ∈ A.observationSet c s a, ∀ k ≤ J,
    ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i : Fin m, (slope i.val/μ)^2 •
      nativeInstallationStage F H slope i.val (A.chart a) (c a) s y) z‖ ≤ η

/-- Finite-radius selection precedes the choice of actual history. Its
producer needs a material window at the observed sample for each performed
stage, rather than a separately synchronized open domain or a terminal
metric hypothesis. -/
theorem exists_finite_stage_metric_rows (A : BufferedScalarAtlas «ι» n M) (J m : ℕ) (K η τ : ℝ)
    (hK : 0 ≤ K) (hη : 0 < η) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let δ := η/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧
      0 < totalRatio τ t ∧ ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ 1 → ∀ r₀ : Scale,
      ∃ (width : Fin m → Scale) (s : Scale), (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧
        (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
        let μ := amplitude*totalRatio τ t
        0 < μ ∧ μ = (amplitude/(r₀ : ℝ))*(s : ℝ) ∧
        (∀ i, (s : ℝ)/(width i : ℝ) = tailRatio τ t i ∧ (s : ℝ) ≤ width i) ∧
        ∀ (c : «ι» → X) (F : ℕ → M → V) (H : ℕ → Debit) (slope e : ℕ → ℝ),
        (∀ i : Fin m, slope i.val = amplitude*prefixRatio t i) →
        0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
        (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) →
        (∀ a, ∀ z ∈ A.observationSet c s a, ∀ i : Fin m, Nonempty
          (NativeStageMetricWindow J F H slope i.val (A.chart a) (c a) s (width i) z
            (K*(e i.val+t i+slope i.val)))) →
        InstalledStageMetricRows A J m c s F H slope μ η := by
  classical
  intro δ
  obtain ⟨t,ratios,hTotal,plan⟩ := exists_finite_stage_metric_budget (n := n) (M := M) J m K η τ hK hη hτ hτ₁
  refine ⟨t,ratios,hTotal,?_⟩
  intro amplitude positive unit r₀
  obtain ⟨width,s,own,finalWidth,muPos,units,sizes,compute⟩ := plan amplitude positive unit r₀
  refine ⟨width,s,own,finalWidth,muPos,units,sizes,?_⟩
  intro c F H slope e sameSlope ePos first next windows
  have atSample (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) :
      (∀ i : Fin m, ∀ k ≤ J, ‖iteratedFDeriv ℝ k
        (nativeInstallationStage F H slope i.val (A.chart a) (c a) s) z‖ ≤
          initialStageTolerance (amplitude*totalRatio τ t) slope m η i.val) ∧
      ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i : Fin m, (slope i.val/(amplitude*totalRatio τ t))^2 •
        nativeInstallationStage F H slope i.val (A.chart a) (c a) s y) z‖ ≤ η := by
    let stage := fun i : Fin m ↦ (windows a z hz i).some
    let sample := fun i : Fin m ↦ terminalObservation (stage i).origin (width i) (c a) s
    let O : Set X := ⋂ i : Fin m, (sample i) ⁻¹' (stage i).domain
    have continuousSample (i : Fin m) : Continuous (sample i) := by
      change Continuous (fun y : X => (width i : ℝ)⁻¹ • (c a - (stage i).origin) +
        ((s : ℝ)/(width i : ℝ)) • y)
      exact (continuous_const : Continuous (fun _ : X =>
        (width i : ℝ)⁻¹ • (c a - (stage i).origin))).add
          ((continuous_id : Continuous (fun y : X => y)).const_smul ((s : ℝ)/(width i : ℝ)))
    have openO : IsOpen O := isOpen_iInter_of_finite (fun i ↦ (stage i).openDomain.preimage (continuousSample i))
    have inside : {z} ⊆ O := by
      intro y hy
      have eq : y = z := Set.mem_singleton_iff.mp hy
      subst y
      exact Set.mem_iInter.mpr (fun i ↦ (stage i).included (stage i).sample)
    have toOpen (i) : MapsTo (sample i) O (stage i).domain :=
      fun _ hy ↦ Set.mem_iInter.mp hy i
    have toSample (i) : MapsTo (sample i) {z} (stage i).observed := by
      intro y hy
      have eq : y = z := Set.mem_singleton_iff.mp hy
      subst y
      exact (stage i).sample
    obtain ⟨each,combined⟩ := compute F H slope e sameSlope ePos first next (A.chart a)
      (fun i ↦ (stage i).origin) (c a) (fun i ↦ (stage i).domain) (fun i ↦ (stage i).observed) O {z}
      openO inside toOpen toSample (fun i ↦ (stage i).metric)
    constructor
    · intro i k hk
      change ‖iteratedFDeriv ℝ k (fun y : X ↦
        chartTensorField (A.chart a) (ActualMetricHistory.stageError F H slope i.val)
          (c a + (s : ℝ) • y)) z‖ ≤
            ((amplitude*totalRatio τ t)/slope i.val)^2*(η/((m : ℝ)+1))
      simpa only [nativeScale,one_pow,one_mul] using
        (each i).2.2 k hk z (Set.mem_singleton z)
    · intro k hk
      simpa only [nativeScale,one_pow,one_mul,
        _root_.CriticalEmbedding.Convergence.nativeInstallationStage] using combined.2.2 k hk z (Set.mem_singleton z)
  exact ⟨fun i hi a z hz k hk ↦ (atSample a z hz).1 ⟨i,hi⟩ k hk,fun a z hz ↦ (atSample a z hz).2⟩

section Pulse

open Installation.PulseStageMetricBudget Installation.NativeCircleJets Installation.PulsePrimitive
  Installation.PulseCompanion CriticalEmbedding.NewBatch09

/-- The material phase and its fixed first-jet reserve precede the price
of the stage, the backward ratios and the amplitude. -/
structure FinitePulseMaterial (n : ℕ) where
  modes : ℕ
  phase : E n → ℝ
  body : Set (E n)
  region : Set (E n)
  compactBody : IsCompact body
  openRegion : IsOpen region
  enclosed : body ⊆ region
  smoothPhase : ContDiffOn ℝ ∞ phase region
  firstBound : ℝ
  floor : ℝ
  sourcePrice : ℝ
  shapePrice : ℝ
  positiveFloor : 0 < floor
  sourceNonnegative : 0 ≤ sourcePrice
  shapeNonnegative : 0 ≤ shapePrice

/-- The actual material data of an applied pulse. The old second-order
shape and its error are measured at the preceding physical radius. The
representative of the next map is the twice integrated pulse with the
tangential companion. The debit equality is in both physical tangent
slots, at the same stage and the very same observed points. -/
structure FinitePulseChart (mat : FinitePulseMaterial n) (J : ℕ) (F : ℕ → M → V)
    (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (chart : OpenPartialHomeomorph M X)
    (terminalCenter : X) (terminalWidth r oldWidth : Scale) (z : X) (L err : ℝ) where
  center : X
  domain : Set X
  observed : Set X
  coordinates : Set X
  old : X → V
  reserveVector : X → V
  weights : Fin mat.modes → X → ℝ
  directions : Fin mat.modes → X → V
  amplitude : X → ℝ
  model : X → X →L[ℝ] X →L[ℝ] V
  openDomain : IsOpen domain
  observedDomain : observed ⊆ domain
  inMaterial : MapsTo (fun y ↦ center+(r : ℝ) • y) domain mat.region
  onBody : MapsTo (fun y ↦ center+(r : ℝ) • y) observed mat.body
  sample : terminalObservation center r terminalCenter terminalWidth z ∈ observed
  oldSmooth : ContDiffOn ℝ ∞ old mat.region
  columnsSmooth : ContDiffOn ℝ ∞ ((fun x : X ↦
    (reserveVector x,(fun j ↦ weights j x),(fun j ↦ weights j x • directions j x),amplitude x)) :
      X → PulseProfileBudget.Raw V mat.modes) mat.region
  first : ∀ x ∈ mat.region, fderiv ℝ old x ∈ FirstJetClass.firstJets mat.firstBound mat.floor
  derivativeBudget : WeightedJetBound (J+1) oldWidth ((fun y ↦ center+(r : ℝ) • y) '' observed)
    (fderiv ℝ old) mat.sourcePrice
  columnsBudget : WeightedJetBound (J+1) oldWidth ((fun y ↦ center+(r : ℝ) • y) '' observed)
    ((fun x : X ↦ (reserveVector x,(fun j ↦ weights j x),(fun j ↦ weights j x • directions j x),amplitude x)) :
      X → PulseProfileBudget.Raw V mat.modes) mat.sourcePrice
  shape : JetBudget J oldWidth mat.region ((fun y ↦ center+(r : ℝ) • y) '' observed)
    (oldError old L model) (mat.shapePrice*err)
  unitWeights : ∀ y ∈ domain, ∑ j, weights j (center+(r : ℝ) • y) = 1
  normal : ∀ y ∈ domain, let x := center+(r : ℝ) • y
    reserveVector x ∈ PolarGap.firstJetNormal (fderiv ℝ old x) ∧
      ∀ j, weights j x ≠ 0 → directions j x ∈ PolarGap.firstJetNormal (fderiv ℝ old x)
  annihilates : ∀ y ∈ domain, ∀ p q : X, let x := center+(r : ℝ) • y
    inner ℝ (model x p q) (reserveVector x) = 0 ∧ ∀ j, weights j x ≠ 0 → inner ℝ (model x p q) (directions j x) = 0
  chartMaximal : chart ∈ IsManifold.maximalAtlas IM ∞ M
  coordsOpen : IsOpen coordinates
  coordsTarget : coordinates ⊆ chart.target
  onChart : MapsTo (fun y ↦ center+(r : ℝ) • y) domain coordinates
  representsOld : EqOn (F i ∘ (chart.symm : X → M)) old coordinates
  representsNew : EqOn (F (i+1) ∘ (chart.symm : X → M))
    (PulsePhysicalStage.physicalMap old (2*Real.pi) (pulseAcceleration reserveVector weights directions)
      amplitude mat.phase r (slope i)) coordinates
  bought : ∀ y ∈ domain, ∀ p q : X, let x := center+(r : ℝ) • y
    chartTensorField chart (fun x ↦ (H i x).toLinearMap₁₂) x p q =
      (slope i)^2 * debit (pulseAcceleration reserveVector weights directions) amplitude mat.phase x p q

/-- Simultaneously price finitely many pulse materials. Late pulse windows
can depend on the amplitude and the old shape. The common coefficient
enters the backward recursion before any stage ratios are selected. -/
theorem exists_finite_pulse_metric_price {Labels : Type*} [Fintype Labels]
    (materials : Labels → FinitePulseMaterial n) (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : Labels,
      ∀ (F : ℕ → M → V) (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (chart : OpenPartialHomeomorph M X)
        (c : X) (s r oldWidth : Scale) (z : X) (L err : ℝ),
      (r : ℝ) ≤ oldWidth → (oldWidth : ℝ) ≤ 1 → 0 < L → slope i = L*(r : ℝ) → slope i ≤ 1 → 0 ≤ err →
      ContMDiff IM IV ∞ (F i) → ContMDiff IM IV ∞ (F (i+1)) →
      FinitePulseChart (materials l) J F H slope i chart c s r oldWidth z L err →
      Nonempty (NativeStageMetricWindow J F H slope i chart c s r z (K*(err+(r : ℝ)/(oldWidth : ℝ)+slope i))) := by
  classical
  choose fee positive applyPulse using fun l ↦ exists_actual_pulse_stage_metric_budget.{u} J (materials l).modes
    (materials l).phase (materials l).body (materials l).region (materials l).compactBody (materials l).openRegion
    (materials l).enclosed (materials l).smoothPhase (materials l).firstBound (materials l).floor
    (materials l).sourcePrice (materials l).shapePrice (materials l).positiveFloor
    (materials l).sourceNonnegative (materials l).shapeNonnegative
  let K := 1+∑ l, fee l
  have total : 0 ≤ ∑ l, fee l := Finset.sum_nonneg (fun l _ ↦ (positive l).le)
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro l F H slope i chart c s r oldWidth z L err size oldUnit hL strength small errPos oldSmooth newSmooth w
  have actual := applyPulse l w.old w.reserveVector w.weights w.directions w.amplitude w.model w.center r oldWidth
    L (slope i) err w.domain w.observed w.openDomain w.observedDomain w.inMaterial w.onBody size oldUnit hL
    strength small errPos w.oldSmooth w.columnsSmooth w.first w.derivativeBudget w.columnsBudget w.shape
    w.unitWeights w.normal w.annihilates M F H slope i chart w.chartMaximal rfl oldSmooth newSmooth
    w.coordinates w.coordsOpen w.coordsTarget w.onChart w.representsOld w.representsNew w.bought
  have weight : 0 ≤ err+(r : ℝ)/(oldWidth : ℝ)+slope i := by
    rw [strength]
    exact _root_.add_nonneg (_root_.add_nonneg errPos
      (div_nonneg r.property.le oldWidth.property.le)) (mul_nonneg hL.le r.property.le)
  have below : fee l ≤ K :=
    (Finset.single_le_sum (fun l _ ↦ (positive l).le) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨⟨w.center,w.domain,w.observed,w.openDomain,w.observedDomain,w.sample,
    actual.1.le (mul_le_mul_of_nonneg_right below weight)⟩⟩

end Pulse

/-- The weighted signed tensor controls the normalized original residual
on the attained map. The raw slow remainder of the debit is the only raw
metric quantity on the right. -/
theorem InstalledStageMetricRows.originalResidual_jet {A : BufferedScalarAtlas «ι» n M} {J m : ℕ}
    {c : «ι» → X} {s : Scale} {F : ℕ → M → V} {H : ℕ → Debit} {slope : ℕ → ℝ} {μ η : ℝ}
    (rows : InstalledStageMetricRows A J m c s F H slope μ η)
    (g : MetricData) (hμ : 0 < μ) (hslope : ∀ i < m, 0 < slope i)
    (hF : ∀ i ≤ m, ContMDiff IM IV ∞ (F i)) (hH : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i))
    (a : «ι») (z : X) (seen : z ∈ A.observationSet c s a) (k : ℕ) (hk : k ≤ J)
    (rawPrice : ℝ) (slow : ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ (A.chart a) (c a) s) z‖ ≤ rawPrice) :
    ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart (A.chart a) (c a) s)) z‖ ≤ rawPrice+η := by
  have nonnegative : 0 ≤ η := (norm_nonneg _).trans (rows.total a z seen k hk)
  have bound := nativeInstallation_jet_le g F H slope m hμ hslope hF hH (A.chart a) (A.smoothChart a) (c a) s
    (nativeOuterCutoff_support_in_chart (A.supportCutoff a) (c a) s seen) k rawPrice
    (initialStageTolerance μ slope m η) slow (fun i hi ↦ rows.stage i hi a z seen k hk)
  exact bound.trans (_root_.add_le_add (le_refl rawPrice)
    (initialStageTolerance_charge slope m nonnegative hμ hslope))

/-- If the debit is the actual sum of this finite installation, its slow
remainder is the observed raw horizontal defect on the same chart. The
complete output therefore needs no independent terminal residual. -/
theorem InstalledStageMetricRows.spray_entrance {A : BufferedScalarAtlas «ι» n M} (hn : 7 ≤ n)
    (b : ℕ → TransferBlock) (g g' : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (positive : ∀ r, 0 < analytic r) (base : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1))
    (debit : Debit) (C a η : ℝ) (spray : PhysicalSpraySource hn g g' base δgraph f fRef u debit C a η)
    (J m : ℕ) (grade : (b 0).grade ≤ J) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ)
    (F : ℕ → M → V) (H : ℕ → Debit) (slope : ℕ → ℝ)
    (raw : F 0 = initialCriticalGraph hn δgraph u base)
    (split : ∀ x v w, (∑ i ∈ Finset.range m, H i x v w) = debit x v w)
    (hslope : ∀ i < m, 0 < slope i) (hF : ∀ i ≤ m, ContMDiff IM IV ∞ (F i))
    (hH : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i))
    (rawClass : RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u base) μ
      (physicalInitialAmplitude A b analytic ρ hρ) J s)
    (rows : InstalledStageMetricRows A J m c s F H slope μ (physicalInitialAmplitude A b analytic ρ hρ/2)) :
    let h := physicalInitialAmplitude A b analytic ρ hρ
    let spec := physicalInitialAmplitude_spec A b analytic ρ hρ positive
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 (spec.2.1.trans_lt (by norm_num))
    BlockEntrance (PhysicalIterationStandard A c s hs b g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A b analytic ρ hρ) ρ 0 start ∧
      ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart (A.chart j) (c j) s)) z‖ ≤ h := by
  intro h spec start
  refine ⟨RealizedSprayNativeClass.blockEntrance hn A b g g' analytic ρ hρ positive base δgraph f fRef u debit
    C a η spray.raw μ hμ J grade c s hs rawClass F H slope m raw split hslope hF hH
    (fun i hi j z hz k hk ↦ rows.stage i hi j z hz k (hk.trans grade)),?_⟩
  intro j z hz k hk
  have physical : c j+(s : ℝ) • z ∈ tsupport (A.cutoff j) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff j) (c j) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  have slow : ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ (A.chart j) (c j) s) z‖ ≤ h/2 := by
    rw [raw,nativeInstallationRemainder_eq_horizontal g g' _ u debit H m spray.raw.graphGram split]
    exact rawClass.horizontal.tensor j (c j) s le_rfl z physical k hk
  exact (rows.originalResidual_jet g hμ hslope hF hH j z hz k hk (h/2) slow).trans (by linarith)

/-- A genuine ordinary-stage or terminal-stage producer may share its
smaller coefficient with the prepaid family of pulse prices. -/
def NativeStageMetricWindow.raise {J : ℕ} {F : ℕ → M → V} {H : ℕ → Debit} {slope : ℕ → ℝ}
    {i : ℕ} {chart : OpenPartialHomeomorph M X} {c : X} {s r : Scale} {z : X} {B K : ℝ}
    (w : NativeStageMetricWindow J F H slope i chart c s r z B) (bound : B ≤ K) :
    NativeStageMetricWindow J F H slope i chart c s r z K :=
  ⟨w.origin,w.domain,w.observed,w.openDomain,w.included,w.sample,w.metric.le bound⟩

/-- The price for a finite library of pulse materials and a price fixed by
the other stage producers are combined before the backward election. On
a pulse branch the old shape, first-jet floor, debit and applied physical
map are used to construct the stage table. Other stages use their own
true local table at their performed radius. The one debit decomposition
and the initial spray identify the slow part of the final residual. -/
theorem exists_mixed_installation_metric_entrance {Labels : Type*} [Fintype Labels]
    (A : BufferedScalarAtlas «ι» n M) (b : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (positive : ∀ r, 0 < analytic r) (J m : ℕ) (grade : (b 0).grade ≤ J)
    (materials : Labels → FinitePulseMaterial n) (other : ℝ) (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let h := physicalInitialAmplitude A b analytic ρ hρ
    let spec := physicalInitialAmplitude_spec A b analytic ρ hρ positive
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 (spec.2.1.trans_lt (by norm_num))
    ∃ K : ℝ, 0 < K ∧ other ≤ K ∧
    let δ := (h/2)/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, ∃ positiveRatio : ∀ i, 0 < t i,
      (∀ i, t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧ 0 < totalRatio τ t ∧
      ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ 1 → ∀ (r₀ : Scale), (r₀ : ℝ) ≤ 1 →
      ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
        (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
        let μ := amplitude*totalRatio τ t
        0 < μ ∧ μ ≤ 1 ∧ μ = (amplitude/(r₀ : ℝ))*(s : ℝ) ∧
        (∀ i, (s : ℝ)/(width i : ℝ) = tailRatio τ t i ∧ (s : ℝ) ≤ width i ∧
          (width i : ℝ)/(stagePrecedingWidth t positiveRatio r₀ i : ℝ) = t i) ∧
        ∀ (hn : 7 ≤ n) (g g' : MetricData) (base : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1))
          (debit : Debit) (C a η : ℝ), PhysicalSpraySource hn g g' base δgraph f fRef u debit C a η →
        ∀ (c : «ι» → X) (F : ℕ → M → V) (H : ℕ → Debit) (slope : ℕ → ℝ) (err : ℕ → ℝ≥0),
          F 0 = initialCriticalGraph hn δgraph u base →
          (∀ x v w, (∑ i ∈ Finset.range m, H i x v w) = debit x v w) →
          (∀ i : Fin m, slope i.val = amplitude*prefixRatio t i) →
          (err 0 : ℝ) ≤ δ*(totalRatio τ t)^2 →
          (∀ i : Fin m, (err (i.val+1) : ℝ) ≤ K*((err i.val : ℝ)+t i+slope i.val)) →
          (∀ i ≤ m, ContMDiff IM IV ∞ (F i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i)) →
          RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u base) μ h J s →
          (∀ j, ∀ z ∈ A.observationSet c s j, ∀ i : Fin m,
            (∃ l : Labels, Nonempty (FinitePulseChart (materials l) J F H slope i.val (A.chart j) (c j)
              s (width i) (stagePrecedingWidth t positiveRatio r₀ i) z (amplitude/(r₀ : ℝ)) (err i.val))) ∨
            Nonempty (NativeStageMetricWindow J F H slope i.val (A.chart j) (c j) s (width i) z
              (other*((err i.val : ℝ)+t i+slope i.val)))) →
          (∀ i : Fin m, μ/slope i.val = (s : ℝ)/(width i : ℝ)) ∧
          InstalledStageMetricRows A J m c s F H slope μ (h/2) ∧
          BlockEntrance (PhysicalIterationStandard A c s hs b g (F m) ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
            (physicalUniformThreshold A b analytic ρ hρ) ρ 0 start ∧
          ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
            ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart (A.chart j) (c j) s)) z‖ ≤ h := by
  classical
  intro h spec start
  obtain ⟨pulsePrice,pulsePos,pulse⟩ := exists_finite_pulse_metric_price (M := M) materials J
  let K := max pulsePrice other
  have hK : 0 < K := pulsePos.trans_le (le_max_left _ _)
  refine ⟨K,hK,le_max_right _ _,?_⟩
  intro δ
  obtain ⟨t,ratios,total,plan⟩ := exists_finite_stage_metric_rows A J m K (h/2) τ hK.le (half_pos spec.1) hτ hτ₁
  let pos := fun i ↦ (ratios i).1
  have unit := fun i ↦ (ratios i).2.1
  refine ⟨t,pos,fun i ↦ (ratios i).2,total,?_⟩
  intro amplitude hA hA1 r₀ oldUnit
  obtain ⟨width,s,ofPrefix,finalWidth,hμ,muWidth,sizes,read⟩ := plan amplitude hA hA1 r₀
  have totalSmall : totalRatio τ t ≤ 1 :=
    (mul_le_of_le_one_right hτ.le (Finset.prod_le_one₀ (fun i _ ↦ (pos i).le) (fun i _ ↦ unit i))).trans hτ₁
  have hs : (s : ℝ) ≤ 1 := by
    rw [finalWidth]
    exact (mul_le_of_le_one_right r₀.property.le totalSmall).trans oldUnit
  have units := backward_stage_physical_units t pos unit r₀ oldUnit amplitude width ofPrefix
  refine ⟨width,s,hs,ofPrefix,finalWidth,hμ,(mul_le_of_le_one_right hA.le totalSmall).trans hA1,muWidth,
    fun i ↦ ⟨(sizes i).1,(sizes i).2,(units i).2.2.1⟩,?_⟩
  intro hn g g' base δgraph f fRef u debit C a η spray c F H slope err raw split same e0 recur smooth smoothD native windows
  have slopePos (i : ℕ) (hi : i < m) : 0 < slope i := by
    rw [same ⟨i,hi⟩]
    exact mul_pos hA (Finset.prod_pos (fun j _ ↦ pos j))
  have slopeSmall (i : Fin m) : slope i.val ≤ 1 := by
    rw [same i]
    exact (mul_le_of_le_one_right hA.le
      (Finset.prod_le_one₀ (fun j _ ↦ (pos j).le) (fun j _ ↦ unit j))).trans hA1
  have physicalSlope (i : Fin m) : slope i.val = (amplitude/(r₀ : ℝ))*(width i : ℝ) :=
    (same i).trans (units i).2.2.2
  have fullRows := read c F H slope (fun i ↦ (err i : ℝ)) same (err 0).property e0 recur
  have paid : InstalledStageMetricRows A J m c s F H slope (amplitude*totalRatio τ t) (h/2) := by
    apply fullRows
    intro j z seen i
    have rowNonneg : 0 ≤ (err i.val : ℝ)+t i+slope i.val :=
      add_nonneg (add_nonneg (err i.val).property (pos i).le) (slopePos i.val i.isLt).le
    rcases windows j z seen i with usedPulse | usedOther
    · obtain ⟨l,⟨w⟩⟩ := usedPulse
      have budget := pulse l F H slope i.val (A.chart j) (c j) s (width i)
        (stagePrecedingWidth t pos r₀ i) z (amplitude/(r₀ : ℝ)) (err i.val)
        (units i).2.1 (units i).1 (div_pos hA r₀.property) (physicalSlope i) (slopeSmall i) (err i.val).property
        (smooth i.val i.isLt.le) (smooth (i.val+1) (by omega)) w
      rw [(units i).2.2.1] at budget
      exact budget.map (fun cell ↦ cell.raise (mul_le_mul_of_nonneg_right (le_max_left _ _) rowNonneg))
    · exact usedOther.map (fun cell ↦ cell.raise (mul_le_mul_of_nonneg_right (le_max_right _ _) rowNonneg))
  refine ⟨?_,paid,InstalledStageMetricRows.spray_entrance hn b g g' analytic ρ hρ positive base δgraph f fRef u
    debit C a η spray J m grade c s hs _ hμ F H slope raw split slopePos smooth smoothD native paid⟩
  intro i
  rw [muWidth,physicalSlope i]
  exact mul_div_mul_left _ _ (div_ne_zero hA.ne' r₀.property.ne')

end CriticalEmbedding.Endpoint

