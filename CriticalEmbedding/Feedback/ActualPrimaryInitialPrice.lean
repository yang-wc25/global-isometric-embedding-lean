import CriticalEmbedding.Feedback.ActualPrimaryKernelPrice
import CriticalEmbedding.Feedback.ActualPrimaryForced

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- The full velocity bill pays for the two factors in a folded row.
The same projected seed is measured for all spatial moments. -/
abbrev RegisteredActualFullKernelSeedPrice (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (anchor : M)
    (bill : ℝ) (J N : ℕ) (B I : ℝ) (c : X) (d : Pos)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) : Prop :=
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let z := site.chart o anchor
    let R := max 1 ((2*r+dist z c)/(d:ℝ))
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let rawRe := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) Complex.ofRealCLM
    let rawIm := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ∀ m : ℕ, m ≤ N → m ≤ J →
      let rowFee := (2:ℝ)^m*C*(‖integerFeedbackStressRead N₁.stress‖*((2:ℝ)^m*bill*bill))
      let rawFee := ‖rawRe‖*rowFee+‖rawIm‖*rowFee
      RegisteredActualKernelMoments seed m R rawFee (registeredActualProjectionPrice n m B I)

/-- The elected table prices every seed with the actual pointwise
kernel reading and support. -/
abbrev RegisteredActualFullKernelPrice (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (bill : ℝ) (J N : ℕ) (B I : ℝ) (c : X) (d : Pos) : Prop :=
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let K := (N₁.row c).ker
    let x := fun y : X => c+(d:ℝ) • y
    ∀ seed : SchwartzMap X (K →L[ℝ] ℂ),
      (∀ y (q : K),
        let p := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
        seed y q = ((rows.1 (x y) p : ℂ)+Complex.I*(rows.2 (x y) p : ℂ))/2) →
      tsupport seed ⊆ x ⁻¹' tsupport source →
      RegisteredActualFullKernelSeedPrice site par o P anchor bill J N B I c d seed

/-- Narrow the mask to the harmonic width, restrict the elected clock
pair to the projection ball, and read the original seed at unit width. -/
theorem registered_actual_full_kernel_price (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (bill : ℝ) (J N : ℕ) (B I : ℝ) (c : X) (d : Pos)
    (named : W.label = sampledPrimaryLabel)
    (projectionPrices : RegisteredActualProjectionPrices site par (o:=o) P J B I anchor)
    {θ : M → ℝ} {V₀ : Set M} {w : Pos} {center : X} {width : ℝ} :
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let chart := site.chart o
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
    let pair := fun y => fullIntegerVelocityOperators tab chart y (some slot)
    (d:ℝ) ≤ mesh →
    RegisteredActualOwnerPrice site N mesh V₀ mask θ o →
    RegisteredActualProjectionWindow site par w o center width P.window V₀ mask anchor →
    (∀ m ≤ J, RegisteredClockJet m d chart.target pair bill) →
    RegisteredActualFullKernelPrice site par o P W src other wave slot mask anchor bill J N B I c d := by
  intro mesh₀ actual₀ chart₀ tab pair fit owner projection clocks
  unfold RegisteredActualFullKernelPrice
  intro actual chart source ka label rows K x seed read support
  unfold RegisteredActualFullKernelSeedPrice
  intro mesh cmp r z R C rawRe rawIm m maskOrder order rowFee rawFee
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cut,_,_⟩ := owner
  obtain ⟨_,_,_,_,_,_,held,under,_,window,_⟩ := projection
  let O := ball z (2*r)
  have inside : O ⊆ chart.target := window.trans inter_subset_right
  have paid : ForcingJet N mesh univ univ source C := cut
  have localCut : ForcingJet m d O O source C := by
    simpa only [max_eq_left ((div_le_one mesh.property).mpr fit),one_pow,one_mul] using
      paid.change_width (v:=d) maskOrder (subset_univ O) (subset_univ O)
  have clock : RegisteredClockJet m d O pair bill := by
    obtain ⟨left,right⟩ := clocks m order
    constructor
    · simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
        left.change_width (v:=d) (le_rfl : m ≤ m) inside inside
    · simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
        right.change_width (v:=d) (le_rfl : m ≤ m) inside inside
  obtain ⟨realRow,imagRow⟩ := registered_actual_double_row_price actual W W W named N₁.stress
    slot o m d O isOpen_ball inside source localCut clock
  let raw := fun w => Complex.ofRealCLM.comp (rows.1 w) + Complex.I • (Complex.ofRealCLM.comp (rows.2 w))
  let proj := fun w => metricKernelProjection (N₁.metric w) (N₁.row w)
  have unit : ForcingJet m ⟨1,one_pos⟩ (x ⁻¹' O) (x ⁻¹' O) (raw ∘ x) rawFee :=
    registered_actual_folded_unit_offset (mesh:=d) (le_rfl : m ≤ m) c d le_rfl isOpen_ball
      realRow imagRow
  have wider : (d:ℝ) ≤ 2*(mesh:ℝ) :=
    fit.trans (le_mul_of_one_le_left mesh.property.le (by norm_num : (1:ℝ) ≤ 2))
  exact registered_actual_kernel_reading K c d z (2*r) raw proj seed unit
    (projectionPrices m order d wider) (fun _ hy => under (held (support hy))) read

#print axioms registered_actual_full_kernel_price

/-- Keep the original forced inverse and the additional moment bounds
on one seed. The inverse retains its original derivative orders. -/
abbrev RegisteredActualFullForcedKernelSource (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (χ : X → ℝ) (bill : ℝ) (fullJ : ℕ) : Prop :=
    ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
      RegisteredActualForcedKernelReceipt site par o P W src other wave slot mask anchor
        rate J N J₀ B I c d A floor cap ε lower upper j center t χ seed ∧
      RegisteredActualFullKernelSeedPrice site par o P anchor bill fullJ N B I c d seed

/-- Use the reading and support from the forced receipt itself. -/
theorem registered_actual_full_forced_kernel_source (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (χ : X → ℝ) (bill : ℝ) (fullJ : ℕ)
    (forced : RegisteredActualForcedKernelSource site par o P W src other wave slot mask anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t χ)
    (fullPrice : RegisteredActualFullKernelPrice site par o P W src other wave slot mask anchor
      bill fullJ N B I c d) :
    RegisteredActualFullForcedKernelSource site par o P W src other wave slot mask anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t χ bill fullJ := by
  obtain ⟨seed,receipt⟩ := forced
  exact ⟨seed,receipt,fullPrice seed receipt.1 receipt.2.1⟩

#print axioms registered_actual_full_forced_kernel_source

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
