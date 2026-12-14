import CriticalEmbedding.Feedback.HistoryReferenceNormal

/-! In the quantitative partition the topological support reaches
the four-width sphere. Its closure lies in the assigned eight-width
region. The cut estimate and the entire signed history charge are
taken at their original widths. -/

noncomputable section
open Set Function Filter Metric MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation Endpoint
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n stage : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

variable {M idx : Type*} [Fintype idx] [DecidableEq idx] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
  {i : idx} {k : ℕ} {«D» : NormalMeanChart S k site.G (site.chart i) site.slope}

local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)

variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] {Kθ : Set P}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

@[reducible] private local instance supportedPlanChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance supportedPlanChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

def supportedHistoryPlan
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : Tensor) (C : ℝ) (degree J grade order : ℕ) (u w d v : Pos)
    (read : J+1 ≤ grade) (high : J+1 ≤ order) (width : (v:ℝ) ≤ u)
    (seen : «D».domain ⊆ site.obs i)
    (source : «D».domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ «D».domain, «D».metric z = metric)
    (rowFee inverseFee cutFee B c targetFee : ℝ)
    (ni : 0 ≤ inverseFee) (hb : 0 ≤ B) (hc : 0 < c)
    (geo : PurchasedNormalRowBounds «D» metric order «D».domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (localized : tsupport mask ⊆ (site.chart i).symm '' «D».support)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (J+1) u univ cut cutFee)
    (price : Priced site T grade w targetFee)
    (data : ∀ (q : Fin (degree+1)) (a : I), G.Coefficients a
      (constructedMeanGrade A (fun z => «D».readGlobalMeanTensor T z.1) C
        (G.table pol).operator (degree-q.val)).2)
    (raw : ∀ j ≤ degree, G.NativeHistoryBound pol T C j (J+1) w B c) :
    NormalPlan S site T J v d := by
  have readGeo := geo.2 v (by linarith only [width,u.property]) «D».domain Subset.rfl
  exact {
    owner := i
    rank := k
    chart := «D»
    body := by
      rintro _ ⟨z,hz,rfl⟩
      have placed : z ∈ (site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i) :=
        interior_subset (source («D».buffered hz))
      exact placed.2
    angle := ↥Kθ
    measurable := inferInstance
    cover := A
    table := G.table pol
    base := C
    degree := degree
    inverseOrder := order+513
    rowFee := rowFee
    frameFee := 2
    inverseFee := inverseFee
    cutFee := cutFee
    fee := fun j => (max 1 ((v:ℝ)/w))^(J+1) * (((d:ℝ)/w)^j *
      (normalMomentPrice n (Fintype.card I) j B c +
        if j = 0 then ‖integerFeedbackStressRead «D».stress‖ * targetFee else 0))
    nn := ni
    rows := ⟨readGeo.1.1,fun b h => readGeo.1.2 b (h.trans high)⟩
    frame := ⟨readGeo.2.2.1,fun b h => readGeo.2.2.2 b (h.trans high)⟩
    inverse := fun z hz => by rw [fixed z hz]; exact geo.1 z hz
    mask := mask
    smooth := reg
    supported := localized
    cut := history_room_mask («D»:=«D») mask cut agree smooth jet width
    paid := G.history_normal_jets pol T C degree (J+1) w d v data hb hc raw
      (history_room_target («D»:=«D») seen read price) }

#print axioms supportedHistoryPlan

end CriticalEmbedding.Feedback.PhysicalBand

open Set Filter Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe uAngle
variable {n k stage depth N : ℕ} {idx M I : Type*} {P : Type uAngle} {S : Type} [Fintype idx] [DecidableEq idx]
  [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx}
  (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
  (A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 Kθ)
  (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

local notation "R₀" => historyDividedChart (site:=site) (i:=i) R
local notation "A₀" => historyDividedCover R A
local notation "G₀" => historyDividedFamily R A G
local notation "pol₀" => history_divided_energy R A G pol

@[reducible] private local instance closedPlanChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance closedPlanChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

theorem closed_history_reference_normal (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (T : Tensor) (C : ℝ) (degree grade order sheets : ℕ) (u : Pos)
    (read : N+3 ≤ grade) (high : N+3 ≤ order) (count : Fintype.card I ≤ sheets)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee target : ℝ) (ni : 0 ≤ inverseFee)
    (fp : 0 ≤ targetFee) (ft : targetFee ≤ target)
    (geo : PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)))
    (outer : closedBall center (8*(u:ℝ)) ⊆ R.support)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N+3) u univ cut cutFee)
    (data : ∀ (q : Fin (degree+1)) (a : I), G.Coefficients a
      (constructedMeanGrade A (fun z => R.readGlobalMeanTensor T z.1) C
        (G.table pol).operator (degree-q.val)).2)
    {B : ℕ → ℝ} {c K L : ℝ} (hb : ∀ j ≤ degree, 0 ≤ B j) (hc : 0 < c)
    (hk : 0 ≤ K) (hl : G.law₀.real univ ≤ L) (input : ℕ) (needed : N+3 ≤ input) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let chart := normalMeanChartPrice site (N+2)
    let price := triangularHistoryPrice degree B c K L
    let bill := historyNormalCoefficient R.stress k N degree sheets chart
      rowFee inverseFee cutFee price (c/2) target
    (v:ℝ) ≤ u → Priced site T grade w targetFee →
    (∀ j ≤ degree, G.NativeHistoryBound pol T C j input w price (c/2)) →
    ∃ plan : NormalPlan.{_,_,uAngle} S site T (N+2) v d,
      plan.owner = i ∧ plan.mask = mask ∧ plan.chart.domain = R.domain ∧
      plan.chart.support = R.support ∧ plan.region = (site.chart i).symm '' R.support ∧
      plan.nominal = (fun z => mask ((site.chart i).symm z) • normalMeanStressReader R.stress
        (R.readGlobalMeanTensor T z + polynomialNormalDifference R A (G.table pol) T C d degree z)) ∧
      (chart:ℝ)*plan.price ≤ |bill| * h^(-par.η) := by
  intro h v w d chart price bill width paid raw
  have nn : 0 ≤ price := triangularHistoryPrice_nonneg hb hk (measureReal_nonneg.trans hl)
  have normalized : ∀ j ≤ degree, (G₀).NativeHistoryBound pol₀ T C j (N+3) w price (c/2) := by
    intro j hj q a b x hx y l₀ hl₀
    rw [history_divided_grade R A G pol T C,history_reference_reading R A G pol]
    exact raw j hj q a b x hx y l₀ (hl₀.trans needed)
  let rows (p : Fin (degree+1)) (a : I) : (G₀).Coefficients a
      (constructedMeanGrade A₀ (fun z => (R₀).readGlobalMeanTensor T z.1) C
        ((G₀).table pol₀).operator (degree-p.val)).2 := by
    rw [history_divided_grade R A G pol T C]
    exact historyDividedCoefficients R A G (data p a)
  have localized : tsupport mask ⊆ (site.chart i).symm '' R.support := by
    intro x hx
    obtain ⟨src,inner⟩ := subordinate hx
    have here : site.chart i x ∈ closedBall center (4*(u:ℝ)) := inner
    have fit : 4*(u:ℝ) ≤ 8*(u:ℝ) := by linarith only [u.property]
    exact ⟨site.chart i x,outer (closedBall_subset_closedBall fit here),(site.chart i).left_inv src⟩
  let plan := supportedHistoryPlan («D»:=R₀) (G₀) pol₀ T C degree (N+2) grade order u w d v
    read high width seen source metric fixed rowFee inverseFee cutFee price (c/2) targetFee
    ni nn (half_pos hc) geo mask reg localized cut agree smooth jet paid rows normalized
  refine ⟨plan,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [← history_reference_polynomial R A G pol T C d degree] <;> rfl
  exact history_normal_price R.stress par enough positive site.positive small l
    k degree count chart rowFee inverseFee cutFee price (c/2) nn fp ft

#print axioms closed_history_reference_normal

end CriticalEmbedding.Feedback.PhysicalBand
