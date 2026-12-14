import CriticalEmbedding.Feedback.HistoryDividedFamily
import CriticalEmbedding.Feedback.HistoryNativeBounds
import CriticalEmbedding.Feedback.HistoryNormalReserve

/-! # The normal room at the original Gaussian table

The coefficient extensions and tensor estimates are taken at the
original physical chart. The normal displacement is placed at the
divided chart. Its nominal tensor and price refer to the same table,
the same two successive widths and the same signed history.
-/

noncomputable section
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

/-- Reuse the polynomial extension itself, including its domain of
validity, compact centres, and original angular density. -/
def historyDividedCoefficients {a : I} {t : MeanIntensityField A}
    (rows : G.Coefficients a t) : (G₀).Coefficients a t where
  buffer := rows.buffer
  openBuffer := rows.openBuffer
  centers := rows.centers
  inside := rows.inside
  placed := rows.placed
  raw := rows.raw
  smooth := rows.smooth
  marks := rows.marks
  density := rows.density
  smoothDensity := rows.smoothDensity
  certified := rows.certified
  compactCenters := rows.compactCenters
  compact := rows.compact
  contains := rows.contains
  definite := rows.definite

#print axioms historyDividedCoefficients

/-- Transfer only the Taylor data, before taking the negative offset
derivative. No derivative is expanded through an angular integral. -/
theorem history_reference_reading (a : I) (t : MeanIntensityField A) (j q : ℕ) (y : X) :
    (G₀).nativeReading pol₀ a t j q y = G.nativeReading pol a t j q y := by
  funext z
  let L := (G.mother pol a).atNativeCenter z
  have same : ((G₀).mother pol₀ a).atNativeCenter z = historyDividedSource R A L := rfl
  unfold SpatialGaussianFamily.nativeReading
  rw [same]
  unfold MaterialPrimarySource.nativeTerm
  rw [history_divided_taylor] <;> rfl

theorem history_reference_polynomial (T : Tensor) (C d : ℝ) (degree : ℕ) :
    polynomialNormalDifference R₀ A₀ ((G₀).table pol₀) T C d degree =
      polynomialNormalDifference R A (G.table pol) T C d degree := by
  funext x
  unfold polynomialNormalDifference
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [history_divided_difference R A G pol T C]

#print axioms history_reference_reading
#print axioms history_reference_polynomial

@[reducible] private local instance referenceChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance referenceChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

theorem history_reference_normal (par : PhysicalFeedbackParameters n stage)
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
      (site.chart i) ⁻¹' ball center (4*(u:ℝ)))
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
  let plan := historyNormalPlan («D»:=R₀) (G₀) pol₀ T C degree (N+2) grade order u w d v
    read high width seen source metric fixed rowFee inverseFee cutFee price (c/2) targetFee
    ni nn (half_pos hc) geo mask reg center subordinate outer cut agree smooth jet paid rows normalized
  refine ⟨plan,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [← history_reference_polynomial R A G pol T C d degree] <;> rfl
  exact history_normal_price R.stress par enough positive site.positive small l
    k degree count chart rowFee inverseFee cutFee price (c/2) nn fp ft

#print axioms history_reference_normal

end CriticalEmbedding.Feedback.PhysicalBand
