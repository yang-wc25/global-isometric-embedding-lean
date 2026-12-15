import CriticalEmbedding.Feedback.PhysicalFixedJointPurchase
import CriticalEmbedding.Feedback.PhysicalClosedRows
import CriticalEmbedding.Feedback.PhysicalClosedNormal
import CriticalEmbedding.Feedback.PhysicalLayerQuote

/-! Use the history that paid for the joint nodes to build its own
normal chart and the occupied rows. Every coefficient of the normal
bill uses an earlier numerical price or the fixed atlas. -/

noncomputable section
open Set Filter Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
open Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k stage depth N : ℕ} {idx M : Type*} {P I S : Type} [Fintype idx] [DecidableEq idx]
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

@[reducible] private local instance jointChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance jointChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

def jointNormalCost (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (k N J q degree count : ℕ) (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c)
    (rowFee inverseFee cutFee : ℝ) : ℝ :=
  let m := max (J+q+n+1) (N+3)
  let C := historyPurchaseBase tensor R₀ initial floor
  let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
  let source := historySourceRate tensor c spatial hc C R₀ mass
  let price := triangularHistoryPrice degree (fun j => source (m+degree-j) (fee j)) (c/2) 1 mass
  historyNormalCoefficient tensor k N degree count (earlyNormalChartPrice atlas win (N+2))
    rowFee inverseFee cutFee price ((c/2)/2) initial

theorem joint_normal_rows (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : R.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : Tensor) (J q degree grade order count cap L : ℕ) (u : Pos)
    (read : N+3 ≤ grade) (high : N+3 ≤ order) (size : Fintype.card I ≤ count) (slots : L ≤ cap)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c) (hl : G.law₀.real univ ≤ mass)
    (fp : 0 ≤ targetFee) (ft : targetFee ≤ initial)
    (geo : PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)))
    (outer : closedBall center (8*(u:ℝ)) ⊆ R.support)
    (collar : closedBall center (16*(u:ℝ)) ⊆ R.domain)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N+3) u univ cut cutFee)
    (charge atom error : ℝ) (upper : charge ≤ atom) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J+q+n+1) (N+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let B := fun j : ℕ => historySourceRate tensor c spatial hc C R₀ mass (m+degree-j) (fee j)
    let price := triangularHistoryPrice degree B (c/2) 1 mass
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    (v:ℝ) ≤ u → (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) → Priced site T grade w targetFee →
    Nonempty (∀ (p : Fin (degree+1)) (a : I), G.Coefficients a
      (constructedMeanGrade A (fun z => R.readGlobalMeanTensor T z.1) C
        (G.table pol).operator (degree-p.val)).2) →
    (∀ j ≤ degree, G.NativeHistoryBound pol T C j m w price ((c/2)/2)) →
    ∀ family : I → PhysicalStencil (samplingProbability G.law₀) n r,
    (∀ a, (family a).cut = flightWindow center u) →
    let room := G.activeRoom pol T C degree r d cut family
    (Injective room.code ∧ ∀ p : room.Point,
      (room.code p).1 < Fintype.card I ∧ (room.code p).2.1 < L) →
    (∀ p : room.Point,
      let z := physicalLatticeSite (r:ℝ) (room.code p).2.2
      cut z ≠ 0 ∧ room.mass p ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * charge) ∧
      IsClosed (room.body p) ∧ room.body p ⊆ site.window i ∧
      tsupport (room.positions.realPosition p) ⊆ room.body p ∧
      tsupport (room.positions.imagPosition p) ⊆ room.body p ∧
      ∀ x ∈ room.body p, ‖site.chart i x - z‖ ≤ (d:ℝ)*(2/h^par.β)) →
    let tensorField := fun z => normalMeanStressReader tensor
      (R.readGlobalMeanTensor T z + polynomialNormalDifference R A (G.table pol) T C d degree z)
    ForcingJet J d R.domain R.support ((fun z => cut z • tensorField z) - room.reading (site.chart i))
      (error*h^(3*blockExponent stage/8192)) →
    ∃ plan : NormalPlan.{_,_,0} S site T (N+2) v d,
      plan.owner = i ∧ plan.mask = mask ∧ plan.region = (site.chart i).symm '' R.support ∧
      (earlyNormalChartPrice atlas win (N+2):ℝ)*plan.price ≤ |bill| * h^(-par.η) ∧
      (Injective room.code ∧ ∀ p : room.Point, (room.code p).1 < count ∧ (room.code p).2.1 < cap) ∧
      (∀ p : room.Point,
        let z := physicalLatticeSite (r:ℝ) (room.code p).2.2
        room.mass p ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom) ∧
        IsClosed (room.body p) ∧ room.body p ⊆ plan.region ∧
        tsupport (room.positions.realPosition p) ⊆ room.body p ∧
        tsupport (room.positions.imagPosition p) ⊆ room.body p ∧
        ∀ x ∈ room.body p, ‖site.chart plan.owner x - z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ForcingJet J d plan.chart.domain plan.chart.support
        (plan.nominal - room.reading (site.chart plan.owner)) (error*h^(3*blockExponent stage/8192)) := by
  intro h v w d r m C fee B price bill width narrow paid data native family cuts room names rows tensorField approx
  obtain ⟨coeff⟩ := data
  have hb (j : ℕ) (_ : j ≤ degree) : 0 ≤ B j :=
    history_source_rate_nonneg tensor c spatial hc C R₀ mass _ _
  obtain ⟨plan,owner,sameMask,domain,support,region,nominal,normal⟩ :=
    closed_history_reference_normal R A G pol par enough positive small l T C degree grade order count u
      read high size seen source metric fixed rowFee inverseFee cutFee targetFee initial ni fp ft geo
      mask reg center subordinate outer cut agree smooth jet coeff hb (half_pos hc) zero_le_one hl m
      (le_max_right _ _) width paid native
  have placed := G.active_centers_in_chart pol T C degree r d cut family (fun a => by
    rw [cuts a,flight_window_support]
    exact collar)
  refine ⟨plan,owner,sameMask,region,?_,?_⟩
  · rw [early_normal_chart_price atlas win site sameAtlas sameWindow,stress] at normal
    exact normal
  · refine PhysicalSampleRoom.installed_closed_rows room plan par r u center cut
      ?_ ?_ ?_ narrow ?_ size slots upper names ?_ tensorField ?_ ?_
    · rw [sameMask,owner]
      exact subordinate
    · rw [support]
      exact outer
    · rw [sameMask,owner]
      exact agree
    · rw [owner]
      exact placed
    · rw [owner]
      exact rows
    · rw [nominal,sameMask,owner,stress]
    · rw [domain,support,owner]
      exact approx

#print axioms jointNormalCost
#print axioms joint_normal_rows
/-- Reuse the very same triangular history and occupied positions.
Only the normal read changes order; in particular its input degree,
table and target are the ones bought for the joint stencil. -/
theorem joint_normal_rows_with_fine_source (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : R.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : Tensor) (J q degree grade order count cap L : ℕ) (u : Pos)
    (read : N+3 ≤ grade) (high : N+3 ≤ order) (size : Fintype.card I ≤ count) (slots : L ≤ cap)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c) (hl : G.law₀.real univ ≤ mass)
    (fp : 0 ≤ targetFee) (ft : targetFee ≤ initial)
    (geo : PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)))
    (outer : closedBall center (8*(u:ℝ)) ⊆ R.support)
    (collar : closedBall center (16*(u:ℝ)) ⊆ R.domain)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N+3) u univ cut cutFee)
    (charge atom error : ℝ) (upper : charge ≤ atom) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J+q+n+1) (N+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let B := fun j : ℕ => historySourceRate tensor c spatial hc C R₀ mass (m+degree-j) (fee j)
    let price := triangularHistoryPrice degree B (c/2) 1 mass
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    (v:ℝ) ≤ u → (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) → Priced site T grade w targetFee →
    Nonempty (∀ (p : Fin (degree+1)) (a : I), G.Coefficients a
      (constructedMeanGrade A (fun z => R.readGlobalMeanTensor T z.1) C
        (G.table pol).operator (degree-p.val)).2) →
    (∀ j ≤ degree, G.NativeHistoryBound pol T C j m w price ((c/2)/2)) →
    ∀ family : I → PhysicalStencil (samplingProbability G.law₀) n r,
    (∀ a, (family a).cut = flightWindow center u) →
    let room := G.activeRoom pol T C degree r d cut family
    (Injective room.code ∧ ∀ p : room.Point,
      (room.code p).1 < Fintype.card I ∧ (room.code p).2.1 < L) →
    (∀ p : room.Point,
      let z := physicalLatticeSite (r:ℝ) (room.code p).2.2
      cut z ≠ 0 ∧ room.mass p ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * charge) ∧
      IsClosed (room.body p) ∧ room.body p ⊆ site.window i ∧
      tsupport (room.positions.realPosition p) ⊆ room.body p ∧
      tsupport (room.positions.imagPosition p) ⊆ room.body p ∧
      ∀ x ∈ room.body p, ‖site.chart i x - z‖ ≤ (d:ℝ)*(2/h^par.β)) →
    let tensorField := fun z => normalMeanStressReader tensor
      (R.readGlobalMeanTensor T z + polynomialNormalDifference R A (G.table pol) T C d degree z)
    ForcingJet J d R.domain R.support ((fun z => cut z • tensorField z) - room.reading (site.chart i))
      (error*h^(3*blockExponent stage/8192)) →
    ∃ plan : NormalPlan.{_,_,0} S site T (N+2) v d,
      plan.owner = i ∧ plan.mask = mask ∧ plan.region = (site.chart i).symm '' R.support ∧
      (earlyNormalChartPrice atlas win (N+2):ℝ)*plan.price ≤ |bill| * h^(-par.η) ∧
      (∀ (H : ℕ) (cutH : ℝ), H+3 ≤ grade → H+3 ≤ order → H+3 ≤ m →
        WeightedJetBound (H+3) u univ cut cutH →
        let fine : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∃ src : SourcePrices plan.fitted (H+2) fine,
          (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice plan.fitted ≤
            |historyNormalCoefficient tensor k H degree count (earlyNormalChartPrice atlas win (H+2))
              rowFee inverseFee cutH price ((c/2)/2) initial|) ∧
      (Injective room.code ∧ ∀ p : room.Point, (room.code p).1 < count ∧ (room.code p).2.1 < cap) ∧
      (∀ p : room.Point,
        let z := physicalLatticeSite (r:ℝ) (room.code p).2.2
        room.mass p ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom) ∧
        IsClosed (room.body p) ∧ room.body p ⊆ plan.region ∧
        tsupport (room.positions.realPosition p) ⊆ room.body p ∧
        tsupport (room.positions.imagPosition p) ⊆ room.body p ∧
        ∀ x ∈ room.body p, ‖site.chart plan.owner x - z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ForcingJet J d plan.chart.domain plan.chart.support
        (plan.nominal - room.reading (site.chart plan.owner)) (error*h^(3*blockExponent stage/8192)) := by
  intro h v w d r m C fee B price bill width narrow paid data native family cuts room names rows tensorField approx
  obtain ⟨coeff⟩ := data
  have hb (j : ℕ) (_ : j ≤ degree) : 0 ≤ B j :=
    history_source_rate_nonneg tensor c spatial hc C R₀ mass _ _
  obtain ⟨plan,owner,sameMask,domain,support,region,nominal,normal,buy⟩ :=
    closed_history_normal_with_fine_source R A G pol par enough positive small l T C degree grade order count u
      read high size seen source metric fixed rowFee inverseFee cutFee targetFee initial ni fp ft geo
      mask reg center subordinate outer cut agree smooth jet coeff hb (half_pos hc) zero_le_one hl m
      (le_max_right _ _) width paid native
  have placed := G.active_centers_in_chart pol T C degree r d cut family (fun a => by
    rw [cuts a,flight_window_support]
    exact collar)
  refine ⟨plan,owner,sameMask,region,?_,?_,?_⟩
  · rw [early_normal_chart_price atlas win site sameAtlas sameWindow,stress] at normal
    exact normal
  · intro H cutH gH oH iH jetH fine
    obtain ⟨src,chargeH⟩ := buy H cutH gH oH iH jetH
    refine ⟨src,?_⟩
    rw [← early_normal_chart_price atlas win site sameAtlas sameWindow,← stress]
    exact chargeH
  · refine PhysicalSampleRoom.installed_closed_rows room plan par r u center cut
      ?_ ?_ ?_ narrow ?_ size slots upper names ?_ tensorField ?_ ?_
    · rw [sameMask,owner]
      exact subordinate
    · rw [support]
      exact outer
    · rw [sameMask,owner]
      exact agree
    · rw [owner]
      exact placed
    · rw [owner]
      exact rows
    · rw [nominal,sameMask,owner,stress]
    · rw [domain,support,owner]
      exact approx

#print axioms joint_normal_rows_with_fine_source

/-- Reserve the terminal bill before the chart centres or fields are
known. The additional source is precisely the last-width receipt from
`joint_normal_rows_with_fine_source`, not a second choice of normals. -/
theorem joint_fine_assembly_entry
    (par : PhysicalFeedbackParameters n stage) (angle : par.η < blockExponent stage/400000)
    (rooms H : ℕ) (bill fineFee : ℝ) (fp : 0 < fineFee) :
    ∃ limit : Pos, ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M,
      site.exponent = blockExponent stage+2*par.β → site.amplitude ≤ (limit:ℝ) →
      let fine : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ {cnt : ℕ} {T : Tensor} {v d : Pos}
        (plans : Fin cnt → NormalPlan.{_,_,0} S site T (N+2) v d)
        (K fee : ℝ), 0 ≤ K →
        (∀ a, (normalMeanChartPrice site (N+2):ℝ)*(plans a).price ≤ K) →
        (∀ x : M, (Finset.univ.filter fun a => x ∈ (plans a).region).card ≤ rooms) →
        (rooms:ℝ)*K ≤ fee*site.δ^(-1:ℝ) →
        (∀ a, ∃ src : SourcePrices (plans a).fitted (H+2) fine,
          (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice (plans a).fitted ≤ |bill|) →
        ∃ W : Fin cnt → QuarticMeanField n M, (∀ a, RoomRead (plans a) (W a)) ∧
          ∀ U : PhysicalBand n M,
            Nonempty (LocalNormals S site (U.withNormals W) (N+2) v fee) ∧
            Nonempty (LocalNormals S site (U.withNormals W) (H+2) fine fineFee) := by
  obtain ⟨limit,gate⟩ := history_normal_gate par angle rooms bill fp
  refine ⟨limit,?_⟩
  intro site clock enter fine cnt T v d plans K fee nn cap overlap reserve high
  obtain ⟨unit,_,paid⟩ := gate site.amplitude site.positive enter
  have up : 1 ≤ site.amplitude^(-par.η) := by
    rw [Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le unit par.eta_pos.le)
  refine assemble_normal_plans_paired plans rooms K fee nn cap overlap reserve
    H fine bill fineFee high ?_
  refine (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (abs_nonneg bill) up) (Nat.cast_nonneg rooms)).trans ?_
  simpa only [MixedPhysicalSite.δ,clock] using paid

#print axioms joint_fine_assembly_entry

end CriticalEmbedding.Feedback.PhysicalBand
