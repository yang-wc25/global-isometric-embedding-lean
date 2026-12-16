import CriticalEmbedding.Feedback.PhysicalJointNormal
import CriticalEmbedding.Feedback.LayerFromRooms

/-! Apply the purchased law to a registered tuple, then give the resulting
coefficients and raw estimates directly to the reference normal
construction. The preceding global tensor supplies the local input
jets. No law, position or row is selected again. -/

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

open Endpoint.PhysicalAngles Endpoint.GaussianPrimary
universe uIdx
variable {n k stage depth N : ℕ} {idx : Type uIdx} {M : Type*} {P I S : Type} [Fintype idx] [DecidableEq idx]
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

@[reducible] private local instance appliedChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance appliedChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private abbrev appliedShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] appliedShapeAdd

theorem realize_joint_room_fine (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : R.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : Tensor) (J q degree grade order count cap L : ℕ) (u : Pos)
    (sufficient : max (J+q+n+1) (N+3)+degree ≤ grade) (long : q ≤ degree+1) (high : N+3 ≤ order) (size : Fintype.card I ≤ count) (slots : L ≤ cap)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c) (hl : G.law₀.real univ ≤ mass)
    (ft : targetFee ≤ initial)
    (geometry : PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)))
    (outer : R.support = closedBall center (8*(u:ℝ)))
    (collar : closedBall center (16*(u:ℝ)) ⊆ R.domain)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N+3) u univ cut cutFee)
    (μ : Measure P) [μ.IsAddHaarMeasure] (law : G.law₀ = compactMaterialHaar Kθ μ)
    (angular Rad cost total atom price : ℝ) (priceLe : price ≤ total)
    (draw : FixedJointHaarEstimate.{uIdx,0} (M:=M) depth par q μ Kθ
      c hc J N degree count tensor initial floor R₀ mass angular spatial Rad cost price)
    (roomWidth : (u:ℝ) = 33 * site.amplitude^(blockExponent stage/2-blockExponent stage/640) / 128)
    (compactDomain : IsCompact (closure R.domain)) (inside : closure R.domain ⊆ (site.chart i).target)
    (plateau : ∀ (z : R.domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ∀ (z : R.domain) b, ((A z).guard b)^2 ≤ 1)
    (weight : ∀ (z : R.domain) b j, ((A z).menu b).positiveWeight j ∈ Icc floor (count:ℝ))
    (cutPrice : WeightedJetBound (J+1) u univ cut cost)
    (rangeCut : ∀ x, cut x ∈ Icc (0:ℝ) 1) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J+q+n+1) (N+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let sampling := J+q+n+1
    let ratio := historyPurchaseRatio tensor degree m count c spatial R₀ mass initial floor hc
    let B := max 1 ‖(euclidean P).symm.toContinuousLinearMap‖
    let densityBill := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fee j.val)
    let bound := max (max 1 densityBill) (max spatial (angular * B^sampling))
    let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
      (count:ℝ) * (mass * total)
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    G.law₀.real univ * bound ≤ atom →
    (d:ℝ) ≤ w → (w:ℝ) ≤ v → (v:ℝ) ≤ 1 → (v:ℝ) ≤ u → (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) →
    (d:ℝ)/(w:ℝ) ≤ ratio → Priced site T grade w targetFee →
    (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
    ∀ ρ ≥ (0:ℝ), ρ ≤ Rad*h^par.β →
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    ∀ (mark : ∀ a, Fin (G.menu a).size),
      (∀ a, (G.menu a).size = 1) →
      (∀ a, (G.menu a).cutoff = physicalGroundCutoff n) →
      (∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate) →
      (∀ a, (G.menu a).grade = fun _ => 0) →
      (∀ a, (G.menu a).multi = fun _ _ => 0) →
      (∀ a, G.radius a d = h^par.β) →
    ∀ (unit : ∀ a, G.Coefficients a unitIntensity) (density : I → ℝ)
      (geo : ∀ a, G.SelectedLabelGeometry a),
      (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' R.domain) →
      (∀ a, (unit a).density = fun _ => density a) →
      (∀ a, 0 < density a) → (∀ a, |density a| ≤ mass) →
      (∀ a, closure R.domain ⊆ interior (unit a).compactCenters) →
      (∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _) →
      (∀ a, ForcingJet (m+degree) w R.domain R.domain (geo a).offset R₀) →
      (∀ a, ForcingJet (m+degree) w R.domain R.domain (geo a).response R₀) →
    ∀ (Y : I → Type) [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
      [∀ a, FiniteDimensional ℝ (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, BorelSpace (Y a)]
      (read : ∀ a, P →L[ℝ] Y a)
      (N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (basis : Module.Basis (Fin n) ℝ X) (ξ : ∀ a, X × Y a → StrongDual ℝ X)
      (anchor : ∀ a, X × Y a)
      (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
      (shift : ∀ a, X → Y a) (window : Set X),
      (∀ a, ‖read a‖ ≤ 1) → IsOpen window →
      (∀ a, (unit a).compactCenters ⊆ window) →
      (∀ a, ContDiffOn ℝ ∞ (shift a) window) →
      (∀ a, ∀ x ∈ window, ∀ θ : Kθ,
        (x,shift a x + ρ • read a θ.val) ∈ (field a).guard) →
    let shape := fun a => (field a).physicalShape (shift a);
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ d₁ : ℝ,
        (unit a).raw =ᶠ[𝓝 (θ.val,(d₁,x))]
          fun t => nativeSheetEntry (G.menu a).size t.2.1 (shape a t.2.2 (ρ • read a t.1))) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ sampling,
        ‖iteratedFDeriv ℝ j (shape a x) (t • read a θ.val)‖ ≤ angular) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
        c*‖y‖^2 ≤ (shape a x (t • read a θ.val)).2.1 y y) →
      (∀ a, WeightedJetBound (m+degree) w {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ R.domain}
        (flightRawShape (mark a) (unit a).raw) spatial) →
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ node : I → ↥sites → Fin L → Kθ,
    (∀ z ∈ tsupport χ, cut z ≠ 0 → z ∈ closedBall center (4*(u:ℝ))) ∧
    (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) ∧
    (∀ (z : R.domain) b j, (A z).guard b = 1 → 1/2 ≤ G.historyIntensity pol T C degree d z b j) ∧
    ∀ rule : I → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)) L,
      (∀ a j, (rule a j).node = node a j) →
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compact (rule a)
      let room := G.activeRoom pol T C degree r d cut family
      (∀ a j, (rule a j).node = node a j) ∧
      (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)
        (∑ t, G.law₀.real univ * (rule a j).weight t) = G.law₀.real univ ∧
        (∑ t, (G.law₀.real univ * (rule a j).weight t) • φ ((rule a j).node t)) =
          ∫ θ, φ θ ∂G.law₀) ∧
      (∀ p : room.Point, cut (physicalLatticeSite (r:ℝ) (room.code p).2.2) ≠ 0) ∧
    ∃ plan : NormalPlan.{_,_,0} S site T (N+2) v d,
      plan.owner = i ∧ plan.mask = mask ∧ plan.region = (site.chart i).symm '' R.support ∧
      (earlyNormalChartPrice atlas win (N+2):ℝ)*plan.price ≤ |bill| * h^(-par.η) ∧
      (∀ (H : ℕ) (cutH : ℝ), max N H + 3 ≤ q → H+3 ≤ order →
        WeightedJetBound (H+3) u univ cut cutH →
        let fine : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∃ src : SourcePrices plan.fitted (H+2) fine,
          (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice plan.fitted ≤
            |jointNormalCost tensor atlas win k H J q degree count c spatial R₀ mass initial floor hc
              rowFee inverseFee cutH|) ∧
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
  intro h v w d r m C fee sampling ratio B densityBill bound error bill upper dw wv one width narrow
    ratioLe paid hd ρ nonneg radius χ compact mark single ground coord gradeEq powers scale unit density
    geo tube fixedDensity pd capDensity thick transport offset reader Y _ _ _ _ _ read N₁ basis ξ anchor
    field shift window contract opened covered offsets active shape germ frozen damping joint sites node
  have readOrder : N+3 ≤ grade := (le_max_right _ _).trans ((Nat.le_add_right m degree).trans sufficient)
  have target : ForcingJet (m+degree) w R.domain R.domain
      (chartTensorField (site.chart i) T.val) initial := by
    have regular := (paid i).smooth.mono R.inside
    refine ⟨regular,regular.of_le (by simp),(paid i).budget.2.1.trans ft,?_⟩
    intro b hb z hz
    exact ((paid i).budget.2.2 b (hb.trans sufficient) z (seen hz)).trans ft
  have located (z : X) (hz : z ∈ R.domain) (live : cut z ≠ 0) :
      z ∈ closedBall center (4*(u:ℝ)) := by
    have hit := R.inside hz
    have used : mask ((site.chart i).symm z) ≠ 0 := (agree hit).symm.trans_ne live
    have insideBall : site.chart i ((site.chart i).symm z) ∈ closedBall center (4*(u:ℝ)) :=
      (subordinate (subset_tsupport mask used)).2
    rw [(site.chart i).right_inv hit] at insideBall
    exact insideBall
  have off (z : X) (hz : z ∈ R.domain) (outside : z ∉ R.support) : cut z = 0 := by
    by_contra live
    apply outside
    rw [outer]
    exact closedBall_subset_closedBall (by linarith only [u.property]) (located z hz live)
  have positions (z : X) (hz : z ∈ tsupport χ) := located z (collar (by
    rw [← flight_window_support]
    exact hz))
  obtain ⟨coeff,native,positiveWeight,intensity,allRules⟩ :=
    draw idx I site i k site.σ site.reference R A h site.positive small l r d w u rfl rfl le_rfl
      roomWidth.ge dw (wv.trans width) (dw.trans (wv.trans one)) G pol T law hd (wv.trans one)
      ratioLe size hl stress compactDomain inside (paid i).smooth target plateau guard weight
      ρ nonneg radius center outer.le collar narrow mark single ground coord gradeEq powers scale
      unit density geo tube fixedDensity pd capDensity thick transport offset reader
      Y read N₁ basis ξ anchor field shift window contract opened covered offsets active
      germ frozen damping joint cut smooth cutPrice off rangeCut L node
  refine ⟨positions,positiveWeight,intensity,?_⟩
  intro rule named family room
  obtain ⟨same,moments,names,rows,_,approx⟩ := allRules rule named
  refine ⟨same,moments,fun p => (rows p).1,?_⟩
  obtain ⟨plan,owner,maskEq,region,low,buy,data⟩ :=
    joint_normal_rows_with_fine_source R A G pol par enough positive small l tensor stress atlas win sameAtlas
      sameWindow T J q degree grade order count cap L u readOrder high size slots seen source metric fixed
      rowFee inverseFee cutFee targetFee ni c spatial R₀ mass initial floor hc hl (paid i).budget.2.1 ft geometry
      mask reg center subordinate outer.ge collar cut agree smooth jet _ atom error upper width narrow
      paid coeff native family (fun _ => rfl) names rows (approx total priceLe long)

  refine ⟨plan,owner,maskEq,region,low,?_,data⟩
  intro H cutH many oH jetH fine
  have iH : H+3 ≤ m := by dsimp only [m]; omega
  have gH := iH.trans ((Nat.le_add_right m degree).trans sufficient)
  obtain ⟨src,cap⟩ := buy H cutH gH oH iH jetH
  refine ⟨src,?_⟩
  have same : max (J+q+n+1) (H+3) = m := by
    dsimp only [m]
    have hn : N+3 ≤ q := le_trans (by omega : N+3 ≤ max N H+3) many
    have hh : H+3 ≤ q := le_trans (by omega : H+3 ≤ max N H+3) many
    rw [max_eq_left (by omega : H+3 ≤ J+q+n+1),
      max_eq_left (by omega : N+3 ≤ J+q+n+1)]
  unfold jointNormalCost
  rw [same]
  exact cap

#print axioms realize_joint_room_fine

theorem realize_joint_room (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : R.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : Tensor) (J q degree grade order count cap L : ℕ) (u : Pos)
    (sufficient : max (J+q+n+1) (N+3)+degree ≤ grade) (long : q ≤ degree+1) (high : N+3 ≤ order) (size : Fintype.card I ≤ count) (slots : L ≤ cap)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c) (hl : G.law₀.real univ ≤ mass)
    (ft : targetFee ≤ initial)
    (geometry : PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)))
    (outer : R.support = closedBall center (8*(u:ℝ)))
    (collar : closedBall center (16*(u:ℝ)) ⊆ R.domain)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N+3) u univ cut cutFee)
    (μ : Measure P) [μ.IsAddHaarMeasure] (law : G.law₀ = compactMaterialHaar Kθ μ)
    (angular Rad cost total atom price : ℝ) (priceLe : price ≤ total)
    (draw : FixedJointHaarEstimate.{uIdx,0} (M:=M) depth par q μ Kθ
      c hc J N degree count tensor initial floor R₀ mass angular spatial Rad cost price)
    (roomWidth : (u:ℝ) = 33 * site.amplitude^(blockExponent stage/2-blockExponent stage/640) / 128)
    (compactDomain : IsCompact (closure R.domain)) (inside : closure R.domain ⊆ (site.chart i).target)
    (plateau : ∀ (z : R.domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ∀ (z : R.domain) b, ((A z).guard b)^2 ≤ 1)
    (weight : ∀ (z : R.domain) b j, ((A z).menu b).positiveWeight j ∈ Icc floor (count:ℝ))
    (cutPrice : WeightedJetBound (J+1) u univ cut cost)
    (rangeCut : ∀ x, cut x ∈ Icc (0:ℝ) 1) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J+q+n+1) (N+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let sampling := J+q+n+1
    let ratio := historyPurchaseRatio tensor degree m count c spatial R₀ mass initial floor hc
    let B := max 1 ‖(euclidean P).symm.toContinuousLinearMap‖
    let densityBill := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fee j.val)
    let bound := max (max 1 densityBill) (max spatial (angular * B^sampling))
    let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
      (count:ℝ) * (mass * total)
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    G.law₀.real univ * bound ≤ atom →
    (d:ℝ) ≤ w → (w:ℝ) ≤ v → (v:ℝ) ≤ 1 → (v:ℝ) ≤ u → (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) →
    (d:ℝ)/(w:ℝ) ≤ ratio → Priced site T grade w targetFee →
    (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
    ∀ ρ ≥ (0:ℝ), ρ ≤ Rad*h^par.β →
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    ∀ (mark : ∀ a, Fin (G.menu a).size),
      (∀ a, (G.menu a).size = 1) →
      (∀ a, (G.menu a).cutoff = physicalGroundCutoff n) →
      (∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate) →
      (∀ a, (G.menu a).grade = fun _ => 0) →
      (∀ a, (G.menu a).multi = fun _ _ => 0) →
      (∀ a, G.radius a d = h^par.β) →
    ∀ (unit : ∀ a, G.Coefficients a unitIntensity) (density : I → ℝ)
      (geo : ∀ a, G.SelectedLabelGeometry a),
      (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' R.domain) →
      (∀ a, (unit a).density = fun _ => density a) →
      (∀ a, 0 < density a) → (∀ a, |density a| ≤ mass) →
      (∀ a, closure R.domain ⊆ interior (unit a).compactCenters) →
      (∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _) →
      (∀ a, ForcingJet (m+degree) w R.domain R.domain (geo a).offset R₀) →
      (∀ a, ForcingJet (m+degree) w R.domain R.domain (geo a).response R₀) →
    ∀ (Y : I → Type) [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
      [∀ a, FiniteDimensional ℝ (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, BorelSpace (Y a)]
      (read : ∀ a, P →L[ℝ] Y a)
      (N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (basis : Module.Basis (Fin n) ℝ X) (ξ : ∀ a, X × Y a → StrongDual ℝ X)
      (anchor : ∀ a, X × Y a)
      (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
      (shift : ∀ a, X → Y a) (window : Set X),
      (∀ a, ‖read a‖ ≤ 1) → IsOpen window →
      (∀ a, (unit a).compactCenters ⊆ window) →
      (∀ a, ContDiffOn ℝ ∞ (shift a) window) →
      (∀ a, ∀ x ∈ window, ∀ θ : Kθ,
        (x,shift a x + ρ • read a θ.val) ∈ (field a).guard) →
    let shape := fun a => (field a).physicalShape (shift a);
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ d₁ : ℝ,
        (unit a).raw =ᶠ[𝓝 (θ.val,(d₁,x))]
          fun t => nativeSheetEntry (G.menu a).size t.2.1 (shape a t.2.2 (ρ • read a t.1))) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ sampling,
        ‖iteratedFDeriv ℝ j (shape a x) (t • read a θ.val)‖ ≤ angular) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
        c*‖y‖^2 ≤ (shape a x (t • read a θ.val)).2.1 y y) →
      (∀ a, WeightedJetBound (m+degree) w {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ R.domain}
        (flightRawShape (mark a) (unit a).raw) spatial) →
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ node : I → ↥sites → Fin L → Kθ,
    (∀ z ∈ tsupport χ, cut z ≠ 0 → z ∈ closedBall center (4*(u:ℝ))) ∧
    (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) ∧
    (∀ (z : R.domain) b j, (A z).guard b = 1 → 1/2 ≤ G.historyIntensity pol T C degree d z b j) ∧
    ∀ rule : I → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)) L,
      (∀ a j, (rule a j).node = node a j) →
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compact (rule a)
      let room := G.activeRoom pol T C degree r d cut family
      (∀ a j, (rule a j).node = node a j) ∧
      (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)
        (∑ t, G.law₀.real univ * (rule a j).weight t) = G.law₀.real univ ∧
        (∑ t, (G.law₀.real univ * (rule a j).weight t) • φ ((rule a j).node t)) =
          ∫ θ, φ θ ∂G.law₀) ∧
      (∀ p : room.Point, cut (physicalLatticeSite (r:ℝ) (room.code p).2.2) ≠ 0) ∧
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
  intro h v w d r m C fee sampling ratio B densityBill bound error bill upper dw wv one width narrow
    ratioLe paid hd ρ nonneg radius χ compact mark single ground coord gradeEq powers scale unit density
    geo tube fixedDensity pd capDensity thick transport offset reader Y _ _ _ _ _ read N₁ basis ξ anchor
    field shift window contract opened covered offsets active shape germ frozen damping joint sites node
  obtain ⟨insideχ,positiveWeight,intensity,run⟩ :=
    realize_joint_room_fine R A G pol par enough positive small l tensor stress atlas win sameAtlas
      sameWindow T J q degree grade order count cap L u sufficient long high size slots seen source
      metric fixed rowFee inverseFee cutFee targetFee ni c spatial R₀ mass initial floor hc hl ft
      geometry mask reg center subordinate outer collar cut agree smooth jet μ law angular Rad cost
      total atom price priceLe draw roomWidth compactDomain inside plateau guard weight cutPrice
      rangeCut upper dw wv one width narrow ratioLe paid hd ρ nonneg radius mark single ground
      coord gradeEq powers scale unit density geo tube fixedDensity pd capDensity thick transport
      offset reader Y read N₁ basis ξ anchor field shift window contract opened covered offsets active
      germ frozen damping joint node
  refine ⟨insideχ,positiveWeight,intensity,?_⟩
  intro rule named family room
  obtain ⟨same,moments,active,plan,owner,maskEq,region,low,_,data⟩ := run rule named
  exact ⟨same,moments,active,plan,owner,maskEq,region,low,data⟩

#print axioms realize_joint_room
section ChosenFineLayer

local notation "Y" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
universe uVisit
variable [BoundarylessManifold 𝓘(ℝ,E n) M]

/-- The early joint normal receipt and the solved grid use exactly the
same selected fields. The fine-price witness is on each original fitted
plan; neither a second room nor a second mean field is selected. -/
theorem layer_from_joint_fine_rooms
    (par : PhysicalFeedbackParameters n stage) (angle : par.η < blockExponent stage/400000)
    (roomBound H baseOrder : ℕ) (bill fineFee : ℝ) (fp : 0 < fineFee) :
    ∃ limit : Pos, ∀ site : Site,
      site.exponent = blockExponent stage+2*par.β → site.amplitude ≤ (limit:ℝ) →
      let fineWidth : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ {cnt : ℕ} {T : Tensor} {v d : Pos}
        (P : Fin cnt → NormalPlan.{_,_,0} S site T (baseOrder+2) v d)
        (normal fee : ℝ), 0 ≤ normal →
        (∀ i, (normalMeanChartPrice site (baseOrder+2):ℝ)*(P i).price ≤ normal) →
        (roomBound:ℝ)*normal ≤ fee*site.δ^(-1:ℝ) →
        (∀ i, ∃ src : SourcePrices (P i).fitted (H+2) fineWidth,
          (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice (P i).fitted ≤ |bill|) →
      ∀ (N order : ℕ) (radius C L α quote : ℝ)
        (A : PhysicalBand n M) (W U : QuarticWeight n M)
        (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
        (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
        (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
        (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
        (room : Fin A.count → Fin cnt) (sheet angle : Fin A.count → ℕ)
        (index : Fin A.count → Fin n → ℤ) (sheets angles : ℕ)
        (baseOrder₀ : Fin A.count → Set M) (step : Pos) (K R atom E₀ : ℝ)
        (unique : Injective (fun i => (room i,sheet i,angle i,index i)))
        (ls : ∀ i, sheet i < sheets) (la : ∀ i, angle i < angles)
        (closed : ∀ i, IsClosed (baseOrder₀ i)) (inside : ∀ i, baseOrder₀ i ⊆ (P (room i)).region)
        (old : ∀ i, tsupport (W.realField (j i)) ⊆ baseOrder₀ i ∧ tsupport (W.imagField (j i)) ⊆ baseOrder₀ i)
        (live : ∀ i, tsupport (U.realField (l i)) ⊆ baseOrder₀ i ∧ tsupport (U.imagField (l i)) ⊆ baseOrder₀ i)
        (fine : (step:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (nr : 0 ≤ R) (na : 0 ≤ atom)
        (partition : ∀ x, (∑ i, (P i).mask x) = 1)
        (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ roomBound)
        (close : ∀ i, ∀ x ∈ baseOrder₀ i, ∀ k, |(site.chart (P (room i)).owner x -
            physicalLatticeSite (step:ℝ) (index i)) k| ≤ (d:ℝ)*(R/site.amplitude^par.β))
        (weights : ∀ i, mass i ≤ ((step:ℝ)/d)^n * atom)
        (columns : ∀ i, SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=U) S par N order radius C L α K
          site d (P (room i)).owner (j i) (l i) (baseOrder₀ i))
        (en : 0 ≤ E₀)
        (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target),
        let r := site.amplitude^(3*blockExponent stage/8192)
        let E₁ := (roomBound:ℝ)*(forcingTransitionPrice (site.transition N) N * E₀)
        gridCoefficient n N K roomBound sheets angles R atom E₁ (site.transition N) ≤ quote →
        (∀ i, let e := site.chart (P i).owner
          ForcingJet N d (P i).chart.domain (P i).chart.support
            ((P i).nominal - fun z => ∑ a : Fin A.count with room a = i,
                mass a • bandGram W (j a) e z) (E₀*r)) →
        ∃ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) ∧
          let layer := (A.measured U l su mass).withNormals fields
          Nonempty (LocalNormals S site layer (baseOrder+2) v fee) ∧
          Nonempty (LocalNormals S site layer (H+2) fineWidth fineFee) ∧
          SolvedGrid.{uVisit,_,_,0} S par N order radius C L α quote site T d layer := by
  obtain ⟨limit,paid⟩ := joint_fine_assembly_entry (S:=S) (N:=baseOrder) (idx:=idx) (M:=M)
    par angle roomBound H bill fineFee fp
  refine ⟨limit,?_⟩
  intro site clock entered fineWidth cnt T v d P normal fee hn cap reserve high N order radius C L α quote
    A W U j l sw su mass nn room sheet slot index sheets angles baseOrder₀ step K R atom E₀ unique ls la
    closed inside old live fine small nr na partition overlap close weights columns en smooth r E₁ budget nominal
  obtain ⟨fields,read,paired⟩ := paid site clock entered P normal fee hn cap overlap reserve high
  obtain ⟨lo,hi⟩ := paired (A.measured U l su mass)
  refine ⟨fields,read,lo,hi,?_⟩
  exact layer_from_placed_fields P par N order radius C L α quote A W U j l sw su
    mass nn room sheet slot index roomBound sheets angles baseOrder₀ step K R atom E₀
    unique ls la closed inside old live fine small nr na partition overlap close weights columns
    en smooth budget nominal fields read

#print axioms layer_from_joint_fine_rooms

end ChosenFineLayer

end CriticalEmbedding.Feedback.PhysicalBand
