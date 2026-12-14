import CriticalEmbedding.Feedback.PhysicalJointApplication
import CriticalEmbedding.Feedback.PhysicalHaarPurchase
import CriticalEmbedding.Feedback.PhysicalJointHaarMark
import CriticalEmbedding.Feedback.PhysicalRadialLayout

/-! Apply the joint draw and normal construction to the actual Haar
packet. The same all-width extension identifies both quadratic forms
of the retained mark. The separated spectral ratio is the one registered
at the very submitted lattice point and projected angle. -/

noncomputable section
open Set Filter Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open Endpoint.PhysicalAngles Endpoint.SpatialGaussianFamily Endpoint.GaussianPrimary SignedPencils.P04
open scoped NativeRadialOperators
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxSize 4096

private theorem sampledCoordinateBorel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] sampledCoordinateBorel
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance readingChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance readingChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))


private abbrev sampledShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] sampledShapeAdd

universe uIdx
variable {n k stage depth N : ℕ} {idx : Type uIdx} {M : Type*} {S : Type} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx}
  {Host : Type*}
  {N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
  {center : CriticalEmbedding.E n}
local notation "laws" => (nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
local notation "bodies" => (nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k))
local notation "laws₀" => (fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k)))
local notation "bodies₀" => (fun k => nativeRadialBody (nativeSamplingUnitBall k))
attribute [local instance] layoutRadialHaar registered_sheet_haar
variable (P : MaterialHaarRoom
  (nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
  (nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k)) N₁ center)
local notation "Θ" => (∀ j : Fin P.count, NativeMarkSource 96 (P.arity j))
local notation "Kθ" => (Set.univ.pi (fun j : Fin P.count => bodies (P.sheet j) (P.arity j)))
local notation "sheetLaw₀" => (fun j : Fin P.count => laws (P.sheet j) (P.arity j))
local notation "μ₀" => (Measure.pi sheetLaw₀)
local notation "density₀" => (fun j : Fin P.count => ((∏ b ∈ Finset.univ.erase j,
  laws (P.sheet b) (P.arity b) (bodies (P.sheet b) (P.arity b)))⁻¹).toNNReal)
variable (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
  (A : (z : R.domain) → PhysicalMeanCover R z.1 z.2
    (Set.univ.pi (fun j : Fin P.count =>
      nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k) (P.sheet j) (P.arity j))))
  (G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- All outputs of one draw use the supplied tuple, including the retained
raw moment equations and the normal field to which its energy is compared. -/
def MaterialHaarRoom.SampledHaarRoom (par : PhysicalFeedbackParameters n stage)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (T : Tensor) (N J q degree count cap L : ℕ) (u v d r : Pos)
    (C bill error value angular right c atom : ℝ)
    (mask : M → ℝ) (cut : X → ℝ) (single : ∀ j, (G.menu j).size = 1)
    (node : Fin P.count → ↥(physicalLatticeSites (tsupport (flightWindow center u))
      (flight_window_compact center u) r) → Fin L → Kθ) : Prop :=
    let h := site.amplitude
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    let sites := physicalLatticeSites (tsupport χ) compact r
    (∀ (j : Fin P.count) (a : ↥sites) (b : Fin L),
    let z := physicalLatticeSite (r:ℝ) a.val
    let θ := node j a b
    let field := P.original j
    let p := (z,field.offset z + P.samplingRadius • θ.val j)
    let β := field.angular.right p
    let left := field.angular.left p
    let H₀ := field.angular.hessian p
    let mark := singleHistoryMark ((G.menu j).mark θ ((d:ℝ),z)) (single j)
    let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z)
      (fderiv ℝ N₁.row z) mark.frequency β left
    let ratio := nativePhysicalRatio N₁.stress (N₁.metric z) P.basis (N₁.row z)
      (fderiv ℝ N₁.row z) mark.frequency β left H₀
    ‖broadEntries 0 mark‖ ≤ value ∧
    mark.frequency = field.frequency p ∧ mark.frequency ≠ 0 ∧
    mark.damping = markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
    mark.chirp = markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM ∧
    (∀ u, c*‖u‖^2 ≤ mark.damping u u) ∧ ‖broadEntries 0 mark‖ ≤ angular ∧ ‖β‖ ≤ right ∧
    mark.realCoeff 0 = N₁.groundVector z mark.frequency (β 0) ∧
    mark.imagCoeff 0 = N₁.groundVector z mark.frequency (β 1) ∧
    NativePhysicalSampleAt N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      mark.frequency β left H₀ ∧
    ratio = field.ratioAtShift z (P.samplingRadius • θ.val j) ∧
    SpectralSeparated ratio (h^par.η) ∧ OpenedScalarCorrection P.basis mark.frequency H₀ pair.1 pair.2) ∧
    (∀ z ∈ tsupport χ, cut z ≠ 0 → z ∈ closedBall center (4*(u:ℝ))) ∧
    (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) ∧
    (∀ (z : R.domain) b j, (A z).guard b = 1 → 1/2 ≤ G.historyIntensity pol T C degree d z b j) ∧
    ∀ rule : Fin P.count → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes Θ) q) (coords Kθ)) L,
      (∀ a j, (rule a j).node = node a j) →
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compact (rule a)
      let room := G.activeRoom pol T C degree r d cut family
      (∀ a j, (rule a j).node = node a j) ∧
      (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ:=Axes Θ) q) (coords Kθ)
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
        (plan.nominal - room.reading (site.chart plan.owner)) (error*h^(3*blockExponent stage/8192))

theorem MaterialHaarRoom.realize_haar_room (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : R.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : Tensor) (J q degree grade order count cap L : ℕ) (u : Pos)
    (sufficient : max (J+q+n+1) (N+3)+degree ≤ grade) (long : q ≤ degree+1) (high : N+3 ≤ order) (size : P.count ≤ count) (slots : L ≤ cap)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c)
    (ft : targetFee ≤ initial)
    (geometry : PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)))
    (outer : R.support = closedBall center (8*(u:ℝ)))
    (collar : closedBall center (16*(u:ℝ)) ⊆ R.domain)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N+3) u univ cut cutFee)
    (law : G.law₀ = compactMaterialHaar Kθ μ₀)
    (angular Rad cost total atom : ℝ) (arityCap : ℕ)
    (old : Fin P.count → ℕ) (bounded : ∀ j, old j ≤ arityCap)
    (layout : P.arity = fun j => old j+1)
    (budget : PreparedLayout.{uIdx,0} (M:=M) (Y:=fun k => NativeMarkSource 96 (k+1))
      laws₀ bodies₀ par depth count arityCap q mass c hc J N degree tensor
      initial floor R₀ angular spatial Rad cost total atom)
    (roomWidth : (u:ℝ) = 33 * site.amplitude^(blockExponent stage/2-blockExponent stage/640) / 128)
    (compactDomain : IsCompact (closure R.domain)) (inside : closure R.domain ⊆ (site.chart i).target)
    (guard : ∀ (z : R.domain) b, (A z).guard b = 1)
    (gate : X → ℝ) (gateSupport : tsupport gate ⊆ P.window)
    (plateau : ∀ x ∈ closure R.domain, gate =ᶠ[𝓝 x] fun _ => 1)
    (centers : ∀ j, G.centers j = closure R.domain)
    (jac : ∀ j, ∀ x ∈ R.domain, G.jacobian j x = 1)
    (weights : ∀ j, ∀ x ∈ R.domain, ∀ θ : Kθ, G.weights j x θ = density₀ j)
    (menu : ∀ j, ∀ θ : Kθ, ∀ z ∈ R.domain, ∀ b : ℝ, (G.menu j).mark θ (b,z) =
      repeatGroundCoefficient (G.menu j).size (P.sheetPolynomial j (gate z)
        (z,(P.original j).offset z + P.samplingRadius • θ.val j) b))
    (single : ∀ j, (G.menu j).size = 1)
    (ground : ∀ j, (G.menu j).cutoff = physicalGroundCutoff n)
    (gradeEq : ∀ j, (G.menu j).grade = fun _ => 0)
    (powers : ∀ j, (G.menu j).multi = fun _ _ => 0)
    (transport : ∀ j, G.transport j = ContinuousLinearEquiv.refl ℝ _)
    (geo : ∀ j, G.SelectedLabelGeometry j)
    (radius value right : ℝ) (capRadius : P.samplingRadius ≤ radius)
    (gaussian : P.PolynomialGaussianBounds radius c value) (beta : P.registeredRight right)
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
    let B := max 1 ‖(euclidean Θ).symm.toContinuousLinearMap‖
    let densityBill := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fee j.val)
    let bound := max (max 1 densityBill) (max spatial (angular * B^sampling))
    let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
      (count:ℝ) * (mass * total)
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    (d:ℝ) ≤ w → (w:ℝ) ≤ v → (v:ℝ) ≤ 1 → (v:ℝ) ≤ u → (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) →
    (d:ℝ)/(w:ℝ) ≤ ratio → Priced site T grade w targetFee →
    (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
    P.samplingRadius ≤ Rad*h^par.β →
    (∀ j, (G.menu j).coordinate = (groundParameterMenu n c bound hc).coordinate) →
    (∀ j, G.radius j d = h^par.β) →
    (∀ j, ForcingJet (m+degree) w R.domain R.domain (geo j).offset R₀) →
    (∀ j, ForcingJet (m+degree) w R.domain R.domain (geo j).response R₀) →
    P.JointCoefficientPrice (m+degree) w R.domain spatial →
    P.FrozenAngularJets sampling angular →
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ node : Fin P.count → ↥sites → Fin L → Kθ,
    (∀ (j : Fin P.count) (a : ↥sites) (b : Fin L), SpectralSeparated ((P.original j).ratioAtShift (physicalLatticeSite (r:ℝ) a.val)
      (P.samplingRadius • (node j a b).val j)) (h^par.η)) →
    P.SampledHaarRoom R A G pol par atlas win T N J q degree count cap L u v d r
      C bill error value angular right c atom mask cut single node := by
  intro h v w d r m C fee sampling ratio B densityBill bound error bill dw wv one width narrow
    ratioLe paid hd radial coord scale offset reader joint frozen χ compact sites node separated
  obtain ⟨convex,zero,volume,charge,den,price,priceBounds,draw⟩ :=
    registered_layout_price par depth count arityCap q mass c hc J N degree tensor
      initial floor R₀ angular spatial Rad cost total atom budget size old bounded P.sheet P.arity layout
  have hl : G.law₀.real univ ≤ mass := by rw [law]; exact volume
  have upper : G.law₀.real univ * bound ≤ atom := by rw [law]; exact charge
  obtain ⟨unit,unitData⟩ := P.physical_haar_prices (D₀:=R) compactDomain gate gateSupport plateau
    convex zero G density₀ centers jac weights menu
  have angularData := fun j => (unitData j).2.2.2.2.2.2.2.2.2.2
    sampling angular radius c value frozen capRadius gaussian
  unfold MaterialHaarRoom.SampledHaarRoom
  intro _ _ _ _
  refine ⟨?_,?_⟩
  · intro j a b
    let z := physicalLatticeSite (r:ℝ) a.val
    have hz : z ∈ tsupport (flightWindow center u) :=
      (mem_physicalLatticeSites _ compact r a.val).mp a.property
    rw [flight_window_support] at hz
    obtain ⟨_,tube,_,sub,_,_,_,broad,_⟩ := unitData j
    have here : ((d:ℝ),z) ∈ (unit j).buffer := by
      rw [tube]
      exact collar hz
    refine ⟨registered_single_bound ((G.menu j).mark (node j a b) ((d:ℝ),z)) (single j) ?_,?_⟩
    · rw [← (unit j).marks _ here (node j a b)]
      exact (angularData j).2.2.2 d.val (node j a b) z (collar hz)
    exact P.physical_spectral_marks R beta G j (unit j) tube sub broad sampling angular c
      (angularData j).1 (angularData j).2.1 (single j) d z (collar hz) (node j a b) _
      (Real.rpow_pos_of_pos site.positive _) (separated j a b)
  · let mark := fun j => (⟨0,by rw [single]; exact Nat.zero_lt_one⟩ : Fin (G.menu j).size)
    have labels : Fintype.card (Fin P.count) ≤ count := by simpa only [Fintype.card_fin] using size
    exact realize_joint_room R A G pol par enough positive small l tensor stress atlas win sameAtlas
      sameWindow T J q degree grade order count cap L u sufficient long high labels slots seen source
      metric fixed rowFee inverseFee cutFee targetFee ni c spatial R₀ mass initial floor hc hl ft geometry
      mask reg center subordinate outer collar cut agree smooth jet μ₀ law angular Rad cost total atom price
      priceBounds.2 draw roomWidth compactDomain inside (fun z b _ => guard z b)
      (fun z b => by rw [guard z b,one_pow]) weight cutPrice rangeCut upper dw wv one width narrow
      ratioLe paid hd P.samplingRadius P.radius_pos.le radial mark single ground coord gradeEq powers scale
      unit (fun j => (density₀ j:ℝ)) geo (fun j => (unitData j).2.1) (fun j => (unitData j).2.2.1)
      (fun j => (den j).1) (fun j => (den j).2.1) (fun j => (unitData j).1)
      transport offset reader (fun j => NativeMarkSource 96 (P.arity j))
      (fun j => ContinuousLinearMap.proj j) N₁ P.basis (fun j => (P.original j).frequency)
      (fun j => (P.original j).anchor) (fun j => (P.original j).angular) (fun j => (P.original j).offset)
      P.window (fun j => (unitData j).2.2.2.2.1) P.openWindow (fun j => (unitData j).2.2.2.1)
      (fun j => (P.original j).offsetSmooth) (fun j => (unitData j).2.2.2.2.2.1)
      (fun j => (unitData j).2.2.2.2.2.2.1) (fun j => (angularData j).1)
      (fun j => (angularData j).2.1) (fun j => (unitData j).2.2.2.2.2.2.2.2.2.1
        (m+degree) w spatial joint (mark j)) node

#print axioms MaterialHaarRoom.realize_haar_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
