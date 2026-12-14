import CriticalEmbedding.Feedback.PhysicalAssignedApplication
import CriticalEmbedding.Feedback.PhysicalGridRows

/-! Start with the actual material rows, sampled angular tuple
and solved scalar profiles. Give the resulting room, prices and two
physical positions to the first mean at precisely the same sites. -/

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
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
private theorem assignedRowsBorel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] assignedRowsBorel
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

universe uHost uIdx
variable {n k stage depth N : ℕ} {idx : Type uIdx} {M : Type*} {S : Type} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx}
  {Host : Type uHost}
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
open Correction.IntegerCarriers PrimaryGaussianTransport GlobalEmbedding.Continuation
open CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade
local notation "Eout" => CriticalEmbedding.E (criticalDim n)
namespace MaterialHaarRoom

/-- The positions, charges, and Hermite profile receipts at a fixed
predecessor tensor. The argument `rule` is the same simultaneous
positive rule that is chosen before that predecessor. -/
abbrev MaterialColumnReading
    (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 Kθ)
    (G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (single : ∀ j, (G.menu j).size = 1)
    (par : PhysicalFeedbackParameters n stage)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (N J q degree count cap L material ℓ : ℕ) (u v d r : Pos)
    (C bill error value c atom t L₀ α price credit : ℝ)
    (mask : M → ℝ) (cut : X → ℝ) :
    let χ := flightWindow center u
    let live := flight_window_compact center u
    let sites := physicalLatticeSites (tsupport χ) live r
    (Fin P.count → ↥sites → Fin L → Kθ) →
    (Fin P.count → ↥sites → Fin L →
      (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop) →
    (Fin P.count → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes Θ) q) (coords Kθ)) L) →
    Tensor → Prop :=
  let h := site.amplitude
  let χ := flightWindow center u
  let live := flight_window_compact center u
  let sites := physicalLatticeSites (tsupport χ) live r
  fun node receipt rule T =>
    let family := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ live (rule a)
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
        (plan.nominal - room.reading (site.chart plan.owner)) (error*h^(3*blockExponent stage/8192)) ∧
    let trace := fun (j : Fin P.count) (a : ↥sites) (b : Fin L) β A₁ D₁ a₁ b₁ =>
      let z := physicalLatticeSite (r:ℝ) a.val
      let θ := node j a b
      let field := P.original j
      let p := (z,field.offset z + P.samplingRadius • θ.val j)
      let mark := singleHistoryMark ((G.menu j).mark θ ((d:ℝ),z)) (single j)
      β = field.angular.right p ∧
      mark.frequency = field.frequency p ∧ mark.frequency ≠ 0 ∧
      mark.damping = markHessianForm (field.angular.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
      mark.chirp = markHessianForm (field.angular.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM ∧
      SpectralSeparated (field.ratioAtShift z (P.samplingRadius • θ.val j)) (h^par.η) ∧
      receipt j a b A₁ D₁ a₁ b₁
    let retained := fun (j : Fin P.count) (a : ↥sites) (b : Fin L) =>
      let z := physicalLatticeSite (r:ℝ) a.val
      let m := singleHistoryMark ((G.menu j).mark (node j a b) ((d:ℝ),z)) (single j)
      let field := (G.plan j).family d z
      fun f g : M → Eout =>
        NominalCompanion (site.chart i) (site.window i) z d (h^par.β) c value m
          (G.menu j).coordinate (field.realPosition (node j a b)) (field.imagPosition (node j a b)) f g ∧
        PlacedReturn (site:=site) (i:=i) N₁ ℓ (h^par.β) (ball center (8*(t/128))) z d m (trace j a b) f g
    ∀ p : room.Point, ∃ u v : M → Eout,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Eout) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Eout) ∞ v ∧
      tsupport u ⊆ room.body p ∧ tsupport v ⊆ room.body p ∧
      (∃ (j : Fin P.count) (a : ↥sites) (b : Fin L),
        let z := physicalLatticeSite (r:ℝ) a.val
        room.code p = ((Fintype.equivFin (Fin P.count) j).val,b.val,a.val) ∧
        (rule j a).node b = node j a b ∧
        room.mass p = G.siteMass pol T C degree j r d (fun x => cut x * χ x) z (node j a b) ((rule j a).weight b) ∧
        retained j a b u v) ∧
      ∀ (U V : QuarticWeight n M) (k : Fin U.count) (l : Fin V.count),
        U.realField k = room.positions.realPosition p →
        U.imagField k = room.positions.imagPosition p →
        V.realField l = u → V.imagField l = v →
        SolvedColumn.{_,_,_,0} (W:=U) (T:=V) S par J material 2 credit L₀ α price
          site d plan.owner k l (room.body p)

#print axioms MaterialColumnReading

theorem material_room_columns (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (count q material : ℕ) (grades degrees : Fin depth → ℕ)
    (rank : historyMaterialDepth n q N grades degrees ≤ material)
    (bound δ highSlow : ℝ) (hd : 0 < δ)
    (l : Fin depth) (grade cap L : ℕ)
    (sufficient : max (grades l+q+n+1) (N+3)+degrees l ≤ grade)
    (long : q ≤ degrees l+1) (slots : L ≤ cap)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : N₁.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : N₁.metric = fun _ => metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial mass initial : ℝ) (hc : 0 < c) (ft : targetFee ≤ initial)
    (angular Rad cost total atom : ℝ) (arityCap : ℕ)
    (old : Fin P.count → ℕ) (bounded : ∀ j, old j ≤ arityCap)
    (layout : P.arity = fun j => old j+1)
    (radius value right : ℝ) (capRadius : P.samplingRadius ≤ radius)
    (gaussian : P.PolynomialGaussianBounds radius c value) (beta : P.registeredRight right)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (rangeCut : ∀ x, cut x ∈ Icc (0:ℝ) 1) :
    let buy := physical_material_room.{uHost,uIdx} (M:=M) (Vg:=S) («ι»:=idx) (qFrame:=k)
      par positive count q N material grades degrees rank bound δ highSlow hd
    let R₀ := buy.choose l
    let floor := Real.exp (-((bound*bound)*((count:ℝ)/δ)))
    let J := grades l
    let degree := degrees l
    let h := site.amplitude
    let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
    h ≤ (material_radius_entry stage).choose.val → h ≤ buy.choose_spec.2.choose.val →
    PreparedLayout.{uIdx,0} (M:=M) (Y:=fun k => NativeMarkSource 96 (k+1))
      laws₀ bodies₀ par depth count arityCap q mass c hc J N degree tensor
      initial floor R₀ angular spatial Rad cost total atom →
    ∀ (u : Pos), (u:ℝ) = t/128 →
    ∀ ρ : ℝ, ρ = t/4 →
    P.window = ball center t →
    closedBall center (2*ρ) ⊆ CenteredGaussianMenu.sourceInterior site i →
    ball center ρ ⊆ site.obs i →
    (∀ j ≤ material, PurchasedNormalRowBounds N₁ metric j P.window
      (min t (1/2)) rowFee inverseFee) →
    ∀ (a : ℕ), a ≤ count → ∀ labels : Fin a ≃ Fin P.count,
    let raw := P.originalTemplate labels
    (∀ z ∈ ball center ρ, ‖raw z‖ ≤ bound) →
    (∀ z ∈ ball center ρ, ∀ b : Fin a, ∀ x : X, ‖x‖ = 1 →
      let p := raw z b
      ∃ j, δ ≤ inner ℝ (p.2.1 (p.1 j)) x) →
    WeightedJetBound material u (ball center ρ) raw highSlow →
    ∀ angularDegree : ℕ, (∀ j ≤ material, P.FrozenAngularJets (angularDegree+1+j) angular) →
    (∀ Z ⊆ P.window, P.JointCoefficientPrice material u Z spatial) →
    tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)) →
    WeightedJetBound (N+3) u univ cut cutFee →
    WeightedJetBound (J+1) u univ cut cost →
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J+q+n+1) (N+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let ratio := historyPurchaseRatio tensor degree m count c spatial R₀ mass initial floor hc
    let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
      (count:ℝ) * (mass * total)
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    (d:ℝ)/(w:ℝ) ≤ ratio →
    P.samplingRadius ≤ Rad*h^par.β →
    let sites := physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) r
    ∀ (cells : Fin L → Set Kθ), JointMomentCells Kθ (compactMaterialHaar Kθ μ₀) q L cells →
    ∀ node : Fin P.count → ↥sites → Fin L → Kθ, (∀ a j t, node a j t ∈ cells t) →
    (∀ (j : Fin P.count) (a : ↥sites) (b : Fin L), SpectralSeparated
      ((P.original j).ratioAtShift (physicalLatticeSite (r:ℝ) a.val)
        (P.samplingRadius • (node j a b).val j)) (h^par.η)) →
    ∀ (L₀ α : ℝ) {ℓ : ℕ} (need moments : ℕ)
      (pay solution : Fin (ℓ+1) → ℝ) (vacuum : ℝ),
      (∀ p, 0 ≤ pay p) → (∀ p, 0 ≤ solution p) → 0 ≤ vacuum →
      ∀ schedule : ℕ → ℕ, (∀ p, 8*(J+1)+1 ≤ schedule p) → (∀ p, schedule p ≤ need) →
      blockExponent stage/1024 ≤ 2*par.β*(moments:ℝ) →
    let O := ball center (8*(u:ℝ))
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound L₀ α rowFee inverseFee value right Cχ
    let price := coveredColumnCost par J k tensor pay solution vacuum L₀ α B rowFee inverseFee
      c (1/4) moments 1 hc
    let vals := registeredFineValues pay h par.η (7*(blockExponent stage/5120)) vacuum
    let χ := flightWindow center u
    let live := flight_window_compact center u
    ∀ {cG G₀ Y₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart i).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) O O d₀ 1 material
      cG G₀ Y₀ R_B F₀ E₀ →
    ∀ receipt : (Fin P.count → ↥sites → Fin L →
      (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
    (∀ (j : Fin P.count) (a : ↥sites) (b : Fin L),
      let z := physicalLatticeSite (r:ℝ) a.val
      let θ := node j a b
      let field := P.original j
      let p := (z,field.offset z + P.samplingRadius • θ.val j)
      let raw := field.angular.hessian p
      let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      z ∈ closedBall center (4*(u:ℝ)) →
      SpectralSeparated (field.ratioAtShift z (P.samplingRadius • θ.val j)) (h^par.η) →
      ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
        receipt j a b A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
        (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
          (physicalSchwartzChirp 2 0 chirp y * (Real.exp (-Q y y) : ℂ))) ∧
        ∀ p : Fin (ℓ+1), ∀ j ≤ schedule p.val, RegisteredProfileCosts (schedule p.val) j
          (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
          (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
    ∃ window : P.window = ball center (128*(u:ℝ)),
    let R := N₁.assignedNormalChart center u (assigned_material_inside P u window)
    let sub := subset_closure.trans (P.assigned_buffer R u rfl window)
    let compact := P.registered_sheet_compact old layout
    ∃ sign : ∀ z ∈ R.domain, ∀ x : X, x ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) x,
    let A := P.assignedCover R rfl rfl rfl rfl sub compact sign
    ∃ G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count),
    ∃ pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a),
    ∃ single : ∀ j, (G.menu j).size = 1,
      (G.labels = P.assignedLabels R rfl rfl rfl rfl sub compact sign ∧
      G.law₀ = compactMaterialHaar Kθ μ₀ ∧ G.order = m+degree ∧
      (∀ j, G.jacobian j = (fun _ => 1) ∧ G.weights j = (fun _ _ => density₀ j))) ∧
    ∃ rule : Fin P.count → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes Θ) q) (coords Kθ)) L,
      (∀ a j, (rule a j).node = node a j) ∧
      ∀ T : Tensor, Priced site T grade w targetFee →
      P.MaterialColumnReading R A G pol single par atlas win N J q degree count cap L material ℓ
        u v d r C bill error value c atom t L₀ α price (solution 0*vacuum) mask cut
        node receipt rule T := by
  intro buy R₀ floor J degree h t gate low budget u width ρ radial window collar seen rows
    a size labels raw boundedRaw visible jets angularDegree frozen joint support cutN cutJ
    v w d r m C fee ratio error bill narrow scale sites cells solve node member separated
    L₀ α ℓ need moments pay solution vacuum fnn snn nn schedule high limit many
    O d₀ Cχ B price vals χ live cG G₀ Y₀ R_B F₀ E₀ geo receipt profiles
  obtain ⟨registered,sign,G,pol,single,names,law,rankEq,jac,flight,allowed,active,
    zero,multi,chop,rad,sampled⟩ :=
    P.realize_material_room par enough positive count q material grades degrees rank bound δ
      highSlow hd l grade cap L sufficient long slots tensor stress atlas win sameAtlas sameWindow
      metric fixed rowFee inverseFee cutFee targetFee ni c spatial mass initial hc ft angular Rad
      cost total atom arityCap old bounded layout radius value right capRadius gaussian beta
      mask reg cut agree smooth rangeCut gate low budget u width ρ radial window collar seen rows
      a size labels boundedRaw visible jets angularDegree frozen joint support cutN cutJ
      narrow scale node separated
  refine ⟨registered,?_⟩
  intro R sub compact
  refine ⟨sign,?_⟩
  intro A
  refine ⟨G,pol,single,⟨names,law,rankEq,jac⟩,?_⟩
  obtain ⟨one,_,same,_⟩ := (material_radius_entry stage).choose_spec h site.positive gate
  have received := rows material le_rfl
  rw [show min t (1/2) = t from same] at received
  have observed : ball center (32*(u:ℝ)) ⊆ site.obs i := by
    rw [show 32*(u:ℝ) = ρ by linarith only [width,radial]]
    exact seen
  have exactRule : JointMomentCells Kθ G.law₀ q L cells := by rw [law]; exact solve
  unfold JointMomentCells at exactRule
  choose rule data using fun j a => exactRule (node j a) (member j a)
  have named : ∀ j a, (rule j a).node = node j a := fun j a => (data j a).1
  refine ⟨rule,named,?_⟩
  intro T priced
  unfold MaterialColumnReading
  exact P.installed_haar_columns R A G pol par atlas win T N J q degree count cap L material
    u v d r C bill error value angular right c atom mask cut single allowed active zero multi chop
    rad L₀ α need moments tensor rowFee inverseFee hc pay solution vacuum fnn snn nn schedule high
    limit many metric stress fixed one width flight registered observed received
    (cG:=cG) (G₀:=G₀) (R₀:=Y₀) (R_B:=R_B) (F₀:=F₀) (E₀:=E₀) geo node (sampled T priced) receipt profiles rule named

#print axioms material_room_columns
end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
