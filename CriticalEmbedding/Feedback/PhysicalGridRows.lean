import CriticalEmbedding.Feedback.PhysicalNominalCompanion
import CriticalEmbedding.Feedback.PhysicalHaarReturns
import CriticalEmbedding.Feedback.PhysicalHaarApplication

/-! Couple the normal plan and both solved fields to the exact tuple
on the purchased radial product. The conclusion retains the rule,
raw masses and moment equalities for further joint tests. -/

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
private theorem gridRowsBorel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] gridRowsBorel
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

open Metric Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
universe uIdx
variable {n k stage depth N : ℕ} {idx : Type uIdx} {M : Type*} {S : Type} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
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

namespace MaterialHaarRoom

theorem installed_haar_columns (par : PhysicalFeedbackParameters n stage)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (T : Tensor) (N J q degree count cap L order : ℕ) (u v d r : Pos)
    (C bill error value angular right c atom : ℝ)
    (mask : M → ℝ) (cut : X → ℝ) (single : ∀ j, (G.menu j).size = 1)
    (limitWidth : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (active : ∀ a, tsupport (flightWindow center u) ⊆ (G.plan a).tube.centerWindow)
    (low : ∀ a, (G.menu a).grade = fun _ => 0)
    (constant : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (chop : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    (radius : ∀ a, G.radius a d = site.amplitude^par.β)
    (width α : ℝ)
    {ℓ : ℕ} (need moments : ℕ) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (row inverse : ℝ) (pd : 0 < c)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (fnn : ∀ p, 0 ≤ fee p) (snn : ∀ p, 0 ≤ solution p) (zero : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ p, 8*(J+1)+1 ≤ grade p) (limit : ∀ p, grade p ≤ need)
    (many : blockExponent stage/1024 ≤ 2*par.β*(moments:ℝ))
    (met : S ≃L[ℝ] StrongDual ℝ S) (tensor : N₁.stress = stress)
    (fixed : N₁.metric = fun _ => met) (unit : site.amplitude ≤ 1) :
    let h := site.amplitude
    let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
    let O := ball center (8*(u:ℝ))
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound width α row inverse value right Cχ
    let price := coveredColumnCost par J k stress fee solution initial width α B row inverse
      c (1/4) moments 1 pd
    let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    let sites := physicalLatticeSites (tsupport χ) compact r
    (u:ℝ) = t/128 → (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) →
    P.window = ball center (128*(u:ℝ)) → ball center (32*(u:ℝ)) ⊆ site.obs i →
    PurchasedNormalRowBounds N₁ met order P.window t row inverse →
    ∀ {cG G₀ R₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart i).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) O O d₀ 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    ∀ (node : Fin P.count → ↥sites → Fin L → Kθ),
    P.SampledHaarRoom R A G pol par atlas win T N J q degree count cap L u v d r
      C bill error value angular right c atom mask cut single node →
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
        ∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val, RegisteredProfileCosts (grade p.val) j
          (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
          (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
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
      fun f g : M → Y =>
        NominalCompanion (site.chart i) (site.window i) z d (h^par.β) c value m
          (G.menu j).coordinate (field.realPosition (node j a b)) (field.imagPosition (node j a b)) f g ∧
        PlacedReturn (site:=site) (i:=i) N₁ ℓ (h^par.β) (ball center (8*(t/128))) z d m (trace j a b) f g
    ∀ p : room.Point, ∃ u v : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v ∧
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
        SolvedColumn.{_,_,_,0} (W:=U) (T:=V) S par J order 2 (solution 0*initial) width α price
          site d plan.owner k l (room.body p) := by
  intro h t O d₀ Cχ B price vals χ compact sites widthEq flight window visible rows
    cG G₀ R₀ R_B F₀ E₀ geo node read receipt profiles
  unfold MaterialHaarRoom.SampledHaarRoom at read
  obtain ⟨marks,interior,_,_,rules⟩ := read
  intro rule named
  obtain ⟨same,momentsEq,retained,plan,owner,maskEq,region,margin,
    code,support,accuracy⟩ := rules rule named
  refine ⟨same,momentsEq,retained,plan,owner,maskEq,region,margin,code,support,accuracy,?_⟩
  have inside : O ⊆ P.window := by
    rw [window]
    exact ball_subset_ball (by linarith only [u.property] : 8*(u:ℝ) ≤ 128*(u:ℝ))
  have seen : O ⊆ site.obs i :=
    (ball_subset_ball (by linarith only [u.property] : 8*(u:ℝ) ≤ 32*(u:ℝ))).trans visible
  have solved := P.registered_haar_placements G pol T C degree r d cut q L χ compact rule node same
    limitWidth active single low constant chop par J order width α angular radius need moments
    stress row inverse value right c pd fee solution initial fnn snn zero grade hi limit many
    met tensor P.window P.inDomain (fun z _ => congrFun fixed z) unit receipt
  intro trace kept
  rw [owner]
  have returned := solved (by simpa only [widthEq] using interior)
    (by simpa only [widthEq] using flight)
    (by simpa only [O,widthEq] using inside) (by simpa only [O,widthEq] using seen) rows
    (cG:=cG) (G₀:=G₀) (R₀:=R₀) (R_B:=R_B) (F₀:=F₀) (E₀:=E₀)
    (by simpa only [O,widthEq] using geo) marks (by simpa only [widthEq] using profiles)
  intro p
  obtain ⟨f,g,sf,sg,tf,tg,⟨j,a,b,eq,namedSlot,charge,placed⟩,column⟩ := returned p
  refine ⟨f,g,sf,sg,tf,tg,⟨j,a,b,eq,namedSlot,charge,⟨?_,placed⟩⟩,column⟩
  obtain ⟨_,closed,covered,f₀,g₀,_⟩ := support p
  have within := covered.trans plan.body
  rw [owner] at within
  obtain ⟨amount,_,_,_,_,damp,_⟩ := marks j a b
  exact G.joint_nominal_companion pol T C degree r d cut q L (coords Kθ) χ compact rule
    node same limitWidth active single low constant chop radius p j a b eq f g c value
    amount damp closed within f₀ g₀ tf tg

#print axioms installed_haar_columns
end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
