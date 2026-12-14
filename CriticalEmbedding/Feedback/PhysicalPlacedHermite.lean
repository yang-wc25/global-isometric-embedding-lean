import CriticalEmbedding.Feedback.PhysicalPlacedColumns
import CriticalEmbedding.Feedback.HistorySolvedColumn
import CriticalEmbedding.Feedback.PhysicalBroadMark

/-! Consume the actual registered profiles on each occupied mark. All
costs, orders, the reference normal frame and the width are held fixed
through the promotion from a chart solution to measured columns. -/

noncomputable section
open Set Function IsManifold Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

namespace SpatialGaussianFamily
variable {k : ℕ} {«ι» I P : Type*} {S : Type} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
  (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)
variable [DecidableEq «ι»] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
open Metric Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

@[reducible] private local instance roomChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance roomChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

/-- One trajectory of return profiles and the two actual functions assembled from it. -/
def PlacedReturn {k₀ : ℕ}
    (N : NormalMeanChart S k₀ site.reference (site.chart i) site.σ)
    (ℓ : ℕ) (ρ : ℝ) (O : Set X) (z : X) (w : Pos)
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
    (u v : M → Y) : Prop :=
  let ob := site.chart i
  let shape := fun y : X => physicalGroundCutoff n (ρ • y)
  let body := ob.symm '' primaryCutoffBody shape z w
  let w₀ := registeredPrimaryWidth w
  let χ := historyFineMask ℓ z w ρ
  let carrier := doubleVisitPhase w₀ z m.frequency
  let ref := site.reference ∘ (ob.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k₀)
  ∃ (β : Fin 2 → StrongDual ℝ X) (A₁ D₁ : ℕ → SchwartzMap X ℂ)
    (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
    trace β A₁ D₁ a₁ b₁ ∧
    m.realCoeff 0 = N.groundVector z m.frequency (β 0) ∧
    m.imagCoeff 0 = N.groundVector z m.frequency (β 1) ∧
    D₁ 0 = 0 ∧
    (∀ y, A₁ 0 y = registeredPrimaryScale w₀ *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) ∧
    ∃ U V : Unit → ℕ → M → Y,
      u = (∑ p ∈ Finset.range (ℓ+1), (1:ℝ) • ∑ j, U j p) ∧
      v = (∑ p ∈ Finset.range (ℓ+1), (1:ℝ) • ∑ j, V j p) ∧
      ∀ j, ∀ p : Fin (ℓ+1),
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (U j p.val) ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (V j p.val) ∧
        tsupport (U j p.val) ⊆ body ∧ tsupport (V j p.val) ⊆ body ∧
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ ref N.frame str ob O (χ p.val)
          (ordinaryReturnCovectors z w₀ β carrier (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val))
          carrier 0 0 (U j p.val) (V j p.val)

#print axioms PlacedReturn

/-- Preserve the supplied source equations on the very profiles used
to solve the column at the retained point. -/
theorem registered_room_placements {τ : Type*} [Fintype τ] (q L : ℕ) (coords : Kθ → τ → ℝ)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    (R : I → ↥(physicalLatticeSites (tsupport χ) compact r) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L)
    (node : I → ↥(physicalLatticeSites (tsupport χ) compact r) → Fin L → Kθ)
    (same : ∀ a j, (R a j).node = node a j)
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (active : ∀ a, tsupport χ ⊆ (G.plan a).tube.centerWindow)
    (single : ∀ a, (G.menu a).size = 1)
    (low : ∀ a, (G.menu a).grade = fun _ => 0)
    (constant : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (chop : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J order : ℕ)
    (maxRadius maxC width α K : ℝ) (wide : 2 ≤ maxRadius)
    (radius : ∀ a, G.radius a d = site.amplitude^par.β)
    {k₀ ℓ : ℕ} (need moments : ℕ) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (row inverse freq right floor : ℝ) (pd : 0 < floor)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (fnn : ∀ p, 0 ≤ fee p) (snn : ∀ p, 0 ≤ solution p) (zero : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ p, 8*(J+1)+1 ≤ grade p) (limit : ∀ p, grade p ≤ need)
    (many : blockExponent stage/1024 ≤ 2*par.β*(moments:ℝ))
    (N : NormalMeanChart S k₀ site.reference (site.chart i) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (tensor : N.stress = stress)
    (Z : Set X) (inside : Z ⊆ N.domain) (metric : ∀ z ∈ Z, N.metric z = met)
    (center : X) (unit : site.amplitude ≤ 1)
    (trace : I → ↥(physicalLatticeSites (tsupport χ) compact r) → Fin L →
      (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop) :
    let h := site.amplitude
    let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
    let u := t/128
    let ρ := h^par.β
    let O := ball center (8*u)
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound width α row inverse freq right Cχ
    let price := coveredColumnCost par J k₀ stress fee solution initial width α B row inverse
      floor (1/4) moments 1 pd
    let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    solution 0*initial ≤ maxC → price ≤ K →
    (∀ z ∈ tsupport χ, W z ≠ 0 → z ∈ closedBall center (4*u)) → (d:ℝ)*(2/ρ) ≤ u →
    O ⊆ Z → O ⊆ site.obs i → PurchasedNormalRowBounds N met order Z t row inverse →
    ∀ {cG G₀ R₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N.stress site.σ (site.reference ∘ ((site.chart i).symm : X → M))
      N.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k₀)) O O d₀ 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    (∀ a : I, ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r), ∀ l : Fin L,
      let z := physicalLatticeSite (r:ℝ) j.val
      let θ := node a j l
      let m := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) (single a)
      z ∈ tsupport χ → W z ≠ 0 → χ z ≠ 0 →
      (∀ y, floor*‖y‖^2 ≤ m.damping y y) ∧ ‖broadEntries 0 m‖ ≤ freq ∧
      ∃ β : Fin 2 → StrongDual ℝ X, ‖β‖ ≤ right ∧
        m.realCoeff 0 = N.groundVector z m.frequency (β 0) ∧
        m.imagCoeff 0 = N.groundVector z m.frequency (β 1) ∧
      ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
        trace a j l β A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
        (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
          (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) ∧
        ∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val, RegisteredProfileCosts (grade p.val) j
          (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
          (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
    let stencil := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
    let room := G.activeRoom pol T C degree r d W stencil
    let retained := fun (a : I) (j : ↥(physicalLatticeSites (tsupport χ) compact r)) (l : Fin L) =>
      let z := physicalLatticeSite (r:ℝ) (Subtype.val j)
      let m := singleHistoryMark ((G.menu a).mark (node a j l) ((d:ℝ),z)) (single a)
      PlacedReturn (site:=site) (i:=i) N ℓ ρ O z d m (trace a j l)
    ∀ p : room.Point, ∃ u v : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v ∧
      tsupport u ⊆ room.body p ∧ tsupport v ⊆ room.body p ∧
      (∃ (a : I) (j : ↥(physicalLatticeSites (tsupport χ) compact r)) (t : Fin L),
        let z := physicalLatticeSite (r:ℝ) j.val
        room.code p = ((Fintype.equivFin I a).val,t.val,j.val) ∧
        (R a j).node t = node a j t ∧
        room.mass p = G.siteMass pol T C degree a r d (fun x => W x * χ x) z (node a j t) ((R a j).weight t) ∧
        retained a j t u v) ∧
      ∀ (U V : QuarticWeight n M) (k : Fin U.count) (l : Fin V.count),
        U.realField k = room.positions.realPosition p →
        U.imagField k = room.positions.imagPosition p →
        V.realField l = u → V.imagField l = v →
        SolvedColumn.{_,_,_,0} (W:=U) (T:=V) S par J order maxRadius maxC width α K
          site d i k l (room.body p) := by
  intro h t u ρ O d₀ Cχ B price vals hc hp interior narrow contained seen purchase
    cG G₀ R₀ R_B F₀ E₀ geo profiles stencil room retained
  refine G.joint_room_placements pol T C degree r d W q L coords χ compact R node same cap active
    single low constant chop par J order maxRadius maxC width α K wide radius retained ?_
  intro a j l z θ ob m shape amp body support cut live
  obtain ⟨damp,tuple,β,pair,realEq,imagEq,A₁,D₁,a₁,b₁,record,base,lead,rows⟩ :=
    profiles a j l support cut live
  have positive : 0 < u := by
    have hh : 0 < h := site.positive
    dsimp only [u,t]
    positivity
  refine ⟨solution 0*initial,hc,price,hp,?_⟩
  obtain ⟨U,V,pieces,su,sv,tu,tv,pairing⟩ :=
    history_placed_column par J order need moments stress width α row inverse freq right
      floor pd fee solution initial fnn snn zero grade hi limit many site unit i N met tensor Z
      inside metric z center d m (G.menu a).coordinate β damp tuple pair realEq imagEq
      positive (interior z support cut) narrow contained seen purchase geo
      A₁ D₁ a₁ b₁ base lead rows
  refine ⟨_,_,su,sv,tu,tv,?_,pairing⟩
  exact ⟨β,A₁,D₁,a₁,b₁,record,realEq,imagEq,base,lead,U,V,rfl,rfl,pieces⟩

#print axioms registered_room_placements
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
