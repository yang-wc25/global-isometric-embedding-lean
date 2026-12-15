import CriticalEmbedding.Feedback.FreshBandPlaced
import CriticalEmbedding.Feedback.FreshBandCover

noncomputable section
open Set Function IsManifold Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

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

@[reducible] private local instance chargedRoomFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance chargedRoomFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))


local notation "CodeK" => ℕ × ℕ × (Fin n → ℤ)
local notation "StampK" => PolynomialMark (Fin 1) n (criticalDim n)

/-- One point, with the original source relation at the original address and mass. -/
def broadKeptAt {stage k₀ ℓ : ℕ} (par : PhysicalFeedbackParameters n stage)
    (N : NormalMeanChart S k₀ site.reference (site.chart i) site.σ)
    (center : X) (u step : ℝ) (w : Pos) (freq right : ℝ)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ) (grade : ℕ → ℕ)
    (source : CodeK → ℝ → StampK → BroadTrace n → Prop)
    (code : CodeK) (wt : ℝ) (f g : M → Y) : Prop :=
  let z := physicalLatticeSite step code.2.2
  z ∈ closedBall center (4*u) ∧
  ∃ (mk : StampK) (path : BroadTrace n), source code wt mk path ∧
    PlacedReturn (site:=site) (i:=i) N ℓ (site.amplitude^par.β) (ball center (8*u)) z w mk
      (broadChargedTrace par site.amplitude w mk freq right fee solution initial grade path) f g

/-- Keep prices and the exact raw path on the *chosen* room.
The parameters and degree have already been bought when G is chosen.
In particular the solver witness is not recovered after placement. -/
theorem broad_charged_room {τ : Type*} [Fintype τ] (q L : ℕ) (coords : Kθ → τ → ℝ)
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
    let provenance := fun (code : CodeK) (wt : ℝ) (mk : StampK) (path : BroadTrace n) =>
      ∃ (a : I) (j : ↥(physicalLatticeSites (tsupport χ) compact r)) (t : Fin L),
        let z := physicalLatticeSite (r:ℝ) j.val
        code = ((Fintype.equivFin I a).val,t.val,j.val) ∧
        (R a j).node t = node a j t ∧
        wt = G.siteMass pol T C degree a r d (fun x => W x * χ x) z (node a j t) ((R a j).weight t) ∧
        mk = singleHistoryMark ((G.menu a).mark (node a j t) ((d:ℝ),z)) (single a) ∧
        path = trace a j t
    (∀ p : room.Point, W (physicalLatticeSite (r:ℝ) (room.code p).2.2) ≠ 0) →
    ∀ p : room.Point, ∃ u_field v : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u_field ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v ∧
      tsupport u_field ⊆ room.body p ∧ tsupport v ⊆ room.body p ∧
      broadKeptAt (site:=site) (i:=i) par N center u (r:ℝ) d freq right fee solution initial grade
        provenance (room.code p) (room.mass p) u_field v ∧
      ∀ (U V : QuarticWeight n M) (k : Fin U.count) (l : Fin V.count),
        U.realField k = room.positions.realPosition p →
        U.imagField k = room.positions.imagPosition p →
        V.realField l = u_field → V.imagField l = v →
        SolvedColumn.{_,_,_,0} (W:=U) (T:=V) S par J order maxRadius maxC width α K
          site d i k l (room.body p) := by
  intro h t u ρ O d₀ Cχ B price vals hc hp interior narrow contained seen purchase
    cG G₀ R₀ R_B F₀ E₀ geo profiles stencil room provenance activeCut p
  let marked := fun (a : I) (j : ↥(physicalLatticeSites (tsupport χ) compact r)) (l : Fin L) =>
    let z := physicalLatticeSite (r:ℝ) j.val
    let m := singleHistoryMark ((G.menu a).mark (node a j l) ((d:ℝ),z)) (single a)
    broadChargedTrace par h d m freq right fee solution initial grade (trace a j l)
  have attach := G.registered_room_placements pol T C degree r d W q L coords χ compact R node same
    cap active single low constant chop par J order maxRadius maxC width α K wide radius
    need moments stress row inverse freq right floor pd fee solution initial fnn snn zero
    grade hi limit many N met tensor Z inside metric center unit marked hc hp interior
    narrow contained seen purchase geo (by
      intro a j l z θ m support cut live
      obtain ⟨damp,tuple,β,pair,realEq,imagEq,A₁,D₁,a₁,b₁,record,base,lead,rows⟩ :=
        profiles a j l support cut live
      refine ⟨damp,tuple,β,pair,realEq,imagEq,A₁,D₁,a₁,b₁,?_,base,lead,rows⟩
      exact broad_charge_before_placement par h d m freq right fee solution initial grade
        (trace a j l) β tuple pair A₁ D₁ a₁ b₁ record rows)
  obtain ⟨f,g,cf,cg,sf,sg,⟨a,j,l,hcode,hnode,hm,retained⟩,column⟩ := attach p
  let z := physicalLatticeSite (r:ℝ) j.val
  let mk := singleHistoryMark ((G.menu a).mark (node a j l) ((d:ℝ),z)) (single a)
  have readZ : physicalLatticeSite (r:ℝ) (room.code p).2.2 = z := by rw [hcode]
  have occupied : W z ≠ 0 := by rw [← readZ]; exact activeCut p
  refine ⟨f,g,cf,cg,sf,sg,?_,column⟩
  unfold broadKeptAt
  rw [readZ]
  exact ⟨interior z ((mem_physicalLatticeSites (tsupport χ) compact r j.val).mp j.property) occupied,
    mk,trace a j l,⟨a,j,l,hcode,hnode,hm,rfl,rfl⟩,retained⟩

#print axioms broad_charged_room
end CriticalEmbedding.Feedback.PhysicalBand
end
