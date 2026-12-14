import CriticalEmbedding.Feedback.PhysicalPlacedHermite
import CriticalEmbedding.Feedback.PhysicalJointHaarMark
import CriticalEmbedding.Feedback.PhysicalOriginalAngles

/-! At a retained node, identify both quadratic forms and the ground
vectors before applying the actual profile estimates. The degree and
the price use the given angular registration, including its original
Gaussian bound, and do not depend on the number of surviving samples. -/

noncomputable section
open Set Filter Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.SignedPencils.P04
open Endpoint.PhysicalAngles Endpoint.SpatialGaussianFamily Endpoint.GaussianPrimary
open Metric Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance readingChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance readingChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))


variable {n k stage : ℕ} {idx M : Type*} {S : Type} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx}
  {Host : Type*} {laws : Host → ∀ j, Measure (NativeMarkSource 96 j)}
  {bodies : Host → ∀ j, Set (NativeMarkSource 96 j)}
  {N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
  {center₀ : CriticalEmbedding.E n} (P : MaterialHaarRoom laws bodies N₁ center₀)
local notation "Θ" => (∀ j : Fin P.count, NativeMarkSource 96 (P.arity j))
local notation "Kθ" => (Set.univ.pi (fun j : Fin P.count => bodies (P.sheet j) (P.arity j)))
variable {D₀ : NormalMeanChart S k site.reference (site.chart i) site.σ}
  {A : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2
    (Set.univ.pi (fun j : Fin P.count => bodies (P.sheet j) (P.arity j)))}
  (G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)) (C : ℝ) (degree : ℕ)
  (r d : {s : ℝ // 0 < s}) (W : CriticalEmbedding.E n → ℝ)

theorem MaterialHaarRoom.registered_haar_placements (q L : ℕ)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    (R : Fin P.count → ↥(physicalLatticeSites (tsupport χ) compact r) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments (polynomialMomentExponent (σ:=Axes Θ) q) (coords Kθ)) L)
    (node : Fin P.count → ↥(physicalLatticeSites (tsupport χ) compact r) → Fin L → Kθ)
    (same : ∀ a j, (R a j).node = node a j)
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (active : ∀ a, tsupport χ ⊆ (G.plan a).tube.centerWindow)
    (single : ∀ a, (G.menu a).size = 1)
    (low : ∀ a, (G.menu a).grade = fun _ => 0)
    (constant : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (chop : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    (par : PhysicalFeedbackParameters n stage) (J order : ℕ)
    (width α angular : ℝ)
    (radius : ∀ a, G.radius a d = site.amplitude^par.β)
    {ℓ : ℕ} (need moments : ℕ) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (row inverse value right c : ℝ) (pd : 0 < c)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (fnn : ∀ p, 0 ≤ fee p) (snn : ∀ p, 0 ≤ solution p) (zero : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ p, 8*(J+1)+1 ≤ grade p) (limit : ∀ p, grade p ≤ need)
    (many : blockExponent stage/1024 ≤ 2*par.β*(moments:ℝ))
    (met : S ≃L[ℝ] StrongDual ℝ S) (tensor : N₁.stress = stress)
    (Z : Set X) (inside : Z ⊆ N₁.domain) (metric : ∀ z ∈ Z, N₁.metric z = met)
    (unit : site.amplitude ≤ 1)
    (receipt : Fin P.count → ↥(physicalLatticeSites (tsupport χ) compact r) → Fin L →
      (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop) :
    let h := site.amplitude
    let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
    let u := t/128
    let ρ := h^par.β
    let O := ball center₀ (8*u)
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound width α row inverse value right Cχ
    let price := coveredColumnCost par J k stress fee solution initial width α B row inverse
      c (1/4) moments 1 pd
    let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    let sites := physicalLatticeSites (tsupport χ) compact r
    (∀ z ∈ tsupport χ, W z ≠ 0 → z ∈ closedBall center₀ (4*u)) → (d:ℝ)*(2/ρ) ≤ u →
    O ⊆ Z → O ⊆ site.obs i → PurchasedNormalRowBounds N₁ met order Z t row inverse →
    ∀ {cG G₀ R₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart i).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) O O d₀ 1 order
      cG G₀ R₀ R_B F₀ E₀ →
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
    SpectralSeparated ratio (h^par.η) ∧ OpenedScalarCorrection P.basis mark.frequency H₀ pair.1 pair.2) →
    (∀ (j : Fin P.count) (a : ↥sites) (b : Fin L),
      let z := physicalLatticeSite (r:ℝ) a.val
      let θ := node j a b
      let field := P.original j
      let p := (z,field.offset z + P.samplingRadius • θ.val j)
      let raw := field.angular.hessian p
      let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      z ∈ closedBall center₀ (4*u) →
      SpectralSeparated (field.ratioAtShift z (P.samplingRadius • θ.val j)) (h^par.η) →
      ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
        receipt j a b A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
        (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
          (physicalSchwartzChirp 2 0 chirp y * (Real.exp (-Q y y) : ℂ))) ∧
        ∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val, RegisteredProfileCosts (grade p.val) j
          (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
          (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
    let stencil := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compact (R a)
    let room := G.activeRoom pol T C degree r d W stencil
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
      PlacedReturn (site:=site) (i:=i) N₁ ℓ ρ O z d m (trace j a b)
    ∀ p : room.Point, ∃ u v : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v ∧
      tsupport u ⊆ room.body p ∧ tsupport v ⊆ room.body p ∧
      (∃ (j : Fin P.count) (a : ↥sites) (b : Fin L),
        let z := physicalLatticeSite (r:ℝ) a.val
        room.code p = ((Fintype.equivFin (Fin P.count) j).val,b.val,a.val) ∧
        (R j a).node b = node j a b ∧
        room.mass p = G.siteMass pol T C degree j r d (fun x => W x * χ x) z (node j a b) ((R j a).weight b) ∧
        retained j a b u v) ∧
      ∀ (U V : QuarticWeight n M) (k : Fin U.count) (l : Fin V.count),
        U.realField k = room.positions.realPosition p →
        U.imagField k = room.positions.imagPosition p →
        V.realField l = u → V.imagField l = v →
        SolvedColumn.{_,_,_,0} (W:=U) (T:=V) S par J order 2 (solution 0*initial) width α price
          site d i k l (room.body p) := by
  intro h t u ρ O d₀ Cχ B price vals sites interior narrow contained seen purchase
    cG G₀ R₀ R_B F₀ E₀ geo marks profiles stencil room trace retained
  refine G.registered_room_placements pol T C degree r d W q L (coords Kθ) χ compact R node same
    cap active single low constant chop par J order 2 (solution 0*initial) width α price le_rfl
    radius need moments stress row inverse value right c pd fee solution initial fnn snn zero
    grade hi limit many N₁ met tensor Z inside metric center₀ unit trace le_rfl le_rfl interior narrow
    contained seen purchase geo ?_
  intro j a b z θ mark support hit _
  obtain ⟨tuple,frequency,nz,damping,chirp,positive,_,beta,left,rightEq,_,equal,separated,_⟩ := marks j a b
  rw [equal] at separated
  obtain ⟨A₁,D₁,a₁,b₁,saved,base,lead,rows⟩ := profiles j a b (interior z support hit) separated
  refine ⟨positive,tuple,_,beta,left,rightEq,A₁,D₁,a₁,b₁,⟨rfl,frequency,nz,damping,chirp,separated,saved⟩,base,?_,rows⟩
  rw [damping,chirp]
  exact lead

#print axioms MaterialHaarRoom.registered_haar_placements
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
