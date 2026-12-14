import CriticalEmbedding.Feedback.PhysicalOwnerSaved
import CriticalEmbedding.Feedback.PhysicalOwnerBody

/-! Consume one occupied site of the original physical room. The
explicit right columns and the return prices come from the same
trajectory. Keep its source equation and recover the full chart
body, even before taking the physical image. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Convergence.Smoothing
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped NativeRadialOperators

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}

local notation "Model" => CriticalEmbedding.E n

variable {H : Type*} {μ : H → ∀ k,Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k,Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}

open Metric Convergence Installation Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Feedback
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

open CriticalEmbedding.Feedback.PhysicalBand Endpoint.SpatialGaussianFamily
local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {idx : Type*} [Fintype idx] [DecidableEq idx]
  {site : MixedPhysicalSite (ℕ⊕ℕ) idx n M} {i : idx}

theorem MaterialHaarRoom.owner_occupied_reading
    {N₁ : NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ}
    (P : MaterialHaarRoom μ body N₁ y) {stage ℓ : ℕ}
    (par : PhysicalFeedbackParameters n stage) (right : ℝ) (u w : Pos)
    (window : P.window = ball y (128*(u:ℝ))) (paid : P.registeredRight right)
    (z : X) (nearby : z ∈ closedBall y (4*(u:ℝ)))
    (j : Fin P.count) (θ : body (P.sheet j) (P.arity j))
    (mark : PolynomialMark (Fin 1) n (criticalDim n))
    (coord : Fin n → StrongDual ℝ X) (c value mass : ℝ) (f₀ g₀ f g : M → Y)
    (schedule grade : ℕ → ℕ) (eq : ∀ l, grade l = schedule l)
    (solution : Fin (ℓ+1) → ℝ) (vals : ℕ → ℝ)
    (source : (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop) :
    let h := site.amplitude
    let τ := 33*h^(blockExponent stage/2-blockExponent stage/640)
    let ob := site.chart i
    let O := ball y (8*(τ/128))
    let rawBody := primaryCutoffBody (fun t => physicalGroundCutoff n (h^par.β • t)) z w
    let cover := ob.symm '' rawBody
    let field := P.original j
    let point := (z,field.offset z + P.samplingRadius • θ.val)
    let d := registeredPrimaryWidth w
    let raw := field.angular.hessian point
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let price := fun (A D₁ : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)) =>
      ∀ l : Fin (ℓ+1), ∀ q ≤ schedule l.val, RegisteredProfileCosts (schedule l.val) q
        (A l.val) (D₁ l.val) (a l.val) (b l.val)
        (solution l*h^(-par.η)*((d:ℝ)^3*vals l.val))
    let trace := fun (β : Fin 2 → StrongDual ℝ X)
        (A D₁ : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)) =>
      β = field.angular.right point ∧ mark.frequency = field.frequency point ∧
      mark.frequency ≠ 0 ∧ mark.damping = Q ∧ mark.chirp = chirp ∧
      SpectralSeparated (field.ratioAtShift z (P.samplingRadius • θ.val)) (h^par.η) ∧
      D₁ 0 = 0 ∧
      (∀ t, A 0 t = registeredPrimaryScale d *
        (physicalSchwartzChirp 2 0 chirp t * (Real.exp (-Q t t) : ℂ))) ∧
      price A D₁ a b ∧ source A D₁ a b
    h ≤ ((draw_room_entry par 2).choose:ℝ) → (u:ℝ) = τ/128 →
    (w:ℝ) ≤ Real.sqrt (h^blockExponent stage) → ball y (τ/4) ⊆ site.obs i →
    NominalCompanion ob (site.window i) z w (h^par.β) c value mark coord f₀ g₀ f g →
    PlacedReturn (site:=site) (i:=i) N₁ ℓ (h^par.β) O z w mark trace f g →
    rawBody ⊆ ob.target ∧ ob '' cover = rawBody ∧ cover ⊆ ob.source ∧
    (cover ⊆ site.window i ∧
      tsupport (Real.sqrt mass • f) ⊆ cover ∧ tsupport (Real.sqrt mass • g) ⊆ cover ∧
      z ∈ closedBall y (4*(u:ℝ)) ∧ ∀ x ∈ cover, ‖ob x-z‖ ≤ (w:ℝ)*(2/h^par.β)) ∧
    (∀ β A D₁ a b, trace β A D₁ a b → ‖β‖ ≤ right ∧
      ∀ l : Fin (ℓ+1), ∀ q ≤ grade l.val, RegisteredProfileCosts (grade l.val) q
        (A l.val) (D₁ l.val) (a l.val) (b l.val)
        (solution l*h^(-par.η)*((d:ℝ)^3*vals l.val))) ∧
    ∃ β A D₁ a b, trace β A D₁ a b ∧ ‖β‖ ≤ right ∧
      mark.realCoeff 0 = N₁.groundVector z mark.frequency (β 0) ∧
      mark.imagCoeff 0 = N₁.groundVector z mark.frequency (β 1) ∧
      price A D₁ a b ∧ source A D₁ a b := by
  intro h τ ob O rawBody cover field point d raw Q chirp price trace gate size width seen pair placed
  obtain ⟨_,target,active,same,move,supported⟩ :=
    owner_physical_body par site i y z u w gate size width seen nearby
  obtain ⟨_,home,_,_,re,im⟩ := supported mark coord f₀ g₀ f g c value mass pair
  have priceOf := P.owner_saved_price par h right u w window paid z nearby
    j θ mark schedule solution vals source
  refine ⟨target,same,active,⟨home,re,im,nearby,move⟩,?_,?_⟩
  · intro β A D₁ a b receipt
    have ready := (priceOf β A D₁ a b receipt).1
    refine ⟨ready.1,?_⟩
    intro l
    rw [eq l.val]
    exact ready.2 l
  · obtain ⟨β,A,D₁,a,b,receipt,left,other,_⟩ := placed
    have signed := priceOf β A D₁ a b receipt
    exact ⟨β,A,D₁,a,b,receipt,signed.1.1,left,other,signed.1.2,signed.2⟩

#print axioms MaterialHaarRoom.owner_occupied_reading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
