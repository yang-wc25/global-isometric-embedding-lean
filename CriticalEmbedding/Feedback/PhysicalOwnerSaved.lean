import CriticalEmbedding.Feedback.PhysicalHaarRight
import CriticalEmbedding.Feedback.HistoryOwnerEnvelope

/-! Read both right columns and all profile costs of the original
returned mark. The trailing source equation is retained verbatim,
so this applies to the original onsite receipt without solving again. -/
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

theorem MaterialHaarRoom.owner_saved_price (P : MaterialHaarRoom μ body N y)
    {stage ℓ : ℕ} (par : PhysicalFeedbackParameters n stage) (h right : ℝ)
    (u w : Pos) (window : P.window = ball y (128*(u:ℝ)))
    (paid : P.registeredRight right)
    (z : X) (nearby : z ∈ closedBall y (4*(u:ℝ)))
    (j : Fin P.count) (θ : body (P.sheet j) (P.arity j))
    (mark : PolynomialMark (Fin 1) n (criticalDim n))
    (grade : ℕ → ℕ) (solution : Fin (ℓ+1) → ℝ) (vals : ℕ → ℝ)
    (source : (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop) :
    let field := P.original j
    let point := (z,field.offset z + P.samplingRadius • θ.val)
    let d := registeredPrimaryWidth w
    let raw := field.angular.hessian point
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let price := fun (A D₁ : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)) =>
      ∀ l : Fin (ℓ+1), ∀ q ≤ grade l.val, RegisteredProfileCosts (grade l.val) q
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
    ∀ β A D₁ a b, trace β A D₁ a b →
      (‖β‖ ≤ right ∧ price A D₁ a b) ∧ source A D₁ a b := by
  intro field point d raw Q chirp price trace β A D₁ a b reading
  obtain ⟨same,_,_,_,_,_,_,_,profiles,receipt⟩ := reading
  have valid : z ∈ P.window := by
    rw [window]
    exact closedBall_subset_ball (by linarith only [u.property] :
      4*(u:ℝ) < 128*(u:ℝ)) nearby
  have both : ∀ l, ‖β l‖ ≤ right := by
    rw [same]
    exact (paid z valid j θ).2
  have nn : 0 ≤ right := (norm_nonneg _).trans (both 0)
  exact ⟨⟨(pi_norm_le_iff_of_nonneg nn).mpr both,profiles⟩,receipt⟩

#print axioms MaterialHaarRoom.owner_saved_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
