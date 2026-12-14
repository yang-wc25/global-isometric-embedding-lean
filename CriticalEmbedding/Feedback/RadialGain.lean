import CriticalEmbedding.Feedback.AngularGain
import CriticalEmbedding.Feedback.RadialSamplingPrice

/-! Exact gain on the packet elected by the radial inventory. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Module Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology BigOperators NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.SignedPencils.P04
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

section PaidSampling
open CriticalEmbedding.Installation
variable {n stage k : ℕ} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem radial_sampled_gain (arity : Fin k → ℕ) (a : EuclideanSpace ℝ (Fin (finrank ℝ (radialMomentAmbient arity)))) (cap : ℝ)
    (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let μ := samplingProbability (radialMomentHaar arity)
    let coords := radialMomentCoordinate arity
    ∃ depth : ℕ, 0 < depth ∧
    let N := registeredIntegralDepth n J J depth
    let K := N+J
    ∀ P trunc material : ℕ, 0 < trunc →
      registeredIntegralDepth n q K trunc + 1 ≤ material →
      registeredIterateDegree par material 0 ≤ P →
    ∀ c : ℝ, 0 < c → ∀ M U T radius : ℝ, 0 ≤ M → 0 ≤ U → 0 ≤ T → 0 ≤ radius →
    ∀ fees : Fin (J+1) → ℝ, (∀ k, 0 ≤ fees k) →
    let e := blockExponent stage
    ∃ cost ≥ (0:ℝ), ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      ∀ (r d v w : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
        (d:ℝ) = Real.sqrt (h^(e+2*par.β)) →
        (v:ℝ) = Real.sqrt (h^e) → (w:ℝ) = 33*h^(e/2-e/640)/128 →
      ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*h^par.β →
      let key := fun θ => a+ρ • angularVector coords θ
      ∀ (χ W : X → ℝ), ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
        WeightedJetBound material w univ χ T → ContDiff ℝ ∞ W → WeightedJetBound material w univ W U →
      ∀ (F : ((EuclideanSpace ℝ (Fin (finrank ℝ (radialMomentAmbient arity))) × X) × X) → B), ContDiff ℝ ∞ F →
        (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ K,
          ‖iteratedFDeriv ℝ (P+1) (fun u => angularSiteJet F k ((u,z),y)) p‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
        (∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ material,
          ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) (z,y)‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
      (∀ z ∈ tsupport χ, ∀ y : X,
        angularIntegral μ key F (z,-y) = angularIntegral μ key F (z,y)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ slots : ℕ, ∀ rules : ↥S → RadialFixedMomentPacket arity P slots,
      let profile := nodalProfile S r (fun i => (rules i).rule) key χ F
      ∀ B₀ : ↥S → ℝ, (∀ i, 0 < B₀ i) →
      ∀ L : ∀ k : Fin (J+1), X → (X [×k.val]→L[ℝ] B) →L[ℝ] ℝ,
        (∀ k, ForcingJet N v univ univ (L k) (fees k)) →
        let x := fun i : ↥S => physicalLatticeSite (r:ℝ) i.val
        let R := physicalResponse W r d S profile x (fun i k => B₀ i • L k (x i))
        ∃ u : ↥S → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
          (∀ i, u i * B₀ i = B₀ i - ∑ j, u j * R i j) ∧
          ForcingJet J v univ univ (responseSignal W r d S profile u) (cost * h^(e/640)) := by
  intro μ coords
  letI : CompactSpace (radialMomentBody arity) :=
    isCompact_iff_compactSpace.mp (radial_moment_body_geometry arity).1
  letI : IsProbabilityMeasure μ := radial_sampling_probability arity
  obtain ⟨depth,dp,solve⟩ := sampled_physical_gain (B:=B)
    μ coords (radial_moment_coordinates_continuous arity) a cap par J q high
  refine ⟨depth,dp,?_⟩
  intro N K P trunc material positive rows elected c hc M U T radius hM hu ht nr fees nn e
  obtain ⟨order,enough⟩ := registered_freezing_orders par positive rows elected
  obtain ⟨cost,nc,entry,run⟩ := solve P enough c hc M U T radius hM hu ht nr fees nn
  refine ⟨cost,nc,entry,?_⟩
  intro h hp small r d v w spacing fd fv fw ρ hr shrink key χ W sc compact wc sw ww F sf
    angularRows centreRows parity S slots rules
  exact run h hp small r d v w spacing fd fv fw ρ hr shrink χ W sc compact
    ⟨wc.1,fun i hi => wc.2 i (hi.trans order)⟩ sw
    ⟨ww.1,fun i hi => ww.2 i (hi.trans order)⟩ F sf angularRows
    (fun θ z hz y i hi => centreRows θ z hz y i (hi.trans order)) parity slots
    (fun i => (rules i).rule)

#print axioms radial_sampled_gain

end PaidSampling
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
