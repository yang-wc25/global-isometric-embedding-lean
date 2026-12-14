import CriticalEmbedding.Feedback.CentreAverage

/-! Move the physical mask inside the *same* finite angular
and spatial sums. Only offset jets of the packet enter this step. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function MeasureTheory
open scoped BigOperators ContDiff Topology Classical NNReal
open Endpoint Convergence Convergence.Smoothing Installation Endpoint.GaussianPrimary
open Installation.NativeAccelerationJets
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 200000
variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {t : ℝ // 0 < t}


variable {σ Θ V : Type*} [Fintype σ] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Θ} {φ : Θ → V} {L : ℕ}
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X


theorem column_defect_identity (W : X → ℝ) (S : Finset Ix) (r d : Pos)
    (R : ∀ i : ↥S, PositiveMomentRule μ φ L)
    (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B) (x : X) :
    W x • angularSiteSample S r d R key χ F x -
      angularSiteSample S r d R key (fun z => W z*χ z) F x =
    ∑ i : ↥S, physicalColumn W r d i.val
      (centreAverage (R i) key χ F (physicalLatticeSite (r:ℝ) i.val)) x := by
  simp only [angularSiteSample,Finset.smul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [physicalColumn,centreAverage,Finset.smul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_comm (W x),←smul_sub,sub_smul,mul_smul]

#print axioms column_defect_identity

theorem column_defect_price (J : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ (μ : Measure Θ) (φ : Θ → V) (L : ℕ), ∀ W : X → ℝ, ContDiff ℝ ∞ W →
      ∀ (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      ∀ P : ℝ, WeightedJetBound (J+1) w univ W P →
      ∀ (S : Finset Ix) (R : ∀ i : ↥S, PositiveMomentRule μ φ L)
        (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B), ContDiff ℝ ∞ F →
      ∀ U M : ℝ, 0 ≤ U → 0 ≤ M →
        (∀ x ∈ tsupport χ, |χ x| ≤ U) → (∀ i ∈ S, physicalLatticeSite (r:ℝ) i ∈ tsupport χ) →
      ∀ v : Pos, (∀ θ z, (v:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(v:ℝ) • p.1),p.2)) (z,y)‖ ≤
          M * Real.exp (-c*‖y‖^2)) →
      ForcingJet J d univ univ (fun x =>
        W x • angularSiteSample S r d R key χ F x -
          angularSiteSample S r d R key (fun z => W z*χ z) F x)
        (C*P*(U*M)*((d:ℝ)/w)) := by
  obtain ⟨C,hC,buy⟩ := column_sum_jet (B:=B) n J c hc
  refine ⟨C,hC,?_⟩
  intro μ φ L W sw r d w fine narrow P wt S R key χ F sf U M hu hm cut inside v rows
  let x := fun i : ↥S => physicalLatticeSite (r:ℝ) i.val
  let H := fun i : ↥S => centreAverage (R i) key χ F (x i)
  have regular (i) : ContDiff ℝ ∞ (H i) := centre_average_smooth (R i) key χ F sf (x i)
  have bound (i) (y) (k) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k (H i) y‖ ≤ U*M*Real.exp (-c*‖y‖^2) := by
    have hit : x i ∈ tsupport χ := inside i.val i.property
    rw [mul_assoc]
    apply centre_average_jet (R i) key χ F sf v (x i) y k _ _ (cut _ hit)
    intro θ
    exact rows θ ((v:ℝ)⁻¹ • x i) (by simpa only [smul_inv_smul₀ v.property.ne'] using hit) y k hk
  apply ForcingJet.congr isOpen_univ Subset.rfl
    (buy W sw r d w fine narrow P wt S H regular (U*M) (mul_nonneg hu hm) bound)
  intro t _
  exact column_defect_identity W S r d R key χ F t

#print axioms column_defect_price
end CriticalEmbedding.Feedback
