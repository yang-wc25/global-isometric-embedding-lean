import CriticalEmbedding.Feedback.MovingLatticePrice
import CriticalEmbedding.Feedback.PhysicalSamplingPrice

/-!
Simultaneous angular and spatial sampling at the actual packet width.
The rules may vary at every lattice site. The two constants are chosen
before any window, dilation, family, mesh or positive cubature is fixed.
-/

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical NNReal
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Convergence.Smoothing Endpoint.GaussianPrimary Installation
open Installation.NativeAccelerationJets
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n stage : ℕ} {σ B Θ : Type*} [Fintype σ] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [CompleteSpace B] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X
local notation "Pos" => {s : ℝ // 0 < s}


theorem simultaneous_sampling_price (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (c : ℝ) (hc : 0 < c) (P J N : ℕ) (M T : ℝ) (hM : 0 ≤ M) (ht : 0 ≤ T) :
    let m := J+N+n+1
    ∃ Q ≥ (0:ℝ), ∀ (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w → (d:ℝ) ≤ 1 →
      ∀ ρ ∈ Icc (0:ℝ) cap,
      let key := fun θ => a+ρ • angularVector coords θ
      ∀ χ : X → ℝ, ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
        WeightedJetBound m w univ χ T →
      ∀ F : Wide → B, ContDiff ℝ ∞ F →
        (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ J,
          ‖iteratedFDeriv ℝ (P+1) (fun u => angularSiteJet F k ((u,z),y)) p‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
        (∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) (z,y)‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ, ∀ R : ∀ i : ↥S,
        PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
      ForcingJet J d univ univ
        (angularSiteSample S r d R key χ F - angularSiteContinuum μ key χ F d)
        (Q * (ρ^(P+1)+((r:ℝ)/d)^N)) := by
  intro m
  obtain ⟨D₀,hD,angular⟩ := uniform_angular_error (n:=n) (B:=B) μ coords cc a cap c hc P J
  obtain ⟨C,hC,spatial⟩ := moving_lattice_price (n:=n) (B:=B) J N
  let g := fun y : X => M * Real.exp (-c*‖y‖^2)
  let g' := fun y : X => (2:ℝ)^m * T * g y
  have hg : Integrable g' := ((integrable_floor_gaussian n hc).const_mul M).const_mul _
  have ng : 0 ≤ ∫ y, g' y := integral_nonneg (fun y => by unfold g' g; positivity)
  let U := T*D₀*M
  let V := C*((N+n+1+1:ℕ):ℝ)*(∫ y, g' y)
  have nu : 0 ≤ U := by unfold U; positivity
  have nv : 0 ≤ V := by unfold V; positivity
  refine ⟨max U V,nu.trans (le_max_left ..),?_⟩
  intro r d w rd dw unit ρ hr key χ sc compact wc F sf angularRows centreRows S L R
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  let H := fun p : X × X => χ p.1 • angularIntegral μ key F p
  have sh : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul (angularIntegral_smooth μ key ck F sf)
  have off (z : X) (hz : z ∉ tsupport χ) (y : X) : H (z,y) = 0 := by
    simp only [H,image_eq_zero_of_notMem_tsupport hz,zero_smul]
  have bound := weighted_angular_envelope μ key ck F sf w χ sc wc g
    (fun y => mul_nonneg hM (Real.exp_pos _).le) centreRows
  have lattice := spatial g' hg r d w rd dw (tsupport χ) compact H sh off bound
  have cut (z : X) (_ : z ∈ tsupport χ) : |χ z| ≤ T := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      wc.2 0 (Nat.zero_le _) z (mem_univ _)
  have moment := angular (tsupport χ) F sf M hM angularRows r d rd unit S
    (fun i hi => (mem_physicalLatticeSites _ compact r i).mp hi) L R ρ hr χ T ht cut
  change ForcingJet J d univ univ
    (angularSiteMean μ key χ F S r d - angularSiteContinuum μ key χ F d)
    (C*((r:ℝ)/d)^N * ((N+n+1+1:ℕ):ℝ) * (∫ y, g' y)) at lattice
  have total := ForcingJet.add isOpen_univ Subset.rfl moment lattice
  rw [sub_add_sub_cancel] at total
  apply total.increase
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (le_max_left U V) (pow_nonneg hr.1 _)
  · rw [show C*((r:ℝ)/d)^N * ((N+n+1+1:ℕ):ℝ) * (∫ y, g' y) =
        V*((r:ℝ)/d)^N by unfold V; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right U V)
      (pow_nonneg (div_nonneg r.property.le d.property.le) _)

#print axioms simultaneous_sampling_price
end CriticalEmbedding.Feedback
