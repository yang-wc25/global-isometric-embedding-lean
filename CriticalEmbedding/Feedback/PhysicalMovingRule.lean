import CriticalEmbedding.Feedback.SimultaneousSampling

/-! In a selected material room the original broad angular derivatives
are available up to its actual sampling radius. Fix the Gaussian mass
price first, including the norm of the original coordinate map. The
cap is then chosen separately in each room. -/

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


local notation "Ix" => Fin n → ℤ

private theorem movingSampleRegular {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {N : ℕ}
    (S : Finset Ix) (r d : ℝ) (R : ∀ i : ↥S, PositiveMomentRule μ φ N)
    (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (angularSiteSample S r d R key χ F) := by
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro l _
  exact (sf.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _

/-- Uniform finite angular replacement, on any subset of the same
spatial stencil. The window weight is only evaluated at the nodes. -/
theorem moving_angular_error (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (c : ℝ) (hc : 0 < c) (P J : ℕ) :
    ∃ decay₀ ≥ (0:ℝ), ∀ (a : Ang) (cap : ℝ) (K : Set X) (F : Wide → B), ContDiff ℝ ∞ F →
    ∀ M ≥ (0:ℝ), (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ K,
      ∀ y, ∀ k ≤ J, ‖iteratedFDeriv ℝ (P+1)
        (fun u => angularSiteJet F k ((u,z),y)) p‖ ≤ M * Real.exp (-c * ‖y‖^2)) →
    ∀ (r d : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → ∀ S : Finset Ix,
      (∀ i ∈ S, physicalLatticeSite (r:ℝ) i ∈ K) →
    ∀ L : ℕ, ∀ R : ∀ i : ↥S,
      PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
    ∀ ρ ∈ Icc (0:ℝ) cap, let key := fun θ => a + ρ • angularVector coords θ
    ∀ (χ : X → ℝ) (T : ℝ), 0 ≤ T → (∀ z ∈ K, |χ z| ≤ T) →
    ForcingJet J d univ univ
      (angularSiteSample S r d R key χ F - angularSiteMean μ key χ F S r d)
      (T * decay₀ * M * ρ^(P+1)) := by
  obtain ⟨C,hC,gauss⟩ := CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.exists_original_gaussian_grid_mass n c hc
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (angularVector_continuous coords cc).continuousOn
  let size := max 1 b
  have hs : 0 ≤ size := zero_le_one.trans (le_max_left ..)
  have sizeBound (θ : Θ) : ‖angularVector coords θ‖ ≤ size :=
    (hb _ (mem_univ θ)).trans (le_max_right ..)
  let decay₀ := (2*size^(P+1)/(P.factorial:ℝ))*C
  have nn : 0 ≤ decay₀ := by unfold decay₀; positivity
  refine ⟨decay₀,nn,?_⟩
  intro a cap K F sf M hM raw r d rd unit S hit L R ρ hr key χ T nt cut
  have hρ := hr.1
  have ck : Continuous key :=
    continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  have sample := movingSampleRegular S r d R key χ F sf
  have mean : ContDiff ℝ ∞ (angularSiteMean μ key χ F S r d) :=
    by
      apply ContDiff.const_smul
      apply ContDiff.sum
      intro m _
      exact ((angularIntegral_smooth μ key ck F sf).comp
        (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹))).const_smul _
  refine ⟨sample.sub mean |>.contDiffOn, (sample.sub mean).contDiffOn.of_le (by simp), by positivity, ?_⟩
  intro k hk x _
  have le : (k : ℕ∞ω) ≤ ∞ := by simp
  rw [iteratedFDeriv_sub_apply (sample.contDiffAt.of_le le) (mean.contDiffAt.of_le le),
    ← abs_of_nonneg (pow_nonneg d.property.le k), ← Real.norm_eq_abs, ← norm_smul, smul_sub,
    angularSiteSample_jet S r d R key χ F sf k x, angularSiteMean_jet μ key ck χ F sf S r d k x]
  let z := physicalLatticeSite (n:=n) (r:ℝ)
  let y := fun i => siteOffset d x (z i)
  let cost := (2*M*size^(P+1)/(P.factorial:ℝ))*ρ^(P+1)
  let f := fun i : ↥S => ∑ l, (R i).weight l • angularSiteJet F k ((key ((R i).node l),z i.val),y i.val)
  let g := fun i => angularIntegral μ key (angularSiteJet F k) (z i, y i)
  have each (i : ↥S) : ‖f i - g i.val‖ ≤ cost * Real.exp (-c * ‖y i.val‖^2) := by
    let packet := fun p => angularSiteJet F k ((p,z i.val),y i.val)
    have reg : ContDiff ℝ ∞ packet := (angularSiteJet_smooth F sf k).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have estimate := (R i).angular_taylor_error cc packet (reg.of_le (by simp)) a ρ size
      (M * Real.exp (-c * ‖y i.val‖^2)) hρ (mul_nonneg hM (Real.exp_pos _).le) sizeBound
      (fun θ t ht => by
        apply raw _ _ _ (hit _ i.property) _ k hk
        exact ⟨(t*ρ,θ),⟨⟨mul_nonneg ht.1 hρ,(mul_le_of_le_one_left hρ ht.2).trans hr.2⟩,
          mem_univ _⟩, by dsimp; rw [smul_smul]⟩)
    exact estimate.trans_eq (by unfold cost; rw [mul_pow]; ring)
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have result := physical_defect_sum S (((r:ℝ)/(d:ℝ))^n)
    (pow_nonneg (div_nonneg r.property.le d.property.le) _) f g
    (fun i => χ (z i)) (fun i => Real.exp (-c * ‖y i‖^2)) nt hcost
    (fun i hi => cut _ (hit i hi)) ((gauss r d x d.property rd).2.2 S) each
  exact result.trans_eq (by unfold decay₀ cost; ring)

#print axioms moving_angular_error

theorem moving_sampling_price (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (c : ℝ) (hc : 0 < c) (P J N : ℕ) (M T : ℝ) (hM : 0 ≤ M) (ht : 0 ≤ T) :
    let m := J+N+n+1
    ∃ Q ≥ (0:ℝ), ∀ (a : Ang) (cap : ℝ) (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w → (d:ℝ) ≤ 1 →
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
  obtain ⟨D₀,hD,angular⟩ := moving_angular_error (n:=n) (B:=B) μ coords cc c hc P J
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
  intro a cap r d w rd dw unit ρ hr key χ sc compact wc F sf angularRows centreRows S L R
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
  have moment := angular a cap (tsupport χ) F sf M hM angularRows r d rd unit S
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

#print axioms moving_sampling_price
end CriticalEmbedding.Feedback
