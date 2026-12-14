import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass
import CriticalEmbedding.Feedback.AngularDegree
import CriticalEmbedding.Feedback.GaussianFreezing
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature

/-!
Each physical centre can carry its own positive rule. We sum its actual
defect before multiplying by the original spatial weight, with the
same rule appearing on both sides of the comparison.
-/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Feedback
open Convergence Convergence.Smoothing Endpoint Endpoint.GaussianPrimary Installation
set_option maxHeartbeats 2000000

variable {n : ℕ}
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {r : ℝ // 0 < r}

/-- A common majorant for all the signed defects. Neither positivity of
the defects nor a consistent enumeration across sites is required. -/
theorem physical_defect_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Finset (Fin n → ℤ)) (u : ℝ) (hu : 0 ≤ u)
    (f : ↥S → Y) (g : (Fin n → ℤ) → Y) (W decay : (Fin n → ℤ) → ℝ)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (weight : ∀ i ∈ S, |W i| ≤ A)
    (paid : u * (∑ i ∈ S, decay i) ≤ C)
    (localEstimate : ∀ i : ↥S, ‖f i - g i.val‖ ≤ B*decay i.val) :
    ‖u • (∑ i : ↥S, W i.val • f i) - u • (∑ i ∈ S, W i • g i)‖ ≤ A*B*C := by
  rw [← Finset.sum_coe_sort S (fun i => W i • g i), ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hu]
  calc
    _ ≤ u * ∑ i : ↥S, (A*B)*decay i.val := by
      apply mul_le_mul_of_nonneg_left _ hu
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (weight _ i.property) (localEstimate i) (norm_nonneg _) ha
    _ = (A*B) * (u * ∑ i ∈ S, decay i) := by
      rw [← Finset.mul_sum,Finset.sum_coe_sort S decay, mul_left_comm]
    _ ≤ A*B*C := mul_le_mul_of_nonneg_left paid (mul_nonneg ha hb)

variable {σ B Θ : Type*} [Fintype σ] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X

private theorem angularSampleRegular {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
theorem uniform_angular_error (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (c : ℝ) (hc : 0 < c) (P J : ℕ) :
    ∃ decay₀ ≥ (0:ℝ), ∀ (K : Set X) (F : Wide → B), ContDiff ℝ ∞ F →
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
  intro K F sf M hM raw r d rd unit S hit L R ρ hr key χ T nt cut
  have hρ := hr.1
  have ck : Continuous key :=
    continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  have sample := angularSampleRegular S r d R key χ F sf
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

theorem actual_angular_error (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (K : Set X) (compact : IsCompact K) (c : ℝ) (hc : 0 < c) (P J : ℕ) :
    ∃ decay₀ ≥ (0:ℝ), ∀ (F : Wide → B), ContDiff ℝ ∞ F →
    ∀ M ≥ (0:ℝ), (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ K,
      ∀ y, ∀ k ≤ P+1+J, ‖iteratedFDeriv ℝ k F ((p,z),y)‖ ≤ M * Real.exp (-c * ‖y‖^2)) →
    ∀ (r d : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → ∀ S : Finset Ix,
      (∀ i ∈ S, physicalLatticeSite (r:ℝ) i ∈ K) →
    ∀ L : ℕ, ∀ R : ∀ i : ↥S,
      PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
    ∀ ρ ∈ Icc (0:ℝ) cap, let key := fun θ => a + ρ • angularVector coords θ
    ∀ (χ : X → ℝ) (T : ℝ), 0 ≤ T → (∀ z ∈ K, |χ z| ≤ T) →
    ForcingJet J d univ univ
      (angularSiteSample S r d R key χ F - angularSiteMean μ key χ F S r d)
      (T * decay₀ * M * ρ^(P+1)) := by
  obtain ⟨D₀,nn,all⟩ := uniform_angular_error (n:=n) (B:=B) μ coords cc a cap c hc P J
  refine ⟨D₀,nn,?_⟩
  intro F sf M hM raw
  exact all K F sf M hM (fun p hp z hz y k hk =>
    (angularSiteJet_broad_bound F sf k (P+1) z y p).trans
      (raw p hp z hz y _ (Nat.add_le_add_left hk (P+1))))

#print axioms uniform_angular_error

section StableRadius
variable {stage : ℕ}

/-- The existing moment degree buys the shift from the sampled width
to the observer width, and division by the square of the sampled width. -/
theorem angular_defect_to_observer (par : PhysicalFeedbackParameters n stage)
    {J q P : ℕ} (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) (enough : J+q ≤ P)
    {a ρ : ℝ} (ha : 0 < a) (small : a ≤ 1) (hr : 0 ≤ ρ) (shrink : ρ ≤ a^par.β)
    (d v : Pos) (fd : (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)))
    (fv : (v:ℝ) = Real.sqrt (a^(blockExponent stage)))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y}
    {fee : ℝ} (nn : 0 ≤ fee)
    (jet : ForcingJet J d univ univ G (fee * ρ^(P+1))) :
    ForcingJet J v univ univ ((((d:ℝ)^2)⁻¹) • G) fee := by
  let t := a^par.β
  have unit : t ≤ 1 := Real.rpow_le_one ha.le small par.beta_pos.le
  have lower : 0 < t := Real.rpow_pos_of_pos ha _
  have power : ρ^(P+1) ≤ t^(J+q+1) :=
    (pow_le_pow_left₀ hr shrink _).trans (pow_le_pow_of_le_one lower.le unit (by omega))
  have reserve : (max 1 ((v:ℝ)/d))^J * t^(J+q+1) ≤ (d:ℝ)^2 := by
    have h := (freezing_mesh_reserve par J q high ha small).2.2.2.2
    have val : (Real.sqrt (a^(blockExponent stage + 2*par.β))) * a^par.β /
        Real.sqrt (a^(blockExponent stage + 2*par.β)) = t :=
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
    rw [val] at h
    rw [fd,fv]
    exact h
  have next := jet.change_width (v:=v) (le_refl J) Subset.rfl Subset.rfl
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _) (((d:ℝ)^2)⁻¹) next
  apply scaled.increase
  have pd := sq_pos_of_pos d.property
  rw [abs_of_pos (inv_pos.mpr pd),inv_mul_le_iff₀ pd]
  rw [mul_comm fee,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left power (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)).trans reserve) nn

theorem angular_defect_with_radius (par : PhysicalFeedbackParameters n stage)
    {J q P : ℕ} (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) (enough : J+q ≤ P)
    {a ρ : ℝ} (radius : ℝ) (nr : 0 ≤ radius) (ha : 0 < a) (small : a ≤ 1) (hr : 0 ≤ ρ) (shrink : ρ ≤ radius * a^par.β)
    (d v : Pos) (fd : (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)))
    (fv : (v:ℝ) = Real.sqrt (a^(blockExponent stage)))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y}
    {fee : ℝ} (nn : 0 ≤ fee)
    (jet : ForcingJet J d univ univ G (fee * ρ^(P+1))) :
    ForcingJet J v univ univ ((((d:ℝ)^2)⁻¹) • G) (fee * radius^(P+1)) := by
  have tp := (Real.rpow_pos_of_pos ha par.β).le
  have bound : fee * ρ^(P+1) ≤ fee * radius^(P+1) * (a^par.β)^(P+1) := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr shrink _) nn
  exact angular_defect_to_observer par high enough ha small tp le_rfl d v fd fv
    (mul_nonneg nn (pow_nonneg nr _)) (jet.increase bound)

#print axioms angular_defect_with_radius

end StableRadius
#print axioms angular_defect_to_observer

/-- Error identity for the same two tables. The two angular defects
are kept with opposite signs until they have been normalized. -/
theorem angular_freezing_transport (A : X → ℝ) (old live frozen newFrozen : X → B)
    {J : ℕ} {v : Pos} (scale : ℝ) {P c b h : ℝ}
    (weight : ForcingJet J v univ univ A P)
    (first : ForcingJet J v univ univ (scale • (live - old)) c)
    (second : ForcingJet J v univ univ (scale • (newFrozen - frozen)) b)
    (paid : ForcingJet J v univ univ
      (scale • (fun z => A z • old z - frozen z)) h) :
    ForcingJet J v univ univ (scale • (fun z => A z • live z - newFrozen z))
      (h + ((2:ℝ)^J * P * c + b)) := by
  have t := ForcingJet.product isOpen_univ (subset_univ _) weight first
  have e := ForcingJet.sub isOpen_univ (subset_univ _) t second
  have both := ForcingJet.add isOpen_univ (subset_univ _) paid e
  have eq :
      scale • (fun z => A z • live z - newFrozen z) =
      scale • (fun z => A z • old z - frozen z) +
        ((fun z => A z • (scale • (live - old)) z) - scale • (newFrozen - frozen)) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [smul_comm (A z) scale,smul_comm (A z) scale]
    abel
  rw [eq]
  exact both

#print axioms angular_freezing_transport

/-- For a moving angular law sampled separately at each centre, every
rule of the purchased precision has the same normalized freezing bound.
Only the integrated tensor must be even, not the sampled summands. -/
theorem actual_angular_freezing (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W) (supp : HasCompactSupport W)
    (c : ℝ) (hc : 0 < c) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (P J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) (enough : J+q ≤ P)
    (M : ℝ) (hM : 0 ≤ M) (radius : ℝ) (nr : 0 ≤ radius) :
    let m := J+(J+q+1)+n+2
    ∃ fee ≥ (0:ℝ), ∀ (F : Wide → B), ContDiff ℝ ∞ F →
      (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y,
        ∀ k ≤ max (P+1+J) m, ‖iteratedFDeriv ℝ k F ((p,z),y)‖ ≤ M * Real.exp (-c*‖y‖^2)) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*h^par.β →
      let key := fun θ => a + ρ • angularVector coords θ
      (∀ z ∈ tsupport χ, ∀ y : X,
        angularIntegral μ key F (z,-y) = angularIntegral μ key F (z,y)) →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ)*h^par.β →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ, ∀ R : ∀ i : ↥S,
        PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
      let sampled := angularSiteSample S r d R key χ F
      let frozen := angularSiteSample S r d R key (fun z => W z * χ z) F
      ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • (fun z => W z • sampled z - frozen z)) fee := by
  intro m
  let K := tsupport χ
  let N := J+q+1
  obtain ⟨D₀,hD,angular⟩ := actual_angular_error (B:=B) μ coords cc a cap K compact c hc P J
  obtain ⟨C,hC,principal⟩ := normalized_even_packet par J q high
  obtain ⟨U,hu⟩ := compact.exists_bound_of_continuousOn sc.continuous.continuousOn
  let T := max 1 U
  have ht : 0 ≤ T := zero_le_one.trans (le_max_left ..)
  have cut (z : X) (hz : z ∈ K) : |χ z| ≤ T := by
    rw [← Real.norm_eq_abs]
    exact (hu z hz).trans (le_max_right ..)
  obtain ⟨Q,price⟩ := growingPrimary_cutoff_price W supp sw m
  have weight : ForcingJet m ⟨1,one_pos⟩ univ univ W Q := by
    simpa only [one_smul] using price 1 (by simp) univ
  have maxW (z : X) : |W z| ≤ (Q:ℝ) := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      weight.budget.2.2 0 (Nat.zero_le _) z (mem_univ _)
  obtain ⟨b,hb,billing⟩ := exists_center_cutoff_product_price (B:=B) χ compact sc m
  let g := fun y : X => b * (M * Real.exp (-c*‖y‖^2))
  have hg : Integrable g := ((integrable_floor_gaussian n hc).const_mul M).const_mul b
  have moment : Integrable (fun y => g y * ‖y‖^2) := by
    simpa only [g,mul_assoc] using ((floor_gaussian_second_moment n hc).const_mul M).const_mul b
  let paid := (2:ℝ)^J * (Q:ℝ) * normalizedPacketPrice n N C g +
    normalizedPacketPrice n N C (fun y => (2:ℝ)^m * (Q:ℝ) * g y)
  let fee := paid + ((2:ℝ)^J * (Q:ℝ) * (T * D₀ * M * radius^(P+1)) + ((Q:ℝ)*T) * D₀ * M * radius^(P+1))
  refine ⟨max 0 fee,le_max_left _ _,?_⟩
  intro F sf raw h hp small ρ hr shrink key parity r d v spacing fd fv S L R sampled frozen
  have ck : Continuous key :=
    continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  have nodes (θ : Θ) : key θ ∈ contractedAngularBody coords a cap :=
    ⟨(ρ,θ),⟨hr,mem_univ θ⟩,rfl⟩
  let G := angularIntegral μ key F
  let H := fun p : X × X => χ p.1 • G p
  have sg : ContDiff ℝ ∞ G := angularIntegral_smooth μ key ck F sf
  have sh : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul sg
  have off : ∀ z ∉ K, ∀ y, H (z,y) = 0 := by
    intro z hz y
    exact (congrArg (fun s : ℝ => s • G (z,y)) (image_eq_zero_of_notMem_tsupport hz)).trans
      (zero_smul _ _)
  have even : ∀ z y, H (z,-y) = H (z,y) := by
    intro z y
    by_cases hz : z ∈ K
    · exact congrArg (fun Y₀ => χ z • Y₀) (parity z hz y)
    · rw [off _ hz, off _ hz]
  have envelope : ∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y := by
    apply billing G sg (fun y => M*Real.exp (-c*‖y‖^2))
      (fun y => mul_nonneg hM (Real.exp_pos _).le)
    intro z hz y k hk
    have est := angularIntegral_jet_price μ key ck F sf (z,y) k
      (ae_of_all _ fun θ => raw _ (nodes θ) z hz y k (hk.trans (le_max_right ..)))
    simpa only [G,probReal_univ,mul_one] using est
  have principalPaid := principal g hg moment Q h hp small r d v spacing fd fv
    K compact B H sh off even envelope W sw weight.budget.2
  have limits : (r:ℝ) ≤ d ∧ (d:ℝ) ≤ v ∧ (v:ℝ) ≤ 1 := by
    rw [spacing,fd,fv]
    have p := (freezing_mesh_reserve par J q high hp small).2
    exact ⟨p.1,p.2.1,p.2.2.1⟩
  have cutGrade : ForcingJet J v univ univ W Q := by
    have jm : J ≤ m := by unfold m; omega
    simpa only [div_one,max_eq_left limits.2.2,one_pow,one_mul] using
      weight.change_width (v:=v) jm Subset.rfl Subset.rfl
  have gap := angular F sf M hM (fun p hp z hz y k hk =>
    raw p hp z hz y k (hk.trans (le_max_left ..))) r d limits.1
    (limits.2.1.trans limits.2.2) S (fun i hi =>
      (mem_physicalLatticeSites K compact r i).mp hi) L R ρ hr
  have first := angular_defect_with_radius par high enough radius nr hp small hr.1 shrink d v fd fv
    (mul_nonneg (mul_nonneg ht hD) hM) (gap χ T ht cut)
  let mask := fun z => W z * χ z
  have second := angular_defect_with_radius par high enough radius nr hp small hr.1 shrink d v fd fv
    (mul_nonneg (mul_nonneg (mul_nonneg Q.2 ht) hD) hM)
    (gap mask _ (mul_nonneg Q.2 ht) (fun z hz => by
      rw [show |mask z| = |W z| * |χ z| from abs_mul _ _]
      exact mul_le_mul (maxW z) (cut z hz) (abs_nonneg _) Q.2))
  have identity : packetLattice S r d (centreWeighted W H) = angularSiteMean μ key mask F S r d := by
    funext x
    simp only [packetLattice,centreWeighted,H,G,angularSiteMean,mask,smul_smul]
  change ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • (fun z => W z •
    packetLattice S r d H z - packetLattice S r d (centreWeighted W H) z)) paid at principalPaid
  rw [identity] at principalPaid
  exact (angular_freezing_transport W (angularSiteMean μ key χ F S r d)
    sampled (angularSiteMean μ key mask F S r d) frozen _ cutGrade first second
    principalPaid).increase (le_max_right 0 fee)

#print axioms actual_angular_freezing

open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The angular test on the paid iteration needs no extra degree.
The derivative order is the one used for the angular Taylor remainder. -/
theorem paid_angular_freezing (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W) (supp : HasCompactSupport W)
    (c : ℝ) (hc : 0 < c) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (P J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1))
    {trunc material : ℕ} (positive : 0 < trunc)
    (materialRows : registeredIntegralDepth n q J trunc + 1 ≤ material)
    (angularDegree : registeredIterateDegree par material 0 ≤ P)
    (M : ℝ) (hM : 0 ≤ M) (radius : ℝ) (nr : 0 ≤ radius) :
    ∃ fee ≥ (0:ℝ), ∀ (F : Wide → B), ContDiff ℝ ∞ F →
      (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y,
        ∀ k ≤ P+1+J, ‖iteratedFDeriv ℝ k F ((p,z),y)‖ ≤ M * Real.exp (-c*‖y‖^2)) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*h^par.β →
      let key := fun θ => a + ρ • angularVector coords θ
      (∀ z ∈ tsupport χ, ∀ y : X,
        angularIntegral μ key F (z,-y) = angularIntegral μ key F (z,y)) →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ)*h^par.β →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ, ∀ R : ∀ i : ↥S,
        PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
      let sampled := angularSiteSample S r d R key χ F
      let frozen := angularSiteSample S r d R key (fun z => W z * χ z) F
      ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • (fun z => W z • sampled z - frozen z)) fee := by
  obtain ⟨depth,enough⟩ := registered_freezing_orders par positive materialRows angularDegree
  have selected := registered_iterate_degree_dominates par angularDegree
  obtain ⟨fee,nn,applyPrice⟩ :=
    actual_angular_freezing (B:=B) μ coords cc a cap χ sc compact W sw supp c hc par
      P J q high enough M hM radius nr
  refine ⟨fee,nn,?_⟩
  intro F sf raw
  exact applyPrice F sf (fun p hp z hz y k hk =>
    raw p hp z hz y k (hk.trans (max_le le_rfl (by omega))))

#print axioms paid_angular_freezing

#print axioms physical_defect_sum
#print axioms actual_angular_error
end CriticalEmbedding.Feedback
