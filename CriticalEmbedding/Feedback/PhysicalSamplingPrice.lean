import CriticalEmbedding.Feedback.FineScaleEntry
import CriticalEmbedding.Feedback.AngularFreezing

/-!
Uniform sampling before fixing the physical amplitude. At a fixed
angular parameter the centre derivatives are charged at the field scale.
At a fixed centre only the directional angular derivatives are charged.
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

/-- Integrate only the observed derivative slots. No derivatives with
respect to the angular variable are needed in this estimate. -/
theorem angular_slice_price (μ : Measure Θ) [IsProbabilityMeasure μ] (key : Θ → Ang)
    (ck : Continuous key) (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (w : ℝ) (z y : X) (k : ℕ) (C : ℝ)
    (paid : ∀ θ, ‖iteratedFDeriv ℝ k
      (fun p : X × X => F ((key θ, w • p.1),p.2)) (z,y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun p : X × X => angularIntegral μ key F (w • p.1,p.2)) (z,y)‖ ≤ C := by
  let U := fun t : Ang × (X × X) => F ((t.1,w • t.2.1),t.2.2)
  have smooth : ContDiff ℝ ∞ U := sf.comp
    ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).const_smul w)).prodMk
      (contDiff_snd.comp contDiff_snd))
  let table : NativeMeanObservation Θ (X × X) B k :=
    { domain := univ
      openDomain := isOpen_univ
      window := ∅
      compact := isCompact_empty
      inside := empty_subset _
      field := fun θ p => U (key θ,p)
      regular := fun θ => (smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint := fun j _ => ((spatial_slice_jet_continuous U smooth j).comp
        ((ck.comp continuous_snd).prodMk continuous_fst)).continuousOn }
  change ‖iteratedFDeriv ℝ k (table.mean μ) (z,y)‖ ≤ C
  rw [table.mean_jet μ k (Nat.le_succ k) (mem_univ _)]
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ)
      (f:=fun θ => table.jet k (z,y) θ)
      (ae_of_all _ paid))

theorem weighted_angular_envelope (μ : Measure Θ) [IsProbabilityMeasure μ]
    (key : Θ → Ang) (ck : Continuous key) (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (w : Pos) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) {J : ℕ} {P : ℝ}
    (window : WeightedJetBound J w univ χ P) (g : X → ℝ) (nn : ∀ y, 0 ≤ g y)
    (paid : ∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ J,
       ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) (z,y)‖ ≤ g y) :
    let H := fun p : X × X => χ p.1 • angularIntegral μ key F p
    ∀ z y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k
      (fun p : X × X => H ((w:ℝ) • p.1,p.2)) (z,y)‖ ≤ (2:ℝ)^J * P * g y := by
  intro H z y k hk
  by_cases member : (w:ℝ) • z ∈ tsupport χ
  · let proj := fun p : X × X => ((w:ℝ) • p.1,p.2)
    let G := fun p : X × X => angularIntegral μ key F (proj p)
    let O := ({(z,y)} : Set (X × X))
    have lhs : JetBudget J ⟨1,one_pos⟩ univ O
        (fun p : X × X => χ ((w:ℝ) • p.1)) P := by
      have full := centreWeight_lift _ (sc.comp (contDiff_id.const_smul (w:ℝ)))
        (weightedJetBound_dilate w χ window)
      exact ⟨full.1,full.2.1,fun i hi p _ => full.2.2 i hi p (mem_univ _)⟩
    have rhs : JetBudget J ⟨1,one_pos⟩ univ O G (g y) := by
      have reg : ContDiff ℝ ∞ G := (angularIntegral_smooth μ key ck F sf).comp
        ((contDiff_fst.const_smul _).prodMk contDiff_snd)
      refine ⟨reg.contDiffOn.of_le (by simp),nn y,?_⟩
      intro i hi p hp
      rw [Set.mem_singleton_iff.mp hp,one_pow,one_mul]
      exact angular_slice_price μ key ck F sf w z y i (g y) (fun θ => paid θ z member y i hi)
    have bound := (JetBudget.smul isOpen_univ (subset_univ _) lhs rhs).2.2 k hk (z,y) rfl
    rw [one_pow,one_mul] at bound
    exact bound
  · have zero : (fun p : X × X => H ((w:ℝ) • p.1,p.2)) =ᶠ[𝓝 (z,y)] (fun _ : X × X => (0:B)) := by
      have smooth : Continuous (fun p : X × X => (w:ℝ) • p.1) := by fun_prop
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp member).comp_tendsto
        (smooth.tendsto (z,y))] with p hp
      change χ ((w:ℝ) • p.1) = 0 at hp
      simp only [H,hp,zero_smul,Pi.zero_apply]
    rw [(zero.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) window.1) (nn y)

#print axioms angular_slice_price
#print axioms weighted_angular_envelope

theorem restore_observer_width
    {w : Pos} {J : ℕ} (v : Pos) (narrow : (v:ℝ) ≤ w) (W : X → ℝ)
    (sw : ContDiff ℝ ∞ W) {P : ℝ} (bound : WeightedJetBound J w univ W P) :
    ForcingJet J v univ univ W P := by
  refine ⟨sw.contDiffOn,sw.contDiffOn.of_le (by simp),bound.1,?_⟩
  intro k hk x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le narrow k) (norm_nonneg _)).trans
    (bound.2 k hk x hx)

theorem restore_angular_charge {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {d v : Pos} (j : ℕ) (unit : (d:ℝ) ≤ 1)
    {fee : ℝ} {F : X → Y}
    (paid : ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • F) fee) :
    ForcingJet J v univ univ ((d:ℝ)^j • F) ((d:ℝ)^2 * fee) := by
  have pos := d.property
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _)
    ((d:ℝ)^j * (d:ℝ)^2) paid
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ pos.ne'),mul_one,
    abs_of_pos (by positivity : 0 < (d:ℝ)^j*(d:ℝ)^2)] at scaled
  apply scaled.increase
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) paid.budget.2.1)
    (pow_le_one₀ pos.le unit)

#print axioms restore_angular_charge

/-- A single entry for the measured sum with moving owner window. The
bounds are on the centre derivatives in the slow coordinates and on
angular derivatives at each fixed centre, separately. -/
theorem uniform_sampled_freezing (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (c : ℝ) (hc : 0 < c) (par : PhysicalFeedbackParameters n stage)
    (P J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) (enough : J+q ≤ P)
    (M U T radius : ℝ) (hM : 0 ≤ M) (hu : 0 ≤ U) (ht : 0 ≤ T) (nr : 0 ≤ radius) :
    let e := blockExponent stage
    let m := J+(J+q+1)+n+2
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      ∀ (r d v w : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
        (d:ℝ) = Real.sqrt (h^(e+2*par.β)) →
        (v:ℝ) = Real.sqrt (h^e) → (w:ℝ) = 33*h^(e/2-e/640)/128 →
      ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*h^par.β →
      let key := fun θ => a+ρ • angularVector coords θ
      ∀ (χ W : X → ℝ), ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
        WeightedJetBound m w univ χ T → ContDiff ℝ ∞ W → WeightedJetBound m w univ W U →
      ∀ (F : Wide → B), ContDiff ℝ ∞ F →
        (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ J,
          ‖iteratedFDeriv ℝ (P+1) (fun u => angularSiteJet F k ((u,z),y)) p‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
        (∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) (z,y)‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
      ∀ j : ℕ, (j = 0 → ∀ z ∈ tsupport χ, ∀ y : X,
        angularIntegral μ key F (z,-y) = angularIntegral μ key F (z,y)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ, ∀ R : ∀ i : ↥S,
        PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
      let live := angularSiteSample S r d R key χ F
      let frozen := angularSiteSample S r d R key (fun z => W z * χ z) F
      ForcingJet J v univ univ ((d:ℝ)^j • (fun z => W z • live z - frozen z))
        (2 * h^(e/640)) := by
  intro e m
  let b := (2:ℝ)^m * T
  let g := fun y : X => M * Real.exp (-c * ‖y‖^2)
  let g' := fun y : X => b * g y
  have hg : Integrable g' := ((integrable_floor_gaussian n hc).const_mul M).const_mul b
  have firstMoment : Integrable (fun y => g' y * ‖y‖) := by
    simpa only [g',g,mul_assoc] using ((floor_gaussian_first_moment n hc).const_mul M).const_mul b
  have secondMoment : Integrable (fun y => g' y * ‖y‖^2) := by
    simpa only [g',g,mul_assoc] using ((floor_gaussian_second_moment n hc).const_mul M).const_mul b
  obtain ⟨control,price⟩ := prepaid_freezing_entry par J q high U g' hg firstMoment secondMoment
  obtain ⟨D₀,hD,angular⟩ := uniform_angular_error (n:=n) (B:=B) μ coords cc a cap c hc P J
  let bias := T * D₀ * M * radius^(P+1)
  let shifted := (U*T) * D₀ * M * radius^(P+1)
  let total := (2:ℝ)^J * U * bias + shifted
  have nn : 0 ≤ total := by unfold total bias shifted; positivity
  obtain ⟨gate,charge⟩ := fine_scale_entry stage total
  refine ⟨⟨min (control:ℝ) (gate:ℝ),lt_min control.property gate.property⟩,?_⟩
  intro h hp entered r d v w spacing fd fv fw ρ hr shrink key χ W sc compact wc sw ww F sf
    angularRows centreRows j parity S L R live frozen
  obtain ⟨small,_,ws,vw,_,pay⟩ := charge h hp (entered.trans (min_le_right ..))
  have fit : (v:ℝ) ≤ w := by rw [fv,fw]; exact vw
  have wd : (d:ℝ) ≤ v := by
    rw [fd,fv]
    exact (freezing_mesh_reserve par J q high hp small).2.2.1
  have unit : (d:ℝ) ≤ 1 := wd.trans (fit.trans (fw.trans_le ws))
  have fine : (r:ℝ) ≤ d := by
    rw [spacing]
    exact mul_le_of_le_one_right d.property.le (Real.rpow_le_one hp.le small par.beta_pos.le)
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  let G := angularIntegral μ key F
  let H := fun p : X × X => χ p.1 • G p
  have sh : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul (angularIntegral_smooth μ key ck F sf)
  have off (z : X) (hz : z ∉ tsupport χ) (y : X) : H (z,y) = 0 := by
    simp only [H,image_eq_zero_of_notMem_tsupport hz,zero_smul]
  have even (zeroth : j = 0) (z y : X) : H (z,-y) = H (z,y) := by
    by_cases hz : z ∈ tsupport χ
    · exact congrArg (fun Y₀ => χ z • Y₀) (parity zeroth z hz y)
    · rw [off z hz,off z hz]
  have bound := weighted_angular_envelope μ key ck F sf w χ sc wc g
    (fun y => mul_nonneg hM (Real.exp_pos _).le) centreRows
  have paid := (price h hp (entered.trans (min_le_left ..))).2.2 r d v w spacing fd fv fw
    (tsupport χ) compact B H sh off bound W sw ww j even
  let mask := fun z => W z * χ z
  have conversion : packetLattice S r d (centreWeighted W H) = angularSiteMean μ key mask F S r d := by
    funext x
    simp only [packetLattice,centreWeighted,H,G,angularSiteMean,mask,smul_smul]
  change ForcingJet J v univ univ ((d:ℝ)^j • (fun z => W z •
    packetLattice S r d H z - packetLattice S r d (centreWeighted W H) z)) (h^(e/640)) at paid
  rw [conversion] at paid
  have cut (z : X) : |χ z| ≤ T := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      wc.2 0 (Nat.zero_le _) z (mem_univ _)
  have mag (z : X) : |W z| ≤ U := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      ww.2 0 (Nat.zero_le _) z (mem_univ _)
  have gap := angular (tsupport χ) F sf M hM angularRows r d fine unit S
    (fun i hi => (mem_physicalLatticeSites _ compact r i).mp hi) L R ρ hr
  have first := angular_defect_with_radius par high enough radius nr hp small hr.1 shrink d v fd fv
    (mul_nonneg (mul_nonneg ht hD) hM) (gap χ T ht (fun z _ => cut z))
  have second := angular_defect_with_radius par high enough radius nr hp small hr.1 shrink d v fd fv
    (mul_nonneg (mul_nonneg (mul_nonneg hu ht) hD) hM)
    (gap mask _ (mul_nonneg hu ht) (fun z _ => by
      rw [show |mask z| = |W z| * |χ z| from abs_mul _ _]
      exact mul_le_mul (mag z) (cut z) (abs_nonneg _) hu))
  have test : ForcingJet J v univ univ W U :=
    restore_observer_width v fit W sw
      ⟨hu,fun k hk z hz => ww.2 k (by unfold m; omega) z hz⟩
  have result := angular_freezing_transport W (angularSiteMean μ key χ F S r d) live
    (angularSiteMean μ key mask F S r d) frozen ((d:ℝ)^j) test
    (restore_angular_charge j unit first) (restore_angular_charge j unit second) paid
  have last : ((d:ℝ)/w)^2 * total ≤ h^(e/640) := by
    rw [fw]
    exact pay _ d.property.le (wd.trans_eq fv)
  have bill : (d:ℝ)^2 * total ≤ h^(e/640) := by
    apply le_trans _ last
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le
      ((le_div_iff₀ w.property).mpr (mul_le_of_le_one_right d.property.le (fw.trans_le ws))) 2) nn
  apply result.increase
  change h^(e/640) + ((2:ℝ)^J * U * ((d:ℝ)^2 * bias) + (d:ℝ)^2 * shifted) ≤ _
  rw [show (2:ℝ)^J * U * ((d:ℝ)^2 * bias) + (d:ℝ)^2 * shifted = (d:ℝ)^2 * total by unfold total; ring]
  exact (add_le_add le_rfl bill).trans_eq (two_mul _).symm

#print axioms uniform_sampled_freezing

end CriticalEmbedding.Feedback
