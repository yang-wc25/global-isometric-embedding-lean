import CriticalEmbedding.Feedback.AngularAction

/-! A single choice of all finite angular gains on moving owner windows.
The derivative loss and the comparison exponent are selected before
the costs, mesh, and node rules. -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff BigOperators Topology Classical
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Installation Endpoint.GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ} {σ B Θ : Type*} [Fintype σ] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [CompleteSpace B] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X
local notation "Pos" => {s : ℝ // 0 < s}


theorem shrink_center_jet (H : X × X → B) (sm : ContDiff ℝ ∞ H) (v w : Pos)
    (fit : (v:ℝ) ≤ w) {N : ℕ} (g : X → ℝ)
    (paid : ∀ z y, ∀ k ≤ N, ‖iteratedFDeriv ℝ k
      (fun p : X × X => H ((w:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) :
    ∀ z y, ∀ k ≤ N, ‖iteratedFDeriv ℝ k
      (fun p : X × X => H ((v:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y := by
  let a : Pos := ⟨(v:ℝ)/w,div_pos v.property w.property⟩
  let G := fun p : X × X => H ((w:ℝ) • p.1,p.2)
  have smooth : ContDiff ℝ ∞ G := sm.comp ((contDiff_fst.const_smul _).prodMk contDiff_snd)
  have eq : (fun p : X × X => H ((v:ℝ) • p.1,p.2)) =
      fun p : X × X => G ((a:ℝ) • p.1,p.2) := by
    funext p
    simp only [G,smul_smul,a,mul_div_cancel₀ _ w.property.ne']
  intro z y k hk
  rw [eq]
  exact (narrow_centre_derivative G smooth z y k a ((div_le_one w.property).mpr fit)).trans
    (paid _ y _ hk)

theorem slow_offset_jet (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (w : Pos) (a : Ang) (z y : X) (k : ℕ) :
    ‖angularSiteJet F k ((a,z),y)‖ ≤
      ‖iteratedFDeriv ℝ k (fun p : X × X => F ((a,(w:ℝ) • p.1),p.2)) ((w:ℝ)⁻¹ • z,y)‖ := by
  let H := fun p : X × X => F ((a,(w:ℝ) • p.1),p.2)
  have sh : ContDiff ℝ ∞ H := sf.comp
    ((contDiff_const.prodMk (contDiff_fst.const_smul _)).prodMk contDiff_snd)
  have same : (fun t => H ((w:ℝ)⁻¹ • z,t)) = fun t => F ((a,z),t) := by
    funext t
    simp only [H,smul_smul,mul_inv_cancel₀ w.property.ne',one_smul]
  have bd := restrict_offset_derivative H sh ((w:ℝ)⁻¹ • z) y k
  rw [same] at bd
  exact bd

#print axioms shrink_center_jet
#print axioms slow_offset_jet

theorem signal_unscale {S : Finset Ix} (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    (r d v : Pos) (F : Ix → X → B) (sf : ∀ i ∈ S, ContDiff ℝ ∞ (F i))
    (u : ↥S → ℝ) (J : ℕ) (p : ℝ)
    (normalized : WeightedJetBound J v univ (fun z => ∑ i : ↥S, u i •
      (((d:ℝ)^2)⁻¹ • physicalColumn W r d i.val (F i.val)) z) p) :
    ForcingJet J v univ univ (responseSignal W r d S F u) ((d:ℝ)^2 * p) := by
  let A := fun z => ∑ i : ↥S, u i • (((d:ℝ)^2)⁻¹ • physicalColumn W r d i.val (F i.val)) z
  have reg : ContDiff ℝ ∞ A := by
    apply ContDiff.sum
    intro i _
    apply ContDiff.const_smul
    apply ContDiff.const_smul
    apply ContDiff.const_smul
    exact (sw.sub contDiff_const).smul ((sf i.val i.property).comp
      ((contDiff_id.sub contDiff_const).const_smul _))
  have jet : ForcingJet J v univ univ A p :=
    ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),normalized⟩
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^2) jet
  have eq : ((d:ℝ)^2) • A = responseSignal W r d S F u := by
    funext z
    simp only [A,Pi.smul_apply,responseSignal,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm _ (u i),smul_smul ((d:ℝ)^2),mul_inv_cancel₀ (sq_pos_of_pos d.property).ne',one_smul]
  rwa [eq,abs_of_pos (sq_pos_of_pos d.property)] at scaled

theorem sum_column_invoices {depth : ℕ} (rate d h t : ℝ)
    (dp : 0 < d) (hp : 0 < h) (small : h ≤ 1) (fit : d^2 ≤ h^t) :
    d^2 * ((∑ j ∈ Finset.range depth, rate^j * (2*h^t/d^2)) + h^(9/8:ℝ)) ≤
      ((∑ j ∈ Finset.range depth, rate^j)*2+1)*h^t := by
  rw [← Finset.sum_mul, mul_add, add_mul, one_mul]
  refine add_le_add (le_of_eq ?_) ((mul_le_of_le_one_right (sq_nonneg d)
    (Real.rpow_le_one hp.le small (by norm_num))).trans fit)
  field_simp

#print axioms signal_unscale
#print axioms sum_column_invoices

theorem sampled_physical_gain (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    ∃ depth : ℕ, 0 < depth ∧
    let N := registeredIntegralDepth n J J depth
    let K := N+J
    ∀ P : ℕ, K+q ≤ P →
    ∀ c : ℝ, 0 < c → ∀ M U T radius : ℝ, 0 ≤ M → 0 ≤ U → 0 ≤ T → 0 ≤ radius →
    ∀ fees : Fin (J+1) → ℝ, (∀ k, 0 ≤ fees k) →
    let e := blockExponent stage
    let m := K+(K+q+1)+n+2
    ∃ cost ≥ (0:ℝ), ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      ∀ (r d v w : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
        (d:ℝ) = Real.sqrt (h^(e+2*par.β)) →
        (v:ℝ) = Real.sqrt (h^e) → (w:ℝ) = 33*h^(e/2-e/640)/128 →
      ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*h^par.β →
      let key := fun θ => a+ρ • angularVector coords θ
      ∀ (χ W : X → ℝ), ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
        WeightedJetBound m w univ χ T → ContDiff ℝ ∞ W → WeightedJetBound m w univ W U →
      ∀ (F : Wide → B), ContDiff ℝ ∞ F →
        (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ K,
          ‖iteratedFDeriv ℝ (P+1) (fun u => angularSiteJet F k ((u,z),y)) p‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
        (∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) (z,y)‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
      (∀ z ∈ tsupport χ, ∀ y : X,
        angularIntegral μ key F (z,-y) = angularIntegral μ key F (z,y)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ slots : ℕ, ∀ rules : ∀ _i : ↥S,
        PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) slots,
      let profile := nodalProfile S r rules key χ F
      ∀ B₀ : ↥S → ℝ, (∀ i, 0 < B₀ i) →
      ∀ L : ∀ k : Fin (J+1), X → (X [×k.val]→L[ℝ] B) →L[ℝ] ℝ,
        (∀ k, ForcingJet N v univ univ (L k) (fees k)) →
        let x := fun i : ↥S => physicalLatticeSite (r:ℝ) i.val
        let R := physicalResponse W r d S profile x (fun i k => B₀ i • L k (x i))
        ∃ u : ↥S → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
          (∀ i, u i * B₀ i = B₀ i - ∑ j, u j * R i j) ∧
          ForcingJet J v univ univ (responseSignal W r d S profile u) (cost * h^(e/640)) := by
  obtain ⟨depth,dp,cutoff⟩ := physical_gain_depth (V:=B) par J
  refine ⟨depth,dp,?_⟩
  intro N K P enough c hc M U T radius hM hu ht nr fees nn e m
  let D₀ := ∑ k, fees k
  have nd : 0 ≤ D₀ := Finset.sum_nonneg fun k _ => nn k
  obtain ⟨s₀,rows⟩ := cutoff c hc U (T*M) D₀ hu (mul_nonneg ht hM) nd
  obtain ⟨s₁,gate⟩ := fine_scale_entry stage 1
  obtain ⟨s₂,first⟩ := uniform_sampled_freezing (B:=B) μ coords cc a cap c hc par
    P K q high enough M U T radius hM hu ht nr
  let g := fun y : X => M * Real.exp (-c*‖y‖^2)
  let g' := fun y : X => (2:ℝ)^m * T * g y
  have hg : Integrable g' :=
    ((integrable_floor_gaussian n hc).const_mul M).const_mul ((2:ℝ)^m*T)
  have le : N ≤ K := Nat.le_add_right N J
  obtain ⟨fee,nf,act⟩ := sampled_signal_price (B:=B) μ coords cc a cap c hc P N
    (by omega) M T U radius hM ht hu nr g' hg
  let rate := (2:ℝ)^N * D₀ * fee
  have nm : 0 ≤ rate := by unfold rate; positivity
  let cost := (∑ j ∈ Finset.range depth, rate^j)*2+1
  have nonneg : 0 ≤ cost :=
    add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg nm _) (by norm_num)) zero_le_one
  refine ⟨cost,nonneg,⟨min s₀.val (min s₁.val s₂.val),lt_min s₀.property
    (lt_min s₁.property s₂.property)⟩,?_⟩
  intro h hp entered r d v w spacing fd fv fw ρ hr shrink key χ W sc compact wc sw ww F sf
    angularRows centreRows parity S slots rules profile B₀ pos L readers x R
  have e₁ := entered.trans (min_le_right ..)
  obtain ⟨small,_,ws,vw,_,_⟩ := gate h hp (e₁.trans (min_le_left ..))
  have fit : (v:ℝ) ≤ w := by rw [fv,fw]; exact vw
  obtain ⟨id,dv,_⟩ := native_width_identities par hp small d v w fd fv fw
  have unit : (v:ℝ) ≤ 1 := fit.trans (fw.trans_le ws)
  have rd : (r:ℝ) ≤ d := by
    rw [spacing]
    exact mul_le_of_le_one_right d.property.le (Real.rpow_le_one hp.le small par.beta_pos.le)
  have ratio : h^par.β = (d:ℝ)/v := by
    rw [← inv_div,id, Real.rpow_neg hp.le, inv_inv]
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  let H := fun p : X × X => χ p.1 • angularIntegral μ key F p
  have sh : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul (angularIntegral_smooth μ key ck F sf)
  have bound := weighted_angular_envelope μ key ck F sf w χ sc wc g
    (fun y => mul_nonneg hM (Real.exp_pos _).le) centreRows
  have scaled := shrink_center_jet H sh v w fit (N:=m) g' bound
  have weight (z : X) : |χ z| ≤ T := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      wc.2 0 (Nat.zero_le _) z (mem_univ _)
  have repeated : SmoothSignalBound N W r d v S profile fee := by
    apply act χ W sc compact (fun z _ => weight z) F sf
      (fun b hb z hz y k hk => angularRows b hb z hz y k (hk.trans le)) r d v rd dv unit
      (by rw [spacing,mul_div_cancel_left₀ _ d.property.ne',ratio]) ρ hr (by rwa [← ratio])
      (fun z y k hk => scaled z y k (by unfold m; omega)) _ slots rules
    exact restore_observer_width v fit W sw
      ⟨hu,fun k hk z hz => ww.2 k (by unfold m; omega) z hz⟩
  have smoothSite : ∀ i ∈ S, ContDiff ℝ ∞ (profile i) :=
    nodalProfile_smooth S r rules key χ F sf
  have actual (i : Ix) (hi : i ∈ S) (y : X) (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k (profile i) y‖ ≤ T*M*Real.exp (-c*‖y‖^2) := by
    let z := physicalLatticeSite (r:ℝ) i
    have hz : z ∈ tsupport χ := (mem_physicalLatticeSites _ compact r i).mp hi
    rw [mul_assoc]
    apply nodalProfile_price S r rules key χ F sf i hi y k (weight z)
      (mul_nonneg hM (Real.exp_pos _).le)
    intro θ
    apply (slow_offset_jet F sf w (key θ) z y k).trans
    have hit : (w:ℝ) • ((w:ℝ)⁻¹ • z) ∈ tsupport χ := by
      rwa [smul_smul,mul_inv_cancel₀ w.property.ne',one_smul]
    exact centreRows θ _ hit y k (by unfold m K; omega)
  let initial := 2*h^(e/640)/(d:ℝ)^2
  have seed : ForcingJet K v univ univ (responseSignal W r d S profile 1)
      ((d:ℝ)^2 * initial) := by
    have paid := first h hp (e₁.trans (min_le_right ..)) r d v w spacing fd fv fw
      ρ hr shrink χ W sc compact wc sw ww F sf angularRows centreRows 0 (fun _ => parity) slots rules
    have eq := responseSignal_sample W (fun _ => 1) S r d rules key χ F
    simp only [one_mul] at eq
    rw [show (d:ℝ)^2 * initial = 2*h^(e/640) from mul_div_cancel₀ _ (sq_pos_of_pos d.property).ne']
    change ForcingJet K v univ univ (responseSignal W r d S profile (fun _ => 1)) _
    unfold profile
    rw [eq]
    simpa only [pow_zero,one_smul] using paid
  have charged := signed_prefix_price (J:=J) depth W sw r d v dv S profile smoothSite
    B₀ pos L fees fee initial nf readers repeated seed
  let bill := fun j : ℕ => rate^j * initial
  obtain ⟨u,range,solve,charge⟩ := rows h hp (entered.trans (min_le_left ..)) r d v w
    rd (dv.trans fit) fd fv fw W sw ⟨hu,fun i hi => ww.2 i (by unfold m K; omega)⟩
    S profile smoothSite actual B₀ x (fun i k => B₀ i • L k (x i)) pos
    (reader_price_at_center v L fees readers B₀ pos x) bill (fun k hk => charged k (by omega))
  refine ⟨u,range,solve,(signal_unscale W sw r d v profile smoothSite u J _ charge).increase ?_⟩
  apply sum_column_invoices rate _ _ _ d.property hp small
  rw [fd,Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hp small
    (by have he : 0 < e := blockExponent_pos _; linarith [par.beta_pos])

#print axioms sampled_physical_gain

end CriticalEmbedding.Feedback
