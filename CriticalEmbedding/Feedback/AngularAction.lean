import CriticalEmbedding.Feedback.SmoothPhysicalGain
import CriticalEmbedding.Feedback.PhysicalSamplingPrice

/-! The measured finite rule is kept at each integer centre. The centre
dependence of the rule is arbitrary, even at adjacent integer sites. -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff BigOperators Topology Classical
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Installation
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ} {σ B Θ : Type*} [Fintype σ] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [CompleteSpace B] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X
local notation "Pos" => {s : ℝ // 0 < s}

section Nodes
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {slots : ℕ}

def nodalProfile (S : Finset (Fin n → ℤ)) (r : ℝ)
    (R : ∀ _ : ↥S, PositiveMomentRule μ φ slots) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (i : Ix) (y : X) : B :=
  if hi : i ∈ S then
    let z := physicalLatticeSite r i
    let rule := R ⟨i,hi⟩
    χ z • ∑ l, rule.weight l • F ((key (rule.node l),z),y)
  else 0

theorem nodalProfile_smooth (S : Finset (Fin n → ℤ)) (r : ℝ)
    (R : ∀ _ : ↥S, PositiveMomentRule μ φ slots) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (i : Ix) (hi : i ∈ S) :
    ContDiff ℝ ∞ (nodalProfile S r R key χ F i) := by
  unfold nodalProfile
  simp only [dif_pos hi]
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro j _
  exact (sf.comp (contDiff_const.prodMk contDiff_id)).const_smul _

theorem nodalProfile_price (S : Finset (Fin n → ℤ)) (r : ℝ)
    (R : ∀ _ : ↥S, PositiveMomentRule μ φ slots) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (i : Ix) (hi : i ∈ S) (y : X) (k : ℕ)
    {T C : ℝ} (weight : |χ (physicalLatticeSite r i)| ≤ T) (nn : 0 ≤ C)
    (bound : ∀ θ, ‖angularSiteJet F k ((key θ,physicalLatticeSite r i),y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (nodalProfile S r R key χ F i) y‖ ≤ T*C := by
  let rule := R ⟨i,hi⟩
  let z := physicalLatticeSite r i
  let f := fun (l : Fin slots) (v : X) => F ((key (rule.node l),z),v)
  have reg (l : Fin slots) : ContDiff ℝ ∞ (f l) :=
    sf.comp (contDiff_const.prodMk contDiff_id)
  have whole : ContDiff ℝ ∞ (fun v => ∑ l, rule.weight l • f l v) :=
    ContDiff.sum (fun l _ => (reg l).const_smul _)
  have localEq : nodalProfile S r R key χ F i =
      fun v => χ z • ∑ l, rule.weight l • f l v := by
    funext v
    simp only [nodalProfile,dif_pos hi,z,rule,f]
  rw [localEq,iteratedFDeriv_const_smul_apply' (whole.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right weight nn)
  have term (l : Fin slots) (_ : l ∈ (Finset.univ : Finset (Fin slots))) :
      ContDiffAt ℝ k (fun v => rule.weight l • f l v) y := ((reg l).contDiffAt.of_le (by simp)).const_smul _
  rw [iteratedFDeriv_fun_sum_apply term]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ l, rule.weight l*C := by
      apply Finset.sum_le_sum
      intro l _
      rw [iteratedFDeriv_const_smul_apply' ((reg l).contDiffAt.of_le (by simp)),
        norm_smul,Real.norm_eq_abs,abs_of_pos (rule.positive l)]
      exact mul_le_mul_of_nonneg_left (bound (rule.node l)) (rule.positive l).le
    _ = C := by rw [←Finset.sum_mul,rule.total,one_mul]

theorem responseSignal_sample (W u : X → ℝ) (S : Finset Ix) (r d : ℝ)
    (R : ∀ _ : ↥S, PositiveMomentRule μ φ slots) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) :
    let A := fun z => u z * χ z
    responseSignal W r d S (nodalProfile S r R key χ F)
      (fun i => u (physicalLatticeSite r i.val)) =
    fun x => W x • angularSiteSample S r d R key A F x -
      angularSiteSample S r d R key (fun z => W z * A z) F x := by
  intro A
  funext x
  simp only [responseSignal,angularSiteSample,Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [physicalColumn,nodalProfile,dif_pos i.property,A,sub_smul,smul_sub,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  module

end Nodes

#print axioms nodalProfile_smooth
#print axioms nodalProfile_price
#print axioms responseSignal_sample

theorem angle_observer_price {J P : ℕ} (order : J ≤ P+1)
    (d v : Pos) (thin : (d:ℝ) ≤ v) {ρ radius : ℝ}
    (hp : 0 ≤ ρ) (small : ρ ≤ radius * ((d:ℝ)/v))
    {fee : ℝ} (nn : 0 ≤ fee) {F : X → B}
    (paid : ForcingJet J d univ univ F (fee * ρ^(P+1))) :
    ForcingJet J v univ univ F (fee * radius^(P+1)) := by
  have dp : 0 < (d:ℝ) := d.property
  have vp : 0 < (v:ℝ) := v.property
  have le : 1 ≤ (v:ℝ)/d := (one_le_div dp).mpr thin
  have factor : (v:ℝ)/d * ρ ≤ radius := by
    refine (mul_le_mul_of_nonneg_left small (zero_le_one.trans le)).trans_eq ?_
    field_simp
  have switched := paid.change_width (v:=v) (le_refl J) Subset.rfl Subset.rfl
  apply switched.increase
  rw [max_eq_right le,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ nn
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ le order) (pow_nonneg hp _)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans le) hp) factor _

#print axioms angle_observer_price

/-- The arbitrary positive angular choices at each node have one and
the same action price, linear in the input gain. Only the integral is
treated as a smooth field of centres. -/
theorem sampled_signal_price (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (c : ℝ) (hc : 0 < c) (P N : ℕ) (order : N ≤ P+1)
    (M T U radius : ℝ) (hM : 0 ≤ M) (ht : 0 ≤ T) (hu : 0 ≤ U) (hr : 0 ≤ radius)
    (g : X → ℝ) (hg : Integrable g) :
    ∃ price ≥ (0:ℝ),
    ∀ (χ W : X → ℝ), ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
      (∀ z ∈ tsupport χ, |χ z| ≤ T) →
    ∀ (F : Wide → B), ContDiff ℝ ∞ F →
      (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ N,
        ‖iteratedFDeriv ℝ (P+1) (fun b => angularSiteJet F k ((b,z),y)) p‖ ≤
          M * Real.exp (-c*‖y‖^2)) →
    ∀ (r d v : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ v → (v:ℝ) ≤ 1 → (r:ℝ)/d ≤ (d:ℝ)/v →
    ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*((d:ℝ)/v) →
    let key := fun θ => a+ρ • angularVector coords θ
    let H := fun p : X × X => χ p.1 • angularIntegral μ key F p
    (∀ z y, ∀ k ≤ N, ‖iteratedFDeriv ℝ k
      (fun p : X × X => H ((v:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
    ForcingJet N v univ univ W U →
    let S := physicalLatticeSites (tsupport χ) compact r
    ∀ L : ℕ, ∀ R : ∀ _i : ↥S,
      PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
    SmoothSignalBound N W r d v S (nodalProfile S r R key χ F) price := by
  obtain ⟨D₀,hD,angular⟩ := uniform_angular_error (n:=n) (B:=B) μ coords cc a cap c hc P N
  obtain ⟨fee,nf,pay⟩ := smooth_signal_price (V:=B) N g hg hu
  let unit := D₀ * M * radius^(P+1)
  let total := fee + ((2:ℝ)^N*U*(T*unit) + U*T*unit)
  have nu : 0 ≤ unit := by unfold unit; positivity
  have nt : 0 ≤ total := by unfold total; positivity
  refine ⟨total,nt,?_⟩
  intro χ W sc compact cut F sm raw r d v rd dv vs ratio ρ hρ test key H bound weight S count R
    j need u amount input
  have nn := input.budget.2.1
  have le : j ≤ N := by omega
  have size (z : X) : |W z| ≤ U := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      weight.budget.2.2 0 (Nat.zero_le _) z (mem_univ _)
  have height (z : X) : |u z| ≤ amount := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      input.budget.2.2 0 (Nat.zero_le _) z (mem_univ _)
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  have sh : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul (angularIntegral_smooth μ key ck F sm)
  have off (z : X) (hz : z ∉ tsupport χ) (y : X) : H (z,y) = 0 := by
    simp only [H,image_eq_zero_of_notMem_tsupport hz,zero_smul]
  have base := pay (tsupport χ) compact r d v rd dv ratio H sh off bound W weight j need u amount input
  rw [response_signal_eq_freezing] at base
  let A := fun z => u z * χ z
  let mask := fun z => W z * A z
  let old := angularSiteMean μ key A F S r d
  let frozen := angularSiteMean μ key mask F S r d
  have left : packetLattice S r d (centreWeighted u H) = old := by
    funext x
    simp only [old,A,angularSiteMean,packetLattice,centreWeighted,H,smul_smul]
  have right : packetLattice S r d (centreWeighted W (centreWeighted u H)) = frozen := by
    funext x
    simp only [frozen,mask,A,angularSiteMean,packetLattice,centreWeighted,H,smul_smul]
  unfold freezeDifference at base
  rw [left,right] at base
  have gap := angular (tsupport χ) F sm M hM raw r d rd (dv.trans vs) S
    (fun i hi => (mem_physicalLatticeSites _ compact r i).mp hi) count R ρ hρ
  have cost (b : X → ℝ) (K : ℝ) (nk : 0 ≤ K) (limit : ∀ z ∈ tsupport χ, |b z| ≤ K) :
      ForcingJet j v univ univ (angularSiteSample S r d R key b F - angularSiteMean μ key b F S r d)
        (K * unit) := by
    have e := angle_observer_price order d v dv hρ.1 test
      (mul_nonneg (mul_nonneg nk hD) hM) (gap b K nk limit)
    rw [show K*unit = K*D₀*M*radius^(P+1) by unfold unit; ring]
    exact shrink_forcing_jet le e
  have inner (z : X) (hz : z ∈ tsupport χ) : |A z| ≤ amount*T := by
    rw [show |A z| = |u z| * |χ z| from abs_mul _ _]
    exact mul_le_mul (height z) (cut z hz) (abs_nonneg _) nn
  have first := cost A _ (mul_nonneg nn ht) inner
  have second := cost mask (U * (amount*T)) (mul_nonneg hu (mul_nonneg nn ht))
    (fun z hz => by
      rw [show |mask z| = |W z| * |A z| from abs_mul _ _]
      exact mul_le_mul (size z) (inner z hz) (abs_nonneg _) hu)
  have finalPrice := angular_freezing_transport (c:=amount*T*unit) (b:=U*(amount*T)*unit) (h:=fee*amount) W old (angularSiteSample S r d R key A F)
    frozen (angularSiteSample S r d R key mask F) 1 (shrink_forcing_jet le weight)
    (by rw [one_smul]; exact first) (by rw [one_smul]; exact second)
    (by rw [one_smul]; exact base)
  rw [one_smul] at finalPrice
  rw [responseSignal_sample]
  apply finalPrice.increase
  have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le
  apply le_trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pow hu)
      (mul_nonneg (mul_nonneg nn ht) nu)) le_rfl))
  unfold total
  exact le_of_eq (by ring)

#print axioms sampled_signal_price

end CriticalEmbedding.Feedback
