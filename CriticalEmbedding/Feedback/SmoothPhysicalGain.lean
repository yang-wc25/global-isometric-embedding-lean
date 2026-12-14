import CriticalEmbedding.Feedback.SmoothOrbit
import CriticalEmbedding.Feedback.FineScaleEntry

/-!
Price and solve the same signed gains before the fine grid is chosen.
The only differentiability estimates used here are those of the source,
its spatial weight, and the measured differential reader.
-/

noncomputable section
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Feedback
open Endpoint Endpoint.GaussianPrimary Convergence Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
universe uField
variable {n J stage : ℕ} {V : Type uField} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {s : ℝ // 0 < s}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000

theorem lower_weighted_jet {k : ℕ} {W : X → ℝ} {P : ℝ}
    (paid : WeightedJetBound J ⟨1,one_pos⟩ univ W P) (order : k ≤ J)
    (v : Pos) (small : (v:ℝ) ≤ 1) :
    WeightedJetBound k v univ W P := by
  refine ⟨paid.1,?_⟩
  intro i hi x hx
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le small)).trans
  simpa only [one_pow,one_mul] using paid.2 i (hi.trans order) x hx

theorem restrict_offset_derivative (H : X × X → V) (sm : ContDiff ℝ ∞ H)
    (x y : X) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun t => H (x,t)) y‖ ≤ ‖iteratedFDeriv ℝ k H (x,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ X X
  have bound : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp [L,Prod.norm_def]
  have eq (t : X) : (x,(0:X)) + L t = (x,t) := by simp [L]
  have result := material_affine_slice_bound H sm (x,0) L bound y k
  simpa only [eq] using result

theorem narrow_centre_derivative (H : X × X → V) (sm : ContDiff ℝ ∞ H)
    (x y : X) (k : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun p : X × X => H ((v:ℝ) • p.1,p.2)) (x,y)‖ ≤
      ‖iteratedFDeriv ℝ k H ((v:ℝ) • x,y)‖ := by
  let L := ((v:ℝ) • ContinuousLinearMap.fst ℝ X X).prod (ContinuousLinearMap.snd ℝ X X)
  have bound : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖((v:ℝ) • p.1,p.2)‖ ≤ 1 * ‖p‖
    rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos v.property,one_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) small).trans (norm_fst_le _)) (norm_snd_le p)
  have eq (p : X × X) : 0 + L p = ((v:ℝ) • p.1,p.2) := by rw [zero_add]; rfl
  have result := material_affine_slice_bound H sm 0 L bound (x,y) k
  simpa only [eq] using result

theorem reader_price_at_center {S : Finset Ix}
    (v : Pos) (L : ∀ k : Fin (J+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    {N : ℕ} (fees : Fin (J+1) → ℝ)
    (paid : ∀ k, ForcingJet N v univ univ (L k) (fees k))
    (B : ↥S → ℝ) (pos : ∀ i, 0 < B i) (x : ↥S → X) (i : ↥S) :
    (∑ k, ‖B i • L k (x i)‖) ≤ (∑ k, fees k) * B i := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have read := (paid k).budget.2.2 0 (Nat.zero_le _) (x i) (mem_univ _)
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at read
  rw [mul_comm]
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (pos i).le (paid k).budget.2.1)
  intro y
  rw [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (pos i),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((L k (x i)).le_opNorm y).trans (mul_le_mul_of_nonneg_right read (norm_nonneg _)))
    (pos i).le

#print axioms restrict_offset_derivative
#print axioms narrow_centre_derivative
#print axioms reader_price_at_center

/-- A joint choice of every signed gain, including the original
nonzero columns, with the complete observer price. No hypothesis on
iterated gains or the cost of a solution is an input. -/
theorem smooth_physical_gain [CompleteSpace V]
    (par : PhysicalFeedbackParameters n stage) (J q : ℕ)
    (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    ∃ depth : ℕ, 0 < depth ∧
    let N := registeredIntegralDepth n J J depth
    let m := (N+J) + (N+J+q+1) + n + 2
    ∀ c : ℝ, 0 < c → ∀ P M : ℝ, 0 ≤ P → 0 ≤ M →
      ∀ fees : Fin (J+1) → ℝ, (∀ k, 0 ≤ fees k) →
      ∃ amount ≥ (0:ℝ), ∃ cap : Pos,
      ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      ∀ r d v : Pos, (r:ℝ) = (d:ℝ) * h^par.β →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage+2*par.β)) →
        (v:ℝ) = Real.sqrt (h^blockExponent stage) →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (H : X × X → V), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, H (z,-y) = H (z,y)) →
        (∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ M * Real.exp (-c*‖y‖^2)) →
      ∀ W : X → ℝ, ContDiff ℝ ∞ W → WeightedJetBound m ⟨1,one_pos⟩ univ W P →
      ∀ (B : ↥S → ℝ), (∀ i, 0 < B i) →
      ∀ L : ∀ k : Fin (J+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ,
        (∀ k, ForcingJet N v univ univ (L k) (fees k)) →
        let x := fun i : ↥S => physicalLatticeSite (r:ℝ) i.val
        let F := fun (i : Ix) y => H (physicalLatticeSite (r:ℝ) i,y)
        let R := physicalResponse W r d S F x (fun i k => B i • L k (x i))
        let A := fun i : ↥S => ((d:ℝ)^2)⁻¹ • physicalColumn W r d i.val (F i.val)
        ∃ u : ↥S → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
          (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
          WeightedJetBound J v univ (fun z => ∑ i : ↥S, u i • A i z) amount := by
  obtain ⟨depth,dp,cut⟩ := physical_gain_depth (V:=V) par J
  refine ⟨depth,dp,?_⟩
  intro N m c hc P M np nm fees nn
  let D₀ := ∑ k, fees k
  have nd : 0 ≤ D₀ := Finset.sum_nonneg fun k _ => nn k
  obtain ⟨s₀,entries⟩ := cut c hc P M D₀ np nm nd
  obtain ⟨s₁,gate⟩ := fine_scale_entry stage 1
  let g := fun y : X => M * Real.exp (-c*‖y‖^2)
  have hg : Integrable g := (integrable_floor_gaussian n hc).const_mul M
  have second : Integrable (fun y => g y * ‖y‖^2) := by
    simpa only [g,mul_assoc] using (floor_gaussian_second_moment n hc).const_mul M
  obtain ⟨fee,nf,action⟩ := smooth_signal_price (V:=V) N g hg np
  let Q := N+J+q+1
  obtain ⟨C,_,start⟩ := normalized_even_packet.{uField} par (N+J) q high
  let first := max 0 ((2:ℝ)^(N+J) * P * normalizedPacketPrice n Q C g +
    normalizedPacketPrice n Q C (fun y => (2:ℝ)^m * P * g y))
  let rate := (2:ℝ)^N * D₀ * fee
  let bill := fun j : ℕ => rate^j * first
  let total := (∑ j ∈ Finset.range depth, bill j) + 1
  have nr : 0 ≤ rate := by unfold rate; positivity
  have nf₀ : 0 ≤ first := le_max_left ..
  have totalNN : 0 ≤ total := add_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg nr _) nf₀) zero_le_one
  refine ⟨total,totalNN,⟨min s₀.val s₁.val,lt_min s₀.property s₁.property⟩,?_⟩
  intro h hp entered r d v mesh fd fv K compact S H sm off parity source W sw price B pos
    L readers x F R A
  let e := blockExponent stage
  obtain ⟨small,wp,ws,cover,_,_⟩ := gate h hp (entered.trans (min_le_right ..))
  let w : Pos := ⟨33*h^(e/2-e/640)/128,wp⟩
  have scales := freezing_mesh_reserve par (N+J) q high hp small
  have rd : (r:ℝ) ≤ d := by rw [mesh,fd]; exact scales.2.1
  have dv : (d:ℝ) ≤ v := by rw [fd,fv]; exact scales.2.2.1
  have vs : (v:ℝ) ≤ 1 := fv.trans_le scales.2.2.2.1
  have fit : (v:ℝ) ≤ w := fv.trans_le cover
  have ratio : (r:ℝ)/d ≤ (d:ℝ)/v := by
    have id := (native_width_identities par hp small d v w fd fv rfl).1
    rw [mesh,mul_div_cancel_left₀ _ d.property.ne',← inv_div, id, Real.rpow_neg hp.le,inv_inv]
  have smoothSite (j : Ix) (_ : j ∈ S) : ContDiff ℝ ∞ (F j) :=
    sm.comp (contDiff_const.prodMk contDiff_id)
  have actual (j : Ix) (_ : j ∈ S) (y : X) (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k (F j) y‖ ≤ g y :=
    (restrict_offset_derivative H sm _ y k).trans (source _ y k (by unfold m; omega))
  have observed : ForcingJet N v univ univ W P :=
    ⟨sw.contDiffOn, sw.contDiffOn.of_le (by simp),
      lower_weighted_jet price (by unfold m; omega) v vs⟩
  have repeated := action K compact r d v rd dv ratio H sm off
    (fun z y k hk => (narrow_centre_derivative H sm z y k v vs).trans
      (source _ _ k (by unfold m; omega))) W observed
  have seed : ForcingJet (N+J) v univ univ (responseSignal W r d S F 1) ((d:ℝ)^2 * first) := by
    have base := (start g hg second P h hp small r d v mesh fd fv K compact V H sm off parity
      source W sw price).increase (le_max_right 0 _)
    have raw := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^2) base
    rw [smul_smul,mul_inv_cancel₀ (sq_pos_of_pos d.property).ne',one_smul,
      abs_of_pos (sq_pos_of_pos d.property)] at raw
    have eq : responseSignal W r d S F 1 = freezeDifference S r d W H := by
      have identity := response_signal_eq_freezing W (fun _ => 1) r d S H
      have one : centreWeighted (fun _ => 1) H = H := by
        funext p
        exact one_smul _ _
      rw [one] at identity
      exact identity
    rw [eq]
    exact raw
  have pricedTerms := signed_prefix_price (J:=J) depth W sw r d v dv S F smoothSite B pos L
    fees fee first nf readers repeated seed
  have rowPrice := reader_price_at_center v L fees readers B pos x
  obtain ⟨u,range,solve,charge⟩ := entries h hp (entered.trans (min_le_left ..)) r d v w
    rd (dv.trans fit) fd fv rfl W sw (lower_weighted_jet price (by unfold m; omega) w ws)
    S F smoothSite actual B x (fun i k => B i • L k (x i)) pos rowPrice
    bill (fun k hk => pricedTerms k (by omega))
  have upper : (∑ j ∈ Finset.range depth, bill j) + h^(9/8:ℝ) ≤ total :=
    add_le_add le_rfl (Real.rpow_le_one hp.le small (by norm_num))
  exact ⟨u,range,solve,totalNN, fun k hk z hz => (charge.2 k hk z hz).trans upper⟩

#print axioms smooth_physical_gain

end CriticalEmbedding.Feedback
