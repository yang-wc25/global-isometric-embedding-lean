import CriticalEmbedding.Feedback.GaussianFreezing

/-! A first-order bound covers every positive power of the packet width.
The leading coefficient is treated by evenness in GaussianFreezing. -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ContDiff
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Installation Installation.NativeAccelerationJets
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 230000

universe uFirst
variable {n : ℕ} {B : Type uFirst} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}

theorem centre_integral_first (H : X × X → B) (sm : ContDiff ℝ ∞ H)
    (J : ℕ) (g : X → ℝ) (hg : Integrable g)
    (moment : Integrable fun y => g y * ‖y‖)
    (bound : ∀ z y, ∀ k ≤ J+1, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y)
    (d : Pos) (x : X) {k : ℕ} (hk : k ≤ J) :
    ‖iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-(d:ℝ) • y,y)) x -
      iteratedFDeriv ℝ k (packetMoment H) x‖ ≤
      (d:ℝ) * ∫ y, g y * ‖y‖ := by
  let U := fun (b : ℝ) (y : X) =>
    iteratedFDeriv ℝ k (fun z => H (z,y)) (x-b • y)
  have hk' : k ≤ J+1 := by omega
  have ing (b : ℝ) : Integrable (U b) :=
    (centreIntegral_jet H sm (J+1) g hg bound b x hk').1
  have shift (b : ℝ) :
      iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-b • y,y)) x = ∫ y, U b y :=
    (centreIntegral_jet H sm (J+1) g hg bound b x hk').2
  have zero : iteratedFDeriv ℝ k (packetMoment H) x = ∫ y, U 0 y := by
    unfold packetMoment
    simpa only [zero_smul,sub_zero] using shift 0
  rw [zero, shift, ← integral_sub (ing d) (ing 0), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (moment.const_mul (d:ℝ))
  apply Eventually.of_forall
  intro y
  have smooth : ContDiff ℝ ∞ (fun z : X => H (z,y)) := sm.comp (contDiff_id.prodMk contDiff_const)
  have diff : Differentiable ℝ (iteratedFDeriv ℝ k (fun z => H (z,y))) :=
    (smooth.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).differentiable (by simp)
  have bnd (z : X) : ‖fderiv ℝ (iteratedFDeriv ℝ k (fun t => H (t,y))) z‖ ≤ g y := by
    rw [norm_fderiv_iteratedFDeriv]
    exact (centreSlot_norm H sm _ z y).trans (bound z y _ (by omega))
  have estimate := (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => diff z) (fun z _ => bnd z) (mem_univ x) (mem_univ (x - (d:ℝ) • y))
  simp only [U,zero_smul,sub_zero]
  apply estimate.trans
  rw [sub_right_comm, sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos d.property]
  exact le_of_eq (by ring)

def firstPacketPrice (n N : ℕ) (C : ℝ) (g : E n → ℝ) : ℝ :=
  C * ((N+n+1+1:ℕ):ℝ) * (∫ y, g y) + ∫ y, g y * ‖y‖

theorem first_packet_deviation (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set X) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uFirst) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        ∀ (J : ℕ) (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖) →
        (∀ z y, ∀ k ≤ J+N+n+2, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
        ∀ d : Pos, (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → ∀ v : Pos, (v:ℝ) ≤ 1 →
        (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ) →
          JetBudget J v univ univ (packetLattice S r d H - packetMoment H)
            ((d:ℝ) * firstPacketPrice n N C g) := by
  obtain ⟨C,hC,grid⟩ := exists_physicalLattice_mixed_price.{uFirst} n N
  refine ⟨C,hC,?_⟩
  intro K compact r S V instN instS instC H sm off J g hg moment bound d fine unit v small reserve
  have nn (y : X) : 0 ≤ g y := (norm_nonneg _).trans (bound 0 y 0 (Nat.zero_le _))
  have hp : 0 ≤ ∫ y, g y := integral_nonneg nn
  have hq : 0 ≤ ∫ y, g y * ‖y‖ :=
    integral_nonneg (fun y => mul_nonneg (nn y) (norm_nonneg _))
  have tab : ContDiff ℝ J (packetLattice S r d H) :=
    (packetLattice_smooth S _ _ sm).of_le (by simp)
  have cont : ContDiff ℝ J (packetMoment H) :=
    packetMoment_contDiff H sm J g hg (fun z y k hk => bound z y k (by omega))
  have rv : 0 < (v:ℝ) := v.property
  have rd : 0 < (d:ℝ) := d.property
  have rr : 0 < (r:ℝ) := r.property
  refine ⟨(tab.sub cont).contDiffOn, ?_, ?_⟩
  · unfold firstPacketPrice
    positivity
  intro k hk x _
  have le : (k : ℕ∞ω) ≤ J := by exact_mod_cast hk
  rw [iteratedFDeriv_sub_apply (tab.of_le le).contDiffAt (cont.of_le le).contDiffAt]
  let mid := iteratedFDeriv ℝ k (fun z => ∫ y : X, H (z-(d:ℝ) • y,y)) x
  have triangle := dist_triangle (iteratedFDeriv ℝ k (packetLattice S r d H) x)
    mid (iteratedFDeriv ℝ k (packetMoment H) x)
  simp only [dist_eq_norm,mid] at triangle
  apply (mul_le_mul_of_nonneg_left triangle (pow_nonneg rv.le _)).trans
  unfold firstPacketPrice
  rw [mul_add,mul_add,packetLattice_jet_difference K compact H sm off]
  apply add_le_add
  · apply (grid K compact r V H sm off J g hg (fun z y i hi => bound z y i (by omega))
      d fine unit v rv.le k hk x).trans
    have ratio : ((v:ℝ)/d)^k * ((r:ℝ)/d)^N ≤ (d:ℝ) :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (div_nonneg rv.le rd.le) (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left ..) hk)) (by positivity)).trans reserve
    have paid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ratio hC.le) (Nat.cast_nonneg (α:=ℝ) (N+n+1+1))) hp
    linarith only [paid]
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ rv.le small)).trans
      (centre_integral_first H sm J g hg moment (fun z y i hi => bound z y i (by omega)) d x hk)

/-- A first-order charge for independent physical lengths. -/
theorem first_width_price (J N : ℕ) :
    let m := J+N+n+2
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖) →
      ∀ P : ℝ,
      let fee := (2:ℝ)^J * P * firstPacketPrice n N C g +
        firstPacketPrice n N C (fun y => (2:ℝ)^m * P * g y)
      ∀ (r d v : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → (v:ℝ) ≤ 1 →
        (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ) →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uFirst) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
      ∀ A : X → ℝ, ContDiff ℝ ∞ A → WeightedJetBound m ⟨1,one_pos⟩ univ A P →
        ForcingJet J v univ univ (freezeDifference S r d A H) ((d:ℝ)*fee) := by
  intro m
  obtain ⟨C,hC,uniform⟩ := first_packet_deviation.{uFirst} (n:=n) N
  refine ⟨C,hC,?_⟩
  intro g hg hmoment P fee r d v rd unit vs gate K compact S V instN instS instC H sm off
    bound A sa paid
  have priced : JetBudget J v univ univ A P := by
    refine ⟨sa.contDiffOn.of_le (by simp), paid.1, ?_⟩
    intro k hk x hx
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le vs)).trans
    simpa only [one_pow,one_mul] using paid.2 k (by unfold m; omega) x hx
  have part := uniform K compact r V H sm off J g hg hmoment bound d rd unit v vs gate
  have base := JetBudget.smul isOpen_univ (subset_univ _) priced part
  let H' := centreWeighted A H
  let g' := fun y => (2:ℝ)^m * P * g y
  have sh : ContDiff ℝ ∞ H' := (sa.comp contDiff_fst).smul sm
  have away : ∀ z ∉ K, ∀ y, H' (z,y) = 0 := by
    intro z hz y
    simp only [H', centreWeighted, off z hz y, smul_zero]
  have moment' : Integrable (fun y => g' y * ‖y‖) := by
    simpa only [g', mul_assoc] using hmoment.const_mul ((2:ℝ)^m * P)
  have pull := uniform K compact r V H' sh away J g' (hg.const_mul _) moment'
    (centreWeighted_bound A sa paid H sm g bound) d rd unit v vs gate
  have minus := JetBudget.const_smul isOpen_univ (subset_univ _) (-1) pull
  rw [abs_neg, abs_one, one_mul, neg_one_smul] at minus
  have both := JetBudget.add isOpen_univ (subset_univ _) base minus
  have cancel : freezeDifference S r d A H =
      (fun x => A x • (packetLattice S r d H - packetMoment H) x) +
        -(packetLattice S r d H' - packetMoment H') := by
    funext x
    simp only [freezeDifference, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_sub, H',
      centreWeighted_moment]
    abel
  have left := sa.smul (packetLattice_smooth S (r:ℝ) (d:ℝ) sm)
  have right := packetLattice_smooth S (r:ℝ) (d:ℝ) sh
  refine ⟨(left.sub right).contDiffOn, ?_⟩
  rw [cancel]
  apply both.le
  unfold fee
  exact le_of_eq (by ring)

#print axioms first_width_price

/-- A single lost power is sufficient when the source is already
multiplied by one or more powers of the width. No parity is required. -/
theorem normalized_first_packet {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let N := J+q+1
    let m := J+N+n+2
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖) →
      ∀ P : ℝ,
      let fee := (2:ℝ)^J * P * firstPacketPrice n N C g +
        firstPacketPrice n N C (fun y => (2:ℝ)^m * P * g y)
      ∀ (a : ℝ), 0 < a → a ≤ 1 →
      ∀ (r d v : Pos),
        (r:ℝ) = (d:ℝ) * a^par.β →
        (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (a^(blockExponent stage)) →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uFirst) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
      ∀ A : X → ℝ, ContDiff ℝ ∞ A → WeightedJetBound m ⟨1,one_pos⟩ univ A P →
        ForcingJet J v univ univ (((d:ℝ)⁻¹) • freezeDifference S r d A H) fee := by
  intro N m
  obtain ⟨C,hC,uniform⟩ := first_width_price.{uFirst} (n:=n) J N
  refine ⟨C,hC,?_⟩
  intro g hg hmoment P fee a ha small r d v mesh fd fv K compact S V instN instS instC H sm off
    bound A sa paid
  have limits : 0 < (r:ℝ) ∧ (r:ℝ) ≤ d ∧ (d:ℝ) ≤ v ∧ (v:ℝ) ≤ 1 ∧
      (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ)^2 := by
    rw [mesh, fd, fv]
    exact freezing_mesh_reserve par J q high ha small
  obtain ⟨_,rd,dv,vs,room⟩ := limits
  have gate : (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ) := by
    apply room.trans
    rw [sq]
    exact mul_le_of_le_one_right d.property.le (dv.trans vs)
  have unscaled := uniform g hg hmoment P r d v rd (dv.trans vs) vs gate K compact
    V H sm off bound A sa paid
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)⁻¹) unscaled
  rwa [abs_of_pos (inv_pos.mpr d.property), ← mul_assoc,
    inv_mul_cancel₀ d.property.ne', one_mul] at scaled

#print axioms normalized_first_packet
#print axioms centre_integral_first
#print axioms first_packet_deviation
end CriticalEmbedding.Feedback
