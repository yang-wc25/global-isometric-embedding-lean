import CriticalEmbedding.Feedback.HistoryFreezing

/-!
Use a common slow length for the centre variable. Integer indices do
not change under dilation. In particular there is no new discrete measure
and no second election of the angular rule.
-/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function Filter Metric MeasureTheory
open scoped ContDiff Topology
open Endpoint Convergence Installation GlobalEmbedding.Continuation
universe uSlow
variable {n : ℕ} {B : Type uSlow} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

def relativeWidth (r w : Pos) : Pos := ⟨(r:ℝ)/w, div_pos r.property w.property⟩

theorem physical_center_rescale (r w : Pos) (j : Fin n → ℤ) :
    (w:ℝ) • physicalLatticeSite (relativeWidth r w) j = physicalLatticeSite (r:ℝ) j := by
  unfold physicalLatticeSite relativeWidth
  rw [smul_smul, mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ w.property.ne']

theorem physical_offset_rescale (d w : Pos) (x z : X) :
    siteOffset (relativeWidth d w) x z = siteOffset d ((w:ℝ) • x) ((w:ℝ) • z) := by
  unfold siteOffset relativeWidth
  rw [← smul_sub,smul_smul, inv_div, div_eq_inv_mul]

theorem physical_stencil_rescale (K : Set X) (compact : IsCompact K) (r w : Pos) :
    let scale := fun z : X => (w:ℝ)⁻¹ • z
    physicalLatticeSites (scale '' K) (compact.image (show Continuous scale by unfold scale; fun_prop))
      (relativeWidth r w) = physicalLatticeSites K compact r := by
  intro scale
  ext i
  rw [mem_physicalLatticeSites, mem_physicalLatticeSites]
  constructor
  · rintro ⟨z,hz,eq⟩
    rw [← physical_center_rescale r w i, ← eq]
    simpa only [scale,smul_inv_smul₀ w.property.ne'] using hz
  · intro hz
    refine ⟨_,hz,?_⟩
    unfold scale
    rw [← physical_center_rescale r w i, inv_smul_smul₀ w.property.ne']

theorem forcingJet_rescale (v w : Pos) (J : ℕ) (f : X → B) (C : ℝ)
    (scaled : ForcingJet J (relativeWidth v w) univ univ
      (fun z => f ((w:ℝ) • z)) C) : ForcingJet J v univ univ f C := by
  let F := fun z : X => f ((w:ℝ) • z)
  have same : (fun z : X => F ((w:ℝ)⁻¹ • z)) = f := by
    funext z
    simp only [F,smul_inv_smul₀ w.property.ne']
  have smooth : ContDiff ℝ ∞ f := by
    have outer : ContDiff ℝ ∞ F := contDiffOn_univ.mp scaled.smooth
    rw [← same]
    exact outer.comp (contDiff_id.const_smul _)
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),scaled.budget.2.1,?_⟩
  intro k hk z _
  let y := (w:ℝ)⁻¹ • z
  have estimate := scaled.budget.2.2 k hk y (mem_univ _)
  change ((v:ℝ)/w)^k * ‖iteratedFDeriv ℝ k (f ∘ slowDilation (w:ℝ) w.property.ne') y‖ ≤ C at estimate
  have eq : (w:ℝ) • y = z := smul_inv_smul₀ w.property.ne' _
  rw [norm_iteratedFDeriv_slowDilation f _ w.property,eq,←mul_assoc,←mul_pow,
    div_mul_cancel₀ _ w.property.ne'] at estimate
  exact estimate

variable [CompleteSpace B]

theorem packetLattice_rescale (S : Finset (Fin n → ℤ)) (r d w : Pos)
    (H : X × X → B) (x : X) :
    packetLattice S (relativeWidth r w) (relativeWidth d w)
      (fun p => H ((w:ℝ) • p.1,p.2)) x =
      packetLattice S r d H ((w:ℝ) • x) := by
  have ratio : ((relativeWidth r w:ℝ)/(relativeWidth d w:ℝ)) = (r:ℝ)/d :=
    div_div_div_cancel_right₀ w.property.ne' (r:ℝ) (d:ℝ)
  simp only [packetLattice,ratio,physical_offset_rescale,physical_center_rescale]

theorem freezeDifference_rescale (S : Finset (Fin n → ℤ)) (r d w : Pos) (A : X → ℝ)
    (H : X × X → B) (x : X) :
    freezeDifference S (relativeWidth r w) (relativeWidth d w) (fun z => A ((w:ℝ) • z))
      (fun p => H ((w:ℝ) • p.1,p.2)) x =
      freezeDifference S r d A H ((w:ℝ) • x) := by
  unfold freezeDifference
  rw [packetLattice_rescale S r d w H x]
  exact congrArg (_ - ·) (packetLattice_rescale S r d w (centreWeighted A H) x)

theorem relativeWidth_thin (r d w : Pos) (h : (r:ℝ) ≤ d) :
    (relativeWidth r w:ℝ) ≤ relativeWidth d w :=
  div_le_div_of_nonneg_right h w.property.le

theorem relativeWidth_unit (r w : Pos) (h : (r:ℝ) ≤ w) :
    (relativeWidth r w:ℝ) ≤ 1 := (div_le_one w.property).mpr h

theorem weightedJetBound_dilate (w : Pos) (A : X → ℝ) {K : ℝ} {m : ℕ}
    (paid : WeightedJetBound m w univ A K) :
    WeightedJetBound m ⟨1,one_pos⟩ univ (fun z => A ((w:ℝ) • z)) K := by
  refine ⟨paid.1,?_⟩
  intro k hk y _
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (A ∘ slowDilation (w:ℝ) w.property.ne') y‖ ≤ K
  rw [one_pow,one_mul,norm_iteratedFDeriv_slowDilation A _ w.property]
  exact paid.2 k hk _ (mem_univ _)

/-- A price for the slow coordinates, with the same outer envelope for
all selected rooms. The scale is allowed to shrink after the purchase.
In the raw error the remaining square is (d/w)^2, not a pointwise
derivative loss at the smaller observation width. -/
theorem scaled_even_packet {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let N := J+q+1
    let m := J+N+n+2
    ∃ C : ℝ, 0 < C ∧ ∀ (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖^2) →
      ∀ P : ℝ,
      let fee := (2:ℝ)^J * P * normalizedPacketPrice n N C g +
        normalizedPacketPrice n N C (fun y => (2:ℝ)^m * P * g y)
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (r d v w : Pos),
        (r:ℝ) = (d:ℝ)*a^par.β →
        (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (a^(blockExponent stage)) →
        (v:ℝ) ≤ w → (w:ℝ) ≤ 1 →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (V : Type uSlow) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (H : X × X → V), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, H (z,-y) = H (z,y)) →
        (∀ z y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun p : X × X => H ((w:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
      ∀ A : X → ℝ, ContDiff ℝ ∞ A → WeightedJetBound m w univ A P →
        ForcingJet J v univ univ (freezeDifference S r d A H) (((d:ℝ)/w)^2*fee) := by
  intro N m
  obtain ⟨C,hC,pay⟩ := even_amplitude_freezing.{uSlow} (n:=n) N
  refine ⟨C,hC,?_⟩
  intro g hg moment P fee a ha small r d v w spacing fd fv vw ws K compact S V instN instS instC
    H sm off even bound A sa paid
  have limits : 0 < (r:ℝ) ∧ (r:ℝ) ≤ d ∧ (d:ℝ) ≤ v ∧ (v:ℝ) ≤ 1 ∧
      (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ)^2 := by
    rw [spacing,fd,fv]
    exact freezing_mesh_reserve par J q high ha small
  obtain ⟨_,rd,dv,_,room⟩ := limits
  let scale := fun z : X => (w:ℝ)⁻¹ • z
  let K' := scale '' K
  have compact' : IsCompact K' := compact.image (show Continuous scale by unfold scale; fun_prop)
  let H' := fun p : X × X => H ((w:ℝ) • p.1,p.2)
  have sm' : ContDiff ℝ ∞ H' :=
    sm.comp ((contDiff_fst.const_smul (w:ℝ)).prodMk contDiff_snd)
  have off' : ∀ z ∉ K', ∀ y, H' (z,y) = 0 := by
    intro z hz y
    apply off _ _ y
    intro h
    exact hz ⟨_,h,inv_smul_smul₀ w.property.ne' z⟩
  have even' : ∀ z y, H' (z,-y) = H' (z,y) := fun _ _ => even _ _
  let r' := relativeWidth r w
  let d' := relativeWidth d w
  let v' := relativeWidth v w
  have unit : (v':ℝ) ≤ 1 := relativeWidth_unit v w vw
  have rat₁ : (v':ℝ)/d' = (v:ℝ)/d := div_div_div_cancel_right₀ w.property.ne' _ _
  have rat₂ : (r':ℝ)/d' = (r:ℝ)/d := div_div_div_cancel_right₀ w.property.ne' _ _
  have gate : (max 1 ((v':ℝ)/d'))^J * ((r':ℝ)/d')^N ≤ (d':ℝ)^2 := by
    rw [rat₁,rat₂]
    exact room.trans (pow_le_pow_left₀ d.property.le ((le_div_iff₀ w.property).mpr (mul_le_of_le_one_right d.property.le ws)) _)
  have estimate := pay K' compact' r' V H' sm' off' even' J g hg moment bound
    (fun x => A ((w:ℝ) • x)) P (sa.comp (contDiff_id.const_smul _))
    (weightedJetBound_dilate w A paid) d' (relativeWidth_thin r d w rd)
    (relativeWidth_unit d w (dv.trans vw)) v' unit
  have sites : physicalLatticeSites K' compact' r' = S := physical_stencil_rescale K compact r w
  rw [sites] at estimate
  apply forcingJet_rescale v w J
  have eq : (fun z => freezeDifference S r d A H ((w:ℝ) • z)) =
      freezeDifference S r' d' (fun z => A ((w:ℝ) • z)) H' :=
    funext fun z => (freezeDifference_rescale S r d w A H z).symm
  rw [eq]
  apply estimate.increase
  have nn (y : X) : 0 ≤ g y := (norm_nonneg _).trans (bound 0 y 0 (Nat.zero_le _))
  have lift := packetPrice_normalized J N hC unit gate g nn
  have more := packetPrice_normalized J N hC unit gate (fun y => (2:ℝ)^m * P * g y)
    (fun y => mul_nonneg (mul_nonneg (by positivity) paid.1) (nn y))
  apply (add_le_add (mul_le_mul_of_nonneg_left lift (mul_nonneg (by positivity) paid.1)) more).trans
  change _ ≤ (d':ℝ)^2 * fee
  unfold fee
  exact le_of_eq (by ring)

#print axioms weightedJetBound_dilate
#print axioms scaled_even_packet

theorem scaled_first_packet {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let N := J+q+1
    let m := J+N+n+2
    ∃ C : ℝ, 0 < C ∧ ∀ (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖) →
      ∀ P : ℝ,
      let fee := (2:ℝ)^J * P * firstPacketPrice n N C g +
        firstPacketPrice n N C (fun y => (2:ℝ)^m * P * g y)
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (r d v w : Pos),
        (r:ℝ) = (d:ℝ)*a^par.β →
        (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (a^(blockExponent stage)) →
        (v:ℝ) ≤ w → (w:ℝ) ≤ 1 →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (V : Type uSlow) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (H : X × X → V), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun p : X × X => H ((w:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
      ∀ A : X → ℝ, ContDiff ℝ ∞ A → WeightedJetBound m w univ A P →
        ForcingJet J v univ univ (freezeDifference S r d A H) (((d:ℝ)/w)*fee) := by
  intro N m
  obtain ⟨C,hC,pay⟩ := first_width_price.{uSlow} (n:=n) J N
  refine ⟨C,hC,?_⟩
  intro g hg moment P fee a ha small r d v w spacing fd fv vw ws K compact S V instN instS instC
    H sm off bound A sa paid
  have limits : 0 < (r:ℝ) ∧ (r:ℝ) ≤ d ∧ (d:ℝ) ≤ v ∧ (v:ℝ) ≤ 1 ∧
      (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ)^2 := by
    rw [spacing,fd,fv]
    exact freezing_mesh_reserve par J q high ha small
  obtain ⟨_,rd,dv,_,room⟩ := limits
  let scale := fun z : X => (w:ℝ)⁻¹ • z
  let K' := scale '' K
  have compact' : IsCompact K' := compact.image (show Continuous scale by unfold scale; fun_prop)
  let H' := fun p : X × X => H ((w:ℝ) • p.1,p.2)
  have sm' : ContDiff ℝ ∞ H' :=
    sm.comp ((contDiff_fst.const_smul (w:ℝ)).prodMk contDiff_snd)
  have off' : ∀ z ∉ K', ∀ y, H' (z,y) = 0 := by
    intro z hz y
    apply off _ _ y
    intro h
    exact hz ⟨_,h,inv_smul_smul₀ w.property.ne' z⟩
  let r' := relativeWidth r w
  let d' := relativeWidth d w
  let v' := relativeWidth v w
  have unit : (v':ℝ) ≤ 1 := relativeWidth_unit v w vw
  have rat₁ : (v':ℝ)/d' = (v:ℝ)/d := div_div_div_cancel_right₀ w.property.ne' _ _
  have rat₂ : (r':ℝ)/d' = (r:ℝ)/d := div_div_div_cancel_right₀ w.property.ne' _ _
  have gate : (max 1 ((v':ℝ)/d'))^J * ((r':ℝ)/d')^N ≤ (d':ℝ)^2 := by
    rw [rat₁,rat₂]
    exact room.trans (pow_le_pow_left₀ d.property.le ((le_div_iff₀ w.property).mpr (mul_le_of_le_one_right d.property.le ws)) _)
  have cap : (d':ℝ) ≤ 1 := relativeWidth_unit d w (dv.trans vw)
  have first : (max 1 ((v':ℝ)/d'))^J * ((r':ℝ)/d')^N ≤ (d':ℝ) := by
    apply gate.trans
    rw [sq]
    exact mul_le_of_le_one_right d'.property.le cap
  have estimate := pay g hg moment P r' d' v' (relativeWidth_thin r d w rd) cap unit first
    K' compact' V H' sm' off' bound (fun x => A ((w:ℝ) • x)) (sa.comp (contDiff_id.const_smul _))
    (weightedJetBound_dilate w A paid)
  have sites : physicalLatticeSites K' compact' r' = S := physical_stencil_rescale K compact r w
  rw [sites] at estimate
  apply forcingJet_rescale v w J
  have eq : (fun z => freezeDifference S r d A H ((w:ℝ) • z)) =
      freezeDifference S r' d' (fun z => A ((w:ℝ) • z)) H' :=
    funext fun z => (freezeDifference_rescale S r d w A H z).symm
  rw [eq]
  exact estimate

#print axioms scaled_first_packet

#print axioms physical_stencil_rescale
#print axioms forcingJet_rescale
#print axioms freezeDifference_rescale
end CriticalEmbedding.Feedback
