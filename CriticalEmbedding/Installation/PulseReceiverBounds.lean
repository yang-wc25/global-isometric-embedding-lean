import CriticalEmbedding.Installation.PulseWindowReserve
import CriticalEmbedding.Installation.PeriodicJointJets
import CriticalEmbedding.Installation.NativeAccelerationJets

open CriticalEmbedding.Installation

namespace CriticalEmbedding.ThirdBatch07.PulseReceiverValue

theorem exists_pulse_receiver_value_bound (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F],
      ∀ (p : F) (weight : Fin m → ℝ) (weak : Fin m → F),
        inner ℝ p p = 1 →
        (∀ i, |weight i| ≤ 1) →
        (∀ i, weight i ≠ 0 → inner ℝ p (weak i) = 0 ∧ inner ℝ (weak i) (weak i) = 1) →
        ∀ (θ h lam ε X χ part : ℝ), 0 < ε → 0 ≤ X → |χ| ≤ X →
          let K := PulseWindowAcceleration.acceleration p weight weak θ
          let q0 := -2 * h * χ * ‖K‖ * lam / ε^2
          (q0 ≠ 0 → 0 ≤ part ∧ part ≤ 1) →
          |part * q0| ≤ 2 * |h| * X * B * |lam| / ε^2
  := by
  obtain ⟨c, hc, B, hB, η, hη, reserve⟩ := PulseWindowReserve.exists_uniform_reserves m
  refine ⟨B, hB, ?_⟩
  intro F _ _ p weight weak hp hw hv θ h lam ε X χ part hε hX hχ K q0 hpart
  by_cases hzero : q0 = 0
  · rw [hzero, mul_zero, abs_zero]
    positivity
  obtain ⟨hpart0, hpart1⟩ := hpart hzero
  have hK : ‖K‖ ≤ B := (reserve F p weight weak hp hw hv θ).2.1
  have hχ' := mul_le_mul_of_nonneg_left hχ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg h))
  have hprice := mul_le_mul hχ' hK (norm_nonneg K)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg h)) hX)
  calc
    |part * q0| = |part| * |q0| := abs_mul _ _
    _ ≤ |q0| := mul_le_of_le_one_left (abs_nonneg _) (by simpa only [abs_of_nonneg hpart0] using hpart1)
    _ = 2 * |h| * |χ| * ‖K‖ * |lam| / ε^2 := by
      simp only [q0, abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (norm_nonneg K), abs_of_nonneg (sq_nonneg ε)]
    _ ≤ 2 * |h| * X * B * |lam| / ε^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprice (abs_nonneg lam)) (sq_nonneg ε)

end CriticalEmbedding.ThirdBatch07.PulseReceiverValue

open scoped BigOperators ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.ThirdBatch07.PulseReceiverLength

theorem acceleration_norm_sq {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : F) (w : Fin m → ℝ) (v : Fin m → F) (θ : ℝ)
    (hp : inner ℝ p p = 1)
    (hv : ∀ i, w i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1) :
    ‖PulseWindowAcceleration.acceleration p w v θ‖^2 =
      (1 - ∑ i : Fin m, w i *
        (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
        (PulseWindows.profile i θ)^2)^2 +
      ∑ i : Fin m, (w i * PulseWindows.profile i θ)^2
  := by
  classical
  have hpn : ‖p‖^2 = 1 := (real_inner_self_eq_norm_sq p).symm.trans hp
  by_cases active : ∃ i : Fin m, PulseWindows.profile i θ ≠ 0
  · obtain ⟨i, hi⟩ := active
    have other (j : Fin m) (hji : j ≠ i) : PulseWindows.profile j θ = 0 := by
      by_contra hj
      exact (Set.disjoint_left.mp (PulseWindows.disjoint_tsupport hji))
        (subset_tsupport _ hj) (subset_tsupport _ hi)
    have hlong :
        (∑ j : Fin m, w j *
          (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile j t)^2))⁻¹ *
          (PulseWindows.profile j θ)^2) =
        w i * (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
          (PulseWindows.profile i θ)^2 := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [other j hji]
      · simp
    have htrans : (∑ j : Fin m, (w j * PulseWindows.profile j θ)^2) =
        (w i * PulseWindows.profile i θ)^2 := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [other j hji]
      · simp
    rw [PulseWindowAcceleration.acceleration_of_active_window p w v hi, hlong, htrans]
    by_cases hw : w i = 0
    · simp [hw, hpn]
    obtain ⟨hortho, hunit⟩ := hv i hw
    have hback : inner ℝ (v i) p = 0 := (real_inner_comm _ _).trans hortho
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hp, hortho, hback, hunit]
    ring
  · have hzero (i : Fin m) : PulseWindows.profile i θ = 0 := by
      by_contra hi
      exact active ⟨i, hi⟩
    rw [PulseWindowAcceleration.acceleration_of_no_window p w v hzero]
    simp [hzero, hpn]

theorem scalar_length_model (m : ℕ) :
    let square := fun z : (Fin m → ℝ) × ℝ =>
      (1 - ∑ i : Fin m, z.1 i *
        (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
        (PulseWindows.profile i z.2)^2)^2 +
      ∑ i : Fin m, (z.1 i * PulseWindows.profile i z.2)^2
    (∀ z, 0 < square z) ∧
      ContDiff ℝ ∞ (fun z => Real.sqrt (square z)) ∧
      ∀ u : Fin m → ℝ, Function.Periodic (fun θ => Real.sqrt (square (u, θ))) (2 * Real.pi)
  := by
  classical
  intro square
  have hpos (z : (Fin m → ℝ) × ℝ) : 0 < square z := by
    by_cases active : ∃ i : Fin m, z.1 i * PulseWindows.profile i z.2 ≠ 0
    · obtain ⟨i, hi⟩ := active
      have hle : (z.1 i * PulseWindows.profile i z.2)^2 ≤
          ∑ j : Fin m, (z.1 j * PulseWindows.profile j z.2)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z.1 j * PulseWindows.profile j z.2))
          (Finset.mem_univ i)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((sq_pos_of_ne_zero hi).trans_le hle)
    · have hz (i : Fin m) : z.1 i * PulseWindows.profile i z.2 = 0 := by
        by_contra hi
        exact active ⟨i, hi⟩
      have hlong (i : Fin m) :
          z.1 i * (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
            (PulseWindows.profile i z.2)^2 = 0 := by
        let d := (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹
        change z.1 i * d * (PulseWindows.profile i z.2)^2 = 0
        calc
          _ = (z.1 i * PulseWindows.profile i z.2) * (d * PulseWindows.profile i z.2) := by ring
          _ = 0 := by rw [hz i, zero_mul]
      simp [square, hlong, hz]
  have hs : ContDiff ℝ ∞ square := by
    have hw (i : Fin m) : ContDiff ℝ ∞ (fun z : (Fin m → ℝ) × ℝ => z.1 i) :=
      (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).comp contDiff_fst
    have hf (i : Fin m) : ContDiff ℝ ∞ (fun z : (Fin m → ℝ) × ℝ => PulseWindows.profile i z.2) :=
      (PulseWindows.profile_smooth i).comp contDiff_snd
    refine ((contDiff_const.sub ?_).pow 2).add ?_
    · exact ContDiff.sum (fun i _ => ((hw i).mul contDiff_const).mul ((hf i).pow 2))
    · exact ContDiff.sum (fun i _ => ((hw i).mul (hf i)).pow 2)
  refine ⟨hpos, hs.sqrt (fun z => (hpos z).ne'), ?_⟩
  intro u θ
  simp only [square, PulseWindows.profile_periodic _ θ]

theorem exists_pulse_length_older_width_budget (m g : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ H > (0 : ℝ), ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F],
      ∀ (O S : Set X), IsOpen O → S ⊆ O →
      ∀ (r : {t : ℝ // 0 < t}) (offset : ℝ)
        (p : X → F) (w : X → Fin m → ℝ) (v : Fin m → X → F) (ψ : X → ℝ),
        ContDiffOn ℝ g w O → ContDiffOn ℝ g ψ O →
        (∀ x ∈ O, inner ℝ (p x) (p x) = 1) →
        (∀ x ∈ O, ∀ i, |w x i| ≤ 1) →
        (∀ x ∈ O, ∀ i, w x i ≠ 0 →
          inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
        (∀ j : ℕ, 1 ≤ j → j ≤ g → ∀ x ∈ S,
          (r : ℝ)^j * ‖iteratedFDeriv ℝ j w x‖ ≤ R) →
        (∀ j : ℕ, 1 ≤ j → j ≤ g → ∀ x ∈ S,
          (r : ℝ)^(j-1) * ‖iteratedFDeriv ℝ j ψ x‖ ≤ R) →
        JetBudget g r O S
          (fun x => ‖PulseWindowAcceleration.acceleration (p x) (w x) (fun i => v i x)
            (offset + ψ x / (r : ℝ))‖) H
  := by
  classical
  let square := fun z : (Fin m → ℝ) × ℝ =>
    (1 - ∑ i : Fin m, z.1 i *
      (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
      (PulseWindows.profile i z.2)^2)^2 +
    ∑ i : Fin m, (z.1 i * PulseWindows.profile i z.2)^2
  let profile := fun z => Real.sqrt (square z)
  have shape : (∀ z, 0 < square z) ∧ ContDiff ℝ ∞ profile ∧
      ∀ u, Function.Periodic (fun θ => profile (u, θ)) (2 * Real.pi) :=
    scalar_length_model m
  let K := Metric.closedBall (0 : Fin m → ℝ) 1
  let D := 1 + R
  have hD : 1 ≤ D := le_add_of_nonneg_right hR
  obtain ⟨H, hH, bound⟩ := PeriodicJointJets.exists_actual_reading_bound
    profile shape.2.1 (2 * Real.pi) (by positivity) shape.2.2
    K (isCompact_closedBall _ _) g D hD
  refine ⟨H, hH, ?_⟩
  intro X _ _ F _ _ O S hO hSO r offset p w v ψ hw hψ hp hunit hweak bw bψ
  let angle := fun x => offset + (r : ℝ)⁻¹ • ψ x
  let reading := fun x => profile (w x, angle x)
  let actual := fun x => ‖PulseWindowAcceleration.acceleration (p x) (w x) (fun i => v i x)
    (offset + ψ x / (r : ℝ))‖
  have angle_eq (x : X) : angle x = offset + ψ x / (r : ℝ) := by
    change offset + (r : ℝ)⁻¹ * ψ x = _
    rw [div_eq_inv_mul]
  have hEq : Set.EqOn actual reading O := by
    intro x hx
    have hsquare : (actual x)^2 = square (w x, angle x) := by
      rw [angle_eq]
      exact acceleration_norm_sq (p x) (w x) (fun i => v i x) _ (hp x hx) (hweak x hx)
    change actual x = Real.sqrt (square (w x, angle x))
    rw [← hsquare]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hangle : ContDiffOn ℝ g angle O := contDiffOn_const.add (hψ.const_smul (r : ℝ)⁻¹)
  have hreading : ContDiffOn ℝ g reading O :=
    (shape.2.1.of_le (by simp)).comp_contDiffOn (hw.prodMk hangle)
  change JetBudget g r O S actual H
  refine ⟨hreading.congr (fun _ hy => hEq hy), hH.le, ?_⟩
  intro j hj x hx
  have hjetEq := ((hEq.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))).iteratedFDeriv ℝ j).eq_of_nhds
  rw [hjetEq]
  let point := fun z : X => x + (r : ℝ) • z
  let U := point ⁻¹' O
  let material := fun z => w (point z)
  let θ := fun z => offset + nativePhase ψ x r z
  have hpoint : ContDiff ℝ g point := contDiff_const.add (contDiff_id.const_smul (r : ℝ))
  have hmap : Set.MapsTo point U O := fun _ hz => hz
  have hU : IsOpen U := hO.preimage hpoint.continuous
  have hz : (0 : X) ∈ U := by simpa [U, point] using hSO hx
  have hm : ContDiffOn ℝ g material U := hw.comp hpoint.contDiffOn hmap
  have hphase : ContDiffOn ℝ g (nativePhase ψ x r) U :=
    (hψ.comp hpoint.contDiffOn hmap).const_smul (r : ℝ)⁻¹
  have hθ : ContDiffOn ℝ g θ U := contDiffOn_const.add hphase
  have hK (z : X) (hu : z ∈ U) : material z ∈ K := by
    change dist (w (point z)) 0 ≤ 1
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      simpa only [Real.norm_eq_abs] using hunit (point z) (hmap hu) i
  have hraw (i : ℕ) (hi : 1 ≤ i) (hig : i ≤ g) :
      ‖iteratedFDeriv ℝ i (fun z => (material z, θ z)) (0 : X)‖ ≤ D^i := by
    have hi' : (i : ℕ∞ω) ≤ g := by exact_mod_cast hig
    rw [iteratedFDeriv_prodMk (hm.contDiffAt (hU.mem_nhds hz))
      (hθ.contDiffAt (hU.mem_nhds hz)) hi', ContinuousMultilinearMap.opNorm_prod]
    have hRD : R ≤ D := le_add_of_nonneg_left zero_le_one
    refine le_trans ?_ (hRD.trans (le_self_pow₀ hD (by omega : i ≠ 0)))
    refine max_le ?_ ?_
    · have e := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling w x
        (inv_ne_zero r.property.ne') i (0 : X)
      simp only [inv_inv, smul_zero, add_zero] at e
      change ‖iteratedFDeriv ℝ i (fun z => w (x + (r : ℝ) • z)) 0‖ ≤ R
      rw [e, norm_smul, Real.norm_of_nonneg (pow_nonneg r.property.le _)]
      exact bw i hi hig x hx
    · cases i with
      | zero => omega
      | succ k =>
        have hsmooth : ContDiffAt ℝ (k+1 : ℕ) ψ (x + (r : ℝ) • (0 : X)) := by
          simpa only [smul_zero, add_zero] using (hψ.contDiffAt (hO.mem_nhds (hSO hx))).of_le hi'
        change ‖iteratedFDeriv ℝ (k+1) (fun z => offset + nativePhase ψ x r z) 0‖ ≤ R
        rw [fun_iteratedFDeriv_add_apply contDiffAt_const
          ((hphase.contDiffAt (hU.mem_nhds hz)).of_le hi'),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, zero_add,
          iteratedFDeriv_nativePhase_succ ψ x r k 0 hsmooth, norm_smul,
          Real.norm_of_nonneg (pow_nonneg r.property.le _), smul_zero, add_zero]
        exact bψ (k+1) (by omega) hig x hx
  have native := bound X U hU material θ (hm.prodMk hθ) hK 0 hz hraw j hj
  change ‖iteratedFDeriv ℝ j (fun z => reading (x + (r : ℝ) • z)) 0‖ ≤ H at native
  have original := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling reading x
    (inv_ne_zero r.property.ne') j (0 : X)
  simp only [inv_inv, smul_zero, add_zero] at original
  simpa only [original, norm_smul, Real.norm_of_nonneg (pow_nonneg r.property.le _)] using native

end CriticalEmbedding.ThirdBatch07.PulseReceiverLength
