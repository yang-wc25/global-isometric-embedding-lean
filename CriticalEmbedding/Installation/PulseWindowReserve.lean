import CriticalEmbedding.Installation.PulseWindowAcceleration

/-! # Numerical reserves for all spare-pulse accelerations

The squared window means and the bound on the windows are fixed by the
number of labels. The resulting constants are chosen before the angular
or material point, the weak fibre and the local choice of its units.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.Installation.PulseWindowReserve
open PulsePrimitive PulseWindows PulseWindowAcceleration

/-- Every signed window is a difference of two numbers in the unit interval. -/
theorem abs_profile_le_one {m : ℕ} (i : Fin m) (θ : ℝ) : |profile i θ| ≤ 1 := by
  have hb (z : ℝ) : expNegInvGlue z ≤ 1 := by
    by_cases hz : z ≤ 0
    · simp [expNegInvGlue.zero_of_nonpos hz]
    · simp only [expNegInvGlue,hz,ite_false]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (lt_of_not_ge hz).le))
  unfold profile
  simpa only [sub_zero] using
    abs_sub_le_of_le_of_le (expNegInvGlue.nonneg _) (hb _) (expNegInvGlue.nonneg _) (hb _)

private theorem unit_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : V} (hp : inner ℝ p p = 1) : ‖p‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at hp
  nlinarith [norm_nonneg p]

private theorem unit_projection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w u : V) (hu : ‖u‖ = 1) : |inner ℝ w u| ≤ ‖w‖ := by
  simpa only [hu,mul_one] using abs_real_inner_le_norm w u

private theorem active_bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p v : V) (hp : inner ℝ p p = 1) (hv : inner ℝ v v = 1) (hperp : inner ℝ p v = 0)
    (C d z w : ℝ) (hd : 0 ≤ d) (hdC : d ≤ C) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    let K := p + w • ((-d*z^2) • p + z • v)
    (∀ t ≤ (0:ℝ), 1/(1+C) ≤ ‖K-t • p‖) ∧ ‖K‖ ≤ 2+C := by
  intro K
  have hpn := unit_norm hp
  have hvn := unit_norm hv
  have hrev : inner ℝ v p = 0 := (real_inner_comm _ _).trans hperp
  have hz2 : |z|^2 ≤ 1 := by nlinarith [abs_nonneg z]
  have hdz : |d*z| ≤ C := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_of_le_one_right hd hz).trans hdC
  constructor
  · intro t ht
    let q := K-t • p
    have hpq : |1-t-d*z*(w*z)| ≤ ‖q‖ := by
      convert unit_projection q p hpn using 1
      congr 1
      simp only [q,K,inner_sub_left,inner_add_left,real_inner_smul_left,hp,hrev,mul_one,mul_zero,add_zero]
      ring
    have hvq : |w*z| ≤ ‖q‖ := by
      convert unit_projection q v hvn using 1
      simp only [q,K,inner_sub_left,inner_add_left,real_inner_smul_left,hperp,hv,mul_zero,
        mul_one,zero_add,sub_zero]
    have ht' : 1 ≤ 1-t := by linarith
    apply (div_le_iff₀ (by linarith : 0 < 1+C)).mpr
    calc 1 ≤ 1-t := ht'
         _ = (1-t-d*z*(w*z)) + d*z*(w*z) := by ring
         _ ≤ |1-t-d*z*(w*z)| + |d*z*(w*z)| := add_le_add (le_abs_self _) (le_abs_self _)
         _ ≤ ‖q‖ + C*‖q‖ := by rw [abs_mul]; exact add_le_add hpq (mul_le_mul hdz hvq (abs_nonneg _) (hd.trans hdC))
         _ = _ := by ring
  · have hlong : |-d*z^2| ≤ C := by
      rw [abs_mul,abs_neg,abs_of_nonneg hd,abs_pow]
      exact (mul_le_of_le_one_right hd hz2).trans hdC
    have hpart : ‖(-d*z^2) • p + z • v‖ ≤ C+1 := by
      exact (norm_add_le _ _).trans (by simpa [norm_smul,hpn,hvn] using add_le_add hlong hz)
    have hscaled : ‖w • ((-d*z^2) • p + z • v)‖ ≤ C+1 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hpart
    calc ‖K‖ ≤ ‖p‖ + ‖w • ((-d*z^2) • p + z • v)‖ := norm_add_le _ _
         _ ≤ 2+C := by rw [hpn]; linarith

/-- A ray-distance lower bound and a norm upper bound give the normalized
denominator of the shortest rotation. -/
theorem normalized_rotation_floor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p K : V) (hp : ‖p‖ = 1) (c B : ℝ) (hc : 0 < c) (hB : 0 < B)
    (hgap : ∀ t ≤ (0:ℝ), c ≤ ‖K-t • p‖) (hbound : ‖K‖ ≤ B) :
    c^2/(2*B^2) ≤ 1+inner ℝ p K/‖K‖ := by
  have hn : 0 < ‖K‖ := by simpa using hc.trans_le (hgap 0 le_rfl)
  have hdist := hgap (-‖K‖) (neg_nonpos.mpr (norm_nonneg K))
  have hd : c^2 ≤ ‖K+‖K‖ • p‖^2 := by
    have hh : c ≤ ‖K+‖K‖ • p‖ := by simpa using hdist
    exact pow_le_pow_left₀ hc.le hh 2
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hn.le,hp,mul_one,real_inner_comm p K] at hd
  have hpos : 0 ≤ 1 + inner ℝ p K/‖K‖ := by
    have hlow := neg_le_of_abs_le (unit_projection K p hp)
    rw [real_inner_comm p K] at hlow
    have hh : -1 ≤ inner ℝ p K/‖K‖ := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  have hmain : c^2 ≤ 2*‖K‖^2*(1+inner ℝ p K/‖K‖) := by
    calc c^2 ≤ _ := hd
         _ = _ := by field_simp [hn.ne']; ring
  exact (div_le_iff₀ (by positivity : 0 < 2*B^2)).mpr (hmain.trans (by
    rw [mul_comm (1+inner ℝ p K/‖K‖)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg K]) hpos))

/-- The three numeric constants are uniform over all marked weak fibres,
weights of magnitude at most one and angular readings. -/
theorem exists_uniform_reserves (m : ℕ) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ η > (0:ℝ),
    ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (p : V) (weight : Fin m → ℝ) (v : Fin m → V), inner ℝ p p = 1 →
      (∀ i, |weight i| ≤ 1) →
      (∀ i, weight i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1) →
      ∀ θ : ℝ, let K := acceleration p weight v θ
        (∀ t ≤ (0:ℝ), c ≤ ‖K-t • p‖) ∧ ‖K‖ ≤ B ∧ η ≤ 1+inner ℝ p K/‖K‖ := by
  let d (i : Fin m) := (periodMean (2*Real.pi) (fun t => (profile i t)^2))⁻¹
  have hd (i : Fin m) : 0 ≤ d i := inv_nonneg.mpr (square_mean_pos i).le
  let C := ∑ i, d i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hd i)
  let c := 1/(1+C)
  let B := 2+C
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨c,hc,B,hB,c^2/(2*B^2),by positivity,?_⟩
  intro V _ _ p weight v hp hw hv θ K
  have hn := unit_norm hp
  have fixed (hK : K = p) : (∀ t ≤ (0:ℝ), c ≤ ‖K-t • p‖) ∧ ‖K‖ ≤ B := by
    rw [hK]
    constructor
    · intro t ht
      have hh := unit_projection (p-t • p) p hn
      simp only [inner_sub_left,real_inner_smul_left,hp,mul_one] at hh
      have hc1 : c ≤ 1 := (div_le_one (by linarith : 0 < 1+C)).mpr (by linarith)
      exact hc1.trans ((by linarith : 1 ≤ 1-t).trans ((le_abs_self _).trans hh))
    · rw [hn]; dsimp [B]; linarith
  have hb : (∀ t ≤ (0:ℝ), c ≤ ‖K-t • p‖) ∧ ‖K‖ ≤ B := by
    by_cases ha : ∃ i : Fin m, profile i θ ≠ 0
    · obtain ⟨i,hi⟩ := ha
      have hsingle := acceleration_of_active_window p weight v hi
      by_cases hwi : weight i = 0
      · apply fixed
        simpa [K,hwi] using hsingle
      · have hdi : d i ≤ C := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
        obtain ⟨horth,hunit⟩ := hv i hwi
        dsimp only [K]
        rw [hsingle]
        exact active_bounds p (v i) hp hunit horth C (d i) (profile i θ) (weight i)
          (hd i) hdi (abs_profile_le_one i θ) (hw i)
    · push Not at ha
      exact fixed (acceleration_of_no_window p weight v ha)
  exact ⟨hb.1,hb.2,normalized_rotation_floor p K hn c B hc hB hb.1 hb.2⟩

#print axioms abs_profile_le_one
#print axioms normalized_rotation_floor
#print axioms exists_uniform_reserves
end CriticalEmbedding.Installation.PulseWindowReserve
