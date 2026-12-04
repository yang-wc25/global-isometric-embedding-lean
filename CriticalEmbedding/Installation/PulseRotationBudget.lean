import CriticalEmbedding.Installation.PulseWindowRotation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Finite-order budget for the actual spare-window rotation

The parameter consists of the held vector, weights, weighted weak vectors
and angle. Translating the last coordinate by an integral period preserves
every joint derivative. Thus a compact numerical class prices the operator
even when the physical angular reading is arbitrarily large.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Installation.PulseRotationBudget
open PulseRotation PulseWindowRotation

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ)

abbrev Inputs := V × (Fin m → ℝ) × (Fin m → V) × ℝ

variable {V m}

/-- The weak entry of the input already contains its material weight. -/
def modelAcceleration (z : Inputs V m) : V :=
  z.1 + ∑ i, (((z.2.1 i) * (-(PulsePrimitive.periodMean (2*Real.pi)
    (fun t => (PulseWindows.profile i t)^2))⁻¹) * (PulseWindows.profile i z.2.2.2)^2) • z.1 +
    PulseWindows.profile i z.2.2.2 • z.2.2.1 i)

def model (z : Inputs V m) : V →L[ℝ] V := rotation z.1 (unitDirection (modelAcceleration z))

private theorem smoothAcceleration : ContDiff ℝ ∞ (modelAcceleration (V := V) (m := m)) := by
  unfold modelAcceleration
  apply contDiff_fst.add
  apply ContDiff.sum
  intro i _
  have ha : ContDiff ℝ ∞ (fun z : Inputs V m => PulseWindows.profile i z.2.2.2) :=
    (PulseWindows.profile_smooth i).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  fun_prop

/-- Equality on the literal raw data, also at a zero material weight. -/
theorem modelAcceleration_actual (p : V) (w : Fin m → ℝ) (v : Fin m → V) (θ : ℝ) :
    modelAcceleration (p,w,(fun i => w i • v i),θ) = PulseWindowAcceleration.acceleration p w v θ := by
  unfold modelAcceleration PulseWindowAcceleration.acceleration
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (w i * _ * _) • p + _ • (w i • v i) = w i • ((_ * _) • p + _ • v i)
  simp only [smul_add,smul_smul,mul_assoc]
  rw [mul_comm (w i) (PulseWindows.profile i θ)]

private def regular : Set (Inputs V m) := {z | 0 < ‖modelAcceleration z‖ ∧
  0 < ‖modelAcceleration z‖ + inner ℝ z.1 (modelAcceleration z)}

private theorem open_regular : IsOpen (regular (V := V) (m := m)) := by
  have h := (smoothAcceleration (V := V) (m := m)).continuous
  exact (isOpen_lt continuous_const h.norm).inter
    (isOpen_lt continuous_const (h.norm.add (continuous_fst.inner h)))

private theorem smoothModel {z : Inputs V m} (hz : z ∈ regular) : ContDiffAt ℝ ∞ model z := by
  have hne := norm_pos_iff.mp hz.1
  have hd : 0 < 1 + inner ℝ z.1 (unitDirection (modelAcceleration z)) := by
    rw [unitDirection,real_inner_smul_right,← div_eq_inv_mul,one_add_div hz.1.ne']
    simpa using div_pos hz.2 hz.1
  exact rotation_contDiffAt contDiffAt_fst (unitDirection_contDiffAt smoothAcceleration.contDiffAt hne) hd.ne'

private def guard (c η : ℝ) : Set (Inputs V m) :=
  ((closedBall 0 1 ×ˢ closedBall 0 1 ×ˢ closedBall 0 1 ×ˢ Icc 0 (2*Real.pi)) ∩
    {z | c ≤ ‖modelAcceleration z‖}) ∩
    {z | η * ‖modelAcceleration z‖ ≤ ‖modelAcceleration z‖ + inner ℝ z.1 (modelAcceleration z)}

private theorem compact_guard [FiniteDimensional ℝ V] (c η : ℝ) :
    IsCompact (guard (V := V) (m := m) c η) := by
  have h := (smoothAcceleration (V := V) (m := m)).continuous
  exact (((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod isCompact_Icc))).inter_right
    (isClosed_le continuous_const h.norm)).inter_right
    (isClosed_le (continuous_const.mul h.norm) (h.norm.add (continuous_fst.inner h)))

private theorem guard_regular {c η : ℝ} (hc : 0<c) (hη : 0<η) {z : Inputs V m}
    (hz : z ∈ guard c η) : z ∈ regular := by
  have hn := hc.trans_le hz.1.2
  exact ⟨hn,(mul_pos hη hn).trans_le hz.2⟩

private theorem angular_translation (k : ℤ) (z : Inputs V m) :
    model (z+(0,0,0,k • (2*Real.pi))) = model z := by
  have ha (i : Fin m) := (PulseWindows.profile_periodic i).zsmul k z.2.2.2
  simp only [model,modelAcceleration,Prod.fst_add,Prod.snd_add,add_zero,ha]

variable (V m) [FiniteDimensional ℝ V]

/-- All joint outer jets on actual angular inputs are bounded uniformly
before all held vectors, weights, weak directions and unrestricted angles. -/
theorem exists_model_jet_ceiling (J : ℕ) :
    ∃ C > (0:ℝ), ∀ (p : V) (w : Fin m → ℝ) (v : Fin m → V),
    inner ℝ p p = 1 → (∀ i, |w i| ≤ 1) →
    (∀ i, w i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1) →
    ∀ θ : ℝ, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j model (p,w,(fun i => w i • v i),θ)‖ ≤ C := by
  obtain ⟨c,hc,_,_,η,hη,hreserve⟩ := PulseWindowReserve.exists_uniform_reserves m
  have hb (j : ℕ) : ∃ C > (0:ℝ), ∀ z ∈ guard (V := V) (m := m) c η,
      ‖iteratedFDeriv ℝ j model z‖ ≤ C := by
    have cont : ContinuousOn (iteratedFDeriv ℝ j model) (guard (V := V) (m := m) c η) := by
      intro z hz
      exact ((smoothModel (guard_regular hc hη hz)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,hC⟩ := (compact_guard (V := V) (m := m) c η).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ j model) cont
    exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun z hz => (hC z hz).trans (le_max_right _ _)⟩
  choose B hB hbound using hb
  let C := 1+∑ i ∈ Finset.range (J+1), B i
  have hsum := Finset.sum_nonneg (s := Finset.range (J+1)) (fun i _ => (hB i).le)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro p w v hp hw hv θ j hj
  let τ := 2*Real.pi
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let t := toIcoMod hτ 0 θ
  let b := fun i => w i • v i
  let z : Inputs V m := (p,w,b,t)
  obtain ⟨hgap,_,hden⟩ := hreserve V p w v hp hw hv t
  let K := PulseWindowAcceleration.acceleration p w v t
  have hK : c ≤ ‖K‖ := by simpa [K] using hgap 0 le_rfl
  have hn := hc.trans_le hK
  have hpm : ‖p‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hp; nlinarith [norm_nonneg p]
  have hwm : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hw
  have hbm : ‖b‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases hi : w i = 0
    · simp [b,hi]
    · have hh := (hv i hi).2
      rw [real_inner_self_eq_norm_sq] at hh
      have hvn : ‖v i‖ = 1 := by nlinarith [norm_nonneg (v i)]
      simpa [b,norm_smul,hvn] using hw i
  have ht := toIcoMod_mem_Ico' hτ θ
  have hg : z ∈ guard c η := by
    have hnum : η * ‖K‖ ≤ ‖K‖ + inner ℝ p K := by
      have h : η ≤ 1+inner ℝ p K/‖K‖ := hden
      rw [one_add_div hn.ne'] at h
      simpa using (le_div_iff₀ hn).mp h
    refine ⟨⟨⟨?_,?_,?_,⟨ht.1,ht.2.le⟩⟩,?_⟩,?_⟩
    · simpa [mem_closedBall,dist_zero_right] using hpm.le
    · simpa [mem_closedBall,dist_zero_right] using hwm
    · simpa [mem_closedBall,dist_zero_right] using hbm
    · change c ≤ ‖modelAcceleration z‖
      simpa only [z,b,modelAcceleration_actual,K] using hK
    · change η*‖modelAcceleration z‖ ≤ ‖modelAcceleration z‖+inner ℝ p (modelAcceleration z)
      simpa only [z,b,modelAcceleration_actual,K] using hnum
  let k := toIcoDiv hτ 0 θ
  let a : Inputs V m := (0,0,0,k • τ)
  have heq : (p,w,b,θ) = z+a := by
    simp [z,a,t,k]
  rw [heq,← iteratedFDeriv_comp_add_right j a z]
  have he : (fun y : Inputs V m => model (y+a)) = model := funext (angular_translation k)
  rw [he]
  have hjB := Finset.single_le_sum (fun i _ => (hB i).le)
    (Finset.mem_range.mpr (by omega : j < J+1))
  exact (hbound j z hg).trans (by dsimp [C]; linarith)


/-- A positive-order budget for the raw material tuple pays the real composite
on an open chart. The input contains only the held vector, weights, weighted
weak vectors and unrestricted angle. All orders, including zero, are priced by
the same constant. -/
theorem exists_actual_rotation_budget (J : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ H > (0:ℝ), ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (O : Set X) (_ : IsOpen O) (p : X → V) (w : Fin m → X → ℝ)
      (v : Fin m → X → V) (θ : X → ℝ),
      let raw := fun x : X => (p x,(fun i => w i x),(fun i => w i x • v i x),θ x)
      ContDiffOn ℝ J raw O →
      (∀ x ∈ O, inner ℝ (p x) (p x) = 1 ∧ (∀ i, |w i x| ≤ 1) ∧
        (∀ i, w i x ≠ 0 → inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1)) →
      ∀ x ∈ O, (∀ i, 1 ≤ i → i ≤ J → ‖iteratedFDeriv ℝ i raw x‖ ≤ D^i) →
      ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun y => rotation (p y) (unitDirection
        (PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y) (θ y)))) x‖ ≤ H := by
  obtain ⟨C,hC,hj⟩ := exists_model_jet_ceiling V m J
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(J.factorial:ℝ)*C*D^J,by positivity,?_⟩
  intro X _ _ O hO p w v θ raw hs hval x hx hraw j hjJ
  have hmap : MapsTo raw O regular := by
    intro y hy
    obtain ⟨hp,hw,hv⟩ := hval y hy
    obtain ⟨c,hc,_,_,η,hη,hres⟩ := PulseWindowReserve.exists_uniform_reserves m
    obtain ⟨hgap,_,hden⟩ := hres V (p y) (fun i => w i y) (fun i => v i y) hp hw hv (θ y)
    let K := PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y) (θ y)
    have hk : c ≤ ‖K‖ := by simpa only [K,zero_smul,sub_zero] using hgap 0 le_rfl
    have hpos := hc.trans_le hk
    have hq : 0 < 1+inner ℝ (p y) K/‖K‖ := hη.trans_le hden
    rw [one_add_div hpos.ne'] at hq
    change 0 < ‖modelAcceleration (raw y)‖ ∧
      0 < ‖modelAcceleration (raw y)‖+inner ℝ (p y) (modelAcceleration (raw y))
    simpa only [raw,modelAcceleration_actual,K] using
      (show 0 < ‖K‖ ∧ 0 < ‖K‖+inner ℝ (p y) K from ⟨hpos,(div_pos_iff_of_pos_right hpos).mp hq⟩)
  have houter : ContDiffOn ℝ J model (regular (V := V) (m := m)) :=
    fun z hz => ((smoothModel hz).of_le (by simp)).contDiffWithinAt
  obtain ⟨hp,hw,hv⟩ := hval x hx
  have hs' (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i model regular (raw x)‖ ≤ C := by
    rw [iteratedFDerivWithin_of_isOpen i open_regular (hmap hx)]
    exact hj (p x) (fun l => w l x) (fun l => v l x) hp hw hv (θ x) i (hi.trans hjJ)
  have hr' (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i raw O x‖ ≤ D^i := by
    rw [iteratedFDerivWithin_of_isOpen i hO hx]
    exact hraw i hi (hij.trans hjJ)
  have h := norm_iteratedFDerivWithin_comp_le houter hs (by exact_mod_cast hjJ : (j : ℕ∞ω) ≤ J)
    open_regular.uniqueDiffOn hO.uniqueDiffOn hmap hx hs' hr'
  rw [iteratedFDerivWithin_of_isOpen j hO hx] at h
  have heq : model ∘ raw = fun y => rotation (p y) (unitDirection
      (PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y) (θ y))) := by
    funext y
    simp only [Function.comp_apply,model,raw,modelAcceleration_actual]
  rw [heq] at h
  have hfac : (j.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hjJ
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC.le)
    (pow_le_pow_right₀ hD hjJ) (pow_nonneg hDpos.le _) (by positivity))

#print axioms exists_actual_rotation_budget
#print axioms modelAcceleration_actual
#print axioms exists_model_jet_ceiling
end CriticalEmbedding.Installation.PulseRotationBudget
