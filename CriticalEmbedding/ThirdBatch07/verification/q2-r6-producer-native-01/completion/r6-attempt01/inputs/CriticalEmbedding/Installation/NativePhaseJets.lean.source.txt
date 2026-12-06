import CriticalEmbedding.Installation.Bridges
import Initialization.Geometry.CenteredRescaling
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Actual native phase jets and uniform bounds for periodic profiles

The fast angle retains the whole physical potential, including its
base value. Its positive derivatives have the exact centered dilation
factors. A smooth periodic function of this angle has bounded jets
through every fixed grade, uniformly in the scale and starting angle.
-/

noncomputable section
open Set Function Manifold
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Installation

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The literal angle φ(c+sy)/s. There is no subtraction of the base value. -/
def nativePhase (φ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) (y : X) : ℝ :=
  (s : ℝ)⁻¹ • φ (c + (s : ℝ) • y)

theorem nativePhase_at_zero (φ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) :
    nativePhase φ c s 0 = φ c / (s : ℝ) := by simp [nativePhase, div_eq_inv_mul]

theorem fderiv_nativePhase (φ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) (y : X)
    (hφ : DifferentiableAt ℝ φ (c + (s : ℝ) • y)) :
    fderiv ℝ (nativePhase φ c s) y = fderiv ℝ φ (c + (s : ℝ) • y) := by
  have hd : HasFDerivAt (fun z : X => c + (s : ℝ) • z) ((s : ℝ) • ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id y).const_smul (s : ℝ)).const_add c
  have h := ((hφ.hasFDerivAt.comp y hd).const_smul (s : ℝ)⁻¹).fderiv
  change fderiv ℝ (nativePhase φ c s) y = _ at h
  rw [h]
  ext v
  simp [smul_smul, s.property.ne']

theorem iteratedFDeriv_nativePhase_succ (φ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) (k : ℕ)
    (y : X) (hφ : ContDiffAt ℝ (k + 1 : ℕ) φ (c + (s : ℝ) • y)) :
    iteratedFDeriv ℝ (k+1) (nativePhase φ c s) y =
      (s : ℝ)^k • iteratedFDeriv ℝ (k+1) φ (c + (s : ℝ) • y) := by
  have ha : ContDiffAt ℝ (k+1 : ℕ) (fun q : X => c + (s : ℝ) • q) y :=
    contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
  have hf := ContDiffAt.fun_comp (g := φ) (f := fun q : X => c + (s : ℝ) • q) y hφ ha
  have h := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling φ c
    (inv_ne_zero s.property.ne') (k+1) y
  simp only [inv_inv] at h
  unfold nativePhase
  rw [iteratedFDeriv_const_smul_apply' hf, h, smul_smul, pow_succ',
    ← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]

/-- Translating by a period preserves the full iterated tensor, so its
continuous range is compact. One ceiling covers all orders up to J. -/
theorem exists_periodic_profile_jet_ceiling (p : ℝ → V) (hp : ContDiff ℝ ∞ p)
    {period : ℝ} (ht : period ≠ 0) (hper : Periodic p period) (J : ℕ) :
    ∃ P > (0 : ℝ), ∀ j ≤ J, ∀ angle : ℝ, ‖iteratedFDeriv ℝ j p angle‖ ≤ P := by
  have each (j : ℕ) : ∃ P > (0 : ℝ), ∀ angle : ℝ, ‖iteratedFDeriv ℝ j p angle‖ ≤ P := by
    have hpjet : Periodic (iteratedFDeriv ℝ j p) period := by
      intro x
      rw [← iteratedFDeriv_comp_add_right]
      exact congrArg (fun f : ℝ → V => iteratedFDeriv ℝ j f x) (funext hper)
    have hcompact := hpjet.compact_of_continuous ht (hp.continuous_iteratedFDeriv (by simp))
    obtain ⟨C, hC, hbound⟩ := hcompact.isBounded.exists_pos_norm_le
    exact ⟨C, hC, fun angle => hbound _ ⟨angle, rfl⟩⟩
  choose C hC hbound using each
  let P := 1 + ∑ i ∈ Finset.range (J+1), C i
  have hsum : 0 ≤ ∑ i ∈ Finset.range (J+1), C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨P, by dsimp [P]; linarith, ?_⟩
  intro j hj a
  have h := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_range.mpr (by omega : j < J+1))
  exact (hbound j a).trans (by dsimp [P]; linarith)

/-- Upper bounds for the positive phase jets use only positive-order
derivative bounds of the physical potential on its compact block. -/
theorem exists_nativePhase_positive_jet_ceiling (φ : X → ℝ) {K O : Set X}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hφ : ContDiffOn ℝ ∞ φ O) (J : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (y : X), c + (s : ℝ) • y ∈ K → ∀ j, 1 ≤ j → j ≤ J →
        ‖iteratedFDeriv ℝ j (nativePhase φ c s) y‖ ≤ D^j := by
  obtain ⟨A, hA, hb⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds hK hO hKO φ hφ
  let D := 1 + ∑ i ∈ Finset.range J, A (i+1)
  have hsum : 0 ≤ ∑ i ∈ Finset.range J, A (i+1) := Finset.sum_nonneg fun i _ => hA _
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨D, hD, ?_⟩
  intro c s hs y hy j hj hjJ
  cases j with
  | zero => omega
  | succ k =>
    have hf := (hφ.contDiffAt (hO.mem_nhds (hKO hy))).of_le (m := ((k+1 : ℕ) : ℕ∞ω)) (by simp)
    rw [iteratedFDeriv_nativePhase_succ φ c s k y hf, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg s.property.le _)]
    have hsingle := Finset.single_le_sum (fun i _ => hA (i+1)) (Finset.mem_range.mpr (by omega : k < J))
    calc
      _ ≤ A (k+1) := (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs)).trans (hb _ _ hy)
      _ ≤ D := by dsimp [D]; linarith
      _ ≤ D^(k+1) := le_self_pow₀ hD (Nat.succ_ne_zero _)

/-- A physical compact block and a fixed smooth periodic profile determine
one constant for all smaller scales and all translations of the angle. -/
theorem exists_native_periodic_profile_jet_bound (φ : X → ℝ) {K O : Set X}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hφ : ContDiffOn ℝ ∞ φ O)
    (p : ℝ → V) (hp : ContDiff ℝ ∞ p) {period : ℝ} (ht : period ≠ 0) (hper : Periodic p period) (J : ℕ) :
    ∃ C > (0 : ℝ), ∀ (angle : ℝ) (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ y : X, c + (s : ℝ) • y ∈ K → ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (fun z => p (angle + nativePhase φ c s z)) y‖ ≤ C := by
  obtain ⟨P, hP, hpjet⟩ := exists_periodic_profile_jet_ceiling p hp ht hper J
  obtain ⟨D, hD, hphase⟩ := exists_nativePhase_positive_jet_ceiling φ hK hO hKO hφ J
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(J.factorial : ℝ) * P * D^J, by positivity, ?_⟩
  intro angle c s hs y hy j hj
  let aff := fun q : X => c + (s : ℝ) • q
  let U := aff ⁻¹' O
  have ha : ContDiff ℝ ∞ aff := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hu : IsOpen U := hO.preimage ha.continuous
  have hyU : y ∈ U := hKO hy
  have hf : ContDiffOn ℝ ∞ (nativePhase φ c s) U :=
    (contDiffOn_const (c := (s : ℝ)⁻¹)).smul (hφ.comp ha.contDiffOn (fun _ h => h))
  let outer := fun t : ℝ => p (angle + t)
  have hg : ContDiff ℝ ∞ outer := hp.comp (contDiff_const.add contDiff_id)
  have houter (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i outer univ (nativePhase φ c s y)‖ ≤ P := by
    rw [iteratedFDerivWithin_univ, show outer = (fun t => p (angle+t)) from rfl, iteratedFDeriv_comp_add_left]
    exact hpjet i (hi.trans hj) _
  have hinner (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i (nativePhase φ c s) U y‖ ≤ D^i := by
    rw [iteratedFDerivWithin_of_isOpen i hu hyU]
    exact hphase c s hs y hy i hi (hij.trans hj)
  have h := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hf (by simp : (j : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hu.uniqueDiffOn (fun _ _ => mem_univ _) hyU houter hinner
  rw [iteratedFDerivWithin_of_isOpen j hu hyU] at h
  have hfac : (j.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hj
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hP.le)
    (pow_le_pow_right₀ hD hj) (pow_nonneg hDpos.le _) (by positivity))

/-- A fixed finite real Fourier profile with signed integer harmonics and
a separate angular offset and two real amplitudes for each harmonic. -/
def finiteRealFourierProfile {ι : Type*} (modes : Finset ι) (m : ι → ℤ) (offset A B : ι → ℝ)
    (angle : ℝ) : ℝ :=
  ∑ i ∈ modes, (A i * Real.cos ((m i : ℝ)*angle + offset i) +
    B i * Real.sin ((m i : ℝ)*angle + offset i))

theorem exists_native_finiteFourier_jet_bound {ι : Type*} (modes : Finset ι)
    (m : ι → ℤ) (offset A B : ι → ℝ) (φ : X → ℝ) {K O : Set X}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hφ : ContDiffOn ℝ ∞ φ O) (J : ℕ) :
    ∃ C > (0 : ℝ), ∀ (angle : ℝ) (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ y : X, c + (s : ℝ) • y ∈ K → ∀ j ≤ J, ‖iteratedFDeriv ℝ j
        (fun z => finiteRealFourierProfile modes m offset A B (angle + nativePhase φ c s z)) y‖ ≤ C := by
  apply exists_native_periodic_profile_jet_bound φ hK hO hKO hφ _ _ (period := 2 * Real.pi)
    (by positivity)
  · intro t
    unfold finiteRealFourierProfile
    apply Finset.sum_congr rfl
    intro i _
    have heq : (m i : ℝ) * (t + 2 * Real.pi) + offset i =
        ((m i : ℝ)*t + offset i) + (m i : ℝ)*(2 * Real.pi) := by ring
    simp only [heq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · unfold finiteRealFourierProfile
    fun_prop

/-- The sine mode used by a tangent primitive. Its angle is smooth on the
actual native window, and every native weight at most one uses a common
price chosen before the angle, the two scales and the window. -/
theorem exists_native_sin_weightedJetBound (φ : X → ℝ) {K O : Set X}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hφ : ContDiffOn ℝ ∞ φ O) (J : ℕ) :
    ∃ C > (0 : ℝ), ∀ (angle : ℝ) (c : X) (s r : {t : ℝ // 0 < t}),
      (s : ℝ) ≤ 1 → (r : ℝ) ≤ 1 → ∀ U : Set X, (∀ y ∈ U, c + (s : ℝ) • y ∈ K) →
        ContDiffOn ℝ ∞ (fun z => angle + nativePhase φ c s z) U ∧
          WeightedJetBound J r U (fun z => Real.sin (angle + nativePhase φ c s z)) C := by
  obtain ⟨C, hC, hb⟩ := exists_native_periodic_profile_jet_bound φ hK hO hKO hφ Real.sin
    Real.contDiff_sin (period := 2 * Real.pi) (by positivity) Real.sin_periodic J
  refine ⟨C, hC, ?_⟩
  intro angle c s r hs hr U hU
  have ha : ContDiff ℝ ∞ (fun y : X => c + (s : ℝ) • y) :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  refine ⟨contDiffOn_const.add ((contDiffOn_const (c := (s : ℝ)⁻¹)).smul
    (hφ.comp ha.contDiffOn (fun y hy => hKO (hU y hy)))), hC.le, ?_⟩
  intro j hj y hy
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.le hr)).trans
    (hb angle c s hs y (hU y hy) j hj)

/-- A smooth scalar potential on the manifold gives the physical input on
every genuine maximal inverse chart. Only its restriction to the compact
physical block contributes to the resulting finite Fourier price. -/
theorem exists_maximalChart_native_fourier_jet_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ φ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ M)
    (K : Set X) (hK : IsCompact K) (hKe : K ⊆ e.target)
    {ι : Type*} (modes : Finset ι) (m : ι → ℤ) (offset A B : ι → ℝ) (J : ℕ) :
    ∃ C > (0 : ℝ), ∀ (angle : ℝ) (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ y : X, c + (s : ℝ) • y ∈ K → ∀ j ≤ J, ‖iteratedFDeriv ℝ j
        (fun z => finiteRealFourierProfile modes m offset A B
          (angle + nativePhase (φ ∘ (e.symm : X → M)) c s z)) y‖ ≤ C := by
  have hchart (z : X) (hz : z ∈ e.target) : ContDiffAt ℝ ∞ (φ ∘ (e.symm : X → M)) z :=
    ((hφ (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt
  exact exists_native_finiteFourier_jet_bound modes m offset A B _ hK e.open_target hKe
    (fun z hz => (hchart z hz).contDiffWithinAt) J

#print axioms nativePhase_at_zero
#print axioms fderiv_nativePhase
#print axioms iteratedFDeriv_nativePhase_succ
#print axioms exists_periodic_profile_jet_ceiling
#print axioms exists_nativePhase_positive_jet_ceiling
#print axioms exists_native_periodic_profile_jet_bound
#print axioms exists_native_finiteFourier_jet_bound

#print axioms exists_native_sin_weightedJetBound
#print axioms exists_maximalChart_native_fourier_jet_bound

end CriticalEmbedding.Installation
