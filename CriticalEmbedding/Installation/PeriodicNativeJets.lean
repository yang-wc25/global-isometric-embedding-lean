import CriticalEmbedding.Installation.PeriodicJointJets
import CriticalEmbedding.Installation.NativePhaseJets
import CriticalEmbedding.Installation.NativeJointFrameJets

/-! # Native readings of an actual periodic joint field

The physical potential is divided by the same positive width as the native
chart. Its positive native derivatives are bounded before the width; its
value is unrestricted. Material fields are paid by their physical weighted
jets at a previous width. This prevents a spurious uniform bound for the
unscaled physical derivative of phi/r.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.PeriodicNativeJets

variable {X E W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same joint profile has one finite native price before the chart
center, both widths, material field, observed set and angular offset. -/
theorem exists_native_field_ceiling (f : E × ℝ → W) (hf : ContDiff ℝ ∞ f)
    (T : ℝ) (hT : 0 < T) (hp : ∀ u, Function.Periodic (fun θ => f (u,θ)) T)
    (Q : Set E) (hQ : IsCompact Q) (φ : X → ℝ) {K Ω : Set X}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (J : ℕ) (R : ℝ) :
    ∃ H > (0:ℝ), ∀ (c : X) (s r : {t : ℝ // 0 < t}),
      (s:ℝ) ≤ 1 → (s:ℝ) ≤ r → ∀ (S : Set X) (u : X → E),
      ContDiffOn ℝ ∞ u Ω →
      (∀ y ∈ S, c+(s:ℝ) • y ∈ K ∧ u (c+(s:ℝ) • y) ∈ Q) →
      (∀ i ≤ J, ∀ y ∈ S,
        (r:ℝ)^i*‖iteratedFDeriv ℝ i u (c+(s:ℝ) • y)‖ ≤ R) →
      ∀ angle : ℝ, ∀ y ∈ S, ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j
          (fun z => f (u (c+(s:ℝ) • z),angle+nativePhase φ c s z)) y‖ ≤ H := by
  obtain ⟨C,hC,houter⟩ := PeriodicJointJets.exists_compact_cylinder_bound f hf T hT hp Q hQ J
  obtain ⟨A,hA,hphase⟩ := exists_nativePhase_positive_jet_ceiling φ hK hΩ hKΩ hφ J
  let D := max R A
  have hD : 1 ≤ D := hA.trans (le_max_right _ _)
  have hRD : R ≤ D := le_max_left _ _
  have hAD : A ≤ D := le_max_right _ _
  refine ⟨(J.factorial:ℝ)*C*D^J,by positivity,?_⟩
  intro c s r hs hsr S u hu hbuf hbudget angle y hy j hj
  let point : X → X := fun z => c+(s:ℝ) • z
  let raw : X → E × ℝ := fun z => (u (point z),angle+nativePhase φ c s z)
  have hpt : ContDiff ℝ ∞ point := by dsimp [point]; fun_prop
  have hyΩ : point y ∈ Ω := hKΩ (hbuf y hy).1
  have hua : ContDiffAt ℝ ∞ (fun z => u (point z)) y :=
    (hu.contDiffAt (hΩ.mem_nhds hyΩ)).comp y hpt.contDiffAt
  have hpa : ContDiffAt ℝ ∞ (nativePhase φ c s) y :=
    ((hφ.contDiffAt (hΩ.mem_nhds hyΩ)).comp y hpt.contDiffAt).const_smul ((s:ℝ)⁻¹)
  have hta : ContDiffAt ℝ ∞ (fun z => angle+nativePhase φ c s z) y :=
    contDiffAt_const.add hpa
  have hr (i : ℕ) (hi : 1 ≤ i) (hiJ : i ≤ J) :
      ‖iteratedFDeriv ℝ i raw y‖ ≤ D^i := by
    have hup : ‖iteratedFDeriv ℝ i (fun z => u (point z)) y‖ ≤ D^i := by
      have he := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling u c
        (inv_ne_zero s.property.ne') i y
      simp only [inv_inv] at he
      rw [he,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
      calc
        _ ≤ (r:ℝ)^i*‖iteratedFDeriv ℝ i u (point y)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr i) (norm_nonneg _)
        _ ≤ R := hbudget i hiJ y hy
        _ ≤ D := hRD
        _ ≤ D^i := le_self_pow₀ hD (by omega)
    have htp : ‖iteratedFDeriv ℝ i (fun z => angle+nativePhase φ c s z) y‖ ≤ D^i := by
      rw [fun_iteratedFDeriv_add_apply contDiffAt_const (hpa.of_le (by simp)),
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0),Pi.zero_apply,zero_add]
      exact (hphase c s hs y (hbuf y hy).1 i hi hiJ).trans
        (pow_le_pow_left₀ (zero_le_one.trans hA) hAD i)
    rw [iteratedFDeriv_prodMk hua hta (by simp)]
    apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (zero_le_one.trans hD) _)
    intro v
    rw [ContinuousMultilinearMap.prod_apply,Prod.norm_mk]
    apply max_le
    · exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hup (by positivity))
    · exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right htp (by positivity))
  have h := NativeJointFrameJets.local_comp_bound j f raw y C D
    (hf.contDiffAt.of_le (by simp)) ((hua.prodMk hta).of_le (by simp))
    (fun i hi => houter (u (point y)) (hbuf y hy).2 (angle+nativePhase φ c s y) i (hi.trans hj))
    (fun i hi hij => hr i hi (hij.trans hj))
  have hfac : (j.factorial:ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hj
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC.le)
    (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _) (by positivity))

#print axioms exists_native_field_ceiling

end CriticalEmbedding.Installation.PeriodicNativeJets
