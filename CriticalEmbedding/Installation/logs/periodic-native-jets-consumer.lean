import CriticalEmbedding.Installation.PeriodicNativeJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set
open scoped ContDiff Topology
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.PeriodicNativeJets

namespace PeriodicNativeJetsConsumer

def model (z : ℝ × ℝ) : ℝ := (1+z.1^2)*Real.sin z.2
def potential (x : ℝ) : ℝ := x^2+1

private theorem model_smooth : ContDiff ℝ ∞ model := by unfold model; fun_prop
private theorem potential_smooth : ContDiff ℝ ∞ potential := by unfold potential; fun_prop
private theorem model_periodic (u : ℝ) :
    Function.Periodic (fun θ => model (u,θ)) (2*Real.pi) := by
  intro θ
  simp only [model,Real.sin_add_two_pi]

private theorem identity_jets (i : ℕ) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖iteratedFDeriv ℝ i (id : ℝ → ℝ) x‖ ≤ 1 := by
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero,id_eq,Real.norm_eq_abs,abs_le,mem_Icc] using hx
  | succ i =>
    have hd : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ :=
      funext (fun _ => fderiv_id)
    rw [← norm_iteratedFDeriv_fderiv,hd]
    cases i with
    | zero => simp
    | succ i => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]

/-- The same finite price applies on actual nonempty physical intervals at
all native widths; the base phase contains 1/s and is never bounded. -/
theorem actual_nonlinear_native_readings (J : ℕ) :
    ∃ H > (0:ℝ), ∀ (c : ℝ) (s : {r : ℝ // 0 < r}), (s:ℝ) ≤ 1 →
      ∀ angle y : ℝ, c+(s:ℝ)*y ∈ Icc (-1:ℝ) 1 → ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (fun z : ℝ =>
          model (c+(s:ℝ)*z,angle+nativePhase potential c s z)) y‖ ≤ H := by
  obtain ⟨H,hH,price⟩ := exists_native_field_ceiling model model_smooth
    (2*Real.pi) (by positivity) model_periodic (Icc (-1:ℝ) 1) isCompact_Icc
    potential (K := Icc (-1:ℝ) 1) (Ω := univ) isCompact_Icc isOpen_univ
    (subset_univ _) potential_smooth.contDiffOn J 1
  refine ⟨H,hH,?_⟩
  intro c s hs angle y hy j hj
  let S : Set ℝ := {z | c+(s:ℝ)*z ∈ Icc (-1:ℝ) 1}
  have hbuf : ∀ z ∈ S, c+(s:ℝ) • z ∈ Icc (-1:ℝ) 1 ∧
      (id : ℝ → ℝ) (c+(s:ℝ) • z) ∈ Icc (-1:ℝ) 1 := by
    intro z hz
    exact ⟨hz,hz⟩
  have hb : ∀ i ≤ J, ∀ z ∈ S,
      (1:ℝ)^i*‖iteratedFDeriv ℝ i (id : ℝ → ℝ) (c+(s:ℝ) • z)‖ ≤ 1 := by
    intro i hi z hz
    simpa only [one_pow,one_mul] using identity_jets i (c+(s:ℝ) • z) hz
  exact price c s ⟨1,by norm_num⟩ hs hs S id contDiff_id.contDiffOn hbuf hb angle y hy j hj

theorem unbounded_base_phase (s : {r : ℝ // 0 < r}) :
    nativePhase potential 0 s 0 = (s:ℝ)⁻¹ := by simp [nativePhase,potential]

theorem actual_first_native_derivative (s : {r : ℝ // 0 < r}) :
    deriv (nativePhase potential 0 s) 1 = 2*(s:ℝ) := by
  have h := ((((hasDerivAt_id (1:ℝ)).const_mul (s:ℝ)).pow 2).add_const 1).const_mul ((s:ℝ)⁻¹)
  simp only [Pi.pow_apply,id_eq] at h
  have hg : (fun y : ℝ => (s:ℝ)⁻¹*(((s:ℝ)*y)^2+1)) = nativePhase potential 0 s := by
    funext y
    simp [nativePhase,potential]
  rw [hg] at h
  rw [h.deriv]
  field_simp [s.property.ne']
  norm_num [mul_comm]

#print axioms actual_nonlinear_native_readings
#print axioms unbounded_base_phase
#print axioms actual_first_native_derivative

end PeriodicNativeJetsConsumer
