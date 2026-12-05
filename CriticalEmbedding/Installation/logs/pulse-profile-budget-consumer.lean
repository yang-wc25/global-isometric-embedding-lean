import CriticalEmbedding.Installation.PulseProfileBudget
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set
open scoped ContDiff Topology
open CriticalEmbedding.Installation
open PulsePrimitive PulseCompanion PulseProfileBudget

namespace PulseProfileBudgetConsumer

abbrev V := EuclideanSpace ℝ (Fin 2)
def p : V := PiLp.single 2 (0:Fin 2) (1:ℝ)
def q : V := PiLp.single 2 (1:Fin 2) (1:ℝ)
def datum : Raw V 1 := (p,(fun _ => 1),(fun _ => q),2)
private def linearAngle : ℝ →L[ℝ] Raw V 1 × ℝ :=
  (0:ℝ →L[ℝ] Raw V 1).prod (ContinuousLinearMap.id ℝ ℝ)
private def raw (b t : ℝ) : Raw V 1 × ℝ := (datum,b+t)

private theorem raw_deriv (b t : ℝ) : HasFDerivAt (raw b) linearAngle t := by
  have h := (linearAngle.hasFDerivAt (x := t)).const_add (datum,b)
  convert h using 1
  funext x
  simp [raw,linearAngle]

theorem genuine_nonzero_window :
    inner ℝ p p = 1 ∧ inner ℝ q q = 1 ∧ inner ℝ p q = 0 ∧
      periodMean (2*Real.pi) (PulseWindowAcceleration.acceleration p (fun _ : Fin 1 => 1)
        (fun _ => q)) = 0 := by
  refine ⟨by simp [p],
    by simp [q],
    by simp [p,q,EuclideanSpace.inner_single_left],?_⟩
  exact PulseWindowAcceleration.acceleration_mean_zero _ _ _ (by simp)

theorem same_integrals_all_orders_offsets (J : ℕ) :
    ∃ H > (0:ℝ), ∀ b t : ℝ, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j (fun s : ℝ =>
        ((2:ℝ) • twicePrimitive (2*Real.pi)
          (PulseWindowAcceleration.acceleration p (fun _ : Fin 1 => 1) (fun _ => q)) (b+s),
          tangentProfile (2*Real.pi)
          (PulseWindowAcceleration.acceleration p (fun _ : Fin 1 => 1) (fun _ => q)) 2 (b+s))) t‖ ≤ H := by
  let D := max 1 ‖linearAngle‖
  obtain ⟨H,hH,price⟩ := exists_actual_profile_budget V 1 J ‖datum‖ D (le_max_left _ _)
  refine ⟨H,hH,?_⟩
  intro b t j hj
  have hs : ContDiffOn ℝ J (raw b) univ := by unfold raw; fun_prop
  have hraw (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ J) : ‖iteratedFDeriv ℝ i (raw b) t‖ ≤ D^i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hdf : fderiv ℝ (raw b) = fun _ => linearAngle := funext (fun s => (raw_deriv b s).fderiv)
    rw [← norm_iteratedFDeriv_fderiv,hdf]
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero,pow_one] using le_max_right (1:ℝ) ‖linearAngle‖
    | succ i =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i),Pi.zero_apply,norm_zero]
      positivity
  have h := price ℝ univ isOpen_univ (fun _ => p) (fun _ _ => 1) (fun _ _ => q)
    (fun _ => 2) (fun x => b+x)
  have he : (fun y : ℝ => ((p,(fun _ : Fin 1 => (1:ℝ)),
      (fun _ : Fin 1 => (1:ℝ) • q),(2:ℝ)),b+y)) = raw b := by
    funext y
    simp [raw,datum]
  dsimp only at h
  rw [he] at h
  exact h hs (by intro x hx; simp [datum]) t (mem_univ _) hraw j hj

theorem zero_weight_does_not_read_unweighted_vector (v z : Fin 1 → V) (a θ : ℝ) :
    (a • twicePrimitive (2*Real.pi) (PulseWindowAcceleration.acceleration p (fun _ => 0) v) θ,
      tangentProfile (2*Real.pi) (PulseWindowAcceleration.acceleration p (fun _ => 0) v) a θ) =
    (a • twicePrimitive (2*Real.pi) (PulseWindowAcceleration.acceleration p (fun _ => 0) z) θ,
      tangentProfile (2*Real.pi) (PulseWindowAcceleration.acceleration p (fun _ => 0) z) a θ) := by
  rw [← fields_actual p (fun _ => 0) v a θ,← fields_actual p (fun _ => 0) z a θ]
  simp only [zero_smul]

#print axioms genuine_nonzero_window
#print axioms same_integrals_all_orders_offsets
#print axioms zero_weight_does_not_read_unweighted_vector

end PulseProfileBudgetConsumer
