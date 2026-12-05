import CriticalEmbedding.Installation.PulseNativeProfileJets
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set
open scoped ContDiff Topology
open CriticalEmbedding.Installation
open PulseNativeProfileJets NativeAccelerationJets DonorGramJets

namespace PulseNativeProfileJetsConsumer

abbrev V := EuclideanSpace ℝ (Fin 2)
def p : V := PiLp.single 2 (0:Fin 2) (1:ℝ)
def q : V := PiLp.single 2 (1:Fin 2) (1:ℝ)
def data : PulseProfileBudget.Raw V 1 := (p,(fun _ => 1),(fun _ => q),2)
def potential (x : ℝ) : ℝ := x^2+1

theorem physical_window_nonempty (c : ℝ) (s : {r : ℝ // 0 < r}) :
    ({y : ℝ | c+(s:ℝ)*y ∈ Ioo (-1:ℝ) 1} : Set ℝ).Nonempty := by
  refine ⟨-c/(s:ℝ),?_⟩
  have hz : c+(s:ℝ)*(-c/(s:ℝ)) = 0 := by
    field_simp [s.property.ne']
    ring
  change c+(s:ℝ)*(-c/(s:ℝ)) ∈ Ioo (-1:ℝ) 1
  rw [hz]
  norm_num

theorem actual_pair_all_widths (J : ℕ) : ∃ H > (0:ℝ),
    ∀ (c : ℝ) (s r : {t : ℝ // 0 < t}), (s:ℝ) ≤ 1 → (s:ℝ) ≤ r → ∀ angle : ℝ,
      let O := {y : ℝ | c+(s:ℝ)*y ∈ Ioo (-1:ℝ) 1}
      JetBudget J nativeScale O O
        (nativeFields (fun _ => p) (fun _ : Fin 1 => fun _ => (1:ℝ))
          (fun _ => fun _ => q) (fun _ => 2) potential c s angle) H := by
  have hp : ContDiff ℝ ∞ potential := by unfold potential; fun_prop
  obtain ⟨H,hH,price⟩ := exists_native_profile_budget (V := V) (m := 1)
    potential (K := Icc (-1:ℝ) 1) (Ω := univ) isCompact_Icc isOpen_univ
    (subset_univ _) hp.contDiffOn J ‖data‖
  refine ⟨H,hH,?_⟩
  intro c s r hs hsr angle O
  have hb : WeightedJetBound J r ((fun y : ℝ => c+(s:ℝ) • y) '' O)
      (fun _ : ℝ => data) ‖data‖ := by
    refine ⟨norm_nonneg _,?_⟩
    intro j hj y hy
    cases j with
    | zero => simp
    | succ j =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,norm_zero,mul_zero]
      exact norm_nonneg _
  have rawEq : (fun x : ℝ => (p,(fun _ : Fin 1 => (1:ℝ)),
      (fun _ : Fin 1 => (1:ℝ) • q),(2:ℝ))) = (fun _ : ℝ => data) := by
    funext x
    simp [data]
  have h := price c s r hs hsr O O (Subset.refl O) (fun _ => p)
    (fun _ : Fin 1 => fun _ => 1) (fun _ => fun _ => q) (fun _ => 2)
  dsimp only at h
  rw [rawEq] at h
  exact h contDiffOn_const (fun y hy => ⟨hy.1.le,hy.2.le⟩) hb angle

theorem literal_pair_keeps_same_acceleration (c y angle : ℝ) (s : {r : ℝ // 0 < r}) :
    nativeFields (fun _ => p) (fun _ : Fin 1 => fun _ => (1:ℝ))
      (fun _ => fun _ => q) (fun _ => 2) potential c s angle y =
    ((2:ℝ) • PulsePrimitive.twicePrimitive (2*Real.pi)
      (PulseWindowAcceleration.acceleration p (fun _ : Fin 1 => 1) (fun _ => q))
      (angle+nativePhase potential c s y),
      PulseCompanion.tangentProfile (2*Real.pi)
      (PulseWindowAcceleration.acceleration p (fun _ : Fin 1 => 1) (fun _ => q))
      2 (angle+nativePhase potential c s y)) := by
  exact nativeFields_actual _ _ _ _ _ _ _ _ _

#print axioms physical_window_nonempty
#print axioms actual_pair_all_widths
#print axioms literal_pair_keeps_same_acceleration

end PulseNativeProfileJetsConsumer
