import CriticalEmbedding.Installation.PeriodicJointJets
import CriticalEmbedding.Installation.PulseRotationBudget
import CriticalEmbedding.Installation.PulseEnergy

/-! # Uniform finite jets of the actual window pulse integrals

The input is the held vector, weights, weighted weak vectors and amplitude.
In particular no regularity of an unweighted weak vector is imposed at a
zero weight. The output is the literal normal position a L²K together with
the tangent companion H of the same K. A compact raw class pays all joint
jets before any later material field or unrestricted angular reading.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Installation.PulseProfileBudget
open PulsePrimitive PulseCompanion

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ)

abbrev Raw := V × (Fin m → ℝ) × (Fin m → V) × ℝ

variable {V m}

def acceleration (q : Raw V m × ℝ) : V :=
  PulseRotationBudget.modelAcceleration (q.1.1,q.1.2.1,q.1.2.2.1,q.2)

/-- Both entries use one actual acceleration and one literal angular reading. -/
def fields (q : Raw V m × ℝ) : V × ℝ :=
  (q.1.2.2.2 • twicePrimitive (2*Real.pi) (fun θ => acceleration (q.1,θ)) q.2,
    tangentProfile (2*Real.pi) (fun θ => acceleration (q.1,θ)) q.1.2.2.2 q.2)

theorem acceleration_actual (p : V) (w : Fin m → ℝ) (v : Fin m → V) (a θ : ℝ) :
    acceleration ((p,w,(fun i => w i • v i),a),θ) =
      PulseWindowAcceleration.acceleration p w v θ :=
  PulseRotationBudget.modelAcceleration_actual p w v θ

theorem fields_actual (p : V) (w : Fin m → ℝ) (v : Fin m → V) (a θ : ℝ) :
    fields ((p,w,(fun i => w i • v i),a),θ) =
      (a • twicePrimitive (2*Real.pi) (PulseWindowAcceleration.acceleration p w v) θ,
        tangentProfile (2*Real.pi) (PulseWindowAcceleration.acceleration p w v) a θ) := by
  simp only [fields,acceleration_actual]

private theorem acceleration_smooth : ContDiff ℝ ∞ (acceleration (V := V) (m := m)) := by
  unfold acceleration PulseRotationBudget.modelAcceleration
  apply (contDiff_fst.comp contDiff_fst).add
  apply ContDiff.sum
  intro i _
  have hp : ContDiff ℝ ∞ (fun q : Raw V m × ℝ => PulseWindows.profile i q.2) :=
    (PulseWindows.profile_smooth i).comp contDiff_snd
  fun_prop

private theorem acceleration_periodic (u : Raw V m) :
    Function.Periodic (fun θ => acceleration (u,θ)) (2*Real.pi) := by
  intro θ
  simp only [acceleration,PulseRotationBudget.modelAcceleration,PulseWindows.profile_periodic _ θ]

variable [FiniteDimensional ℝ V]

/-- Joint smoothness is derived from the genuine integrals and the raw fields. -/
theorem fields_smooth : ContDiff ℝ ∞ (fields (V := V) (m := m)) := by
  let E := Raw V m
  have hto : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E × ℝ) ∞
      (fun q : E × ℝ => (q.1,q.2)) := contMDiff_fst.prodMk_space contMDiff_snd
  have hfrom : ContMDiff 𝓘(ℝ,E × ℝ) (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : E × ℝ => (q.1,q.2)) :=
    contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  have hk : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ acceleration :=
    acceleration_smooth.contMDiff.comp hto
  have ha : ContDiff ℝ ∞ (fun u : E => u.2.2.2) := by fun_prop
  have hT : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have hu := PulseParameter.twicePrimitive_joint_contMDiff (2*Real.pi) hT acceleration hk
  have hh := PulseEnergy.tangentProfile_joint_contMDiff (2*Real.pi) hT
    acceleration hk (fun u : E => u.2.2.2) ha.contMDiff
  have hu' := (hu.comp hfrom).contDiff
  have hh' := (hh.comp hfrom).contDiff
  exact ((ha.comp contDiff_fst).smul hu').prodMk hh'

omit [FiniteDimensional ℝ V] in
theorem fields_periodic (u : Raw V m) :
    Function.Periodic (fun θ => fields (u,θ)) (2*Real.pi) := by
  have hT : (2*Real.pi : ℝ) ≠ 0 := by positivity
  intro θ
  simp only [fields,twicePrimitive_periodic _ hT _ (acceleration_periodic u) θ,
    tangentProfile_periodic _ hT _ (acceleration_periodic u) _ θ]

variable (V m)

/-- All actual joint derivatives are paid uniformly on the original numerical
class, with no bound on the phase value and no output derivative assumptions. -/
theorem exists_joint_profile_ceiling (J : ℕ) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ u : Raw V m, ‖u‖ ≤ B → ∀ θ : ℝ, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j fields (u,θ)‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := PeriodicJointJets.exists_compact_cylinder_bound
    fields (fields_smooth (V := V) (m := m)) (2*Real.pi) (by positivity)
    fields_periodic (closedBall 0 B) (isCompact_closedBall _ _) J
  refine ⟨C,hC,?_⟩
  intro u hu θ j hj
  exact hbound u (by simpa only [mem_closedBall,dist_zero_right] using hu) θ j hj

/-- Later actual weights, weak directions and amplitude are read together.
Only their weighted raw tuple and its positive jets occur among the inputs. -/
theorem exists_actual_profile_budget (J : ℕ) (B D : ℝ) (hD : 1 ≤ D) :
    ∃ H > (0:ℝ), ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (O : Set X) (_ : IsOpen O) (p : X → V) (w : Fin m → X → ℝ)
      (v : Fin m → X → V) (a θ : X → ℝ),
      let raw := fun x => (p x,(fun i => w i x),(fun i => w i x • v i x),a x)
      ContDiffOn ℝ J (fun x => (raw x,θ x)) O →
      (∀ x ∈ O, ‖raw x‖ ≤ B) →
      ∀ x ∈ O, (∀ i, 1 ≤ i → i ≤ J →
        ‖iteratedFDeriv ℝ i (fun y => (raw y,θ y)) x‖ ≤ D^i) →
      ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun y =>
        (a y • twicePrimitive (2*Real.pi)
          (PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y)) (θ y),
          tangentProfile (2*Real.pi)
          (PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y))
          (a y) (θ y))) x‖ ≤ H := by
  obtain ⟨H,hH,hbound⟩ := PeriodicJointJets.exists_actual_reading_bound
    fields (fields_smooth (V := V) (m := m)) (2*Real.pi) (by positivity)
    fields_periodic (closedBall 0 B) (isCompact_closedBall _ _) J D hD
  refine ⟨H,hH,?_⟩
  intro X _ _ O hO p w v a θ raw hs hval x hx hraw j hj
  have hval' : ∀ y ∈ O, raw y ∈ closedBall 0 B := by
    intro y hy
    simpa only [mem_closedBall,dist_zero_right] using hval y hy
  have h := hbound X O hO raw θ hs hval' x hx hraw j hj
  simpa only [raw,fields_actual] using h

#print axioms acceleration_actual
#print axioms fields_actual
#print axioms fields_smooth
#print axioms fields_periodic
#print axioms exists_joint_profile_ceiling
#print axioms exists_actual_profile_budget

end CriticalEmbedding.Installation.PulseProfileBudget
