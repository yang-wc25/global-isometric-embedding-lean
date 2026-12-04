import CriticalEmbedding.Installation.PulsePrimitiveBounds

/-! # Actual old-row readings commute with the pulse integrals

Isometric frame transport preserves the energy, but a Hessian row is a
general continuous linear functional. Its scalar periodic primitive is
exactly the reading of the vector primitive. The small old-row budget can
therefore be integrated directly, without the norm of the entire old Hessian.
-/

noncomputable section
open MeasureTheory
open scoped Topology
open CriticalEmbedding.Installation.PulsePrimitive

namespace CriticalEmbedding.Installation.PulseLinearTransport

section Normed
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem unitPrimitive_clm (L : V →L[ℝ] W) (K : ℝ → V) (hK : Continuous K) (θ : ℝ) :
    unitPrimitive (fun t => L (K t)) θ = L (unitPrimitive K θ) := by
  unfold unitPrimitive
  calc
    (∫ t in (0:ℝ)..1, t • L (K (t+θ))) =
        ∫ t in (0:ℝ)..1, L (t • K (t+θ)) := by
      congr 1
      funext t
      exact (L.map_smul t (K (t+θ))).symm
    _ = L (∫ t in (0:ℝ)..1, t • K (t+θ)) :=
      L.intervalIntegral_comp_comm
        ((continuous_id.smul (hK.comp (continuous_id.add continuous_const))).intervalIntegrable _ _)

theorem periodicPrimitive_clm (L : V →L[ℝ] W) (T : ℝ) (K : ℝ → V)
    (hK : Continuous K) (θ : ℝ) :
    periodicPrimitive T (fun t => L (K t)) θ = L (periodicPrimitive T K θ) := by
  unfold periodicPrimitive
  rw [unitPrimitive_clm L (fun t => K (T*t))
    (hK.comp (continuous_const.mul continuous_id))]
  exact (L.map_smul _ _).symm

theorem twicePrimitive_clm (L : V →L[ℝ] W) (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hp : Function.Periodic K T) (θ : ℝ) :
    twicePrimitive T (fun t => L (K t)) θ = L (twicePrimitive T K θ) := by
  have he : periodicPrimitive T (fun t => L (K t)) =
      fun t => L (periodicPrimitive T K t) := funext (periodicPrimitive_clm L T K hK)
  unfold twicePrimitive
  rw [he,periodicPrimitive_clm L T (periodicPrimitive T K)
    (periodicPrimitive_continuous T hT K hK hp)]

end Normed

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem inner_twicePrimitive (v : V) (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hp : Function.Periodic K T) (θ : ℝ) :
    inner ℝ v (twicePrimitive T K θ) = twicePrimitive T (fun t => inner ℝ v (K t)) θ :=
  (twicePrimitive_clm (innerSL ℝ v) T hT K hK hp θ).symm

/-- The price involves the actual contracted old row on K, not ‖v‖ times
the whole acceleration. It is uniform over all real angular readings. -/
theorem inner_twicePrimitive_bound (v : V) (T B : ℝ) (hT : T ≠ 0) (hB : 0 ≤ B)
    (K : ℝ → V) (hK : Continuous K) (hp : Function.Periodic K T)
    (hb : ∀ t, |inner ℝ v (K t)| ≤ B) (θ : ℝ) :
    |inner ℝ v (twicePrimitive T K θ)| ≤ |T|^2*B := by
  rw [inner_twicePrimitive v T hT K hK hp]
  simpa only [Real.norm_eq_abs] using
    PulsePrimitiveBounds.twicePrimitive_norm_le T B hB (fun t => inner ℝ v (K t))
      (fun t => by simpa only [Real.norm_eq_abs] using hb t) θ

end Inner

#print axioms unitPrimitive_clm
#print axioms periodicPrimitive_clm
#print axioms twicePrimitive_clm
#print axioms inner_twicePrimitive
#print axioms inner_twicePrimitive_bound

end CriticalEmbedding.Installation.PulseLinearTransport
