import CriticalEmbedding.Installation.PulseCompanion

/-! # Common isometric transport of the actual pulse

At each fixed material point the same linear isometry transports the entire
profile. The literal primitive, its speed, energy and scalar companion are
therefore preserved. No global trivialization of the weak normal is used.
-/

noncomputable section
open MeasureTheory
open scoped Topology
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion

namespace CriticalEmbedding.Installation.PulseTransport

section Normed
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem periodMean_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V) :
    periodMean T (fun θ => L (K θ)) = L (periodMean T K) :=
  L.intervalIntegral_comp_comm (fun t => K (T*t))

theorem unitPrimitive_isometry (L : V →ₗᵢ[ℝ] W) (K : ℝ → V) (θ : ℝ) :
    unitPrimitive (fun t => L (K t)) θ = L (unitPrimitive K θ) := by
  unfold unitPrimitive
  calc
    (∫ t in (0 : ℝ)..1, t • L (K (t+θ))) =
        ∫ t in (0 : ℝ)..1, L (t • K (t+θ)) := by
      congr 1
      funext t
      exact (L.map_smul t (K (t+θ))).symm
    _ = L (∫ t in (0 : ℝ)..1, t • K (t+θ)) := L.intervalIntegral_comp_comm _

theorem periodicPrimitive_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V) (θ : ℝ) :
    periodicPrimitive T (fun t => L (K t)) θ = L (periodicPrimitive T K θ) := by
  unfold periodicPrimitive
  rw [unitPrimitive_isometry]
  exact (L.map_smul _ _).symm

theorem twicePrimitive_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V) (θ : ℝ) :
    twicePrimitive T (fun t => L (K t)) θ = L (twicePrimitive T K θ) := by
  have h : periodicPrimitive T (fun t => L (K t)) =
      fun t => L (periodicPrimitive T K t) :=
    funext (periodicPrimitive_isometry L T K)
  unfold twicePrimitive
  rw [h, periodicPrimitive_isometry]

end Normed

section Inner
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem speedSquare_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V) (θ : ℝ) :
    speedSquare T (fun t => L (K t)) θ = speedSquare T K θ := by
  rw [speedSquare, periodicPrimitive_isometry, L.norm_map]
  rfl

theorem energy_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V) :
    energy T (fun t => L (K t)) = energy T K := by
  have h := funext (speedSquare_isometry L T K)
  unfold energy
  rw [h]

theorem tangentProfile_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V) (a θ : ℝ) :
    tangentProfile T (fun t => L (K t)) a θ = tangentProfile T K a θ := by
  have h := funext (speedSquare_isometry L T K)
  unfold tangentProfile
  rw [h]

theorem velocity_pair_isometry (L : V →ₗᵢ[ℝ] W) (T : ℝ) (K : ℝ → V)
    (θ a b : ℝ) :
    inner ℝ (a • periodicPrimitive T (fun t => L (K t)) θ)
      (b • periodicPrimitive T (fun t => L (K t)) θ) =
    inner ℝ (a • periodicPrimitive T K θ) (b • periodicPrimitive T K θ) := by
  rw [periodicPrimitive_isometry, ← L.map_smul, ← L.map_smul]
  exact L.inner_map_map _ _

end Inner

#print axioms periodicPrimitive_isometry
#print axioms twicePrimitive_isometry
#print axioms energy_isometry
#print axioms tangentProfile_isometry
#print axioms velocity_pair_isometry

end CriticalEmbedding.Installation.PulseTransport
