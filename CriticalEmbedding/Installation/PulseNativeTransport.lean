import CriticalEmbedding.Installation.PulseTransport
import CriticalEmbedding.Installation.NativeNaturality

/-! # Pulse profiles under the actual native normal polar

The old and new maps determine the normal spaces and the polar operator.
An inclusion of the weak fibre is needed only at the displayed material
point; no global normal frame is assumed.
-/

noncomputable section
open Manifold
open scoped ContDiff
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion

namespace CriticalEmbedding.Installation.PulseTransport

variable {n N : ℕ} {M V : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The actual native polar commutes with both primitives and preserves the
same speed energy and scalar companion, for every physical angular period. -/
theorem native_polar_preserves_pulse (F G : M → E N)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (c : E n) (s : {t : ℝ // 0 < t}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E N) F (e.symm (c + (s : ℝ) • y)))
    (hG : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E N) G (e.symm (c + (s : ℝ) • y))) :
    let x := e.symm (c + (s : ℝ) • y)
    let Old := GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ,E n)) F x
    let New := GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ,E n)) G x
    ∀ (_ : ‖New.starProjection - Old.starProjection‖ < 1) (j : V →ₗᵢ[ℝ] Old)
      (T : ℝ) (K : ℝ → V) (a θ : ℝ),
      let Q := fun z : V => nativeChartPolar F G e c s y (j z : E N)
      periodicPrimitive T (fun t => Q (K t)) θ = Q (periodicPrimitive T K θ) ∧
      twicePrimitive T (fun t => Q (K t)) θ = Q (twicePrimitive T K θ) ∧
      energy T (fun t => Q (K t)) = energy T K ∧
      tangentProfile T (fun t => Q (K t)) a θ = tangentProfile T K a θ := by
  intro x Old New hgap j T K a θ Q
  let J : V →ₗᵢ[ℝ] E N := New.subtypeₗᵢ.comp
    ((GlobalEmbedding.NormalPolar.actualNormalPolarEquiv New Old hgap).toLinearIsometry.comp j)
  have hj (z : V) : Q z = J z :=
    nativeChartPolar_apply_normalEquiv F G e he c s y hy hF hG hgap (j z)
  simp_rw [hj]
  exact ⟨periodicPrimitive_isometry J T K θ, twicePrimitive_isometry J T K θ,
    energy_isometry J T K, tangentProfile_isometry J T K a θ⟩

#print axioms native_polar_preserves_pulse

end CriticalEmbedding.Installation.PulseTransport
