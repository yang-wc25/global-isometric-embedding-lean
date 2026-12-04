import CriticalEmbedding.Installation.PulseParameter

/-! # Jointly smooth energy and companion from the same pulse acceleration

The slow energy in H5 is produced from the actual primitive of one joint
profile on the material manifold times the angle. Its smoothness is proved
by the same compact integral, not stored as an independent scalar assumption.
-/

noncomputable section
open Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion

namespace CriticalEmbedding.Installation.PulseEnergy

variable {P : Type} {M V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace M] [ChartedSpace P M] [IsManifold 𝓘(ℝ,P) ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem speedSquare_joint_contMDiff (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K) :
    ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : M × ℝ => speedSquare T (fun θ => K (q.1,θ)) q.2) :=
  (contDiff_norm_sq ℝ).contMDiff.comp
    (PulseParameter.periodicPrimitive_joint_contMDiff T hT K hK)

theorem energy_contMDiff (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K) :
    ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ (fun x => energy T (fun θ => K (x,θ))) :=
  PulseParameter.periodMean_contMDiff T _ (speedSquare_joint_contMDiff T hT K hK)

theorem tangentProfile_joint_contMDiff (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K)
    (a : M → ℝ) (ha : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ a) :
    ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : M × ℝ => tangentProfile T (fun θ => K (q.1,θ)) (a q.1) q.2) := by
  let G : M × ℝ → ℝ := fun q => centered T (speedSquare T (fun θ => K (q.1,θ))) q.2
  have hG : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G :=
    (speedSquare_joint_contMDiff T hT K hK).sub
      ((energy_contMDiff T hT K hK).comp contMDiff_fst)
  have hprimitive := PulseParameter.periodicPrimitive_joint_contMDiff T hT G hG
  have hleft : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : M × ℝ => (-1/2 : ℝ)*(a q.1)^2) :=
    contMDiff_const.mul ((ha.comp contMDiff_fst).pow 2)
  convert hleft.mul hprimitive using 1
  funext q
  dsimp only [tangentProfile, G, Pi.mul_apply]
  ring

/-- The same companion may be read at any actual smooth material phase. -/
theorem tangentProfile_contMDiff_at_phase (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K)
    (a φ : M → ℝ) (ha : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ a)
    (hφ : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ φ) :
    ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞
      (fun x => tangentProfile T (fun θ => K (x,θ)) (a x) (φ x)) :=
  (tangentProfile_joint_contMDiff T hT K hK a ha).comp (contMDiff_id.prodMk hφ)

theorem twicePrimitive_contMDiff_at_phase (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K)
    (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ φ) :
    ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,V) ∞
      (fun x => twicePrimitive T (fun θ => K (x,θ)) (φ x)) :=
  (PulseParameter.twicePrimitive_joint_contMDiff T hT K hK).comp (contMDiff_id.prodMk hφ)

#print axioms speedSquare_joint_contMDiff
#print axioms energy_contMDiff
#print axioms tangentProfile_joint_contMDiff
#print axioms tangentProfile_contMDiff_at_phase
#print axioms twicePrimitive_contMDiff_at_phase

end CriticalEmbedding.Installation.PulseEnergy
