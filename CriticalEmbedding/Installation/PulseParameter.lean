import CriticalEmbedding.Installation.PulseCompanion
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Actual slow-parameter regularity of pulse integrals

The same integral operators are smooth on the actual material manifold.
The phase may be any smooth scalar and need not be bounded. These lemmas
preserve a given joint profile; they do not produce the elected section.
-/

noncomputable section
open MeasureTheory Set Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PulsePrimitive

namespace CriticalEmbedding.Installation.PulseParameter

variable {P : Type} {M V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace M] [ChartedSpace P M] [IsManifold 𝓘(ℝ, P) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The normalized period mean is smooth in the same manifold parameter. -/
theorem periodMean_contMDiff (T : ℝ) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ K) :
    ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, V) ∞
      (fun x => periodMean T (fun θ => K (x,θ))) := by
  have hF : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      (fun p : M × ℝ => K (p.1,T*p.2)) :=
    hK.comp (contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd))
  have hI := GlobalEmbedding.Paper.contMDiff_compact_parameter_integral (⊤ : ℕ∞) _ hF
  apply hI.congr
  intro x
  simp only [periodMean, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc]

/-- Evaluate the genuine primitive at a true smooth material phase. -/
theorem periodicPrimitive_contMDiff (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ K)
    (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, V) ∞
      (fun x => periodicPrimitive T (fun θ => K (x,θ)) (φ x)) := by
  have harg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : M × ℝ => (p.1,T*p.2+φ p.1)) :=
    contMDiff_fst.prodMk ((contMDiff_const.mul contMDiff_snd).add (hφ.comp contMDiff_fst))
  have hscalar : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun _ : M × ℝ => T) := contMDiff_const
  have htime : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => p.2) := contMDiff_snd
  have hF : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      (fun p : M × ℝ => T • (p.2 • K (p.1,T*p.2+φ p.1))) :=
    hscalar.smul (htime.smul (hK.comp harg))
  have hI := GlobalEmbedding.Paper.contMDiff_compact_parameter_integral (⊤ : ℕ∞) _ hF
  apply hI.congr
  intro x
  rw [PulsePrimitive.periodicPrimitive_eq_integral T hT]
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc, integral_smul]

/-- Joint regularity retains the actual angular coordinate together with slow data. -/
theorem periodicPrimitive_joint_contMDiff (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ K) :
    ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      (fun q : M × ℝ => PulsePrimitive.periodicPrimitive T (fun θ => K (q.1,θ)) q.2) := by
  have hprod : IsManifold (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ) := inferInstance
  let : ChartedSpace (P × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd P ℝ) (M × ℝ))
  let K' : (M × ℝ) × ℝ → V := fun q => K (q.1.1,q.2)
  have hk' : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, V) ∞ K' :=
    hK.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hk : ContMDiff (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ K' := by
    simpa only [modelWithCornersSelf_prod] using hk'
  have hφ : ContMDiff 𝓘(ℝ, P × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : M × ℝ → ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have : IsManifold 𝓘(ℝ, P × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hprod
  have h := periodicPrimitive_contMDiff T hT K' hk Prod.snd hφ
  simpa only [modelWithCornersSelf_prod] using h

theorem twicePrimitive_joint_contMDiff (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ K) :
    ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      (fun q : M × ℝ => twicePrimitive T (fun θ => K (q.1,θ)) q.2) :=
  periodicPrimitive_joint_contMDiff T hT _ (periodicPrimitive_joint_contMDiff T hT K hK)

#print axioms periodMean_contMDiff
#print axioms periodicPrimitive_contMDiff
#print axioms periodicPrimitive_joint_contMDiff
#print axioms twicePrimitive_joint_contMDiff

end CriticalEmbedding.Installation.PulseParameter
