import CriticalEmbedding.SignedPencils.P03.WeakNormalFamily
import CriticalEmbedding.ThirdBatch06.ContractionCoordinates
import CriticalEmbedding.Installation.CoefficientSphereRotation
import CriticalEmbedding.Stress.FourHarmonicReadings
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cubic contractions on the actual four-slot coefficient spheres

For each group and each real weak component, expand a prescribed
contraction table in the masked cubic columns at the marked pair. For a
fixed label all groups use a single coefficient variation. Realize it by
the coefficient rotation of the installation in its four-slot energy
coordinates. At the mark the value evaluation has zero first variation.
-/

noncomputable section
open CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 CriticalEmbedding.NewBatch06
open scoped BigOperators Matrix

namespace CriticalEmbedding.SignedPencils.P03

variable {X E G J κ : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype G] [Fintype J]

/-- In position-first order, the column at the label β consists of
Q_c(β,b_ν) Q_a(β,β). -/
def markedCubicColumn (Q : κ → LinearMap.BilinForm ℝ X) (b : Fin 2 → X) (β : X) :
    Fin 2 → Matrix κ κ ℝ :=
  fun ν c a => Q c β (b ν) * Q a β β

/-- A spanning discrete cubic minor at each elected group and independence
of its actual joint weak readings suffice to prescribe all three
alternating and the symmetric table. Each coefficient is a genuine
Installation rotation at its prescribed energy on the entire path. -/
theorem exists_fixed_value_cubic_rotation
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (u : G → X) (b : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)))
    (hspan : ∀ g, Submodule.span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) = ⊤)
    (T : J → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (θ : J → Real.Angle) (R : J → ℝ) (hR : ∀ j, 0 < R j)
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (henergy : ∀ j, (∑ i : Fin 4, ‖A j (EuclideanSpace.single i 1)‖ ^ 2) = (R j) ^ 2)
    (hrank : ∀ j, mask j ≠ 0 → 3 ≤ Module.finrank ℝ (A j).range)
    (Ar Ai Ji Sr : G → Matrix κ κ ℝ)
    (ha : ∀ g, (Ar g).transpose = -(Ar g)) (hb : ∀ g, (Ai g).transpose = -(Ai g))
    (hj : ∀ g, (Ji g).transpose = -(Ji g)) (hs : ∀ g, (Sr g).transpose = Sr g) :
    ∃ H : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      let P := fun j => coefficientSpherePath (R j) (A j) (H j)
      let x := fun j => T j (fourHarmonicColumn (θ j))
      let dx := fun j => T j (fourHarmonicVelocity (θ j))
      (∀ j, P j 0 = A j ∧ HasDerivAt (fun t => P j t (x j)) 0 0) ∧
      (∀ j t, ‖fourEnergyColumns (P j t)‖ = R j ∧
        CriticalEmbedding.Installation.PulseRotation.rotation
          ((R j)⁻¹ • fourEnergyColumns (A j)) ((R j)⁻¹ • fourEnergyColumns (P j t))
          (fourEnergyColumns (A j)) = fourEnergyColumns (P j t)) ∧
      ∀ g, contractionReadings (fun ν μ =>
        (∑ j, (SignedPencilScratch.weakReading W C hC (u g) (b g μ)
            (deriv (fun t => P j t (dx j)) 0)) •
          (mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) ν) =
        (columnsOfRealImag (Ar g) (Ai g), columnsOfRealImag (Sr g) (Ji g)) := by
  classical
  let col (g : G) (j : J) :=
    mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j)
  let target (g : G) (μ ν : Fin 2) := prescribedContractionTables (Ar g) (Ai g) (Ji g) (Sr g) ν μ
  have hsurj (g : G) : Function.Surjective (Fintype.linearCombination ℝ (col g)) :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination ℝ (col g)).trans (hspan g))
  choose w hw using fun g μ => hsurj g (target g μ)
  let Λ (i : G × Fin 2) : Module.Dual ℝ E :=
    SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)
  have hfun : LinearIndependent ℝ (fun i z => Λ i z) :=
    hweak.map' (LinearMap.ltoFun ℝ E ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have hΛ : Function.Surjective (LinearMap.pi Λ) := by
    have h := span_flip_eq_top_iff_linearIndependent.mpr hfun
    change Submodule.span ℝ ((LinearMap.pi Λ).range : Set (G × Fin 2 → ℝ)) = ⊤ at h
    exact LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using h)
  choose v hv using fun j : J => hΛ (fun i => w i.1 i.2 j)
  let x (j : J) := T j (fourHarmonicColumn (θ j))
  let dx (j : J) := T j (fourHarmonicVelocity (θ j))
  have hlift (j : J) : ∃ K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A j) K = 0 ∧
      K (x j) = 0 ∧ (mask j ≠ 0 → K (dx j) = v j) := by
    by_cases hm : mask j = 0
    · exact ⟨0, by simp, rfl, fun h => (h hm).elim⟩
    have hdim : Fintype.card (Fin 2) < Module.finrank ℝ (A j).range := by
      rw [Fintype.card_fin]
      exact hrank j hm
    obtain ⟨K, hk, hK⟩ := exists_tangent_evaluations (EuclideanSpace.basisFun (Fin 4) ℝ)
      (A j) ![x j, dx j] ((fourHarmonic_energy_coordinates (T j)).2.2.1 (θ j)) hdim ![0, v j]
    exact ⟨K, hk, hK 0, fun _ => hK 1⟩
  choose H htan hzero hvelocity using hlift
  let P := fun j => coefficientSpherePath (R j) (A j) (H j)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro j
    refine ⟨coefficientSpherePath_zero (hR j) _ _, ?_⟩
    exact hzero j ▸ coefficientSpherePath_hasDerivAt (hR j) (A j) (H j) (x j)
  · intro j t
    exact ⟨(CriticalEmbedding.Installation.PulseRotation.fourEnergyColumns_coefficientSpherePath_mem_hemisphere
      (R j) (hR j) (A j) (H j) (henergy j) (htan j) t).1,
      CriticalEmbedding.Installation.PulseRotation.rotation_fourEnergyColumns_coefficientSpherePath
        (R j) (hR j) (A j) (H j) (henergy j) (htan j) t⟩
  · intro g
    refine Eq.trans ?_ (contractionReadings_prescribed _ _ _ _ (ha g) (hb g) (hj g) (hs g))
    apply congrArg contractionReadings
    funext ν μ
    change (∑ j, Λ (g, μ) (deriv (fun t => P j t (dx j)) 0) • col g j) ν = target g μ ν
    refine congrFun ?_ ν
    calc
      (∑ j, Λ (g, μ) (deriv (fun t => P j t (dx j)) 0) • col g j) =
          ∑ j, (w g μ j) • col g j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hm : mask j = 0
        · simp [col, hm]
        · have hd := (coefficientSpherePath_hasDerivAt (hR j) (A j) (H j) (dx j)).deriv
          change deriv (fun t => P j t (dx j)) 0 = H j (dx j) at hd
          rw [hd, hvelocity j hm]
          have hread : Λ (g, μ) (v j) = w g μ j := congrFun (hv j) (g, μ)
          rw [hread]
      _ = target g μ := hw g μ

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_fixed_value_cubic_rotation
