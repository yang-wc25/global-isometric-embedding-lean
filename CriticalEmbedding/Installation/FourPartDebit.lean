import CriticalEmbedding.Installation.SlowDebit
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The four actual slow summands of H5

Fixed paper TeX 2067–2097. The stage ratios, scalar potentials, masks,
energies, site cutoffs and codes are fixed before the amplitude A. The
construction below contains no horizontal approximation or absolute radius.
The master site sum is formed before squaring. Its third potential is the
sum of its two actual primary potentials. Identifying the supplied energy
functions with the means of the elected profiles remains a separate input
to the full installation, not a conclusion of tensor smoothness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

noncomputable section
open Bundle Manifold
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Installation.SlowDebit

/-- Only the actual finite slow data; no final estimate is stored here. -/
structure FourPartData (O R I L S M : Type*) where
  ordinary : Finset O
  residual : Finset R
  axes : Finset I
  modes : Finset L
  sites : I → Finset S
  ordinaryRatio : O → ℝ
  pulseRatio : ℝ
  terminalRatio : ℝ
  masterAmplitude : ℝ
  ordinaryWeight : O → M → ℝ
  ordinaryPhase : O → M → ℝ
  pulseAmplitude : M → ℝ
  pulseEnergy : M → ℝ
  pulsePhase : M → ℝ
  residualMask : R → M → ℝ
  residualEnergy : R → M → ℝ
  residualPhase : R → M → ℝ
  cutoff : S → M → ℝ
  code : I → L → ℝ
  primaryU : L → M → ℝ
  primaryV : L → M → ℝ

namespace FourPartData

variable {O R I L S M : Type*} (D : FourPartData O R I L S M)

def siteSum (i : I) (x : M) : ℝ := ∑ σ ∈ D.sites i, D.cutoff σ x

def masterPhase (l : L) (b : Fin 3) (x : M) : ℝ :=
  ![D.primaryU l x, D.primaryV l x, D.primaryU l x + D.primaryV l x] b

variable {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]

def base : CriticalEmbedding.Phase1.CovariantTwoTensorField n M := fun x =>
  weightedPhaseSum D.ordinary
    (fun i y => (D.ordinaryRatio i)^2 * (D.ordinaryWeight i y)^2) D.ordinaryPhase x +
  (D.pulseRatio^2 * (D.pulseAmplitude x)^2 * D.pulseEnergy x) • phaseSquare D.pulsePhase x +
  weightedPhaseSum D.residual
    (fun j y => D.terminalRatio^2 * (D.residualMask j y)^2 * D.residualEnergy j y)
    D.residualPhase x +
  ∑ i ∈ D.axes, weightedPhaseSum (D.modes ×ˢ (Finset.univ : Finset (Fin 3)))
    (fun lb y => (D.terminalRatio^2 * D.masterAmplitude^2 / 2) *
      (D.siteSum i y)^2 * (D.code i lb.1)^2)
    (fun lb => D.masterPhase lb.1 lb.2) x

def family (A : ℝ) : CriticalEmbedding.Phase1.CovariantTwoTensorField n M :=
  A^2 • D.base

/-- The scalar form contains the square of the complete site sum and the
three true primary/composite potentials on each master axis. -/
theorem family_apply (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    D.family A x v w = A^2 *
      ((∑ i ∈ D.ordinary, (D.ordinaryRatio i)^2 * (D.ordinaryWeight i x)^2 *
        (mvfderiv 𝓘(ℝ, E n) (D.ordinaryPhase i) x v * mvfderiv 𝓘(ℝ, E n) (D.ordinaryPhase i) x w)) +
      D.pulseRatio^2 * (D.pulseAmplitude x)^2 * D.pulseEnergy x *
        (mvfderiv 𝓘(ℝ, E n) D.pulsePhase x v * mvfderiv 𝓘(ℝ, E n) D.pulsePhase x w) +
      (∑ j ∈ D.residual, D.terminalRatio^2 * (D.residualMask j x)^2 * D.residualEnergy j x *
        (mvfderiv 𝓘(ℝ, E n) (D.residualPhase j) x v * mvfderiv 𝓘(ℝ, E n) (D.residualPhase j) x w)) +
      ∑ i ∈ D.axes, ∑ lb ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)),
        (D.terminalRatio^2 * D.masterAmplitude^2 / 2) * (D.siteSum i x)^2 * (D.code i lb.1)^2 *
          (mvfderiv 𝓘(ℝ, E n) (D.masterPhase lb.1 lb.2) x v *
            mvfderiv 𝓘(ℝ, E n) (D.masterPhase lb.1 lb.2) x w)) := by
  simp [family, base, weightedPhaseSum_apply, phaseSquare_apply]
  ring

/-- Regularity of the actual scalar inputs on the original manifold. -/
structure Smooth : Prop where
  ordinaryWeight : ∀ i ∈ D.ordinary, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.ordinaryWeight i)
  ordinaryPhase : ∀ i ∈ D.ordinary, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.ordinaryPhase i)
  pulseAmplitude : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ D.pulseAmplitude
  pulseEnergy : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ D.pulseEnergy
  pulsePhase : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ D.pulsePhase
  residualMask : ∀ j ∈ D.residual, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.residualMask j)
  residualEnergy : ∀ j ∈ D.residual, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.residualEnergy j)
  residualPhase : ∀ j ∈ D.residual, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.residualPhase j)
  cutoff : ∀ i ∈ D.axes, ∀ σ ∈ D.sites i, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.cutoff σ)
  primaryU : ∀ l ∈ D.modes, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.primaryU l)
  primaryV : ∀ l ∈ D.modes, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.primaryV l)

theorem siteSum_smooth (h : D.Smooth (n := n)) (i : I) (hi : i ∈ D.axes) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.siteSum i) :=
  ContMDiff.sum (fun σ hσ => h.cutoff i hi σ hσ)

theorem masterPhase_smooth (h : D.Smooth (n := n)) (l : L) (hl : l ∈ D.modes) (b : Fin 3) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.masterPhase l b) := by
  fin_cases b
  · change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.primaryU l)
    exact h.primaryU l hl
  · change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.primaryV l)
    exact h.primaryV l hl
  · change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (D.primaryU l + D.primaryV l)
    exact (h.primaryU l hl).add (h.primaryV l hl)

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

theorem base_smooth (h : D.Smooth (n := n)) :
    CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D.base (n := n)) := by
  have ho := weightedPhaseSum_smooth D.ordinary
    (fun i y => (D.ordinaryRatio i)^2 * (D.ordinaryWeight i y)^2) D.ordinaryPhase
    (fun i hi => contMDiff_const.mul ((h.ordinaryWeight i hi).pow 2)) h.ordinaryPhase
  have hp := phaseSquare_smooth D.pulsePhase h.pulsePhase
  have hw : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞
      (fun x => D.pulseRatio^2 * (D.pulseAmplitude x)^2 * D.pulseEnergy x) :=
    (contMDiff_const.mul (h.pulseAmplitude.pow 2)).mul h.pulseEnergy
  have hr := weightedPhaseSum_smooth D.residual
    (fun j y => D.terminalRatio^2 * (D.residualMask j y)^2 * D.residualEnergy j y)
    D.residualPhase
    (fun j hj => (contMDiff_const.mul ((h.residualMask j hj).pow 2)).mul (h.residualEnergy j hj))
    h.residualPhase
  have hm (i : I) (hi : i ∈ D.axes) := weightedPhaseSum_smooth
    (D.modes ×ˢ (Finset.univ : Finset (Fin 3)))
    (fun lb y => (D.terminalRatio^2 * D.masterAmplitude^2 / 2) *
      (D.siteSum i y)^2 * (D.code i lb.1)^2)
    (fun lb => D.masterPhase lb.1 lb.2)
    (fun _ _ => (contMDiff_const.mul ((D.siteSum_smooth h i hi).pow 2)).mul contMDiff_const)
    (fun lb hlb => D.masterPhase_smooth h lb.1 (Finset.mem_product.mp hlb).1 lb.2)
  refine ⟨fun x => ⟨fun v w => ?_⟩, ?_⟩
  · have hs (B : CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
        (hB : CriticalEmbedding.Phase1.IsSmoothSymmetricTensor B) : B x v w = B x w v :=
      (hB.1 x).eq v w
    change (D.base x) v w = (D.base x) w v
    simp only [base, add_apply, smul_apply, sum_apply, smul_eq_mul]
    rw [hs _ ho, hs _ hp, hs _ hr]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact hs _ (hm i hi)
  · exact ((ho.2.add_section (hw.smul_section hp.2)).add_section hr.2).add_section
      (ContMDiff.sum_section fun i hi => (hm i hi).2)

/-- The fixed four-part slow data produce a common positive relative bound
before the amplitude, H2 map and absolute scale. This also permits empty
families and does not assume signs of the supplied energy functions. -/
theorem amplitude_family [CompactSpace M] (g : Reference.Draft.Metric n M)
    (h : D.Smooth (n := n)) :
    ∃ L₀ > (0 : ℝ), ∀ A : ℝ,
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D.family (n := n) A) ∧
      ∀ x v, |D.family A x v v| ≤ L₀ * A^2 * g.inner x v v := by
  have hb := D.base_smooth h
  obtain ⟨L₀, hL, hbound⟩ := exists_uniform_tensor_absolute g _ hb
  refine ⟨L₀, hL, fun A => ⟨?_, ?_⟩⟩
  · exact ⟨fun x => ⟨fun v w => congrArg (A^2 * ·) ((hb.1 x).eq v w)⟩,
      hb.2.const_smul_section⟩
  · intro x v
    change |A^2 * D.base x v v| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg A)]
    exact (mul_le_mul_of_nonneg_left (hbound x v) (sq_nonneg A)).trans_eq (by ring)

#print axioms family_apply
#print axioms siteSum_smooth
#print axioms masterPhase_smooth
#print axioms base_smooth
#print axioms amplitude_family

end FourPartData
end CriticalEmbedding.Installation.SlowDebit
