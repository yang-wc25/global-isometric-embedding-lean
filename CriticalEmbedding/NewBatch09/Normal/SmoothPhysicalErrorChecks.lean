import CriticalEmbedding.NewBatch09.Normal.SmoothPhysicalErrors
import CriticalEmbedding.NewBatch09.Normal.PhysicalErrorSymmetry
import CriticalEmbedding.NewBatch09.Normal.NormalForcingSymmetry

/-! Consumers of the existing bundle interface for both physical error sections. -/

noncomputable section
open Set Bundle Manifold
open scoped Classical ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace CriticalEmbedding.NewBatch09

open Convergence.Smoothing Installation Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

private local instance dualNorm (m : ℕ) : NormedAddCommGroup (E m →L[ℝ] ℝ) := inferInstance
private local instance dualSpace (m : ℕ) : NormedSpace ℝ (E m →L[ℝ] ℝ) := inferInstance
private local instance formNorm (m : ℕ) : NormedAddCommGroup (ChartForm (E m)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace (m : ℕ) : NormedSpace ℝ (ChartForm (E m)) := inferInstance

/-- All three objects enter the original smooth symmetric tensor interface in the same fibers. -/
example (a : OpenPartialHomeomorph M D) (W : D → Form)
    (hW : ∀ z ∈ a.target, (W z).toLinearMap₁₂.IsSymm)
    (g : MetricM) (μ : ℝ) (F N : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N)
    (hT : ContMDiff IM ((IM).prod 𝓘(ℝ,Form)) ∞
      (fun x => TotalSpace.mk' Form x
        (if x ∈ a.source then maximalTensorReconstruct a W x else 0))) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    let Tlin : SectionM := fun x => (T x).toLinearMap₁₂
    let Rchange := originalResidual g (F + μ • N) - originalResidual g F
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    CriticalEmbedding.Phase1.IsSmoothSymmetricTensor T ∧
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (continuousTensorSection Err) ∧
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (continuousTensorSection Raw) := by
  intro T Tlin Rchange Err Raw
  obtain ⟨hErr, hRaw⟩ := physicalResidualErrors_contMDiff_sections g μ F N hF hN T hT
  obtain ⟨hTs, hEs, hRs⟩ := chartSourceTensor_physicalErrors_isSymmetric a W hW g μ F N
  exact ⟨⟨fun x => ⟨fun v w => (hTs x).eq v w⟩, hT⟩,
    ⟨fun x => ⟨fun v w => (hEs x).eq v w⟩, hErr⟩,
    ⟨fun x => ⟨fun v w => (hRs x).eq v w⟩, hRaw⟩⟩

/-- A smooth, constant alternating field in dimension two fails the symmetry condition. -/
example : ∃ W : E 2 → ChartForm (E 2), ContDiff ℝ ∞ W ∧ ¬ ((W 0).toLinearMap₁₂.IsSymm) := by
  let p : Fin 2 → E 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ)
  let S : ChartForm (E 2) := (p 0).smulRight (p 1) - (p 1).smulRight (p 0)
  refine ⟨fun _ => S, contDiff_const, ?_⟩
  intro hs
  let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let w := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have h := hs.eq v w
  let c (i j : Fin 2) : ℝ := (EuclideanSpace.single i (1 : ℝ)) j
  change c 0 0 * c 1 1 - c 0 1 * c 1 0 = c 1 0 * c 0 1 - c 1 1 * c 0 0 at h
  norm_num [c, EuclideanSpace.single, PiLp.single_apply] at h

/-- The zero-dimensional fiber has only the zero forcing. Both error formulas at
zero scale evaluate on this same fiber, including the unscaled forcing in Err. -/
example (T : ChartForm (E 0)) :
    let change : ChartForm (E 0) := 0
    T = 0 ∧ ((0 : ℝ) ^ 2)⁻¹ • change - T = 0 ∧ change - (0 : ℝ) ^ 2 • T = 0 := by
  have hT : T = 0 := (bilinearEntries_injective 0) (Subsingleton.elim _ _)
  subst T
  simp

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @physicalResidualErrors_contMDiff_sections
#check @chartSourceTensor_physicalErrors_isSymmetric
#check @inImage_forcing_isSymmetric_of_tsupport

#print axioms CriticalEmbedding.Reference.exists_smooth_height_gram
#print axioms _root_.ContMDiff.sub_section
#print axioms _root_.ContMDiff.const_smul_section
#print axioms inImage_normal_strain_eq_of_tsupport
#print axioms symmetricGram_swap_slots
#print axioms physicalResidualErrors_contMDiff_sections
#print axioms chartSourceTensor_physicalErrors_isSymmetric
#print axioms inImage_forcing_isSymmetric_of_tsupport

end CriticalEmbedding.NewBatch09
