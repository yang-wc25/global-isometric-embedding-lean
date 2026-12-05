import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorExtension
import CriticalEmbedding.NewBatch09.Normal.SupportedPhysicalResidual

/-! Full tensor and physical zero-germ checks for a genuine chart-source section. -/

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000

namespace CriticalEmbedding.NewBatch09

private local instance dualNorm : NormedAddCommGroup (E 2 →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E 2 →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (E 2 →L[ℝ] E 2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A genuine skew two-slot form vanishes on every diagonal vector.
The two orders of its coordinate reading are respectively one and minus one. -/
example :
    let p : Fin 2 → E 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ)
    let T : E 2 →L[ℝ] E 2 →L[ℝ] ℝ := (p 0).smulRight (p 1) - (p 1).smulRight (p 0)
    let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let w := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    (∀ u, T u u = 0) ∧ T v w = 1 ∧ T w v = -1 := by
  dsimp only
  constructor
  · intro u
    change u 0 * u 1 - u 1 * u 0 = 0
    ring
  · let c (i j : Fin 2) : ℝ := (EuclideanSpace.single i (1 : ℝ)) j
    change c 0 0 * c 1 1 - c 0 1 * c 1 0 = 1 ∧
      c 1 0 * c 0 1 - c 1 1 * c 0 0 = -1
    norm_num [c, EuclideanSpace.single, PiLp.single_apply]

/-- At zero the identity increment has zero value. It has no zero germ there,
and its actual differential changes the original scalar residual by minus one. -/
example (g : ℝ) :
    (id : ℝ → ℝ) 0 = 0 ∧
      ¬ ((id : ℝ → ℝ) =ᶠ[𝓝 0] (fun _ => (0 : ℝ))) ∧
      (g - inner ℝ (fderiv ℝ (id : ℝ → ℝ) 0 1) (fderiv ℝ (id : ℝ → ℝ) 0 1)) -
        (g - inner ℝ (fderiv ℝ (fun _ : ℝ => (0 : ℝ)) 0 1)
          (fderiv ℝ (fun _ : ℝ => (0 : ℝ)) 0 1)) = -1 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hd := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) (h.fderiv_eq (𝕜 := ℝ))
    simp at hd
  · have hid : inner ℝ (fderiv ℝ (id : ℝ → ℝ) 0 1) (fderiv ℝ (id : ℝ → ℝ) 0 1) = 1 := by
      simp
    have hzero : inner ℝ (fderiv ℝ (fun _ : ℝ => (0 : ℝ)) 0 1)
        (fderiv ℝ (fun _ : ℝ => (0 : ℝ)) 0 1) = 0 := by simp
    rw [hid, hzero]
    ring

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @chartSourceTensor_support_and_coordinates
#check @chartSourceTensor_contMDiff_of_support_buffer
#check @originalResidual_eventuallyEq_of_physical_germ
#check @chartHistoryTensor_eventuallyEq_of_physical_germ
#check @chartHistoryTensor_update_jets_off_tsupport

#print axioms CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_reconstruct_self
#print axioms CriticalEmbedding.Convergence.Smoothing.chartTensorField_eq_maximalCoordinates
#print axioms CriticalEmbedding.Convergence.Smoothing.maximalTensorReconstruct_contMDiffOn
#print axioms _root_.Filter.EventuallyEq.mfderiv_eq
#print axioms _root_.notMem_tsupport_iff_eventuallyEq
#print axioms chartSourceTensor_support_and_coordinates
#print axioms chartSourceTensor_contMDiff_of_support_buffer
#print axioms originalResidual_eventuallyEq_of_physical_germ
#print axioms chartHistoryTensor_eventuallyEq_of_physical_germ
#print axioms chartHistoryTensor_update_jets_off_tsupport

end CriticalEmbedding.NewBatch09
