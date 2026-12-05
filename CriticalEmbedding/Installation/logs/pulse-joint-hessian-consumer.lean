import CriticalEmbedding.Installation.PulseJointHessian
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation.PulseJointHessian

-- The joint profile has genuine mixed and vertical curvature; the
-- reading phase has curvature even where its derivative vanishes.
example (x v w : ℝ) :
    let U := fun p : ℝ × ℝ => p.1*p.2+p.2*p.2
    let θ := fun t : ℝ => t*t
    second (fun z => U (z,θ z)) x v w =
      (fderiv ℝ θ x v*fderiv ℝ θ x w) • second U (x,θ x) (0,1) (0,1) + slowHessian U θ x v w := by
  intro U θ
  apply reading_second
  · exact ((contDiffAt_fst.mul contDiffAt_snd).add (contDiffAt_snd.mul contDiffAt_snd))
  · exact contDiffAt_id.mul contDiffAt_id

#print axioms CriticalEmbedding.Installation.PulseJointHessian.second
#print axioms CriticalEmbedding.Installation.PulseJointHessian.second_comp
#print axioms CriticalEmbedding.Installation.PulseJointHessian.slowHessian
#print axioms CriticalEmbedding.Installation.PulseJointHessian.reading_second
#print axioms CriticalEmbedding.Installation.PulseJointHessian.vertical_second
