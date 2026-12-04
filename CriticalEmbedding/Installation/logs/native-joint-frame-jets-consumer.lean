import CriticalEmbedding.Installation.NativeJointFrameJets
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeJointFrameJets
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets

-- The actual input contains the product t*x, so the joint map has a
-- nonzero mixed derivative even though both original fields are linear.
example : JetBudget 2 nativeScale (Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1)
    (Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1) (fun q : ℝ × ℝ => (q.2,q.1*q.2)) 5 := by
  have b : WeightedJetBound 2 nativeScale (Set.Ioo (-1:ℝ) 1) id 1 := by
    refine ⟨zero_le_one,?_⟩
    intro j hj x hx
    have hx' := abs_le.mpr (And.intro hx.1.le hx.2.le)
    interval_cases j
    · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,id_eq,Real.norm_eq_abs] using hx'
    · simp
    · rw [←norm_iteratedFDeriv_fderiv (n:=1)]
      have fl : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ := funext (fun x => (hasFDerivAt_id x).fderiv)
      rw [fl,iteratedFDeriv_const_of_ne (by decide : 1≠0)]
      simp
  have h := joint_frame_jets 2 (Set.Ioo (-1:ℝ) 1) isOpen_Ioo (Set.Ioo (-1:ℝ) 1) isOpen_Ioo
    (fun _ hx => abs_le.mpr ⟨hx.1.le,hx.2.le⟩) id id contDiffOn_id contDiffOn_id 1 b b
  norm_num [smul_eq_mul] at h
  exact h

#print axioms CriticalEmbedding.Installation.NativeJointFrameJets.local_comp_bound
#print axioms CriticalEmbedding.Installation.NativeJointFrameJets.joint_frame_jets
