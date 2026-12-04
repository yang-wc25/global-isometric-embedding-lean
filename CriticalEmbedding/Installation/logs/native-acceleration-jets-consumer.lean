import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleAcceleration
local notation "D" => EuclideanSpace ℝ (Fin 2)
local notation "V" => EuclideanSpace ℝ (Fin 3)

example (J : ℕ) (L : D →L[ℝ] V) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    JetBudget J nativeScale Set.univ Set.univ (fun y => hessian (L : D → V) y v w) 0 := by
  apply hessian_slot_jets J Set.univ Set.univ isOpen_univ Set.Subset.rfl _ v w hv hw 0 le_rfl L.contDiff.contDiffOn
  intro j _ y _
  have hL : fderiv ℝ (L : D → V) = fun _ => L := funext (fun _ => L.fderiv)
  rw [← norm_iteratedFDeriv_fderiv, hL, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  simp

#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.le
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.bilinear
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.smul
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.add
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.const_smul
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.hessian_slot_jets
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.first_slot_jets
#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.angularSlow_jets
