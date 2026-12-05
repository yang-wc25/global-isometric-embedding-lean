import CriticalEmbedding.Installation.NativeShapeJetAssembly
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeShapeJetAssembly
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeRadialTensorJets
open CriticalEmbedding.Installation.NativeShapeJetIdentity
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- Every finite jet is valid when the purchased covector vanishes. The
-- actual sine/cosine position still carries a nonzero constant offset.
example (J : ℕ) (e p : V) (he : ‖e‖≤1) :
    JetBudget J nativeScale Set.univ Set.univ (radialPurchase (fun _:D=>1) (fun _=>0) (fun _=>e) (fun _=>p)) 1 := by
  let a := fun _ : D => (1:ℝ)
  let θ := fun _ : D => (0:ℝ)
  let E := fun _ : D => e
  let P := fun _ : D => p
  have hz : circlePosition a θ E P 1 = fun _ => -e := by funext x; simp [a,θ,E,P,circlePosition,CriticalEmbedding.Reference.primitiveCircle]
  have hr : radialError a θ E P 1 = 0 := by
    funext x
    ext v w
    simp [radialError_apply,hz,θ,NativeCircleAcceleration.hessian]
  have bh : WeightedJetBound (J+2) nativeScale Set.univ (circlePosition a θ E P 1) 1 := by
    rw [hz]
    refine ⟨zero_le_one,?_⟩
    intro j _ x _
    cases j with
    | zero => simpa using he
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have br : JetBudget J nativeScale Set.univ Set.univ (radialError a θ E P 1) 0 := by
    rw [hr]
    exact ⟨contDiffOn_const,le_rfl,fun j _ y _ => by simp⟩
  simpa only [add_zero] using purchase_jets J Set.univ isOpen_univ a θ E P 1 0 (hz ▸ contDiffOn_const) bh br

#print axioms CriticalEmbedding.Installation.NativeShapeJetAssembly.truncate_budget
#print axioms CriticalEmbedding.Installation.NativeShapeJetAssembly.purchase_jets
#print axioms CriticalEmbedding.Installation.NativeShapeJetAssembly.combine_shape_costs
