import CriticalEmbedding.Installation.NativeTangentialLeakageJets
noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.NativeTangentialLeakageJets
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- The map may have nonzero raw Hessian. The radius-two prior and the
-- radius-one-half native change give the actual tensor price K/4.
example (J : ℕ) :
    ∃ K > 0, ∀ (F Z : D → V), ContDiff ℝ ∞ F → ContDiff ℝ ∞ Z →
      (∀ y ∈ Metric.ball (0:D) 1, ∀ v, ‖v‖ ≤ ‖fderiv ℝ F ((1/2:ℝ) • y) v‖) →
      (∀ j ≤ J+1, ∀ y ∈ Metric.ball (0:D) 1,
        (2:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F ((1/2:ℝ) • y)‖ ≤ 2) →
      WeightedJetBound (J+1) nativeScale (Metric.ball (0:D) 1) Z 2 →
      let s : {r:ℝ // 0<r} := ⟨1/2,by norm_num⟩
      JetBudget J nativeScale (Metric.ball 0 1) (Metric.ball 0 1) (leakage F Z 0 s (1/4)) (K/4) := by
  obtain ⟨K,hK,h⟩ := exists_physical_leakage_jets (n:=1) (N:=2) J 1 2 zero_lt_one (by norm_num)
  refine ⟨K,hK,?_⟩
  intro F Z hF hZ hl hf bz s
  let r : {t:ℝ // 0<t} := ⟨2,by norm_num⟩
  have u := h (1/4) (by norm_num) 0 s r (by norm_num [s,r]) (by norm_num [s]) (by norm_num [s])
    (Metric.ball 0 1) Set.univ Metric.isOpen_ball isOpen_univ F Z hF.contDiffOn hZ.contDiffOn
    (fun _ _ => Set.mem_univ _) (by simpa only [zero_add,one_mul,s] using hl)
    (by simpa only [zero_add,r,s] using hf) bz
  convert u using 1
  dsimp [s,r]
  ring

#print axioms CriticalEmbedding.Installation.NativeTangentialLeakageJets.postTensor
#print axioms CriticalEmbedding.Installation.NativeTangentialLeakageJets.norm_postTensor_le
#print axioms CriticalEmbedding.Installation.NativeTangentialLeakageJets.leakage
#print axioms CriticalEmbedding.Installation.NativeTangentialLeakageJets.leakage_apply
#print axioms CriticalEmbedding.Installation.NativeTangentialLeakageJets.old_physical_budgets
#print axioms CriticalEmbedding.Installation.NativeTangentialLeakageJets.exists_physical_leakage_jets
