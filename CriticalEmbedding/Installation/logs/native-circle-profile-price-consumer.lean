import CriticalEmbedding.Installation.NativeCircleProfilePrice

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleProfilePrice CriticalEmbedding.Installation.NativeTangentialLeakageJets
open CriticalEmbedding.Installation.NativeAccelerationJets
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem constant_budget {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (S : Set D) (g : G) (hg : ‖g‖ ≤ 1) :
    WeightedJetBound J nativeScale S (fun _ => g) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro j _ x _
  cases j with
  | zero => simpa [nativeScale] using hg
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

-- Nonempty physical realization for all grades, signed unit lift
-- and a material affine phase that can wind through many periods.
example (G : ℕ) (k : D →L[ℝ] ℝ) : ∃ C>0, ∀ (e p : V), ‖e‖≤1 → ‖p‖≤1 →
    let s : {t:ℝ // 0<t} := ⟨1/2,by norm_num⟩
    WeightedJetBound G nativeScale (Metric.ball 0 1)
      (circlePosition (fun _=>1) (nativePhase (k:D→ℝ) 0 s) (fun _=>e) (fun _=>p) 1) C := by
  let O : Set D := Metric.ball 0 1
  let block : Set D := Metric.closedBall 0 1
  obtain ⟨C,hC,h⟩ := exists_unit_circle_jets (N:=3) G (k:D→ℝ) (S:=block) (Ω:=Set.univ)
    (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) k.contDiff.contDiffOn 1 zero_le_one
  refine ⟨C,hC,?_⟩
  intro e p he hp s
  let point := fun y : D => (0:D)+(s:ℝ) • y
  have hwin : ∀ x ∈ O, point x ∈ block := by
    intro x hx
    have hxn : ‖x‖ < 1 := by simpa [O,Metric.mem_ball,dist_zero_right] using hx
    simp only [point, block, Metric.mem_closedBall, dist_zero_right, zero_add,norm_smul,s]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have u := h 0 s nativeScale (by norm_num [s]) (by norm_num [s,nativeScale]) O Metric.isOpen_ball
    (fun _=>1) (fun _=>e) (fun _=>p) hwin contDiffOn_const contDiffOn_const contDiffOn_const
    (constant_budget G _ (1:ℝ) (by norm_num)) (constant_budget G _ e he) (constant_budget G _ p hp)
  exact u.2

#print axioms CriticalEmbedding.Installation.NativeCircleProfilePrice.exists_unit_circle_jets
#print axioms CriticalEmbedding.Installation.NativeCircleProfilePrice.exists_new_normal_jets
