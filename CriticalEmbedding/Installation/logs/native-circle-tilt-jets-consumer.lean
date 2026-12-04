import CriticalEmbedding.Installation.NativeCircleTiltJets

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleTiltJets CriticalEmbedding.Installation.NativeTangentialLeakageJets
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

-- The theorem fixes the admissible defect and price before the slope,
-- old isometric affine graph and circle columns, on a nonempty ball.
example (J : ℕ) (φ : D →L[ℝ] ℝ) :
    ∃ K > 0, ∃ δ > 0, ∀ (L : ℝ), 0<L → L/2≤δ → ∀ (A : D →ₗᵢ[ℝ] V) (e p : V), ‖e‖ ≤ 1 → ‖p‖ ≤ 1 →
    let s : {t:ℝ // 0<t} := ⟨1/2,by norm_num⟩
    let Z := circlePosition (fun _=>1) (nativePhase (φ:D→ℝ) 0 s) (fun _=>e) (fun _=>p) 1
    JetBudget J nativeScale (Metric.ball 0 1) (Metric.ball 0 1)
      (leakage (A.toContinuousLinearMap:D→V) Z 0 s L) (K/2) := by
  let O : Set D := Metric.ball 0 1
  let block : Set D := Metric.closedBall 0 1
  obtain ⟨K,hK,δ,hd,h⟩ := exists_physical_circle_leakage_jets (N:=3) J (φ:D→ℝ)
    (S:=block) (Ω:=Set.univ) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) φ.contDiff.contDiffOn
    1 1 zero_lt_one zero_le_one
  refine ⟨K,hK,δ,hd,?_⟩
  intro L hL hδ A e p he hp s Z
  let point := fun y : D => (0:D)+(s:ℝ) • y
  have hwin : ∀ x ∈ O, point x ∈ block := by
    intro x hx
    have hxn : ‖x‖ < 1 := by simpa [O,Metric.mem_ball,dist_zero_right] using hx
    simp only [point, block, Metric.mem_closedBall, dist_zero_right, zero_add,norm_smul,s]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  let F := (A.toContinuousLinearMap : D → V)
  have fl : fderiv ℝ F = fun _ => A.toContinuousLinearMap := funext (fun _ => A.toContinuousLinearMap.fderiv)
  have jf (j : ℕ) (y : D) : (1:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F y‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_fderiv,fl]
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have u := h L hL 0 s nativeScale (by norm_num [s]) (by norm_num [s,nativeScale]) (by linarith [hδ] : L*(1/2:ℝ)≤δ)
    O Metric.isOpen_ball F (fun _=>1) (fun _=>e) (fun _=>p) hwin A.toContinuousLinearMap.contDiff.contDiffOn
    contDiffOn_const contDiffOn_const contDiffOn_const (fun y _ v => by simp [fl])
    (fun j _ y _ => jf j (point y)) (constant_budget _ _ (1:ℝ) (by norm_num)) (constant_budget _ _ e he)
    (constant_budget _ _ p hp)
  simpa only [O,Z,F,Function.comp_def,nativeScale,div_one,s,mul_one_div] using u

#print axioms CriticalEmbedding.Installation.NativeCircleTiltJets.circle_leakage_apply
#print axioms CriticalEmbedding.Installation.NativeCircleTiltJets.exists_physical_circle_leakage_jets
