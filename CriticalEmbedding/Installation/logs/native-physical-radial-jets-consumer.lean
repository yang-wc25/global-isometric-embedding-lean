import CriticalEmbedding.Installation.NativePhysicalRadialJets

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeRadialTensorJets CriticalEmbedding.Installation.NativePhysicalRadialJets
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

-- On a nonempty physical ball all grades are charged simultaneously.
-- The phase can have nonzero material derivative and the two columns can coincide.
example (J : ℕ) (k : D →L[ℝ] ℝ) (hk : ‖k‖ ≤ 1) :
    ∃ K > 0, ∀ (e p : V) (μ : ℝ), ‖e‖ ≤ 1 → ‖p‖ ≤ 1 →
    let s : {t : ℝ // 0<t} := ⟨1/2,by norm_num⟩
    let θ := nativePhase (k:D → ℝ) 0 s
    WeightedJetBound J nativeScale (Metric.ball 0 1)
      (radialError (fun _ => 1) θ (fun _ => e) (fun _ => p) μ) (|μ| *K*(1/2)) := by
  let O : Set D := Metric.ball 0 1
  let block : Set D := Metric.closedBall 0 1
  obtain ⟨K,hK,h⟩ := exists_physical_radial_tensor_bound (N:=3) J (k:D→ℝ)
    (K:=block) (Ω:=Set.univ) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) k.contDiff.contDiffOn 1 zero_le_one
  refine ⟨K,hK,?_⟩
  intro e p μ he hp s θ
  let point := fun y : D => (0:D)+(s:ℝ) • y
  have hwin : ∀ x ∈ O, point x ∈ block := by
    intro x hx
    have hxn : ‖x‖ < 1 := by simpa [O,Metric.mem_ball,dist_zero_right] using hx
    simp only [point, block, Metric.mem_closedBall, dist_zero_right, zero_add,norm_smul,s]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have hflat : fderiv ℝ (k : D → ℝ) = fun _ => k := funext (fun _ => k.fderiv)
  have hphase (j : ℕ) (y : D) : (1:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) (k:D→ℝ) y‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_fderiv,hflat]
    cases j with
    | zero => simpa using hk
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have z := h μ 0 s nativeScale (by norm_num [s]) (by norm_num [s,nativeScale]) O O Metric.isOpen_ball
    Set.Subset.rfl (fun _ => 1) (fun _ => e) (fun _ => p) hwin contDiffOn_const contDiffOn_const contDiffOn_const
    (constant_budget (J+2) _ (1:ℝ) (by norm_num)) (constant_budget (J+2) _ e he)
    (constant_budget (J+2) _ p hp) (fun j _ y _ => hphase j (point y))
  simpa only [Function.comp_def, O, θ, nativeScale, div_one, zero_add, s] using z.2

#print axioms CriticalEmbedding.Installation.NativePhysicalRadialJets.prior_field
#print axioms CriticalEmbedding.Installation.NativePhysicalRadialJets.physical_phase_cost
#print axioms CriticalEmbedding.Installation.NativePhysicalRadialJets.exists_physical_radial_tensor_bound
