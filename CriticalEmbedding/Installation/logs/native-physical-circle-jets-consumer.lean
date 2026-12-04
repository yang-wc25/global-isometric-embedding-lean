import CriticalEmbedding.Installation.NativePhysicalCircleJets

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleTensor CriticalEmbedding.Installation.NativeCircleRowJets
open CriticalEmbedding.Installation.NativePhysicalCircleJets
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

-- Arbitrary affine material phase with potentially nonzero center value,
-- physical prior width one, true native width one half, nonempty open interval.
example (J : ℕ) (k : D →L[ℝ] ℝ) (b : ℝ) :
    ∃ K > 0, ∀ (L : D →L[ℝ] V) (e p : V) (μ : ℝ),
    inner ℝ e e = 1 → inner ℝ p p = 1 → inner ℝ e p = 0 →
    e ∈ (LinearMap.range L.toLinearMap)ᗮ → p ∈ (LinearMap.range L.toLinearMap)ᗮ →
    let s : {t : ℝ // 0<t} := ⟨1/2,by norm_num⟩
    let θ := nativePhase (fun x => b+k x) 0 s
    WeightedJetBound J nativeScale (Metric.ball 0 1)
      (metricError L (fun _ => 1) θ (fun _ => e) (fun _ => p) μ) (μ^2*K*(1/2)) := by
  let φ := fun x : D => b+k x
  let O : Set D := Metric.ball 0 1
  let block : Set D := Metric.closedBall 0 1
  have hφ : ContDiffOn ℝ ∞ φ Set.univ := (contDiff_const.add k.contDiff).contDiffOn
  obtain ⟨K,hK,h⟩ := exists_uniform_physical_circle_jet_bound (N:=3) J φ
    (K:=block) (Ω:=Set.univ) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hφ 1 zero_le_one
  refine ⟨K,hK,?_⟩
  intro L e p μ hee hpp hep hne hnp s θ
  let point := fun y : D => (0:D)+(s:ℝ) • y
  have hwin : ∀ x ∈ O, point x ∈ block := by
    intro x hx
    have hxn : ‖x‖ < 1 := by simpa [O,Metric.mem_ball,dist_zero_right] using hx
    simp only [point, block, Metric.mem_closedBall, dist_zero_right, zero_add,norm_smul,s]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have hn (z : V) (hz : inner ℝ z z = 1) : ‖z‖ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  have hflat : fderiv ℝ (L : D → V) = fun _ => L := funext (fun _ => L.fderiv)
  have brow (E : V) (v w : D) : WeightedJetBound J nativeScale O
      (pairedRow (L : D → V) (fun _ => E) v w) (|μ| * 0) := by
    have eq : pairedRow (L : D → V) (fun _ => E) v w = 0 := by
      funext x
      simp [pairedRow,oldProjected,hflat]
    simp only [eq,mul_zero]
    exact ⟨le_rfl,fun j _ x _ => by simp⟩
  have z := h μ 0 le_rfl 0 s nativeScale (by norm_num [s]) (by norm_num [s,nativeScale])
    O O Metric.isOpen_ball Set.Subset.rfl (L : D → V) (fun _ => 1) (fun _ => e) (fun _ => p)
    hwin L.contDiff.contDiffOn contDiffOn_const contDiffOn_const contDiffOn_const
    (constant_budget (J+1) _ (1:ℝ) (by norm_num))
    (constant_budget (J+1) _ e (hn _ hee)) (constant_budget (J+1) _ p (hn _ hpp))
    (fun x _ => by simpa only [Function.comp_apply,L.fderiv] using And.intro hne hnp)
    (fun _ _ => ⟨hee,hpp,hep⟩) (fun v w _ _ => ⟨brow e v w,brow p v w⟩)
  simpa only [Function.comp_def, O, φ, θ, nativeScale, div_one, zero_add, s] using z.2

#print axioms CriticalEmbedding.Installation.NativePhysicalCircleJets.exists_uniform_physical_circle_jet_bound
#print axioms CriticalEmbedding.Installation.NativePhysicalCircleJets.physical_metricError_apply
