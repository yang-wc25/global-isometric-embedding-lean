import CriticalEmbedding.Installation.NativeCircleTensor
open CriticalEmbedding.Installation.NativeCircleTensor

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleRowJets
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleJets

local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem constant_budget {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (g : G) (hg : ‖g‖ ≤ 1) :
    WeightedJetBound J nativeScale (Set.univ : Set D) (fun _ => g) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro j _ x _
  cases j with
  | zero => simpa [nativeScale] using hg
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

private theorem constant_positive {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (g : G) (K : ℝ) (hK : 0 ≤ K) :
    positiveJets J (Set.univ : Set D) (fun _ => g) K :=
  ⟨hK, fun j _ x _ => by simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)] using hK⟩

-- The whole Euclidean line is nonempty. A constant real phase, both normal
-- columns and unit amplitude on an affine old graph give zero purchased
-- error through every requested grade, even for negative mu.
example (J : ℕ) (L : D →L[ℝ] V) (e p : V) (μ : ℝ)
    (hee : inner ℝ e e = 1) (hpp : inner ℝ p p = 1) (hep : inner ℝ e p = 0)
    (hne : e ∈ (LinearMap.range L.toLinearMap)ᗮ) (hnp : p ∈ (LinearMap.range L.toLinearMap)ᗮ) :
    WeightedJetBound J nativeScale Set.univ
      (metricError L (fun _ => 1) (fun _ => 0) (fun _ => e) (fun _ => p) μ) 0 := by
  obtain ⟨K,_,hb⟩ := exists_uniform_metricError_jet_bound (n:=1) (N:=3) J 1 zero_le_one
  have hnorm (z : V) (hz : inner ℝ z z = 1) : ‖z‖ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  have hflat : fderiv ℝ (L : D → V) = fun _ => L := funext (fun _ => L.fderiv)
  have row (E : V) (v w : D) : pairedRow (L : D → V) (fun _ => E) v w = 0 := by
    funext x
    simp [pairedRow, oldProjected, hflat]
  have rowB (E : V) (v w : D) : WeightedJetBound J nativeScale Set.univ
      (pairedRow (L : D → V) (fun _ => E) v w) (|μ| * 0) := by
    simp only [row, mul_zero]
    exact ⟨le_rfl,fun j _ x _ => by simp⟩
  have bc := constant_budget J (1:ℝ) (by norm_num)
  have bs := constant_budget J (0:ℝ) (by norm_num)
  have h := hb μ 0 0 le_rfl zero_le_one le_rfl Set.univ Set.univ isOpen_univ Set.Subset.rfl
    (L : D → V) (fun _ => 1) (fun _ => 0) (fun _ => e) (fun _ => p) L.contDiff.contDiffOn
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
    (fun x _ => by simpa only [L.fderiv] using And.intro hne hnp) (fun _ _ => ⟨hee,hpp,hep⟩)
    bc (constant_budget J e (hnorm _ hee)) (constant_budget J p (hnorm _ hpp))
    (by simpa only [Real.cos_zero] using bc) (by simpa only [Real.sin_zero] using bs)
    (constant_positive J (1:ℝ) _ (by norm_num)) (constant_positive J e _ (by norm_num))
    (constant_positive J p _ (by norm_num)) (constant_positive J (0:ℝ) _ zero_le_one) (fun v w _ _ => ⟨rowB e v w, rowB p v w⟩)
  simpa only [add_zero,mul_zero] using h.2

#print axioms CriticalEmbedding.Installation.NativeCircleTensor.metricError
#print axioms CriticalEmbedding.Installation.NativeCircleTensor.metricError_apply
#print axioms CriticalEmbedding.Installation.NativeCircleTensor.metricError_contDiffOn
#print axioms CriticalEmbedding.Installation.NativeCircleTensor.norm_jet_of_unit_slots
#print axioms CriticalEmbedding.Installation.NativeCircleTensor.exists_uniform_metricError_jet_bound
