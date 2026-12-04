import CriticalEmbedding.Installation.TangentProfileBudget

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TangentPrimitive
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.TangentGramJets
open CriticalEmbedding.Installation.TangentProfileBudget

#print axioms TangentProfileBudget.exists_uniform_sine_position_budget
#print axioms TangentProfileBudget.exists_physical_sine_gram_budget

local notation "E" => EuclideanSpace ℝ (Fin 1)

-- Nonempty Euclidean observation ball. At its center the same two constants
-- control the true first velocity and the whole divided Gram for every
-- width, phase offset and raw input in the given physical class.
example (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (B a M R A : ℝ) (ha : 0 < a)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ H ≥ 0, ∃ G ≥ 0, ∀ angle : ℝ, ∀ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ 1 →
    ∀ (P : E → E) (p : E → StrongDual ℝ E), ContDiff ℝ ∞ P → ContDiff ℝ ∞ p →
    (∀ y ∈ ball (0 : E) 1, fderiv ℝ P (0 + (s : ℝ) • y) ∈ FirstJetClass.firstJets B a) →
    (∀ j ≤ 1, ∀ y ∈ ball (0 : E) 1,
      (s : ℝ)^j * ‖iteratedFDeriv ℝ j (fderiv ℝ P) (0 + (s : ℝ) • y)‖ ≤ M) →
    (∀ j ≤ 1, ∀ y ∈ ball (0 : E) 1,
      (s : ℝ)^j * ‖iteratedFDeriv ℝ j p (0 + (s : ℝ) • y)‖ ≤ R) →
    let W := sinePosition (nativePosition P 0 s) (fun y => p (0 + (s : ℝ) • y))
      (fun y => angle + nativePhase φ 0 s y)
    ‖fderiv ℝ W 0‖ ≤ H ∧
      ∀ (Z : E → E), ContDiffOn ℝ 1 Z (ball 0 1) → WeightedJetBound 1 nativeScale (ball 0 1) Z A →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ‖dividedChange Z W μ 0‖ ≤ μ*G := by
  obtain ⟨H,hH,G,hG,h⟩ := exists_physical_sine_gram_budget (N := 1) 0 φ
    (K := closedBall 0 1) (Ω := univ) (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
    hφ.contDiffOn B a M R A ha hM hR hA
  refine ⟨H,hH,G,hG,?_⟩
  intro angle s hs P p hP hp hclass hjet hpjet W
  have hbuf (y : E) (hy : y ∈ ball (0 : E) 1) : (0 : E) + (s : ℝ) • y ∈ closedBall 0 1 := by
    have hy' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    simp only [zero_add, mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg s.property.le]
    simpa using mul_le_mul hs hy'.le (norm_nonneg _) zero_le_one
  obtain ⟨_,hwb,hG'⟩ := h angle 0 s hs P p (ball 0 1) isOpen_ball hP.contDiffOn hp.contDiffOn
    hbuf hclass hjet hpjet
  have hzero : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  constructor
  · simpa only [one_pow, one_mul, norm_iteratedFDeriv_one] using hwb.2 1 le_rfl 0 hzero
  · intro Z hZ hz μ hμ hμ1
    have hG₀ := (hG' Z hZ hz μ hμ hμ1).1.2 0 le_rfl 0 hzero
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hG₀
