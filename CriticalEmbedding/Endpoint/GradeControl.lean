import CriticalEmbedding.Convergence.Checks.BlockBudget
import CriticalEmbedding.Convergence.Checks.ScaleMargins
import CriticalEmbedding.Foundations.Target

/-!
# All-order chart bounds from the physical correction blocks

Operations retain their natural-number indices. The cost on those indices is
summable by the block quotas. For a fixed chart and derivative order only
finitely many early blocks can have an inadequate grade (TeX 3664–3672).
-/

noncomputable section

open Manifold Filter
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

/-- The actual recurrence and observed grade of TeX 3474–3479 reach every
fixed derivative order. In closed form the quantity under the floor is
`8 * (130/129)^r`. -/
theorem observedGrade_tendsto_of_blockScale (a : ℕ → ℝ) (hzero : a 0 = 1 / 32768)
    (hsucc : ∀ r, a (r + 1) = (129 / 130 : ℝ) * a r) :
    Tendsto (fun r ↦ Convergence.Checks.observedGrade (a r)) atTop atTop := by
  have hscale (r : ℕ) : a r = (1 / 32768 : ℝ) * (129 / 130 : ℝ) ^ r := by
    induction r with
    | zero => simpa using hzero
    | succ r ih =>
      rw [hsucc, ih, pow_succ]
      ring
  have hrecip (r : ℕ) : 1 / (4096 * a r) = (130 / 129 : ℝ) ^ r * 8 := by
    simp only [hscale, one_div, mul_inv_rev, ← inv_pow]
    norm_num
    ring
  have hpow : Tendsto (fun r : ℕ ↦ (130 / 129 : ℝ) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htimes : Tendsto (fun r : ℕ ↦ (130 / 129 : ℝ) ^ r * 8) atTop atTop :=
    hpow.atTop_mul_const (by norm_num)
  have hfloor : Tendsto (fun r ↦ ⌊1 / (4096 * a r)⌋₊) atTop atTop := by
    simpa only [hrecip, Function.comp_def] using tendsto_nat_floor_atTop.comp htimes
  exact tendsto_atTop_mono (fun _ ↦ le_max_right _ _) hfloor

/-- The two control inputs of the smooth series theorem follow from estimates
at each block's attained grade, all on the same physical chart about each point. -/
theorem chartControl_of_finiteBlocks {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    (U : ℕ → M → E N) (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (grade : ℕ → ℕ) (hgrade : Tendsto grade atTop atTop)
    (ht : 0 ≤ t) (hquota : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ O : Set (E n),
      IsOpen O ∧ extChartAt 𝓘(ℝ, E n) x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt 𝓘(ℝ, E n) x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt 𝓘(ℝ, E n) x).symm) O y‖ ≤ C * t j)) :
    Summable t ∧ ∀ x : M, ∃ O : Set (E n),
      IsOpen O ∧ extChartAt 𝓘(ℝ, E n) x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt 𝓘(ℝ, E n) x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt 𝓘(ℝ, E n) x).symm) O y‖ ≤ C * t j) := by
  classical
  refine ⟨Convergence.Checks.summable_of_block_quotas t quota B ht hquota hcover hblock, ?_⟩
  let blockOf (j : ℕ) := (hcover j).exists.choose
  have hmem (j : ℕ) : j ∈ B (blockOf j) := (hcover j).exists.choose_spec
  have hblocks : Tendsto blockOf atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    apply Filter.Tendsto.cofinite_of_finite_preimage_singleton
    intro r
    apply (B r).finite_toSet.subset
    intro j hj
    have heq : blockOf j = r := hj
    exact heq ▸ hmem j
  intro x
  obtain ⟨O, hOpen, hx, hSmooth, hBounds⟩ := hchart x
  refine ⟨O, hOpen, hx, hSmooth, ?_⟩
  intro k
  obtain ⟨C, hC⟩ := hBounds k
  obtain ⟨J, hJ⟩ := Filter.tendsto_atTop_atTop.mp (hgrade.comp hblocks) k
  exact ⟨C, J, fun j hj y hy ↦ hC (blockOf j) (hJ j hj) j (hmem j) y hy⟩

#print axioms observedGrade_tendsto_of_blockScale
#print axioms chartControl_of_finiteBlocks

end CriticalEmbedding.Endpoint
