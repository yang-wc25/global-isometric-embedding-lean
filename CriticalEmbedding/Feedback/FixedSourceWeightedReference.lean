import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Installation.NativeJets

/-!
# Uniform width for the later reference coefficients

The compact sets are the original physical cutoff supports. Their price
is independent of the later chart centers, chart radii and states.
The slope scales the allowed width, leaving the positive jet bound
uniform in the installed map. The raw Hessian is paid separately.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.Convergence
open Installation Smoothing

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {w:ℝ // 0<w}

private theorem pay_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ v : ℝ) (positive : 0 < μ) (k : ℕ) (x : E)
    (covered : v^k * ‖x‖ ≤ μ) :
    v^k * ‖μ⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
    mul_left_comm (v^k), inv_mul_le_iff₀ positive, mul_one]
  exact covered

/-- At every prescribed finite order, pay all strictly positive
coefficients on all later subwindows of the actual installed reference.
The bound is one even when the original slope is arbitrarily small. -/
theorem exists_fixed_source_weighted_reference
    (A : BufferedScalarAtlas idx n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (J : ℕ) :
    ∃ price ≥ (0:ℝ), ∀ μ : ℝ, 0 < μ →
    let widthCap := fixedSourceThreshold price 1 μ
    0 < widthCap ∧ widthCap ≤ 1 ∧
    ∀ (c : idx → X) (s : Pos), (s:ℝ) ≤ 1 →
    ∀ (i : idx) (K : Set X) (v : Pos), K ⊆ A.observationSet c s i → (v:ℝ) ≤ widthCap →
    let prior := nativePosition (F ∘ ((A.chart i).symm:X→M)) (c i) s
    ∀ k, 0 < k → k ≤ J → ∀ z ∈ K, (v:ℝ)^k * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖ ≤ 1 := by
  let chartMap := fun i => F ∘ ((A.chart i).symm:X→M)
  have regular (i : idx) (z : X) (hz : z ∈ tsupport (A.cutoff i)) :
      ContDiffAt ℝ ∞ (chartMap i) z :=
    ((smooth ((A.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart i) (A.supportCutoff i hz))).contDiffAt
  obtain ⟨price,nonnegative,table⟩ := exists_fixed_source_weighted_table
    (fun i => tsupport (A.cutoff i)) A.compactCutoff chartMap regular 2 J
  refine ⟨price,nonnegative,?_⟩
  intro μ hμ widthCap
  have paid := table 1 μ zero_lt_one hμ
  refine ⟨paid.1,paid.2.1.le,?_⟩
  intro c s small i K v inside below prior k positive high z hz
  have seen : c i + (s:ℝ) • z ∈ tsupport (A.cutoff i) := by
    have localSeen := inside hz
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at localSeen
    rwa [nativeOuterCutoff_tsupport] at localSeen
  have native := iteratedFDeriv_nativePosition_succ (chartMap i) (c i) s (k+1) z
    ((regular i _ seen).of_le (by simp))
  have bound := paid.2.2 v 1 v.2 below zero_lt_one le_rfl 0 i k positive high _ seen
  rw [Real.rpow_one,one_mul,Nat.sub_zero] at bound
  apply pay_slope μ (v:ℝ) hμ
  change (v:ℝ)^k * ‖iteratedFDeriv ℝ (k+1+1) (nativePosition (chartMap i) (c i) s) z‖ ≤ μ
  rw [native,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.2.le _)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.2.le small))
    (pow_nonneg v.2.le _)).trans bound

/-- Choose the entire later width schedule before the centers or states.
The original caller may request a smaller positive cap at each stage.
The stage zero and one purchases are left unchanged. -/
theorem exists_late_weighted_reference_widths
    (A : BufferedScalarAtlas idx n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (orders : ℕ → ℕ) (μ : ℝ) (hμ : 0 < μ)
    (request : ℕ → ℝ) (positive : ∀ j, 0 < request j) :
    ∃ bound : ℕ → ℝ, (∀ j, 0 < bound j ∧ bound j ≤ request j) ∧
      (∀ j, j ≤ 1 → bound j = request j) ∧
      ∀ j, 2 ≤ j → bound j ≤ 1 ∧
        ∀ (c : idx → X) (s : Pos), (s:ℝ) ≤ 1 →
        ∀ (i : idx) (K : Set X) (v : Pos), K ⊆ A.observationSet c s i → (v:ℝ) ≤ bound j →
        let prior := nativePosition (F ∘ ((A.chart i).symm:X→M)) (c i) s
        ∀ k, 0 < k → k ≤ orders j → ∀ z ∈ K,
          (v:ℝ)^k * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖ ≤ 1 := by
  choose price _nonnegative pay using fun j => exists_fixed_source_weighted_reference A F smooth (orders j)
  let cap := fun j => fixedSourceThreshold (price j) 1 μ
  let bound := fun j => if j ≤ 1 then request j else min (request j) (cap j)
  refine ⟨bound,?_,?_,?_⟩
  · intro j
    by_cases early : j ≤ 1
    · simp only [bound,early,ite_true]
      exact ⟨positive j, le_rfl⟩
    · simp only [bound,early,ite_false]
      exact ⟨lt_min (positive j) (pay j μ hμ).1,min_le_left _ _⟩
  · intro j early
    simp only [bound,early,ite_true]
  intro j late
  have under : bound j ≤ cap j := by
    have more : ¬j ≤ 1 := by omega
    simp only [bound,more,ite_false]
    exact min_le_right _ _
  refine ⟨under.trans (pay j μ hμ).2.1,?_⟩
  intro c s small i K v inside below
  exact (pay j μ hμ).2.2 c s small i K v inside (below.trans under)

end CriticalEmbedding.Convergence
end
