import CriticalEmbedding.Convergence.MetricHistory

/-!
# High tables at one attained block start

The prices in this file are selected from the actual smooth starting position
on finitely many compact observation sets.  They precede every choice of a
finite prolongation and every choice of its duration.  The zeroth operation
uses an arbitrary inherited width in `[0,1]`; every later operation uses the
actual last outgoing width of this same block.

The original residual is never divided by the current amplitude while these
high tables are established.  This is the order of estimates required in
manuscript lines 3591–3634 before applying the high-grade transfer theorem.
-/

noncomputable section

open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence

open Correction.Phase1 Installation Smoothing

/-- The exact amplitude after `l` repetitions from this attained start. -/
def prolongationAmplitude (x : ℝ) (l : ℕ) : ℝ := x ^ ((65 / 32 : ℝ) ^ l)

/-- All outgoing widths within one block use its one elected exponent. -/
def prolongationOutgoingWidth (x : ℝ) (r : ℕ) (β : ℝ) (l : ℕ) : ℝ :=
  prolongationAmplitude x l ^ (blockExponent r + 2 * β)

/-- The incoming width is inherited only at the first operation.  Thereafter
it is the outgoing width of the operation actually performed immediately before. -/
def prolongationIncomingWidth (x : ℝ) (r : ℕ) (β u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | l + 1 => prolongationOutgoingWidth x r β l

theorem prolongationIncomingWidth_bounds {x β u₀ : ℝ} (r N : ℕ)
    (hx : 0 < x) (hx1 : x < 1) (hβ : 0 ≤ β) (hu₀ : 0 ≤ u₀) (hu₁ : u₀ ≤ 1) :
    0 ≤ prolongationIncomingWidth x r β u₀ N ∧
      prolongationIncomingWidth x r β u₀ N ≤ 1 := by
  cases N with
  | zero => exact ⟨hu₀, hu₁⟩
  | succ N =>
    have hp : 0 < prolongationAmplitude x N := Real.rpow_pos_of_pos hx _
    have hsmall : prolongationAmplitude x N ≤ 1 :=
      Real.rpow_le_one hx.le hx1.le (by positivity)
    have hA : 0 ≤ blockExponent r + 2 * β := by
      linarith only [blockExponent_pos r, hβ]
    exact ⟨Real.rpow_nonneg hp.le _, Real.rpow_le_one hp.le hsmall hA⟩

section Position

variable {E F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A common price for every position derivative `D^(3+i)`, on every finite
prolongation of the same start.  No high norm of a future position is an input. -/
theorem exists_uniform_prolongation_position_price
    (W₀ : N → F) (observe : E → N) {T : Set E} (hT : IsCompact T)
    (hW₀ : ∀ y ∈ T, ContDiffAt ℝ ∞ (W₀ ∘ observe) y)
    (r m : ℕ) {x β C : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hC : 0 ≤ C) :
    ∃ P : ℝ, 0 ≤ P ∧
      ∀ (W V : ℕ → N → F) (start length : ℕ) (u₀ : ℝ),
        0 ≤ u₀ → u₀ ≤ 1 → W start = W₀ →
        (∀ l < length, W (start + l + 1) = W (start + l) + V (start + l)) →
        (∀ l < length, ∀ y ∈ T, ContDiffAt ℝ ∞ (V (start + l) ∘ observe) y) →
        (∀ l < length, ∀ y ∈ T, ∀ i ≤ m,
          prolongationOutgoingWidth x r β l ^ (i + 2) *
            ‖iteratedFDeriv ℝ (i + 2) (fderiv ℝ (V (start + l) ∘ observe)) y‖ ≤
              C * prolongationAmplitude x l ^ (2 / 5 : ℝ)) →
        ∀ y ∈ T, ∀ i ≤ m,
          prolongationIncomingWidth x r β u₀ length ^ i *
            ‖iteratedFDeriv ℝ (3 + i) (W (start + length) ∘ observe) y‖ ≤ P := by
  obtain ⟨S, hS, startPrice⟩ := exists_compact_start_jet_price (W₀ ∘ observe) m hT hW₀
  let Q := x ^ (1 / 3 : ℝ) / (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1)))
  have hQ : 0 ≤ Q := div_nonneg (Real.rpow_nonneg hx.le _)
    (sub_nonneg.mpr (Real.rpow_le_one hx.le hx1.le (by norm_num)))
  refine ⟨S + C * Q, add_nonneg hS (mul_nonneg hC hQ), ?_⟩
  intro W V start length u₀ hu₀ hu₁ first step regular velocity y hy i hi
  cases length with
  | zero =>
    simp only [prolongationIncomingWidth, Nat.add_zero, first]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hu₀ hu₁)).trans
      (startPrice i hi y hy)).trans (le_add_of_nonneg_right (mul_nonneg hC hQ))
  | succ length =>
    have hstart : ContDiffAt ℝ (3 + i : ℕ) (W start ∘ observe) y := by
      rw [first]
      exact (hW₀ y hy).of_le (by simp)
    have estimate := finite_installed_higher_jet W V observe y start r length i
      hx hx1 hβ₀ hβ hC hstart
      (fun l hl ↦ (regular l (by omega) y hy).of_le (by simp))
      (fun l hl ↦ step l (by omega))
      (fun l hl ↦ velocity l (by omega) y hy i hi)
    change prolongationOutgoingWidth x r β length ^ i *
        ‖iteratedFDeriv ℝ (3 + i) (W (start + (length + 1)) ∘ observe) y‖ ≤
      prolongationOutgoingWidth x r β length ^ i *
        ‖iteratedFDeriv ℝ (3 + i) (W start ∘ observe) y‖ +
      C * ((if i = 0 then 1 else prolongationOutgoingWidth x r β length) * Q) at estimate
    have hb := prolongationIncomingWidth_bounds r (length + 1) hx hx1 hβ₀ hu₀ hu₁
    have hwidth₀ : 0 ≤ prolongationOutgoingWidth x r β length := hb.1
    have hwidth₁ : prolongationOutgoingWidth x r β length ≤ 1 := hb.2
    have firstTerm : prolongationOutgoingWidth x r β length ^ i *
        ‖iteratedFDeriv ℝ (3 + i) (W start ∘ observe) y‖ ≤ S := by
      rw [first]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hwidth₀ hwidth₁)).trans
        (startPrice i hi y hy)
    have factor : (if i = 0 then 1 else prolongationOutgoingWidth x r β length) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact hwidth₁
    have lastTerm :
        C * ((if i = 0 then 1 else prolongationOutgoingWidth x r β length) * Q) ≤ C * Q :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hQ factor) hC
    exact estimate.trans (add_le_add firstTerm lastTerm)

end Position

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) physicalBlockChartSeminorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- The unnormalized original tensor, the higher position and the full
gradient table share prices chosen before the history.  The atlas and the
actual smooth start are fixed, but the duration and intermediate corrections
are arbitrary.  The low table belongs to the current attained map, and the
velocity table belongs to the very increments in its recurrence. -/
theorem exists_uniform_physical_prolongation_prices
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    {μ : ℝ} (hμ : μ ≠ 0) (Fstar W₀ : M → V)
    (hstar : ContMDiff IM IV ∞ Fstar) (hW₀ : ContMDiff IM IV ∞ W₀)
    (atlas : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ a, atlas a ∈ IsManifold.maximalAtlas IM ∞ M)
    (T : ι → Set (E n)) (hT : ∀ a, IsCompact (T a)) (hsub : ∀ a, T a ⊆ (atlas a).target)
    (r m : ℕ) {x β C L : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ H P : ℝ, 0 ≤ H ∧ 0 ≤ P ∧
      ∀ (W U : ℕ → M → V) (start length : ℕ) (u₀ : ℝ),
        0 ≤ u₀ → u₀ ≤ 1 → W start = W₀ →
        (∀ l < length, W (start + l + 1) = W (start + l) + U (start + l)) →
        (∀ l < length, ContMDiff IM IV ∞ (U (start + l))) →
        (∀ a, ∀ y ∈ T a, ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ (k + 1) (W (start + length) ∘ (atlas a).symm) y‖ ≤ L) →
        (∀ l < length, ∀ a, ∀ y ∈ T a, ∀ i ≤ m,
          prolongationOutgoingWidth x r β l ^ (i + 2) *
            ‖iteratedFDeriv ℝ (i + 2) (fderiv ℝ (U (start + l) ∘ (atlas a).symm)) y‖ ≤
              C * prolongationAmplitude x l ^ (2 / 5 : ℝ)) →
        ∀ a, ∀ y ∈ T a, ∀ k ≤ m,
          (prolongationIncomingWidth x r β u₀ length ^ k *
            ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ
              (Fstar + μ • W (start + length)) (atlas a)) y‖ ≤ H) ∧
          (prolongationIncomingWidth x r β u₀ length ^ k *
            ‖iteratedFDeriv ℝ (3 + k) (W (start + length) ∘ (atlas a).symm) y‖ ≤ P) ∧
          prolongationIncomingWidth x r β u₀ length ^ k *
            ‖iteratedFDeriv ℝ (k + 1) (W (start + length) ∘ (atlas a).symm) y‖ ≤ P := by
  classical
  obtain ⟨H, hH, tensor⟩ := exists_uniform_original_metric_atlas_history g hμ Fstar W₀
    hstar hW₀ atlas hatlas T hT hsub r m hx hx1 hβ₀ hβ hC hL
  have each (a : ι) := exists_uniform_prolongation_position_price W₀
    ((atlas a).symm : E n → M) (hT a)
    (fun y hy ↦ (hW₀.contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (hatlas a) (hsub a hy))).contDiffAt)
    r m hx hx1 hβ₀ hβ hC
  choose p hp positionPrice using each
  let P := max L (∑ a, p a)
  have hP : 0 ≤ P := hL.trans (le_max_left _ _)
  have onePrice (a : ι) : p a ≤ P :=
    (Finset.single_le_sum (s := Finset.univ) (f := p) (fun b _ ↦ hp b)
      (Finset.mem_univ a)).trans (le_max_right _ _)
  refine ⟨H, P, hH, hP, ?_⟩
  intro W U start length u₀ hu₀ hu₁ first step regular low velocity a y hy k hk
  have hwidth := prolongationIncomingWidth_bounds r length hx hx1 hβ₀ hu₀ hu₁
  have high (i : ℕ) (hi : i ≤ m) :
      prolongationIncomingWidth x r β u₀ length ^ i *
        ‖iteratedFDeriv ℝ (3 + i) (W (start + length) ∘ (atlas a).symm) y‖ ≤ P := by
    apply le_trans _ (onePrice a)
    exact positionPrice a W U start length u₀ hu₀ hu₁ first step
      (fun l hl z hz ↦ ((regular l hl).contMDiffAt.comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (hatlas a) (hsub a hz))).contDiffAt)
      (fun l hl z hz i hi ↦ velocity l hl a z hz i hi) y hy i hi
  refine ⟨?_, high k hk, ?_⟩
  · cases length with
    | zero =>
      simp only [prolongationIncomingWidth, Nat.add_zero, first]
      exact (tensor a).1 u₀ hu₀ hu₁ y hy k hk
    | succ length =>
      exact (tensor a).2 W U start length first (fun l hl ↦ step l (by omega))
        (fun l hl ↦ regular l (by omega)) y hy (low a y hy)
        (fun l hl i hi ↦ velocity l (by omega) a y hy i hi) k hk
  · by_cases hk2 : k ≤ 2
    · exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hwidth.1 hwidth.2)).trans
        (low a y hy k hk2)).trans (le_max_left _ _)
    · have hi : k - 2 ≤ m := (Nat.sub_le k 2).trans hk
      have order : 3 + (k - 2) = k + 1 := by omega
      have h := high (k - 2) hi
      rw [order] at h
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hwidth.1 hwidth.2 (Nat.sub_le k 2)) (norm_nonneg _)).trans h

end CriticalEmbedding.Convergence
