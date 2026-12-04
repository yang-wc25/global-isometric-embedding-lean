import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for an individual differentiated metric pairing on one material
coordinate buffer. The position maps and their derivatives use that same
chart. The tangent directions held fixed during differentiation are vectors
of its coordinate model. -/

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace BigOperators ContDiff

namespace CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One scaled grade of a smooth inner-product pairing. The scale is distributed
over the two factors separately in each Leibniz term. -/
theorem weighted_inner_jet_le {k : ℕ} {s : Set E} {x : E} {f g : E → V}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    {δ a b : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i f s x‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i g s x‖ ≤ b) :
    δ^k * ‖iteratedFDerivWithin ℝ k (fun y => ⟪f y, g y⟫) s x‖ ≤ (2:ℝ)^k * (a*b) := by
  have hprod := (innerSL ℝ (E := V)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hf hg hs hx (n := k) le_rfl (norm_innerSL_le ℝ)
  have ha₀ : 0 ≤ a :=
    (mul_nonneg (pow_nonneg hδ 0) (norm_nonneg _)).trans (ha 0 (Nat.zero_le k))
  have hsum : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
    exact_mod_cast Nat.sum_range_choose k
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (pow_nonneg hδ k)
    _ = ∑ i ∈ Finset.range (k+1), δ^k * ((k.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f s x‖ * ‖iteratedFDerivWithin ℝ (k-i) g s x‖) :=
      Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (a*b) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hscale : δ^k = δ^i * δ^(k-i) := by rw [← pow_add, Nat.add_sub_of_le hik]
      calc
        _ = (k.choose i : ℝ) * ((δ^i * ‖iteratedFDerivWithin ℝ i f s x‖) *
              (δ^(k-i) * ‖iteratedFDerivWithin ℝ (k-i) g s x‖)) := by rw [hscale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (ha i hik) (hb (k-i) (Nat.sub_le k i))
          (mul_nonneg (pow_nonneg hδ _) (norm_nonneg _)) ha₀) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, hsum]

/-- The actual directional velocity of a position on a fixed buffer. -/
def nativeVelocityOn (s : Set E) (A : E → V) (u : E) (x : E) : V :=
  fderivWithin ℝ A s x u

/-- One fixed-direction velocity inherits each operator-valued velocity grade. -/
theorem weighted_nativeVelocityOn_jet_le {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    {A : E → V} {k : ℕ} (hA : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A s) (u : E)
    {δ a : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖ ≤ a) :
    ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (nativeVelocityOn s A u) s x‖ ≤ ‖u‖*a := by
  have hv : ContDiffOn ℝ k (fderivWithin ℝ A s) s := hA.fderivWithin hs.uniqueDiffOn le_rfl
  intro i hi
  have hd := norm_iteratedFDerivWithin_clm_apply_const (c := u) (n := i) (hv x hx)
    hs.uniqueDiffOn hx (by exact_mod_cast hi)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (pow_nonneg hδ i)
    _ = ‖u‖ * (δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha i hi) (norm_nonneg _)

/-- The elementary metric pairing of two actual positions on a material chart.
For A = B this is a component of the induced metric on the buffer. -/
def nativeMetricPairOn (s : Set E) (A B : E → V) (u v : E) (x : E) : ℝ :=
  ⟪nativeVelocityOn s A u x, nativeVelocityOn s B v x⟫

theorem weighted_nativeMetricPairOn_jet_le {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    {A B : E → V} {k : ℕ}
    (hA : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A s) (hB : ContDiffOn ℝ ((k : ℕ∞ω) + 1) B s)
    (u v : E) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ B s) s x‖ ≤ b) :
    δ^k * ‖iteratedFDerivWithin ℝ k (nativeMetricPairOn s A B u v) s x‖ ≤
      (2:ℝ)^k * (a*b) * (‖u‖*‖v‖) := by
  have hDA : ContDiffOn ℝ k (fderivWithin ℝ A s) s := hA.fderivWithin hs.uniqueDiffOn le_rfl
  have hDB : ContDiffOn ℝ k (fderivWithin ℝ B s) s := hB.fderivWithin hs.uniqueDiffOn le_rfl
  have hAu : ContDiffOn ℝ k (nativeVelocityOn s A u) s := hDA.clm_apply contDiffOn_const
  have hBv : ContDiffOn ℝ k (nativeVelocityOn s B v) s := hDB.clm_apply contDiffOn_const
  calc
    _ ≤ _ := weighted_inner_jet_le hAu hBv hs.uniqueDiffOn hx hδ
      (weighted_nativeVelocityOn_jet_le hs hx hA u hδ ha)
      (weighted_nativeVelocityOn_jet_le hs hx hB v hδ hb)
    _ = _ := by ring

/-- The symmetric cross term of two maps in a fixed material coordinate buffer,
including its two derivative pairings before taking the norm. -/
theorem weighted_nativeMetricCrossOn_jet_le {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    {A B : E → V} {k : ℕ}
    (hA : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A s) (hB : ContDiffOn ℝ ((k : ℕ∞ω) + 1) B s)
    (u v : E) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ B s) s x‖ ≤ b) :
    δ^k * ‖iteratedFDerivWithin ℝ k (nativeMetricPairOn s A B u v + nativeMetricPairOn s B A u v) s x‖ ≤
      2 * (2:ℝ)^k * (a*b) * (‖u‖*‖v‖) := by
  have hDA : ContDiffOn ℝ k (fderivWithin ℝ A s) s := hA.fderivWithin hs.uniqueDiffOn le_rfl
  have hDB : ContDiffOn ℝ k (fderivWithin ℝ B s) s := hB.fderivWithin hs.uniqueDiffOn le_rfl
  have hpAB : ContDiffOn ℝ k (nativeMetricPairOn s A B u v) s :=
    (hDA.clm_apply contDiffOn_const).inner ℝ (hDB.clm_apply contDiffOn_const)
  have hpBA : ContDiffOn ℝ k (nativeMetricPairOn s B A u v) s :=
    (hDB.clm_apply contDiffOn_const).inner ℝ (hDA.clm_apply contDiffOn_const)
  rw [iteratedFDerivWithin_add_apply (hpAB x hx) (hpBA x hx) hs.uniqueDiffOn hx]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)
    _ = _ := mul_add _ _ _
    _ ≤ _ := add_le_add (weighted_nativeMetricPairOn_jet_le hs hx hA hB u v hδ ha hb)
      (weighted_nativeMetricPairOn_jet_le hs hx hB hA u v hδ hb ha)
    _ = _ := by ring

#print axioms weighted_inner_jet_le
#print axioms weighted_nativeVelocityOn_jet_le
#print axioms weighted_nativeMetricPairOn_jet_le
#print axioms weighted_nativeMetricCrossOn_jet_le

end CriticalEmbedding.Correction.Phase1
