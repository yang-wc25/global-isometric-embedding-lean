import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-!
# Exact Fourier-table invariance and formal-mean superposition under smooth mean shifts

For a primary weight `U` whose oscillatory modes have nonzero single-letter integer labels
(in particular for any `MixedPrimaryCover L U`), adding a pure smooth mean field `W : M → Y`
to `U.weight.mean` leaves all oscillatory slots and integer labels unchanged. Consequently:

1. **Exact mixed-label invariance**: every label `m` with `2 ≤ m.support.card` has the exact
   same cosine, sine, and `foldedIntegerSource` values in `L.forcing (shiftMean U W hW) ... 0`
   as in `L.forcing U ... 0`. Hence all mixed (`≥ 2`-letter) `MixedIntegerWord.reads` and
   mixed active return words transfer with zero error and zero modification across every
   displaced wing of polarization.
2. **Exact zero-frequency formal-mean shift**: `(mixedChartLift L (shiftMean U W hW) ... 0).formalMean`
   shifts from `(mixedChartLift L U ... 0).formalMean` by the explicit smooth symmetric tensor
   `-(⟪d(U.mean) u, dW v⟫ + ⟪dW u, d(U.mean) v⟫ + ⟪dW u, dW v⟫)` (and simply `-⟪dW u, dW v⟫`
   when `U.weight.mean = 0`).
3. **Exact nonzero-character forcing shift**: for any nonzero label `m`, the forcing difference
   between `shiftMean U W hW` and `U` is purely linear in `weightChartVelocity e W` and sums
   only over oscillatory modes whose label is `±m`.
4. **Parameter-stripped `MaterialGridMeanData` superposition**: arbitrary linear combinations
   (`|a| + |b| ≤ 1`) and smooth-tensor mean corrections (`SmoothMeanCorrection`,
   `materialGridMeanData_shiftMean_of_correction`) combine a base `MaterialGridMeanData` for `U`
   with a smooth normal-mean correction for the mean-shift tensor, without `maxHeartbeats` inflation.
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace

namespace CriticalEmbedding.Convergence.NeonMeanShift

open Endpoint Installation Correction.Phase1 Smoothing

section AbstractTrigGram

variable {L G V : Type*} [AddCommGroup G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem trigGramCoefficients_apply_fst (S : Finset L) (k : L → G) (A B C Dv : L → V) (m : G) :
    (trigGramCoefficients S k A B C Dv).1 m =
      ∑ i ∈ S, ∑ j ∈ S,
        ((if k i - k j = m then (⟪A i, C j⟫ + ⟪B i, Dv j⟫) / 2 else 0) +
         (if k i + k j = m then (⟪A i, C j⟫ - ⟪B i, Dv j⟫) / 2 else 0)) := by
  let eval : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ :=
    { toFun := fun p ↦ p.1 m
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change eval (trigGramCoefficients S k A B C Dv) = _
  unfold trigGramCoefficients
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (Finsupp.single (k i - k j) ((⟪A i, C j⟫ + ⟪B i, Dv j⟫) / 2) +
    Finsupp.single (k i + k j) ((⟪A i, C j⟫ - ⟪B i, Dv j⟫) / 2)) m = _
  simp only [Finsupp.add_apply, Finsupp.single_apply]

private theorem trigGramCoefficients_apply_snd (S : Finset L) (k : L → G) (A B C Dv : L → V) (m : G) :
    (trigGramCoefficients S k A B C Dv).2 m =
      ∑ i ∈ S, ∑ j ∈ S,
        ((if k i - k j = m then (⟪B i, C j⟫ - ⟪A i, Dv j⟫) / 2 else 0) +
         (if k i + k j = m then (⟪B i, C j⟫ + ⟪A i, Dv j⟫) / 2 else 0)) := by
  let eval : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ :=
    { toFun := fun p ↦ p.2 m
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change eval (trigGramCoefficients S k A B C Dv) = _
  unfold trigGramCoefficients
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (Finsupp.single (k i - k j) ((⟪B i, C j⟫ - ⟪A i, Dv j⟫) / 2) +
    Finsupp.single (k i + k j) ((⟪B i, C j⟫ + ⟪A i, Dv j⟫) / 2)) m = _
  simp only [Finsupp.add_apply, Finsupp.single_apply]

private theorem option_sum_eval {α : Type*} [Fintype α] (f : Option α → Option α → ℝ) :
    ∑ i : Option α, ∑ j : Option α, f i j =
      f none none + (∑ a : α, f none (some a)) + (∑ a : α, f (some a) none) +
        ∑ a : α, ∑ b : α, f (some a) (some b) := by
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  ring

private theorem trigGramCoefficients_option_shift_none_eq_of_avoid
    {α : Type*} [Fintype α] (k : Option α → G) (hk0 : k none = 0)
    (A A' B C C' Dv : Option α → V)
    (hA : ∀ a : α, A' (some a) = A (some a))
    (hC : ∀ a : α, C' (some a) = C (some a))
    (m : G) (hm0 : m ≠ 0) (havoid : ∀ a : α, k (some a) ≠ m ∧ -k (some a) ≠ m) :
    (trigGramCoefficients Finset.univ k A' B C' Dv).1 m =
      (trigGramCoefficients Finset.univ k A B C Dv).1 m ∧
    (trigGramCoefficients Finset.univ k A' B C' Dv).2 m =
      (trigGramCoefficients Finset.univ k A B C Dv).2 m := by
  have h00_sub : k none - k none ≠ m := by rw [hk0, sub_self]; exact hm0.symm
  have h00_add : k none + k none ≠ m := by rw [hk0, add_zero]; exact hm0.symm
  have h0a_sub (a : α) : k none - k (some a) ≠ m := by
    rw [hk0, zero_sub]; exact (havoid a).2
  have h0a_add (a : α) : k none + k (some a) ≠ m := by
    rw [hk0, zero_add]; exact (havoid a).1
  have ha0_sub (a : α) : k (some a) - k none ≠ m := by
    rw [hk0, sub_zero]; exact (havoid a).1
  have ha0_add (a : α) : k (some a) + k none ≠ m := by
    rw [hk0, add_zero]; exact (havoid a).1
  constructor
  · rw [trigGramCoefficients_apply_fst, trigGramCoefficients_apply_fst,
      option_sum_eval, option_sum_eval]
    simp only [h00_sub, h00_add, h0a_sub, h0a_add, ha0_sub, ha0_add, ↓reduceIte, add_zero,
      Finset.sum_const_zero, hA, hC]
  · rw [trigGramCoefficients_apply_snd, trigGramCoefficients_apply_snd,
      option_sum_eval, option_sum_eval]
    simp only [h00_sub, h00_add, h0a_sub, h0a_add, ha0_sub, ha0_add, ↓reduceIte, add_zero,
      Finset.sum_const_zero, hA, hC]

private theorem trigGramCoefficients_option_shift_none_zero
    {α : Type*} [Fintype α] (k : Option α → G) (hk0 : k none = 0)
    (hknz : ∀ a : α, k (some a) ≠ 0)
    (A B C Dv : Option α → V) (δA δC : V) (hB0 : B none = 0) (hD0 : Dv none = 0)
    (A' C' : Option α → V)
    (hA0 : A' none = A none + δA) (hA : ∀ a : α, A' (some a) = A (some a))
    (hC0 : C' none = C none + δC) (hC : ∀ a : α, C' (some a) = C (some a)) :
    (trigGramCoefficients Finset.univ k A' B C' Dv).1 0 =
      (trigGramCoefficients Finset.univ k A B C Dv).1 0 +
        (⟪A none, δC⟫ + ⟪δA, C none⟫ + ⟪δA, δC⟫) := by
  have h00_sub : k none - k none = 0 := by rw [hk0, sub_self]
  have h00_add : k none + k none = 0 := by rw [hk0, add_zero]
  have h0a_sub (a : α) : k none - k (some a) ≠ 0 := by
    rw [hk0, zero_sub, neg_ne_zero]; exact hknz a
  have h0a_add (a : α) : k none + k (some a) ≠ 0 := by
    rw [hk0, zero_add]; exact hknz a
  have ha0_sub (a : α) : k (some a) - k none ≠ 0 := by
    rw [hk0, sub_zero]; exact hknz a
  have ha0_add (a : α) : k (some a) + k none ≠ 0 := by
    rw [hk0, add_zero]; exact hknz a
  rw [trigGramCoefficients_apply_fst, trigGramCoefficients_apply_fst,
    option_sum_eval, option_sum_eval]
  simp only [h00_sub, h00_add, h0a_sub, h0a_add, ha0_sub, ha0_add, ↓reduceIte,
    hB0, hD0, inner_zero_left, add_zero, sub_zero, Finset.sum_const_zero,
    hA0, hC0, hA, hC, inner_add_left, inner_add_right]
  ring

private theorem trigGramCoefficients_option_shift_none_diff
    {α : Type*} [Fintype α] (k : Option α → G) (hk0 : k none = 0)
    (A B C Dv : Option α → V) (δA δC : V) (hB0 : B none = 0) (hD0 : Dv none = 0)
    (A' C' : Option α → V)
    (hA0 : A' none = A none + δA) (hA : ∀ a : α, A' (some a) = A (some a))
    (hC0 : C' none = C none + δC) (hC : ∀ a : α, C' (some a) = C (some a))
    (m : G) (hm0 : m ≠ 0) :
    (trigGramCoefficients Finset.univ k A' B C' Dv).1 m -
      (trigGramCoefficients Finset.univ k A B C Dv).1 m =
      (∑ a : α,
        ((if -k (some a) = m then ⟪δA, C (some a)⟫ / 2 else 0) +
         (if k (some a) = m then ⟪δA, C (some a)⟫ / 2 else 0))) +
      (∑ a : α,
        ((if k (some a) = m then ⟪A (some a), δC⟫ / 2 else 0) +
         (if k (some a) = m then ⟪A (some a), δC⟫ / 2 else 0))) ∧
    (trigGramCoefficients Finset.univ k A' B C' Dv).2 m -
      (trigGramCoefficients Finset.univ k A B C Dv).2 m =
      (∑ a : α,
        ((if -k (some a) = m then -(⟪δA, Dv (some a)⟫ / 2) else 0) +
         (if k (some a) = m then ⟪δA, Dv (some a)⟫ / 2 else 0))) +
      (∑ a : α,
        ((if k (some a) = m then ⟪B (some a), δC⟫ / 2 else 0) +
         (if k (some a) = m then ⟪B (some a), δC⟫ / 2 else 0))) := by
  have h00_sub : k none - k none ≠ m := by rw [hk0, sub_self]; exact hm0.symm
  have h00_add : k none + k none ≠ m := by rw [hk0, add_zero]; exact hm0.symm
  have h0a_sub (a : α) : k none - k (some a) = -k (some a) := by rw [hk0, zero_sub]
  have h0a_add (a : α) : k none + k (some a) = k (some a) := by rw [hk0, zero_add]
  have ha0_sub (a : α) : k (some a) - k none = k (some a) := by rw [hk0, sub_zero]
  have ha0_add (a : α) : k (some a) + k none = k (some a) := by rw [hk0, add_zero]
  constructor
  · rw [trigGramCoefficients_apply_fst, trigGramCoefficients_apply_fst,
      option_sum_eval, option_sum_eval]
    simp only [h00_sub, h00_add, h0a_sub, h0a_add, ha0_sub, ha0_add, ↓reduceIte,
      hB0, hD0, inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_add,
      hA0, hC0, hA, hC, inner_add_left, inner_add_right]
    have h1 : ∀ a : α,
        ((if -k (some a) = m then (⟪A none, C (some a)⟫ + ⟪δA, C (some a)⟫) / 2 else 0) +
         (if k (some a) = m then (⟪A none, C (some a)⟫ + ⟪δA, C (some a)⟫) / 2 else 0)) -
        ((if -k (some a) = m then ⟪A none, C (some a)⟫ / 2 else 0) +
         (if k (some a) = m then ⟪A none, C (some a)⟫ / 2 else 0)) =
        (if -k (some a) = m then ⟪δA, C (some a)⟫ / 2 else 0) +
        (if k (some a) = m then ⟪δA, C (some a)⟫ / 2 else 0) := by
      intro a; split_ifs <;> ring
    have h2 : ∀ a : α,
        ((if k (some a) = m then (⟪A (some a), C none⟫ + ⟪A (some a), δC⟫) / 2 else 0) +
         (if k (some a) = m then (⟪A (some a), C none⟫ + ⟪A (some a), δC⟫) / 2 else 0)) -
        ((if k (some a) = m then ⟪A (some a), C none⟫ / 2 else 0) +
         (if k (some a) = m then ⟪A (some a), C none⟫ / 2 else 0)) =
        (if k (some a) = m then ⟪A (some a), δC⟫ / 2 else 0) +
        (if k (some a) = m then ⟪A (some a), δC⟫ / 2 else 0) := by
      intro a; split_ifs <;> ring
    calc
      _ = (∑ a : α,
            (((if -k (some a) = m then (⟪A none, C (some a)⟫ + ⟪δA, C (some a)⟫) / 2 else 0) +
              (if k (some a) = m then (⟪A none, C (some a)⟫ + ⟪δA, C (some a)⟫) / 2 else 0)) -
             ((if -k (some a) = m then ⟪A none, C (some a)⟫ / 2 else 0) +
              (if k (some a) = m then ⟪A none, C (some a)⟫ / 2 else 0)))) +
          (∑ a : α,
            (((if k (some a) = m then (⟪A (some a), C none⟫ + ⟪A (some a), δC⟫) / 2 else 0) +
              (if k (some a) = m then (⟪A (some a), C none⟫ + ⟪A (some a), δC⟫) / 2 else 0)) -
             ((if k (some a) = m then ⟪A (some a), C none⟫ / 2 else 0) +
              (if k (some a) = m then ⟪A (some a), C none⟫ / 2 else 0)))) := by
        simp only [Finset.sum_sub_distrib]; ring
      _ = _ := by simp only [h1, h2]
  · rw [trigGramCoefficients_apply_snd, trigGramCoefficients_apply_snd,
      option_sum_eval, option_sum_eval]
    simp only [h00_sub, h00_add, h0a_sub, h0a_add, ha0_sub, ha0_add, ↓reduceIte,
      hB0, hD0, inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_sub, zero_add,
      hA0, hC0, hA, hC, inner_add_left, inner_add_right]
    have h1 : ∀ a : α,
        ((if -k (some a) = m then -(⟪A none, Dv (some a)⟫ + ⟪δA, Dv (some a)⟫) / 2 else 0) +
         (if k (some a) = m then (⟪A none, Dv (some a)⟫ + ⟪δA, Dv (some a)⟫) / 2 else 0)) -
        ((if -k (some a) = m then -(⟪A none, Dv (some a)⟫) / 2 else 0) +
         (if k (some a) = m then ⟪A none, Dv (some a)⟫ / 2 else 0)) =
        (if -k (some a) = m then -(⟪δA, Dv (some a)⟫ / 2) else 0) +
        (if k (some a) = m then ⟪δA, Dv (some a)⟫ / 2 else 0) := by
      intro a; split_ifs <;> ring
    have h2 : ∀ a : α,
        ((if k (some a) = m then (⟪B (some a), C none⟫ + ⟪B (some a), δC⟫) / 2 else 0) +
         (if k (some a) = m then (⟪B (some a), C none⟫ + ⟪B (some a), δC⟫) / 2 else 0)) -
        ((if k (some a) = m then ⟪B (some a), C none⟫ / 2 else 0) +
         (if k (some a) = m then ⟪B (some a), C none⟫ / 2 else 0)) =
        (if k (some a) = m then ⟪B (some a), δC⟫ / 2 else 0) +
        (if k (some a) = m then ⟪B (some a), δC⟫ / 2 else 0) := by
      intro a; split_ifs <;> ring
    calc
      _ = (∑ a : α,
            (((if -k (some a) = m then -(⟪A none, Dv (some a)⟫ + ⟪δA, Dv (some a)⟫) / 2 else 0) +
              (if k (some a) = m then (⟪A none, Dv (some a)⟫ + ⟪δA, Dv (some a)⟫) / 2 else 0)) -
             ((if -k (some a) = m then -(⟪A none, Dv (some a)⟫) / 2 else 0) +
              (if k (some a) = m then ⟪A none, Dv (some a)⟫ / 2 else 0)))) +
          (∑ a : α,
            (((if k (some a) = m then (⟪B (some a), C none⟫ + ⟪B (some a), δC⟫) / 2 else 0) +
              (if k (some a) = m then (⟪B (some a), C none⟫ + ⟪B (some a), δC⟫) / 2 else 0)) -
             ((if k (some a) = m then ⟪B (some a), C none⟫ / 2 else 0) +
              (if k (some a) = m then ⟪B (some a), C none⟫ / 2 else 0)))) := by
        simp only [Finset.sum_sub_distrib]; ring
      _ = _ := by simp only [h1, h2]

private theorem trigGramCoefficients_bipartite_fst
    {α : Type*} [Fintype α] (k : α → G) (LA LB RA RB : α → V) (m : G) :
    (trigGramCoefficients Finset.univ (Sum.elim k k)
      (fun j : α ⊕ α ↦ (Sum.elim (fun a ↦ (LA a, LB a)) (fun _ ↦ (0, 0)) j).1)
      (fun j : α ⊕ α ↦ (Sum.elim (fun a ↦ (LA a, LB a)) (fun _ ↦ (0, 0)) j).2)
      (fun j : α ⊕ α ↦ (Sum.elim (fun _ ↦ (0, 0)) (fun a ↦ (RA a, RB a)) j).1)
      (fun j : α ⊕ α ↦ (Sum.elim (fun _ ↦ (0, 0)) (fun a ↦ (RA a, RB a)) j).2)).1 m =
      (trigGramCoefficients Finset.univ k LA LB RA RB).1 m := by
  rw [trigGramCoefficients_apply_fst, trigGramCoefficients_apply_fst]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div, ite_self,
    Finset.sum_const_zero, zero_add]
  rfl

private theorem trigGramCoefficients_bipartite_snd
    {α : Type*} [Fintype α] (k : α → G) (LA LB RA RB : α → V) (m : G) :
    (trigGramCoefficients Finset.univ (Sum.elim k k)
      (fun j : α ⊕ α ↦ (Sum.elim (fun a ↦ (LA a, LB a)) (fun _ ↦ (0, 0)) j).1)
      (fun j : α ⊕ α ↦ (Sum.elim (fun a ↦ (LA a, LB a)) (fun _ ↦ (0, 0)) j).2)
      (fun j : α ⊕ α ↦ (Sum.elim (fun _ ↦ (0, 0)) (fun a ↦ (RA a, RB a)) j).1)
      (fun j : α ⊕ α ↦ (Sum.elim (fun _ ↦ (0, 0)) (fun a ↦ (RA a, RB a)) j).2)).2 m =
      (trigGramCoefficients Finset.univ k LA LB RA RB).2 m := by
  rw [trigGramCoefficients_apply_snd, trigGramCoefficients_apply_snd]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div, ite_self,
    Finset.sum_const_zero, zero_add]
  rfl

private theorem avoid_of_support_card_ge_two {κ : Type*} [DecidableEq κ]
    {m l : κ →₀ ℤ} (hm : 2 ≤ m.support.card) (hl : l.support.card ≤ 1) :
    l ≠ m ∧ -l ≠ m := by
  constructor
  · intro h
    subst h
    omega
  · intro h
    have hcard : (-l).support.card = l.support.card := by simp only [Finsupp.support_neg]
    rw [h] at hcard
    omega

end AbstractTrigGram

section WeightShiftInvariance

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- Add a smooth mean perturbation `W` to a `MixedPhysicalWeight`, preserving every oscillatory
mode, wavelength, and integer label identically. -/
def shiftMean (U : Weight) (W : M → Y) (hW : ContMDiff IM IY ∞ W) : Weight where
  weight := { U.weight with
    mean := U.weight.mean + W
    meanSmooth := U.weight.meanSmooth.add hW }
  label := U.label

/-- Adding a smooth mean preserves `MixedPrimaryCover` with identical `countRate` and `loss`. -/
def shiftMeanCover {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (W : M → Y) (hW : ContMDiff IM IY ∞ W) :
    MixedPrimaryCover L (shiftMean U W hW) where
  primary := cover.primary
  source := cover.source
  body := cover.body
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

omit [DecidableEq κ] in
theorem primaryCover_label_ne_zero {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (a : Fin U.weight.count) : U.label a ≠ 0 := by
  rcases cover.label a with h | h <;> rw [h] <;> simp

omit [DecidableEq κ] in
theorem primaryCover_label_support_card_le_one {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (a : Fin U.weight.count) : (U.label a).support.card ≤ 1 := by
  rcases cover.label a with h | h <;> rw [h] <;> simp

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem weightChartVelocity_zero (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e (0 : M → Y) z u = 0 := by
  change actualVelocity (I := IM) (fun _ : M ↦ (0 : Y)) (e.symm z) (inverseChartTangent e z u) = 0
  unfold actualVelocity
  simp [mfderiv_const]

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem weightChartVelocity_add (e : OpenPartialHomeomorph M X) {P Q : M → Y}
    (hP : ContMDiff IM IY ∞ P) (hQ : ContMDiff IM IY ∞ Q) (z u : X) :
    weightChartVelocity e (P + Q) z u =
      weightChartVelocity e P z u + weightChartVelocity e Q z u := by
  unfold weightChartVelocity actualVelocity
  rw [ambientDerivative_add P Q hP hQ (e.symm z)]
  rfl

private theorem realVelocityCoefficients_none {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    realVelocityCoefficients T e z u none = (weightChartVelocity e W.mean z u, 0) := by
  unfold realVelocityCoefficients weightFourierVelocity demodulatedVelocity
  simp only [weightPhaseSlot, weightRealSlot, weightImagSlot, inv_one, one_mul,
    weightChartVelocity_zero, PiLp.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  apply Prod.ext
  · ext c
    simp only [WithLp.ofLp_toLp, Complex.ofReal_re]
  · ext c
    simp only [WithLp.ofLp_toLp, Complex.ofReal_im, neg_zero, PiLp.zero_apply]

private theorem physicalGramCoefficients_self_eq_direct
    (U : Weight) (φ : κ → X → ℝ) (lam : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : Row) :
    let K := U.carriers φ lam
    let T := WeightCarrierTable.integer U.weight U.label φ lam
    (physicalGramCoefficients K K e z u v).1 m =
      (trigGramCoefficients Finset.univ K.slotLabel
        (fun j ↦ (realVelocityCoefficients T e z u j).1)
        (fun j ↦ (realVelocityCoefficients T e z u j).2)
        (fun j ↦ (realVelocityCoefficients T e z v j).1)
        (fun j ↦ (realVelocityCoefficients T e z v j).2)).1 m ∧
    (physicalGramCoefficients K K e z u v).2 m =
      (trigGramCoefficients Finset.univ K.slotLabel
        (fun j ↦ (realVelocityCoefficients T e z u j).1)
        (fun j ↦ (realVelocityCoefficients T e z u j).2)
        (fun j ↦ (realVelocityCoefficients T e z v j).1)
        (fun j ↦ (realVelocityCoefficients T e z v j).2)).2 m := by
  intro K T
  constructor
  · exact trigGramCoefficients_bipartite_fst K.slotLabel
      (fun j ↦ (realVelocityCoefficients T e z u j).1)
      (fun j ↦ (realVelocityCoefficients T e z u j).2)
      (fun j ↦ (realVelocityCoefficients T e z v j).1)
      (fun j ↦ (realVelocityCoefficients T e z v j).2) m
  · exact trigGramCoefficients_bipartite_snd K.slotLabel
      (fun j ↦ (realVelocityCoefficients T e z u j).1)
      (fun j ↦ (realVelocityCoefficients T e z u j).2)
      (fun j ↦ (realVelocityCoefficients T e z v j).1)
      (fun j ↦ (realVelocityCoefficients T e z v j).2) m

/-- **Exact mixed-label invariance under smooth mean shifts.**
If every oscillatory mode of `U` has support size `≤ 1` (e.g. from `MixedPrimaryCover L U`),
then for every mixed integer label `m` (`2 ≤ m.support.card`), `L.forcing (shiftMean U W hW) ... 0`
agrees identically with `L.forcing U ... 0` at `m` (both cosine and sine channels). -/
theorem forcing_mixed_eq_of_shiftMean (L : Site) (U : Weight) (W : M → Y)
    (hW : ContMDiff IM IY ∞ W) (hsingle : ∀ a, (U.label a).support.card ≤ 1)
    (b : «ι») (u v z : X) (m : Row) (hm : 2 ≤ m.support.card) :
    (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b u v z).1 m =
      (L.forcing U U U 0 b u v z).1 m ∧
    (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b u v z).2 m =
      (L.forcing U U U 0 b u v z).2 m := by
  have hm0 : m ≠ 0 := by
    intro hz; subst hz; simp at hm
  have havoid : ∀ a : Fin U.weight.count,
      (U.carriers (L.phase b) (L.wavelength b)).slotLabel (some a) ≠ m ∧
      -(U.carriers (L.phase b) (L.wavelength b)).slotLabel (some a) ≠ m := fun a ↦
    avoid_of_support_card_ge_two hm (hsingle a)
  let V := shiftMean U W hW
  have hslot : (V.carriers (L.phase b) (L.wavelength b)).slotLabel =
      (U.carriers (L.phase b) (L.wavelength b)).slotLabel := by
    funext j; cases j <;> rfl
  let Tu := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
  let Tv := WeightCarrierTable.integer V.weight V.label (L.phase b) (L.wavelength b)
  have hsame (x : X) (a : Fin U.weight.count) :
      realVelocityCoefficients Tv (L.chart b) z x (some a) =
        realVelocityCoefficients Tu (L.chart b) z x (some a) := rfl
  have hB (j : Option (Fin U.weight.count)) (x : X) :
      (realVelocityCoefficients Tv (L.chart b) z x j).2 =
        (realVelocityCoefficients Tu (L.chart b) z x j).2 := by
    cases j with
    | none =>
      change (realVelocityCoefficients Tv (L.chart b) z x (none : Option (Fin V.weight.count))).2 =
        (realVelocityCoefficients Tu (L.chart b) z x (none : Option (Fin U.weight.count))).2
      rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    | some a => exact congrArg Prod.snd (hsame x a)
  have hgram := trigGramCoefficients_option_shift_none_eq_of_avoid
    (U.carriers (L.phase b) (L.wavelength b)).slotLabel rfl
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).1)
    (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z u j).1)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).2)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).1)
    (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z v j).1)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).2)
    (fun a ↦ congrArg Prod.fst (hsame u a))
    (fun a ↦ congrArg Prod.fst (hsame v a))
    m hm0 havoid
  have hBu : (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z u j).2) =
      (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).2) := funext fun j ↦ hB j u
  have hBv : (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z v j).2) =
      (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).2) := funext fun j ↦ hB j v
  have hdV := physicalGramCoefficients_self_eq_direct V (L.phase b) (L.wavelength b) (L.chart b) z u v m
  have hdU := physicalGramCoefficients_self_eq_direct U (L.phase b) (L.wavelength b) (L.chart b) z u v m
  change (-(physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).1 m =
    (-(physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).1 m ∧
    (-(physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).2 m =
    (-(physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).2 m
  simp only [Prod.fst_neg, Prod.snd_neg, Finsupp.neg_apply]
  dsimp only [Tv, Tu] at hgram hBu hBv
  rw [hdV.1, hdV.2, hdU.1, hdU.2, hslot, hBu, hBv]
  exact ⟨congrArg Neg.neg hgram.1, congrArg Neg.neg hgram.2⟩

/-- Exact `foldedIntegerSource` invariance on all mixed (`2 ≤ m.support.card`) labels. -/
theorem foldedIntegerSource_mixed_eq_of_shiftMean (L : Site) (U : Weight) (W : M → Y)
    (hW : ContMDiff IM IY ∞ W) (hsingle : ∀ a, (U.label a).support.card ≤ 1)
    (b : «ι») (u v z : X) (m : Row) (hm : 2 ≤ m.support.card) :
    foldedIntegerSource
      (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b u v z) m =
      foldedIntegerSource (L.forcing U U U 0 b u v z) m := by
  have hm_neg : 2 ≤ (-m).support.card := by simpa only [Finsupp.support_neg] using hm
  have hpos := forcing_mixed_eq_of_shiftMean L U W hW hsingle b u v z m hm
  have hneg := forcing_mixed_eq_of_shiftMean L U W hW hsingle b u v z (-m) hm_neg
  unfold foldedIntegerSource
  rw [hpos.1, hpos.2, hneg.1, hneg.2]

/-- Convenience specialization using `MixedPrimaryCover L U`. -/
theorem foldedIntegerSource_mixed_eq_of_primaryCover (L : Site) (U : Weight)
    (cover : MixedPrimaryCover L U) (W : M → Y) (hW : ContMDiff IM IY ∞ W)
    (b : «ι») (u v z : X) (m : Row) (hm : 2 ≤ m.support.card) :
    foldedIntegerSource
      (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b u v z) m =
      foldedIntegerSource (L.forcing U U U 0 b u v z) m :=
  foldedIntegerSource_mixed_eq_of_shiftMean L U W hW
    (primaryCover_label_support_card_le_one cover) b u v z m hm

/-- Every mixed (`2 ≤ word.label.support.card`) `MixedIntegerWord.reads` transfers identically
between `U` and `shiftMean U W hW`. -/
theorem mixedIntegerWord_reads_iff_of_shiftMean
    {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U : Weight) (W : M → Y)
    (hW : ContMDiff IM IY ∞ W) (hsingle : ∀ a, (U.label a).support.card ≤ 1)
    (word : MixedIntegerWord κ «ι» S F n q) (hD : 2 ≤ word.label.support.card)
    (e : OpenPartialHomeomorph M X) (b : «ι») (mask : X → ℝ) :
    word.reads j e (L.chart b) mask
      (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b) ↔
    word.reads j e (L.chart b) mask (L.forcing U U U 0 b) := by
  unfold MixedIntegerWord.reads
  constructor <;> intro h y hy inside a c
  · have := h y hy inside a c
    simpa only [foldedIntegerSource_mixed_eq_of_shiftMean L U W hW hsingle b _ _ _ word.label hD] using this
  · have := h y hy inside a c
    simpa only [foldedIntegerSource_mixed_eq_of_shiftMean L U W hW hsingle b _ _ _ word.label hD] using this

/-- Every active mixed return word (`2 ≤ m.support.card`) of `shiftMean U W hW` has a unique
oriented representative (`m = a ∨ m = -a`) in `selectedReturnWordSet` for `U`, and vice versa. -/
theorem selectedReturnWordSet_mixed_partner_of_shiftMean
    (L : Site) (U : Weight) (W : M → Y) (hW : ContMDiff IM IY ∞ W)
    (hsingle : ∀ a, (U.label a).support.card ≤ 1)
    (P : Finset κ) (k : ℕ) (O : Set X) (b : «ι»)
    (hwords : ∀ y ∈ O, ∀ u v, IntegerTableOn P k (L.forcing U U U 0 b u v y))
    {m : Row} (hm : m ∈ selectedReturnWordSet P k O
      (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b))
    (hmix : 2 ≤ m.support.card) :
    ∃! a, a ∈ selectedReturnWordSet P k O (L.forcing U U U 0 b) ∧ (m = a ∨ m = -a) := by
  obtain ⟨hm0, _, _, y, hy, u, v, hact⟩ := selectedReturnWordSet_spec hm
  rw [foldedIntegerSource_mixed_eq_of_shiftMean L U W hW hsingle b u v y m hmix] at hact
  exact selectedReturnWordSet_complete hwords hy u v hm0 hact

/-- **Exact zero-frequency `formalMean` shift identity under smooth mean shifts.**
If every oscillatory mode of `U` has nonzero integer label (e.g. from `MixedPrimaryCover L U`),
then the quadratic formal mean shifts by the exact smooth symmetric tensor
`-(⟪d(U.mean) u, dW v⟫ + ⟪dW u, d(U.mean) v⟫ + ⟪dW u, dW v⟫)`. -/
theorem formalMean_shiftMean_eq (L : Site) (U : Weight) (W : M → Y)
    (hW : ContMDiff IM IY ∞ W) (hnz : ∀ a, U.label a ≠ 0)
    (b : «ι») (u v z : X) :
    (mixedChartLift L (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0).formalMean
        b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z -
        (⟪weightChartVelocity (L.chart b) U.weight.mean z u,
          weightChartVelocity (L.chart b) W z v⟫ +
         ⟪weightChartVelocity (L.chart b) W z u,
          weightChartVelocity (L.chart b) U.weight.mean z v⟫ +
         ⟪weightChartVelocity (L.chart b) W z u,
          weightChartVelocity (L.chart b) W z v⟫) := by
  let V := shiftMean U W hW
  have hslot : (V.carriers (L.phase b) (L.wavelength b)).slotLabel =
      (U.carriers (L.phase b) (L.wavelength b)).slotLabel := by
    funext j; cases j <;> rfl
  let Tu := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
  let Tv := WeightCarrierTable.integer V.weight V.label (L.phase b) (L.wavelength b)
  have hsame (x : X) (a : Fin U.weight.count) :
      realVelocityCoefficients Tv (L.chart b) z x (some a) =
        realVelocityCoefficients Tu (L.chart b) z x (some a) := rfl
  have hB (j : Option (Fin U.weight.count)) (x : X) :
      (realVelocityCoefficients Tv (L.chart b) z x j).2 =
        (realVelocityCoefficients Tu (L.chart b) z x j).2 := by
    cases j with
    | none =>
      change (realVelocityCoefficients Tv (L.chart b) z x (none : Option (Fin V.weight.count))).2 =
        (realVelocityCoefficients Tu (L.chart b) z x (none : Option (Fin U.weight.count))).2
      rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    | some a => exact congrArg Prod.snd (hsame x a)
  have hBu : (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z u j).2) =
      (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).2) := funext fun j ↦ hB j u
  have hBv : (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z v j).2) =
      (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).2) := funext fun j ↦ hB j v
  have hA0 : (realVelocityCoefficients Tv (L.chart b) z u none).1 =
      (realVelocityCoefficients Tu (L.chart b) z u none).1 +
        weightChartVelocity (L.chart b) W z u := by
    change (realVelocityCoefficients Tv (L.chart b) z u (none : Option (Fin V.weight.count))).1 =
      (realVelocityCoefficients Tu (L.chart b) z u (none : Option (Fin U.weight.count))).1 +
        weightChartVelocity (L.chart b) W z u
    rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    exact weightChartVelocity_add (L.chart b) U.weight.meanSmooth hW z u
  have hC0 : (realVelocityCoefficients Tv (L.chart b) z v none).1 =
      (realVelocityCoefficients Tu (L.chart b) z v none).1 +
        weightChartVelocity (L.chart b) W z v := by
    change (realVelocityCoefficients Tv (L.chart b) z v (none : Option (Fin V.weight.count))).1 =
      (realVelocityCoefficients Tu (L.chart b) z v (none : Option (Fin U.weight.count))).1 +
        weightChartVelocity (L.chart b) W z v
    rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    exact weightChartVelocity_add (L.chart b) U.weight.meanSmooth hW z v
  have hBu0 : (realVelocityCoefficients Tu (L.chart b) z u none).2 = 0 := by
    rw [realVelocityCoefficients_none Tu]
  have hBv0 : (realVelocityCoefficients Tu (L.chart b) z v none).2 = 0 := by
    rw [realVelocityCoefficients_none Tu]
  have hgram := trigGramCoefficients_option_shift_none_zero
    (U.carriers (L.phase b) (L.wavelength b)).slotLabel rfl hnz
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).1)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).2)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).1)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).2)
    (weightChartVelocity (L.chart b) W z u)
    (weightChartVelocity (L.chart b) W z v)
    hBu0 hBv0
    (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z u j).1)
    (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z v j).1)
    hA0 (fun a ↦ congrArg Prod.fst (hsame u a))
    hC0 (fun a ↦ congrArg Prod.fst (hsame v a))
  have hAu0 : (realVelocityCoefficients Tu (L.chart b) z u none).1 =
      weightChartVelocity (L.chart b) U.weight.mean z u := by
    rw [realVelocityCoefficients_none Tu]
  have hAv0 : (realVelocityCoefficients Tu (L.chart b) z v none).1 =
      weightChartVelocity (L.chart b) U.weight.mean z v := by
    rw [realVelocityCoefficients_none Tu]
  rw [hAu0, hAv0] at hgram
  have hdV := (physicalGramCoefficients_self_eq_direct V (L.phase b) (L.wavelength b) (L.chart b) z u v 0).1
  have hdU := (physicalGramCoefficients_self_eq_direct U (L.phase b) (L.wavelength b) (L.chart b) z u v 0).1
  change quarticPacketComponent (L.chart b) u v L.demand.val z -
      (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
        (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).1 0 =
    (quarticPacketComponent (L.chart b) u v L.demand.val z -
      (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
        (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).1 0) - _
  have hgram' :
      (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
        (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).1 0 =
      (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
        (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).1 0 +
        (⟪weightChartVelocity (L.chart b) U.weight.mean z u,
          weightChartVelocity (L.chart b) W z v⟫ +
         ⟪weightChartVelocity (L.chart b) W z u,
          weightChartVelocity (L.chart b) U.weight.mean z v⟫ +
         ⟪weightChartVelocity (L.chart b) W z u,
          weightChartVelocity (L.chart b) W z v⟫) := by
    dsimp only [Tv, Tu] at hgram hBu hBv
    rw [hdV, hdU, hslot, hBu, hBv]
    exact hgram
  rw [hgram']
  ring

/-- When the primary `U` has zero smooth mean, shifting by `W` shifts `formalMean` solely by
`-⟪weightChartVelocity e W z u, weightChartVelocity e W z v⟫`. -/
theorem formalMean_shiftMean_of_zero_mean (L : Site) (U : Weight) (W : M → Y)
    (hW : ContMDiff IM IY ∞ W) (hnz : ∀ a, U.label a ≠ 0) (hzero : U.weight.mean = 0)
    (b : «ι») (u v z : X) :
    (mixedChartLift L (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0).formalMean
        b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z -
        ⟪weightChartVelocity (L.chart b) W z u,
          weightChartVelocity (L.chart b) W z v⟫ := by
  rw [formalMean_shiftMean_eq L U W hW hnz b u v z, hzero,
    weightChartVelocity_zero, weightChartVelocity_zero,
    inner_zero_left, inner_zero_right, zero_add, zero_add]

/-- Exact linear difference formula for any nonzero integer character `m ≠ 0` under a smooth
mean shift `W`. -/
theorem forcing_nonzero_shiftMean_diff (L : Site) (U : Weight) (W : M → Y)
    (hW : ContMDiff IM IY ∞ W) (b : «ι») (u v z : X) (m : Row) (hm0 : m ≠ 0) :
    let Tu := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
    let wu := weightChartVelocity (L.chart b) W z u
    let wv := weightChartVelocity (L.chart b) W z v
    (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b u v z).1 m -
      (L.forcing U U U 0 b u v z).1 m =
      -((∑ a : Fin U.weight.count,
          ((if -U.label a = m then ⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).1⟫ / 2 else 0) +
           (if U.label a = m then ⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).1⟫ / 2 else 0))) +
        (∑ a : Fin U.weight.count,
          ((if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).1, wv⟫ / 2 else 0) +
           (if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).1, wv⟫ / 2 else 0)))) ∧
    (L.forcing (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 b u v z).2 m -
      (L.forcing U U U 0 b u v z).2 m =
      -((∑ a : Fin U.weight.count,
          ((if -U.label a = m then -(⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).2⟫ / 2) else 0) +
           (if U.label a = m then ⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).2⟫ / 2 else 0))) +
        (∑ a : Fin U.weight.count,
          ((if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).2, wv⟫ / 2 else 0) +
           (if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).2, wv⟫ / 2 else 0)))) := by
  intro Tu wu wv
  let V := shiftMean U W hW
  have hslot : (V.carriers (L.phase b) (L.wavelength b)).slotLabel =
      (U.carriers (L.phase b) (L.wavelength b)).slotLabel := by
    funext j; cases j <;> rfl
  let Tv := WeightCarrierTable.integer V.weight V.label (L.phase b) (L.wavelength b)
  have hsame (x : X) (a : Fin U.weight.count) :
      realVelocityCoefficients Tv (L.chart b) z x (some a) =
        realVelocityCoefficients Tu (L.chart b) z x (some a) := rfl
  have hB (j : Option (Fin U.weight.count)) (x : X) :
      (realVelocityCoefficients Tv (L.chart b) z x j).2 =
        (realVelocityCoefficients Tu (L.chart b) z x j).2 := by
    cases j with
    | none =>
      change (realVelocityCoefficients Tv (L.chart b) z x (none : Option (Fin V.weight.count))).2 =
        (realVelocityCoefficients Tu (L.chart b) z x (none : Option (Fin U.weight.count))).2
      rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    | some a => exact congrArg Prod.snd (hsame x a)
  have hBu : (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z u j).2) =
      (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).2) := funext fun j ↦ hB j u
  have hBv : (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z v j).2) =
      (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).2) := funext fun j ↦ hB j v
  have hA0 : (realVelocityCoefficients Tv (L.chart b) z u none).1 =
      (realVelocityCoefficients Tu (L.chart b) z u none).1 + wu := by
    change (realVelocityCoefficients Tv (L.chart b) z u (none : Option (Fin V.weight.count))).1 =
      (realVelocityCoefficients Tu (L.chart b) z u (none : Option (Fin U.weight.count))).1 +
        weightChartVelocity (L.chart b) W z u
    rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    exact weightChartVelocity_add (L.chart b) U.weight.meanSmooth hW z u
  have hC0 : (realVelocityCoefficients Tv (L.chart b) z v none).1 =
      (realVelocityCoefficients Tu (L.chart b) z v none).1 + wv := by
    change (realVelocityCoefficients Tv (L.chart b) z v (none : Option (Fin V.weight.count))).1 =
      (realVelocityCoefficients Tu (L.chart b) z v (none : Option (Fin U.weight.count))).1 +
        weightChartVelocity (L.chart b) W z v
    rw [realVelocityCoefficients_none Tv, realVelocityCoefficients_none Tu]
    exact weightChartVelocity_add (L.chart b) U.weight.meanSmooth hW z v
  have hBu0 : (realVelocityCoefficients Tu (L.chart b) z u none).2 = 0 := by
    rw [realVelocityCoefficients_none Tu]
  have hBv0 : (realVelocityCoefficients Tu (L.chart b) z v none).2 = 0 := by
    rw [realVelocityCoefficients_none Tu]
  have hdiff := trigGramCoefficients_option_shift_none_diff
    (U.carriers (L.phase b) (L.wavelength b)).slotLabel rfl
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).1)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z u j).2)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).1)
    (fun j ↦ (realVelocityCoefficients Tu (L.chart b) z v j).2)
    wu wv hBu0 hBv0
    (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z u j).1)
    (fun j ↦ (realVelocityCoefficients Tv (L.chart b) z v j).1)
    hA0 (fun a ↦ congrArg Prod.fst (hsame u a))
    hC0 (fun a ↦ congrArg Prod.fst (hsame v a)) m hm0
  have hdV := physicalGramCoefficients_self_eq_direct V (L.phase b) (L.wavelength b) (L.chart b) z u v m
  have hdU := physicalGramCoefficients_self_eq_direct U (L.phase b) (L.wavelength b) (L.chart b) z u v m
  change (-(physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).1 m -
    (-(physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).1 m = _ ∧
    (-(physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).2 m -
    (-(physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)).2 m = _
  simp only [Prod.fst_neg, Prod.snd_neg, Finsupp.neg_apply]
  have h1 :
      (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
        (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).1 m -
      (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
        (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).1 m =
      (∑ a : Fin U.weight.count,
          ((if -U.label a = m then ⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).1⟫ / 2 else 0) +
           (if U.label a = m then ⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).1⟫ / 2 else 0))) +
        (∑ a : Fin U.weight.count,
          ((if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).1, wv⟫ / 2 else 0) +
           (if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).1, wv⟫ / 2 else 0))) := by
    dsimp only [Tv, Tu] at hdiff hBu hBv
    rw [hdV.1, hdU.1, hslot, hBu, hBv]
    exact hdiff.1
  have h2 :
      (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
        (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).2 m -
      (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
        (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v).2 m =
      (∑ a : Fin U.weight.count,
          ((if -U.label a = m then -(⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).2⟫ / 2) else 0) +
           (if U.label a = m then ⟪wu, (realVelocityCoefficients Tu (L.chart b) z v (some a)).2⟫ / 2 else 0))) +
        (∑ a : Fin U.weight.count,
          ((if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).2, wv⟫ / 2 else 0) +
           (if U.label a = m then ⟪(realVelocityCoefficients Tu (L.chart b) z u (some a)).2, wv⟫ / 2 else 0))) := by
    dsimp only [Tv, Tu] at hdiff hBu hBv
    rw [hdV.2, hdU.2, hslot, hBu, hBv]
    exact hdiff.2
  constructor <;> linarith only [h1, h2]

end WeightShiftInvariance

section MeanSuperposition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Scale a smooth mean field by an arbitrary real scalar `c`. -/
def scaleMeanField (c : ℝ) (P : QuarticMeanField n M) : QuarticMeanField n M :=
  ⟨c • P.field, (show ContDiff ℝ ∞ (fun v : Y ↦ c • v) from
    contDiff_id.const_smul c).contMDiff.comp P.smooth⟩

/-- Scale and restrict a `NormalMeanReading` by any scalar `c : ℝ` on any open subset `W ⊆ O`,
without altering rank or right-inverse assumptions. -/
theorem scaleMeanReading {G : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {O W : Set X} {read : X → X → X → ℝ}
    (c : ℝ) (live : NormalMeanReading G e σ P O read) (sub : W ⊆ O) :
    NormalMeanReading G e σ (scaleMeanField c P) W (fun u v z ↦ c * read u v z) := by
  cases live with
  | inactive outside =>
    have incl : tsupport (scaleMeanField c P).field ⊆ tsupport P.field :=
      tsupport_smul_subset_right (fun _ : M ↦ c) P.field
    simp only [mul_zero]
    exact .inactive (fun z hz h ↦ outside z (sub hz) (incl h))
  | active B inside same ann =>
    let A := { B with
      forcing := c • B.forcing
      forcingSmooth := B.forcingSmooth.const_smul c
      vanishes := fun z hz ho ↦ by
        rw [Pi.smul_apply, B.vanishes z hz ho, smul_zero] }
    have position (z : X) : A.position z = c • B.position z := by
      have coef : A.coefficient z = c • B.coefficient z := by
        ext v
        change (-1 / 2 : ℝ) *
            ((c • B.forcing z) (CriticalEmbedding.Phase1.metricRowRightInverse (B.metric z) (B.row z) v)) =
          c * ((-1 / 2 : ℝ) *
            (B.forcing z (CriticalEmbedding.Phase1.metricRowRightInverse (B.metric z) (B.row z) v)))
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      unfold NormalMeanChart.position
      rw [coef, map_smul, map_smul]
    refine NormalMeanReading.active A (sub.trans inside) ?_ ?_
    · intro z hz
      change c • (P.field ∘ (e.symm : X → M)) z = A.position z
      rw [same (sub hz), position]
    · intro z hz q hq
      change c * B.forcing z q = 0
      rw [ann z (sub hz) q hq, mul_zero]

private theorem norm_iteratedFDeriv_add_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : X → V} {z : X} {k : ℕ}
    (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
    ‖iteratedFDeriv ℝ k (f + g) z‖ ≤
      ‖iteratedFDeriv ℝ k f z‖ + ‖iteratedFDeriv ℝ k g z‖ := by
  rw [iteratedFDeriv_add_apply hf hg]
  exact norm_add_le _ _

private theorem norm_iteratedFDeriv_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {z : X} {k : ℕ} (c : ℝ) (hf : ContDiffAt ℝ k f z) :
    ‖iteratedFDeriv ℝ k (c • f) z‖ ≤ |c| * ‖iteratedFDeriv ℝ k f z‖ := by
  rw [iteratedFDeriv_const_smul_apply (a := c) hf, norm_smul, Real.norm_eq_abs]

/-- Additive superposition of `QuarticComponentJet` on the intersection of open windows. -/
theorem quarticComponentJet_add {f g : X → ℝ} {z : X} {k : ℕ} {δ a b : ℝ}
    (hf : QuarticComponentJet f z k δ a) (hg : QuarticComponentJet g z k δ b) (hδ : 0 ≤ δ) :
    Nonempty (QuarticComponentJet (fun y ↦ f y + g y) z k δ (a + b)) := by
  have rf := hf.reg.contDiffAt (hf.isOpen.mem_nhds hf.mem)
  have rg := hg.reg.contDiffAt (hg.isOpen.mem_nhds hg.mem)
  have op := hf.isOpen.inter hg.isOpen
  have mem : z ∈ hf.window ∩ hg.window := ⟨hf.mem, hg.mem⟩
  refine ⟨⟨_, op, mem, (rf.add rg).contDiffWithinAt, ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op mem]
  have ha := hf.bound
  have hb := hg.bound
  rw [iteratedFDerivWithin_of_isOpen k hf.isOpen hf.mem] at ha
  rw [iteratedFDerivWithin_of_isOpen k hg.isOpen hg.mem] at hb
  have hstep := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_add_le rf rg) (pow_nonneg hδ k)
  change δ ^ k * ‖iteratedFDeriv ℝ k (f + g) z‖ ≤ a + b
  linarith only [hstep, ha, hb]

/-- Scalar multiplication of `QuarticComponentJet`. -/
theorem quarticComponentJet_const_smul {f : X → ℝ} {z : X} {k : ℕ} {δ a : ℝ}
    (c : ℝ) (hf : QuarticComponentJet f z k δ a) (hδ : 0 ≤ δ) :
    Nonempty (QuarticComponentJet (fun y ↦ c * f y) z k δ (|c| * a)) := by
  have rf := hf.reg.contDiffAt (hf.isOpen.mem_nhds hf.mem)
  refine ⟨⟨hf.window, hf.isOpen, hf.mem, (rf.const_smul c).contDiffWithinAt, ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k hf.isOpen hf.mem]
  have ha := hf.bound
  rw [iteratedFDerivWithin_of_isOpen k hf.isOpen hf.mem] at ha
  have hstep := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le c rf) (pow_nonneg hδ k)
  calc
    δ ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ c * f y) z‖
        ≤ δ ^ k * (|c| * ‖iteratedFDeriv ℝ k f z‖) := hstep
    _ = |c| * (δ ^ k * ‖iteratedFDeriv ℝ k f z‖) := by ring
    _ ≤ |c| * a := mul_le_mul_of_nonneg_left ha (abs_nonneg c)

/-- Linear combination of two `QuarticComponentJet`s. -/
theorem quarticComponentJet_linearComb {f g : X → ℝ} {z : X} {k : ℕ} {δ a b α β : ℝ}
    (hf : QuarticComponentJet f z k δ a) (hg : QuarticComponentJet g z k δ b) (hδ : 0 ≤ δ) :
    Nonempty (QuarticComponentJet (fun y ↦ α * f y + β * g y) z k δ (|α| * a + |β| * b)) := by
  obtain ⟨hf'⟩ := quarticComponentJet_const_smul α hf hδ
  obtain ⟨hg'⟩ := quarticComponentJet_const_smul β hg hδ
  exact quarticComponentJet_add hf' hg' hδ

/-- Subadditivity of `meanObservationPrice` on smooth chart maps. -/
theorem meanObservationPrice_add_le {f g : X → Y} {z : X} (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    meanObservationPrice (f + g) z m δ ≤
      meanObservationPrice f z m δ + meanObservationPrice g z m δ := by
  unfold meanObservationPrice
  apply max_le
  · exact (norm_add_le (f z) (g z)).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_iteratedFDeriv_fderiv]
    have h := norm_iteratedFDeriv_add_le (k := j.val + 1) (hf.of_le (by simp)) (hg.of_le (by simp))
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hδ j.val)).trans_eq (by ring)

/-- Homogeneity of `meanObservationPrice` under scalar multiplication. -/
theorem meanObservationPrice_smul_le {f : X → Y} {z : X} (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (c : ℝ) (hf : ContDiffAt ℝ ∞ f z) :
    meanObservationPrice (c • f) z m δ ≤ |c| * meanObservationPrice f z m δ := by
  unfold meanObservationPrice
  apply max_le
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg c)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_iteratedFDeriv_fderiv]
    have h := norm_iteratedFDeriv_smul_le (k := j.val + 1) c (hf.of_le (by simp))
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hδ j.val)).trans_eq (by ring)

private theorem meanObservationPrice_linearComb_le {f g : X → Y} {z : X} (m : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (α β : ℝ) (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    meanObservationPrice (α • f + β • g) z m δ ≤
      |α| * meanObservationPrice f z m δ + |β| * meanObservationPrice g z m δ := by
  exact (meanObservationPrice_add_le m hδ (hf.const_smul α) (hg.const_smul β)).trans
    (add_le_add (meanObservationPrice_smul_le m hδ α hf) (meanObservationPrice_smul_le m hδ β hg))

private theorem smoothMeanChart {κ L : Type*} [DecidableEq κ] [Fintype L] [DecidableEq L]
    [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (a : L) (z : X) (hz : z ∈ site.obs a)
    (P : QuarticMeanField n M) :
    ContDiffAt ℝ ∞ (P.field ∘ ((site.chart a).symm : X → M)) z := by
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale) target
  exact (P.smooth.contMDiffAt.comp z inverse).contDiffAt

private theorem convex_pays_comb {A : ForcingSeedRate} {h δ τ x y a b : ℝ} {d : ℕ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hsum : |a| + |b| ≤ 1)
    (hx : A.Pays h δ τ d x) (hy : A.Pays h δ τ d y) :
    A.Pays h δ τ d (|a| * x + |b| * y) := by
  refine ⟨add_nonneg (mul_nonneg (abs_nonneg a) hx.nonneg) (mul_nonneg (abs_nonneg b) hy.nonneg), ?_⟩
  have h1 : |a| * x ≤ |a| * A.value h δ τ d := mul_le_mul_of_nonneg_left hx.bound (abs_nonneg a)
  have h2 : |b| * y ≤ |b| * A.value h δ τ d := mul_le_mul_of_nonneg_left hy.bound (abs_nonneg b)
  have hval := A.value_nonneg hh hδ τ d
  calc
    |a| * x + |b| * y ≤ (|a| + |b|) * A.value h δ τ d := by linarith only [h1, h2]
    _ ≤ 1 * A.value h δ τ d := mul_le_mul_of_nonneg_right hsum hval
    _ = A.value h δ τ d := one_mul _

private theorem convex_le_of_bounds {s x y a b B : ℝ} (hB : 0 ≤ B) (hsum : |a| + |b| ≤ 1)
    (hx : s * x ≤ B) (hy : s * y ≤ B) :
    s * (|a| * x + |b| * y) ≤ B := by
  have h1 : |a| * (s * x) ≤ |a| * B := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  have h2 : |b| * (s * y) ≤ |b| * B := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
  calc
    s * (|a| * x + |b| * y) = |a| * (s * x) + |b| * (s * y) := by ring
    _ ≤ (|a| + |b|) * B := by linarith only [h1, h2]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum hB
    _ = B := one_mul _

section GridMeanAlgebra

variable {κ L J S F : Type*} {q : ℕ} [DecidableEq κ] [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M]

/-- Transport `MaterialGridMeanData` across any pointwise equality of `formalMean`, keeping
the exact same summands, prices, and error budgets. -/
def materialGridMeanData_of_formalMean_eq
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ L n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U V Z U₀ V₀ Z₀ : MixedPhysicalWeight κ n M} {i : Fin 3}
    (A : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U₀ V₀ Z₀ i)
    (agree : let T := site.withMaterialPhases phase wave
      ∀ a u v y, (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y =
        (mixedChartLift T U₀ V₀ Z₀ i).formalMean a (T.chart a) u v y) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U V Z i where
  count := A.count
  summands := A.summands
  value := A.value
  error := A.error
  movement := A.movement
  remaining a z hz k hk u v := by
    obtain ⟨O, read, cont, left, right, op, mem, act, pay, ⟨hL⟩, ⟨hR⟩⟩ :=
      A.remaining a z hz k hk u v
    refine ⟨O, read, cont, left, right, op, mem, act, pay, ?_, ⟨hR⟩⟩
    have hfun : (fun x ↦ (mixedChartLift (site.withMaterialPhases phase wave) U V Z i).formalMean
          a ((site.withMaterialPhases phase wave).chart a) u v x - cont x) =
        (fun x ↦ (mixedChartLift (site.withMaterialPhases phase wave) U₀ V₀ Z₀ i).formalMean
          a ((site.withMaterialPhases phase wave).chart a) u v x - cont x) := by
      funext x
      rw [agree a u v x]
    rw [hfun]
    exact ⟨hL⟩
  paidPosition := A.paidPosition
  paidError := A.paidError
  jets := A.jets

/-- **General linear combination of two `MaterialGridMeanData` packets (`|c₁| + |c₂| ≤ 1`).**
Generalizes `MaterialGridMeanData.average` from `(1/2, 1/2)` to arbitrary signed or asymmetric
weights `c₁, c₂ : ℝ` with `|c₁| + |c₂| ≤ 1`, without `maxHeartbeats` inflation. -/
def materialGridMeanData_linearComb
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ L n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U V Z U₁ V₁ Z₁ U₂ V₂ Z₂ : MixedPhysicalWeight κ n M} {i : Fin 3}
    (c₁ c₂ : ℝ) (hsum : |c₁| + |c₂| ≤ 1)
    (A : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U₁ V₁ Z₁ i)
    (B : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U₂ V₂ Z₂ i)
    (agree : let T := site.withMaterialPhases phase wave
      ∀ a u v y, (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y =
        c₁ * (mixedChartLift T U₁ V₁ Z₁ i).formalMean a (T.chart a) u v y +
        c₂ * (mixedChartLift T U₂ V₂ Z₂ i).formalMean a (T.chart a) u v y) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U V Z i := by
  classical
  let T := site.withMaterialPhases phase wave
  let Idx := Fin A.count ⊕ Fin B.count
  let pick : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let both : Idx → QuarticMeanField n M :=
    Sum.elim (fun x ↦ scaleMeanField c₁ (A.summands x)) (fun x ↦ scaleMeanField c₂ (B.summands x))
  let means := fun t ↦ both (pick t)
  let value := fun a z ↦ |c₁| * A.value a z + |c₂| * B.value a z
  let error := fun a z k ↦ |c₁| * A.error a z k + |c₂| * B.error a z k
  have hδ : 0 ≤ T.δ := Real.rpow_nonneg T.positive.le _
  refine ⟨Fintype.card Idx, means, value, error, ?_, ?_, ?_, ?_, ?_⟩
  · intro a z hz
    let P := finiteNormalMean Finset.univ A.summands
    let Q := finiteNormalMean Finset.univ B.summands
    have hfields : (finiteNormalMean Finset.univ means).field = c₁ • P.field + c₂ • Q.field := by
      change (∑ t, (both (pick t)).field) = _
      rw [pick.sum_comp (fun p ↦ (both p).field)]
      simp only [Idx, Fintype.sum_sum_type, both, Sum.elim_inl, Sum.elim_inr, scaleMeanField,
        ← Finset.smul_sum, P, Q, finiteNormalMean]
    rw [hfields]
    exact (meanObservationPrice_linearComb_le _ hδ c₁ c₂ (smoothMeanChart T a z hz P)
      (smoothMeanChart T a z hz Q)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (A.movement a z hz) (abs_nonneg c₁))
          (mul_le_mul_of_nonneg_left (B.movement a z hz) (abs_nonneg c₂)))
  · intro a z hz k hk u v
    obtain ⟨O₁, read₁, f₁, l₁, r₁, op₁, mem₁, act₁, pay₁, ⟨left₁⟩, ⟨right₁⟩⟩ :=
      A.remaining a z hz k hk u v
    obtain ⟨O₂, read₂, f₂, l₂, r₂, op₂, mem₂, act₂, pay₂, ⟨left₂⟩, ⟨right₂⟩⟩ :=
      B.remaining a z hz k hk u v
    let row : Idx → X → X → X → ℝ :=
      Sum.elim (fun x s w y ↦ c₁ * read₁ x s w y) (fun x s w y ↦ c₂ * read₂ x s w y)
    let read := fun t s w y ↦ row (pick t) s w y
    let cont := fun y ↦ c₁ * f₁ y + c₂ * f₂ y
    refine ⟨O₁ ∩ O₂, read, cont, |c₁| * l₁ + |c₂| * l₂, |c₁| * r₁ + |c₂| * r₂,
      op₁.inter op₂, ⟨mem₁, mem₂⟩, ?_, ?_, ?_, ?_⟩
    · intro t _
      have live (p : Idx) : NormalMeanReading T.G (T.chart a) T.slope (both p) (O₁ ∩ O₂) (row p) := by
        cases p with
        | inl x => exact scaleMeanReading c₁ (act₁ x (Finset.mem_univ _)) Set.inter_subset_left
        | inr x => exact scaleMeanReading c₂ (act₂ x (Finset.mem_univ _)) Set.inter_subset_right
      exact live (pick t)
    · dsimp only [error]
      have h1 : |c₁| * (l₁ + r₁) ≤ |c₁| * (A.error a z k * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left pay₁ (abs_nonneg c₁)
      have h2 : |c₂| * (l₂ + r₂) ≤ |c₂| * (B.error a z k * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left pay₂ (abs_nonneg c₂)
      linarith only [h1, h2]
    · have heq : (fun y ↦ (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y - cont y) =
          fun y ↦ c₁ * ((mixedChartLift T U₁ V₁ Z₁ i).formalMean a (T.chart a) u v y - f₁ y) +
            c₂ * ((mixedChartLift T U₂ V₂ Z₂ i).formalMean a (T.chart a) u v y - f₂ y) := by
        funext y
        rw [agree a u v y]
        dsimp only [cont]
        ring
      rw [heq]
      exact quarticComponentJet_linearComb left₁ left₂ hδ
    · have heq : (fun y ↦ cont y - ∑ t, read t u v y) =
          fun y ↦ c₁ * (f₁ y - ∑ t, read₁ t u v y) + c₂ * (f₂ y - ∑ t, read₂ t u v y) := by
        funext y
        dsimp only [read, cont]
        rw [pick.sum_comp (fun p ↦ row p u v y)]
        simp only [Idx, Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
        ring
      rw [heq]
      exact quarticComponentJet_linearComb right₁ right₂ hδ
  · intro a z hz
    dsimp only [value]
    have hB : 0 ≤ (raw.meanMovement i : ℝ) *
        (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
          T.δ ^ (-3 * (i.succ.val : ℝ) / 2)) :=
      mul_nonneg (raw.meanMovement i).2
        (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδ _))
    exact convex_le_of_bounds hB hsum (A.paidPosition a z hz) (B.paidPosition a z hz)
  · intro a z hz k hk
    dsimp only [error]
    have hB : 0 ≤ (raw.meanError i : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) :=
      mul_nonneg (raw.meanError i).2 (Real.rpow_nonneg site.positive.le _)
    exact convex_le_of_bounds hB hsum (A.paidError a z hz k hk) (B.paidError a z hz k hk)
  · intro l hl a z hz
    obtain ⟨f₁, pf₁, hf₁⟩ := A.jets l hl a z hz
    obtain ⟨f₂, pf₂, hf₂⟩ := B.jets l hl a z hz
    let cost : Idx → ℝ := Sum.elim (fun x ↦ |c₁| * f₁ x) (fun x ↦ |c₂| * f₂ x)
    refine ⟨fun t ↦ cost (pick t), ?_, ?_⟩
    · rw [pick.sum_comp cost]
      simp only [Idx, Fintype.sum_sum_type, cost, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
      exact convex_pays_comb site.positive.le hδ hsum pf₁ pf₂
    · intro t k hk
      let width := Real.sqrt (site.amplitude ^ (blockExponent r))
      have hw : 0 ≤ width := Real.sqrt_nonneg _
      cases hp : pick t with
      | inl x =>
        have reg := (smoothMeanChart T a z hz (A.summands x)).of_le (m := (k + 1 : ℕ)) (by simp)
        have hstep := norm_iteratedFDeriv_smul_le (k := k + 1) c₁ reg
        have hbase := hf₁ x k hk
        simpa only [means, both, cost, hp, Sum.elim_inl, scaleMeanField] using
          calc
            width ^ k * ‖iteratedFDeriv ℝ (k + 1)
                ((c₁ • (A.summands x).field) ∘ ((T.chart a).symm : X → M)) z‖
                ≤ width ^ k * (|c₁| * ‖iteratedFDeriv ℝ (k + 1)
                    ((A.summands x).field ∘ ((T.chart a).symm : X → M)) z‖) :=
                  mul_le_mul_of_nonneg_left hstep (pow_nonneg hw k)
            _ = |c₁| * (width ^ k * ‖iteratedFDeriv ℝ (k + 1)
                  ((A.summands x).field ∘ ((T.chart a).symm : X → M)) z‖) := by ring
            _ ≤ |c₁| * f₁ x := mul_le_mul_of_nonneg_left hbase (abs_nonneg c₁)
      | inr x =>
        have reg := (smoothMeanChart T a z hz (B.summands x)).of_le (m := (k + 1 : ℕ)) (by simp)
        have hstep := norm_iteratedFDeriv_smul_le (k := k + 1) c₂ reg
        have hbase := hf₂ x k hk
        simpa only [means, both, cost, hp, Sum.elim_inr, scaleMeanField] using
          calc
            width ^ k * ‖iteratedFDeriv ℝ (k + 1)
                ((c₂ • (B.summands x).field) ∘ ((T.chart a).symm : X → M)) z‖
                ≤ width ^ k * (|c₂| * ‖iteratedFDeriv ℝ (k + 1)
                    ((B.summands x).field ∘ ((T.chart a).symm : X → M)) z‖) :=
                  mul_le_mul_of_nonneg_left hstep (pow_nonneg hw k)
            _ = |c₂| * (width ^ k * ‖iteratedFDeriv ℝ (k + 1)
                  ((B.summands x).field ∘ ((T.chart a).symm : X → M)) z‖) := by ring
            _ ≤ |c₂| * f₂ x := mul_le_mul_of_nonneg_left hbase (abs_nonneg c₂)

/-- Standalone normal-mean realization of an arbitrary smooth chart-level target tensor
`target a u v z` with fractional budget `θ ∈ [0, 1]` relative to `raw` (no dummy weights needed). -/
structure SmoothMeanCorrection
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite κ L n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (i : Fin 3) (θ : ℝ) (target : L → X → X → X → ℝ) where
  count : ℕ
  summands : Fin count → QuarticMeanField n M
  value : L → X → ℝ
  error : L → X → ℕ → ℝ
  movement : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘
      (((site.withMaterialPhases phase wave).chart a).symm : X → M)) z
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i)
      (site.withMaterialPhases phase wave).δ ≤ value a z
  remaining : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) i, ∀ u v : X,
      ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
        IsOpen O ∧ z ∈ O ∧
        (∀ t ∈ Finset.univ, NormalMeanReading (site.withMaterialPhases phase wave).G
          ((site.withMaterialPhases phase wave).chart a)
          (site.withMaterialPhases phase wave).slope (summands t) O (read t)) ∧
        left + right ≤ error a z k * (‖u‖ * ‖v‖) ∧
        Nonempty (QuarticComponentJet (fun x ↦ target a u v x - continuum x)
          z k (site.withMaterialPhases phase wave).δ left) ∧
        Nonempty (QuarticComponentJet (fun x ↦ continuum x - ∑ t, read t u v x)
          z k (site.withMaterialPhases phase wave).δ right)
  paidPosition : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * value a z ≤
      θ * ((raw.meanMovement i : ℝ) *
        (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 * (i.succ.val : ℝ) / 2)))
  paidError : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) i,
    (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * error a z k ≤
      θ * ((raw.meanError i : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
  jets : ∀ (l : Fin 2), l.castSucc = i → ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    ∃ fee : Fin count → ℝ,
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := L) (q := q) (M := M) j β basis r m
        (fun k ↦ (rates k).buffered)
        (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate L n)
      0 ≤ ∑ u, fee u ∧
      ∑ u, fee u ≤ θ * (raw.mean l).value site.amplitude
        (site.withMaterialPhases phase wave).δ (P.β + P.η) (l.val + 1) ∧
      ∀ u t, t ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) i + 2 →
        (Real.sqrt (site.amplitude ^ (blockExponent r))) ^ t *
          ‖iteratedFDeriv ℝ (t + 1)
            ((summands u).field ∘ (((site.withMaterialPhases phase wave).chart a).symm : X → M)) z‖ ≤
          fee u

/-- Extract a `SmoothMeanCorrection` directly from a `MaterialGridMeanData` with fractional
headroom `θ ∈ [0, 1]` (or with `θ = 1` by default). -/
def smoothMeanCorrection_of_gridMeanData
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ L n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (A : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U V Z i) :
    SmoothMeanCorrection (q := q) j β basis site phase wave r m rates raw i 1
      (fun a u v x ↦ (mixedChartLift (site.withMaterialPhases phase wave) U V Z i).formalMean
        a ((site.withMaterialPhases phase wave).chart a) u v x) where
  count := A.count
  summands := A.summands
  value := A.value
  error := A.error
  movement := A.movement
  remaining := A.remaining
  paidPosition a z hz := by simpa only [one_mul] using A.paidPosition a z hz
  paidError a z hz k hk := by simpa only [one_mul] using A.paidError a z hz k hk
  jets l hl a z hz := by
    obtain ⟨fee, hpay, hjet⟩ := A.jets l hl a z hz
    exact ⟨fee, hpay.nonneg, by simpa only [one_mul] using hpay.bound, hjet⟩

/-- Combine two `SmoothMeanCorrection`s with fractional budgets `θ₁ + θ₂ ≤ 1` directly into a
`MaterialGridMeanData` for any `(U, V, Z)` whose `formalMean` equals `target₁ + target₂`. -/
def materialGridMeanData_of_two_corrections
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ L n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    {θ₁ θ₂ : ℝ} (hθ : θ₁ + θ₂ ≤ 1)
    {target₁ target₂ : L → X → X → X → ℝ}
    (C₁ : SmoothMeanCorrection (q := q) j β basis site phase wave r m rates raw i θ₁ target₁)
    (C₂ : SmoothMeanCorrection (q := q) j β basis site phase wave r m rates raw i θ₂ target₂)
    (agree : let T := site.withMaterialPhases phase wave
      ∀ a u v y, (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y =
        target₁ a u v y + target₂ a u v y) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U V Z i := by
  classical
  let T := site.withMaterialPhases phase wave
  let Idx := Fin C₁.count ⊕ Fin C₂.count
  let pick : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let both : Idx → QuarticMeanField n M := Sum.elim C₁.summands C₂.summands
  let means := fun t ↦ both (pick t)
  let value := fun a z ↦ C₁.value a z + C₂.value a z
  let error := fun a z k ↦ C₁.error a z k + C₂.error a z k
  have hδ : 0 ≤ T.δ := Real.rpow_nonneg T.positive.le _
  refine ⟨Fintype.card Idx, means, value, error, ?_, ?_, ?_, ?_, ?_⟩
  · intro a z hz
    let P := finiteNormalMean Finset.univ C₁.summands
    let Q := finiteNormalMean Finset.univ C₂.summands
    have hfields : (finiteNormalMean Finset.univ means).field = P.field + Q.field := by
      change (∑ t, (both (pick t)).field) = _
      rw [pick.sum_comp (fun p ↦ (both p).field)]
      simp only [Idx, Fintype.sum_sum_type, both, Sum.elim_inl, Sum.elim_inr, P, Q, finiteNormalMean]
    rw [hfields]
    exact (meanObservationPrice_add_le _ hδ (smoothMeanChart T a z hz P)
      (smoothMeanChart T a z hz Q)).trans (add_le_add (C₁.movement a z hz) (C₂.movement a z hz))
  · intro a z hz k hk u v
    obtain ⟨O₁, read₁, f₁, l₁, r₁, op₁, mem₁, act₁, pay₁, ⟨left₁⟩, ⟨right₁⟩⟩ :=
      C₁.remaining a z hz k hk u v
    obtain ⟨O₂, read₂, f₂, l₂, r₂, op₂, mem₂, act₂, pay₂, ⟨left₂⟩, ⟨right₂⟩⟩ :=
      C₂.remaining a z hz k hk u v
    let row : Idx → X → X → X → ℝ := Sum.elim read₁ read₂
    let read := fun t s w y ↦ row (pick t) s w y
    let cont := fun y ↦ f₁ y + f₂ y
    refine ⟨O₁ ∩ O₂, read, cont, l₁ + l₂, r₁ + r₂, op₁.inter op₂, ⟨mem₁, mem₂⟩, ?_, ?_, ?_, ?_⟩
    · intro t _
      have live (p : Idx) : NormalMeanReading T.G (T.chart a) T.slope (both p) (O₁ ∩ O₂) (row p) := by
        cases p with
        | inl x =>
          have h := scaleMeanReading (1 : ℝ) (act₁ x (Finset.mem_univ _)) (Set.inter_subset_left : O₁ ∩ O₂ ⊆ O₁)
          have hmf : scaleMeanField (1 : ℝ) (C₁.summands x) = C₁.summands x := by
            cases C₁.summands x; simp [scaleMeanField]
          dsimp only [T, both, row, Sum.elim_inl]
          simpa only [hmf, one_mul] using h
        | inr x =>
          have h := scaleMeanReading (1 : ℝ) (act₂ x (Finset.mem_univ _)) (Set.inter_subset_right : O₁ ∩ O₂ ⊆ O₂)
          have hmf : scaleMeanField (1 : ℝ) (C₂.summands x) = C₂.summands x := by
            cases C₂.summands x; simp [scaleMeanField]
          dsimp only [T, both, row, Sum.elim_inr]
          simpa only [hmf, one_mul] using h
      exact live (pick t)
    · dsimp only [error]
      linarith only [pay₁, pay₂]
    · have heq : (fun y ↦ (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y - cont y) =
          fun y ↦ (target₁ a u v y - f₁ y) + (target₂ a u v y - f₂ y) := by
        funext y
        rw [agree a u v y]
        dsimp only [cont]
        ring
      rw [heq]
      exact quarticComponentJet_add left₁ left₂ hδ
    · have heq : (fun y ↦ cont y - ∑ t, read t u v y) =
          fun y ↦ (f₁ y - ∑ t, read₁ t u v y) + (f₂ y - ∑ t, read₂ t u v y) := by
        funext y
        dsimp only [read, cont]
        rw [pick.sum_comp (fun p ↦ row p u v y)]
        simp only [Idx, Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr]
        ring
      rw [heq]
      exact quarticComponentJet_add right₁ right₂ hδ
  · intro a z hz
    dsimp only [value]
    have hB : 0 ≤ (raw.meanMovement i : ℝ) *
        (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
          T.δ ^ (-3 * (i.succ.val : ℝ) / 2)) :=
      mul_nonneg (raw.meanMovement i).2
        (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδ _))
    have h1 := C₁.paidPosition a z hz
    have h2 := C₂.paidPosition a z hz
    calc
      (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * (C₁.value a z + C₂.value a z)
          ≤ (θ₁ + θ₂) * ((raw.meanMovement i : ℝ) *
              (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
                T.δ ^ (-3 * (i.succ.val : ℝ) / 2))) := by linarith only [h1, h2]
      _ ≤ 1 * ((raw.meanMovement i : ℝ) *
              (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
                T.δ ^ (-3 * (i.succ.val : ℝ) / 2))) := mul_le_mul_of_nonneg_right hθ hB
      _ = _ := one_mul _
  · intro a z hz k hk
    dsimp only [error]
    have hB : 0 ≤ (raw.meanError i : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) :=
      mul_nonneg (raw.meanError i).2 (Real.rpow_nonneg site.positive.le _)
    have h1 := C₁.paidError a z hz k hk
    have h2 := C₂.paidError a z hz k hk
    calc
      (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * (C₁.error a z k + C₂.error a z k)
          ≤ (θ₁ + θ₂) * ((raw.meanError i : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ)) := by
            linarith only [h1, h2]
      _ ≤ 1 * ((raw.meanError i : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hθ hB
      _ = _ := one_mul _
  · intro l hl a z hz
    obtain ⟨f₁, hnn₁, hbd₁, hf₁⟩ := C₁.jets l hl a z hz
    obtain ⟨f₂, hnn₂, hbd₂, hf₂⟩ := C₂.jets l hl a z hz
    let cost : Idx → ℝ := Sum.elim f₁ f₂
    refine ⟨fun t ↦ cost (pick t), ?_, ?_⟩
    · rw [pick.sum_comp cost]
      simp only [Idx, Fintype.sum_sum_type, cost, Sum.elim_inl, Sum.elim_inr]
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := L) (q := q) (M := M) j β basis r m
        (fun k ↦ (rates k).buffered)
        (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate L n)
      have hval := (raw.mean l).value_nonneg site.positive.le hδ (P.β + P.η) (l.val + 1)
      refine ⟨add_nonneg hnn₁ hnn₂, ?_⟩
      calc
        ∑ x, f₁ x + ∑ x, f₂ x ≤ (θ₁ + θ₂) * (raw.mean l).value site.amplitude T.δ (P.β + P.η) (l.val + 1) := by
          linarith only [hbd₁, hbd₂]
        _ ≤ 1 * (raw.mean l).value site.amplitude T.δ (P.β + P.η) (l.val + 1) :=
          mul_le_mul_of_nonneg_right hθ hval
        _ = _ := one_mul _
    · intro t k hk
      cases hp : pick t with
      | inl x => simpa only [means, both, cost, hp, Sum.elim_inl] using hf₁ x k hk
      | inr x => simpa only [means, both, cost, hp, Sum.elim_inr] using hf₂ x k hk

/-- **Master displaced-primary `MaterialGridMeanData` constructor.**
Given a base normal-mean realization `C_base` of the unperturbed primary `U` with fractional
budget `θ₁` and a smooth normal-mean correction `C_shift` of the explicit shift tensor
`-(⟪d(U.mean) u, dW v⟫ + ⟪dW u, d(U.mean) v⟫ + ⟪dW u, dW v⟫)` with fractional budget `θ₂`
(`θ₁ + θ₂ ≤ 1`), automatically wires `formalMean_shiftMean_eq` to produce the complete
`MaterialGridMeanData` for `V = shiftMean U W hW` at stage `0` (`i = 0`). -/
def materialGridMeanData_shiftMean_of_correction
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ L n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U : MixedPhysicalWeight κ n M} (hnz : ∀ a, U.label a ≠ 0)
    (W : M → Y) (hW : ContMDiff IM IY ∞ W)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ + θ₂ ≤ 1)
    (C_base : SmoothMeanCorrection (q := q) j β basis site phase wave r m rates raw 0 θ₁
      (fun a u v x ↦ (mixedChartLift (site.withMaterialPhases phase wave) U U U 0).formalMean
        a ((site.withMaterialPhases phase wave).chart a) u v x))
    (C_shift : SmoothMeanCorrection (q := q) j β basis site phase wave r m rates raw 0 θ₂
      (fun a u v x ↦
        -(⟪weightChartVelocity ((site.withMaterialPhases phase wave).chart a) U.weight.mean x u,
           weightChartVelocity ((site.withMaterialPhases phase wave).chart a) W x v⟫ +
          ⟪weightChartVelocity ((site.withMaterialPhases phase wave).chart a) W x u,
           weightChartVelocity ((site.withMaterialPhases phase wave).chart a) U.weight.mean x v⟫ +
          ⟪weightChartVelocity ((site.withMaterialPhases phase wave).chart a) W x u,
           weightChartVelocity ((site.withMaterialPhases phase wave).chart a) W x v⟫))) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw
      (shiftMean U W hW) (shiftMean U W hW) (shiftMean U W hW) 0 :=
  materialGridMeanData_of_two_corrections hθ C_base C_shift (fun a u v y ↦ by
    rw [formalMean_shiftMean_eq (site.withMaterialPhases phase wave) U W hW hnz a u v y]
    ring)

end GridMeanAlgebra

end MeanSuperposition

#print axioms CriticalEmbedding.Convergence.NeonMeanShift.forcing_mixed_eq_of_shiftMean
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.foldedIntegerSource_mixed_eq_of_shiftMean
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.mixedIntegerWord_reads_iff_of_shiftMean
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.selectedReturnWordSet_mixed_partner_of_shiftMean
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.formalMean_shiftMean_eq
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.formalMean_shiftMean_of_zero_mean
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.forcing_nonzero_shiftMean_diff
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.scaleMeanReading
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.materialGridMeanData_of_formalMean_eq
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.materialGridMeanData_linearComb
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.materialGridMeanData_of_two_corrections
#print axioms CriticalEmbedding.Convergence.NeonMeanShift.materialGridMeanData_shiftMean_of_correction

end CriticalEmbedding.Convergence.NeonMeanShift
