import CriticalEmbedding.Coefficients.Checks.CompactKernelGap
import CriticalEmbedding.Stress.NamedRowEstimates
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The original fixed masked lists at manuscript lines 1436–1450. The mask
count and the baseline exclusion are used on the same list and the same
actual held kernel. Vanishing masks are allowed and are never inverted. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped BigOperators Classical

/-- A bounded number of zero masks leaves the required number of nonzero
masks in this actual fixed list. -/
theorem enoughNonzeroMasks {I : Type*} (s : Finset I) (mask : I → ℝ) (k d : ℕ)
    (hbudget : k + d ≤ s.card)
    (hloss : (s.filter fun i => mask i = 0).card ≤ d) :
    k ≤ (s.filter fun i => mask i ≠ 0).card := by
  classical
  have hsplit : (s.filter fun i => mask i = 0).card +
      (s.filter fun i => mask i ≠ 0).card = s.card := by
    simpa only [ne_eq] using Finset.card_filter_add_card_filter_not (s := s) (fun i => mask i = 0)
  omega

/-- Detection by every baseline sublist of the required size gives strictly
positive total squared readings after applying the actual masks. -/
theorem maskedSquareSum_pos {I : Type*} (s : Finset I) (mask reading : I → ℝ) (k d : ℕ)
    (hbudget : k + d ≤ s.card)
    (hloss : (s.filter fun i => mask i = 0).card ≤ d)
    (hdetect : ∀ t : Finset I, t ⊆ s → t.card = k → ∃ i ∈ t, reading i ≠ 0) :
    0 < ∑ i ∈ s, (mask i * reading i) ^ 2 := by
  classical
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (enoughNonzeroMasks s mask k d hbudget hloss)
  obtain ⟨i, hi, hread⟩ := hdetect t (ht.trans (Finset.filter_subset _ _)) hcard
  have hmask : mask i ≠ 0 := (Finset.mem_filter.mp (ht hi)).2
  exact Finset.sum_pos' (fun i _ => sq_nonneg (mask i * reading i))
    ⟨i, (Finset.mem_filter.mp (ht hi)).1, sq_pos_of_ne_zero (mul_ne_zero hmask hread)⟩

/-- On a compact marked set, the same fixed list has a positive Gram floor
on every actual kernel. Kernel ranks may vary: the argument uses the closed
unit-kernel set, not the generally nonclosed unit-image set. -/
theorem compactMaskedKernelFloor {P E F I : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [DecidableEq I]
    (K : Set P) (hK : IsCompact K) (B : P → E →L[ℝ] F)
    (row : P → I → E →L[ℝ] ℝ) (mask : P → I → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun x => row x i) K)
    (hmask : ∀ i, ContinuousOn (fun x => mask x i) K)
    (s : Finset I) (k d : ℕ) (hbudget : k + d ≤ s.card)
    (hloss : ∀ x ∈ K, (s.filter fun i => mask x i = 0).card ≤ d)
    (hdetect : ∀ x ∈ K, ∀ v : E, B x v = 0 → v ≠ 0 →
      ∀ t : Finset I, t ⊆ s → t.card = k → ∃ i ∈ t, row x i v ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ K, ∀ v : E, B x v = 0 →
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (mask x i * row x i v) ^ 2 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let C (x : P) : E →L[ℝ] EuclideanSpace ℝ I :=
    CriticalEmbedding.Stress.namedScoreOperator s (fun i => mask x i • row x i)
  let G (x : P) : E →L[ℝ] E := (C x).adjoint.comp (C x)
  have hC : ContinuousOn C K := CriticalEmbedding.Stress.continuousOn_namedScoreOperator K s
    (fun x i => mask x i • row x i) (fun i => (hmask i).smul (hrow i))
  have hG : ContinuousOn G K :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hC).clm_comp hC
  have heval (x : P) (v : E) :
      inner ℝ v (G x v) = ∑ i ∈ s, (mask x i * row x i v) ^ 2 := by
    change inner ℝ v ((C x).adjoint (C x v)) = _
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    simpa only [C, CriticalEmbedding.Stress.namedScoreOperator_norm_sq,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  obtain ⟨κ, hκ, hfloor⟩ := CriticalEmbedding.Coefficients.Phase1Check.compactKernelGap
    K hK B G hB hG (fun x hx v hv hv0 => by
      rw [heval]
      exact maskedSquareSum_pos s (mask x) (fun i => row x i v) k d hbudget
        (hloss x hx) (hdetect x hx v hv hv0))
  exact ⟨κ, hκ, fun x hx v hv => by simpa only [heval] using hfloor x hx v hv⟩

#print axioms enoughNonzeroMasks
#print axioms maskedSquareSum_pos
#print axioms compactMaskedKernelFloor

end CriticalEmbedding.Coefficients.Continuation
