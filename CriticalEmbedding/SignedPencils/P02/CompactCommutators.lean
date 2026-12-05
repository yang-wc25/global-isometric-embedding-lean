import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Compact commutator calculus for the Toeplitz argument

At fixed-source lines 1693–1707 and 1766–1777 the compact commutators of
the coordinate shifts are propagated to words, finite sums, and norm limits.
This file proves those propagation rules for actual continuous linear maps.
The Hardy-space coordinate shifts and their compact commutators remain
separate analytic inputs; no conclusion about them is assumed here.
-/

namespace CriticalEmbedding.SignedPencils.P02

open Filter Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Two bounded operators commute after a compact error. -/
def CompactCommutes (A B : E →L[𝕜] E) : Prop := IsCompactOperator (A * B - B * A)

theorem CompactCommutes.symm {A B : E →L[𝕜] E} (h : CompactCommutes A B) :
    CompactCommutes B A := by
  have he : B * A - A * B = -(A * B - B * A) := by abel
  rw [CompactCommutes, he]
  exact h.neg

theorem compactCommutes_zero (A : E →L[𝕜] E) : CompactCommutes A 0 := by
  simpa only [CompactCommutes, mul_zero, zero_mul, sub_zero, FunLike.coe_zero] using
    (isCompactOperator_zero : IsCompactOperator (0 : E → E))

theorem compactCommutes_one (A : E →L[𝕜] E) : CompactCommutes A 1 := by
  simpa only [CompactCommutes, mul_one, one_mul, sub_self, FunLike.coe_zero] using
    (isCompactOperator_zero : IsCompactOperator (0 : E → E))

theorem CompactCommutes.add_right {A B C : E →L[𝕜] E}
    (hB : CompactCommutes A B) (hC : CompactCommutes A C) :
    CompactCommutes A (B + C) := by
  have he : A * (B+C) - (B+C) * A = (A*B-B*A) + (A*C-C*A) := by noncomm_ring
  rw [CompactCommutes, he]
  exact hB.add hC

theorem CompactCommutes.smul_right {A B : E →L[𝕜] E}
    (h : CompactCommutes A B) (c : 𝕜) : CompactCommutes A (c • B) := by
  have he : A * (c • B) - (c • B) * A = c • (A*B-B*A) := by
    simp [smul_sub]
  rw [CompactCommutes, he]
  exact h.smul c

theorem CompactCommutes.mul_right {A B C : E →L[𝕜] E}
    (hB : CompactCommutes A B) (hC : CompactCommutes A C) :
    CompactCommutes A (B * C) := by
  have hleft : IsCompactOperator ((A*B-B*A) * C) :=
    hB.comp_clm C
  have hright : IsCompactOperator (B * (A*C-C*A)) :=
    hC.clm_comp B
  have he : A*(B*C)-(B*C)*A = (A*B-B*A)*C + B*(A*C-C*A) := by noncomm_ring
  rw [CompactCommutes, he]
  exact hleft.add hright

theorem CompactCommutes.pow_right {A B : E →L[𝕜] E}
    (h : CompactCommutes A B) (n : ℕ) : CompactCommutes A (B ^ n) := by
  induction n with
  | zero => simpa using compactCommutes_one A
  | succ n ih => simpa only [pow_succ] using ih.mul_right h

/-- This word lemma does not require the factors of the word to commute. -/
theorem compactCommutes_list_prod_right (A : E →L[𝕜] E)
    (word : List (E →L[𝕜] E)) (h : ∀ B ∈ word, CompactCommutes A B) :
    CompactCommutes A word.prod := by
  induction word with
  | nil => simpa using compactCommutes_one A
  | cons B word ih =>
    exact (h B (by simp)).mul_right (ih (fun C hC => h C (by simp [hC])))

theorem compactCommutes_finset_sum_right {ι : Type*} (A : E →L[𝕜] E)
    (s : Finset ι) (f : ι → E →L[𝕜] E) (h : ∀ i ∈ s, CompactCommutes A (f i)) :
    CompactCommutes A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using compactCommutes_zero A
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add_right (ih (fun j hj => h j (by simp [hj])))

/-- Compactness survives the operator norm limit used after uniform polynomial
approximation of a continuous symbol. -/
theorem compactCommutes_of_tendsto [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] (A : E →L[𝕜] E) {B : ι → E →L[𝕜] E}
    {B₀ : E →L[𝕜] E} (hlim : Tendsto B l (𝓝 B₀))
    (h : ∀ᶠ i in l, CompactCommutes A (B i)) : CompactCommutes A B₀ := by
  apply isCompactOperator_of_tendsto
    ((tendsto_const_nhds.mul hlim).sub (hlim.mul tendsto_const_nhds)) h

/-- The same norm-limit argument transports multiplicative defects of
Toeplitz polynomials once their product formula has been established. -/
theorem compact_multiplicative_defect_of_tendsto [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {A B C : ι → E →L[𝕜] E} {A₀ B₀ C₀ : E →L[𝕜] E}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀))
    (hC : Tendsto C l (𝓝 C₀))
    (h : ∀ᶠ i in l, IsCompactOperator (A i * B i - C i)) :
    IsCompactOperator (A₀ * B₀ - C₀) :=
  isCompactOperator_of_tendsto ((hA.mul hB).sub hC) h

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.CompactCommutes.mul_right
#print axioms CriticalEmbedding.SignedPencils.P02.compactCommutes_list_prod_right
#print axioms CriticalEmbedding.SignedPencils.P02.compactCommutes_of_tendsto
#print axioms CriticalEmbedding.SignedPencils.P02.compact_multiplicative_defect_of_tendsto
