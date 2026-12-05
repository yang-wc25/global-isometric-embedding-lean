import CriticalEmbedding.SignedPencils.P02.CompactCommutators
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-! Algebra of genuine compact differences of bounded operators. All multiplication
below is composition in the displayed order. -/

namespace CriticalEmbedding.NewBatch04

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two bounded operators have an actual compact difference. -/
def compactCongruent (A B : E →L[ℂ] E) : Prop := IsCompactOperator (A - B)

theorem compactCongruent_refl (A : E →L[ℂ] E) : compactCongruent A A := by
  simp only [compactCongruent, sub_self]
  exact isCompactOperator_zero

theorem compactCongruent_of_eq {A B : E →L[ℂ] E} (h : A = B) : compactCongruent A B := by
  subst B
  exact compactCongruent_refl A

theorem compactCongruent_symm {A B : E →L[ℂ] E} (h : compactCongruent A B) :
    compactCongruent B A := by
  change IsCompactOperator (B - A)
  rw [← neg_sub A B]
  exact h.neg

theorem compactCongruent_trans {A B C : E →L[ℂ] E}
    (hAB : compactCongruent A B) (hBC : compactCongruent B C) :
    compactCongruent A C := by
  have he : A - C = (A - B) + (B - C) := by abel
  change IsCompactOperator (A - C)
  rw [he]
  exact hAB.add hBC

theorem compactCongruent_add {A B C D : E →L[ℂ] E}
    (hAB : compactCongruent A B) (hCD : compactCongruent C D) :
    compactCongruent (A + C) (B + D) := by
  have he : A + C - (B + D) = (A - B) + (C - D) := by abel
  change IsCompactOperator (A + C - (B + D))
  rw [he]
  exact hAB.add hCD

theorem compactCongruent_smul (z : ℂ) {A B : E →L[ℂ] E}
    (h : compactCongruent A B) : compactCongruent (z • A) (z • B) := by
  change IsCompactOperator (z • A - z • B)
  rw [← smul_sub]
  exact h.smul z

theorem compactCongruent_mul {A B C D : E →L[ℂ] E}
    (hAB : compactCongruent A B) (hCD : compactCongruent C D) :
    compactCongruent (A * C) (B * D) := by
  have he : A * C - B * D = (A - B) * C + B * (C - D) := by noncomm_ring
  change IsCompactOperator (A * C - B * D)
  rw [he]
  exact (hAB.comp_clm C).add (hCD.clm_comp B)

theorem compactCongruent_mul_left (C : E →L[ℂ] E) {A B : E →L[ℂ] E}
    (h : compactCongruent A B) : compactCongruent (C * A) (C * B) :=
  compactCongruent_mul (compactCongruent_refl C) h

theorem compactCongruent_mul_right {A B : E →L[ℂ] E}
    (h : compactCongruent A B) (C : E →L[ℂ] E) :
    compactCongruent (A * C) (B * C) :=
  compactCongruent_mul h (compactCongruent_refl C)

theorem compactCongruent_sum {ι : Type*} (s : Finset ι)
    (A B : ι → E →L[ℂ] E) (h : ∀ i ∈ s, compactCongruent (A i) (B i)) :
    compactCongruent (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using compactCongruent_refl (0 : E →L[ℂ] E)
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact compactCongruent_add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Commutation modulo compact operators, without any quotient or asserted axiom. -/
abbrev compactCommute (A B : E →L[ℂ] E) : Prop :=
  CriticalEmbedding.SignedPencils.P02.CompactCommutes A B

theorem compactCommute_symm {A B : E →L[ℂ] E} (h : compactCommute A B) :
    compactCommute B A := CriticalEmbedding.SignedPencils.P02.CompactCommutes.symm h

theorem compactCommute_of_commute {A B : E →L[ℂ] E} (h : Commute A B) :
    compactCommute A B := compactCongruent_of_eq h.eq

/-- Adapter to original window 6's actual compact-commutator producer. -/
theorem compactCommute_mul_right {A B C : E →L[ℂ] E}
    (hAB : compactCommute A B) (hAC : compactCommute A C) :
    compactCommute A (B * C) :=
  CriticalEmbedding.SignedPencils.P02.CompactCommutes.mul_right hAB hAC

theorem compactCommute_list_prod_right (A : E →L[ℂ] E) (L : List (E →L[ℂ] E))
    (h : ∀ B ∈ L, compactCommute A B) : compactCommute A L.prod :=
  CriticalEmbedding.SignedPencils.P02.compactCommutes_list_prod_right A L h

theorem compactCommute_list_prod_left (L : List (E →L[ℂ] E)) (A : E →L[ℂ] E)
    (h : ∀ B ∈ L, compactCommute B A) : compactCommute L.prod A :=
  compactCommute_symm (compactCommute_list_prod_right A L
    (fun B hB => compactCommute_symm (h B hB)))

theorem compactCommute_list_prod (L K : List (E →L[ℂ] E))
    (h : ∀ A ∈ L, ∀ B ∈ K, compactCommute A B) : compactCommute L.prod K.prod :=
  compactCommute_list_prod_left L K.prod
    (fun A hA => compactCommute_list_prod_right A K (h A hA))

/-- Compact differences persist under actual operator-norm limits. -/
theorem compactCongruent_of_tendsto [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {Aseq Bseq : ι → E →L[ℂ] E} {A B : E →L[ℂ] E}
    (hA : Filter.Tendsto Aseq l (𝓝 A)) (hB : Filter.Tendsto Bseq l (𝓝 B))
    (h : ∀ᶠ i in l, compactCongruent (Aseq i) (Bseq i)) : compactCongruent A B :=
  isCompactOperator_of_tendsto (hA.sub hB) h

/-- The norm-limit step of polynomial multiplication modulo compact operators. -/
theorem compactCongruent_mul_of_tendsto [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {Aseq Bseq Cseq : ι → E →L[ℂ] E}
    {A B C : E →L[ℂ] E}
    (hA : Filter.Tendsto Aseq l (𝓝 A)) (hB : Filter.Tendsto Bseq l (𝓝 B))
    (hC : Filter.Tendsto Cseq l (𝓝 C))
    (h : ∀ᶠ i in l, compactCongruent (Aseq i * Bseq i) (Cseq i)) :
    compactCongruent (A * B) C :=
  CriticalEmbedding.SignedPencils.P02.compact_multiplicative_defect_of_tendsto hA hB hC h

end CriticalEmbedding.NewBatch04
