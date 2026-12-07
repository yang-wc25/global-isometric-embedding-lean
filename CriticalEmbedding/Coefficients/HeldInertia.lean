import CriticalEmbedding.Coefficients.Continuation.AbsoluteScoreBudgets
import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Sqrt

/-!
# The two tentative batches and real inertia

At manuscript lines 1249–1303 the heads of the two batches are covectors,
each single name measures a square, and a within-batch pair measures the
square of a sum. Removing a name removes its generating indices. The span
remaining after this operation, together with the rank of the real form,
bounds *both* inertia indices. All dimensions below come from the same
quadratic form, including its radical.

The theorem at the end uses the two geometric exclusions for the original
joint firsts and the unused independent squares. It proves the entire
subsequent inertia estimate including the absolute threshold for an
absolute deletion multiplier.
-/

namespace CriticalEmbedding.Coefficients

open QuadraticMap Submodule Set
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The rank of the polar map and the dimension of the actual radical
partition the material dimension, including for the zero form. -/
theorem polarRank_radical_balance (Q : QuadraticForm ℝ V) :
    Module.finrank ℝ Q.polarBilin.range + Module.finrank ℝ Q.radical =
      Module.finrank ℝ V := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.radical_eq_ker_polarBilin (Q := Q)]
  exact Q.polarBilin.finrank_range_add_finrank_ker

private theorem zero_on_add_radical (Q : QuadraticForm ℝ V)
    (U : Submodule ℝ V) (hU : ∀ x ∈ U, Q x = 0) :
    ∀ x ∈ U ⊔ Q.radical, Q x = 0 := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  rw [add_comm a b, (QuadraticMap.mem_radical_iff'.mp hb).2 a]
  exact hU a ha

/-- Two isotropic subspaces may intersect and may meet the radical.
The dimension of their sum pays for the radical just once. -/
theorem twoIsotropicSpansInertia (Q : QuadraticForm ℝ V) (U W : Submodule ℝ V)
    (hU : ∀ x ∈ U, Q x = 0) (hW : ∀ x ∈ W, Q x = 0) :
    Module.finrank ℝ ↥(U ⊔ W) ≤ 2 * sigPos Q + Module.finrank ℝ Q.radical ∧
    Module.finrank ℝ ↥(U ⊔ W) ≤ 2 * sigNeg Q + Module.finrank ℝ Q.radical := by
  let A := U ⊔ Q.radical
  let B := W ⊔ Q.radical
  have hA := zero_on_add_radical Q U hU
  have hB := zero_on_add_radical Q W hW
  have hApos : sigPos Q + Module.finrank ℝ A ≤ Module.finrank ℝ V :=
    QuadraticForm.sigPos_add_finrank_le_of_nonpos (fun x hx => (hA x hx).le)
  have hBpos : sigPos Q + Module.finrank ℝ B ≤ Module.finrank ℝ V :=
    QuadraticForm.sigPos_add_finrank_le_of_nonpos (fun x hx => (hB x hx).le)
  have hAneg : sigNeg Q + Module.finrank ℝ A ≤ Module.finrank ℝ V := by
    rw [← sigPos_neg]
    apply QuadraticForm.sigPos_add_finrank_le_of_nonpos
    intro x hx
    change -(Q x) ≤ 0
    rw [hA x hx, neg_zero]
  have hBneg : sigNeg Q + Module.finrank ℝ B ≤ Module.finrank ℝ V := by
    rw [← sigPos_neg]
    apply QuadraticForm.sigPos_add_finrank_le_of_nonpos
    intro x hx
    change -(Q x) ≤ 0
    rw [hB x hx, neg_zero]
  have hrad : Module.finrank ℝ Q.radical ≤ Module.finrank ℝ ↥(A ⊓ B) :=
    Submodule.finrank_mono (le_inf (show Q.radical ≤ A from le_sup_right)
      (show Q.radical ≤ B from le_sup_right))
  have hsum : Module.finrank ℝ ↥(U ⊔ W) ≤ Module.finrank ℝ ↥(A ⊔ B) :=
    Submodule.finrank_mono (sup_le_sup (show U ≤ A from le_sup_left)
      (show W ≤ B from le_sup_left))
  have hbalance := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsignature := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  omega

/-- Singles and distinct pair sums suffice to polarize the whole span.
The list may contain linearly dependent vectors and multiple equal values. -/
theorem zero_on_span_of_single_pair {I : Type*} (Q : QuadraticForm ℝ V)
    (x : I → V) (S : Set I)
    (hsingle : ∀ i ∈ S, Q (x i) = 0)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q (x i + x j) = 0) :
    ∀ z ∈ Submodule.span ℝ (x '' S), Q z = 0 := by
  let L := Submodule.span ℝ (x '' S)
  have hgen (i : I) (hi : i ∈ S) : L ≤ (Q.polarBilin (x i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change QuadraticMap.polar Q (x i) (x j) = 0
    by_cases heq : i = j
    · subst j
      rw [Q.polar_self, hsingle i hi, smul_zero]
    · simp only [QuadraticMap.polar, hsingle i hi, hsingle j hj, hpair i hi j hj heq,
        sub_zero]
  intro z hz
  have hfull : L ≤ (Q.polarBilin z).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change QuadraticMap.polar Q z (x i) = 0
    rw [QuadraticMap.polar_comm]
    exact hgen i hi hz
  have hdiag : Q.polarBilin z z = 0 := hfull hz
  rw [QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_smul] at hdiag
  linarith

section Erasure

variable {I : Type*} [DecidableEq I]

/-- Erasure is recorded by the actual singleton or unordered pair of
generating indices. An index is discarded if it belongs to any such name. -/
def erasedInertiaIndices (erasures : Finset (Finset I)) : Finset I :=
  erasures.biUnion id

theorem erasedInertiaIndices_card (erasures : Finset (Finset I))
    (hsize : ∀ name ∈ erasures, name.card ≤ 2) :
    (erasedInertiaIndices erasures).card ≤ 2 * erasures.card := by
  calc
    _ ≤ ∑ name ∈ erasures, name.card := Finset.card_biUnion_le
    _ ≤ ∑ _name ∈ erasures, 2 := Finset.sum_le_sum hsize
    _ = _ := by simp [Nat.mul_comm]

private theorem name_survives {erasures : Finset (Finset I)} {i : I}
    (hi : i ∉ erasedInertiaIndices erasures) {name : Finset I} (hin : i ∈ name) :
    name ∉ erasures := fun h => hi (Finset.mem_biUnion.mpr ⟨name, h, hin⟩)

/-- The retained firsts in a specified one of the two batches. -/
def retainedInertiaSpan (color : I → Bool) (x : I → V)
    (erasures : Finset (Finset I)) (b : Bool) : Submodule ℝ V :=
  Submodule.span ℝ (x '' {i | i ∉ erasedInertiaIndices erasures ∧ color i = b})

/-- Each residual batch is totally isotropic after deleting every
generating index incident to an omitted name. -/
theorem retainedInertiaSpan_zero (Q : QuadraticForm ℝ V)
    (color : I → Bool) (x : I → V) (erasures : Finset (Finset I))
    (hsingle : ∀ i, ({i} : Finset I) ∉ erasures → Q (x i) = 0)
    (hpair : ∀ i j, i ≠ j → color i = color j → ({i, j} : Finset I) ∉ erasures →
      Q (x i + x j) = 0) (b : Bool) :
    ∀ z ∈ retainedInertiaSpan color x erasures b, Q z = 0 := by
  apply zero_on_span_of_single_pair
  · intro i hi
    exact hsingle i (name_survives hi.1 (Finset.mem_singleton_self i))
  · intro i hi j hj hij
    exact hpair i j hij (hi.2.trans hj.2.symm)
      (name_survives hi.1 (Finset.mem_insert_self _ _))

/-- Counting lost generating indices in the joint span charges at most two
dimensions per omitted name across both batches. -/
theorem rank_after_inertia_erasures (color : I → Bool) (x : I → V)
    (erasures : Finset (Finset I)) (hsize : ∀ name ∈ erasures, name.card ≤ 2) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range x)) ≤
      Module.finrank ℝ ↥(retainedInertiaSpan color x erasures false ⊔
        retainedInertiaSpan color x erasures true) + 2 * erasures.card := by
  classical
  let lost := erasedInertiaIndices erasures
  let R := (lost.image x)
  let D := Submodule.span ℝ (R : Set V)
  let U := retainedInertiaSpan color x erasures false
  let W := retainedInertiaSpan color x erasures true
  have hgen : Submodule.span ℝ (Set.range x) ≤ (U ⊔ W) ⊔ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ lost
    · apply (le_sup_right : D ≤ (U ⊔ W) ⊔ D)
      exact Submodule.subset_span (show x i ∈ R from Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · apply (le_sup_left : U ⊔ W ≤ (U ⊔ W) ⊔ D)
      cases hb : color i with
      | false =>
        apply (le_sup_left : U ≤ U ⊔ W)
        exact Submodule.subset_span ⟨i, ⟨hi, hb⟩, rfl⟩
      | true =>
        apply (le_sup_right : W ≤ U ⊔ W)
        exact Submodule.subset_span ⟨i, ⟨hi, hb⟩, rfl⟩
  have hdim := Submodule.finrank_mono hgen
  have hbalance := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ W) D
  have hlost : Module.finrank ℝ D ≤ 2 * erasures.card := by
    have hR : Module.finrank ℝ D ≤ R.card := finrank_span_finset_le_card R
    exact hR.trans (Finset.card_image_le.trans (erasedInertiaIndices_card erasures hsize))
  change _ ≤ Module.finrank ℝ ↥(U ⊔ W) + 2 * erasures.card
  omega

/-- Finite-dimensional estimate before any numerical tail is chosen. The
rank of the polar form, the combined material span, and both inertia indices
come from the actual input covectors. -/
theorem erasedBatches_rank_and_inertia (Q : QuadraticForm ℝ V)
    (color : I → Bool) (x : I → V) (erasures : Finset (Finset I))
    (hsize : ∀ name ∈ erasures, name.card ≤ 2)
    (hsingle : ∀ i, ({i} : Finset I) ∉ erasures → Q (x i) = 0)
    (hpair : ∀ i j, i ≠ j → color i = color j → ({i, j} : Finset I) ∉ erasures →
      Q (x i + x j) = 0) :
    Module.finrank ℝ Q.polarBilin.range + Module.finrank ℝ (Submodule.span ℝ (Set.range x)) ≤
      Module.finrank ℝ V + 2 * erasures.card + 2 * sigPos Q ∧
    Module.finrank ℝ Q.polarBilin.range + Module.finrank ℝ (Submodule.span ℝ (Set.range x)) ≤
      Module.finrank ℝ V + 2 * erasures.card + 2 * sigNeg Q := by
  have ⟨hp, hn⟩ := twoIsotropicSpansInertia Q _ _
    (retainedInertiaSpan_zero Q color x erasures hsingle hpair false)
    (retainedInertiaSpan_zero Q color x erasures hsingle hpair true)
  have hspan := rank_after_inertia_erasures color x erasures hsize
  have hrank := polarRank_radical_balance Q
  omega

end Erasure

/-- A threshold independent of the manifold, quadratic form, and erasure
list. The ceiling of the square root is bounded by `sqrt n + 1`, including
at perfect squares. -/
theorem inertiaSquareRootReserve (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≤ C * (Nat.sqrt n + 1),
      80 * (1 + (Nat.sqrt n + 1) + 2 * m) ≤ n := by
  let B := 2 * (C + 1)
  let D := 4 * B ^ 2
  refine ⟨6400 * (D + 1), ?_⟩
  intro n hn m hm
  have hnpos : 0 < n := by omega
  have hspos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hnpos
  have hs := Nat.sqrt_le' n
  have hS : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
    calc
      _ ≤ (2 * Nat.sqrt n) ^ 2 :=
        Nat.pow_le_pow_left (show Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n by omega) 2
      _ = 4 * (Nat.sqrt n) ^ 2 := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 hs
  have hsize : 1 + (Nat.sqrt n + 1) + 2 * m ≤ B * (Nat.sqrt n + 1) := by
    dsimp [B]
    nlinarith
  apply Continuation.maskBudget_of_squared (C := D) hn
  calc
    _ ≤ (B * (Nat.sqrt n + 1)) ^ 2 := Nat.pow_le_pow_left hsize 2
    _ = B ^ 2 * (Nat.sqrt n + 1) ^ 2 := mul_pow _ _ _
    _ ≤ B ^ 2 * (4 * n) := Nat.mul_le_mul_left _ hS
    _ = D * n := by dsimp [D]; ring

/-- Combining the rank `> floor(.28n)` exclusion with the paid joint span
and actual pair erasures gives the two real inertia lower bounds on a
single absolute tail. The rank and span hypotheses are the two raw jet
exclusions in manuscript lines 1255–1272. -/
theorem absoluteHeldBatchInertia (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {I V : Type*} [DecidableEq I] [AddCommGroup V]
      [Module ℝ V] [FiniteDimensional ℝ V],
      ∀ (Q : QuadraticForm ℝ V) (color : I → Bool) (x : I → V)
        (erasures : Finset (Finset I)),
      Module.finrank ℝ V = n →
      2 * (n / 2) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range x)) + (Nat.sqrt n + 1) →
      7 * n / 25 < Module.finrank ℝ Q.polarBilin.range →
      erasures.card ≤ C * (Nat.sqrt n + 1) →
      (∀ name ∈ erasures, name.card ≤ 2) →
      (∀ i, ({i} : Finset I) ∉ erasures → Q (x i) = 0) →
      (∀ i j, i ≠ j → color i = color j → ({i, j} : Finset I) ∉ erasures →
        Q (x i + x j) = 0) →
      n / 8 ≤ sigPos Q ∧ n / 8 ≤ sigNeg Q := by
  obtain ⟨n₀, hreserve⟩ := inertiaSquareRootReserve C
  refine ⟨n₀, ?_⟩
  intro n hn I V instI instV instM instF Q color x erasures hdim hspan hrank
      hcard hsize hsingle hpair
  have hdrop := hreserve n hn erasures.card hcard
  have ⟨hp, hm⟩ := erasedBatches_rank_and_inertia Q color x erasures hsize hsingle hpair
  omega

section Release

open Filter Metric Topology

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [PseudoMetricSpace Z]

/-- The index of a *real* form has open lower bounds in a continuous
family. Use its positive-definite subspace at the chosen parameter and
keep positivity on that subspace's compact unit sphere. This also covers
the empty unit sphere when the maximal positive subspace is zero. -/
theorem isOpen_positiveIndexAtLeast
    (Q : Z → QuadraticForm ℝ E) (k : ℕ)
    (hQ : Continuous (fun w : Z × E => Q w.1 w.2)) :
    IsOpen {z : Z | k ≤ sigPos (Q z)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨L, hrank, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q z)
  let S := sphere (0 : L) 1
  let W : Set (Z × L) := {w | 0 < (Q w.1) (w.2 : E)}
  have hW : IsOpen W := isOpen_lt continuous_const
    (hQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hbase (v : L) (hv : v ∈ S) : (z, v) ∈ W := by
    apply hpos v
    intro heq
    have hnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    simp [heq] at hnorm
  obtain ⟨δ, hδ, hball⟩ := Continuation.compactChartParameterNeighborhood S
    (isCompact_sphere _ _) (fun _ : Unit => W) (fun _ => hW) z (fun _ => hbase)
  filter_upwards [closedBall_mem_nhds z hδ] with z' hz'
  have hkL : k ≤ Module.finrank ℝ L := by rw [hrank]; exact hz
  apply hkL.trans
  apply le_sigPos_of_posDef
  intro v hv
  let u : L := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : u ∈ S := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  have hp : 0 < (Q z') (u : E) :=
    hball () (show (z', u) ∈ closedBall z δ ×ˢ S from ⟨hz', hu⟩)
  change 0 < (Q z') (‖v‖⁻¹ • (v : E)) at hp
  rw [QuadraticMap.map_smul, smul_eq_mul] at hp
  change 0 < (Q z') (v : E)
  by_contra hnot
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (le_of_not_gt hnot))) hp

/-- Failure of either lower sign bound is closed, including where the
rank of the polar form changes. -/
theorem isClosed_lowInertia (Q : Z → QuadraticForm ℝ E) (k : ℕ)
    (hQ : Continuous (fun w : Z × E => Q w.1 w.2)) :
    IsClosed {z : Z | ¬(k ≤ sigPos (Q z) ∧ k ≤ sigNeg (Q z))} := by
  have hneg : Continuous (fun w : Z × E => (-Q w.1) w.2) := hQ.neg
  have hp := isOpen_positiveIndexAtLeast Q k hQ
  have hm := isOpen_positiveIndexAtLeast (fun z => -Q z) k hneg
  convert (hp.inter hm).isClosed_compl using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_inter_iff, sigPos_neg]

/-- Release the provisional pair identities in a single parameter
neighborhood for every finite erasure list and every compact mark and
normalized real form. Each released first is read in its actual row,
so independent perturbations of the raw scalar functions are allowed.
The family of forms at the marks can include the full unit form bundle
in a chart; the implication needs no fixed kernel rank. -/
theorem releaseHeldBatchInertia {P Name Erasure : Type*}
    [PseudoMetricSpace P] [Finite Erasure]
    (T : Set Z) (hT : IsCompact T) (Q : Z → QuadraticForm ℝ E) (k : ℕ)
    (hQ : Continuous (fun w : Z × E => Q w.1 w.2))
    (first : Name → P × Z → E) (hfirst : ∀ i, Continuous (first i))
    (live : Erasure → Set Name) (p₀ : P)
    (hraw : ∀ z ∈ T, ∀ e, (∀ i ∈ live e, Q z (first i (p₀, z)) = 0) →
      k ≤ sigPos (Q z) ∧ k ≤ sigNeg (Q z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ closedBall p₀ δ, ∀ z ∈ T, ∀ e,
      (∀ i ∈ live e, Q z (first i (t, z)) = 0) →
      k ≤ sigPos (Q z) ∧ k ≤ sigNeg (Q z) := by
  classical
  let B := T ∩ {z : Z | ¬(k ≤ sigPos (Q z) ∧ k ≤ sigNeg (Q z))}
  have hB : IsCompact B := hT.inter_right (isClosed_lowInertia Q k hQ)
  let W : Erasure → Set (P × Z) := fun e =>
    {w | ∃ i ∈ live e, Q w.2 (first i w) ≠ 0}
  have hW (e : Erasure) : IsOpen (W e) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨i, hi, hne⟩
    have hopen : IsOpen {v : P × Z | Q v.2 (first i v) ≠ 0} :=
      isOpen_ne_fun (hQ.comp (continuous_snd.prodMk (hfirst i))) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds hne) (fun v hv => ⟨i, hi, hv⟩)
  have hbase (e : Erasure) (z : Z) (hz : z ∈ B) : (p₀, z) ∈ W e := by
    by_contra hmiss
    apply hz.2
    apply hraw z hz.1 e
    intro i hi
    by_contra hne
    exact hmiss ⟨i, hi, hne⟩
  obtain ⟨δ, hδ, hall⟩ := Continuation.compactChartParameterNeighborhood B hB W hW p₀ hbase
  refine ⟨δ, hδ, ?_⟩
  intro t ht z hz e hzero
  by_contra hbad
  have hmem : (t, z) ∈ closedBall p₀ δ ×ˢ B := ⟨ht, hz, hbad⟩
  obtain ⟨i, hi, hne⟩ := hall e hmem
  exact hne (hzero i hi)

/-- The absolute integer threshold and the subsequent material-dependent
release radius, in this order. A single release works on the entire compact
mark set and all erasure lists. The rank exclusion here is the separate
test on the unchanged ordinary squares. No sign assumption is made on the
unperturbed stress. -/
theorem absoluteHeldInertiaNeighborhood (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {E Z P I Name Erasure : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [PseudoMetricSpace Z] [PseudoMetricSpace P] [DecidableEq I] [Finite Erasure],
      ∀ (T : Set Z) (_ : IsCompact T) (Q : Z → QuadraticForm ℝ E)
        (_ : Continuous (fun w : Z × E => Q w.1 w.2))
        (p₀ : P) (first : Name → P × Z → E) (_ : ∀ i, Continuous (first i))
        (x : Z → I → E) (color : I → Bool) (live : Erasure → Set Name)
        (erased : Erasure → Finset (Finset I))
        (single : I → Name) (pair : I → I → Name),
      Module.finrank ℝ E = n →
      (∀ z ∈ T, 2 * (n / 2) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range (x z))) + (Nat.sqrt n + 1)) →
      (∀ z ∈ T, ∀ e, (∀ i ∈ live e, Q z (first i (p₀, z)) = 0) →
        7 * n / 25 < Module.finrank ℝ (Q z).polarBilin.range) →
      (∀ e, (erased e).card ≤ C * (Nat.sqrt n + 1)) →
      (∀ e name, name ∈ erased e → name.card ≤ 2) →
      (∀ e i, ({i} : Finset I) ∉ erased e → single i ∈ live e) →
      (∀ e i j, i ≠ j → color i = color j →
        ({i,j} : Finset I) ∉ erased e → pair i j ∈ live e) →
      (∀ z ∈ T, ∀ i, first (single i) (p₀, z) = x z i) →
      (∀ z ∈ T, ∀ i j, i ≠ j → color i = color j →
        first (pair i j) (p₀, z) = x z i + x z j) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ closedBall p₀ δ, ∀ z ∈ T, ∀ e,
        (∀ i ∈ live e, Q z (first i (t, z)) = 0) →
        n / 8 ≤ sigPos (Q z) ∧ n / 8 ≤ sigNeg (Q z) := by
  obtain ⟨n₀, hsign⟩ := absoluteHeldBatchInertia C
  refine ⟨n₀, ?_⟩
  intro n hn E Z P I Name Erasure instE instN instF instZ instP instI instEr
      T hT Q hQ p₀ first hfirst x color live erased single pair hdim hspan hrank
      hcard hsize hliveSingle hlivePair hsingle hpair
  apply releaseHeldBatchInertia T hT Q (n / 8) hQ first hfirst live p₀
  intro z hz e hzero
  apply hsign n hn (Q z) color (x z) (erased e) hdim (hspan z hz)
    (hrank z hz e hzero) (hcard e) (hsize e)
  · intro i hi
    rw [← hsingle z hz i]
    exact hzero _ (hliveSingle e i hi)
  · intro i j hij hc hmem
    rw [← hpair z hz i j hij hc]
    exact hzero _ (hlivePair e i j hij hc hmem)

end Release

end CriticalEmbedding.Coefficients
