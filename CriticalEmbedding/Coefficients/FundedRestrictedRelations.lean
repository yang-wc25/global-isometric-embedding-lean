import CriticalEmbedding.Coefficients.MaterialDirectionKernel
import CriticalEmbedding.Coefficients.IntegralSparseWindow
import CriticalEmbedding.Incidence.FundedSparseInventory
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The initial restricted relation space after integer election

The transpose kernel for the restricted true held scores is the genuine
material Gram relation space, with exactly the same named coefficients.
This identifies its dimension with the quantity controlled on the
integer register window. Reserved isolates increase the graph charge
by one diagonal per retained name.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FundedRestricted

open Matrix Set Function ComplexPrefix PhysicalPrefix MaterialDirection
open scoped BigOperators Classical

variable {n a v m h k d : ℕ}

def push (T : Matrix (Fin a) (Fin n) ℂ) : Ambient n →ₗ[ℂ] Ambient a := extendLinear T.transpose

theorem push_apply (T : Matrix (Fin a) (Fin n) ℂ) (D : Ambient n) : push T D = T*D*T.transpose := by
  change T.transpose.transpose * D * T.transpose = _
  rw [Matrix.transpose_transpose]

theorem push_symm (T : Matrix (Fin a) (Fin n) ℂ) (D : Ambient n) (hs : D.IsSymm) : (push T D).IsSymm :=
  extension_symm T.transpose D hs

theorem push_comp (T : Matrix (Fin a) (Fin n) ℂ) (P : Matrix (Fin n) (Fin v) ℂ) (D : Ambient v) :
    push (T*P) D = push T (push P D) := by simp only [push_apply,Matrix.transpose_mul,Matrix.mul_assoc]

theorem pair_comm (A D : Ambient n) : pairing A D = pairing D A := by
  change (∑ i, ∑ j, A i j * D i j) = ∑ i, ∑ j, D i j * A i j
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem pair_trace (A D : Ambient n) (hs : D.IsSymm) : pairing A D = (A*D).trace := by
  change (∑ i, ∑ j, A i j * D i j) = ∑ i, ∑ j, A i j * D j i
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => congrArg (fun c => A i j*c) (hs.apply i j).symm

theorem pair_push (T : Matrix (Fin a) (Fin n) ℂ) (D : Ambient n) (Q : Ambient a) (hs : Q.IsSymm) :
    pairing (push T D) Q = pairing D (extension T Q) := by
  rw [pair_trace _ _ hs,pair_trace _ _ (extension_symm T Q hs),push_apply]
  calc
    _ = (T*(D*T.transpose*Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((D*T.transpose*Q)*T).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [extension,Matrix.mul_assoc]

/-- The entry pairing is nondegenerate on symmetric matrices over ℂ.
Diagonal and off-diagonal entries are both tested by the symmetrized
matrix unit. Its pairing with a symmetric form is twice that entry. -/
theorem zero_of_all_symm_pairings (A : Ambient a) (hs : A.IsSymm)
    (h : ∀ Q : Ambient a, Q.IsSymm → pairing A Q = 0) : A = 0 := by
  ext i j
  let B := Matrix.single i j (1 : ℂ) + Matrix.single j i 1
  have hB : B.IsSymm := by
    change B.transpose = B
    simp only [B,Matrix.transpose_add,Matrix.transpose_single,add_comm]
  have he := h B hB
  change pairing A (Matrix.single i j (1 : ℂ)+ Matrix.single j i 1) = 0 at he
  rw [map_add,pair_comm A (Matrix.single i j 1),pair_comm A (Matrix.single j i 1),
    pair_trace _ _ hs,pair_trace _ _ hs,Matrix.trace_single_mul,Matrix.trace_single_mul] at he
  simp only [one_smul,hs.apply i j] at he
  change A i j = 0
  linear_combination (1/2 : ℂ)*he

/-- The ambient matrix in each named position is obtained by substituting
the one elected elementary frame into its own formal column. -/
def materialRows (P : Matrix (Fin n) (Fin v) ℂ) (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) : Fin h → Ambient n :=
  fun i => push P (F (Pi.single i 1))

private theorem expand (F : (Fin h → ℂ) →ₗ[ℂ] ℂ) (c : Fin h → ℂ) :
    ∑ i, c i * F (Pi.single i 1) = F c := by
  have hc : (∑ i, c i • Pi.single i (1 : ℂ)) = c := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = ∑ i, F (c i • Pi.single i (1 : ℂ)) := by simp only [map_smul,smul_eq_mul]
    _ = F c := by rw [← map_sum,hc]

/-- Each true transpose-kernel coordinate is exactly the pairing of
the restricted material combination with one of the symmetric basis
forms used by the prefix. -/
theorem transpose_entry (T : Matrix (Fin a) (Fin n) ℂ) (P : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (c : Fin h → ℂ) (j : Fin (slots a)) :
    (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVec c j =
      pairing (push (T*P) (F c)) (stressEntries a (Pi.single j 1)) := by
  let Q := stressEntries a (Pi.single j 1)
  let L := ((pairing Q).comp (push (T*P))).comp F
  have he (i : Fin h) : pairing (materialRows P F i) (liftStress T (Pi.single j 1)) = L (Pi.single i 1) := by
    change pairing (push P (F (Pi.single i 1))) (extension T Q) = pairing Q (push (T*P) (F (Pi.single i 1)))
    rw [← pair_push T _ Q (stressEntries_symm _),← push_comp,pair_comm]
  change (∑ i, pairing (materialRows P F i) (liftStress T (Pi.single j 1)) * c i) = _
  calc
    _ = ∑ i, c i * L (Pi.single i 1) := Finset.sum_congr rfl fun i _ => by rw [he,mul_comm]
    _ = L c := expand L c
    _ = _ := pair_comm _ _

theorem transpose_kernel_iff (T : Matrix (Fin a) (Fin n) ℂ) (P : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (hs : ∀ c, (F c).IsSymm) (c : Fin h → ℂ) :
    c ∈ (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVecLin.ker ↔
      (T*P)*(F c)*(T*P).transpose = 0 := by
  let M := push (T*P) (F c)
  constructor
  · intro hc
    change (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVec c = 0 at hc
    have he (j : Fin (slots a)) : pairing M (stressEntries a (Pi.single j 1)) = 0 :=
      (transpose_entry T P F c j).symm.trans (congrFun hc j)
    rw [← push_apply]
    apply zero_of_all_symm_pairings M (push_symm (T*P) _ (hs c))
    intro Q hQ
    obtain ⟨w,hw,_⟩ := coordinates_of_symmetric Q hQ
    rw [← hw]
    let L := (pairing M).comp (stressEntries a)
    change L w = 0
    rw [← expand L w]
    exact Finset.sum_eq_zero fun j _ => by
      change w j * pairing M (stressEntries a (Pi.single j 1)) = 0
      rw [he,mul_zero]
  · intro hc
    change (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVec c = 0
    funext j
    rw [transpose_entry,push_apply,hc]
    exact (pair_comm _ _).trans (map_zero _)

theorem transpose_kernel_eq_namedGram (T : Matrix (Fin a) (Fin n) ℂ) (P : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (hs : ∀ c, (F c).IsSymm) :
    (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVecLin.ker =
      (materialCoefficientTable (T*P) F).mulVecLin.ker := by
  ext c
  exact (transpose_kernel_iff T P F hs c).trans (materialCoefficientTable_mem_kernel (T*P) F c).symm

/-- The pre-integer rank exclusion applies to the actual named
restricted row relations through the preceding equality. -/
theorem rank_sixteen (P : Matrix (Fin n) (Fin v) ℝ) (T : Matrix (Fin a) (Fin n) ℂ)
    (ha : n-2 ≤ a) (hT : T.rank = a) (g : Fin v → Finset (Fin v)) (hg : realTwoComplexSixteen g P)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (hF : ∀ s, F s ∈ graphStressSpace g)
    (s : Fin h → ℂ) (hs : s ∈ (Matrix.of (restrictedInitial T
      (materialRows (P.map (algebraMap ℝ ℂ)) F))).transpose.mulVecLin.ker) : (F s).rank ≤ 16 :=
  hg.2 a ha T hT (F s) (hF s).1 (hF s).2
    ((transpose_kernel_iff T _ F (fun c => (hF c).1) s).mp hs)

/-- After integer conversion the open condition is a named-kernel
dimension bound. It suffices directly, without assuming that every
individual integer formal null still obeys its pre-integer rank cut. -/
theorem integer_relation_bound (T : Matrix (Fin a) (Fin n) ℂ) (P : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (hinj : Injective F) (g : Fin v → Finset (Fin v))
    (hF : ∀ s, F s ∈ graphStressSpace g) (Δ : ℕ) (hG : sampledGraphNullity g (T*P) ≤ 16*(Δ+1)) :
    Module.finrank ℂ (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVecLin.ker ≤ 16*(Δ+1) := by
  rw [transpose_kernel_eq_namedGram T P F (fun c => (hF c).1)]
  exact (namedNullity_le_sampledGraphNullity g (T*P) F hinj hF).trans hG

section Integer

/-- The deterministic count only needs the dimension of the initial
relation space. Consequently it also applies to the open integer
window, after the pre-integer rank-sixteen statements have been used. -/
theorem integer_direction_count {Δ S drop extra Cdeg Cdrop : ℕ}
    (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ) (x : Fin m → Fin n → ℂ)
    (hinit : Module.finrank ℂ (Matrix.of B).transpose.mulVecLin.ker ≤ 16*(Δ+1))
    (hinv : slots a ≤ h+m+drop+extra) (hΔ : Δ+1 ≤ Cdeg*S) (hdrop : drop ≤ Cdrop*S)
    (he : ¬ ∃ u : Fin (32*S) ↪o Fin m, ∀ i, actualStall (S/4) B T x (u i)) :
    Module.finrank ℂ (Matrix.of (appendOrdinary B T x)).mulVecLin.ker ≤ extra+(Cdrop+16*Cdeg+32)*S := by
  let scores := List.ofFn fun j => reading T (x j)
  have hl : scores.length = m := List.length_ofFn
  have hs : largePrefixStalls (S/4) (Matrix.of B).mulVecLin.ker scores ≤ 32*S :=
    (count_lt_of_excluded _ _ B T x he).le
  rw [← appended_eq_kernel]
  change Module.finrank ℂ (appendedKernel (Matrix.of B).mulVecLin.ker scores) ≤ _
  obtain small | large := restrictedHeldCount (Matrix.of B) scores (S/4)
  · simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  · simp only [Nat.add_mul,Nat.mul_assoc]
    omega

theorem integer_graph_direction_bound {Δ S drop extra Cdeg Cdrop : ℕ}
    (U : Submodule ℂ (Fin n → ℂ)) (ha : Module.finrank ℂ U+a=n) (ha' : n-2 ≤ a)
    (P : Matrix (Fin n) (Fin v) ℂ) (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (hinj : Injective F)
    (g : Fin v → Finset (Fin v)) (hF : ∀ s, F s ∈ graphStressSpace g)
    (x : Fin m → Fin n → ℂ) (hinv : slots a ≤ h+m+drop+extra) (hΔ : Δ+1 ≤ Cdeg*S) (hdrop : drop ≤ Cdrop*S)
    (hG : ∀ b ≥ n-2, ∀ T : Matrix (Fin b) (Fin n) ℂ, T.rank = b → sampledGraphNullity g (T*P) ≤ 16*(Δ+1))
    (he : ∀ (j : Fin a ↪ Fin n) (A : Matrix (Fin a) (Fin (n-a)) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose A
      ¬ ∃ marks : Fin (32*S) ↪o Fin m, ∀ i, actualStall (S/4) (restrictedInitial T (materialRows P F)) T x (marks i)) :
    Module.finrank ℂ (directional U (materialRows P F) x) ≤ extra+(Cdrop+16*Cdeg+32)*S := by
  apply transfer_graph_bound U ha
  intro j A
  let e := (completeFirstPivot j).choose
  let T := materialGraphPlane e A
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e A
  have full : T.rank = a := by
    have hh := Matrix.rank_mul_le_left T R
    rw [show T*R=1 from hR,Matrix.rank_one,Fintype.card_fin] at hh
    exact le_antisymm (by simpa using T.rank_le_card_height) hh
  have hrel := integer_relation_bound T P F hinj g hF Δ (hG a ha' T full)
  exact integer_direction_count _ T x hrel hinv hΔ hdrop (he j A)

end Integer

section Named

variable {J V : Type*} [Fintype J] [Fintype V]

/-- Real full-table independence survives deletion of any named
positions, extension to ℂ, and arbitrary complex coefficients. -/
theorem complexify_independent (rows : J → Matrix V V ℝ) (hr : LinearIndependent ℝ rows) :
    LinearIndependent ℂ (fun i => (rows i).map (algebraMap ℝ ℂ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have line (i l : V) : (∑ q, c q*(rows q i l : ℂ)) = 0 := by
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.zero_apply,
      Complex.coe_algebraMap] using congrFun (congrFun hc i) l
  have re : (∑ i, (c i).re • rows i) = 0 := by
    ext i l
    have h := congrArg Complex.reCLM (line i l)
    simpa only [map_sum,map_zero,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] using h
  have im : (∑ i, (c i).im • rows i) = 0 := by
    ext i l
    have h := congrArg Complex.imCLM (line i l)
    simpa only [map_sum,map_zero,Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] using h
  exact Complex.ext (Fintype.linearIndependent_iff.mp hr _ re j) (Fintype.linearIndependent_iff.mp hr _ im j)

theorem complex_faithful_restriction (rows : Fin k → Matrix V V ℝ)
    (hr : Injective (CriticalEmbedding.Incidence.combinationLinearMap rows))
    (live : Fin h ↪ Fin k) :
    Injective (Fintype.linearCombination ℂ (fun j => (rows (live j)).map (algebraMap ℝ ℂ))) := by
  have hi : LinearIndependent ℝ rows := (linearIndependent_iff_injective_fintypeLinearCombination).mpr hr
  exact (complexify_independent _ (hi.comp live live.injective)).fintypeLinearCombination_injective

open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedBaseline
open CriticalEmbedding.Incidence.OldRows

/-- In particular every retained sublist of the genuine paid baseline
has injective formal synthesis throughout the integer conversion. -/
theorem funded_rows_faithful {L Z W Q R : Type*} [Fintype L] [Fintype Z] [Fintype W] [Fintype Q] [Fintype R]
    {inc : L → Z → Prop} [Fintype (Edge inc)] {b : ℕ}
    (layout : Fin 2 → Layout (Fin (b+12)) Q R) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ j, c j ≠ 0) (names : Fin k ≃ FullName (Name inc W) Q R) (live : Fin h ↪ Fin k) :
    let rows := fun i => Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (names i))
    Injective (Fintype.linearCombination ℂ (fun j => (rows (live j)).map (algebraMap ℝ ℂ))) :=
  complex_faithful_restriction _ (fullTable_faithful layout enabled c hc names) live

end Named

section Graph

/-- Reserve names contribute exactly one diagonal each. A reserve
as large as L n S is permitted independently of the earlier short
support bound of 3n. -/
theorem reserve_star_menu {C L Δ : ℕ} (base : Fin v → Finset (Fin v)) (Z : Finset (Fin v))
    (hd : ∀ i, (base i).card ≤ Δ+1) (hb : (∑ i, (base i).card) ≤ C*n*(Nat.sqrt n+1))
    (hz : Z.card ≤ L*n*(Nat.sqrt n+1)) :
    (∀ i, (includeIsolatedDiagonals base Z i).card ≤ (Δ+1)+1) ∧
    (∑ i, (includeIsolatedDiagonals base Z i).card) ≤ (C+L)*n*(Nat.sqrt n+1) := by
  obtain ⟨hi,ht⟩ := includeIsolatedDiagonals_bill base Z
  refine ⟨fun i => (hi i).trans (Nat.add_le_add_right (hd i) 1),?_⟩
  calc
    _ ≤ (∑ i, (base i).card) + Z.card := ht
    _ ≤ C*n*(Nat.sqrt n+1)+L*n*(Nat.sqrt n+1) := Nat.add_le_add hb hz
    _ = _ := by ring

def reserveMenu {C L Δ : ℕ} (base : SparseStarMenu n v C Δ) (Z : Finset (Fin v))
    (hz : Z.card ≤ L*n*(Nat.sqrt n+1)) : SparseStarMenu n v (C+L) (Δ+1) :=
  ⟨includeIsolatedDiagonals base.val Z,reserve_star_menu base.val Z base.property.1 base.property.2 hz⟩

theorem single_isolate_mem (base : Fin v → Finset (Fin v)) (Z : Finset (Fin v)) (j : Fin v) (hj : j ∈ Z) :
    Matrix.single j j (1 : ℂ) ∈ graphStressSpace (includeIsolatedDiagonals base Z) := by
  refine ⟨?_,?_⟩
  · change (Matrix.single j j (1 : ℂ)).transpose = Matrix.single j j 1
    exact Matrix.transpose_single _ _ _
  · intro i l hl
    by_cases he : j=i ∧ j=l
    · obtain ⟨rfl,rfl⟩ := he
      exact (hl (by simp [includeIsolatedDiagonals,hj])).elim
    · simp [Matrix.single,he]

theorem previous_mem (base : Fin v → Finset (Fin v)) (Z : Finset (Fin v)) {D : Ambient v}
    (hD : D ∈ graphStressSpace base) : D ∈ graphStressSpace (includeIsolatedDiagonals base Z) :=
  ⟨hD.1,fun i j hj => hD.2 i j (fun h => hj (baseStar_subset_diagonals base Z i h))⟩

/-- The exact formal matrix of the named reserve is a scalar linear
combination of the genuine basis diagonals at those positions. -/
def isolateFamily {r : ℕ} (owner : Fin r ↪ Fin v) (w : Fin r → ℂ) : Ambient v :=
  ∑ i, w i • Matrix.single (owner i) (owner i) 1

theorem isolateFamily_mem {r : ℕ} (base : Fin v → Finset (Fin v)) (owner : Fin r ↪ Fin v) (w : Fin r → ℂ) :
    isolateFamily owner w ∈ graphStressSpace (includeIsolatedDiagonals base (Finset.univ.map owner)) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (single_isolate_mem base _ _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))

/-- The degree budget and area total of the sparse menu see the same
formal matrix, including all the reserved independent ordinary names. -/
theorem augmented_mem {r : ℕ} (base : Fin v → Finset (Fin v)) (owner : Fin r ↪ Fin v)
    (D : Ambient v) (hD : D ∈ graphStressSpace base) (w : Fin r → ℂ) :
    D + isolateFamily owner w ∈ graphStressSpace (includeIsolatedDiagonals base (Finset.univ.map owner)) :=
  Submodule.add_mem _ (previous_mem base _ hD) (isolateFamily_mem base owner w)

end Graph

section ActualBank

open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedBaseline
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Coefficients.Continuation

variable {W : Type*} [Fintype W]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- Support and degree of the genuine special matrices, uniformly in
enabled banks and the retained real shifts. The single graph is
trimmed at every original unrelated vertex. -/
theorem genuine_special_graph (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0) :
    let pos : 0 < n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ),
        (∀ j, c j ≠ 0) → ∀ (name : Fin k ≃ FullPositions n pos W) (j : Fin k), j ∉ ordinarySlots name →
        ((fundedSquares layout enabled c name j).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val := by
  intro pos layout
  let inc := fun (j : OldLine n) (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n pos j
  let allStars : PhysicalVertices n W → Finset (PhysicalVertices n W) := fullStar (oldStar inc) layout
  let whole (i : Fin v) := (allStars (e i)).map e.symm.toEmbedding
  let split : Fin v ≃ W ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
  let keep := retainedRows split ∅
  let trimmed := trim whole keep
  have hdeg (i : Fin v) : (whole i).card ≤ extendedDegree (oldDegree n)+1 := by
    rw [show (whole i).card = (allStars (e i)).card from Finset.card_map _]
    exact (named_fullStar_card (Δ := oldDegree n) (fun j => (oldLineDegree pos j).le) (oldPointDegree_le pos) l r hl hr (e i)).trans (Nat.le_succ _)
  have hcount : keep.card ≤ 7000000*n := by
    simpa only [Finset.card_empty,zero_add] using (retainedRows_card split ∅).trans
      (Nat.add_le_add_left (special_card_le pos) (∅ : Finset W).card)
  have harea : (∑ i, (trimmed i).card) ≤ 6000000000*n*(Nat.sqrt n+1) := by
    calc
      _ ≤ keep.card*(846*(Nat.sqrt n+1)) := trim_sum whole keep _ (fun i => (hdeg i).trans (closed_star_846 hn))
      _ ≤ (7000000*n)*(846*(Nat.sqrt n+1)) := Nat.mul_le_mul_right _ hcount
      _ = 5922000000*n*(Nat.sqrt n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨⟨trimmed,fun i => (trim_card whole keep i).trans (hdeg i),harea⟩,?_⟩
  intro enabled c hc name j hj
  let B := fundedSquares layout enabled c name
  have hsym : (B j).IsSymm := by
    ext i l
    exact mul_comm _ _
  refine ⟨(hsym.submatrix e).map _,?_⟩
  intro i s hs
  suffices hh : B j (e i) (e s) = 0 by
    change algebraMap ℝ ℂ (B j (e i) (e s)) = 0
    rw [hh,map_zero]
  by_cases hi : i ∈ keep
  · have ho : e s ∉ allStars (e i) := by
      intro hh
      apply hs
      change s ∈ trim whole keep i
      rw [trim,if_pos hi]
      exact Finset.mem_map.mpr ⟨e s,hh,e.symm_apply_apply s⟩
    have he := baseline_supported layout enabled c hc name (Pi.single j (1 : ℝ)) (e i) (e s) ho
    have hsB : combination B (Pi.single j 1) = B j := by
      change Fintype.linearCombination ℝ B (Pi.single j 1) = _
      rw [Fintype.linearCombination_apply_single,one_smul]
    change combination B (Pi.single j 1) (e i) (e s) = 0 at he
    simpa only [hsB] using he
  · obtain ⟨o,ho,_⟩ := missing_row split (∅ : Finset W) i hi
    have hcoord : e i = ordinaryVertex o := splitOrdinary.injective ho
    have hn' : name j ≠ ordinaryName o := by
      intro h
      have eq : ordinarySlot name o = j := name.injective ((name.apply_symm_apply _).trans h.symm)
      exact hj (Finset.mem_map.mpr ⟨o,Finset.mem_univ _,eq⟩)
    change tableFirst layout enabled (old c) (fallback c) (name j) (e i) * _ = 0
    rw [hcoord,ordinary_entry,if_neg hn',zero_mul]

/-- Enlarge precisely that funded graph by the selected genuine
reserve diagonals and place each retained generator in the same graph
space which was bought by the all-pattern integer window. -/
theorem genuine_reserve_graph {r₀ L : ℕ} (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (owner : Fin r₀ ↪ Fin v) (hres : r₀ ≤ L*n*(Nat.sqrt n+1)) :
    let pos : 0 < n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ g : SparseStarMenu n v (6000000000+L) (extendedDegree (oldDegree n)+1),
      (∀ (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ),
        (∀ j, c j ≠ 0) → ∀ (name : Fin k ≃ FullPositions n pos W) (j : Fin k), j ∉ ordinarySlots name →
        ((fundedSquares layout enabled c name j).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val) ∧
      (∀ i, Matrix.single (owner i) (owner i) (1 : ℂ) ∈ graphStressSpace g.val) := by
  intro pos layout
  obtain ⟨g,hg⟩ := genuine_special_graph (k := k) hn e l r hl hr
  let Z := Finset.univ.map owner
  have hz : Z.card ≤ L*n*(Nat.sqrt n+1) := by simpa [Z] using hres
  refine ⟨reserveMenu g Z hz,?_,?_⟩
  · intro enabled c hc name j hj
    exact previous_mem _ _ (hg enabled c hc name j hj)
  · exact fun i => single_isolate_mem g.val Z _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

def reserveOwner (e : Fin v ≃ PhysicalVertices n W) {b : ℕ} (reserve : Fin b ↪ W) : Fin b ↪ Fin v where
  toFun i := e.symm (ordinaryVertex (reserve i))
  inj' := by
    intro i j he
    have hh := e.symm.injective he
    exact reserve.injective (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hh))))

theorem ordinary_row_matrix {L Z Q R : Type*} {inc : L → Z → Prop} [Fintype L] [Fintype Z]
    [Fintype (Edge inc)] [Fintype Q] [Fintype R] {b : ℕ}
    (layout : Fin 2 → Layout (Fin (b+12)) Q R) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin k ≃ FullName (Name inc W) Q R)
    (e : Fin v ≃ AllVertices L Z W (Fin (b+12)) Q R) (s : W) :
    ((fundedSquares layout enabled c name (ordinarySlot name s)).submatrix e e).map (algebraMap ℝ ℂ) =
      Matrix.single (e.symm (ordinaryVertex s)) (e.symm (ordinaryVertex s)) 1 := by
  have eval (x : AllVertices L Z W (Fin (b+12)) Q R) :
      tableFirst layout enabled (old c) (fallback c) (ordinaryName s) x = if ordinaryVertex s = x then 1 else 0 := by
    rcases x with y | y
    · simp [tableFirst,ordinaryName,ordinaryVertex,old,oldReading,expandName,namedFirst,elementaryCoordinate]
    · simp [tableFirst,ordinaryName,ordinaryVertex]
  ext i j
  have name_eq : name (ordinarySlot name s) = ordinaryName s := name.apply_symm_apply _
  simp only [fundedSquares,Matrix.map_apply,Matrix.submatrix_apply,Funded.covectorSquare,Matrix.of_apply,
    name_eq,eval,Matrix.single_apply]
  have left : e.symm (ordinaryVertex s) = i ↔ ordinaryVertex s=e i := e.symm_apply_eq
  have right : e.symm (ordinaryVertex s) = j ↔ ordinaryVertex s=e j := e.symm_apply_eq
  by_cases hi : ordinaryVertex s = e i <;> by_cases hj : ordinaryVertex s = e j <;>
    simp [left,right,hi,hj]

/-- Formal synthesis in the exact ordering of the elected elementary
and retained name lists, including the reserve. -/
def namedDecode {V : Type*} (e : Fin v ≃ V) (rows : Fin k → Matrix V V ℝ) (live : Fin h ↪ Fin k) :
    (Fin h → ℂ) →ₗ[ℂ] Ambient v :=
  Fintype.linearCombination ℂ (fun i => ((rows (live i)).submatrix e e).map (algebraMap ℝ ℂ))

theorem namedDecode_injective {V : Type*} [Fintype V] (e : Fin v ≃ V) (rows : Fin k → Matrix V V ℝ)
    (live : Fin h ↪ Fin k) (hr : Injective (combinationLinearMap rows)) : Injective (namedDecode e rows live) := by
  intro c d he
  apply complex_faithful_restriction rows hr live
  ext j s
  obtain ⟨i,rfl⟩ := e.surjective j
  obtain ⟨l,rfl⟩ := e.surjective s
  simpa only [namedDecode,Fintype.linearCombination_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,
    Matrix.submatrix_apply] using congrFun (congrFun he i) l

/-- A retained initial list specifies genuine old/bank vertices or
one of the genuine reserved ordinary names. It may delete any of the
special positions and any reserved isolates. All survivors keep the
original table numbering. -/
theorem funded_initial_integer_bound {b L : ℕ} (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (reserve : Fin b ↪ W) (hres : b ≤ L*n*(Nat.sqrt n+1))
    (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin k ≃ FullPositions n (show 0<n by omega) W) (live : Fin h ↪ Fin k)
    (hpaid : ∀ i, live i ∉ ordinarySlots name ∨ ∃ j, live i = ordinarySlot name (reserve j))
    (P : Matrix (Fin n) (Fin v) ℂ) (T : Matrix (Fin a) (Fin n) ℂ) (ha : n-2 ≤ a) (hT : T.rank=a)
    (hwin : ∀ g : SparseStarMenu n v (6000000000+L) (extendedDegree (oldDegree n)+1),
      ∀ a₁ ≥ n-2, ∀ A : Matrix (Fin a₁) (Fin n) ℂ, A.rank=a₁ → sampledGraphNullity g.val (A*P) ≤ 16*((extendedDegree (oldDegree n)+1)+1)) :
    let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
    let rows := fundedSquares layout enabled c name
    let F := namedDecode e rows live
    Module.finrank ℂ (Matrix.of (restrictedInitial T (materialRows P F))).transpose.mulVecLin.ker ≤
      16*((extendedDegree (oldDegree n)+1)+1) := by
  intro layout rows F
  obtain ⟨g,hsp,his⟩ := genuine_reserve_graph (k := k) hn e l r hl hr (reserveOwner e reserve) hres
  have hi : Injective F := namedDecode_injective e rows live (fullTable_faithful layout enabled c hc name)
  have hmem (j : Fin h) : ((rows (live j)).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val := by
    rcases hpaid j with h | ⟨s,hs⟩
    · exact hsp enabled c hc name _ h
    · have eq : ((rows (live j)).submatrix e e).map (algebraMap ℝ ℂ) =
          Matrix.single (reserveOwner e reserve s) (reserveOwner e reserve s) 1 := by
        rw [hs]
        exact ordinary_row_matrix (b := colors n) layout enabled c name e (reserve s)
      exact (congrArg (fun A : Ambient v => A ∈ graphStressSpace g.val) eq).mpr (his s)
  apply integer_relation_bound T P F hi g.val _ _ (hwin g a ha T hT)
  intro c
  change (∑ i, c i • ((rows (live i)).submatrix e e).map (algebraMap ℝ ℂ)) ∈ graphStressSpace g.val
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)

end ActualBank

end CriticalEmbedding.Coefficients.FundedRestricted
