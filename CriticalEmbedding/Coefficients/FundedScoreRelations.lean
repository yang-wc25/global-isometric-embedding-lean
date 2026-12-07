import CriticalEmbedding.Coefficients.RawScoreKernelWindow
import CriticalEmbedding.Coefficients.RewrittenRowBudget
import CriticalEmbedding.Coefficients.FixedPlaneSparseElection
import CriticalEmbedding.Incidence.MaterialTableElection

/-! # Relations among the surviving special scores and optional old lines

The optional line squares occupy genuine diagonal positions of the ambient
funded graph. Every original line survives in this ambient indexing, even
at a mark where its incident edges have been moved to individual isolates.
The constitutive line readings distinguish the optional diagonal coordinates
from the entire funded square table. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Function Manifold Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section MaterialKernel

variable {n q v : ℕ}

private theorem material_pair_probe (i j : Fin n) :
    ∃ w : Fin ((n+1).choose 2) → ℝ, ∀ α : Fin n → ℝ,
      dotProduct (materialSquareRow α) w = 2*(α i*α j) := by
  let Q := Matrix.single i j (1 : ℝ) + Matrix.single j i 1
  have hs : Q.IsSymm := by
    change Q.transpose = Q
    simp only [Q,Matrix.transpose_add,Matrix.transpose_single,add_comm]
  obtain ⟨w,hw⟩ := materialStress_represents Q hs
  refine ⟨w,fun α => ?_⟩
  rw [materialSquareRow_apply,hw,coordinateStress_apply]
  have single_read (a b : Fin n) :
      (∑ x,∑ y,Matrix.single a b (1 : ℝ) x y*(α x*α y))=α a*α b := by
    rw [Finset.sum_eq_single a]
    · simp [Matrix.single_apply]
    · intro x _ ne
      simp [Matrix.single_apply,ne,Ne.symm ne]
    · simp
  simp only [Q,Matrix.add_apply,add_mul,Finset.sum_add_distrib,single_read]
  ring

/-- A linear relation among actual material scores kills precisely the
same weighted tensor as a linear relation among actual covector squares. -/
theorem scoreKernel_iff_squareCombination (α : Fin q → Fin n → ℝ) (u : Fin q → ℝ) :
    u ∈ (Matrix.of (fun i => materialSquareRow (α i))).transpose.mulVecLin.ker ↔
      combination (fun i => Funded.covectorSquare (α i)) u = 0 := by
  rw [scoreTransposeKernel_eq_rowRelations]
  change (∑ k, u k • materialSquareRow (α k)) = 0 ↔ _
  constructor
  · intro h
    ext i j
    obtain ⟨w,hw⟩ := material_pair_probe i j
    have he := congrArg (fun r : Fin ((n+1).choose 2) → ℝ => dotProduct r w) h
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,hw,zero_dotProduct] at he
    change (∑ k, u k • Funded.covectorSquare (α k)) i j = 0
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Funded.covectorSquare,Matrix.of_apply]
    have hdouble : (∑ k, u k * (2*(α k i*α k j))) = 2*(∑ k, u k*(α k i*α k j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdouble] at he
    linarith
  · intro h
    have hentry (i j : Fin n) : (∑ k, u k*(α k i*α k j)) = 0 := by
      simpa only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Funded.covectorSquare,
        Matrix.of_apply,Matrix.zero_apply] using congrFun (congrFun h i) j
    funext b
    let Z := materialStressEntries n (Pi.single b 1)
    change (∑ k, u k • materialSquareRow (α k)) b = 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ k, u k*coordinateStress n Z (α k) (α k)) = 0
    calc
      (∑ k,u k*coordinateStress n Z (α k) (α k))=
          ∑ k,∑ i,∑ j,u k*(Z i j*(α k i*α k j)) := by
        change (∑ k,u k*(∑ i,∑ j,Z i j*(α k i*α k j)))=
          ∑ k,∑ i,∑ j,u k*(Z i j*(α k i*α k j))
        simp only [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k, u k*(Z i j*(α k i*α k j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, Z i j*(∑ k, u k*(α k i*α k j)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by simp only [hentry,mul_zero,Finset.sum_const_zero]

/-- A true score relation annihilates the ambient formal square sum
after substitution of precisely the same elementary first matrix. -/
theorem scoreKernel_iff_formalEvaluation (P : Matrix (Fin n) (Fin v) ℝ)
    (φ : Fin q → Fin v → ℝ) (u : Fin q → ℝ) :
    u ∈ (Matrix.of (fun i => materialSquareRow (P.mulVec (φ i)))).transpose.mulVecLin.ker ↔
      evaluate P (combination (fun i => Funded.covectorSquare (φ i)) u) = 0 := by
  rw [scoreKernel_iff_squareCombination]
  have h (i : Fin q) : Funded.covectorSquare (P.mulVec (φ i)) = evaluate P (Funded.covectorSquare (φ i)) :=
    (Incidence.LargeSupport.FundedMaterial.evaluate_square P (φ i)).symm
  simp only [h,combination,evaluate,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

end MaterialKernel

namespace FlagStarRows

section Independence

variable {A L I₀ Q T V : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {m q s v : ℕ}

/-- The linear old-row identity evaluates to one on its own line square
and zero on the full issued table. All mixed entries have their actual
inverse-shift coefficient. -/
def optionalLineTest (r : L → A → ℝ) (l : L) :
    Matrix (TableVertex (L ⊕ A) V) (TableVertex (L ⊕ A) V) ℝ →ₗ[ℝ] ℝ where
  toFun D := D (.inl (.inl l)) (.inl (.inl l)) + ∑ a, r l a*D (.inl (.inl l)) (.inl (.inr a))
  map_add' D E := by simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]; abel
  map_smul' c D := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring

/-- Each optional scalar is the original line vertex, including the
line whose incident edges are being rewritten at this mark. -/
def ambientLine {A V : Type*} (l : L) : TableVertex (L ⊕ A) V → ℝ := Pi.single (.inl (.inl l)) 1

private theorem test_ambientLine (r : L → A → ℝ) (l j : L) :
    optionalLineTest (V := V) r l (Funded.covectorSquare (ambientLine j)) = if j=l then 1 else 0 := by
  by_cases h : j=l
  · simp [h,optionalLineTest,Funded.covectorSquare,ambientLine,Pi.single_apply]
  · simp [h,Ne.symm h,optionalLineTest,Funded.covectorSquare,ambientLine,Pi.single_apply]

private theorem independent_adjoin_tested {X B C : Type*} [Fintype B] [Fintype C]
    [AddCommGroup X] [Module ℝ X] (F : B → X) (G : C → X) (hF : LinearIndependent ℝ F)
    (J : C → X →ₗ[ℝ] ℝ) (hkill : ∀ j i, J j (F i) = 0)
    (hread : ∀ j i, J j (G i) = if i=j then 1 else 0) : LinearIndependent ℝ (Sum.elim F G) := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  rw [Fintype.sum_sum_type] at hu
  simp only [Sum.elim_inl,Sum.elim_inr] at hu
  have hr (j : C) : u (.inr j) = 0 := by
    have hj := congrArg (J j) hu
    simpa [map_sum,map_smul,hkill,hread,smul_eq_mul,mul_ite] using hj
  have hl : (∑ i, u (.inl i) • F i) = 0 := by simpa only [hr,zero_smul,Finset.sum_const_zero,add_zero] using hu
  rintro (i | j)
  · exact Fintype.linearIndependent_iff.mp hF (fun i => u (.inl i)) hl i
  · exact hr j

/-- Joint independence of all optional line squares and the original
complete funded square table. It holds for either bank pattern. -/
theorem fullFundedSquares_with_lines_independent (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (en : Fin 2 → Prop) (c : Edge inc → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) :
    LinearIndependent ℝ (Sum.elim (fundedSquares layout en c name)
      (fun j : L => Funded.covectorSquare (ambientLine j))) := by
  let tests := optionalLineTest (V := Vertices (Fin (m+12)) Q T) (inverseShifts (O := OldIsolates I₀ Q T) c)
  apply independent_adjoin_tested _ _ _ tests _ (test_ambientLine _)
  · exact linearIndependent_iff_injective_fintypeLinearCombination.mpr (fullTable_faithful layout en c hc name)
  · intro j i
    have h := (funded_compatible layout en c hc name (Pi.single i 1)).old.reading j
    have he : combination (fundedSquares layout en c name) (Pi.single i 1) = fundedSquares layout en c name i := by
      change (Fintype.linearCombination ℝ _ (Pi.single i 1)) = _
      rw [Fintype.linearCombination_apply_single,one_smul]
    rw [he] at h
    exact h

private theorem padded_reading_sum (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (en : Fin 2 → Prop) (c : Edge inc → ℝ) (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (e : Fin v → FundingVertex L A (I₀ ⊕ Edge inc) Q T m) (w : Fin q → ℝ) :
    (paddedSquare (vertexEmbedding o)
      (combination (fundedSquares layout en (keptScale c o) name) w)).submatrix e e =
      ∑ j,w j • Funded.covectorSquare
        (fun i : Fin v => tableFirst layout en (old c) (fallback c) (ambientName o (name j)) (e i)) := by
  have h := congrArg
    (fun Z : Matrix (FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
      (FundingVertex L A (I₀ ⊕ Edge inc) Q T m) ℝ => Z.submatrix e e)
    (padded_funded_combination layout en c o name w)
  refine h.trans ?_
  ext i k
  simp only [combination,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,
    Funded.covectorSquare,Matrix.of_apply]

private theorem registered_reading_sum (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (e : Fin v → FundingVertex L A (I₀ ⊕ Edge inc) Q T m) (w : Fin q → ℝ) :
    rewrittenRegisteredMatrix layout en c name o e w =
      ∑ j,w j • Funded.covectorSquare
        (fun i : Fin v => tableFirst layout en (old c) (fallback c)
          (ambientName o (fullEquiv o (name j))) (e i)) :=
  padded_reading_sum layout en c o (name.trans (fullEquiv o)) e w

end Independence

section Retained

variable {X K N L : Type*} [Fintype K] [Fintype N] [Fintype L] {q n v : ℕ}

/-- One ordering is used for the formal coefficients, the material
firsts and the entries of the transpose matrix. -/
def retainedReading {Y : Type*} (protectedNames erased : Finset (Fin q)) (s : Finset L)
    (old : Fin q → Y) (optional : L → Y) : Fin (Fintype.card (RetainedSpecialName protectedNames erased s)) → Y :=
  fun i => Sum.elim (fun j : (protectedNames \ erased : Finset (Fin q)) => old j.val)
    (fun j : s => optional j.val) ((Fintype.equivFin _).symm i)

private theorem retainedReading_map {Y Z : Type*} (protectedNames erased : Finset (Fin q)) (s : Finset L)
    (f : Y → Z) (a : Fin q → Y) (b : L → Y) (i) :
    f (retainedReading protectedNames erased s a b i) =
      retainedReading protectedNames erased s (fun j => f (a j)) (fun j => f (b j)) i := by
  rcases h : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm i with j | j <;>
    simp only [retainedReading,h,Sum.elim_inl,Sum.elim_inr]

private theorem retained_sum [AddCommGroup X] [Module ℝ X]
    (protectedNames erased : Finset (Fin q)) (s : Finset L) (old : Fin q → X) (opt : L → X)
    (u : Fin (Fintype.card (RetainedSpecialName protectedNames erased s)) → ℝ) :
    let idx := Fintype.equivFin (RetainedSpecialName protectedNames erased s)
    let included : (protectedNames \ erased : Finset (Fin q)) ↪ Fin q := Function.Embedding.subtype _
    let w := ambientCoefficient included (fun j => u (idx (.inl j)))
    (∑ i, u i • retainedReading protectedNames erased s old opt i) =
      (∑ j, w j • old j) + ∑ j : s, u (idx (.inr j)) • opt j.val := by
  intro idx included w
  rw [sum_ambientCoefficient]
  let read := Sum.elim (fun i : (protectedNames \ erased : Finset (Fin q)) => old i.val) (fun j : s => opt j.val)
  calc
    _ = ∑ j, u (idx j) • read j := by
      simpa only [retainedReading,idx,read,Equiv.symm_apply_apply] using
        (idx.sum_comp (fun i => u i • read (idx.symm i))).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

private theorem reindexed_independence {J : Type*} [Fintype J] (e : Fin v ≃ N)
    (D : J → Matrix N N ℝ) (hD : LinearIndependent ℝ D) :
    LinearIndependent ℝ (fun j => (D j).submatrix e e) := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  apply Fintype.linearIndependent_iff.mp hD u
  ext i j
  simpa only [Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply,Equiv.apply_symm_apply,
    Matrix.zero_apply] using congrFun (congrFun hu (e.symm i)) (e.symm j)

private def retainedInclusion (protectedNames erased : Finset (Fin q)) (s : Finset L) (name : Fin q ↪ K) :
    Fin (Fintype.card (RetainedSpecialName protectedNames erased s)) ↪ K ⊕ L :=
  (Fintype.equivFin _).symm.toEmbedding.trans
    (Function.Embedding.sumMap ((Function.Embedding.subtype _).trans name) (Function.Embedding.subtype _))

private theorem retained_independence (protectedNames erased : Finset (Fin q)) (s : Finset L)
    (name : Fin q ↪ K) (row : K → X) (opt : L → X) [AddCommGroup X] [Module ℝ X]
    (h : LinearIndependent ℝ (Sum.elim row opt)) :
    LinearIndependent ℝ (retainedReading protectedNames erased s (fun i => row (name i)) opt) := by
  let inc := retainedInclusion protectedNames erased s name
  have he : (Sum.elim row opt) ∘ inc = retainedReading protectedNames erased s (fun i => row (name i)) opt := by
    funext i
    cases ht : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm i with
    | inl j => simp [inc,retainedInclusion,retainedReading,ht,Function.Embedding.sumMap]
    | inr j => simp [inc,retainedInclusion,retainedReading,ht,Function.Embedding.sumMap]
  rw [← he]
  exact h.comp inc inc.injective

private theorem retained_submatrix_independence (e : Fin v ≃ N)
    (protectedNames erased : Finset (Fin q)) (s : Finset L) (name : Fin q ↪ K)
    (row : K → Matrix N N ℝ) (opt : L → Matrix N N ℝ)
    (h : LinearIndependent ℝ (Sum.elim row opt)) :
    LinearIndependent ℝ (retainedReading protectedNames erased s
      (fun i => (row (name i)).submatrix e e) (fun j => (opt j).submatrix e e)) := by
  have hi := reindexed_independence e (Sum.elim row opt) h
  have eq : (fun j => (Sum.elim row opt j).submatrix e e)=
      Sum.elim (fun i => (row i).submatrix e e) (fun j => (opt j).submatrix e e) := by
    funext j
    cases j <;> rfl
  have hfull : LinearIndependent ℝ
      (Sum.elim (fun i => (row i).submatrix e e) (fun j => (opt j).submatrix e e)) :=
    Eq.mp (congrArg (fun R => LinearIndependent ℝ R) eq) hi
  exact retained_independence protectedNames erased s name
    (fun i => (row i).submatrix e e) (fun j => (opt j).submatrix e e) hfull

private theorem submatrix_ambient_combination {s : ℕ} (e : Fin v ≃ N) (name : Fin q ↪ Fin s)
    (row : Fin s → Matrix N N ℝ) (w : Fin q → ℝ) :
    (combination row (ambientCoefficient name w)).submatrix e e=
      ∑ j,w j • (row (name j)).submatrix e e := by
  have he := sum_ambientCoefficient name w row
  ext i k
  have h := congrArg (fun Z : Matrix N N ℝ => Z (e i) (e k)) he
  simpa only [combination,Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply] using h

private theorem combination_submatrix_of_eq {s : ℕ} (e : Fin v ≃ N) (name : Fin q ↪ Fin s)
    (row : Fin s → Matrix N N ℝ) (w : Fin q → ℝ) (D : Matrix N N ℝ)
    (h : D=combination row (ambientCoefficient name w)) :
    (∑ j,w j • (row (name j)).submatrix e e)=D.submatrix e e :=
  (submatrix_ambient_combination e name row w).symm.trans
    (congrArg (fun Z : Matrix N N ℝ => Z.submatrix e e) h).symm

private theorem sparse_original_weights (protectedNames erased : Finset (Fin q))
    (ordinary : Finset (Fin q)) (hdis : Disjoint protectedNames ordinary)
    (u : (protectedNames \ erased : Finset (Fin q)) → ℝ) :
    unrelatedCount ordinary (ambientCoefficient (Function.Embedding.subtype _) u) = 0 := by
  change (ordinary.filter _).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨ho,hn⟩ := Finset.mem_filter.mp hi
  apply hn
  apply ambientCoefficient_outside
  rintro ⟨j,rfl⟩
  exact Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mp j.property).1 ho

private theorem optional_sum_off_star (e : Fin v ≃ TableVertex (L ⊕ K) N) (s : Finset L)
    (t : s → ℝ) (star : Fin v → Finset (Fin v))
    (h : ∀ j : L, e.symm (.inl (.inl j)) ∈ star (e.symm (.inl (.inl j))))
    (i k : Fin v) (hk : k ∉ star i) :
    (∑ j : s, t j • (Funded.covectorSquare (ambientLine j.val)).submatrix e e) i k = 0 := by
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  let p : TableVertex (L ⊕ K) N := .inl (.inl j.val)
  have hout : e i ≠ p ∨ e k ≠ p := by
    by_contra! hneg
    have hi : i = e.symm p := (e.symm_apply_eq.mpr hneg.1.symm).symm
    have ht : k = e.symm p := (e.symm_apply_eq.mpr hneg.2.symm).symm
    apply hk
    rw [hi,ht]
    exact h j.val
  change t j * ((Pi.single p 1 : TableVertex (L ⊕ K) N → ℝ) (e i) *
    (Pi.single p 1 : TableVertex (L ⊕ K) N → ℝ) (e k)) = 0
  rcases hout with hi|hk'
  · simp [Pi.single_eq_of_ne hi]
  · simp [Pi.single_eq_of_ne hk']

end Retained

section Actual

variable {I₀ : Type*} [Fintype I₀] {n v q a : ℕ}
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- The actual old/supplementary entries used by the retained score
list. The coordinates of a moved edge are its own ambient isolate. -/
def rewrittenScoreFirst (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (colors n+12)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (j : Fin q) : Fin v → ℝ :=
  fun i => tableFirst layout enabled (old c) (fallback c) (ambientName o (fullEquiv o (name j))) (e i)

private theorem rewrittenScore_sum (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (colors n+12)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (w : Fin q → ℝ) :
    rewrittenRegisteredMatrix (m := colors n) layout enabled c name o e w =
      ∑ j,w j • Funded.covectorSquare (rewrittenScoreFirst pos e layout enabled c name o j) :=
  registered_reading_sum (A := RetainedPlanePoint n) (L := OldLine n) (I₀ := I₀)
    (Q := Quints n) (T := Triples n) (inc := oldIncidence pos) (m := colors n)
    (q := q) (v := v) layout enabled c name o e w

/-- The full funding graph and the pointwise short-support graph both
see exactly the optional diagonals. Testing their true score kernel
against the fixed-plane sparse election gives the actual relation bound
for every deletion and every optional subset. -/
theorem rewrittenFundedScoreSynthesis (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (protectedNames erased : Finset (Fin q)) (hdis : Disjoint protectedNames (ordinarySlots name))
    (s : Finset (OldLine n)) (P : Matrix (Fin a) (Fin v) ℝ)
    (hall : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)), ∀ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm → (∀ i j, j ∉ g.val i → D i j = 0) → P*D*P.transpose = 0 → D.rank ≤ 2) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun b => namedLayout (count n) (colors n) (l b) (r b) (hl b) (hr b)
    let read := rewrittenScoreFirst pos e layout enabled c name o
    let opt := fun j : OldLine n => P.col (e.symm (.inl (.inl j)))
    let scores := Matrix.of (retainedSpecialScoreTable protectedNames erased s
      (fun i => materialSquareRow (P.mulVec (read i))) (fun j => materialSquareRow (opt j)))
    SparseSpecialSynthesis scores v Δ := by
  intro Δ layout read opt scores
  let reduced := name.trans (fullEquiv (inc := oldIncidence pos) o)
  let W := I₀ ⊕ Edge (oldIncidence pos)
  let allName := (Fintype.equivFin (FullPositions n pos W)).symm
  let incl := nameInclusion o reduced allName
  let allRows := fundedSquares layout enabled c allName
  let first := fun j : OldLine n => (ambientLine j) ∘ e
  let φ := retainedReading protectedNames erased s read first
  let row := fun j => Funded.covectorSquare (φ j)
  let F := combinationLinearMap row
  let idx := Fintype.equivFin (RetainedSpecialName protectedNames erased s)
  let D := rewrittenRegisteredMatrix (m := colors n) layout enabled c name o e
  let optional := fun j : OldLine n => (Funded.covectorSquare (ambientLine j)).submatrix e e
  let oldRow := fun j => (allRows (incl j)).submatrix e e
  have hold (j : Fin q) : Funded.covectorSquare (read j) = oldRow j := by
    ext i k
    simp only [oldRow,allRows,incl,nameInclusion,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      fundedSquares,Equiv.apply_symm_apply,Funded.covectorSquare,Matrix.submatrix_apply,Matrix.of_apply] <;> rfl
  have hrow : row = retainedReading protectedNames erased s oldRow optional := by
    funext j
    rw [show row j = Funded.covectorSquare (retainedReading protectedNames erased s read first j) from rfl,
      retainedReading_map protectedNames erased s (fun x : Fin v → ℝ => Funded.covectorSquare x) read first j]
    simp only [hold] <;> rfl
  have hind : LinearIndependent ℝ row := by
    have hret : LinearIndependent ℝ (retainedReading protectedNames erased s oldRow optional) :=
      retained_submatrix_independence e protectedNames erased s incl allRows
        (fun j : OldLine n => Funded.covectorSquare (ambientLine j))
        (fullFundedSquares_with_lines_independent layout enabled c hc allName)
    exact Eq.mpr (congrArg (fun R => LinearIndependent ℝ R) hrow) hret
  have hopt (j : OldLine n) : P.mulVec (first j) = opt j := by
    funext i
    let a₀ := e.symm (.inl (.inl j))
    have he (k : Fin v) : first j k = if a₀=k then 1 else 0 := by
      by_cases hk : a₀ = k
      · subst k
        simp [first,ambientLine,a₀]
      · have hne : (.inl (.inl j) : PhysicalVertices n W) ≠ e k := by
          intro h
          exact hk (e.symm_apply_eq.mpr h)
        simp [first,ambientLine,Pi.single_apply,hne,hk,Ne.symm hne]
    simp [Matrix.mulVec,dotProduct,he,mul_ite,opt,a₀]
  have hscore : scores = Matrix.of (fun j => materialSquareRow (P.mulVec (φ j))) := by
    ext j k
    cases h : idx.symm j with
    | inl i =>
      change (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm j = .inl i at h
      simp only [scores,retainedSpecialScoreTable,Matrix.of_apply,φ,retainedReading,h,Sum.elim_inl]
    | inr i =>
      change retainedReading protectedNames erased s (fun i => materialSquareRow (P.mulVec (read i)))
        (fun i => materialSquareRow (opt i)) j k = materialSquareRow (P.mulVec (φ j)) k
      change (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm j = .inr i at h
      simp only [retainedReading,h,Sum.elim_inr,φ,hopt]
  obtain ⟨star,hdegree,hline,hD,hmenu⟩ := rewritten_row_graph_with_line_diagonals hn pos e l r hl hr enabled c hc name o
  refine ⟨F,star,hind.fintypeLinearCombination_injective,hdegree,?_⟩
  intro u hu
  rw [hscore,scoreKernel_iff_formalEvaluation] at hu
  let live : (protectedNames \ erased : Finset (Fin q)) ↪ Fin q := Function.Embedding.subtype _
  let w := ambientCoefficient live (fun j => u (idx (.inl j)))
  let b := fun j : s => u (idx (.inr j))
  have hsplit : F u = D w + ∑ j : s, b j • optional j.val := by
    change (∑ j, u j • row j) = _
    rw [hrow,retained_sum]
    congr 1
    have hpad : D w = ∑ j,w j • Funded.covectorSquare (read j) :=
      rewrittenScore_sum (I₀ := I₀) (n := n) (v := v) (q := q) pos e layout enabled c name o w
    simpa only [hold] using hpad.symm
  have hsym : (F u).IsSymm := by
    ext i j
    change (∑ k, u k • row k) j i = (∑ k, u k • row k) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,row,Funded.covectorSquare,Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsupp (T : Fin v → Finset (Fin v))
      (ht : ∀ j : OldLine n, e.symm (.inl (.inl j)) ∈ T (e.symm (.inl (.inl j))))
      (hz : ∀ i k, k ∉ T i → D w i k = 0) : ∀ i k, k ∉ T i → F u i k = 0 := by
    intro i k hk
    rw [hsplit,Matrix.add_apply,hz i k hk,zero_add]
    exact optional_sum_off_star e s b T ht i k hk
  have hz : unrelatedCount (ordinarySlots name) w = 0 :=
    sparse_original_weights protectedNames erased (ordinarySlots name) hdis _
  obtain ⟨g,hgl,hg⟩ := hmenu w (hz.le.trans (Nat.zero_le _))
  exact ⟨hsym,hall g (F u) hsym (hsupp g.val hgl hg) hu,hsupp star hline (hD w).2⟩

/-- On the original special inventory the fixed-plane test pays the same two
closed stars for every erased list and every optional list of old lines. -/
theorem rewrittenFundedScoreKernel_bound (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (erased : Finset (Fin q))
    (s : Finset (OldLine n)) (P : Matrix (Fin a) (Fin v) ℝ)
    (hall : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)), ∀ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm → (∀ i j, j ∉ g.val i → D i j = 0) → P*D*P.transpose = 0 → D.rank ≤ 2) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun b => namedLayout (count n) (colors n) (l b) (r b) (hl b) (hr b)
    let read := rewrittenScoreFirst pos e layout enabled c name o
    let opt := fun j : OldLine n => P.col (e.symm (.inl (.inl j)))
    let scores := Matrix.of (retainedSpecialScoreTable (ordinarySlots name)ᶜ erased s
      (fun i => materialSquareRow (P.mulVec (read i))) (fun j => materialSquareRow (opt j)))
    Module.finrank ℝ scores.transpose.mulVecLin.ker ≤ 2*(Δ+1) := by
  exact (rewrittenFundedScoreSynthesis hn pos e l r hl hr enabled c hc name o
    (ordinarySlots name)ᶜ erased disjoint_compl_left s P hall).relation_bound

end Actual

end FlagStarRows

#print axioms scoreKernel_iff_formalEvaluation
#print axioms FlagStarRows.fullFundedSquares_with_lines_independent
#print axioms FlagStarRows.rewrittenFundedScoreSynthesis
#print axioms FlagStarRows.rewrittenFundedScoreKernel_bound

end CriticalEmbedding.Coefficients
