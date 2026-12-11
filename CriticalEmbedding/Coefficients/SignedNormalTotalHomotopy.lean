import CriticalEmbedding.Coefficients.SignedNormalTotals

/-! The local homotopies on all faces of a flag sum to an ordinary
chain homotopy on the actual integral carrier total. Both boundary
directions are retained in the sum, including the last rectangle map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.SignedNormalTotalHomotopy

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open NestedCarrierResolution NestedNormalFlags NestedFlagHomotopies NestedThomEvaluation
  NormalChains SignedSubspaceChains SignedNormalChainComparison OriginalNormalProductComparison
  SingularChainComparison LocalRelativeHomology
open scoped Classical BigOperators

attribute [local instance 2300] NestedThomEvaluation.gradedModule

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M) {I : Type} [Preorder I]
  (N : I →o Carrier τ M) {c : ℕ} (A «D» : NestedFlagHomotopies.System τ «G» N c)
local notation "P" => TopPair.ofSubset «G»
local notation:max "δ" e:arg => coboundary τ «G» N e
local notation "diff" => difference τ «G» N A «D»

structure Compatible where
  layer : (r : ℕ) → Layer τ «G» N A «D» r
  first : ∀ k t (eq : c+0+k=t),(layer 0).obstruction k t eq=diff 0 k t eq
  face : ∀ r k t (eq : c+(r+1)+k=t),(layer (r+1)).obstruction k t eq=
    diff (r+1) k t eq-δ ((layer r).hom k t (by omega))

variable (C : Compatible τ «G» N A «D»)
local notation "evA" => SignedNormalTotals.terms τ «G» N A
local notation "evD" => SignedNormalTotals.terms τ «G» N «D»

def terms : SignedNormalTotals.Family τ «G» N := fun r k =>
  graded τ «G» N ((C.layer r).hom k (c+r+k+1) rfl)

local notation "evH" => terms τ «G» N A «D» C

theorem terms_at (r k t : ℕ) (h : c+r+k+1=t) :
    graded τ «G» N ((C.layer r).hom k t h)=evH r k := by subst t; rfl

private theorem graded_sub {r k j : ℕ} (a b : NestedNormalFlags.Array τ «G» N r k j)
    (z : Signed τ N r k) : graded τ «G» N (a-b) z=graded τ «G» N a z-graded τ «G» N b z := by
  calc
    graded τ «G» N (a-b) z = graded τ «G» N (a+(-1:ℤ) • b) z := by rw [neg_one_smul,sub_eq_add_neg]
    _ = graded τ «G» N a z+(-1:ℤ) • graded τ «G» N b z := by rw [graded_add,graded_scale]
    _ = graded τ «G» N a z-graded τ «G» N b z := by rw [neg_one_smul,sub_eq_add_neg]

private theorem graded_diff (r k t : ℕ) (eq : c+r+k=t) (q : Signed τ N r k) :
    graded τ «G» N (diff r k t eq) q=evA r k q-evD r k q := by
  change graded τ «G» N (A.value r k t eq-«D».value r k t eq) q=_
  rw [graded_sub,SignedNormalTotals.terms_at,SignedNormalTotals.terms_at]

local notation "hor" => SignedNormalTotals.horizontal τ «G» N evH
local notation "ver" => SignedNormalTotals.vertical τ «G» N evH

theorem obstruction_read (r k t : ℕ) (h : c+r+k=t) (z : Signed τ N r k) :
    graded τ «G» N ((C.layer r).obstruction k t h) z=evA r k z-evD r k z-hor r k z := by
  cases r with
  | zero =>
    rw [C.first,graded_diff]
    exact (sub_zero _).symm
  | succ r =>
    rw [C.face,graded_sub,graded_diff,graded_faces,terms_at] <;> rfl

theorem boundary (r k : ℕ) (z : Signed τ N r k) :
    gradedD P (evH r k z)=evA r k z-evD r k z-hor r k z-ver r k z := by
  cases k with
  | zero =>
    change gradedD P (graded τ «G» N ((C.layer r).hom 0 (c+r+1) rfl) z)=_
    rw [graded_target_succ,(C.layer r).at_zero _ rfl,obstruction_read]
    exact (sub_zero _).symm
  | succ k =>
    let t := c+r+k+1
    rw [←terms_at τ «G» N A «D» C r (k+1) (t+1) rfl,graded_target_succ,(C.layer r).at_succ k t rfl,
      graded_sub,obstruction_read,graded_scale,graded_source,terms_at,NestedThomEvaluation.parity_pow] <;> rfl

local notation:max "sums" e:arg => SignedNormalTotals.diagonalSum τ «G» N e
local notation "sH" => SignedNormalTotals.diagonalSum τ «G» N evH
local notation "sA" => SignedNormalTotals.diagonalSum τ «G» N evA
local notation "sD" => SignedNormalTotals.diagonalSum τ «G» N evD

theorem sum_boundary (n : ℕ) (z : diagonal τ N (n+1)) :
    gradedD P (sH (n+1) z)=sA (n+1) z-sD (n+1) z-sH n (totalD τ N n z) := by
  change gradedD P (∑ p∈Finset.antidiagonal (n+1),evH p.1 p.2 (z.val p.1 p.2))=_
  rw [map_sum]
  simp_rw [boundary]
  simp only [Finset.sum_sub_distrib]
  have eq := SignedNormalTotals.diagonal_faces τ «G» N evH n z
  change sums hor (n+1) z+sums ver (n+1) z=sH n (totalD τ N n z) at eq
  change sA (n+1) z-sD (n+1) z-sums hor (n+1) z-sums ver (n+1) z=_
  rw [←eq]
  abel

theorem sum_zero (z : diagonal τ N 0) : gradedD P (sH 0 z)=sA 0 z-sD 0 z := by
  change gradedD P (∑ p∈Finset.antidiagonal (0:ℕ),evH p.1 p.2 (z.val p.1 p.2)) =
    (∑ p∈Finset.antidiagonal (0:ℕ),evA p.1 p.2 (z.val p.1 p.2)) -
    (∑ p∈Finset.antidiagonal (0:ℕ),evD p.1 p.2 (z.val p.1 p.2))
  simp only [Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  simpa only [SignedNormalTotals.horizontal,SignedNormalTotals.vertical,LinearMap.zero_apply,sub_zero]
    using boundary τ «G» N A «D» C 0 0 (z.val 0 0)

def component (n : ℕ) : diagonal τ N n →ₗ[ℤ] (relative P).X (c+n+1) :=
  (LinearMap.proj (c+n+1)).comp (sH n)

local notation "cc" => component τ «G» N A «D» C
local notation "map₁" => SignedNormalTotals.systemMap τ «G» N A
local notation "map₂" => SignedNormalTotals.systemMap τ «G» N «D»
local notation "cmp₁" => SignedNormalTotals.component τ «G» N A
local notation "cmp₂" => SignedNormalTotals.component τ «G» N «D»

theorem component_zero (q : diagonal τ N 0) :
    (relative P).d (c+1) c (cc 0 q)=cmp₁ 0 q-cmp₂ 0 q :=
  congrArg (fun v : Graded P => v c) (sum_zero τ «G» N A «D» C q)

theorem component_succ (k : ℕ) (q : diagonal τ N (k+1)) :
    (relative P).d (c+k+2) (c+k+1) (cc (k+1) q)=cmp₁ (k+1) q-cmp₂ (k+1) q-cc k (totalD τ N k q) :=
  congrArg (fun v : Graded P => v (c+k+1)) (sum_boundary τ «G» N A «D» C k q)

private def homAt (i j : ℕ) : (total τ N).X i ⟶ (NormalCycleTruncation.complex P c).X j :=
  if h : i+1=j then by subst j; exact ModuleCat.ofHom (cc i) else 0

private theorem homAt_next (i : ℕ) : homAt τ «G» N A «D» C i (i+1)=ModuleCat.ofHom (cc i) := by
  unfold homAt
  rw [dif_pos rfl] <;> rfl

def chainHomotopy : _root_.Homotopy map₁ map₂ where
  hom := homAt τ «G» N A «D» C
  zero i j hij := by
    change ¬i+1=j at hij
    simp [homAt,hij]
  comm n := by
    cases n with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,
        zero_add,homAt_next,NormalCycleTruncation.complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      apply NormalCycleTruncation.inclusion_injective P c 0
      change NormalCycleTruncation.inclusion P c 0 (SignedNormalTotals.value τ «G» N A 0 q)=
        NormalCycleTruncation.inclusion P c 0 (NormalCycleTruncation.boundary P c 0 (cc 0 q)+
          SignedNormalTotals.value τ «G» N «D» 0 q)
      erw [map_add,NormalCycleTruncation.boundary_read P c 0 (cc 0 q),
        SignedNormalTotals.value_read τ «G» N A 0 q,SignedNormalTotals.value_read τ «G» N «D» 0 q]
      exact ((congrArg (fun z : (relative P).X c => z + cmp₂ 0 q) (component_zero τ «G» N A «D» C q)).trans
        (sub_add_cancel _ _)).symm
    | succ k =>
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,
        homAt_next,homAt_next,total_d,NormalCycleTruncation.complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change cmp₁ (k+1) q=cc k (totalD τ N k q)+(relative P).d (c+k+2) (c+k+1) (cc (k+1) q)+cmp₂ (k+1) q
      rw [component_succ]
      abel

theorem maps_homology (n : ℕ) : homologyMap map₁ n=homologyMap map₂ n :=
  (chainHomotopy τ «G» N A «D» C).homologyMap_eq n

variable (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (Group (region τ «G» (N i)) k))
  (E F : ∀ i : I,Operator (deck τ (N i).val.1 (N i).property) c (region τ «G» (N i)))
  (ae : ∀ k (v : Flag I 0),A.value 0 k (c+k) rfl v=ModuleCat.ofHom ((E (v 0)).value k))
  (df : ∀ k (v : Flag I 0),«D».value 0 k (c+k) rfl v=ModuleCat.ofHom ((F (v 0)).value k))
  (vertex : ∀ i : I,Comparison (E i) (F i))

/-- The cochain identities used in the diagonal sum come from exactly
the inductively constructed higher homotopies on the given flags. -/
def fromVertices : Compatible τ «G» N A «D» where
  layer := homotopies τ «G» N A «D» sq fr off E F ae df vertex
  first _ _ _ := rfl
  face _ _ _ _ := rfl

def homotopy_from_vertices := chainHomotopy τ «G» N A «D» (fromVertices τ «G» N A «D» sq fr off E F ae df vertex)

#print axioms chainHomotopy
#print axioms homotopy_from_vertices
end CriticalEmbedding.Coefficients.SignedNormalTotalHomotopy
