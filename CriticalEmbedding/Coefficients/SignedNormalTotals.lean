import CriticalEmbedding.Coefficients.NestedThomEvaluation
import CriticalEmbedding.Coefficients.NestedFlagTransport

/-! Total evaluation for a compatible normal flag system. In particular
this applies both to an original elected geometric filtration and to its
pullback along a simultaneously refined family of actual rectangles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.SignedNormalTotals

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open NestedCarrierResolution NestedNormalFlags NestedFlagHomotopies NestedThomEvaluation
  NormalChains SignedSubspaceChains SignedNormalChainComparison OriginalNormalProductComparison
  SingularChainComparison LocalRelativeHomology
open scoped Classical BigOperators

attribute [local instance 2300] NestedThomEvaluation.gradedModule

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M) {I : Type} [Preorder I]
  (N : I →o Carrier τ M) {c : ℕ}
local notation "P" => TopPair.ofSubset «G»

abbrev Family := (r k : ℕ) → Signed τ N r k →ₗ[ℤ] Graded P
variable (F : Family τ «G» N)

def horizontal : (r k : ℕ) → Signed τ N r k →ₗ[ℤ] Graded P
  | 0,_ => 0
  | r+1,k => (F r k).comp (horizontalD τ N r k)

def vertical (r : ℕ) : (k : ℕ) → Signed τ N r k →ₗ[ℤ] Graded P
  | 0 => 0
  | k+1 => ((-1:ℤ)^r) • ((F r k).comp (verticalD τ N r k))

def diagonalSum (n : ℕ) : diagonal τ N n →ₗ[ℤ] Graded P where
  toFun z := ∑ p∈Finset.antidiagonal n,F p.1 p.2 (z.val p.1 p.2)
  map_add' z w := by
    change (∑ p∈Finset.antidiagonal n,F p.1 p.2 (z.val p.1 p.2+w.val p.1 p.2))=_
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' t z := by
    change (∑ p∈Finset.antidiagonal n,F p.1 p.2 (t • z.val p.1 p.2))=_
    simp only [Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro p _
    exact (F p.1 p.2).map_smul t (z.val p.1 p.2)

theorem diagonal_faces (n : ℕ) (z : diagonal τ N (n+1)) :
    diagonalSum τ «G» N (horizontal τ «G» N F) (n+1) z+diagonalSum τ «G» N (vertical τ «G» N F) (n+1) z=
      diagonalSum τ «G» N F n (totalD τ N n z) := by
  change (∑ p∈Finset.antidiagonal (n+1),horizontal τ «G» N F p.1 p.2 (z.val p.1 p.2))+
    (∑ p∈Finset.antidiagonal (n+1),vertical τ «G» N F p.1 p.2 (z.val p.1 p.2))=_
  rw [Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => horizontal τ «G» N F p.1 p.2 (z.val p.1 p.2)),
    Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => vertical τ «G» N F p.1 p.2 (z.val p.1 p.2))]
  simp only [horizontal,vertical,LinearMap.zero_apply,zero_add,LinearMap.comp_apply,LinearMap.smul_apply]
  rw [←Finset.sum_add_distrib]
  change (∑ p∈Finset.antidiagonal n,_)=∑ p∈Finset.antidiagonal n,_
  apply Finset.sum_congr rfl
  intro p _
  change F p.1 p.2 (horizontalD τ N p.1 p.2 (z.val (p.1+1) p.2))+
    ((-1:ℤ)^p.1) • F p.1 p.2 (verticalD τ N p.1 p.2 (z.val p.1 (p.2+1)))=
    F p.1 p.2 (horizontalD τ N p.1 p.2 (z.val (p.1+1) p.2)+
      ((-1:ℤ)^p.1) • verticalD τ N p.1 p.2 (z.val p.1 (p.2+1)))
  rw [map_add,map_zsmul]

variable (A : NestedFlagHomotopies.System τ «G» N c)

def terms : Family τ «G» N := fun r k => graded τ «G» N (A.value r k (c+r+k) rfl)

local notation "ev" => terms τ «G» N A

theorem terms_at (r k t : ℕ) (h : c+r+k=t) : graded τ «G» N (A.value r k t h)=ev r k := by
  subst t
  rfl

local notation "hor" => horizontal τ «G» N ev
local notation "ver" => vertical τ «G» N ev

theorem terms_boundary (r k : ℕ) (q : Signed τ N r k) :
    gradedD P (ev r k q)=hor r k q+ver r k q := by
  cases r with
  | zero =>
    cases k with
    | zero =>
      change gradedD P (put P c (evaluate τ «G» N (A.value 0 0 c rfl) q))=0+0
      refine Eq.trans ?_ (zero_add (0 : Graded P)).symm
      apply gradedD_put_cycle
      rw [evaluate_target,A.vertex_zero,evaluate_zero]
    | succ k =>
      change gradedD P (graded τ «G» N (A.value 0 (k+1) (c+k+1) rfl) q)=
        0+((-1:ℤ)^0) • ev 0 k (verticalD τ N 0 k q)
      rw [graded_target_succ,A.vertex_succ,graded_source,zero_add,pow_zero,one_smul] <;> rfl
  | succ r =>
    cases k with
    | zero =>
      let t := c+r
      have co := A.next_zero r t rfl
      rw [←terms_at τ «G» N A (r+1) 0 (t+1) (by dsimp [t]; omega),graded_target_succ,co,graded_faces]
      change _=ev r 0 (horizontalD τ N r 0 q)+0
      rw [terms_at,add_zero]
    | succ k =>
      let t := c+(r+1)+k
      have co := A.next_succ r k t rfl
      rw [←terms_at τ «G» N A (r+1) (k+1) (t+1) rfl,graded_target_succ,co,graded_add,graded_scale,
        graded_faces,graded_source,terms_at,terms_at,NestedThomEvaluation.parity_pow] <;> rfl

local notation "sumA" => diagonalSum τ «G» N ev

theorem total_boundary (n : ℕ) (z : diagonal τ N (n+1)) :
    gradedD P (sumA (n+1) z)=sumA n (totalD τ N n z) := by
  change gradedD P (∑ p∈Finset.antidiagonal (n+1),ev p.1 p.2 (z.val p.1 p.2))=_
  rw [map_sum]
  simp_rw [terms_boundary]
  rw [Finset.sum_add_distrib]
  exact diagonal_faces τ «G» N ev n z

theorem total_zero (z : diagonal τ N 0) : gradedD P (sumA 0 z)=0 := by
  change gradedD P (∑ p∈Finset.antidiagonal (0 : ℕ),ev p.1 p.2 (z.val p.1 p.2)) = 0
  rw [Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  exact (terms_boundary τ «G» N A 0 0 (z.val 0 0)).trans (zero_add 0)

def component (n : ℕ) : diagonal τ N n →ₗ[ℤ] (relative P).X (c+n) :=
  (LinearMap.proj (c+n)).comp (sumA n)

local notation "cmp" => component τ «G» N A

theorem component_zero (z : diagonal τ N 0) : (relative P).d c (c-1) (cmp 0 z)=0 := by
  cases c with
  | zero => rw [(relative P).shape 0 0 (by decide)]; rfl
  | succ c => exact congrArg (fun v : Graded P => v c) (total_zero τ «G» N A z)

attribute [local instance 2300] Submodule.module in
def value : (k : ℕ) → (total τ N).X k ⟶ NormalCycleTruncation.space P c k
  | 0 => ModuleCat.ofHom ((cmp 0).codRestrict (Cut P c).g.hom.ker (component_zero τ «G» N A))
  | k+1 => ModuleCat.ofHom (cmp (k+1))

theorem value_read (n : ℕ) (z : diagonal τ N n) :
    NormalCycleTruncation.inclusion P c n (value τ «G» N A n z)=cmp n z := by cases n <;> rfl

def systemMap : total τ N ⟶ NormalCycleTruncation.complex P c :=
  ChainComplex.ofHom (value τ «G» N A) (fun n => by
    rw [total_d,NormalCycleTruncation.complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply NormalCycleTruncation.inclusion_injective P c n
    change NormalCycleTruncation.inclusion P c n
      (NormalCycleTruncation.boundary P c n (value τ «G» N A (n+1) z))=
      NormalCycleTruncation.inclusion P c n (value τ «G» N A n (totalD τ N n z))
    rw [NormalCycleTruncation.boundary_read,value_read]
    exact congrArg (fun v : Graded P => v (c+n)) (total_boundary τ «G» N A n z))

variable (square : ∀ x,τ (τ x)=x) (free : ∀ x,τ x≠x)
  (entries : ∀ i,Operator (deck τ (N i).val.1 (N i).property) c (region τ «G» (N i)))
  (edges : ∀ i j (ij : i≤j),Comparison (upperEdge τ «G» N entries ij) (lowerEdge τ «G» N entries ij))
  (off : ∀ i k,c<k → IsZero (Group (region τ «G» (N i)) k))

/-- Evaluating an elected system uses precisely the earlier original total
map, including the cycles in degree zero and the original rectangle inclusions. -/
theorem elected_map : systemMap τ «G» N (NestedFlagTransport.elected τ «G» N square free entries edges off)=
    NestedThomEvaluation.chainMap τ «G» N square free entries edges off := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply NormalCycleTruncation.inclusion_injective P c n
  change NormalCycleTruncation.inclusion P c n (value τ «G» N _ n z)=
    NormalCycleTruncation.inclusion P c n (NestedThomEvaluation.value τ «G» N square free entries edges off n z)
  rw [value_read,NestedThomEvaluation.value_read]
  rfl

#print axioms total_boundary
#print axioms systemMap
#print axioms elected_map
#print axioms diagonal_faces
#print axioms terms_at
#print axioms terms_boundary
#print axioms total_zero
#print axioms component_zero
#print axioms value_read

end CriticalEmbedding.Coefficients.SignedNormalTotals
