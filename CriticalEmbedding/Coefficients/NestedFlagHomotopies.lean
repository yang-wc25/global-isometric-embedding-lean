import CriticalEmbedding.Coefficients.NestedNormalFlagFiltration

/-! A comparison on nested rectangles with both endpoint systems fixed.
At the next flag, subtract the alternating sum of all previously chosen
comparisons from the difference of the two original endpoint chains.
The resulting relative cycle is filled in the last actual rectangle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedFlagHomotopies

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
open NestedNormalFlags HigherNormalChainFillings NormalChains SignedNormalChainComparison
  SignedSubspaceChains SignedSingular SingularChainComparison
open scoped BigOperators Classical

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M)
  {I : Type*} [Preorder I] (N : I →o Carrier τ M) (c : ℕ)

local notation:max "Arr" r:arg k:arg j:arg => NestedNormalFlags.Array τ «G» N r k j
local notation:max "dₜ" j:arg A:arg => targetBoundary τ «G» N j A
local notation:max "dₛ" j:arg A:arg => sourceBoundary τ «G» N j A
local notation:max "δ" A:arg => coboundary τ «G» N A

private theorem target_sub {r k j : ℕ} (t : ℕ) (a b : Arr r k j) :
    dₜ t (a-b)=dₜ t a-dₜ t b := by
  funext v
  exact Preadditive.sub_comp _ _ _

private theorem source_sub {r k j : ℕ} (t : ℕ) (a b : Arr r k j) :
    dₛ t (a-b)=dₛ t a-dₛ t b := by
  funext v
  exact Preadditive.comp_sub _ _ _

private theorem delta_sub {r k j : ℕ} (a b : Arr r k j) :
    δ (a-b)=δ a-δ b := by
  calc
    δ (a-b)=δ (a+(-1:ℤ) • b) := by rw [neg_one_smul,sub_eq_add_neg]
    _=δ a+(-1:ℤ) • δ b := by rw [coboundary_add,coboundary_scale]
    _=δ a-δ b := by rw [neg_one_smul,sub_eq_add_neg]

private theorem delta_square {r k j : ℕ} (a : Arr r k j) : δ (δ a)=0 :=
  funext (coboundary_squared τ «G» N a)

private def transport {r k j t : ℕ} (eq : j=t) (A : Arr r k j) : Arr r k t := eq ▸ A

/-- A fixed flag operator in every dimension. A requested output degree
is included explicitly so associativity casts never change the
chosen chain or the rectangle supporting it. -/
structure System where
  value : (r k t : ℕ) → c+r+k=t → Arr r k t
  vertex_zero : dₜ (c-1) (value 0 0 c rfl)=0
  vertex_succ : ∀ k, dₜ (c+k) (value 0 (k+1) (c+k+1) rfl)=dₛ (k+1) (value 0 k (c+k) rfl)
  next_zero : ∀ r t (h : c+r=t),
    dₜ t (value (r+1) 0 (t+1) (by omega))=δ (value r 0 t (by omega))
  next_succ : ∀ r k t (h : c+(r+1)+k=t),
    dₜ t (value (r+1) (k+1) (t+1) (by omega))=
      δ (value r (k+1) t (by omega))+parity (r+1) • dₛ (k+1) (value (r+1) k t h)

variable {c} (A «D» : System τ «G» N c)

def difference (r k t : ℕ) (h : c+r+k=t) : Arr r k t := A.value r k t h-«D».value r k t h
local notation "diff" => difference τ «G» N A «D»

private theorem difference_zero (r t : ℕ) (h : c+r=t) :
    dₜ t (diff (r+1) 0 (t+1) (by omega))=δ (diff r 0 t (by omega)) := by
  simp only [difference,target_sub,A.next_zero r t h,«D».next_zero r t h,delta_sub]

private theorem difference_succ (r k t : ℕ) (h : c+(r+1)+k=t) :
    dₜ t (diff (r+1) (k+1) (t+1) (by omega))=
      δ (diff r (k+1) t (by omega))+parity (r+1) • dₛ (k+1) (diff (r+1) k t h) := by
  simp only [difference,target_sub,A.next_succ r k t h,«D».next_succ r k t h,
    delta_sub,source_sub,smul_sub]
  abel

/-- The boundary in the flag direction of the discrepancy already
realized at a stage equals that of the two endpoint operators. -/
structure Layer (r : ℕ) where
  obstruction : (k t : ℕ) → c+r+k=t → Arr r k t
  hom : (k t : ℕ) → c+r+k+1=t → Arr r k t
  faces : ∀ k t (h : c+r+k=t),δ (obstruction k t h)=δ (diff r k t h)
  at_zero : ∀ t (h : c+r=t),dₜ t (hom 0 (t+1) (by omega))=obstruction 0 t (by omega)
  at_succ : ∀ k t (h : c+r+k+1=t),dₜ t (hom (k+1) (t+1) (by omega))=
    obstruction (k+1) t (by omega)-parity r • dₛ (k+1) (hom k t h)

variable {r : ℕ} (H : Layer τ «G» N A «D» r)

/-- In the largest target carrier all facets have already been
restricted at their first vertex and included at their last vertex. -/
def discrepancy (k t : ℕ) (eq : c+(r+1)+k=t) : Arr (r+1) k t :=
  diff (r+1) k t eq-δ (H.hom k t (by omega))

local notation "gap" => discrepancy τ «G» N A «D» H

theorem discrepancy_faces (k t : ℕ) (eq : c+(r+1)+k=t) :
    δ (gap k t eq)=δ (diff (r+1) k t eq) := by
  rw [discrepancy,delta_sub,delta_square,sub_zero]

theorem discrepancy_zero (t : ℕ) (eq : c+r=t) :
    dₜ t (gap 0 (t+1) (by omega))=0 := by
  rw [discrepancy,target_sub,difference_zero τ «G» N A «D» r t eq,
    target_coboundary,H.at_zero t eq,H.faces,sub_self]

theorem discrepancy_succ (k t : ℕ) (eq : c+(r+1)+k=t) :
    dₜ t (gap (k+1) (t+1) (by omega))=parity (r+1) • dₛ (k+1) (gap k t eq) := by
  simp only [discrepancy,target_sub,difference_succ τ «G» N A «D» r k t eq,target_coboundary,
    H.at_succ k t (by omega),delta_sub,coboundary_scale,H.faces,source_sub,source_coboundary,parity,neg_smul,smul_sub]
  abel

local notation "d₀" => c+(r+1)
private def closedAt (v : Flag I (r+1)) :
    ClosedFamily (deck τ (N (v 0)).val.1 (N (v 0)).property)
      (region τ «G» (N (v (Fin.last (r+1))))) d₀ (parity (r+1)) where
  value k := (gap k (d₀+k) rfl v).hom
  at_zero x := by
    have eq := congrArg (fun z : Arr (r+1) 0 (c+r) => z v x) (discrepancy_zero τ «G» N A «D» H (c+r) rfl)
    exact eq
  at_succ k x := by
    have eq := congrArg (fun z : Arr (r+1) (k+1) (d₀+k) => z v x)
      (discrepancy_succ τ «G» N A «D» H k (d₀+k) rfl)
    change _=parity (r+1) • gap k (d₀+k) rfl v ((source τ (N (v 0))).d (k+1) k x) at eq
    simp only [source,SignedChainComplex.complex_d] at eq
    exact eq

variable (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (off : ∀ i j,c<j → IsZero (Group (region τ «G» (N i)) j))

private def filling (v : Flag I (r+1)) : Filling (closedAt τ «G» N A «D» H v) := by
  let j := N (v 0)
  have round : deck τ j.val.1 j.property ≫ deck τ j.val.1 j.property=𝟙 _ :=
    TopCat.ext fun z => Subtype.ext (sq z.val)
  have free (z : j.val.1) : deck τ j.val.1 j.property z≠z :=
    fun eq => fr z.val (congrArg Subtype.val eq)
  exact HigherNormalChainFillings.fill _ round free (fun k => off (v (Fin.last (r+1))) (c+(r+1)+k) (by omega))

local notation "fill" => filling τ «G» N A «D» H sq fr off

/-- The next layer fills exactly the computed discrepancy, without
altering either endpoint or the comparison on any proper face. -/
def advance : Layer τ «G» N A «D» (r+1) where
  obstruction := gap
  hom k t eq := transport τ «G» N eq (fun v => ModuleCat.ofHom ((fill v).term k))
  faces := discrepancy_faces τ «G» N A «D» H
  at_zero := by
    intro t eq
    subst t
    funext v
    apply ModuleCat.hom_ext
    exact LinearMap.ext ((fill v).at_zero)
  at_succ := by
    intro k t eq
    subst t
    funext v
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := (fill v).at_succ k x
    change _=gap (k+1) _ _ v x-parity (r+1) • (fill v).term k ((source τ (N (v 0))).d (k+1) k x)
    simp only [source,SignedChainComplex.complex_d]
    exact h

section Start

variable (L R : ∀ i,Operator (deck τ (N i).val.1 (N i).property) c (region τ «G» (N i)))
  (left : ∀ k (v : Flag I 0),A.value 0 k (c+k) rfl v=ModuleCat.ofHom ((L (v 0)).value k))
  (right : ∀ k (v : Flag I 0),«D».value 0 k (c+k) rfl v=ModuleCat.ofHom ((R (v 0)).value k))
  (vertex : ∀ i,Comparison (L i) (R i))

/-- At flag dimension zero use the specified geometric comparison of
the actual two local operators. This includes its full simplex prism. -/
def first : Layer τ «G» N A «D» 0 where
  obstruction := diff 0
  hom k t eq := transport τ «G» N eq (fun v => ModuleCat.ofHom ((vertex (v 0)).hom k))
  faces _ _ _ := rfl
  at_zero := by
    intro t eq
    subst t
    funext v
    have hl := left 0 v
    have hr := right 0 v
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hdiff : (diff 0 0 (c + 0) rfl v) x = (L (v 0)).value 0 x - (R (v 0)).value 0 x := by
      change (A.value 0 0 (c + 0) rfl v - «D».value 0 0 (c + 0) rfl v) x = _
      rw [hl, hr]
      rfl
    exact ((vertex (v 0)).at_zero x).trans hdiff.symm
  at_succ := by
    intro k t eq
    subst t
    funext v
    have hl := left (k + 1) v
    have hr := right (k + 1) v
    have hdiff : diff 0 (k + 1) (c + (k + 1)) rfl v =
        ModuleCat.ofHom ((L (v 0)).value (k + 1)) - ModuleCat.ofHom ((R (v 0)).value (k + 1)) := by
      change A.value 0 (k + 1) (c + (k + 1)) rfl v - «D».value 0 (k + 1) (c + (k + 1)) rfl v = _
      rw [hl, hr]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h1 : (diff 0 (k + 1) (c + (k + 1)) rfl v -
        parity 0 • dₛ (k + 1) (fun v => ModuleCat.ofHom ((vertex (v 0)).hom k)) v) x =
        ((L (v 0)).value (k + 1) x - (R (v 0)).value (k + 1) x) -
          (vertex (v 0)).hom k ((source τ (N (v 0))).d (k + 1) k x) := by
      rw [hdiff, show parity 0 = (1 : ℤ) from rfl, one_smul]
      rfl
    change _ = (diff 0 (k + 1) (c + (k + 1)) rfl v -
        parity 0 • dₛ (k + 1) (fun v => ModuleCat.ofHom ((vertex (v 0)).hom k)) v) x
    rw [h1]
    simp only [source, SignedChainComplex.complex_d]
    exact (vertex (v 0)).at_succ k x

def homotopies : (r : ℕ) → Layer τ «G» N A «D» r
  | 0 => first τ «G» N A «D» L R left right vertex
  | r+1 => advance τ «G» N A «D» (homotopies r) sq fr off

/-- The discrepancy at every successor uses the comparison at the
preceding dimension, including its first and last transported faces. -/
theorem face_formula (r k t : ℕ) (eq : c+(r+1)+k=t) :
    (homotopies τ «G» N A «D» sq fr off L R left right vertex (r+1)).obstruction k t eq=
      diff (r+1) k t eq-δ ((homotopies τ «G» N A «D» sq fr off L R left right vertex r).hom k t (by omega)) := rfl

end Start

#print axioms discrepancy_faces
#print axioms discrepancy_zero
#print axioms discrepancy_succ
#print axioms advance
#print axioms first
#print axioms homotopies
#print axioms face_formula
end CriticalEmbedding.Coefficients.NestedFlagHomotopies
