import CriticalEmbedding.Coefficients.MarkedRectangleRestrictions
import CriticalEmbedding.Coefficients.NormalThomCoverCone

/-! Transport of the local signed product comparison by actual
homeomorphisms of its cover domains and actual isomorphisms of
parameter pairs. Its homotopy remains inside the last realized room. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RealizedProductComparison

open CategoryTheory Function SignedSingular SignedNormalChainComparison NormalThomCoverCone
  OriginalNormalProductComparison SingularChainComparison NormalChains
open scoped Classical

variable {X Y X' Y' : TopCat.{0}} {τ : X ⟶ X} {υ : Y ⟶ Y}
  {τ' : X' ⟶ X'} {υ' : Y' ⟶ Y'} {c : ℕ} {P Q R T : TopPair.{0}}

private theorem ext_values {A B : Operator τ c P} (eq : ∀ k,A.value k=B.value k) : A=B := by
  cases A with
  | mk av az ab =>
    cases B with
    | mk bv bz bb =>
      have e : av=bv := funext eq
      subst bv
      rfl

def pullComparison (f : X ⟶ Y) (e : τ ≫ f=f ≫ υ) {A «D» : Operator υ c P} (K : Comparison A «D») :
    Comparison (pull f e A) (pull f e «D») where
  hom k := (K.hom k).comp (SignedSingular.map τ υ f e k)
  at_zero x := K.at_zero (SignedSingular.map τ υ f e 0 x)
  at_succ k x := by
    let y := SignedSingular.map τ υ f e (k+1) x
    change (relative P).d (c+k+2) (c+k+1) (K.hom (k+1) y) =
      A.value (k+1) y - «D».value (k+1) y -
        K.hom k (SignedSingular.map τ υ f e k (SignedSingular.boundary τ k x))
    rw [SignedSingular.map_boundary]
    exact K.at_succ k y

theorem post_square (j : P ⟶ Q) (s : P ⟶ R) (l : Q ⟶ T) (f : R ⟶ T) (sq : j ≫ l=s ≫ f)
    (A : Operator τ c P) : move l (move j A)=move f (move s A) := by
  apply ext_values
  intro k
  apply LinearMap.ext
  intro x
  have eq := congrArg (fun m : P ⟶ T => (relativeMap m).f (c+k) (A.value k x)) sq
  simp only [relativeMap_comp,HomologicalComplex.comp_f] at eq
  exact eq

theorem pre_square (j : X' ⟶ Y') (s : X ⟶ X') (l : Y ⟶ Y') (f : X ⟶ Y)
    (ej : τ' ≫ j=j ≫ υ') (es : τ ≫ s=s ≫ τ') (el : υ ≫ l=l ≫ υ') (ef : τ ≫ f=f ≫ υ)
    (sq : s ≫ j=f ≫ l) (B : Operator υ' c P) :
    pull s es (pull j ej B)=pull f ef (pull l el B) := by
  apply ext_values
  intro k
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := projection_surjective τ k x
  change B.value k (projection υ' k (push j k (push s k a)))=B.value k (projection υ' k (push l k (push f k a)))
  rw [push_comp,push_comp,sq]

section Realize

variable (js : X' ⟶ Y') (sh : X ⟶ X') (lh : Y ⟶ Y') (f₁ : X ⟶ Y)
  (ej : τ' ≫ js=js ≫ υ') (es : τ ≫ sh=sh ≫ τ') (el : υ ≫ lh=lh ≫ υ') (ef : τ ≫ f₁=f₁ ≫ υ)
  (sourceSquare : sh ≫ js=f₁ ≫ lh)
  (j : P ⟶ Q) (s : P ⟶ R) (l : Q ⟶ T) (f₂ : R ⟶ T) (targetSquare : j ≫ l=s ≫ f₂)
  {A : Operator τ' c P} {«D» : Operator υ' c Q}

def onRoom (K : Comparison (move j A) (pull js ej «D»)) :
    Comparison (move f₂ (move s (pull sh es A))) (pull f₁ ef (move l (pull lh el «D»))) := by
  have moved := pushComparison l (pullComparison sh es K)
  have left : move l (pull sh es (move j A))=move f₂ (move s (pull sh es A)) :=
    post_square j s l f₂ targetSquare (pull sh es A)
  have right : move l (pull sh es (pull js ej «D»))=pull f₁ ef (move l (pull lh el «D»)) :=
    congrArg (move l) (pre_square js sh lh f₁ ej es el ef sourceSquare «D»)
  rw [← left,← right]
  exact moved

/-- Keep the indicated independently defined vertex operators and
the realized comparison on them together. -/
structure Products (φ : X ⟶ Y) (e : τ ≫ φ=φ ≫ υ) (f : R ⟶ T) (c : ℕ) where
  small : Operator τ c R
  large : Operator υ c T
  commutes : Comparison (move f small) (pull φ e large)

def products (K : Comparison (move j A) (pull js ej «D»)) : Products f₁ ef f₂ c :=
  ⟨move s (pull sh es A),move l (pull lh el «D»),
    onRoom js sh lh f₁ ej es el ef sourceSquare j s l f₂ targetSquare K⟩

end Realize
#print axioms onRoom
#print axioms products
end CriticalEmbedding.Coefficients.RealizedProductComparison
