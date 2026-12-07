import CriticalEmbedding.Coefficients.SignedTopologicalHomotopy

/-! Naturality of the actual integral singular prism for squares of
homotopies on distinct domains. In particular a coface can restrict a
track chosen on an individual singular simplex. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.EquivariantSingularHomotopy

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Functor.LaxMonoidal HomologicalComplex
  SignedSingular SingularSubdivision.Realization SingularChainComparison
open scoped Simplicial Classical

section Simplicial
variable {X X' Y Y' : SSet.{0}} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

private theorem components_natural (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (square : (a ▷ Δ[1]) ≫ H'.h=H.h ≫ b) (n : ℕ) (i : Fin (n+1)) :
    a.app (Opposite.op ⦋n⦌) ≫ H'.toSimplicialObjectHomotopy.h i=
      H.toSimplicialObjectHomotopy.h i ≫ b.app (Opposite.op ⦋n+1⦌) := by
  ext x
  change ((SSet.yonedaEquiv.symm (a.app _ x) ▷ Δ[1]) ≫ H'.h).app _
      (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1=
    ((SSet.yonedaEquiv.symm x ▷ Δ[1]) ≫ H.h ≫ b).app _
      (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1
  rw [←SSet.yonedaEquiv_symm_comp,comp_whiskerRight,Category.assoc,square]

private theorem alternating_natural (H : SimplicialObject.Homotopy f g) (H' : SimplicialObject.Homotopy f' g')
    (a : X ⟶ X') (b : Y ⟶ Y')
    (face : ∀ (n : ℕ) (i : Fin (n+1)),a.app (Opposite.op ⦋n⦌) ≫ H'.h i=H.h i ≫ b.app (Opposite.op ⦋n+1⦌))
    (i j : ℕ) :
    (SSet.chainComplexMap a IntObject).f i ≫ (H'.sSetChainComplexMap IntObject).hom i j=
      (H.sSetChainComplexMap IntObject).hom i j ≫ (SSet.chainComplexMap b IntObject).f j := by
  let F := sigmaConst.obj IntObject
  change F.map (a.app _) ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom (H'.whiskerRight F) i j=
    SimplicialObject.Homotopy.ToChainHomotopy.hom (H.whiskerRight F) i j ≫ F.map (b.app _)
  by_cases rel : i+1=j
  · subst j
    simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,Preadditive.comp_neg,Preadditive.neg_comp,
      Preadditive.comp_sum,Preadditive.sum_comp,Preadditive.comp_zsmul,Preadditive.zsmul_comp]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (fun u => ((-1:ℤ)^k.val) • u)
    change F.map (a.app _) ≫ F.map (H'.h k)=F.map (H.h k) ≫ F.map (b.app _)
    rw [←F.map_comp,←F.map_comp,face i k]
  · simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero _ i j rel,comp_zero,zero_comp]

end Simplicial

variable {X X' Y Y' : TopCat.{0}} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

theorem integralHomotopy_natural (H : TopCat.Homotopy f g) (H' : TopCat.Homotopy f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (square : ∀ t x,H' (t,a x)=b (H (t,x))) (i j : ℕ) (c : SingularChain X i) :
    (integralHomotopy H').hom i j (push a i c)=push b j ((integralHomotopy H).hom i j c) := by
  have top : (a ▷ TopCat.I) ≫ H'.h=H.h ≫ b := by
    ext p
    exact square (TopCat.I.homeomorph p.2) p.1
  have sc : (TopCat.toSSet.map a ▷ Δ[1]) ≫ H'.toSSet.h=H.toSSet.h ≫ TopCat.toSSet.map b := by
    change (TopCat.toSSet.map a ▷ Δ[1]) ≫
        ((TopCat.toSSet.obj X' ◁ SSet.stdSimplex.toSSetObjI) ≫
        μ TopCat.toSSet X' TopCat.I ≫ TopCat.toSSet.map H'.h)=
      ((TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI) ≫
        μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map H.h) ≫ TopCat.toSSet.map b
    rw [←whisker_exchange_assoc,μ_natural_left_assoc,←TopCat.toSSet.map_comp,top,TopCat.toSSet.map_comp]
    simp only [Category.assoc]
  have native := alternating_natural H.toSSet.toSimplicialObjectHomotopy H'.toSSet.toSimplicialObjectHomotopy
    (TopCat.toSSet.map a) (TopCat.toSSet.map b) (components_natural H.toSSet H'.toSSet _ _ sc) i j
  have eval := congrArg (fun F : (Native X).X i ⟶ (Native Y').X j => F (pack X i c)) native
  change (H'.toSSet.chainComplexMap IntObject).hom i j
      ((SSet.chainComplexMap (TopCat.toSSet.map a) IntObject).f i (pack X i c))=
    (SSet.chainComplexMap (TopCat.toSSet.map b) IntObject).f j
      ((H.toSSet.chainComplexMap IntObject).hom i j (pack X i c)) at eval
  rw [pack_push] at eval
  rw [integralHomotopy_apply,integralHomotopy_apply,eval,unpack_push]

#print axioms integralHomotopy_natural

end CriticalEmbedding.Coefficients.EquivariantSingularHomotopy
