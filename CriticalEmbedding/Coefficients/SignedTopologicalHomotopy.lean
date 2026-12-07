import CriticalEmbedding.Coefficients.SignedChainComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Topological homotopies on the actual signed singular complex

The original topological homotopy first induces the library simplicial
homotopy. Its individual prism maps commute with every symmetry which
commutes with that topological homotopy. This equality is retained by
the integer free-object functor, the alternating prism sum, and the
natural singular-coordinate isomorphism. Consequently the same prism
descends to the signed quotient. No exactness property of coinvariants
and no homology-invariance assumption for that quotient is required.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.EquivariantSingularHomotopy

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Functor.LaxMonoidal HomologicalComplex
  SignedSingular SingularSubdivision.Realization SingularChainComparison
open scoped Simplicial Classical

section Simplicial

variable {X Y : SSet.{0}} {f g : X ⟶ Y}

/-- Each original prism simplex commutes with the specified symmetries.
This is proved before taking any free abelian group or quotient. -/
theorem simplicial_components (H : SSet.Homotopy f g) (τ : X ⟶ X) (υ : Y ⟶ Y)
    (h : (τ ▷ Δ[1]) ≫ H.h=H.h ≫ υ) (n : ℕ) (i : Fin (n+1)) :
    τ.app (Opposite.op ⦋n⦌) ≫ H.toSimplicialObjectHomotopy.h i=
      H.toSimplicialObjectHomotopy.h i ≫ υ.app (Opposite.op ⦋n+1⦌) := by
  ext x
  change ((SSet.yonedaEquiv.symm (τ.app _ x) ▷ Δ[1]) ≫ H.h).app _
      (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1=
    ((SSet.yonedaEquiv.symm x ▷ Δ[1]) ≫ H.h ≫ υ).app _
      (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1
  rw [← SSet.yonedaEquiv_symm_comp,comp_whiskerRight,Category.assoc,h]

/-- The same commuting equation for the actual alternating chain
homotopy, including its zero components in nonadjacent degrees. -/
theorem chains_equivariant (H : SimplicialObject.Homotopy f g)
    (τ : X ⟶ X) (υ : Y ⟶ Y)
    (h : ∀ (n : ℕ) (i : Fin (n+1)),
      τ.app (Opposite.op ⦋n⦌) ≫ H.h i=H.h i ≫ υ.app (Opposite.op ⦋n+1⦌))
    (i j : ℕ) :
    (SSet.chainComplexMap τ IntObject).f i ≫ (H.sSetChainComplexMap IntObject).hom i j=
      (H.sSetChainComplexMap IntObject).hom i j ≫ (SSet.chainComplexMap υ IntObject).f j := by
  let F := sigmaConst.obj IntObject
  change F.map (τ.app _) ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom (H.whiskerRight F) i j=
    SimplicialObject.Homotopy.ToChainHomotopy.hom (H.whiskerRight F) i j ≫ F.map (υ.app _)
  by_cases hij : i+1=j
  · subst j
    simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp only [Preadditive.comp_neg,Preadditive.neg_comp,Preadditive.comp_sum,
      Preadditive.sum_comp,Preadditive.comp_zsmul,Preadditive.zsmul_comp]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    apply congrArg (fun a => ((-1:ℤ)^k.val) • a)
    change F.map (τ.app _) ≫ F.map (H.h k)=F.map (H.h k) ≫ F.map (υ.app _)
    rw [← F.map_comp,← F.map_comp,h i k]
  · simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero
      (H.whiskerRight F) i j hij,comp_zero,zero_comp]

end Simplicial

section Topological

variable {X Y : TopCat.{0}} {f g : X ⟶ Y}

/-- Pointwise equivariance of the actual topological homotopy is
exactly the equivariance of its categorical cylinder map. -/
theorem cylinder_equivariant (H : TopCat.Homotopy f g) (τ : X ⟶ X) (υ : Y ⟶ Y)
    (h : ∀ (t : unitInterval) (x : X),H (t,τ x)=υ (H (t,x))) :
    (τ ▷ TopCat.I) ≫ H.h=H.h ≫ υ := by
  ext p
  exact h (TopCat.I.homeomorph p.2) p.1

/-- Preservation of products transports this equality to the exact
singular simplicial homotopy used by the library. -/
theorem singular_cylinder_equivariant (H : TopCat.Homotopy f g)
    (τ : X ⟶ X) (υ : Y ⟶ Y)
    (h : ∀ (t : unitInterval) (x : X),H (t,τ x)=υ (H (t,x))) :
    (TopCat.toSSet.map τ ▷ Δ[1]) ≫ H.toSSet.h=H.toSSet.h ≫ TopCat.toSSet.map υ := by
  change (TopCat.toSSet.map τ ▷ Δ[1]) ≫
      ((TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI) ≫
        μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map H.h)=
    ((TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI) ≫
        μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map H.h) ≫ TopCat.toSSet.map υ
  rw [← whisker_exchange_assoc,μ_natural_left_assoc,← TopCat.toSSet.map_comp,
    cylinder_equivariant H τ υ h,TopCat.toSSet.map_comp]
  simp only [Category.assoc]

theorem native_equivariant (H : TopCat.Homotopy f g) (τ : X ⟶ X) (υ : Y ⟶ Y)
    (h : ∀ (t : unitInterval) (x : X),H (t,τ x)=υ (H (t,x))) (i j : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map τ) IntObject).f i ≫
        (H.toSSet.chainComplexMap IntObject).hom i j=
      (H.toSSet.chainComplexMap IntObject).hom i j ≫
        (SSet.chainComplexMap (TopCat.toSSet.map υ) IntObject).f j :=
  chains_equivariant H.toSSet.toSimplicialObjectHomotopy
    (TopCat.toSSet.map τ) (TopCat.toSSet.map υ)
    (simplicial_components H.toSSet (TopCat.toSSet.map τ) (TopCat.toSSet.map υ)
      (singular_cylinder_equivariant H τ υ h)) i j

theorem native_conjugate (f : X ⟶ Y) :
    ((chainIso X).hom ≫ SSet.chainComplexMap (TopCat.toSSet.map f) IntObject) ≫
        (chainIso Y).inv=SingularChainComparison.mapComplex f := by
  rw [← chainIso_natural,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- The original prism on actual finitely supported singular chains. -/
def integralHomotopy (H : TopCat.Homotopy f g) :
    _root_.Homotopy (SingularChainComparison.mapComplex f) (SingularChainComparison.mapComplex g) where
  hom := (((H.toSSet.chainComplexMap IntObject).compLeft (chainIso X).hom).compRight
    (chainIso Y).inv).hom
  zero i j hij := (((H.toSSet.chainComplexMap IntObject).compLeft (chainIso X).hom).compRight
    (chainIso Y).inv).zero i j hij
  comm n := by
    have hc := (((H.toSSet.chainComplexMap IntObject).compLeft (chainIso X).hom).compRight
      (chainIso Y).inv).comm n
    have hf' := congrArg (fun F : SingularChainComparison.complex X ⟶
      SingularChainComparison.complex Y => F.f n) (native_conjugate f)
    have hg' := congrArg (fun F : SingularChainComparison.complex X ⟶
      SingularChainComparison.complex Y => F.f n) (native_conjugate g)
    rw [hf',hg'] at hc
    exact hc

theorem integralHomotopy_apply (H : TopCat.Homotopy f g) (i j : ℕ) (c : SingularChain X i) :
    (integralHomotopy H).hom i j c=
      unpack Y j ((H.toSSet.chainComplexMap IntObject).hom i j (pack X i c)) := rfl

theorem pack_unpack_apply (X : TopCat.{0}) (i : ℕ) (z : (Native X).X i) :
    pack X i (unpack X i z)=z :=
  congrArg (fun F : (Native X).X i ⟶ (Native X).X i => F z) (pack_unpack X i)

theorem unpack_push (f : X ⟶ Y) (i : ℕ) (z : (Native X).X i) :
    unpack Y i ((SSet.chainComplexMap (TopCat.toSSet.map f) IntObject).f i z)=
      push f i (unpack X i z) := by
  calc
    unpack Y i ((SSet.chainComplexMap (TopCat.toSSet.map f) IntObject).f i z)=
        unpack Y i ((SSet.chainComplexMap (TopCat.toSSet.map f) IntObject).f i
          (pack X i (unpack X i z))) := by rw [pack_unpack_apply]
    _ = push f i (unpack X i z) := by rw [pack_push,unpack_pack]

/-- No new equivariance hypothesis is imposed on the algebraic prism:
it follows from the original topological equivariance. -/
theorem integral_equivariant (H : TopCat.Homotopy f g) (τ : X ⟶ X) (υ : Y ⟶ Y)
    (h : ∀ (t : unitInterval) (x : X),H (t,τ x)=υ (H (t,x)))
    (i j : ℕ) (c : SingularChain X i) :
    (integralHomotopy H).hom i j (push τ i c)=push υ j ((integralHomotopy H).hom i j c) := by
  have hc := congrArg (fun F : (Native X).X i ⟶ (Native Y).X j => F (pack X i c))
    (native_equivariant H τ υ h i j)
  change (H.toSSet.chainComplexMap IntObject).hom i j
      ((SSet.chainComplexMap (TopCat.toSSet.map τ) IntObject).f i (pack X i c))=
    (SSet.chainComplexMap (TopCat.toSSet.map υ) IntObject).f j
      ((H.toSSet.chainComplexMap IntObject).hom i j (pack X i c)) at hc
  rw [pack_push] at hc
  rw [integralHomotopy_apply,integralHomotopy_apply]
  rw [hc,unpack_push]

/-- The actual signed chain homotopy produced by the topological one. -/
def signedHomotopy (H : TopCat.Homotopy f g) (τ : X ⟶ X) (υ : Y ⟶ Y)
    (hf : τ ≫ f=f ≫ υ) (hg : τ ≫ g=g ≫ υ)
    (h : ∀ (t : unitInterval) (x : X),H (t,τ x)=υ (H (t,x))) :
    _root_.Homotopy (SignedChainComplex.mapComplex τ υ f hf)
      (SignedChainComplex.mapComplex τ υ g hg) :=
  SignedChainComplex.descendHomotopy τ υ f g hf hg (integralHomotopy H)
    (integral_equivariant H τ υ h)

theorem signed_homology_equal (H : TopCat.Homotopy f g) (τ : X ⟶ X) (υ : Y ⟶ Y)
    (hf : τ ≫ f=f ≫ υ) (hg : τ ≫ g=g ≫ υ)
    (h : ∀ (t : unitInterval) (x : X),H (t,τ x)=υ (H (t,x))) (k : ℕ) :
    homologyMap (SignedChainComplex.mapComplex τ υ f hf) k=
      homologyMap (SignedChainComplex.mapComplex τ υ g hg) k :=
  (signedHomotopy H τ υ hf hg h).homologyMap_eq k

/-- An actual equivariant topological homotopy equivalence induces an
isomorphism of the actual signed integral homology objects. -/
def signed_homologyIso (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (g : Y ⟶ X)
    (hf : τ ≫ f=f ≫ υ) (hg : υ ≫ g=g ≫ τ)
    (H₀ : TopCat.Homotopy (f ≫ g) (𝟙 X)) (H₁ : TopCat.Homotopy (g ≫ f) (𝟙 Y))
    (eq₀ : ∀ (t : unitInterval) (x : X),H₀ (t,τ x)=τ (H₀ (t,x)))
    (eq₁ : ∀ (t : unitInterval) (y : Y),H₁ (t,υ y)=υ (H₁ (t,y))) (k : ℕ) :
    (SignedChainComplex.complex τ).homology k ≅ (SignedChainComplex.complex υ).homology k :=
  SignedChainComplex.homologyIso τ υ f g hf hg (integralHomotopy H₀) (integralHomotopy H₁)
    (integral_equivariant H₀ τ τ eq₀) (integral_equivariant H₁ υ υ eq₁) k

end Topological

#print axioms simplicial_components
#print axioms native_equivariant
#print axioms integralHomotopy
#print axioms integral_equivariant
#print axioms signedHomotopy
#print axioms signed_homologyIso

end CriticalEmbedding.Coefficients.EquivariantSingularHomotopy
