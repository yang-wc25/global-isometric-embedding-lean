import CriticalEmbedding.Coefficients.NestedEvaluationNaturality
import CriticalEmbedding.Coefficients.CostalkFlagProducts

/-! Vertex evaluation for transported normal-chain systems.

The source cover and the target pair are kept explicit here, before
specializing to a retained energy room.  At a zero flag the first and
last labels agree, so the transported initial term is the pullback of
the same vertex operator, followed by the given pair map.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedEvaluationVertices

open CategoryTheory CategoryTheory.Limits Set Function
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts SingularSubdivision.Realization

/-- A map of embedded pairs is determined by its ambient map. -/
theorem evaluationPairEq {P Q : TopPair.{0}} (i j : P ⟶ Q)
    (eq : TopPair.Hom.fst i = TopPair.Hom.fst j) : i = j := by
  letI : Mono Q.map := (TopCat.mono_iff_injective Q.map).mpr Q.isEmbedding_map.injective
  apply MorphismProperty.Arrow.Hom.ext
  · change TopPair.Hom.snd i = TopPair.Hom.snd j
    apply (cancel_mono Q.map).mp
    rw [TopPair.Hom.w, TopPair.Hom.w, eq]
  · exact eq

theorem evaluationPost {X Y : TopCat.{0}} (f : X ⟶ Y) (σ : Simplex X 0) :
    vertexPoint (post f σ) = f (vertexPoint σ) := by
  simp only [vertexPoint, post_map] <;> rfl

/-- Compare the two transported operators using their actual vertex
classes and the image of the same source point. -/
theorem evaluationAtVertex {X Y Z : TopCat.{0}} {P Q : TopPair.{0}} {c : ℕ}
    {τ : X ⟶ X} {υ : Y ⟶ Y} {δ : Z ⟶ Z}
    (i : X ⟶ Y) (j : X ⟶ Z) (ei : τ ≫ i = i ≫ υ) (ej : τ ≫ j = j ≫ δ)
    (f : P ⟶ Q) (g : Q ⟶ Q) (ident : TopPair.Hom.fst g = TopPair.Hom.fst (𝟙 Q))
    (A : Operator υ c P) (B : Operator δ c Q)
    (a : Y → NormalChains.Group P c) (b : Z → NormalChains.Group Q c)
    (left : ∀ σ : Simplex Y 0, classOf P c (atVertex A σ) = a (vertexPoint σ))
    (right : ∀ σ : Simplex Z 0, classOf Q c (atVertex B σ) = b (vertexPoint σ))
    (image : ∀ x, (integral c).map f (a (i x)) = b (j x)) (σ : Simplex X 0) :
    classOf Q c (atVertex (NormalThomCoverCone.pull i ei (move f A)) σ) =
      classOf Q c (atVertex (NormalThomCoverCone.pull j ej (move g B)) σ) := by
  rw [pull_vertex, pull_vertex, move_vertex, move_vertex, left, right,
    evaluationPost, evaluationPost, evaluationPairEq g (𝟙 Q) ident, CategoryTheory.Functor.map_id]
  exact image (vertexPoint σ)

/-- Transport the specified initial operator along both the cover map
and the pair map.  No new choice of initial operators is made. -/
theorem evaluationAlongZero {X Y M P : TopCat.{0}}
    (τ : X ⟶ X) (G : Set M) {I : Type*} [Preorder I] (N : I →o Carrier τ M)
    (υ : Y ⟶ Y) (U : Set P) {J : Type*} [Preorder J] (K : J →o Carrier υ P)
    (labels : I →o J) (φ : X ⟶ Y) (comm : τ ≫ φ = φ ≫ υ) (f : P ⟶ M) (good : MapsTo f U G)
    (sends : ∀ i, MapsTo φ (N i).val.1 (K (labels i)).val.1)
    (lands : ∀ i, MapsTo f (K (labels i)).val.2 (N i).val.2)
    {c : ℕ} (A : NestedFlagHomotopies.System υ U K c)
    (E : ∀ i, Operator (SignedSubspaceChains.deck υ (K i).val.1 (K i).property) c (region υ U (K i)))
    (initial : ∀ k (v : Flag J 0), A.value 0 k (c+k) rfl v = ModuleCat.ofHom ((E (v 0)).value k))
    (k : ℕ) (v : Flag I 0) :
    (along τ G N υ U K labels φ comm f good sends lands A).value 0 k (c+k) rfl v =
      ModuleCat.ofHom ((NormalThomCoverCone.pull
        (onCover τ N υ K labels φ sends (v 0))
        (onCover_deck τ N υ K labels φ comm sends (v 0))
        (move (parameterArrow τ G N υ U K labels f good lands (v 0)) (E (labels (v 0))))).value k) := by
  change _ ≫ A.value 0 k (c+k) rfl (labels.comp v) ≫ _ = _
  rw [initial] <;> rfl

/-- Replace the endpoints of the same chain homotopy by their
naturality squares, and remove the identity map of the large pair. -/
def evaluationHomotopy {A B : ChainComplex SingularChainComparison.IntMod ℕ}
    {P : TopPair.{0}} {c : ℕ}
    {x y z : A ⟶ NormalCycleTruncation.complex P c}
    {f : A ⟶ B} {g : B ⟶ NormalCycleTruncation.complex P c}
    {i : P ⟶ P} (left : x = z)
    (right : y = f ≫ g ≫ NormalCycleTruncation.pairMap (c := c) i)
    (ident : i = 𝟙 P) (h : _root_.Homotopy x y) : _root_.Homotopy z (f ≫ g) := by
  rw [ident, NormalCycleTruncation.pairMap_id, Category.comp_id] at right
  rw [← left, ← right]
  exact h

#print axioms evaluationPairEq
#print axioms evaluationPost
#print axioms evaluationAtVertex
#print axioms evaluationAlongZero
#print axioms evaluationHomotopy

end CriticalEmbedding.Coefficients.NestedEvaluationVertices
