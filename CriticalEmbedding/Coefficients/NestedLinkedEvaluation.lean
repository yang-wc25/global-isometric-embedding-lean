import CriticalEmbedding.Coefficients.NestedEvaluationVertices
import CriticalEmbedding.Coefficients.SignedNormalTotalHomotopy

/-! Compare the evaluations of two normal-chain resolutions on a common
refinement. Only the small chart changes its ambient pair. The maps on the
large side remain the identity in every degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedEvaluationVertices

open CategoryTheory CategoryTheory.Limits Set Function
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts SingularSubdivision.Realization
  SignedNormalTotalHomotopy

/-- Factor both naturality squares and their comparison before carrying
any manifold or inventory.  The identity on the second pair is forced. -/
def linkedEvaluationSquare {X Y M P : TopCat.{0}}
    {I J W : Type} [Preorder I] [Preorder J] [Preorder W] {c : ℕ}
    (τ : X ⟶ X) (υ : Y ⟶ Y) («G» : Set M) (U : Set P)
    (N : I →o Carrier τ M) (A : J →o Carrier τ P) (B : W →o Carrier υ M)
    (r : I →o J) (s : I →o W) (φ : X ⟶ Y)
    (cid : τ ≫ 𝟙 X = 𝟙 X ≫ τ) (cm : τ ≫ φ = φ ≫ υ)
    (inc : P ⟶ M) (good : MapsTo inc U «G») (same : MapsTo (𝟙 M) «G» «G»)
    (src : ∀ i, MapsTo (𝟙 X) (N i).val.1 (A (r i)).val.1)
    (dst : ∀ i, MapsTo φ (N i).val.1 (B (s i)).val.1)
    (sm : ∀ i, MapsTo inc (A (r i)).val.2 (N i).val.2)
    (big : ∀ i, MapsTo (𝟙 M) (B (s i)).val.2 (N i).val.2)
    (sq : ∀ x, τ (τ x) = x) (fr : ∀ x, τ x ≠ x)
    (off : ∀ i : I, ∀ k : ℕ, c<k → IsZero (NormalChains.Group (region τ «G» (N i)) k))
    (small : NestedFlagHomotopies.System τ U A c) (large : NestedFlagHomotopies.System υ «G» B c)
    (Ea : ∀ a, Operator (SignedSubspaceChains.deck τ (A a).val.1 (A a).property) c (region τ U (A a)))
    (Eb : ∀ b, Operator (SignedSubspaceChains.deck υ (B b).val.1 (B b).property) c (region υ «G» (B b)))
    (va : ∀ k (v : Flag J 0), small.value 0 k (c+k) rfl v = ModuleCat.ofHom ((Ea (v 0)).value k))
    (vb : ∀ k (v : Flag W 0), large.value 0 k (c+k) rfl v = ModuleCat.ofHom ((Eb (v 0)).value k))
    (vertex : ∀ i, Comparison
      (NormalThomCoverCone.pull (c:=c) (onCover τ N τ A r (𝟙 X) src i)
        (onCover_deck τ N τ A r (𝟙 X) cid src i)
        (move (parameterArrow τ «G» N τ U A r inc good sm i) (Ea (r i))))
      (NormalThomCoverCone.pull (c:=c) (onCover τ N υ B s φ dst i)
        (onCover_deck τ N υ B s φ cm dst i)
        (move (parameterArrow τ «G» N υ «G» B s (𝟙 M) same big i) (Eb (s i))))) :
    _root_.Homotopy
      (NestedResolutionMaps.totalMap τ τ N A r (𝟙 X) src cid ≫
        SignedNormalTotals.systemMap τ U A small ≫
        NormalCycleTruncation.pairMap (c:=c) (NestedEvaluationNaturality.ambientPair «G» U inc good))
      (NestedResolutionMaps.totalMap τ υ N B s φ dst cm ≫
        SignedNormalTotals.systemMap υ «G» B large) := by
  let opA := fun i => NormalThomCoverCone.pull (c:=c) (onCover τ N τ A r (𝟙 X) src i)
    (onCover_deck τ N τ A r (𝟙 X) cid src i)
    (move (parameterArrow τ «G» N τ U A r inc good sm i) (Ea (r i)))
  let opB := fun i => NormalThomCoverCone.pull (c:=c) (onCover τ N υ B s φ dst i)
    (onCover_deck τ N υ B s φ cm dst i)
    (move (parameterArrow τ «G» N υ «G» B s (𝟙 M) same big i) (Eb (s i)))
  let H₀ := homotopy_from_vertices (c:=c) τ «G» N
    (along τ «G» N τ U A r (𝟙 X) cid inc good src sm small)
    (along τ «G» N υ «G» B s φ cm (𝟙 M) same dst big large) sq fr off opA opB
    (evaluationAlongZero τ «G» N τ U A r (𝟙 X) cid inc good src sm small Ea va)
    (evaluationAlongZero τ «G» N υ «G» B s φ cm (𝟙 M) same dst big large Eb vb) vertex
  have ident : NestedEvaluationNaturality.ambientPair «G» «G» (𝟙 M) same =
      𝟙 (TopPair.ofSubset (X:=M) «G») :=
    evaluationPairEq _ _ (TopCat.ext fun _ => rfl)
  exact evaluationHomotopy (c:=c)
    (NestedEvaluationNaturality.chain_square (c:=c) τ «G» τ U N A r (𝟙 X) cid inc good src sm small)
    (NestedEvaluationNaturality.chain_square (c:=c) τ «G» υ «G» N B s φ cm (𝟙 M) same dst big large)
    ident H₀

/-- Push a single homology square through the *same* pair comparison.
No rewriting of the ambient chart presentation is required. -/
theorem linkedEvaluationHomology
    {A B C : ChainComplex SingularChainComparison.IntMod ℕ}
    {P Q : TopPair.{0}} {c : ℕ} (i j : P ⟶ Q) (eq : i = j)
    (f : A ⟶ B) (g : B ⟶ NormalCycleTruncation.complex P c)
    (s : A ⟶ C) (t : C ⟶ NormalCycleTruncation.complex Q c) (k : ℕ)
    (row : HomologicalComplex.homologyMap (f ≫ g ≫ NormalCycleTruncation.pairMap (c:=c) i) k =
      HomologicalComplex.homologyMap (s ≫ t) k) :
    HomologicalComplex.homologyMap f k ≫ HomologicalComplex.homologyMap g k ≫
        HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c:=c) j) k =
      HomologicalComplex.homologyMap s k ≫ HomologicalComplex.homologyMap t k := by
  subst j
  simpa only [HomologicalComplex.homologyMap_comp] using row

#print axioms linkedEvaluationSquare
#print axioms linkedEvaluationHomology

end CriticalEmbedding.Coefficients.NestedEvaluationVertices
