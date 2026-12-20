import CriticalEmbedding.Coefficients.NestedLinkedEvaluation

/-! Direct comparison of two elected Thom chain maps on a common
refinement, taking the explicit carriers, operators, edges and
pointwise value-square directly without routing through an
intermediate bundled `LinkedCalibration` structure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace CriticalEmbedding.Coefficients.NestedEvaluationVertices

open CategoryTheory CategoryTheory.Limits Set Function Filter
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts
  SingularSubdivision.Realization SignedNormalTotalHomotopy
open scoped Topology

private theorem evaluationAtVertexAny {X Y Z : TopCat.{0}} {P Q₁ Q₂ : TopPair.{0}} {c : ℕ}
    {τ : X ⟶ X} {υ : Y ⟶ Y} {δ : Z ⟶ Z}
    (i : X ⟶ Y) (j : X ⟶ Z) (ei : τ ≫ i = i ≫ υ) (ej : τ ≫ j = j ≫ δ)
    (f : P ⟶ Q₂) (g : Q₁ ⟶ Q₂)
    (A : Operator υ c P) (B : Operator δ c Q₁)
    (a : Y → NormalChains.Group P c) (b : Z → NormalChains.Group Q₁ c)
    (left : ∀ σ : Simplex Y 0, classOf P c (atVertex A σ) = a (vertexPoint σ))
    (right : ∀ σ : Simplex Z 0, classOf Q₁ c (atVertex B σ) = b (vertexPoint σ))
    (image : ∀ x, (integral c).map f (a (i x)) = (integral c).map g (b (j x)))
    (σ : Simplex X 0) :
    classOf Q₂ c (atVertex (NormalThomCoverCone.pull i ei (move f A)) σ) =
      classOf Q₂ c (atVertex (NormalThomCoverCone.pull j ej (move g B)) σ) := by
  rw [pull_vertex, pull_vertex, move_vertex, move_vertex, left, right,
    evaluationPost, evaluationPost]
  exact image (vertexPoint σ)

private theorem map_id_value_of_fst_eq {M : TopCat.{0}} {G : Set M} {c : ℕ}
    {Y : TopCat.{0}} (q : Y ⟶ M) (b : (y : Y) → costalk G (q y) c)
    {U V : Set M} (hUV : U = V)
    (g : TopPair.ofSubset (X := TopCat.of U) {x | x.val ∈ G} ⟶
         TopPair.ofSubset (X := TopCat.of V) {x | x.val ∈ G})
    (hg : ∀ x : U, (TopPair.Hom.fst g x).val = x.val)
    (y : Y) (hU : U ∈ 𝓝 (q y)) (hV : V ∈ 𝓝 (q y)) :
    (integral c).map g (CostalkFlagProducts.value G q c b y U hU) =
      CostalkFlagProducts.value G q c b y V hV := by
  subst hUV
  have hid : g = 𝟙 _ := evaluationPairEq g (𝟙 _) (TopCat.ext fun x => Subtype.ext (hg x))
  rw [hid, CategoryTheory.Functor.map_id]
  rfl

private theorem parameterArrow_eq_onPatch {X Y M P : TopCat.{0}}
    {τ : X ⟶ X} {υ : Y ⟶ Y} {G : Set M} {U : Set P}
    {I J : Type} [Preorder I] [Preorder J]
    (N : I →o Carrier τ M) (K : J →o Carrier υ P) (labels : I →o J)
    (f : P ⟶ M) (good : MapsTo f U G)
    (lands : ∀ i, MapsTo f (K (labels i)).val.2 (N i).val.2) (i : I) :
    parameterArrow τ G N υ U K labels f good lands i =
      NormalSlicePatches.onPatch (X := P) (Y := M) (G := U) (H := G)
        (U := (K (labels i)).val.2) (V := (N i).val.2) f.hom good (lands i) :=
  evaluationPairEq _ _ (TopCat.ext fun _ => rfl)

/-- Direct vertex comparison for two calibrated families on a common
refinement without bundling them into `LinkedCalibration`. -/
def directVertexComparison {X Y M P : TopCat.{0}}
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
    (sqA : ∀ x, τ (τ x) = x) (frA : ∀ x, τ x ≠ x)
    (p : X ⟶ P) (q : Y ⟶ M)
    (a : (x : X) → costalk U (p x) c) (b : (y : Y) → costalk «G» (q y) c)
    {na : ∀ j (x : (A j).val.1), (A j).val.2 ∈ 𝓝 (p x.val)}
    {nb : ∀ w (y : (B w).val.1), (B w).val.2 ∈ 𝓝 (q y.val)}
    (Ea : ∀ j, Operator (SignedSubspaceChains.deck τ (A j).val.1 (A j).property) c (region τ U (A j)))
    (Eb : ∀ w, Operator (SignedSubspaceChains.deck υ (B w).val.1 (B w).property) c (region υ «G» (B w)))
    (leftReads : Calibrated τ U p c a A na Ea)
    (rightReads : Calibrated υ «G» q c b B nb Eb)
    (sameArea : ∀ i, (B (s i)).val.2 = (N i).val.2)
    (changeRoom : ∀ i (W' : Set M) (hW : MapsTo inc (A (r i)).val.2 W') (x : (A (r i)).val.1)
        (nW : W' ∈ 𝓝 (q (φ x.val))),
      (integral c).map (NormalSlicePatches.onPatch (X := P) (Y := M) (G := U) (H := «G»)
        (U := (A (r i)).val.2) (V := W') inc.hom good hW)
        (CostalkFlagProducts.value U p c a x.val (A (r i)).val.2 (na (r i) x)) =
      CostalkFlagProducts.value «G» q c b (φ x.val) W' nW)
    (offN : ∀ i (k : ℕ), c < k → IsZero (NormalChains.Group (region τ «G» (N i)) k))
    (i : I) :
    Comparison
      (NormalThomCoverCone.pull (c := c) (onCover τ N τ A r (𝟙 X) src i)
        (onCover_deck τ N τ A r (𝟙 X) cid src i)
        (move (parameterArrow τ «G» N τ U A r inc good sm i) (Ea (r i))))
      (NormalThomCoverCone.pull (c := c) (onCover τ N υ B s φ dst i)
        (onCover_deck τ N υ B s φ cm dst i)
        (move (parameterArrow τ «G» N υ «G» B s (𝟙 M) same big i) (Eb (s i)))) := by
  let v₁ := onCover τ N τ A r (𝟙 X) src i
  let v₂ := onCover τ N υ B s φ dst i
  let comm₁ := onCover_deck τ N τ A r (𝟙 X) cid src i
  let comm₂ := onCover_deck τ N υ B s φ cm dst i
  let p₁ := parameterArrow τ «G» N τ U A r inc good sm i
  let p₂ := parameterArrow τ «G» N υ «G» B s (𝟙 M) same big i
  have hread : ∀ σ : Simplex (TopCat.of (N i).val.1) 0,
      classOf (region τ «G» (N i)) c (atVertex (NormalThomCoverCone.pull v₁ comm₁ (move p₁ (Ea (r i)))) σ) =
      classOf (region τ «G» (N i)) c (atVertex (NormalThomCoverCone.pull v₂ comm₂ (move p₂ (Eb (s i)))) σ) := by
    intro σ
    refine evaluationAtVertexAny (c := c)
      (X := TopCat.of (N i).val.1) (Y := TopCat.of (A (r i)).val.1)
      (Z := TopCat.of (B (s i)).val.1) (P := region τ U (A (r i)))
      (Q₁ := region υ «G» (B (s i))) (Q₂ := region τ «G» (N i))
      v₁ v₂ comm₁ comm₂ p₁ p₂ (Ea (r i)) (Eb (s i))
      (fun x => CostalkFlagProducts.value U p c a x.val (A (r i)).val.2 (na (r i) x))
      (fun y => CostalkFlagProducts.value «G» q c b y.val (B (s i)).val.2 (nb (s i) y))
      (leftReads (r i)) (rightReads (s i)) ?_ σ
    intro x
    have hnbN : (N i).val.2 ∈ 𝓝 (q (φ x.val)) :=
      (sameArea i) ▸ nb (s i) (v₂ x)
    have hL : (integral c).map p₁
        (CostalkFlagProducts.value U p c a (v₁ x).val (A (r i)).val.2 (na (r i) (v₁ x))) =
        CostalkFlagProducts.value «G» q c b (φ x.val) (N i).val.2 hnbN := by
      rw [show p₁ = NormalSlicePatches.onPatch (X := P) (Y := M) (G := U) (H := «G»)
        (U := (A (r i)).val.2) (V := (N i).val.2) inc.hom good (sm i) from
        parameterArrow_eq_onPatch N A r inc good sm i]
      exact changeRoom i (N i).val.2 (sm i) (v₁ x) hnbN
    have hR : (integral c).map p₂
        (CostalkFlagProducts.value «G» q c b (v₂ x).val (B (s i)).val.2 (nb (s i) (v₂ x))) =
        CostalkFlagProducts.value «G» q c b (φ x.val) (N i).val.2 hnbN :=
      map_id_value_of_fst_eq (G := «G») (c := c) q b (sameArea i) p₂ (fun _ => rfl)
        (φ x.val) (nb (s i) (v₂ x)) hnbN
    exact hL.trans hR.symm
  exact SignedNormalChainComparison.of_classes _ _
    (TopCat.ext fun x => Subtype.ext (sqA x.val))
    (fun x eq => frA x.val (congrArg Subtype.val eq)) hread
    (fun j => offN i (c + j + 1) (Nat.lt_succ_of_le (Nat.le_add_right c j)))

/-- Direct chain homotopy between two elected Thom chain maps on a common
refinement, matching the concrete carrier, operator and edge terms
syntactically without any intermediate bundled calibration structure. -/
def directElectedThomSquare {X Y M P : TopCat.{0}}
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
    (sqA : ∀ x, τ (τ x) = x) (frA : ∀ x, τ x ≠ x)
    (sqB : ∀ y, υ (υ y) = y) (frB : ∀ y, υ y ≠ y)
    (p : X ⟶ P) (q : Y ⟶ M)
    (a : (x : X) → costalk U (p x) c) (b : (y : Y) → costalk «G» (q y) c)
    {na : ∀ j (x : (A j).val.1), (A j).val.2 ∈ 𝓝 (p x.val)}
    {nb : ∀ w (y : (B w).val.1), (B w).val.2 ∈ 𝓝 (q y.val)}
    (Ea : ∀ j, Operator (SignedSubspaceChains.deck τ (A j).val.1 (A j).property) c (region τ U (A j)))
    (Eb : ∀ w, Operator (SignedSubspaceChains.deck υ (B w).val.1 (B w).property) c (region υ «G» (B w)))
    (edgeA : ∀ i j (h : i ≤ j), Comparison (upperEdge τ U A Ea h) (lowerEdge τ U A Ea h))
    (edgeB : ∀ i j (h : i ≤ j), Comparison (upperEdge υ «G» B Eb h) (lowerEdge υ «G» B Eb h))
    (offA : ∀ j (k : ℕ), c < k → IsZero (NormalChains.Group (region τ U (A j)) k))
    (offB : ∀ w (k : ℕ), c < k → IsZero (NormalChains.Group (region υ «G» (B w)) k))
    (offN : ∀ i (k : ℕ), c < k → IsZero (NormalChains.Group (region τ «G» (N i)) k))
    (leftReads : Calibrated τ U p c a A na Ea)
    (rightReads : Calibrated υ «G» q c b B nb Eb)
    (sameArea : ∀ i, (B (s i)).val.2 = (N i).val.2)
    (changeRoom : ∀ i (W' : Set M) (hW : MapsTo inc (A (r i)).val.2 W') (x : (A (r i)).val.1)
        (nW : W' ∈ 𝓝 (q (φ x.val))),
      (integral c).map (NormalSlicePatches.onPatch (X := P) (Y := M) (G := U) (H := «G»)
        (U := (A (r i)).val.2) (V := W') inc.hom good hW)
        (CostalkFlagProducts.value U p c a x.val (A (r i)).val.2 (na (r i) x)) =
      CostalkFlagProducts.value «G» q c b (φ x.val) W' nW) :
    _root_.Homotopy
      (NestedResolutionMaps.totalMap τ τ N A r (𝟙 X) src cid ≫
        NestedThomEvaluation.chainMap τ U A sqA frA Ea edgeA offA ≫
        NormalCycleTruncation.pairMap (c := c) (NestedEvaluationNaturality.ambientPair «G» U inc good))
      (NestedResolutionMaps.totalMap τ υ N B s φ dst cm ≫
        NestedThomEvaluation.chainMap υ «G» B sqB frB Eb edgeB offB) := by
  rw [← SignedNormalTotals.elected_map, ← SignedNormalTotals.elected_map]
  exact linkedEvaluationSquare (c := c) τ υ «G» U N A B r s φ cid cm inc good same src dst sm big
    sqA frA offN
    (NestedFlagTransport.elected τ U A sqA frA Ea edgeA offA)
    (NestedFlagTransport.elected υ «G» B sqB frB Eb edgeB offB)
    Ea Eb
    (NestedFlagTransport.elected_vertex τ U A sqA frA Ea edgeA offA)
    (NestedFlagTransport.elected_vertex υ «G» B sqB frB Eb edgeB offB)
    (directVertexComparison (c := c) τ υ «G» U N A B r s φ cid cm inc good same src dst sm big
      sqA frA p q a b Ea Eb leftReads rightReads sameArea changeRoom offN)

#print axioms directVertexComparison
#print axioms directElectedThomSquare

end CriticalEmbedding.Coefficients.NestedEvaluationVertices
