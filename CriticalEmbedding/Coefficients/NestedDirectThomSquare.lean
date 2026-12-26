import CriticalEmbedding.Coefficients.NestedLinkedEvaluation
import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.RetainedThomHomology

/-! Direct comparison of two elected Thom chain maps on a common
refinement, specialized directly from `MatchedRoomEntryTransport.ReadingSquare`
so every small-side carrier, operator and edge term comes syntactically
from the same `ReadingSquare` with zero kernel unfolding. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace CriticalEmbedding.Coefficients.NestedEvaluationVertices

open CategoryTheory CategoryTheory.Limits Set Function Filter
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  NormalHomologyCostalk SignedSubspaceChains SignedSingular SignedNormalChainComparison
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts
  SingularSubdivision.Realization SignedNormalTotalHomotopy
  MatchedNormalCarriers MatchedRoomEntryTransport RetainedThomHomology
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
    (changeRoom : ∀ i (x : (A (r i)).val.1) (nW : (N i).val.2 ∈ 𝓝 (q (φ x.val))),
      (integral c).map (NormalSlicePatches.onPatch (X := P) (Y := M) (G := U) (H := «G»)
        (U := (A (r i)).val.2) (V := (N i).val.2) inc.hom good (sm i))
        (CostalkFlagProducts.value U p c a x.val (A (r i)).val.2 (na (r i) x)) =
      CostalkFlagProducts.value «G» q c b (φ x.val) (N i).val.2 nW)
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
      exact changeRoom i (v₁ x) hnbN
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
    (changeRoom : ∀ i (x : (A (r i)).val.1) (nW : (N i).val.2 ∈ 𝓝 (q (φ x.val))),
      (integral c).map (NormalSlicePatches.onPatch (X := P) (Y := M) (G := U) (H := «G»)
        (U := (A (r i)).val.2) (V := (N i).val.2) inc.hom good (sm i))
        (CostalkFlagProducts.value U p c a x.val (A (r i)).val.2 (na (r i) x)) =
      CostalkFlagProducts.value «G» q c b (φ x.val) (N i).val.2 nW) :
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

/-- The reindexed small elected Thom chain map read directly from a
`ReadingSquare` without unfolding `packetA`. -/
def smallThomMapOfReadingSquare {d₀ : ReadingSquare}
    (readsA : d₀.readA) {L : Type} {hL : Preorder L} (r : @OrderHom L d₀.labels hL _)
    (offA : ∀ l (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k)) :=
  letI := hL
  NestedThomEvaluation.chainMap d₀.τ d₀.G
    ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
    d₀.involA d₀.freeA (fun l => d₀.packetA.val (r l))
    (CostalkFlagProducts.edge d₀.τ d₀.G d₀.p d₀.k d₀.u
      ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
      (fun l => d₀.nearA (r l)) (fun l => d₀.packetA.val (r l))
      (fun l => readsA (r l)) d₀.involA d₀.freeA offA)
    offA

/-- The large elected Thom chain map read directly from a calibrated
family on its own ambient space and good locus, without touching any
`ReadingSquare` from the small side. -/
def largeThomMapOfCalibrated {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {c : ℕ} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) c}
    {W : Type} {hW : Preorder W}
    {B : @OrderHom W (Carrier υ₂ Q₂) hW _}
    {nb : ∀ w (y : (B w).val.1), (B w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B w).val.1 (B w).property) c (region υ₂ H₂ (B w))}
    (_ : Calibrated υ₂ H₂ q₂ c v₂ B nb Eb)
    (involB : ∀ y, υ₂ (υ₂ y) = y) (freeB : ∀ y, υ₂ y ≠ y)
    (edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
      Comparison (upperEdge υ₂ H₂ B Eb h) (lowerEdge υ₂ H₂ B Eb h))
    (offB : ∀ w (k : ℕ), c < k →
      IsZero (NormalChains.Group (region υ₂ H₂ (B w)) k)) :=
  letI := hW
  NestedThomEvaluation.chainMap υ₂ H₂ B involB freeB Eb edgeB offB

/-- Opaque propositional identifications between the large side of a
`ReadingSquare` and an independently packaged calibrated family, so the
kernel never unfolds the two ambient/good-set presentations together. -/
structure ReadingSquareBridge (d₀ : ReadingSquare)
    (Y₂ Q₂ : TopCat.{0}) (υ₂ : Y₂ ⟶ Y₂) (H₂ : Set Q₂)
    (q₂ : Y₂ ⟶ Q₂) (v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k) where
  hY : d₀.Y = Y₂
  hQ : d₀.Q = Q₂
  hυ : HEq d₀.υ υ₂
  hH : HEq d₀.H H₂
  hq : HEq d₀.q q₂
  hv : HEq d₀.v v₂

private theorem offN_of_sameArea {X Y M : TopCat.{0}} {I W : Type} [Preorder I] [Preorder W]
    {c : ℕ} (τ : X ⟶ X) (υ : Y ⟶ Y) («G» : Set M)
    (N : I →o Carrier τ M) (B : W →o Carrier υ M) (s : I →o W)
    (sameArea : ∀ i, (B (s i)).val.2 = (N i).val.2)
    (offB : ∀ w (k : ℕ), c < k → IsZero (NormalChains.Group (region υ «G» (B w)) k))
    (i : I) (k : ℕ) (hk : c < k) :
    IsZero (NormalChains.Group (region τ «G» (N i)) k) := by
  have hreg : region υ «G» (B (s i)) = region τ «G» (N i) := by
    unfold region
    rw [sameArea i]
  exact hreg ▸ offB (s i) k hk

/-- Transport the large elected Thom chain map across a `ReadingSquareBridge`
so `saturated_chain_homotopy` can state its target on `d₀` without ever
unfolding the large ambient presentation. -/
def transportLargeThomMap {d₀ : ReadingSquare}
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {W : Type} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb Eb)
    (involB : ∀ y, υ₂ (υ₂ y) = y) (freeB : ∀ y, υ₂ y ≠ y)
    (edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
      Comparison (upperEdge υ₂ H₂ B₂ Eb h) (lowerEdge υ₂ H₂ B₂ Eb h))
    (offB : ∀ w (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) k)) :
    letI := hW
    NestedCarrierResolution.total d₀.υ B₁ ⟶
      NormalCycleTruncation.complex (TopPair.ofSubset d₀.H) d₀.k := by
  letI := hW
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  exact largeThomMapOfCalibrated rightReads involB freeB edgeB offB

private theorem changeRoom_of_readingSquare (d₀ : ReadingSquare)
    (j : d₀.labels) (W' : Set d₀.Q)
    (hLarge : (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 ⊆ W')
    (hW' : MapsTo d₀.f (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 W')
    (x : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.1)
    (nW : W' ∈ 𝓝 (d₀.q (d₀.φ x.val))) :
    (integral d₀.k).map (NormalSlicePatches.onPatch (X := d₀.P) (Y := d₀.Q) (G := d₀.G) (H := d₀.H)
      (U := (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2) (V := W') d₀.f.hom d₀.pres hW')
      (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
        (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x)) =
    CostalkFlagProducts.value d₀.H d₀.q d₀.k d₀.v (d₀.φ x.val) W' nW := by
  have hcomp :
      NormalSlicePatches.onPatch (X := d₀.P) (Y := d₀.Q) (G := d₀.G) (H := d₀.H)
        (U := (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2) (V := W') d₀.f.hom d₀.pres hW' =
      enterSmall d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms d₀.G d₀.H d₀.pres j ≫
        NormalHomologyCostalk.includePair (P := d₀.Q) d₀.H hLarge :=
    evaluationPairEq _ _ (TopCat.ext fun _ => rfl)
  have hstep :
      (integral d₀.k).map (enterSmall d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms d₀.G d₀.H d₀.pres j ≫
          NormalHomologyCostalk.includePair (P := d₀.Q) d₀.H hLarge)
        (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
          (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x)) =
      NormalHomologyCostalk.inclusionMap (P := d₀.Q) d₀.H hLarge d₀.k
        ((integral d₀.k).map (enterSmall d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms d₀.G d₀.H d₀.pres j)
          (roomValue d₀.τ d₀.G d₀.p d₀.k d₀.u (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms) d₀.nearA j x)) := by
    rw [(integral d₀.k).map_comp]
    rfl
  exact (congrArg (fun m => (integral d₀.k).map m
      (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
        (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x))) hcomp).trans
    (hstep.trans ((congrArg (NormalHomologyCostalk.inclusionMap (P := d₀.Q) d₀.H hLarge d₀.k)
      (d₀.square j x)).trans
      (CostalkFlagProducts.include_value d₀.H d₀.q d₀.k d₀.v (d₀.φ x.val)
        (d₀.nearB j (enterLarge d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j x)) nW hLarge)))

/-- Direct chain homotopy specialized to a `ReadingSquare` and an
independently packaged large calibrated family connected by a
`ReadingSquareBridge`. -/
def directElectedThomSquareOfBridged {d₀ : ReadingSquare}
    (readsA : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    (r : @OrderHom L d₀.labels hL _) (s : @OrderHom L W hL hW)
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb Eb)
    (involB : ∀ y, υ₂ (υ₂ y) = y) (freeB : ∀ y, υ₂ y ≠ y)
    (N : @OrderHom L (Carrier d₀.τ d₀.Q) hL _)
    (src : ∀ i, MapsTo (𝟙 d₀.X) (N i).val.1 (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r i)).val.1)
    (dst : ∀ i, MapsTo d₀.φ (N i).val.1 (B₁ (s i)).val.1)
    (largeInN : ∀ i, (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r i)).val.2 ⊆ (N i).val.2)
    (big : ∀ i, MapsTo (𝟙 d₀.Q) (B₁ (s i)).val.2 (N i).val.2)
    (sameArea : ∀ i, (B₁ (s i)).val.2 = (N i).val.2)
    (edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
      Comparison (upperEdge υ₂ H₂ B₂ Eb h) (lowerEdge υ₂ H₂ B₂ Eb h))
    (offA : ∀ l (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k))
    (offB : ∀ w (k : ℕ), d₀.k < k → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) k)) :
    letI := hL
    letI := hW
    _root_.Homotopy
      (NestedResolutionMaps.totalMap d₀.τ d₀.τ N ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
          OrderHom.id (𝟙 d₀.X) src (TopCat.ext fun _ => rfl) ≫
        smallThomMapOfReadingSquare readsA r offA ≫
        NormalCycleTruncation.pairMap (c := d₀.k) (NestedEvaluationNaturality.ambientPair d₀.H d₀.G d₀.f d₀.pres))
      (NestedResolutionMaps.totalMap d₀.τ d₀.υ N B₁ s d₀.φ dst d₀.equiv ≫
        transportLargeThomMap br hB rightReads involB freeB edgeB offB) := by
  letI := hL
  letI := hW
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  let sm : ∀ i, MapsTo d₀.f (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r i)).val.2 (N i).val.2 :=
    fun i _ hx => largeInN i ((d₀.rooms (r i)).parameter_maps hx)
  exact directElectedThomSquare (c := d₀.k) d₀.τ d₀.υ d₀.H d₀.G
      N ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r) B₁ OrderHom.id s d₀.φ
      (TopCat.ext fun _ => rfl) d₀.equiv d₀.f d₀.pres (fun _ h => h) src dst sm big
      d₀.involA d₀.freeA involB freeB d₀.p d₀.q d₀.u d₀.v
      (na := fun l => d₀.nearA (r l)) (nb := nb)
      (fun l => d₀.packetA.val (r l)) Eb
      (CostalkFlagProducts.edge d₀.τ d₀.G d₀.p d₀.k d₀.u
        ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
        (fun l => d₀.nearA (r l)) (fun l => d₀.packetA.val (r l))
        (fun l => readsA (r l)) d₀.involA d₀.freeA offA)
      edgeB offA offB (offN_of_sameArea d₀.τ d₀.υ d₀.H N B₁ s sameArea offB)
      (fun l => readsA (r l)) rightReads sameArea
      (fun i x nW => changeRoom_of_readingSquare d₀ (r i) (N i).val.2 (largeInN i) (sm i) x nW)

/-- Relative homology isomorphism on the ambient slice pair from the two
total Thom isomorphisms, keeping the small `ReadingSquare` and large
calibrated family completely separated via `ReadingSquareBridge`. -/
theorem retainedOfBridgedReadingSquare {d₀ : ReadingSquare}
    (readsA : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    (r : @OrderHom L d₀.labels hL _) (s : @OrderHom L W hL hW)
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb Eb)
    (involB : ∀ y, υ₂ (υ₂ y) = y) (freeB : ∀ y, υ₂ y ≠ y)
    (N : @OrderHom L (Carrier d₀.τ d₀.Q) hL _)
    (A : @OrderHom L (Carrier d₀.τ d₀.P) hL _)
    (hA : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r = A)
    (srcA : ∀ i, MapsTo (𝟙 d₀.X) (N i).val.1 (A i).val.1)
    (comm₁ : d₀.τ ≫ 𝟙 d₀.X = 𝟙 d₀.X ≫ d₀.τ)
    (dst : ∀ i, MapsTo d₀.φ (N i).val.1 (B₁ (s i)).val.1)
    (comm₂ : d₀.τ ≫ d₀.φ = d₀.φ ≫ d₀.υ)
    (largeInN : ∀ i, (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r i)).val.2 ⊆ (N i).val.2)
    (big : ∀ i, MapsTo (𝟙 d₀.Q) (B₁ (s i)).val.2 (N i).val.2)
    (sameArea : ∀ i, (B₁ (s i)).val.2 = (N i).val.2)
    (edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
      Comparison (upperEdge υ₂ H₂ B₂ Eb h) (lowerEdge υ₂ H₂ B₂ Eb h))
    (offA : ∀ l (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k))
    (offB : ∀ w (k : ℕ), d₀.k < k → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) k))
    (k : ℕ)
    (hsMap : letI := hL; IsIso (HomologicalComplex.homologyMap
      (NestedResolutionMaps.totalMap d₀.τ d₀.τ N A OrderHom.id (𝟙 d₀.X) srcA comm₁) k))
    (smallIso : IsIso (HomologicalComplex.homologyMap (smallThomMapOfReadingSquare readsA r offA) k))
    (hlMap : letI := hL; letI := hW; IsIso (HomologicalComplex.homologyMap
      (NestedResolutionMaps.totalMap d₀.τ d₀.υ N B₁ s d₀.φ dst comm₂) k))
    (largeIso : IsIso (HomologicalComplex.homologyMap (largeThomMapOfCalibrated rightReads involB freeB edgeB offB) k)) :
    IsIso ((LocalRelativeHomology.integral (d₀.k + k)).map
      (NestedEvaluationNaturality.ambientPair d₀.H d₀.G d₀.f d₀.pres)) := by
  letI := hL
  letI := hW
  subst hA
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  let sm : ∀ i, MapsTo d₀.f (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r i)).val.2 (N i).val.2 :=
    fun i _ hx => largeInN i ((d₀.rooms (r i)).parameter_maps hx)
  exact retainedOfHomotopy
      (NestedEvaluationNaturality.ambientPair d₀.H d₀.G d₀.f d₀.pres) d₀.k k
      (NestedResolutionMaps.totalMap d₀.τ d₀.τ N ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
        OrderHom.id (𝟙 d₀.X) srcA (TopCat.ext fun _ => rfl))
      (smallThomMapOfReadingSquare readsA r offA)
      (NestedResolutionMaps.totalMap d₀.τ d₀.υ N B₁ s d₀.φ dst d₀.equiv)
      (largeThomMapOfCalibrated rightReads involB freeB edgeB offB)
      hsMap smallIso hlMap largeIso
      (directElectedThomSquare (c := d₀.k) d₀.τ d₀.υ d₀.H d₀.G
        N ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r) B₁ OrderHom.id s d₀.φ
        (TopCat.ext fun _ => rfl) d₀.equiv d₀.f d₀.pres (fun _ h => h) srcA dst sm big
        d₀.involA d₀.freeA involB freeB d₀.p d₀.q d₀.u d₀.v
        (na := fun l => d₀.nearA (r l)) (nb := nb)
        (fun l => d₀.packetA.val (r l)) Eb
        (CostalkFlagProducts.edge d₀.τ d₀.G d₀.p d₀.k d₀.u
          ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
          (fun l => d₀.nearA (r l)) (fun l => d₀.packetA.val (r l))
          (fun l => readsA (r l)) d₀.involA d₀.freeA offA)
        edgeB offA offB (offN_of_sameArea d₀.τ d₀.υ d₀.H N B₁ s sameArea offB)
        (fun l => readsA (r l)) rightReads sameArea
        (fun i x nW => changeRoom_of_readingSquare d₀ (r i) (N i).val.2 (largeInN i) (sm i) x nW))

/-- Bundled small-side `ReadingSquare` inputs (6 fields only, zero
resolution/value-square coupling). -/
structure SmallSidePackage where
  d₀ : ReadingSquare
  readsA : d₀.readA
  L : Type
  hL : Preorder L
  r : @OrderHom L d₀.labels hL _
  offA : ∀ l (k : ℕ), d₀.k < k →
    IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k)

def SmallSidePackage.ofReadingSquare {d₀ : ReadingSquare} (readsA : d₀.readA)
    {L : Type} {hL : Preorder L} (r : @OrderHom L d₀.labels hL _)
    (offA : ∀ l (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k)) :
    SmallSidePackage :=
  ⟨d₀, readsA, L, hL, r, offA⟩

def SmallSidePackage.thomMap (P : SmallSidePackage) :=
  smallThomMapOfReadingSquare P.readsA P.r P.offA

def SmallSidePackage.ambientPair (P : SmallSidePackage) :=
  NestedEvaluationNaturality.ambientPair P.d₀.H P.d₀.G P.d₀.f P.d₀.pres

def SmallSidePackage.smallCarrier (P : SmallSidePackage) :
    @OrderHom P.L (Carrier P.d₀.τ P.d₀.P) P.hL _ :=
  letI := P.hL
  (smallNodes P.d₀.τ P.d₀.υ P.d₀.φ P.d₀.f P.d₀.rooms).comp P.r

/-- Bundled resolution-side inputs and their homology isomorphisms,
completely independent of both `ReadingSquare` and
`FullEnergyNormalOperators`. -/
structure ResolutionPackage where
  X₁ : TopCat.{0}
  Y₁ : TopCat.{0}
  P₁ : TopCat.{0}
  Q₁ : TopCat.{0}
  τ₁ : X₁ ⟶ X₁
  υ₁ : Y₁ ⟶ Y₁
  φ₁ : X₁ ⟶ Y₁
  L : Type
  hL : Preorder L
  W : Type
  hW : Preorder W
  N : @OrderHom L (Carrier τ₁ Q₁) hL _
  A : @OrderHom L (Carrier τ₁ P₁) hL _
  B₁ : @OrderHom W (Carrier υ₁ Q₁) hW _
  s : @OrderHom L W hL hW
  srcA : ∀ i, MapsTo (𝟙 X₁) (N i).val.1 (A i).val.1
  comm₁ : τ₁ ≫ 𝟙 X₁ = 𝟙 X₁ ≫ τ₁
  dst : ∀ i, MapsTo φ₁ (N i).val.1 (B₁ (s i)).val.1
  comm₂ : τ₁ ≫ φ₁ = φ₁ ≫ υ₁
  big : ∀ i, MapsTo (𝟙 Q₁) (B₁ (s i)).val.2 (N i).val.2
  sameArea : ∀ i, (B₁ (s i)).val.2 = (N i).val.2
  bound : ℕ
  hsIso : ∀ k : ℕ, letI := hL; IsIso (HomologicalComplex.homologyMap
    (NestedResolutionMaps.totalMap τ₁ τ₁ N A OrderHom.id (𝟙 X₁) srcA comm₁) k)
  hlIso : ∀ k : ℕ, k ≤ bound → letI := hL; letI := hW; IsIso (HomologicalComplex.homologyMap
    (NestedResolutionMaps.totalMap τ₁ υ₁ N B₁ s φ₁ dst comm₂) k)

def ResolutionPackage.ofResolutions
    {X₁ Y₁ P₁ Q₁ : TopCat.{0}} {τ₁ : X₁ ⟶ X₁} {υ₁ : Y₁ ⟶ Y₁} {φ₁ : X₁ ⟶ Y₁}
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    {N : @OrderHom L (Carrier τ₁ Q₁) hL _}
    {A : @OrderHom L (Carrier τ₁ P₁) hL _}
    {B₁ : @OrderHom W (Carrier υ₁ Q₁) hW _}
    {s : @OrderHom L W hL hW}
    {srcA : ∀ i, MapsTo (𝟙 X₁) (N i).val.1 (A i).val.1}
    {comm₁ : τ₁ ≫ 𝟙 X₁ = 𝟙 X₁ ≫ τ₁}
    {dst : ∀ i, MapsTo φ₁ (N i).val.1 (B₁ (s i)).val.1}
    {comm₂ : τ₁ ≫ φ₁ = φ₁ ≫ υ₁}
    {bound : ℕ}
    (hsIso : ∀ k : ℕ, letI := hL; IsIso (HomologicalComplex.homologyMap
      (NestedResolutionMaps.totalMap τ₁ τ₁ N A OrderHom.id (𝟙 X₁) srcA comm₁) k))
    (hlIso : ∀ k : ℕ, k ≤ bound → letI := hL; letI := hW; IsIso (HomologicalComplex.homologyMap
      (NestedResolutionMaps.totalMap τ₁ υ₁ N B₁ s φ₁ dst comm₂) k))
    (big : ∀ i, MapsTo (𝟙 Q₁) (B₁ (s i)).val.2 (N i).val.2)
    (sameArea : ∀ i, (B₁ (s i)).val.2 = (N i).val.2) : ResolutionPackage :=
  ⟨X₁, Y₁, P₁, Q₁, τ₁, υ₁, φ₁, L, hL, W, hW, N, A, B₁, s, srcA, comm₁, dst, comm₂,
    big, sameArea, bound, hsIso, hlIso⟩

/-- Bundled large-side inputs for the linked Thom comparison, completely
independent of any `ReadingSquare`. -/
structure LargeSidePackage where
  Y₂ : TopCat.{0}
  Q₂ : TopCat.{0}
  υ₂ : Y₂ ⟶ Y₂
  H₂ : Set Q₂
  q₂ : Y₂ ⟶ Q₂
  c : ℕ
  v₂ : (y : Y₂) → costalk H₂ (q₂ y) c
  W : Type
  hW : Preorder W
  B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _
  nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)
  Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) c (region υ₂ H₂ (B₂ w))
  rightReads : Calibrated υ₂ H₂ q₂ c v₂ B₂ nb Eb
  involB : ∀ y, υ₂ (υ₂ y) = y
  freeB : ∀ y, υ₂ y ≠ y
  edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
    Comparison (upperEdge υ₂ H₂ B₂ Eb h) (lowerEdge υ₂ H₂ B₂ Eb h)
  offB : ∀ w (k : ℕ), c < k → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) k)

def LargeSidePackage.ofCalibrated {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {c : ℕ} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) c}
    {W : Type} {hW : Preorder W}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) c (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ c v₂ B₂ nb Eb)
    (involB : ∀ y, υ₂ (υ₂ y) = y) (freeB : ∀ y, υ₂ y ≠ y)
    (edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
      Comparison (upperEdge υ₂ H₂ B₂ Eb h) (lowerEdge υ₂ H₂ B₂ Eb h))
    (offB : ∀ w (k : ℕ), c < k → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) k)) :
    LargeSidePackage :=
  ⟨Y₂, Q₂, υ₂, H₂, q₂, c, v₂, W, hW, B₂, nb, Eb, rightReads, involB, freeB, edgeB, offB⟩

def LargeSidePackage.thomMap (Q : LargeSidePackage) :=
  largeThomMapOfCalibrated Q.rightReads Q.involB Q.freeB Q.edgeB Q.offB

/-- Opaque propositional link connecting a `SmallSidePackage` to a
`ResolutionPackage`. -/
structure SmallResLink (P : SmallSidePackage) (R : ResolutionPackage) : Prop where
  hX : P.d₀.X = R.X₁
  hY : P.d₀.Y = R.Y₁
  hP : P.d₀.P = R.P₁
  hQ : P.d₀.Q = R.Q₁
  hτ : HEq P.d₀.τ R.τ₁
  hυ : HEq P.d₀.υ R.υ₁
  hφ : HEq P.d₀.φ R.φ₁
  hL : P.L = R.L
  hPreL : HEq P.hL R.hL
  hA : HEq P.smallCarrier R.A
  largeInN : ∀ (l : P.L) (l' : R.L), HEq l l' →
    ∀ (q : P.d₀.Q) (q' : R.Q₁), HEq q q' →
      q ∈ (largeNodes P.d₀.τ P.d₀.υ P.d₀.φ P.d₀.f P.d₀.rooms (P.r l)).val.2 →
      q' ∈ (R.N l').val.2

/-- Opaque propositional link connecting a `SmallSidePackage` and
`ResolutionPackage` to a `LargeSidePackage`. -/
structure ResLargeLink (P : SmallSidePackage) (R : ResolutionPackage) (Q : LargeSidePackage) : Prop where
  hc : P.d₀.k = Q.c
  hY : P.d₀.Y = Q.Y₂
  hQ : P.d₀.Q = Q.Q₂
  hυ : HEq P.d₀.υ Q.υ₂
  hH : HEq P.d₀.H Q.H₂
  hq : HEq P.d₀.q Q.q₂
  hv : HEq P.d₀.v Q.v₂
  hW : R.W = Q.W
  hPreW : HEq R.hW Q.hW
  hB : HEq R.B₁ Q.B₂

/-- Low-parameter Thom comparison: 9 arguments total, zero `ReadingSquare`,
resolution `totalMap`, or `FullEnergyNormalOperators` unfolding at the
call site. -/
theorem retained_of_packages (P : SmallSidePackage) (R : ResolutionPackage) (Q : LargeSidePackage)
    (K₁ : SmallResLink P R) (K₂ : ResLargeLink P R Q) (k : ℕ) (hk : k ≤ R.bound)
    (smallIso : IsIso (HomologicalComplex.homologyMap P.thomMap k))
    (largeIso : IsIso (HomologicalComplex.homologyMap Q.thomMap k)) :
    IsIso ((LocalRelativeHomology.integral (P.d₀.k + k)).map P.ambientPair) := by
  rcases P with ⟨d₀, readsA, L, hL, r, offA⟩
  rcases R with ⟨X₁, Y₁, P₁, Q₁, τ₁, υ₁, φ₁, L', hL', W', hW', N, A, B₁, s, srcA, comm₁, dst, comm₂, big, sameArea, bound, hsIso, hlIso⟩
  rcases Q with ⟨Y₂, Q₂, υ₂, H₂, q₂, c, v₂, W, hW, B₂, nb, Eb, rightReads, involB, freeB, edgeB, offB⟩
  rcases K₁ with ⟨hX, hY₁, hP₁, hQ₁, hτ₁, hυ₁, hφ₁, hL_eq, hPreL, hA, largeInN⟩
  rcases K₂ with ⟨hc, hY₂, hQ₂, hυ₂, hH, hq, hv, hW_eq, hPreW, hB⟩
  dsimp only [SmallSidePackage.thomMap, SmallSidePackage.ambientPair,
    SmallSidePackage.smallCarrier, LargeSidePackage.thomMap] at *
  cases hX; cases hY₁; cases hP₁; cases hQ₁; cases hL_eq; cases hW_eq; cases hc
  cases hτ₁; cases hυ₁; cases hφ₁; cases hPreL; cases hPreW
  letI := hL
  have hAeq : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r = A := eq_of_heq hA
  exact retainedOfBridgedReadingSquare readsA ⟨hY₂, hQ₂, hυ₂, hH, hq, hv⟩
    r s hB rightReads involB freeB N A hAeq srcA comm₁ dst comm₂
    (fun i q hq => largeInN i i HEq.rfl q q HEq.rfl hq) big sameArea
    edgeB offA offB k (hsIso k) smallIso (hlIso k hk) largeIso

end CriticalEmbedding.Coefficients.NestedEvaluationVertices
