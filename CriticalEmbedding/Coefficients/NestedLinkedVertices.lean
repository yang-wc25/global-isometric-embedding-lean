import CriticalEmbedding.Coefficients.NestedLinkedEvaluation

/-!
# Vertex comparison over a larger target room

A label in the common refinement uses the small source sheet and the
large target neighborhood. The calibration is transported at the actual
point of the lifted sheet, even if the full room is strictly larger
than the room used to construct the small calibration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace CriticalEmbedding.Coefficients.NestedEvaluationVertices

open CategoryTheory CategoryTheory.Limits Set Function Filter
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison NormalHomologyCostalk
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts SingularSubdivision.Realization
  SignedNormalTotalHomotopy
open scoped Topology

/-- Inputs are the two independently calibrated families and their
pointwise change of parameters, before any chain comparison. -/
structure LinkedCalibration (I J W : Type) [Preorder I] [Preorder J] [Preorder W] where
  X : TopCat.{0}
  Y : TopCat.{0}
  P : TopCat.{0}
  M : TopCat.{0}
  τ : X ⟶ X
  υ : Y ⟶ Y
  U : Set P
  G : Set M
  A : J →o Carrier τ P
  B : W →o Carrier υ M
  r : I →o J
  s : I →o W
  φ : X ⟶ Y
  inc : P ⟶ M
  good : MapsTo inc U G
  commute : τ ≫ φ = φ ≫ υ
  sends : ∀ i, MapsTo φ (A (r i)).val.1 (B (s i)).val.1
  lands : ∀ i, MapsTo inc (A (r i)).val.2 (B (s i)).val.2
  invol : ∀ x, τ (τ x) = x
  free : ∀ x, τ x ≠ x
  c : ℕ
  p : X ⟶ P
  q : Y ⟶ M
  a : (x : X) → costalk U (p x) c
  b : (y : Y) → costalk G (q y) c
  na : ∀ j (x : (A j).val.1), (A j).val.2 ∈ 𝓝 (p x.val)
  nb : ∀ j (y : (B j).val.1), (B j).val.2 ∈ 𝓝 (q y.val)
  left : ∀ j, Operator (SignedSubspaceChains.deck τ (A j).val.1 (A j).property) c (region τ U (A j))
  right : ∀ j, Operator (SignedSubspaceChains.deck υ (B j).val.1 (B j).property) c (region υ G (B j))
  leftReads : Calibrated τ U p c a A na left
  rightReads : Calibrated υ G q c b B nb right
  changeRoom : ∀ j (V : Set M) (h : MapsTo inc (A j).val.2 V) (x : (A j).val.1)
      (hx : V ∈ 𝓝 (q (φ x.val))),
    (integral c).map (NormalSlicePatches.onPatch
      (X:=P) (Y:=M) (G:=U) (H:=G) (U:=(A j).val.2) (V:=V) inc.hom good h)
        (CostalkFlagProducts.value U p c a x.val (A j).val.2 (na j x)) =
      CostalkFlagProducts.value G q c b (φ x.val) V hx
  off : ∀ j (k : ℕ), c<k → IsZero (NormalChains.Group (region υ G (B j)) k)

namespace LinkedCalibration

variable {I J W : Type} [Preorder I] [Preorder J] [Preorder W] (d : LinkedCalibration I J W)

/-- Use the source support of the first system and the parameter
support of the second one, with the actual inclusion order. -/
def nodes : I →o Carrier d.τ d.M where
  toFun i := ⟨((d.A (d.r i)).val.1,(d.B (d.s i)).val.2),(d.A (d.r i)).property⟩
  monotone' _ _ h := ⟨(d.A.monotone (d.r.monotone h)).1,(d.B.monotone (d.s.monotone h)).2⟩

private theorem firstId : d.τ ≫ 𝟙 d.X = 𝟙 d.X ≫ d.τ := TopCat.ext fun _ => rfl
private theorem preserves : MapsTo (𝟙 d.M) d.G d.G := fun _ h => h
private theorem sourceAt (i : I) : MapsTo (𝟙 d.X) (d.nodes i).val.1 (d.A (d.r i)).val.1 :=
  fun _ h => h
private theorem targetAt (i : I) : MapsTo (𝟙 d.M) (d.B (d.s i)).val.2 (d.nodes i).val.2 :=
  fun _ h => h

local notation "v₁" => onCover d.τ d.nodes d.τ d.A d.r (𝟙 d.X) d.sourceAt
local notation "v₂" => onCover d.τ d.nodes d.υ d.B d.s d.φ d.sends
local notation "comm₁" => onCover_deck d.τ d.nodes d.τ d.A d.r (𝟙 d.X) d.firstId d.sourceAt
local notation "comm₂" => onCover_deck d.τ d.nodes d.υ d.B d.s d.φ d.commute d.sends
local notation "p₁" => parameterArrow d.τ d.G d.nodes d.τ d.U d.A d.r d.inc d.good d.lands
local notation "p₂" => parameterArrow d.τ d.G d.nodes d.υ d.G d.B d.s (𝟙 d.M) d.preserves d.targetAt

abbrev smallPull (i : I) :=
  NormalThomCoverCone.pull (c:=d.c) (v₁ i) (comm₁ i) (move (p₁ i) (d.left (d.r i)))

abbrev fullPull (i : I) :=
  NormalThomCoverCone.pull (c:=d.c) (v₂ i) (comm₂ i) (move (p₂ i) (d.right (d.s i)))

abbrev readSmall (i : I) (x : (d.A (d.r i)).val.1) :=
  CostalkFlagProducts.value d.U d.p d.c d.a x.val (d.A (d.r i)).val.2 (d.na (d.r i) x)

abbrev readFull (i : I) (y : (d.B (d.s i)).val.1) :=
  CostalkFlagProducts.value d.G d.q d.c d.b y.val (d.B (d.s i)).val.2 (d.nb (d.s i) y)

/-- The full label determines the neighborhood where the image is read. -/
theorem value_square (i : I) (x : (d.nodes i).val.1) :
    (integral d.c).map (p₁ i) (d.readSmall i (v₁ i x)) = d.readFull i (v₂ i x) :=
  d.changeRoom (d.r i) (d.B (d.s i)).val.2 (d.lands i) (v₁ i x) (d.nb (d.s i) (v₂ i x))

theorem vertex_read (i : I) (σ : Simplex (TopCat.of (d.nodes i).val.1) 0) :
    classOf _ d.c (atVertex (d.smallPull i) σ) = classOf _ d.c (atVertex (d.fullPull i) σ) :=
  evaluationAtVertex (c:=d.c)
    (X:=TopCat.of (d.nodes i).val.1) (Y:=TopCat.of (d.A (d.r i)).val.1)
    (Z:=TopCat.of (d.B (d.s i)).val.1) (P:=region d.τ d.U (d.A (d.r i)))
    (Q:=region d.τ d.G (d.nodes i))
    (v₁ i) (v₂ i) (comm₁ i) (comm₂ i) (p₁ i) (p₂ i) (TopCat.ext fun _ => rfl)
    (d.left (d.r i)) (d.right (d.s i)) (d.readSmall i) (d.readFull i)
    (d.leftReads (d.r i)) (d.rightReads (d.s i)) (d.value_square i) σ

def vertex (i : I) : Comparison (d.smallPull i) (d.fullPull i) :=
  SignedNormalChainComparison.of_classes (d.smallPull i) (d.fullPull i)
    (TopCat.ext fun x => Subtype.ext (d.invol x.val))
    (fun x eq => d.free x.val (congrArg Subtype.val eq)) (d.vertex_read i)
    (fun j => d.off (d.s i) (d.c+j+1) (Nat.lt_succ_of_le (Nat.le_add_right d.c j)))

/-- Both face formulas are for the calibrated operators themselves. -/
def chainSquare
    (small : NestedFlagHomotopies.System d.τ d.U d.A d.c)
    (large : NestedFlagHomotopies.System d.υ d.G d.B d.c)
    (va : ∀ k (v : Flag J 0), small.value 0 k (d.c+k) rfl v =
      ModuleCat.ofHom ((d.left (v 0)).value k))
    (vb : ∀ k (v : Flag W 0), large.value 0 k (d.c+k) rfl v =
      ModuleCat.ofHom ((d.right (v 0)).value k)) :=
  linkedEvaluationSquare (c:=d.c) d.τ d.υ d.G d.U d.nodes d.A d.B d.r d.s d.φ d.firstId
    d.commute d.inc d.good d.preserves d.sourceAt d.sends d.lands d.targetAt d.invol d.free
    (fun i => d.off (d.s i)) small large d.left d.right va vb d.vertex

#print axioms value_square
#print axioms vertex_read
#print axioms vertex
#print axioms chainSquare

end LinkedCalibration
end CriticalEmbedding.Coefficients.NestedEvaluationVertices
