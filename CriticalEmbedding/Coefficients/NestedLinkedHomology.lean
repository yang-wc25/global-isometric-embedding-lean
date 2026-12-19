import CriticalEmbedding.Coefficients.NestedLinkedVertices

/-!
# Homology of linked evaluations and the reindexed small system

Restricting the small filtration to the labels of the common resolution
can repeat a small room many times. Use the original calibration at each
such label. This constructs its edges, identifies both elected total maps,
and gives the square for the prescribed inclusion of pairs.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace CriticalEmbedding.Coefficients.NestedEvaluationVertices.LinkedCalibration

open CategoryTheory CategoryTheory.Limits Set Function
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison NormalHomologyCostalk
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts SingularSubdivision.Realization
  SignedNormalTotalHomotopy

variable {I J W : Type} [Preorder I] [Preorder J] [Preorder W] (d : LinkedCalibration I J W)

abbrev ambient := NestedEvaluationNaturality.ambientPair d.G d.U d.inc d.good

abbrev toSmall := NestedResolutionMaps.totalMap d.τ d.τ d.nodes d.A d.r (𝟙 d.X)
  (fun _ _ h => h) (TopCat.ext fun _ => rfl)

abbrev toLarge := NestedResolutionMaps.totalMap d.τ d.υ d.nodes d.B d.s d.φ d.sends d.commute

/-- Both systems use precisely the two calibrated operators at level zero. -/
structure Evaluations where
  small : NestedFlagHomotopies.System d.τ d.U d.A d.c
  large : NestedFlagHomotopies.System d.υ d.G d.B d.c
  firstSmall : ∀ k (v : Flag J 0),
    small.value 0 k (d.c+k) rfl v = ModuleCat.ofHom ((d.left (v 0)).value k)
  firstLarge : ∀ k (v : Flag W 0),
    large.value 0 k (d.c+k) rfl v = ModuleCat.ofHom ((d.right (v 0)).value k)

namespace Evaluations

variable {d} (e : d.Evaluations)

abbrev smallMap := SignedNormalTotals.systemMap d.τ d.U d.A e.small
abbrev largeMap := SignedNormalTotals.systemMap d.υ d.G d.B e.large

abbrev withPair (i : TopPair.ofSubset (X:=d.P) d.U ⟶ TopPair.ofSubset (X:=d.M) d.G) :=
  d.toSmall ≫ e.smallMap ≫ NormalCycleTruncation.pairMap (c:=d.c) i

abbrev direct := d.toLarge ≫ e.largeMap

def comparison : _root_.Homotopy (e.withPair d.ambient) e.direct :=
  d.chainSquare e.small e.large e.firstSmall e.firstLarge

abbrev agrees (k : ℕ) : Prop :=
  HomologicalComplex.homologyMap (e.withPair d.ambient) k = HomologicalComplex.homologyMap e.direct k

theorem homology (k : ℕ) : e.agrees k := e.comparison.homologyMap_eq k

abbrev agreesOn (i : TopPair.ofSubset (X:=d.P) d.U ⟶ TopPair.ofSubset (X:=d.M) d.G) (k : ℕ) : Prop :=
  HomologicalComplex.homologyMap d.toSmall k ≫ HomologicalComplex.homologyMap e.smallMap k ≫
    HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c:=d.c) i) k =
    HomologicalComplex.homologyMap d.toLarge k ≫ HomologicalComplex.homologyMap e.largeMap k

theorem homology_at (i : TopPair.ofSubset (X:=d.P) d.U ⟶ TopPair.ofSubset (X:=d.M) d.G)
    (eq : d.ambient = i) (k : ℕ) : e.agreesOn i k :=
  linkedEvaluationHomology (c:=d.c) d.ambient i eq d.toSmall e.smallMap d.toLarge e.largeMap k
    (e.homology k)

end Evaluations

/-- Reindex only the first calibration by the labels of the common
resolution. Its sheet and the target neighborhood remain unchanged. -/
def reindexed : LinkedCalibration I I W where
  X := d.X
  Y := d.Y
  P := d.P
  M := d.M
  τ := d.τ
  υ := d.υ
  U := d.U
  G := d.G
  A := d.A.comp d.r
  B := d.B
  r := OrderHom.id
  s := d.s
  φ := d.φ
  inc := d.inc
  good := d.good
  commute := d.commute
  sends := d.sends
  lands := d.lands
  invol := d.invol
  free := d.free
  c := d.c
  p := d.p
  q := d.q
  a := d.a
  b := d.b
  na := fun i => d.na (d.r i)
  nb := d.nb
  left := fun i => d.left (d.r i)
  right := d.right
  leftReads := fun i => d.leftReads (d.r i)
  rightReads := d.rightReads
  changeRoom := fun i => d.changeRoom (d.r i)
  off := d.off

theorem reindexed_nodes : d.reindexed.nodes = d.nodes := rfl

variable (offSmall : ∀ i (k : ℕ), d.c<k → IsZero (NormalChains.Group (region d.τ d.U (d.A (d.r i))) k))

def smallEdges := CostalkFlagProducts.edge d.τ d.U d.p d.c d.a d.reindexed.A
  d.reindexed.na d.reindexed.left d.reindexed.leftReads d.invol d.free offSmall

variable (involLarge : ∀ y, d.υ (d.υ y) = y) (freeLarge : ∀ y, d.υ y ≠ y)
  (edgesLarge : ∀ i j (h : i≤j), Comparison (upperEdge d.υ d.G d.B d.right h)
    (lowerEdge d.υ d.G d.B d.right h))

abbrev thomSmall := NestedThomEvaluation.chainMap d.τ d.U d.reindexed.A
  d.invol d.free d.reindexed.left (d.smallEdges offSmall) offSmall

abbrev thomLarge := NestedThomEvaluation.chainMap d.υ d.G d.B
  involLarge freeLarge d.right edgesLarge d.off

/-- Both legs use the elected Thom maps, with all faces above degree
zero supplied by the same flag constructions as the calibrations. -/
def thomComparison (i : TopPair.ofSubset (X:=d.P) d.U ⟶ TopPair.ofSubset (X:=d.M) d.G)
    (eq : d.ambient=i) :
    _root_.Homotopy
      (d.reindexed.toSmall ≫ d.thomSmall offSmall ≫ NormalCycleTruncation.pairMap (c:=d.c) i)
      (d.toLarge ≫ d.thomLarge involLarge freeLarge edgesLarge) := by
  subst i
  unfold thomSmall thomLarge
  rw [← SignedNormalTotals.elected_map, ← SignedNormalTotals.elected_map]
  exact d.reindexed.chainSquare
    (NestedFlagTransport.elected d.τ d.U d.reindexed.A d.invol d.free
      d.reindexed.left (d.smallEdges offSmall) offSmall)
    (NestedFlagTransport.elected d.υ d.G d.B involLarge freeLarge d.right edgesLarge d.off)
    (NestedFlagTransport.elected_vertex d.τ d.U d.reindexed.A d.invol d.free
      d.reindexed.left (d.smallEdges offSmall) offSmall)
    (NestedFlagTransport.elected_vertex d.υ d.G d.B involLarge freeLarge d.right edgesLarge d.off)

#print axioms Evaluations.comparison
#print axioms Evaluations.homology
#print axioms Evaluations.homology_at
#print axioms reindexed_nodes
#print axioms smallEdges
#print axioms thomComparison

end CriticalEmbedding.Coefficients.NestedEvaluationVertices.LinkedCalibration
