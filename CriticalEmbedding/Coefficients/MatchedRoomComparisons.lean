import CriticalEmbedding.Coefficients.CostalkVertexOperators
import CriticalEmbedding.Coefficients.OrientationTotalPullback
import CriticalEmbedding.Coefficients.RealizedRoomReadings

/-! The two primitive signs and the readings on a fixed rectangle determine
the vertex comparison without a choice of global orientation. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.MatchedRoomComparisons

open Set Function Filter
open scoped Topology Classical
open CategoryTheory CategoryTheory.Limits NormalHomologyCostalk LocalRelativeHomology
  SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts
  SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone
  SingularSubdivision.Realization

private theorem negativeCoefficient {I : Type*} (L : I → Type*) [grp : ∀ i,AddCommGroup (L i)]
    {A : Type*} [AddCommGroup A] {i j : I} (h : i = j) (e : L j ≃+ A) (x y : L i)
    (eq : x = -y) :
    e (Eq.ndrec (motive := L) x h) = -e (Eq.ndrec (motive := L) y h) := by
  cases h
  exact (congrArg e eq).trans (map_neg e y)

section CalibrationCover

open IntegralOrientationCover

-- Prove the sign before specializing the mark and its costalk subgroup.
theorem calibrationSign {B X I : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    (T : Atlas (ι := I) L) (p : B → X) (ξ : ∀ t, L (p t) ≃+ N t)
    (w : Atlas.PullbackTotal T p) :
    let read : (u : Atlas.PullbackTotal T p) → N u.val.1 := fun u =>
      ξ u.val.1 (Eq.ndrec (motive := L) (T.primitive u.val.2).val u.property.symm)
    read (Atlas.pullbackNeg T p w) = -read w :=
  negativeCoefficient L w.property.symm (ξ w.val.1)
    (T.primitive (T.deck w.val.2)).val (T.primitive w.val.2).val (T.deck_primitive w.val.2)

open FlagStarRows.ClosedIncidence NormalSlicePatches

theorem calibrationNear {P Y X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace X]
    {K₁ : P → Y} {v : P} {O : Set P} (coord : ResidualCoordinates K₁ v O)
    (A : Set P) (punctured : ∀ u∈coord.chart.source,u∈A ↔ (coord.chart u).2≠0) (i : RadiusPair coord)
    (e : OpenPartialHomeomorph P X) (W G : Set X) (kept : MapsTo e (neighborhood coord i).val W)
    (matchGood : ∀ u∈(neighborhood coord i).val,u∈A ↔ e u∈G)
    (w : W) (bad : w.val∉G) (here : w∈realized e W (neighborhood coord i).val) :
    realized e W (neighborhood coord i).val∈𝓝 w :=
  RealizedRoomReadings.near_rectangle coord A punctured e W
    ((Subtype.val : W → X) ⁻¹' G) i kept (fun u hu _ => (matchGood u hu).symm) w here bad

end CalibrationCover

theorem negativeAtRoom {P : Type} [TopologicalSpace P] {G : Set P} {p : P} {k : ℕ}
    {x y : costalk G p k} (h : x = -y) (U : Neighborhood p) : x.val U = -y.val U :=
  congrArg (fun t : costalk G p k => t.val U) h

-- Pull the equality back on the same pair of rooms. Once the square is
-- known, no further comparison between the two germs is necessary.
theorem locallyFromRoomSquare {X Y : TopCat.{0}} {P Q : TopPair.{0}}
    (k : ℕ) (f : P ⟶ Q) (g : X ⟶ Y)
    (v : X → NormalChains.Group P k) (w : Y → NormalChains.Group Q k)
    (square : ∀ x, (integral k).map f (v x) = w (g x))
    (iso : IsIso ((integral k).map f))
    (fixed : ∀ y, ∀ᶠ z in 𝓝 y, w z = w y)
    (x : X) : ∀ᶠ u in 𝓝 x, v u = v x := by
  letI : IsIso ((integral k).map f) := iso
  have inject : Injective ((integral k).map f) :=
    (ModuleCat.mono_iff_injective ((integral k).map f)).mp inferInstance
  have nearMap : Tendsto g (𝓝 x) (𝓝 (g x)) := g.hom.continuous.continuousAt
  have nearImage : ∀ᶠ u in 𝓝 x, w (g u) = w (g x) :=
    nearMap.eventually (fixed (g x))
  exact nearImage.mono fun u hu => inject ((square u).trans (hu.trans (square x).symm))

section Entries

variable {X P : TopCat.{0}} (τ : X ⟶ X) (G : Set P) (proj : X ⟶ P) (k : ℕ)
  (primitive : (x : X) → costalk G (proj x) k) {I : Type*} [Preorder I]
  (N : I →o Carrier τ P) (inside : ∀ i (x : (N i).val.1),(N i).val.2 ∈ 𝓝 (proj x.val))

local notation:max "readAt" i:arg => (fun x : ↥((N i).val.1 : Set X) =>
  CostalkFlagProducts.value G proj k primitive (Subtype.val x) (Prod.snd (Subtype.val (N i))) (inside i x))
local notation:max "flipAtRoom" i:arg =>
  SignedSubspaceChains.deck τ (Prod.fst (Subtype.val (N i))) (Subtype.property (N i))

variable (number : ∀ i, NormalChains.Group (region τ G (N i)) k ≃+ ℤ)
  (fixed : ∀ i (x : (N i).val.1),∀ᶠ y in 𝓝 x,
    CostalkFlagProducts.value G proj k primitive y.val (N i).val.2 (inside i y) =
    CostalkFlagProducts.value G proj k primitive x.val (N i).val.2 (inside i x))
  (opposite : ∀ i (x : (N i).val.1),
    CostalkFlagProducts.value G proj k primitive (τ x.val) (N i).val.2
      (inside i (SignedSubspaceChains.deck τ (N i).val.1 (N i).property x)) =
    -CostalkFlagProducts.value G proj k primitive x.val (N i).val.2 (inside i x))

include fixed opposite in
def roomEntry (i : I) : Operator (flipAtRoom i) k (region τ G (N i)) :=
  CostalkVertexOperators.fromValues (P := region τ G (N i)) (c := k)
    (flipAtRoom i) (number i) (readAt i)
    (CostalkVertexOperators.continuous_number (P := region τ G (N i)) (c := k)
      (X := TopCat.of (N i).val.1) (readAt i) (fixed i) (number i)) (opposite i)

theorem roomEntriesRead :
    Calibrated τ G proj k primitive N inside (roomEntry τ G proj k primitive N inside number fixed opposite) :=
  fun i σ => CostalkVertexOperators.fromValues_read (P := region τ G (N i)) (c := k)
    (flipAtRoom i) (number i) (readAt i)
    (CostalkVertexOperators.continuous_number (P := region τ G (N i)) (c := k)
      (X := TopCat.of (N i).val.1) (readAt i) (fixed i) (number i)) (opposite i) σ

end Entries

def compareRoomEntries {X Y : TopCat.{0}} {P Q : TopPair.{0}} {k : ℕ}
    {τ : X ⟶ X} {υ : Y ⟶ Y} (f : P ⟶ Q) (g : X ⟶ Y) (comm : τ ≫ g = g ≫ υ)
    (A : Operator τ k P) (B : Operator υ k Q)
    (v : X → NormalChains.Group P k) (w : Y → NormalChains.Group Q k)
    (left : ∀ σ : Simplex X 0, NormalChains.classOf P k (atVertex A σ) = v (vertexPoint σ))
    (right : ∀ σ : Simplex Y 0, NormalChains.classOf Q k (atVertex B σ) = w (vertexPoint σ))
    (matchesAt : ∀ x, (integral k).map f (v x) = w (g x))
    (square : ∀ x, τ (τ x) = x) (free : ∀ x, τ x ≠ x)
    (off : ∀ j : ℕ, k < j → IsZero (NormalChains.Group Q j)) :
    Comparison (move f A) (NormalThomCoverCone.pull g comm B) := by
  refine of_classes (move f A) (NormalThomCoverCone.pull g comm B)
    (TopCat.ext square) free ?_ (fun j => off (k+j+1) (by omega))
  intro σ
  rw [move_vertex,pull_vertex,left,right]
  have postEq : vertexPoint (post g σ) = g (vertexPoint σ) := by
    simp only [vertexPoint,post_map] <;> rfl
  exact (matchesAt (vertexPoint σ)).trans (congrArg w postEq.symm)

#print axioms calibrationSign
#print axioms calibrationNear
#print axioms negativeAtRoom
#print axioms locallyFromRoomSquare
#print axioms roomEntry
#print axioms roomEntriesRead
#print axioms compareRoomEntries

end CriticalEmbedding.Coefficients.MatchedRoomComparisons
