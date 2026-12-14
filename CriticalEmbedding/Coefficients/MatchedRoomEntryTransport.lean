import CriticalEmbedding.Coefficients.MatchedRoomComparisons
import CriticalEmbedding.Coefficients.MatchedNormalCarriers

/-! Evaluate the sign on one fixed neighborhood and use the same inclusion
of pairs for the constancy and chain comparison of the two room readings. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace CriticalEmbedding.Coefficients.MatchedRoomEntryTransport

open Set Filter CategoryTheory CategoryTheory.Limits
open NormalHomologyCostalk LocalRelativeHomology SignedSubspaceChains NestedNormalFlags
  CostalkFlagProducts MatchedNormalCarriers MatchedRoomComparisons
  SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone
open scoped Topology Classical

-- Transport only the group at a point. The same open set is used on
-- both sides, and the two neighborhood proofs are immaterial.
private theorem evaluateNegative {P : Type} [TopologicalSpace P] (G : Set P) (k : ℕ)
    {a b : P} (x : costalk G a k) (y : costalk G b k) (h : a = b)
    (neg : Eq.ndrec (motive := fun t => ↥(costalk G t k)) x h = -y)
    (U : Set P) (ha : U ∈ 𝓝 a) (hb : U ∈ 𝓝 b) :
    x.val ⟨U,ha⟩ = -y.val ⟨U,hb⟩ := by
  cases h
  exact negativeAtRoom neg ⟨U,ha⟩

section Read

variable {X P : TopCat.{0}} (τ : X ⟶ X) (G : Set P) (p : X ⟶ P) (k : ℕ)
  (u : (x : X) → costalk G (p x) k) {I : Type*} [Preorder I]
  (N : I →o Carrier τ P)
  (inside : ∀ i (w : (N i).val.1), (N i).val.2 ∈ 𝓝 (p w.val))

abbrev roomValue (i : I) (w : (N i).val.1) : localGroup G (N i).val.2 k :=
  CostalkFlagProducts.value G p k u w.val (N i).val.2 (inside i w)

theorem deckValue (sameFoot : ∀ x, p (τ x) = p x)
    (anti : ∀ x, Eq.ndrec (motive := fun t => ↥(costalk G t k)) (u (τ x)) (sameFoot x) = -u x)
    (i : I) (w : (N i).val.1) :
    roomValue τ G p k u N inside i (deck τ (N i).val.1 (N i).property w) =
      -roomValue τ G p k u N inside i w :=
  evaluateNegative G k (u (τ w.val)) (u w.val) (sameFoot w.val) (anti w.val) (N i).val.2
    (inside i (deck τ (N i).val.1 (N i).property w)) (inside i w)

end Read

section Matched

variable {X Y P Q : TopCat.{0}} {J : Type*}
  (τ : X ⟶ X) (υ : Y ⟶ Y) (φ : X ⟶ Y) (f : P ⟶ Q)
  (rooms : J → Rooms τ υ φ f) (G : Set P) (H : Set Q) (pres : MapsTo f G H)
  (p : X ⟶ P) (q : Y ⟶ Q) (k : ℕ)
  (u : (x : X) → costalk G (p x) k) (v : (y : Y) → costalk H (q y) k)

local notation "K" => MatchedNormalCarriers.Index τ υ φ f rooms
local notation "A" => smallNodes τ υ φ f rooms
local notation "B" => largeNodes τ υ φ f rooms
local notation "leftMap" => enterSmall τ υ φ f rooms G H pres
local notation "rightMap" => enterLarge τ υ φ f rooms

variable
  (nearA : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (w : (smallNodes τ υ φ f rooms i).val.1), (smallNodes τ υ φ f rooms i).val.2 ∈ 𝓝 (p w.val))
  (nearB : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (w : (largeNodes τ υ φ f rooms i).val.1), (largeNodes τ υ φ f rooms i).val.2 ∈ 𝓝 (q w.val))

local notation "sourceValue" => roomValue τ G p k u A nearA
local notation "targetValue" => roomValue υ H q k v B nearB

theorem inheritConstancy
    (square : ∀ (i : K) (w : (A i).val.1),
      (integral k).map (leftMap i) (sourceValue i w) = targetValue i (rightMap i w))
    (iso : ∀ i : K, IsIso ((integral k).map (leftMap i)))
    (fixed : ∀ (i : K) (w : (B i).val.1), ∀ᶠ z in 𝓝 w, targetValue i z = targetValue i w)
    (i : K) (w : (A i).val.1) : ∀ᶠ z in 𝓝 w, sourceValue i z = sourceValue i w :=
  locallyFromRoomSquare (X := TopCat.of (A i).val.1) (Y := TopCat.of (B i).val.1)
    (P := region τ G (A i)) (Q := region υ H (B i)) k (leftMap i) (rightMap i)
    (sourceValue i) (targetValue i) (square i) (iso i) (fixed i) w

local notation:max "dA" i:arg => deck τ (A i).val.1 (A i).property
local notation:max "dB" i:arg => deck υ (B i).val.1 (B i).property

def compareAtRoom
    (square : ∀ (i : K) (w : (A i).val.1),
      (integral k).map (leftMap i) (sourceValue i w) = targetValue i (rightMap i w))
    (equiv : τ ≫ φ = φ ≫ υ)
    (small : (i : K) → Operator (dA i) k (region τ G (A i)))
    (large : (i : K) → Operator (dB i) k (region υ H (B i)))
    (smallRead : Calibrated τ G p k u A nearA small)
    (largeRead : Calibrated υ H q k v B nearB large)
    (round : ∀ x, τ (τ x) = x) (free : ∀ x, τ x ≠ x)
    (off : ∀ (i : K) (j : ℕ), k < j → IsZero (NormalChains.Group (region υ H (B i)) j))
    (i : K) : Comparison (move (leftMap i) (small i))
      (NormalThomCoverCone.pull (rightMap i) (enter_commutes τ υ φ f rooms equiv i) (large i)) :=
  compareRoomEntries (X := TopCat.of (A i).val.1) (Y := TopCat.of (B i).val.1)
    (P := region τ G (A i)) (Q := region υ H (B i))
    («τ» := dA i) («υ» := dB i) (k := k) (leftMap i) (rightMap i) (enter_commutes τ υ φ f rooms equiv i)
    (small i) (large i) (sourceValue i) (targetValue i)
    (smallRead i) (largeRead i) (square i)
    (fun w => Subtype.ext (round w.val))
    (fun w eq => free w.val (congrArg Subtype.val eq)) (off i)

end Matched

#print axioms roomValue
#print axioms deckValue
#print axioms inheritConstancy
#print axioms compareAtRoom

end CriticalEmbedding.Coefficients.MatchedRoomEntryTransport
