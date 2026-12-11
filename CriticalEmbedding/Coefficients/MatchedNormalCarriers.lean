import CriticalEmbedding.Coefficients.NestedFlagTransport

/-! Paired carriers of a map on parameter pairs and their marked
covers. A mixed flag always starts on the original small cover and
ends in a rectangle of the original large pair. The two independent
endpoint filtrations are evaluated there. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.MatchedNormalCarriers

open CategoryTheory CategoryTheory.Limits Set Function
open NestedNormalFlags NestedFlagHomotopies NestedFlagTransport NormalChains
  SignedSubspaceChains SignedNormalChainComparison OriginalNormalProductComparison
  NormalThomCoverCone
open scoped Classical

variable {X Y M P : TopCat.{0}} (τ : X ⟶ X) (υ : Y ⟶ Y) (φ : X ⟶ Y) (f : M ⟶ P)

structure Rooms where
  small : Carrier τ M
  large : Carrier υ P
  cover_maps : MapsTo φ small.val.1 large.val.1
  parameter_maps : MapsTo f small.val.2 large.val.2

variable {I : Type*} (rooms : I → Rooms τ υ φ f)

/-- Different parameterizations may present the same two underlying
sets. The preorder records exactly the inclusions needed for faces. -/
def Index (data : I → Rooms τ υ φ f) := I

local notation "K" => Index τ υ φ f rooms
instance : Preorder K := Preorder.lift fun i : K => ((rooms i).small,(rooms i).large)

section Flags

def smallNodes : K →o Carrier τ M := ⟨fun i => (rooms i).small,fun _ _ ij => ij.1⟩

def largeNodes : K →o Carrier υ P := ⟨fun i => (rooms i).large,fun _ _ ij => ij.2⟩

def mixedNodes : K →o Carrier τ P where
  toFun i := ⟨((rooms i).small.val.1,(rooms i).large.val.2),(rooms i).small.property⟩
  monotone' _ _ ij := ⟨ij.1.1,ij.2.2⟩

local notation "A" => smallNodes τ υ φ f rooms
local notation "B" => largeNodes τ υ φ f rooms
local notation "N" => mixedNodes τ υ φ f rooms
local notation "hI" => (OrderHom.id : K →o K)

variable («G» : Set M) (U : Set P) (good : MapsTo f «G» U) (equiv : τ ≫ φ=φ ≫ υ) {c : ℕ}

local notation "left" => along τ U N τ «G» A hI (𝟙 X) (by simp only [Category.comp_id,Category.id_comp]) f good
  (fun _ => fun _ h => h) (fun i => (rooms i).parameter_maps)
local notation "right" => along τ U N υ U B hI φ equiv (𝟙 P) (fun _ h => h)
  (fun i => (rooms i).cover_maps) (fun _ => fun _ h => h)

def enterSmall (i : I) : region τ «G» (A i) ⟶ region τ U (N i) :=
  parameterArrow τ U N τ «G» A hI f good (fun i => (rooms i).parameter_maps) i

def enterLarge (i : I) : TopCat.of (N i).val.1 ⟶ TopCat.of (B i).val.1 :=
  onCover τ N υ B hI φ (fun i => (rooms i).cover_maps) i

include equiv in
theorem enter_commutes (i : I) :
    deck τ (N i).val.1 (N i).property ≫ enterLarge τ υ φ f rooms i=
      enterLarge τ υ φ f rooms i ≫ deck υ (B i).val.1 (B i).property :=
  onCover_deck τ N υ B hI φ equiv (fun i => (rooms i).cover_maps) i

variable (E : (i : I) → Operator (deck τ ((smallNodes τ υ φ f rooms) i).val.1 ((smallNodes τ υ φ f rooms) i).property) c (region τ «G» ((smallNodes τ υ φ f rooms) i)))
  (F : (i : I) → Operator (deck υ ((largeNodes τ υ φ f rooms) i).val.1 ((largeNodes τ υ φ f rooms) i).property) c (region υ U ((largeNodes τ υ φ f rooms) i)))

local notation "e₁" => enterSmall τ υ φ f rooms «G» U good
local notation "e₂" => enterLarge τ υ φ f rooms
local notation "ed" => enter_commutes τ υ φ f rooms equiv
local notation "leftOp" => (fun i => move (e₁ i) (E i))
local notation "rightOp" => (fun i => pull (e₂ i) (ed i) (F i))

variable (smallSystem : NestedFlagHomotopies.System τ «G» (smallNodes τ υ φ f rooms) c) (largeSystem : NestedFlagHomotopies.System υ U (largeNodes τ υ φ f rooms) c)
  (sread : ∀ k (v : Flag (Index τ υ φ f rooms) 0),smallSystem.value 0 k (c+k) rfl v=ModuleCat.ofHom ((E (v 0)).value k))
  (lread : ∀ k (v : Flag (Index τ υ φ f rooms) 0),largeSystem.value 0 k (c+k) rfl v=ModuleCat.ofHom ((F (v 0)).value k))

include sread in
theorem source_read (k : ℕ) (v : Flag K 0) :
    (left smallSystem).value 0 k (c+k) rfl v=ModuleCat.ofHom ((leftOp (v 0)).value k) := by
  change _ ≫ smallSystem.value 0 k (c+k) rfl ((hI).comp v) ≫ _=_
  rw [sread]
  let j := A (v 0)
  have id : SignedChainComplex.mapComplex (deck τ j.val.1 j.property) (deck τ j.val.1 j.property)
      (𝟙 _) (by simp)=𝟙 (source τ j) :=
    SignedChainComplex.mapComplex_id _ _
  change (SignedChainComplex.mapComplex (deck τ j.val.1 j.property) (deck τ j.val.1 j.property)
    (𝟙 _) (by simp)).f k ≫ _ ≫ _=_
  rw [id,HomologicalComplex.id_f,Category.id_comp] <;> rfl

include lread in
theorem target_read (k : ℕ) (v : Flag K 0) :
    (right largeSystem).value 0 k (c+k) rfl v=ModuleCat.ofHom ((rightOp (v 0)).value k) := by
  change _ ≫ largeSystem.value 0 k (c+k) rfl ((hI).comp v) ≫ _=_
  rw [lread]
  let j := region τ U (N (v 0))
  change _ ≫ _ ≫ (SingularChainComparison.relativeMap (𝟙 j)).f (c+k)=_
  rw [NormalChains.relativeMap_id,HomologicalComplex.id_f,Category.comp_id] <;> rfl

variable (round : ∀ x,τ (τ x)=x) (free : ∀ x,τ x≠x)
  (off : ∀ (i : (Index τ υ φ f rooms)) (t : ℕ),c<t → IsZero (Group (region υ U ((largeNodes τ υ φ f rooms) i)) t))
  (vertex : ∀ i : (Index τ υ φ f rooms),Comparison (move (enterSmall τ υ φ f rooms «G» U good i) (E i)) (pull (enterLarge τ υ φ f rooms i) (enter_commutes τ υ φ f rooms equiv i) (F i)))

/-- This comparison retains every simplex operator of the two given
parameter filtrations. Only the mixed fillings are new. Each is paid
by the relative group of the last large rectangle. -/
def mixed := homotopies τ U N (left smallSystem) (right largeSystem) round free off leftOp rightOp
  (source_read τ υ φ f rooms «G» U good E smallSystem sread)
  (target_read τ υ φ f rooms U equiv F largeSystem lread) vertex

theorem mixed_zero (i : Flag K 0) (k : ℕ) :
    (mixed τ υ φ f rooms «G» U good equiv E F smallSystem largeSystem sread lread round free off vertex 0).hom
      k (c+k+1) rfl i=ModuleCat.ofHom ((vertex (i 0)).hom k) := rfl

end Flags

#print axioms mixed
#print axioms mixed_zero
end CriticalEmbedding.Coefficients.MatchedNormalCarriers
