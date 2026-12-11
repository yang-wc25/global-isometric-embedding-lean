import CriticalEmbedding.Coefficients.CarrierBasisAugmentation
import CriticalEmbedding.Coefficients.NormalSlicePatches

/-!
# Rectangle carriers in changing ambient coordinates

Each center has its own parameter space, residual target, and actual
chart into the retained ambient space. A radius is usable precisely
when the closed normal box stays within the required source and has
the original complement as its punctured part. Inclusion of the
realized subsets orders these boxes across different centers.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution.RealizedAtlas

open Set Filter Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open NestedNormalFlags NormalHomologyCostalk NormalSlicePatches ResidualHomologyPatch
open FlagStarRows.ClosedIncidence
open scoped Classical Topology

variable {B : Type} [TopologicalSpace B] (W : Set B) («G» : Set W)
  {J : Type} {P Z : J → Type}
  [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
  [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
  (e : (i : J) → OpenPartialHomeomorph (P i) B) {a : (i : J) → P i}
  {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
  (C : ∀ i,ResidualCoordinates (res i) (a i) (env i)) («guard» : (i : J) → Set (P i))

structure BoxIndex where
  index : J
  radii : RadiusPair (C index)
  source : (neighborhood (C index) radii).val⊆(e index).source
  keep : MapsTo (e index) (neighborhood (C index) radii).val W
  guard_inside : (neighborhood (C index) radii).val⊆«guard» index
  good : ∀ p∈(neighborhood (C index) radii).val,∀ h : (e index) p∈W,
    ((⟨(e index) p,h⟩ : W)∈«G» ↔ ((C index).chart p).2≠0)

local notation "Index" => BoxIndex W «G» e C «guard»

def room (i : Index) : Set W := realized (e i.index) W (neighborhood (C i.index) i.radii).val

instance : Preorder (BoxIndex W «G» e C «guard») := Preorder.lift (room W «G» e C «guard»)

local notation "Ω" => room W «G» e C «guard»

theorem room_mono : Monotone Ω := fun _ _ h => h

theorem open_core (i : Index) {q : W} (hq : q∈Ω i) (bad : q∉«G») : q∈interior (Ω i) := by
  let j := i.index
  let p := (e j).symm q.val
  have ht : q.val∈(e j).target := hq.1
  have hp : p∈(neighborhood (C j) i.radii).val := hq.2
  have eq : (e j) p=q.val := (e j).right_inv ht
  have keep : (e j) p∈W := eq.symm ▸ q.property
  have below : (⟨(e j) p,keep⟩ : W)∉«G» := fun h => bad ((Subtype.ext eq : (⟨(e j) p,keep⟩ : W)=q) ▸ h)
  have z : ((C j).chart p).2=0 := by
    by_contra ne
    exact below ((i.good p hp keep).mpr ne)
  let V := realized (e j) W (openPatch (C j) i.radii)
  have oV : IsOpen V := realized_open _ _ _ (openPatch_open _ _)
  have small : V⊆Ω i := fun _ h => ⟨h.1,openPatch_subset _ _ h.2⟩
  have here : q∈V := by
    refine ⟨ht,hp.1,hp.2.1,?_⟩
    change ((C j).chart p).2∈Metric.ball (0:Z j) i.radii.r
    rw [z]
    exact Metric.mem_ball_self i.radii.hr
  exact interior_maximal small oV here

variable (base : J → W) (src : ∀ i,a i∈(e i).source) (center : ∀ i,(e i) (a i)=(base i).val)
  (op : IsOpen W) (localGuard : ∀ i,«guard» i∈𝓝 (a i))
  (sign : ∀ i,∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,((⟨(e i) p,h⟩ : W)∈«G» ↔ ((C i).chart p).2≠0))

include src center op localGuard sign in
theorem box_in_neighborhood (j : J) (U : Set W) (near : U∈𝓝 (base j)) :
    ∃ i : Index,i.index=j ∧ base j∈interior (Ω i) ∧ Ω i⊆U := by
  let N : Neighborhood (base j) := ⟨U,near⟩
  have env := coordinate_neighborhood (e j) W (src j) (center j) (op.mem_nhds (base j).property) N
  let t := fit (C j) ⟨_,inter_mem env (inter_mem (localGuard j) (sign j))⟩
  let i : Index := ⟨j,t.val,fun _ hp => (t.property hp).1.1,fun _ hp => (t.property hp).1.2.1,
    fun _ hp => (t.property hp).2.1,fun _ hp => (t.property hp).2.2⟩
  let V := realized (e j) W (openPatch (C j) t.val)
  have ov : IsOpen V := realized_open _ _ _ (openPatch_open _ _)
  have sv : V⊆Ω i := fun _ h => ⟨h.1,openPatch_subset _ _ h.2⟩
  have inV : base j∈V := realized_center _ _ _ (src j) (center j) (openPatch_center _ _)
  exact ⟨i,rfl,interior_maximal sv ov inV,realized_subset _ _ _ U (fun _ hp => (t.property hp).1.2.2)⟩

/-- Both subspaces of the original pair are transported by the same
chart that produced the rectangle and its density on the loss locus. -/
def realizedPairIso (i : Index) :
    originalPair (C i.index) {p | ((C i.index).chart p).2≠0} i.radii.s i.radii.r ≅
    TopPair.ofSubset (X := TopCat.of (Ω i)) {p | p.val∈«G»} :=
  subsetEquiv (realizeChart (e i.index) W _ i.source i.keep) _ _ (fun p =>
    (i.good p.val p.property (i.keep p.property)).symm)

variable {X : TopCat.{0}} (τ : X ⟶ X) («π» : X ⟶ TopCat.of W) (same : ∀ x,«π» (τ x)=«π» x)

def carrierNodes : Index →o Carrier τ (TopCat.of W) :=
  AmbientBasis.nodes τ «π» same Ω (room_mono W «G» e C «guard»)

include base src center op localGuard sign in
theorem augmentation_isIso [T2Space B] (onto : ∀ x,∃ j,base j=«π» x) (bad : ∀ x,«π» x∉«G») (n : ℕ) :
    IsIso (homologyMap (augmentation τ (carrierNodes W «G» e C «guard» τ «π» same)) n) := by
  apply AmbientBasis.ambient_augmentation_isIso τ «π» same Ω (carrierNodes W «G» e C «guard» τ «π» same) (fun _ => rfl)
    (fun _ _ h => h) (fun i x hx => open_core W «G» e C «guard» i hx (bad x))
  intro x U hU
  obtain ⟨j,hj⟩ := onto x
  obtain ⟨i,_,hi,small⟩ := box_in_neighborhood W «G» e C «guard» base src center op localGuard sign j U (hj.symm ▸ hU)
  exact ⟨i,hj ▸ hi,small⟩

end CriticalEmbedding.Coefficients.NestedCarrierResolution.RealizedAtlas
