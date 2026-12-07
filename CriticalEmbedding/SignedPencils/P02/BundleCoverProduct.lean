import CriticalEmbedding.SignedPencils.P02.BundleCoverContractions
import CriticalEmbedding.SignedPencils.P02.ProjectorPullbackRing
import Mathlib.Topology.Separation.Regular

/-!
# Multiplication of actual bundle classes vanishing on a finite closed cover

Each equality on a closed piece is first realized by the proved stable
trivialization theorem. The two-piece step is the explicit even--odd tensor
isomorphism built from the extended, cut-off inverses. Induction on finite
unions then proves the product vanishes. No triangulation, relative K-theory
axiom, exact-complex splitting theorem or assumed cover product is used.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

open Set

universe u v w

variable {B : Type u} [TopologicalSpace B]

section TwoClosedPieces

variable [NormalSpace B]

/-- The product of two virtual classes vanishes when the classes vanish
on the respective members of a closed two-set cover. -/
theorem mul_eq_zero_of_closed_cover (Y Z : Set B) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hcover : Y ∪ Z = univ) (x y : KZero.{u,v} B)
    (hx : kRestrict Y x = 0) (hy : kRestrict Z y = 0) : x*y = 0 := by
  obtain ⟨P,Q,rfl⟩ := kZero_exists_bundle_difference x
  obtain ⟨R,S,rfl⟩ := kZero_exists_bundle_difference y
  have hx' : kClass (P.restrictTo Y) = kClass (Q.restrictTo Y) := by
    simpa only [map_sub, kRestrict_kClass, sub_eq_zero] using hx
  have hy' : kClass (R.restrictTo Z) = kClass (S.restrictTo Z) := by
    simpa only [map_sub, kRestrict_kClass, sub_eq_zero] using hy
  obtain ⟨T,⟨e⟩⟩ := (kClass_eq_iff_stableTrivial _ _).mp hx'
  obtain ⟨U,⟨f⟩⟩ := (kClass_eq_iff_stableTrivial _ _).mp hy'
  let P' := P.directSum (trivial (B := B) T.space)
  let Q' := Q.directSum (trivial (B := B) T.space)
  let R' := R.directSum (trivial (B := B) U.space)
  let S' := S.directSum (trivial (B := B) U.space)
  have e' : Iso (P'.restrictTo Y) (Q'.restrictTo Y) := e
  have f' : Iso (R'.restrictTo Z) (S'.restrictTo Z) := f
  obtain ⟨φ,ψ,hweight,⟨a⟩,⟨b⟩⟩ :=
    exists_weightedContractions_of_closed_cover P' Q' R' S' Y Z hY hZ hcover e' f'
  have h := WeightedContraction.product_difference_eq_zero a b hweight
  simpa only [P', Q', R', S', kClass_directSum, add_sub_add_right_eq_sub] using h

end TwoClosedPieces

/-- A pullback through a subset on which the class vanishes also vanishes. -/
theorem kPullback_eq_zero_of_mapsTo {X : Type w} [TopologicalSpace X]
    (f : X → B) (hf : Continuous f) (Y : Set B) (hmap : ∀ x, f x ∈ Y)
    (x : KZero.{u,v} B) (hx : kRestrict Y x = 0) : kPullback f hf x = 0 := by
  let g (z : X) : Y := ⟨f z, hmap z⟩
  have hg : Continuous g := hf.subtype_mk _
  have hc : kPullback f hf = (kPullback g hg).comp (kRestrict Y) :=
    kPullback_comp Subtype.val continuous_subtype_val g hg
  rw [hc, RingHom.comp_apply, hx, map_zero]

/-- Restriction to the whole base loses no class. -/
theorem kRestrict_univ_injective : Function.Injective (kRestrict (univ : Set B) :
    KZero.{u,v} B → KZero.{u,v} (univ : Set B)) := by
  let g (b : B) : (univ : Set B) := ⟨b, mem_univ b⟩
  have hg : Continuous g := continuous_id.subtype_mk _
  have hc : (kPullback g hg).comp (kRestrict (univ : Set B)) =
      RingHom.id (KZero.{u,v} B) := by
    rw [kRestrict, ← kPullback_comp]
    exact kPullback_id
  intro x y h
  have hh := congrArg (kPullback g hg) h
  change ((kPullback g hg).comp (kRestrict univ)) x =
    ((kPullback g hg).comp (kRestrict univ)) y at hh
  rwa [hc] at hh

/-- On an empty base every pair of actual bundles is isomorphic; the
inverse and support requirements are vacuous pointwise statements. -/
def isoOfEmpty [IsEmpty B] (P Q : FiniteProjectorBundle.{u,v} B) : Iso P Q where
  forward _ := 0
  backward _ := 0
  continuous_forward := continuous_const
  continuous_backward := continuous_const
  left_inv b := isEmptyElim b
  right_inv b := isEmptyElim b
  source_support b := isEmptyElim b
  target_support b := isEmptyElim b

theorem kZero_eq_zero_of_empty [IsEmpty B] (x : KZero.{u,v} B) : x = 0 := by
  obtain ⟨P,Q,rfl⟩ := kZero_exists_bundle_difference x
  exact sub_eq_zero.mpr (kClass_iso (isoOfEmpty P Q))

@[simp] theorem kRestrict_empty_eq_zero (x : KZero.{u,v} B) :
    kRestrict (∅ : Set B) x = 0 := kZero_eq_zero_of_empty _

section CompactBase

variable [CompactSpace B] [T2Space B]

/-- The two-set product already vanishes on the union, without requiring
that this union be the full original base. -/
theorem kRestrict_union_mul_eq_zero (Y Z : Set B) (hY : IsClosed Y) (hZ : IsClosed Z)
    (x y : KZero.{u,v} B) (hx : kRestrict Y x = 0) (hy : kRestrict Z y = 0) :
    kRestrict (Y ∪ Z) (x*y) = 0 := by
  let U := Y ∪ Z
  letI : CompactSpace U := isCompact_iff_compactSpace.mp ((hY.union hZ).isCompact)
  let C : Set U := (Subtype.val : U → B) ⁻¹' Y
  let D : Set U := (Subtype.val : U → B) ⁻¹' Z
  have hC : IsClosed C := hY.preimage continuous_subtype_val
  have hD : IsClosed D := hZ.preimage continuous_subtype_val
  have hcover : C ∪ D = univ := by
    apply eq_univ_of_forall
    intro b
    exact b.property
  have hx' : kRestrict C (kRestrict U x) = 0 := by
    change kPullback Subtype.val continuous_subtype_val
      (kPullback Subtype.val continuous_subtype_val x) = 0
    rw [← RingHom.comp_apply, ← kPullback_comp]
    exact kPullback_eq_zero_of_mapsTo _ _ Y (fun b => b.property) x hx
  have hy' : kRestrict D (kRestrict U y) = 0 := by
    change kPullback Subtype.val continuous_subtype_val
      (kPullback Subtype.val continuous_subtype_val y) = 0
    rw [← RingHom.comp_apply, ← kPullback_comp]
    exact kPullback_eq_zero_of_mapsTo _ _ Z (fun b => b.property) y hy
  rw [map_mul]
  exact mul_eq_zero_of_closed_cover C D hC hD hcover _ _ hx' hy'

theorem finite_product_restrict_union_eq_zero {ι : Type*}
    (Y : ι → Set B) (hY : ∀ i, IsClosed (Y i))
    (x : ι → KZero.{u,v} B) (hx : ∀ i, kRestrict (Y i) (x i) = 0)
    (s : Finset ι) : kRestrict (⋃ i ∈ s, Y i) (∏ i ∈ s, x i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hU : (⋃ i ∈ (∅ : Finset ι), Y i)=(∅ : Set B) := by simp
    have hOne (U : Set B) (he : U=∅) : kRestrict U (1 : KZero.{u,v} B)=0 := by
      subst U
      exact kRestrict_empty_eq_zero 1
    simpa only [Finset.prod_empty] using hOne _ hU
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.set_biUnion_insert]
    exact kRestrict_union_mul_eq_zero (Y i) (⋃ j ∈ s, Y j) (hY i)
      (isClosed_biUnion_finset (fun j _ => hY j)) _ _ (hx i) ih

/-- Actual bundle classes which vanish on the respective pieces of a
finite closed cover have zero product. Empty spaces and empty cover pieces
are included in the same statement. -/
theorem finite_closed_cover_product_eq_zero {ι : Type*} [Fintype ι]
    (Y : ι → Set B) (hY : ∀ i, IsClosed (Y i)) (hcover : ⋃ i, Y i = univ)
    (x : ι → KZero.{u,v} B) (hx : ∀ i, kRestrict (Y i) (x i) = 0) :
    (∏ i, x i) = 0 := by
  classical
  have h := finite_product_restrict_union_eq_zero Y hY x hx Finset.univ
  have hU : (⋃ i ∈ (Finset.univ : Finset ι), Y i) = univ := by
    simpa only [Finset.mem_univ, iUnion_true] using hcover
  rw [hU] at h
  apply kRestrict_univ_injective
  simpa only [map_zero] using h

end CompactBase

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
