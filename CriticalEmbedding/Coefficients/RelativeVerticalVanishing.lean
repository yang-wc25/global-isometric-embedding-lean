import CriticalEmbedding.Coefficients.RelativeVerticalTruncation
import CriticalEmbedding.Coefficients.RelativeCarrierAugmentation
import CriticalEmbedding.Coefficients.SignedFiniteSupports

/-! In original total degree less than the normal codimension,
normalization removes the whole diagonal. The resulting explicit
bounding chain kills the original class before and after augmentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SignedFiniteSupports SingularChainComparison

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M) (c : ℕ)
local notation "B" => columnGrid G room
local notation "T" => total G room
variable (fills : FillsBelow G room c)

include fills in
theorem total_fills_below (k : ℕ) (below : k<c) (q : SignedFiniteSupports.Cycle T k) :
    ∃ w : (T).X (k+1),(T).d (k+1) k w=q.val := by
  let z : diagonal G room k := q.val
  have dz : CarrierGrid.differential B z.val=0 := funext fun r => funext fun j =>
    ((Augmented.source_closed_iff G room k z).mp q.property) r j
  have dc : Clear G room c (CarrierGrid.differential B z.val) := by
    rw [dz]
    exact fun _ _ _ => rfl
  obtain ⟨w,hw,hfloor⟩ := normalize G room c fills k z.val z.property dc
  have diff : CarrierGrid.degree B k (z.val-CarrierGrid.differential B w) :=
    CarrierGrid.degree_sub B z.property (CarrierGrid.differential_degree B hw)
  refine ⟨(⟨w,hw⟩ : diagonal G room (k+1)),?_⟩
  rw [total_d]
  apply Subtype.ext
  funext r j
  have eq : (z.val-CarrierGrid.differential B w) r j=0 := by
    by_cases jlt : j<c
    · exact hfloor.1 r j jlt
    · exact diff r j (by omega)
  change z.val r j - CarrierGrid.differential B w r j=0 at eq
  exact (sub_eq_zero.mp eq).symm

include fills in
theorem total_homology_below (k : ℕ) (below : k<c) : IsZero ((T).homology k) := by
  apply IsZero.iff_id_eq_zero.mpr
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨q,rfl⟩ := SignedFiniteSupports.classOf_surjective T k x
  exact (SignedFiniteSupports.classOf_eq_zero T k q).mpr (total_fills_below G room c fills k below q)

variable [T2Space M] (openG : IsOpen G) (lower : BadLower G room)

include fills openG lower in
theorem original_relative_below (k : ℕ) (below : k<c) :
    IsZero (NormalChains.Group (TopPair.ofSubset G) k) := by
  letI := native_augmentation_isIso G room openG lower k
  let e := asIso (homologyMap (nativeAugmentation G room) k)
  exact IsZero.of_iso (total_homology_below G room c fills k below) e.symm

#print axioms total_fills_below
#print axioms total_homology_below
#print axioms original_relative_below

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
