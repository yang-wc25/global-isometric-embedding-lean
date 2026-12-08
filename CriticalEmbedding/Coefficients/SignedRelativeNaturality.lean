import CriticalEmbedding.Coefficients.SignedRelativeChains

/-!
# Excision for the original relative signed complexes

Every arrow below is induced by the actual inclusion of invariant
subspaces. The cokernel comparison commutes with these arrows, so the
signed excision isomorphism is induced by the original inclusion on
homology. Pulling open sets back from the base gives the invariant sets
without choosing orientations or assuming exactness of coinvariants.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedRelativeNaturality

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
open SignedSingular SignedExcision SignedSubspaceChains SignedRelativeChains
open scoped Classical

variable {X : TopCat.{0}} (τ : X ⟶ X)
variable {U V U' V' : Set X}

theorem quotient_natural (u : U⊆U') (v : V⊆V') :
    inclusionComplex τ u ≫ quotientProjection τ U' V'=
      quotientProjection τ U V ≫ quotientArrow τ u v := by
  apply HomologicalComplex.hom_ext
  intro k
  rfl

theorem original_square (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V')
    (iV : Invariant τ V) (iU : Invariant τ U)
    (iV' : Invariant τ V') (iU' : Invariant τ U') :
    originalInclusion τ a iV iU ≫ originalInclusion τ u iU iU'=
      originalInclusion τ v iV iV' ≫ originalInclusion τ b iV' iU' := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := projection_surjective (deck τ V iV) k q
  change projection (deck τ U' iU') k
      (push (SupportedSingular.nested u) k (push (SupportedSingular.nested a) k c))=
    projection (deck τ U' iU') k
      (push (SupportedSingular.nested b) k (push (SupportedSingular.nested v) k c))
  rw [push_comp,push_comp]
  rfl

/-- The map of the two actual cokernels, before changing chain coordinates. -/
def originalArrow (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V')
    (iV : Invariant τ V) (iU : Invariant τ U)
    (iV' : Invariant τ V') (iU' : Invariant τ U') :
    originalRelative τ a iV iU ⟶ originalRelative τ b iV' iU' :=
  cokernel.map (originalInclusion τ a iV iU) (originalInclusion τ b iV' iU')
    (originalInclusion τ v iV iV') (originalInclusion τ u iU iU')
    (original_square τ a b u v iV iU iV' iU')

theorem originalArrow_projection (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V')
    (iV : Invariant τ V) (iU : Invariant τ U)
    (iV' : Invariant τ V') (iU' : Invariant τ U') :
    cokernel.π (originalInclusion τ a iV iU) ≫ originalArrow τ a b u v iV iU iV' iU'=
      originalInclusion τ u iU iU' ≫ cokernel.π (originalInclusion τ b iV' iU') := by
  simp [originalArrow,cokernel.map]

theorem cofork_projection (a : V⊆U) :
    cokernel.π (inclusionComplex τ a) ≫ (cokernelToQuotient τ a).hom=
      quotientProjection τ U V :=
  (cokernelIsCokernel (inclusionComplex τ a)).comp_coconePointUniqueUpToIso_hom
    (quotientIsColimit τ a) WalkingParallelPair.one

theorem original_projection (a : V⊆U) (iV : Invariant τ V) (iU : Invariant τ U) :
    cokernel.π (originalInclusion τ a iV iU) ≫ (originalRelativeIso τ a iV iU).hom=
      (supportedIso τ U iU).hom ≫ quotientProjection τ U V := by
  let e := cokernel.mapIso (originalInclusion τ a iV iU) (inclusionComplex τ a)
    (supportedIso τ V iV) (supportedIso τ U iU) (supportedIso_natural τ a iV iU)
  have he : cokernel.π (originalInclusion τ a iV iU) ≫ e.hom=
      (supportedIso τ U iU).hom ≫ cokernel.π (inclusionComplex τ a) := by
    simp [e,cokernel.mapIso,cokernel.map]
  change cokernel.π (originalInclusion τ a iV iU) ≫ e.hom ≫ (cokernelToQuotient τ a).hom=_
  rw [← Category.assoc,he,Category.assoc,cofork_projection]

/-- Naturality retains the literal original subspace inclusions. -/
theorem original_natural (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V')
    (iV : Invariant τ V) (iU : Invariant τ U)
    (iV' : Invariant τ V') (iU' : Invariant τ U') :
    originalArrow τ a b u v iV iU iV' iU' ≫ (originalRelativeIso τ b iV' iU').hom=
      (originalRelativeIso τ a iV iU).hom ≫ quotientArrow τ u v := by
  apply (cancel_epi (cokernel.π (originalInclusion τ a iV iU))).mp
  calc
    _ = originalInclusion τ u iU iU' ≫ cokernel.π (originalInclusion τ b iV' iU') ≫
        (originalRelativeIso τ b iV' iU').hom := by
      rw [← Category.assoc,originalArrow_projection,Category.assoc]
    _ = originalInclusion τ u iU iU' ≫ (supportedIso τ U' iU').hom ≫
        quotientProjection τ U' V' := by rw [original_projection]
    _ = (supportedIso τ U iU).hom ≫ quotientProjection τ U V ≫ quotientArrow τ u v := by
      rw [← Category.assoc,supportedIso_natural,Category.assoc,quotient_natural]
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun h => h ≫ quotientArrow τ u v) (original_projection τ a iV iU).symm

def originalHomologyIso (a : V⊆U) (iV : Invariant τ V) (iU : Invariant τ U) (k : ℕ) :
    (originalRelative τ a iV iU).homology k ≅ (quotientComplex τ U V).homology k :=
  (homologyFunctor IntMod _ k).mapIso (originalRelativeIso τ a iV iU)

theorem originalHomology_natural (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V')
    (iV : Invariant τ V) (iU : Invariant τ U)
    (iV' : Invariant τ V') (iU' : Invariant τ U') (k : ℕ) :
    homologyMap (originalArrow τ a b u v iV iU iV' iU') k ≫
      (originalHomologyIso τ b iV' iU' k).hom=
    (originalHomologyIso τ a iV iU k).hom ≫ homologyMap (quotientArrow τ u v) k := by
  change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k ≫ homologyMap _ k
  rw [← homologyMap_comp,← homologyMap_comp,original_natural]

theorem originalClass_natural (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V')
    (iV : Invariant τ V) (iU : Invariant τ U)
    (iV' : Invariant τ V') (iU' : Invariant τ U') (k : ℕ) :
    homologyMap (originalArrow τ a b u v iV iU iV' iU') k ≫
      (originalClassIso τ b iV' iU' k).hom=
    (originalClassIso τ a iV iU k).hom ≫ ModuleCat.ofHom (classMove τ u v k) := by
  have expand {D E : Set X} (h : E⊆D) (hE : Invariant τ E) (hD : Invariant τ D) :
      (originalClassIso τ h hE hD k).hom =
        (originalHomologyIso τ h hE hD k).hom ≫ (nativeClassIso τ D E k).hom := rfl
  simp only [expand,Category.assoc]
  rw [← Category.assoc (homologyMap (originalArrow τ a b u v iV iU iV' iU') k)
      (originalHomologyIso τ b iV' iU' k).hom _,originalHomology_natural,
    Category.assoc,nativeClass_natural]

theorem invariant_inter (iU : Invariant τ U) (iV : Invariant τ V) : Invariant τ (U∩V) :=
  fun x => and_congr (iU x) (iV x)

theorem invariant_univ : Invariant τ (univ : Set X) := fun _ => iff_of_true trivial trivial

/-- The original inclusion of signed subspace pairs is a homology
isomorphism in every degree, including degree zero. -/
theorem twoOpen_original_inclusion (U V : Set X) (iU : Invariant τ U) (iV : Invariant τ V)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    IsIso (homologyMap (originalArrow τ (inter_subset_left : U∩V⊆U) (subset_univ V)
      (subset_univ U) inter_subset_right (invariant_inter τ iU iV) iU iV
      (invariant_univ τ)) k) := by
  let a : U∩V⊆U := inter_subset_left
  let b : V⊆(univ : Set X) := subset_univ V
  let A := originalArrow τ a b (subset_univ U) inter_subset_right
    (invariant_inter τ iU iV) iU iV (invariant_univ τ)
  let e := originalHomologyIso τ a (invariant_inter τ iU iV) iU k
  let f := originalHomologyIso τ b iV (invariant_univ τ) k
  let Q := quotientArrow τ (subset_univ U) (inter_subset_right : U∩V⊆V)
  letI : IsIso (homologyMap Q k) := twoOpen_inclusion_isIso τ U V iU hU hV cover k
  have hn : homologyMap A k ≫ f.hom=e.hom ≫ homologyMap Q k :=
    originalHomology_natural τ a b (subset_univ U) inter_subset_right
      (invariant_inter τ iU iV) iU iV (invariant_univ τ) k
  have h : homologyMap A k=e.hom ≫ homologyMap Q k ≫ f.inv := by
    apply (cancel_mono f.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using hn
  change IsIso (homologyMap A k)
  rw [h]
  infer_instance

/-- The coefficient cover can be nontrivial: all the subsets used for
excision are pulled back from the base by the same original projection. -/
theorem base_cover_excision {B : Type*} [TopologicalSpace B] (π : C(X,B))
    (overBase : ∀ x,π (τ x)=π x) (U V : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    IsIso (homologyMap (originalArrow τ
      (inter_subset_left : (π ⁻¹' U)∩(π ⁻¹' V)⊆π ⁻¹' U) (subset_univ (π ⁻¹' V))
      (subset_univ (π ⁻¹' U)) inter_subset_right
      (invariant_inter τ (invariant_preimage τ π overBase U) (invariant_preimage τ π overBase V))
      (invariant_preimage τ π overBase U) (invariant_preimage τ π overBase V) (invariant_univ τ)) k) := by
  apply twoOpen_original_inclusion τ (π ⁻¹' U) (π ⁻¹' V)
    (invariant_preimage τ π overBase U) (invariant_preimage τ π overBase V)
    (hU.preimage π.continuous) (hV.preimage π.continuous)
  rw [← preimage_union,cover,preimage_univ]

#print axioms original_natural
#print axioms originalClass_natural
#print axioms twoOpen_original_inclusion
#print axioms base_cover_excision

end CriticalEmbedding.Coefficients.SignedRelativeNaturality
