import CriticalEmbedding.Coefficients.SignedSubspaceChains
import CriticalEmbedding.Coefficients.RelativeExcisionNaturality

/-!
# The actual signed relative chain complex and excision map

The relative complex is the degreewise quotient of supported signed
chains. It satisfies the cokernel universal property for the original
inclusion of the two signed subspace complexes. Its homology is naturally
the relative cycle quotient used in signed excision. In particular the
actual quotient chain map of a two-open inclusion is a homology
isomorphism, with no choice of orientation on the base.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedRelativeChains

open CategoryTheory CategoryTheory.Limits Function Set HomologicalComplex
open SignedSingular SignedExcision SignedSubspaceChains
open scoped Classical

variable {X : TopCat.{0}} (τ : X ⟶ X)

def dropped (U V : Set X) (k : ℕ) : Submodule ℤ (inside τ U k) :=
  (inside τ V k).comap (inside τ U k).subtype

abbrev RelativeGroup (U V : Set X) (k : ℕ) := inside τ U k ⧸ dropped τ U V k

theorem range_subIncl {V U : Set X} (h : V⊆U) (k : ℕ) :
    (subIncl τ h k).range=dropped τ U V k := by
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    exact v.property
  · intro hq
    exact ⟨⟨q.val,hq⟩,Subtype.ext rfl⟩

def diffQ (U V : Set X) (k : ℕ) : RelativeGroup τ U V (k+1) →ₗ[ℤ] RelativeGroup τ U V k :=
  (dropped τ U V (k+1)).mapQ _ (subD τ U k) (fun _ hq => boundary_inside τ hq)

theorem diffQ_mk (U V : Set X) (k : ℕ) (q : inside τ U (k+1)) :
    diffQ τ U V k ((dropped τ U V (k+1)).mkQ q)=
      (dropped τ U V k).mkQ (subD τ U k q) := rfl

def quotientComplex (U V : Set X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (RelativeGroup τ U V k))
    (fun k => ModuleCat.ofHom (diffQ τ U V k)) (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨c,rfl⟩ := (dropped τ U V (k+2)).mkQ_surjective q
      change diffQ τ U V k (diffQ τ U V (k+1) ((dropped τ U V (k+2)).mkQ c))=0
      rw [diffQ_mk,diffQ_mk]
      have h : subD τ U k (subD τ U (k+1) c)=0 := Subtype.ext (boundary_squared τ c.val)
      rw [h,map_zero])

@[simp] theorem quotientComplex_d (U V : Set X) (k : ℕ) :
    (quotientComplex τ U V).d (k+1) k=ModuleCat.ofHom (diffQ τ U V k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (RelativeGroup τ U V j))
    (fun j : ℕ => ModuleCat.ofHom (diffQ τ U V j)) k

def quotientProjection (U V : Set X) : subComplex τ U ⟶ quotientComplex τ U V :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (dropped τ U V k).mkQ) (fun k => by
    rw [subComplex_d,quotientComplex_d]
    rfl)

theorem project_condition {U V : Set X} (h : V⊆U) :
    inclusionComplex τ h ≫ quotientProjection τ U V=0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  exact (Submodule.Quotient.mk_eq_zero _).mpr q.property

def quotientCofork {U V : Set X} (h : V⊆U) : CokernelCofork (inclusionComplex τ h) :=
  CokernelCofork.ofπ (quotientProjection τ U V) (project_condition τ h)

def quotientIsColimit {U V : Set X} (h : V⊆U) : IsColimit (quotientCofork τ h) :=
  HomologicalComplex.isColimitOfEval _ _ fun k =>
    (CokernelCofork.isColimitMapCoconeEquiv (quotientCofork τ h) (HomologicalComplex.eval _ _ k)).symm
      (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom (subIncl τ h k))
        (ModuleCat.ofHom (dropped τ U V k).mkQ)
        (LinearMap.exact_iff.mpr (by
          change (dropped τ U V k).mkQ.ker = (subIncl τ h k).range
          rw [range_subIncl,Submodule.ker_mkQ]))
        (dropped τ U V k).mkQ_surjective)

def cokernelToQuotient {U V : Set X} (h : V⊆U) :
    cokernel (inclusionComplex τ h) ≅ quotientComplex τ U V :=
  (cokernelIsCokernel (inclusionComplex τ h)).coconePointUniqueUpToIso (quotientIsColimit τ h)

/-- The original relative signed complex of the actual two subspaces. -/
abbrev originalRelative {U V : Set X} (h : V⊆U) (hV : Invariant τ V) (hU : Invariant τ U) :=
  cokernel (originalInclusion τ h hV hU)

def originalRelativeIso {U V : Set X} (h : V⊆U) (hV : Invariant τ V) (hU : Invariant τ U) :
    originalRelative τ h hV hU ≅ quotientComplex τ U V :=
  cokernel.mapIso (originalInclusion τ h hV hU) (inclusionComplex τ h)
    (supportedIso τ V hV) (supportedIso τ U hU) (supportedIso_natural τ h hV hU) ≪≫
      cokernelToQuotient τ h

def outQ (U V : Set X) : (k : ℕ) → RelativeGroup τ U V k →ₗ[ℤ] RelativeGroup τ U V (k-1)
  | 0 => 0
  | k+1 => diffQ τ U V k

theorem outQ_mk (U V : Set X) (k : ℕ) (q : inside τ U k) :
    outQ τ U V k ((dropped τ U V k).mkQ q)=
      (dropped τ U V (k-1)).mkQ ⟨outgoing τ k q.val,outgoing_inside τ q.property⟩ := by
  cases k with
  | zero => exact (map_zero (dropped τ U V 0).mkQ).symm
  | succ n => rfl

theorem outQ_diffQ (U V : Set X) (k : ℕ) (q : RelativeGroup τ U V (k+1)) :
    outQ τ U V k (diffQ τ U V k q)=0 := by
  obtain ⟨b,rfl⟩ := (dropped τ U V (k+1)).mkQ_surjective q
  rw [diffQ_mk,outQ_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change outgoing τ k (boundary τ k b.val)∈inside τ V (k-1)
  cases k with
  | zero => exact (inside τ V 0).zero_mem
  | succ k => rw [outgoing,boundary_squared]; exact (inside τ V k).zero_mem

def short (U V : Set X) (k : ℕ) : ShortComplex IntMod :=
  ShortComplex.mk (ModuleCat.ofHom (diffQ τ U V k)) (ModuleCat.ofHom (outQ τ U V k)) (by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (outQ_diffQ τ U V k))

def shortIso (U V : Set X) (k : ℕ) :
    (quotientComplex τ U V).sc' (k+1) k (k-1) ≅ short τ U V k :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
    change 𝟙 _ ≫ ModuleCat.ofHom (diffQ τ U V k) = (quotientComplex τ U V).d (k+1) k ≫ 𝟙 _
    rw [Category.id_comp,quotientComplex_d]
    exact (Category.comp_id (ModuleCat.ofHom (diffQ τ U V k))).symm) (by
    change 𝟙 _ ≫ ModuleCat.ofHom (outQ τ U V k) = (quotientComplex τ U V).d k (k-1) ≫ 𝟙 _
    rw [Category.comp_id,Category.id_comp]
    cases k with
    | zero =>
      change ModuleCat.ofHom 0 = (quotientComplex τ U V).d 0 0
      rw [(quotientComplex τ U V).shape 0 0 (by decide)]
      rfl
    | succ k => exact (quotientComplex_d τ U V k).symm)

def actualShortIso (U V : Set X) (k : ℕ) :
    (quotientComplex τ U V).homology k ≅ (short τ U V k).homology :=
  (quotientComplex τ U V).homologyIsoSc' (k+1) k (k-1) (ChainComplex.prev ℕ k)
    (SupportedRelativeHomology.next_degree k) ≪≫ ShortComplex.homologyMapIso (shortIso τ U V k)

private def cycleQuotient (U V : Set X) (k : ℕ) : cycles τ U V k →ₗ[ℤ] RelativeGroup τ U V k :=
  (dropped τ U V k).mkQ.comp (Submodule.inclusion
    (show cycles τ U V k ≤ inside τ U k from inf_le_left))

def cycleMap (U V : Set X) (k : ℕ) : cycles τ U V k →ₗ[ℤ] (outQ τ U V k).ker :=
  (cycleQuotient τ U V k).codRestrict _ (fun c => by
    change outQ τ U V k ((dropped τ U V k).mkQ ⟨c.val,c.property.1⟩) = 0
    rw [outQ_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr c.property.2)

theorem cycle_surjective (U V : Set X) (k : ℕ) : Surjective (cycleMap τ U V k) := by
  rintro ⟨q,hq⟩
  obtain ⟨c,rfl⟩ := (dropped τ U V k).mkQ_surjective q
  change outQ τ U V k ((dropped τ U V k).mkQ c)=0 at hq
  rw [outQ_mk] at hq
  have hd : (⟨outgoing τ k c.val,outgoing_inside τ c.property⟩ : inside τ U (k-1)) ∈ dropped τ U V (k-1) :=
    (Submodule.Quotient.mk_eq_zero (dropped τ U V (k-1))).mp hq
  have hc : outgoing τ k c.val ∈ inside τ V (k-1) := hd
  exact ⟨⟨c.val,c.property,hc⟩,Subtype.ext rfl⟩

theorem image_cycle_iff (U V : Set X) (k : ℕ) (c : cycles τ U V k) :
    cycleMap τ U V k c∈(short τ U V k).moduleCatToCycles.range ↔ c.val∈boundaries τ U V k := by
  constructor
  · rintro ⟨q,e⟩
    obtain ⟨b,rfl⟩ := (dropped τ U V (k+1)).mkQ_surjective q
    have he := congrArg Subtype.val e
    change diffQ τ U V k ((dropped τ U V (k+1)).mkQ b)=
      (dropped τ U V k).mkQ ⟨c.val,c.property.1⟩ at he
    rw [diffQ_mk] at he
    have hv' : (⟨c.val,c.property.1⟩ : inside τ U k) - subD τ U k b ∈ dropped τ U V k :=
      (Submodule.Quotient.eq (dropped τ U V k)).mp he.symm
    have hv : c.val-boundary τ k b.val∈inside τ V k := hv'
    exact (mem_boundaries τ U V _).mpr ⟨b.val,b.property,_,hv,by abel⟩
  · intro hc
    obtain ⟨b,hb,v,hv,eq⟩ := (mem_boundaries τ U V _).mp hc
    refine ⟨(dropped τ U V (k+1)).mkQ ⟨b,hb⟩,?_⟩
    apply Subtype.ext
    change diffQ τ U V k ((dropped τ U V (k+1)).mkQ ⟨b,hb⟩)=
      (dropped τ U V k).mkQ ⟨c.val,c.property.1⟩
    rw [diffQ_mk]
    symm
    apply (Submodule.Quotient.eq _).mpr
    change c.val-boundary τ k b∈inside τ V k
    rwa [← eq,add_sub_cancel_left]

def quotientMap (U V : Set X) (k : ℕ) :
    Group τ U V k →ₗ[ℤ] ((outQ τ U V k).ker ⧸ (short τ U V k).moduleCatToCycles.range) :=
  (cycleBoundaries τ U V k).mapQ _ (cycleMap τ U V k)
    (fun c hc => (image_cycle_iff τ U V k c).mpr hc)

theorem quotientMap_bijective (U V : Set X) (k : ℕ) : Bijective (quotientMap τ U V k) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨c,rfl⟩ := (cycleBoundaries τ U V k).mkQ_surjective q
    change ((short τ U V k).moduleCatToCycles.range).mkQ (cycleMap τ U V k c)=0 at hq
    have hc := (image_cycle_iff τ U V k c).mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
    exact (Submodule.mem_bot ℤ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hc)
  · intro q
    obtain ⟨v,rfl⟩ := ((short τ U V k).moduleCatToCycles.range).mkQ_surjective q
    obtain ⟨c,rfl⟩ := cycle_surjective τ U V k v
    exact ⟨(cycleBoundaries τ U V k).mkQ c,rfl⟩

def classIso (U V : Set X) (k : ℕ) :
    ModuleCat.of ℤ (Group τ U V k) ≅ (short τ U V k).homology :=
  (LinearEquiv.ofBijective (quotientMap τ U V k) (quotientMap_bijective τ U V k)).toModuleIso ≪≫
    (short τ U V k).moduleCatHomologyIso.symm

theorem classIso_mk (U V : Set X) (k : ℕ) (c : cycles τ U V k) :
    (classIso τ U V k).hom ((cycleBoundaries τ U V k).mkQ c)=
      (short τ U V k).moduleCatHomologyIso.inv
        (((short τ U V k).moduleCatToCycles.range).mkQ (cycleMap τ U V k c)) := rfl

def nativeClassIso (U V : Set X) (k : ℕ) :
    (quotientComplex τ U V).homology k ≅ ModuleCat.of ℤ (Group τ U V k) :=
  actualShortIso τ U V k ≪≫ (classIso τ U V k).symm

def originalClassIso {U V : Set X} (h : V⊆U) (hV : Invariant τ V) (hU : Invariant τ U) (k : ℕ) :
    (originalRelative τ h hV hU).homology k ≅ ModuleCat.of ℤ (Group τ U V k) :=
  (HomologicalComplex.homologyFunctor IntMod _ k).mapIso (originalRelativeIso τ h hV hU) ≪≫
    nativeClassIso τ U V k

section Naturality

variable {U V U' V' : Set X}

def quotientMove (u : U⊆U') (v : V⊆V') (k : ℕ) :
    RelativeGroup τ U V k →ₗ[ℤ] RelativeGroup τ U' V' k :=
  (dropped τ U V k).mapQ _ (subIncl τ u k) (fun _ hc => inside_mono τ v hc)

def quotientArrow (u : U⊆U') (v : V⊆V') : quotientComplex τ U V ⟶ quotientComplex τ U' V' :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (quotientMove τ u v k)) (fun k => by
    rw [quotientComplex_d,quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨c,rfl⟩ := (dropped τ U V (k+1)).mkQ_surjective q
    rfl)

def cycleMove (u : U⊆U') (v : V⊆V') (k : ℕ) : cycles τ U V k →ₗ[ℤ] cycles τ U' V' k :=
  Submodule.inclusion fun _ hc => ⟨inside_mono τ u hc.1,inside_mono τ v hc.2⟩

def classMove (u : U⊆U') (v : V⊆V') (k : ℕ) : Group τ U V k →ₗ[ℤ] Group τ U' V' k :=
  (cycleBoundaries τ U V k).mapQ _ (cycleMove τ u v k) (by
    intro c hc
    obtain ⟨a,ha,b,hb,e⟩ := (mem_boundaries τ U V _).mp hc
    exact (mem_boundaries τ U' V' c.val).mpr
      ⟨a,inside_mono τ u ha,b,inside_mono τ v hb,e⟩)

def atDegree (U V : Set X) (k : ℕ) : (quotientComplex τ U V).sc k ≅ short τ U V k :=
  (quotientComplex τ U V).isoSc' (k+1) k (k-1) (ChainComplex.prev ℕ k)
    (SupportedRelativeHomology.next_degree k) ≪≫ shortIso τ U V k

def shortArrow (u : U⊆U') (v : V⊆V') (k : ℕ) : short τ U V k ⟶ short τ U' V' k :=
  (atDegree τ U V k).inv ≫
    (HomologicalComplex.shortComplexFunctor IntMod _ k).map (quotientArrow τ u v) ≫
    (atDegree τ U' V' k).hom

theorem actualShort_hom (U V : Set X) (k : ℕ) :
    (actualShortIso τ U V k).hom=ShortComplex.homologyMap (atDegree τ U V k).hom := by
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _=ShortComplex.homologyMap (_ ≫ _)
  rw [ShortComplex.homologyMap_comp]

theorem short_natural (u : U⊆U') (v : V⊆V') (k : ℕ) :
    homologyMap (quotientArrow τ u v) k ≫ (actualShortIso τ U' V' k).hom=
      (actualShortIso τ U V k).hom ≫ ShortComplex.homologyMap (shortArrow τ u v k) := by
  rw [actualShort_hom,actualShort_hom]
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _=
    ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
  rw [← ShortComplex.homologyMap_comp,← ShortComplex.homologyMap_comp]
  simp [shortArrow]

theorem class_natural (u : U⊆U') (v : V⊆V') (k : ℕ) :
    (classIso τ U V k).hom ≫ ShortComplex.homologyMap (shortArrow τ u v k)=
      ModuleCat.ofHom (classMove τ u v k) ≫ (classIso τ U' V' k).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (cycleBoundaries τ U V k).mkQ_surjective q
  change ShortComplex.homologyMap (shortArrow τ u v k)
      ((classIso τ U V k).hom ((cycleBoundaries τ U V k).mkQ c))=
    (classIso τ U' V' k).hom ((cycleBoundaries τ U' V' k).mkQ (cycleMove τ u v k c))
  rw [classIso_mk,classIso_mk]
  let x : (short τ U V k).g.hom.ker := cycleMap τ U V k c
  let y : (short τ U' V' k).g.hom.ker := cycleMap τ U' V' k (cycleMove τ u v k c)
  calc
    _ = ShortComplex.homologyMap (shortArrow τ u v k) (RelativeExcision.represented (short τ U V k) x) :=
      congrArg (ShortComplex.homologyMap (shortArrow τ u v k))
        (RelativeExcision.represented_quotient (short τ U V k) x).symm
    _ = RelativeExcision.represented (short τ U' V' k) y := RelativeExcision.represented_natural _ x y rfl
    _ = _ := RelativeExcision.represented_quotient (short τ U' V' k) y

theorem nativeClass_natural (u : U⊆U') (v : V⊆V') (k : ℕ) :
    homologyMap (quotientArrow τ u v) k ≫ (nativeClassIso τ U' V' k).hom=
      (nativeClassIso τ U V k).hom ≫ ModuleCat.ofHom (classMove τ u v k) := by
  have hc : ShortComplex.homologyMap (shortArrow τ u v k) ≫ (classIso τ U' V' k).inv=
      (classIso τ U V k).inv ≫ ModuleCat.ofHom (classMove τ u v k) := by
    apply (cancel_mono (classIso τ U' V' k).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,← class_natural,Iso.inv_hom_id_assoc]
  change homologyMap (quotientArrow τ u v) k ≫
    (actualShortIso τ U' V' k).hom ≫ (classIso τ U' V' k).inv=_
  rw [← Category.assoc,short_natural,Category.assoc,hc]
  rfl

end Naturality

def twoOpenHomologyIso (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (quotientComplex τ U (U∩V)).homology k ≅ (quotientComplex τ univ V).homology k :=
  nativeClassIso τ U (U∩V) k ≪≫ (SignedExcision.twoOpenIso τ U V inv hU hV cover k).toModuleIso ≪≫
    (nativeClassIso τ univ V k).symm

/-- The isomorphism is induced by the actual quotient chain inclusion. -/
theorem twoOpenHomologyIso_hom (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (twoOpenHomologyIso τ U V inv hU hV cover k).hom=
      homologyMap (quotientArrow τ (subset_univ U) (inter_subset_right : U∩V⊆V)) k := by
  apply (cancel_mono (nativeClassIso τ univ V k).hom).mp
  rw [nativeClass_natural]
  change ((nativeClassIso τ U (U∩V) k).hom ≫
    (SignedExcision.twoOpenIso τ U V inv hU hV cover k).toModuleIso.hom ≫
    (nativeClassIso τ univ V k).inv) ≫ (nativeClassIso τ univ V k).hom=_
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem twoOpen_inclusion_isIso (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    IsIso (homologyMap (quotientArrow τ (subset_univ U) (inter_subset_right : U∩V⊆V)) k) := by
  rw [← twoOpenHomologyIso_hom τ U V inv hU hV cover k]
  infer_instance

#print axioms originalRelativeIso
#print axioms originalClassIso
#print axioms nativeClass_natural
#print axioms twoOpenHomologyIso_hom
#print axioms twoOpen_inclusion_isIso

end CriticalEmbedding.Coefficients.SignedRelativeChains
