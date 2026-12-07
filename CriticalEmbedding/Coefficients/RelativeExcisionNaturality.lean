import CriticalEmbedding.Coefficients.SupportedRelativeHomology

/-!
# The actual map in two-open-set excision

All changes of singular chain coordinates commute with the original
inclusions of the two subspaces. In particular the isomorphism on integral
homology obtained by subdivision is the morphism induced by inclusion
of topological pairs.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeExcision

open CategoryTheory CategoryTheory.Limits Function Set
open SingularSubdivision.Realization TwoOpenExcision SupportedSingular
open SupportedRelativeHomology SingularChainComparison

variable {X : TopCat.{0}} {U V U' V' : Set X} {k : ℕ}

def quotientMove (u : U⊆U') (v : V⊆V') (k : ℕ) :
    RelativeGroup U V k →ₗ[ℤ] RelativeGroup U' V' k :=
  (dropped U V k).mapQ _ (subIncl u k) (fun _ hc => in_mono v hc)

theorem quotientMove_mk (u : U⊆U') (v : V⊆V') (k : ℕ) (c : inside X U k) :
    quotientMove u v k ((dropped U V k).mkQ c)=
      (dropped U' V' k).mkQ (subIncl u k c) := rfl

def quotientArrow (u : U⊆U') (v : V⊆V') : quotientComplex U V ⟶ quotientComplex U' V' :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (quotientMove u v k)) (fun k => by
    rw [quotientComplex_d,quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨c,rfl⟩ := (dropped U V (k+1)).mkQ_surjective q
    rfl)

theorem quotient_natural (u : U⊆U') (v : V⊆V') :
    inclusionComplex u ≫ quotientProjection U' V'=quotientProjection U V ≫ quotientArrow u v := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

def pairArrow (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V') : actualPair a ⟶ actualPair b :=
  TopPair.ofHom (nested u) (nested v) rfl

theorem cofork_projection (a : V⊆U) :
    cokernel.π (inclusionComplex a) ≫ (cokernelToQuotient a).hom=quotientProjection U V :=
  (cokernelIsCokernel (inclusionComplex a)).comp_coconePointUniqueUpToIso_hom
    (quotientIsColimit a) WalkingParallelPair.one

abbrev originalProjection (a : V⊆U) : Native (TopCat.of U) ⟶ nativeRelative (actualPair a) :=
  nativeProjection (actualPair a)

theorem original_projection (a : V⊆U) :
    originalProjection a ≫ (actualRelativeIso a).hom=
      (chainIso (TopCat.of U)).inv ≫ (supportedIso U).hom ≫ quotientProjection U V := by
  let P := actualPair a
  let e := cokernel.mapIso (mapComplex (nested a)) (inclusionComplex a) (supportedIso V) (supportedIso U)
    (supportedIso_natural a)
  let back : nativeRelative (actualPair a) ⟶ cokernel (mapComplex (nested a)) := (nativeToRelative P).val
  change originalProjection a ≫ back ≫ e.hom ≫ (cokernelToQuotient a).hom=_
  have h : originalProjection a ≫ back=
      (chainIso (TopCat.of U)).inv ≫ cokernel.π (mapComplex (nested a)) := (nativeToRelative P).property
  have he : cokernel.π (mapComplex (nested a)) ≫ e.hom=(supportedIso U).hom ≫ cokernel.π (inclusionComplex a) := by
    simp [e,cokernel.mapIso]
  rw [← Category.assoc,h]
  simp only [Category.assoc]
  rw [← Category.assoc (cokernel.π _) e.hom,he]
  simp only [Category.assoc,cofork_projection]

/-- Naturality of the actual relative complex comparison for a nested
map of subspace pairs. -/
theorem original_natural (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V') :
    SSetPair.chainComplexMap (LocalRelativeHomology.singularPairMap (pairArrow a b u v)) IntObject ≫
      (actualRelativeIso b).hom=(actualRelativeIso a).hom ≫ quotientArrow u v := by
  let F : Native (TopCat.of U) ⟶ Native (TopCat.of U') :=
    SSet.chainComplexMap (TopCat.toSSet.map (nested u)) IntObject
  let G : nativeRelative (actualPair a) ⟶ nativeRelative (actualPair b) := nativeMap (pairArrow a b u v)
  letI : Epi (originalProjection a) := Cofork.IsColimit.epi
    ((LocalRelativeHomology.singularPair (actualPair a)).isColimitCokernelCoforkChainComplex IntObject)
  have h : F ≫ originalProjection b=originalProjection a ≫ G :=
    nativeProjection_natural (pairArrow a b u v)
  apply (cancel_epi (originalProjection a)).mp
  change originalProjection a ≫ G ≫ _=originalProjection a ≫ (actualRelativeIso a).hom ≫ _
  calc
    _ = F ≫ originalProjection b ≫ (actualRelativeIso b).hom := by rw [← Category.assoc,← h,Category.assoc]
    _ = (chainIso (TopCat.of U)).inv ≫ mapComplex (nested u) ≫ (supportedIso U').hom ≫ quotientProjection U' V' := by
      rw [original_projection,← Category.assoc]; dsimp [F]; rw [chainIso_inv_natural,Category.assoc]
    _ = (chainIso (TopCat.of U)).inv ≫ (supportedIso U).hom ≫ quotientProjection U V ≫ quotientArrow u v := by
      rw [← Category.assoc (mapComplex _),supportedIso_natural,Category.assoc,quotient_natural]
    _ = _ := by rw [← Category.assoc (originalProjection a),original_projection]; simp only [Category.assoc]

def cycleMove (u : U⊆U') (v : V⊆V') (k : ℕ) : cycles X U V k →ₗ[ℤ] cycles X U' V' k :=
  Submodule.inclusion fun _ hc => ⟨in_mono u hc.1,in_mono v hc.2⟩

def classMove (u : U⊆U') (v : V⊆V') (k : ℕ) : Group X U V k →ₗ[ℤ] Group X U' V' k :=
  (cycleBoundaries X U V k).mapQ _ (cycleMove u v k) (by
    intro c hc
    obtain ⟨a,ha,b,hb,e⟩ := (mem_boundaries U V _).mp hc
    exact (mem_boundaries U' V' c.val).mpr ⟨a,in_mono u ha,b,in_mono v hb,e⟩)

def atDegree (U V : Set X) (k : ℕ) : (quotientComplex U V).sc k ≅ short U V k :=
  (quotientComplex U V).isoSc' (k+1) k (k-1) (ChainComplex.prev ℕ k) (next_degree k) ≪≫ shortIso U V k

def shortArrow (u : U⊆U') (v : V⊆V') (k : ℕ) : short U V k ⟶ short U' V' k :=
  (atDegree U V k).inv ≫ (HomologicalComplex.shortComplexFunctor IntMod _ k).map (quotientArrow u v) ≫
    (atDegree U' V' k).hom

theorem shortArrow_middle (u : U⊆U') (v : V⊆V') (k : ℕ) (q : RelativeGroup U V k) :
    (shortArrow u v k).τ₂ q=quotientMove u v k q := rfl

theorem actualShort_hom (U V : Set X) (k : ℕ) :
    (actualShortIso U V k).hom=ShortComplex.homologyMap (atDegree U V k).hom := by
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _=ShortComplex.homologyMap (_ ≫ _)
  rw [ShortComplex.homologyMap_comp]

theorem short_natural (u : U⊆U') (v : V⊆V') (k : ℕ) :
    HomologicalComplex.homologyMap (quotientArrow u v) k ≫ (actualShortIso U' V' k).hom=
      (actualShortIso U V k).hom ≫ ShortComplex.homologyMap (shortArrow u v k) := by
  rw [actualShort_hom,actualShort_hom]
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _=
    ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
  rw [← ShortComplex.homologyMap_comp,← ShortComplex.homologyMap_comp]
  simp [shortArrow]

section Class

variable {S T : ShortComplex IntMod}

def represented (S : ShortComplex IntMod) (x : S.g.hom.ker) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv x)

theorem represented_quotient (S : ShortComplex IntMod) (x : S.g.hom.ker) :
    letI : Module ℤ S.g.hom.ker := S.g.hom.ker.module
    represented S x=S.moduleCatHomologyIso.inv (S.moduleCatToCycles.range.mkQ x) := by
  letI : Module ℤ S.g.hom.ker := S.g.hom.ker.module
  exact congrArg (fun F : S.moduleCatLeftHomologyData.K ⟶ S.homology => F x) S.moduleCatCyclesIso_inv_π

theorem represented_natural (f : S ⟶ T) (x : S.g.hom.ker) (y : T.g.hom.ker) (he : f.τ₂ x.val=y.val) :
    ShortComplex.homologyMap f (represented S x)=represented T y := by
  have hx : S.iCycles (S.moduleCatCyclesIso.inv x)=x.val :=
    congrArg (fun F : S.moduleCatLeftHomologyData.K ⟶ S.X₂ => F x) S.moduleCatCyclesIso_inv_iCycles
  have hy : T.iCycles (T.moduleCatCyclesIso.inv y)=y.val :=
    congrArg (fun F : T.moduleCatLeftHomologyData.K ⟶ T.X₂ => F y) T.moduleCatCyclesIso_inv_iCycles
  have hxy : ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv x)=T.moduleCatCyclesIso.inv y := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h : ShortComplex.cyclesMap f ≫ T.iCycles=S.iCycles ≫ f.τ₂ := by simp
    calc
      T.iCycles (ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv x))=f.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv x)) :=
        congrArg (fun H : S.cycles ⟶ T.X₂ => H (S.moduleCatCyclesIso.inv x)) h
      _ = T.iCycles (T.moduleCatCyclesIso.inv y) := by rw [hx,he,hy]
  calc
    _ = T.homologyπ (ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv x)) :=
      congrArg (fun H : S.cycles ⟶ T.homology => H (S.moduleCatCyclesIso.inv x)) (ShortComplex.homologyπ_naturality f)
    _ = _ := congrArg T.homologyπ hxy

end Class

theorem class_natural (u : U⊆U') (v : V⊆V') (k : ℕ) :
    (classIso U V k).hom ≫ ShortComplex.homologyMap (shortArrow u v k)=
      ModuleCat.ofHom (classMove u v k) ≫ (classIso U' V' k).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (cycleBoundaries X U V k).mkQ_surjective q
  change ShortComplex.homologyMap (shortArrow u v k) ((classIso U V k).hom ((cycleBoundaries X U V k).mkQ c))=
    (classIso U' V' k).hom ((cycleBoundaries X U' V' k).mkQ (cycleMove u v k c))
  rw [classIso_mk,classIso_mk]
  let x : (short U V k).g.hom.ker := cycleMap U V k c
  let y : (short U' V' k).g.hom.ker := cycleMap U' V' k (cycleMove u v k c)
  calc
    _ = ShortComplex.homologyMap (shortArrow u v k) (represented (short U V k) x) :=
      congrArg (ShortComplex.homologyMap (shortArrow u v k)) (represented_quotient (short U V k) x).symm
    _ = represented (short U' V' k) y := represented_natural _ x y rfl
    _ = _ := represented_quotient (short U' V' k) y

theorem nativeClass_natural (a : V⊆U) (b : V'⊆U') (u : U⊆U') (v : V⊆V') (k : ℕ) :
    (LocalRelativeHomology.integral k).map (pairArrow a b u v) ≫ (nativeClassIso b k).hom=
      (nativeClassIso a k).hom ≫ ModuleCat.ofHom (classMove u v k) := by
  let G := (LocalRelativeHomology.integral k).map (pairArrow a b u v)
  let Q := quotientArrow u v
  have hn : G ≫ (actualHomologyIso b k).hom=
      (actualHomologyIso a k).hom ≫ HomologicalComplex.homologyMap Q k := by
    change HomologicalComplex.homologyMap (nativeMap (pairArrow a b u v)) k ≫
        HomologicalComplex.homologyMap (actualRelativeIso b).hom k=
      HomologicalComplex.homologyMap (actualRelativeIso a).hom k ≫
        HomologicalComplex.homologyMap (quotientArrow u v) k
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f : nativeRelative (actualPair a) ⟶ quotientComplex U' V' =>
      HomologicalComplex.homologyMap f k) (original_natural a b u v)
  have hc : ShortComplex.homologyMap (shortArrow u v k) ≫ (classIso U' V' k).inv=
      (classIso U V k).inv ≫ ModuleCat.ofHom (classMove u v k) := by
    apply (cancel_mono (classIso U' V' k).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,← class_natural,Iso.inv_hom_id_assoc]
  change G ≫ (actualHomologyIso b k).hom ≫
    (actualShortIso U' V' k).hom ≫ (classIso U' V' k).inv=_
  rw [← Category.assoc,hn,Category.assoc,← Category.assoc (HomologicalComplex.homologyMap Q k),
    short_natural,Category.assoc,hc]
  simp only [nativeClassIso,Iso.trans_hom,Iso.symm_hom,Category.assoc]

/-- The actual inclusion of topological pairs induces the constructed
isomorphism on integral homology in every degree. -/
theorem twoOpenNativeIso_hom (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (twoOpenNativeIso U V hU hV cover k).hom=(LocalRelativeHomology.integral k).map
      (pairArrow (inter_subset_left : U∩V⊆U) (subset_univ V) (subset_univ U) inter_subset_right) := by
  apply (cancel_mono (nativeClassIso (subset_univ V) k).hom).mp
  rw [nativeClass_natural]
  change ((nativeClassIso inter_subset_left k).hom ≫ (twoOpenIso U V hU hV cover k).toModuleIso.hom ≫
    (nativeClassIso (subset_univ V) k).inv) ≫ (nativeClassIso (subset_univ V) k).hom=_
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem twoOpen_inclusion_isIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    IsIso ((LocalRelativeHomology.integral k).map
      (pairArrow (inter_subset_left : U∩V⊆U) (subset_univ V) (subset_univ U) inter_subset_right)) := by
  rw [← twoOpenNativeIso_hom U V hU hV cover k]
  infer_instance

/-- Removing the harmless outer subtype `univ` keeps the original
ambient topological space and is the identity on V. -/
def univPairIso (V : Set X) : actualPair (subset_univ V) ≅ TopPair.ofSubset V where
  hom := TopPair.ofHom (embed (univ : Set X)) (𝟙 _) rfl
  inv := TopPair.ofHom (TopCat.ofHom ⟨fun x : X => (⟨x,mem_univ x⟩ : (univ : Set X)),
    continuous_id.subtype_mk _⟩) (𝟙 _) rfl
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl

/-- The inclusion (U,U ∩ V) → (X,V) on the literal original space. -/
def openPairInclusion (U V : Set X) : actualPair (inter_subset_left : U∩V⊆U) ⟶ TopPair.ofSubset V :=
  TopPair.ofHom (embed U) (nested inter_subset_right) rfl

theorem openPairInclusion_eq (U V : Set X) :
    openPairInclusion U V=
      pairArrow (inter_subset_left : U∩V⊆U) (subset_univ V) (subset_univ U) inter_subset_right ≫
        (univPairIso V).hom := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl

theorem open_excision (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    IsIso ((LocalRelativeHomology.integral k).map (openPairInclusion U V)) := by
  letI := twoOpen_inclusion_isIso U V hU hV cover k
  rw [openPairInclusion_eq,Functor.map_comp]
  infer_instance

theorem excise_closed (Z V : Set X) (hZ : IsClosed Z) (hV : IsOpen V) (sub : Z⊆V) (k : ℕ) :
    IsIso ((LocalRelativeHomology.integral k).map (openPairInclusion Zᶜ V)) := by
  refine open_excision Zᶜ V hZ.isOpen_compl hV ?_ k
  apply eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x∈Z
  · exact Or.inr (sub hx)
  · exact Or.inl hx

#print axioms original_natural
#print axioms nativeClass_natural
#print axioms twoOpenNativeIso_hom
#print axioms twoOpen_inclusion_isIso
#print axioms open_excision
#print axioms excise_closed

end CriticalEmbedding.Coefficients.RelativeExcision
