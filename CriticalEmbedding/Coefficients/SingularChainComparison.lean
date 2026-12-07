import CriticalEmbedding.Coefficients.SignedCoinvariantChains
import CriticalEmbedding.Coefficients.LocalRelativeHomology

/-!
# Integral singular coordinates and the original singular complex

The map evaluates each integral coefficient at its actual coproduct
inclusion. Its inverse sends that coproduct inclusion to the corresponding
finitely supported single. These maps are natural for every continuous
map, commute with the original differential, and assemble to an
isomorphism of chain complexes in the coefficient category used by
the integral relative homology of the normal disks.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SingularChainComparison

open CategoryTheory CategoryTheory.Limits SignedSingular SingularSubdivision.Realization
open scoped Simplicial Classical

abbrev IntMod := ModuleCat.{0} ℤ
abbrev IntObject : IntMod := ModuleCat.of ℤ ℤ
abbrev Native (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex IntObject

variable {X Y Z : TopCat.{0}} {k : ℕ}

def atOne (M : IntMod) : (IntObject ⟶ M) →ₗ[ℤ] M where
  toFun := fun f => f (1:ℤ)
  map_add' := by intro f g; rfl
  map_smul' := by
    intro z f
    change (z • f.hom) (1:ℤ)=M.isModule.smul z (f.hom (1:ℤ))
    rw [int_smul_eq_zsmul]
    rfl

/-- The target may carry the actual integer module instance of a
categorical coproduct, rather than the canonical instance on a group. -/
theorem on_integral_atoms {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f g : SingularChain X k →ₗ[ℤ] M) (h : ∀ σ,f (atom σ)=g (atom σ))
    (c : SingularChain X k) : f c=g c := by
  have e : f=g := by
    apply Finsupp.lhom_ext
    intro σ a
    have ha : Finsupp.single σ a=a • atom σ := by simp [atom,Finsupp.smul_single]
    rw [ha,f.map_smul,g.map_smul,h]
  exact DFunLike.congr_fun e c

def pack (X : TopCat.{0}) (k : ℕ) : SingularChain X k →ₗ[ℤ] (Native X).X k :=
  (atOne _).comp (coordinatesToComplex X IntObject k)

theorem pack_atom (σ : Simplex X k) : pack X k (atom σ)=(TopCat.toSSet.obj X).ιChainComplex (R := IntObject) σ (1:ℤ) := by
  unfold pack
  rw [LinearMap.comp_apply,coordinatesToComplex_atom]
  rfl

/-- Read the basis coefficient corresponding to each original generator,
using the actual categorical coproduct universal property. -/
def unpack (X : TopCat.{0}) (k : ℕ) : (Native X).X k ⟶ ModuleCat.of ℤ (SingularChain X k) :=
  Sigma.desc (fun σ : Simplex X k => ModuleCat.ofHom (Finsupp.lsingle σ : ℤ →ₗ[ℤ] SingularChain X k))

theorem summand_unpack (σ : Simplex X k) :
    (TopCat.toSSet.obj X).ιChainComplex (R := IntObject) σ ≫ unpack X k=
      ModuleCat.ofHom (Finsupp.lsingle σ : ℤ →ₗ[ℤ] SingularChain X k) := by
  exact Sigma.ι_comp_desc _ _

theorem single_pack (σ : Simplex X k) :
    ModuleCat.ofHom (Finsupp.lsingle σ : ℤ →ₗ[ℤ] SingularChain X k) ≫ ModuleCat.ofHom (pack X k)=
      (TopCat.toSSet.obj X).ιChainComplex (R := IntObject) σ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ z : ℤ,pack X k (Finsupp.single σ z)=
    ((TopCat.toSSet.obj X).ιChainComplex (R := IntObject) σ).hom z
  intro z
  have he : Finsupp.single σ z=z • atom σ := by simp [atom,Finsupp.smul_single]
  let j := (TopCat.toSSet.obj X).ιChainComplex (R := IntObject) σ
  rw [he,(pack X k).map_smul,pack_atom]
  simpa only [smul_eq_mul,mul_one] using (j.hom.map_smul z (1:ℤ)).symm

theorem unpack_pack (X : TopCat.{0}) (k : ℕ) (c : SingularChain X k) : unpack X k (pack X k c)=c := by
  refine on_atoms ((unpack X k).hom.comp (pack X k)) LinearMap.id ?_ c
  intro σ
  have h := congrArg (fun f : IntObject ⟶ ModuleCat.of ℤ (SingularChain X k) => f (1:ℤ)) (summand_unpack σ)
  change unpack X k (pack X k (atom σ))=atom σ
  rw [pack_atom]
  exact h

theorem pack_unpack (X : TopCat.{0}) (k : ℕ) :
    unpack X k ≫ ModuleCat.ofHom (pack X k)=𝟙 ((Native X).X k) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,summand_unpack,single_pack,Category.comp_id]

def degreeIso (X : TopCat.{0}) (k : ℕ) :
    ModuleCat.of ℤ (SingularChain X k) ≅ (Native X).X k where
  hom := ModuleCat.ofHom (pack X k)
  inv := unpack X k
  hom_inv_id := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (unpack_pack X k)
  inv_hom_id := pack_unpack X k

theorem pack_boundary (X : TopCat.{0}) (k : ℕ) (c : SingularChain X (k+1)) :
    (Native X).d (k+1) k (pack X (k+1) c)=pack X k (differential X k c) :=
  congrArg (fun f : IntObject ⟶ (Native X).X k => f (1:ℤ)) (library_boundary X IntObject k c)

theorem pack_push (f : X ⟶ Y) (k : ℕ) (c : SingularChain X k) :
    ((SSet.chainComplexMap (TopCat.toSSet.map f) IntObject).f k) (pack X k c)=pack Y k (push f k c) := by
  let F := (SSet.chainComplexMap (TopCat.toSSet.map f) IntObject).f k
  refine on_integral_atoms (F.hom.comp (pack X k)) ((pack Y k).comp (push f k)) ?_ c
  intro σ
  change F (pack X k (atom σ))=pack Y k (push f k (atom σ))
  rw [pack_atom,push_atom,pack_atom,post_native]
  have h : (TopCat.toSSet.obj X).ιChainComplex (R := IntObject) σ ≫ F=
      (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map f).app _ σ) := by
    simp [F]
  exact congrArg (fun g : IntObject ⟶ (Native Y).X k => g (1:ℤ)) h

def complex (X : TopCat.{0}) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (SingularChain X k)) (fun k => ModuleCat.ofHom (differential X k))
    (fun k => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext (differential_squared X k))

@[simp] theorem complex_d (X : TopCat.{0}) (k : ℕ) :
    (complex X).d (k+1) k=ModuleCat.ofHom (differential X k) := by
  unfold complex
  exact ChainComplex.of_d
    (fun j : ℕ => ModuleCat.of ℤ (SingularChain X j))
    (fun j : ℕ => ModuleCat.ofHom (differential X j)) k

/-- The concrete signed complex is naturally isomorphic to the original
categorical singular chain complex, including in degrees zero and one. -/
def chainIso (X : TopCat.{0}) : complex X ≅ Native X :=
  HomologicalComplex.Hom.isoOfComponents (fun k => degreeIso X k) (by
    intro i j h
    obtain rfl : j+1=i := h
    rw [complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext (pack_boundary X j))

def mapComplex (f : X ⟶ Y) : complex X ⟶ complex Y :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (push f k)) (fun k => by
    rw [complex_d,complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun c => (push_differential f c).symm)

theorem chainIso_natural (f : X ⟶ Y) :
    mapComplex f ≫ (chainIso Y).hom=(chainIso X).hom ≫ SSet.chainComplexMap (TopCat.toSSet.map f) IntObject := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun c => (pack_push f k c).symm

theorem mapComplex_id (X : TopCat.{0}) : mapComplex (𝟙 X)=𝟙 (complex X) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext push_id

theorem mapComplex_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapComplex (f ≫ g)=mapComplex f ≫ mapComplex g := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun c => (push_comp f g c).symm

def complexes : TopCat.{0} ⥤ ChainComplex IntMod ℕ where
  obj := complex
  map := mapComplex
  map_id := mapComplex_id
  map_comp := mapComplex_comp

def singularChainIso : complexes ≅ TopCat.toSSet ⋙ (SSet.chainComplexFunctor IntMod).obj IntObject :=
  NatIso.ofComponents chainIso (fun f => chainIso_natural f)

theorem homology_natural (f : X ⟶ Y) (k : ℕ) :
    HomologicalComplex.homologyMap (mapComplex f) k ≫ HomologicalComplex.homologyMap (chainIso Y).hom k=
      HomologicalComplex.homologyMap (chainIso X).hom k ≫ SSet.homologyMap (TopCat.toSSet.map f) IntObject k := by
  change _=HomologicalComplex.homologyMap _ k ≫ HomologicalComplex.homologyMap _ k
  rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,chainIso_natural]

/-- Relative integral chains are the cokernel of the actual inclusion
of the subspace on these finitely supported coordinates. -/
abbrev relative (P : TopPair.{0}) := cokernel (mapComplex P.map)

abbrev nativeRelative (P : TopPair.{0}) := (LocalRelativeHomology.singularPair P).chainComplex IntObject

def nativeProjection (P : TopPair.{0}) : Native P.fst ⟶ nativeRelative P :=
  (LocalRelativeHomology.singularPair P).chainComplexπ IntObject

theorem native_condition (P : TopPair.{0}) :
    SSet.chainComplexMap (TopCat.toSSet.map P.map) IntObject ≫ nativeProjection P=0 :=
  SSetPair.chainComplex_condition (LocalRelativeHomology.singularPair P) IntObject

def nativeMap {P Q : TopPair.{0}} (f : P ⟶ Q) : nativeRelative P ⟶ nativeRelative Q :=
  SSetPair.chainComplexMap (LocalRelativeHomology.singularPairMap f) IntObject

theorem nativeProjection_natural {P Q : TopPair.{0}} (f : P ⟶ Q) :
    SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) IntObject ≫ nativeProjection Q=
      nativeProjection P ≫ nativeMap f :=
  ((SSetPair.chainComplexFunctorπ IntMod).app IntObject).naturality
    (LocalRelativeHomology.singularPairMap f)

def relativeToNative (P : TopPair.{0}) : relative P ⟶ nativeRelative P :=
  cokernel.desc (mapComplex P.map)
    ((chainIso P.fst).hom ≫ nativeProjection P) (by
      rw [← Category.assoc,chainIso_natural,Category.assoc]
      rw [native_condition,comp_zero])

theorem relativeToNative_projection (P : TopPair.{0}) :
    cokernel.π (mapComplex P.map) ≫ relativeToNative P=
      (chainIso P.fst).hom ≫ nativeProjection P :=
  cokernel.π_desc _ _ _

theorem chainIso_inv_natural (f : X ⟶ Y) :
    SSet.chainComplexMap (TopCat.toSSet.map f) IntObject ≫ (chainIso Y).inv=
      (chainIso X).inv ≫ mapComplex f := by
  apply (cancel_mono (chainIso Y).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,chainIso_natural,
    Iso.inv_hom_id_assoc]

def nativeToRelative (P : TopPair.{0}) :
    {F : nativeRelative P ⟶ relative P //
      nativeProjection P ≫ F=
        (chainIso P.fst).inv ≫ cokernel.π (mapComplex P.map)} :=
  CokernelCofork.IsColimit.desc' ((LocalRelativeHomology.singularPair P).isColimitCokernelCoforkChainComplex IntObject)
    ((chainIso P.fst).inv ≫ cokernel.π (mapComplex P.map)) (by
      change SSet.chainComplexMap (TopCat.toSSet.map P.map) IntObject ≫
        (chainIso P.fst).inv ≫ cokernel.π (mapComplex P.map)=0
      rw [← Category.assoc,chainIso_inv_natural,Category.assoc,cokernel.condition,comp_zero])

/-- Under this isomorphism the relative projection is precisely the
ordinary quotient projection after passing to the ambient chain basis. -/
def relativeIso (P : TopPair.{0}) : relative P ≅ nativeRelative P where
  hom := relativeToNative P
  inv := (nativeToRelative P).val
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (mapComplex P.map))).mp
    rw [← Category.assoc,relativeToNative_projection,Category.assoc,(nativeToRelative P).property]
    simp
  inv_hom_id := by
    letI : Epi (nativeProjection P) := by
      exact Cofork.IsColimit.epi
        ((LocalRelativeHomology.singularPair P).isColimitCokernelCoforkChainComplex IntObject)
    apply (cancel_epi (nativeProjection P)).mp
    rw [← Category.assoc,(nativeToRelative P).property,Category.assoc,relativeToNative_projection]
    simp

def relativeMap {P Q : TopPair.{0}} (f : P ⟶ Q) : relative P ⟶ relative Q :=
  cokernel.map (mapComplex P.map) (mapComplex Q.map)
    (mapComplex (TopPair.Hom.snd f)) (mapComplex (TopPair.Hom.fst f)) (by
      rw [← mapComplex_comp,← mapComplex_comp,TopPair.Hom.w])

theorem relativeMap_projection {P Q : TopPair.{0}} (f : P ⟶ Q) :
    cokernel.π (mapComplex P.map) ≫ relativeMap f=
      mapComplex (TopPair.Hom.fst f) ≫ cokernel.π (mapComplex Q.map) := by
  simp [relativeMap]

theorem relative_natural {P Q : TopPair.{0}} (f : P ⟶ Q) :
    relativeMap f ≫ (relativeIso Q).hom=(relativeIso P).hom ≫ nativeMap f := by
  apply (cancel_epi (cokernel.π (mapComplex P.map))).mp
  change cokernel.π _ ≫ relativeMap f ≫ relativeToNative Q=
    cokernel.π _ ≫ relativeToNative P ≫ _
  rw [← Category.assoc,relativeMap_projection,Category.assoc,relativeToNative_projection,
    ← Category.assoc,chainIso_natural,Category.assoc,nativeProjection_natural,
    ← Category.assoc,← relativeToNative_projection]
  simp only [Category.assoc]

def relativeHomologyIso (P : TopPair.{0}) (k : ℕ) :
    (relative P).homology k ≅ (LocalRelativeHomology.integral k).obj P :=
  (HomologicalComplex.homologyFunctor IntMod _ k).mapIso (relativeIso P)

theorem relativeHomology_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) :
    HomologicalComplex.homologyMap (relativeMap f) k ≫ (relativeHomologyIso Q k).hom=
      (relativeHomologyIso P k).hom ≫ (LocalRelativeHomology.integral k).map f := by
  change HomologicalComplex.homologyMap (relativeMap f) k ≫
      HomologicalComplex.homologyMap (relativeIso Q).hom k=
    HomologicalComplex.homologyMap (relativeIso P).hom k ≫ HomologicalComplex.homologyMap (nativeMap f) k
  rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,relative_natural]

#print axioms degreeIso
#print axioms chainIso
#print axioms singularChainIso
#print axioms homology_natural
#print axioms relativeIso
#print axioms relativeHomology_natural

end CriticalEmbedding.Coefficients.SingularChainComparison
