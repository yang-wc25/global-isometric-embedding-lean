import CriticalEmbedding.Coefficients.TwoOpenRelativeExcision
import CriticalEmbedding.Coefficients.SingularChainComparison
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Chains on actual subspaces and the supported relative complex

A singular simplex landing in a subset lifts to that topological
subspace by codomain restriction. Extension on integral chains
identifies the singular complex of the subspace with the supported
subcomplex in the original space. The quotient by the supported
subspace in each degree satisfies the categorical cokernel universal
property, and hence represents the existing relative complex.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SupportedSingular

open CategoryTheory CategoryTheory.Limits Function Set
open SingularSubdivision.Realization SingularSubdivision.SmallChains TwoOpenExcision SignedSingular
open SingularChainComparison
open scoped Simplicial Classical

variable {X : TopCat.{0}} {k : ℕ}

def embed (U : Set X) : TopCat.of U ⟶ X := (TopPair.ofSubset U).map

def nested {V U : Set X} (h : V⊆U) : TopCat.of V ⟶ TopCat.of U :=
  TopCat.ofHom ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩

theorem nested_embed {V U : Set X} (h : V⊆U) : nested h ≫ embed U=embed V := rfl

def actualPair {V U : Set X} (h : V⊆U) : TopPair.{0} :=
  TopPair.of (nested h) (Topology.IsEmbedding.of_comp (nested h).hom.continuous continuous_subtype_val
    (show Topology.IsEmbedding ((Subtype.val : U → X) ∘ nested h) from Topology.IsEmbedding.subtypeVal))

def liftSimplex (U : Set X) (σ : Simplex X k) (h : range (TopCat.toSSetObjEquiv X _ σ)⊆U) :
    Simplex (TopCat.of U) k :=
  (TopCat.toSSetObjEquiv _ _).symm ⟨fun x => ⟨TopCat.toSSetObjEquiv X _ σ x,h ⟨x,rfl⟩⟩,
    (TopCat.toSSetObjEquiv X _ σ).continuous.subtype_mk _⟩

theorem post_lift (U : Set X) (σ : Simplex X k) (h : range (TopCat.toSSetObjEquiv X _ σ)⊆U) :
    post (embed U) (liftSimplex U σ h)=σ := by
  apply (TopCat.toSSetObjEquiv X _).injective
  rw [post_map]
  unfold liftSimplex
  rw [Equiv.apply_symm_apply]
  rfl

theorem post_injective (U : Set X) : Injective (post (k := k) (embed U)) := by
  intro σ τ eq
  apply (TopCat.toSSetObjEquiv _ _).injective
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have h := congrArg (fun s : Simplex X k => TopCat.toSSetObjEquiv X _ s x) eq
  simp only [post_map,ContinuousMap.comp_apply] at h
  exact h

theorem post_inside (U : Set X) (σ : Simplex (TopCat.of U) k) :
    range (TopCat.toSSetObjEquiv X _ (post (embed U) σ))⊆U := by
  rw [post_map]
  rintro _ ⟨x,rfl⟩
  exact (TopCat.toSSetObjEquiv _ _ σ x).property

/-- Extension to the whole free chain module of the inverse on supported simplices. -/
def retract (U : Set X) (k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain (TopCat.of U) k :=
  Finsupp.linearCombination ℤ fun σ =>
    if h : range (TopCat.toSSetObjEquiv X _ σ)⊆U then atom (liftSimplex U σ h) else 0

theorem retract_post (U : Set X) (σ : Simplex (TopCat.of U) k) :
    retract U k (atom (post (embed U) σ))=atom σ := by
  simp only [retract,atom,Finsupp.linearCombination_single,one_smul,dif_pos (post_inside U σ)]
  apply congrArg (fun v => Finsupp.single v (1:ℤ))
  apply post_injective U
  exact post_lift _ _ _

theorem retract_push (U : Set X) (c : SingularChain (TopCat.of U) k) :
    retract U k (push (embed U) k c)=c :=
  on_atoms ((retract U k).comp (push (embed U) k)) LinearMap.id
    (fun σ => by simp only [LinearMap.comp_apply,push_atom,retract_post,LinearMap.id_apply]) c

theorem range_push (U : Set X) (k : ℕ) : (push (embed U) k).range=inside X U k := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    refine SingularSubdivision.SmallChains.map_supported
      (↑c.support : Set (Simplex (TopCat.of U) k)) (inside X U k)
      (push (embed U) k) ?_ c (Finsupp.mem_supported_support ℤ c)
    intro σ _
    change push (embed U) k (atom σ)∈_
    rw [push_atom]
    exact Finsupp.single_mem_supported ℤ 1 (post_inside U σ)
  · intro c hc
    refine SingularSubdivision.SmallChains.map_supported
      ({σ : Simplex X k | range (TopCat.toSSetObjEquiv X _ σ)⊆U} : Set (Simplex X k))
      (push (embed U) k).range LinearMap.id ?_ c hc
    intro σ hσ
    exact ⟨atom (liftSimplex U σ hσ),by rw [push_atom,post_lift] <;> rfl⟩

def basisEquiv (U : Set X) (k : ℕ) : SingularChain (TopCat.of U) k ≃ₗ[ℤ] inside X U k :=
  (LinearEquiv.ofInjective (push (embed U) k) (fun a b e => by
    rw [← retract_push U a,← retract_push U b,e])).trans (LinearEquiv.ofEq _ _ (range_push U k))

@[simp] theorem basisEquiv_val (U : Set X) (k : ℕ) (c : SingularChain (TopCat.of U) k) :
    (basisEquiv U k c).val=push (embed U) k c := rfl

def subD (U : Set X) (k : ℕ) : inside X U (k+1) →ₗ[ℤ] inside X U k :=
  ((differential X k).comp (inside X U (k+1)).subtype).codRestrict _ fun c => differential_inside c.property

def subComplex (U : Set X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (inside X U k)) (fun k => ModuleCat.ofHom (subD U k))
    (fun k => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun c => Subtype.ext (differential_squared X k c.val))

@[simp] theorem subComplex_d (U : Set X) (k : ℕ) : (subComplex U).d (k+1) k=ModuleCat.ofHom (subD U k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (inside X U j))
    (fun j : ℕ => ModuleCat.ofHom (subD U j)) k

def supportedIso (U : Set X) : complex (TopCat.of U) ≅ subComplex U :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (basisEquiv U k).toModuleIso) (by
    intro i j h
    obtain rfl : j+1=i := h
    rw [complex_d,subComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun c => Subtype.ext (push_differential (embed U) c).symm)

def subIncl {V U : Set X} (h : V⊆U) (k : ℕ) : inside X V k →ₗ[ℤ] inside X U k :=
  Submodule.inclusion (in_mono h)

def inclusionComplex {V U : Set X} (h : V⊆U) : subComplex V ⟶ subComplex U :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (subIncl h k)) (fun k => by
    rw [subComplex_d,subComplex_d]
    rfl)

theorem supportedIso_natural {V U : Set X} (h : V⊆U) :
    mapComplex (nested h) ≫ (supportedIso U).hom=(supportedIso V).hom ≫ inclusionComplex h := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ c : SingularChain (TopCat.of V) k, _
  intro c
  apply Subtype.ext
  change push (embed U) k (push (nested h) k c)=push (embed V) k c
  rw [push_comp,nested_embed]

def dropped (U V : Set X) (k : ℕ) : Submodule ℤ (inside X U k) :=
  (inside X V k).comap (inside X U k).subtype

abbrev RelativeGroup (U V : Set X) (k : ℕ) := inside X U k ⧸ dropped U V k

theorem range_subIncl {V U : Set X} (h : V⊆U) (k : ℕ) : (subIncl h k).range=dropped U V k := by
  ext c
  constructor
  · rintro ⟨v,rfl⟩
    exact v.property
  · intro hc
    exact ⟨⟨c.val,hc⟩,Subtype.ext rfl⟩

def diffQ (U V : Set X) (k : ℕ) : RelativeGroup U V (k+1) →ₗ[ℤ] RelativeGroup U V k :=
  (dropped U V (k+1)).mapQ _ (subD U k) (fun _ hc => differential_inside hc)

theorem diffQ_mk (U V : Set X) (k : ℕ) (c : inside X U (k+1)) :
    diffQ U V k ((dropped U V (k+1)).mkQ c)=(dropped U V k).mkQ (subD U k c) := rfl

def quotientComplex (U V : Set X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (RelativeGroup U V k)) (fun k => ModuleCat.ofHom (diffQ U V k))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨c,rfl⟩ := (dropped U V (k+2)).mkQ_surjective q
      change diffQ U V k (diffQ U V (k+1) ((dropped U V (k+2)).mkQ c))=0
      rw [diffQ_mk,diffQ_mk]
      have h : subD U k (subD U (k+1) c)=0 := Subtype.ext (differential_squared X k c.val)
      rw [h,map_zero])

@[simp] theorem quotientComplex_d (U V : Set X) (k : ℕ) :
    (quotientComplex U V).d (k+1) k=ModuleCat.ofHom (diffQ U V k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (RelativeGroup U V j))
    (fun j : ℕ => ModuleCat.ofHom (diffQ U V j)) k

def quotientProjection (U V : Set X) : subComplex U ⟶ quotientComplex U V :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (dropped U V k).mkQ) (fun k => by
    rw [subComplex_d,quotientComplex_d]
    rfl)

theorem project_condition {U V : Set X} (h : V⊆U) :
    inclusionComplex h ≫ quotientProjection U V=0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact (Submodule.Quotient.mk_eq_zero _).mpr c.property

def quotientCofork {U V : Set X} (h : V⊆U) : CokernelCofork (inclusionComplex h) :=
  CokernelCofork.ofπ (quotientProjection U V) (project_condition h)

def quotientIsColimit {U V : Set X} (h : V⊆U) : IsColimit (quotientCofork h) :=
  HomologicalComplex.isColimitOfEval _ _ fun k =>
    (CokernelCofork.isColimitMapCoconeEquiv (quotientCofork h) (HomologicalComplex.eval _ _ k)).symm
      (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom (subIncl h k)) (ModuleCat.ofHom (dropped U V k).mkQ)
        (LinearMap.exact_iff.mpr (by
          change (dropped U V k).mkQ.ker=(subIncl h k).range
          rw [range_subIncl,Submodule.ker_mkQ])) (dropped U V k).mkQ_surjective)

def cokernelToQuotient {U V : Set X} (h : V⊆U) :
    cokernel (inclusionComplex h) ≅ quotientComplex U V :=
  (cokernelIsCokernel (inclusionComplex h)).coconePointUniqueUpToIso (quotientIsColimit h)

/-- The relative complex of the actual pair of nested topological
subspaces, identified with the quotient of chains supported in U by
those supported in V in the original space. -/
def actualRelativeIso {U V : Set X} (h : V⊆U) :
    nativeRelative (actualPair h) ≅ quotientComplex U V :=
  (relativeIso (actualPair h)).symm ≪≫
    cokernel.mapIso (mapComplex (nested h)) (inclusionComplex h) (supportedIso V) (supportedIso U)
      (supportedIso_natural h) ≪≫ cokernelToQuotient h

def actualHomologyIso {U V : Set X} (h : V⊆U) (k : ℕ) :
    (LocalRelativeHomology.integral k).obj (actualPair h) ≅ (quotientComplex U V).homology k :=
  (HomologicalComplex.homologyFunctor IntMod _ k).mapIso (actualRelativeIso h)

#print axioms basisEquiv
#print axioms supportedIso_natural
#print axioms quotientIsColimit
#print axioms actualRelativeIso
#print axioms actualHomologyIso

end CriticalEmbedding.Coefficients.SupportedSingular
