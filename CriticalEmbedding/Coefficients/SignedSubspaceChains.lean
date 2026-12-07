import CriticalEmbedding.Coefficients.SignedSupportExcision
import CriticalEmbedding.Coefficients.SignedChainComplex
import CriticalEmbedding.Coefficients.SupportedSingularPairs

/-!
# Signed singular chains on the actual invariant subspace

Restrict the original deck map to an invariant subspace. Extension of
singular simplices is injective after taking signed coinvariants because
the actual support retraction commutes with the deck map. Its image is
exactly the signed support module. These identifications commute with
the boundary and with every nested inclusion of invariant subspaces.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedSubspaceChains

open CategoryTheory CategoryTheory.Limits Function Set
open SignedSingular SignedExcision SingularSubdivision.Realization
open scoped Classical

abbrev IntMod := SingularChainComparison.IntMod

variable {X : TopCat.{0}} {k : ℕ}

def deck (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) : TopCat.of U ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨τ x.val,(hU x.val).mpr x.property⟩,
    (τ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem deck_embed (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) :
    deck τ U hU ≫ SupportedSingular.embed U=SupportedSingular.embed U ≫ τ := rfl

theorem retract_atom (U : Set X) (σ : Simplex X k) :
    SupportedSingular.retract U k (atom σ)=
      if h : range (TopCat.toSSetObjEquiv X _ σ)⊆U then
        atom (SupportedSingular.liftSimplex U σ h) else 0 := by
  simp only [SupportedSingular.retract,atom,Finsupp.linearCombination_single,one_smul]

theorem push_retract (U : Set X) (c : SingularChain X k) :
    push (SupportedSingular.embed U) k (SupportedSingular.retract U k c)=cut U k c := by
  refine on_atoms ((push (SupportedSingular.embed U) k).comp (SupportedSingular.retract U k))
    (cut U k) ?_ c
  intro σ
  simp only [LinearMap.comp_apply,retract_atom,cut_atom]
  split_ifs <;> simp only [push_atom,SupportedSingular.post_lift,map_zero]

/-- Equivariance is derived from the genuine support cut and extension,
so no ordinary cycle representative is assumed at the quotient level. -/
theorem retract_equivariant (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (c : SingularChain X k) :
    SupportedSingular.retract U k (push τ k c)=
      push (deck τ U hU) k (SupportedSingular.retract U k c) := by
  apply (show Function.LeftInverse (SupportedSingular.retract U k)
    (push (SupportedSingular.embed U) k) from SupportedSingular.retract_push U).injective
  rw [push_retract,cut_push τ U hU,push_comp,deck_embed,← push_comp,push_retract]

def extension (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (k : ℕ) :
    ChainGroup (deck τ U hU) k →ₗ[ℤ] ChainGroup τ k :=
  SignedSingular.map (deck τ U hU) τ (SupportedSingular.embed U) (deck_embed τ U hU) k

def retraction (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (k : ℕ) :
    ChainGroup τ k →ₗ[ℤ] ChainGroup (deck τ U hU) k :=
  SignedCoinvariant.descend (push τ k) (push (deck τ U hU) k)
    (SupportedSingular.retract U k) (retract_equivariant τ U hU)

@[simp] theorem extension_project (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (c : SingularChain (TopCat.of U) k) :
    extension τ U hU k (projection (deck τ U hU) k c)=
      projection τ k (push (SupportedSingular.embed U) k c) := rfl

@[simp] theorem retraction_project (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (c : SingularChain X k) :
    retraction τ U hU k (projection τ k c)=
      projection (deck τ U hU) k (SupportedSingular.retract U k c) := rfl

theorem retraction_extension (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (q : ChainGroup (deck τ U hU) k) :
    retraction τ U hU k (extension τ U hU k q)=q := by
  obtain ⟨c,rfl⟩ := projection_surjective (deck τ U hU) k q
  rw [extension_project,retraction_project,SupportedSingular.retract_push]

theorem range_extension (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (k : ℕ) :
    (extension τ U hU k).range=inside τ U k := by
  apply le_antisymm
  · rintro q ⟨a,rfl⟩
    obtain ⟨c,rfl⟩ := projection_surjective (deck τ U hU) k a
    refine ⟨push (SupportedSingular.embed U) k c,?_,rfl⟩
    rw [← SupportedSingular.range_push]
    exact ⟨c,rfl⟩
  · rintro q ⟨c,hc,rfl⟩
    rw [← SupportedSingular.range_push] at hc
    obtain ⟨a,rfl⟩ := hc
    exact ⟨projection (deck τ U hU) k a,rfl⟩

def basisEquiv (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (k : ℕ) :
    ChainGroup (deck τ U hU) k ≃ₗ[ℤ] inside τ U k :=
  (LinearEquiv.ofInjective (extension τ U hU k)
    (show Function.LeftInverse (retraction τ U hU k) (extension τ U hU k)
      from retraction_extension τ U hU).injective).trans
    (LinearEquiv.ofEq _ _ (range_extension τ U hU k))

@[simp] theorem basisEquiv_val (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (k : ℕ) (q : ChainGroup (deck τ U hU) k) :
    (basisEquiv τ U hU k q).val=extension τ U hU k q := rfl

def subD (τ : X ⟶ X) (U : Set X) (k : ℕ) : inside τ U (k+1) →ₗ[ℤ] inside τ U k :=
  ((boundary τ k).comp (inside τ U (k+1)).subtype).codRestrict _
    fun q => boundary_inside τ q.property

def subComplex (τ : X ⟶ X) (U : Set X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (inside τ U k))
    (fun k => ModuleCat.ofHom (subD τ U k)) (fun k => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun q => Subtype.ext (boundary_squared τ q.val))

@[simp] theorem subComplex_d (τ : X ⟶ X) (U : Set X) (k : ℕ) :
    (subComplex τ U).d (k+1) k=ModuleCat.ofHom (subD τ U k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (inside τ U j))
    (fun j : ℕ => ModuleCat.ofHom (subD τ U j)) k

/-- The supported complex is the actual signed complex of the original
invariant subspace, with its restricted original deck map. -/
def supportedIso (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) :
    SignedChainComplex.complex (deck τ U hU) ≅ subComplex τ U :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (basisEquiv τ U hU k).toModuleIso) (by
    intro i j h
    obtain rfl : j+1=i := h
    rw [SignedChainComplex.complex_d,subComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => Subtype.ext
      (map_boundary (deck τ U hU) τ (SupportedSingular.embed U) (deck_embed τ U hU) q).symm)

def subIncl (τ : X ⟶ X) {V U : Set X} (h : V⊆U) (k : ℕ) : inside τ V k →ₗ[ℤ] inside τ U k :=
  Submodule.inclusion (inside_mono τ h)

def inclusionComplex (τ : X ⟶ X) {V U : Set X} (h : V⊆U) : subComplex τ V ⟶ subComplex τ U :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (subIncl τ h k)) (fun k => by
    rw [subComplex_d,subComplex_d]
    rfl)

theorem deck_nested (τ : X ⟶ X) {V U : Set X} (h : V⊆U)
    (hV : Invariant τ V) (hU : Invariant τ U) :
    deck τ V hV ≫ SupportedSingular.nested h=SupportedSingular.nested h ≫ deck τ U hU := rfl

def originalInclusion (τ : X ⟶ X) {V U : Set X} (h : V⊆U)
    (hV : Invariant τ V) (hU : Invariant τ U) :
    SignedChainComplex.complex (deck τ V hV) ⟶ SignedChainComplex.complex (deck τ U hU) :=
  SignedChainComplex.mapComplex (deck τ V hV) (deck τ U hU)
    (SupportedSingular.nested h) (deck_nested τ h hV hU)

theorem supportedIso_natural (τ : X ⟶ X) {V U : Set X} (h : V⊆U)
    (hV : Invariant τ V) (hU : Invariant τ U) :
    originalInclusion τ h hV hU ≫ (supportedIso τ U hU).hom=
      (supportedIso τ V hV).hom ≫ inclusionComplex τ h := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := projection_surjective (deck τ V hV) k q
  apply Subtype.ext
  change projection τ k (push (SupportedSingular.embed U) k
      (push (SupportedSingular.nested h) k c))=
    projection τ k (push (SupportedSingular.embed V) k c)
  rw [push_comp,SupportedSingular.nested_embed]

#print axioms retract_equivariant
#print axioms retraction_extension
#print axioms range_extension
#print axioms supportedIso
#print axioms supportedIso_natural

end CriticalEmbedding.Coefficients.SignedSubspaceChains
