import CriticalEmbedding.Coefficients.SignedSubspaceChains
import CriticalEmbedding.Coefficients.IntegralHomologyComparison

/-!
# Small signed singular complexes compute the original homology

Subdivision and its actual signed prism supply every representative and
every filling needed to show that the inclusion of the small complex
induces an isomorphism in all degrees. No lifting of a signed cycle to
an ordinary cycle, and no exactness of coinvariants, is used.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedCoverHomology

open CategoryTheory HomologicalComplex Set Function
open SignedSingular SignedExcision SignedSubspaceChains IntegralHomologyComparison

variable {X : TopCat.{0}} {J : Type*} (τ : X ⟶ X) (U : J → Set X)

def smallD (k : ℕ) : smallGroup τ U (k+1) →ₗ[ℤ] smallGroup τ U k :=
  ((boundary τ k).comp (smallGroup τ U (k+1)).subtype).codRestrict _
    fun q => boundary_small τ U q.val q.property

def smallComplex : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (smallGroup τ U k))
    (fun k => ModuleCat.ofHom (smallD τ U k)) (fun k => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun q => Subtype.ext (boundary_squared τ q.val))

theorem smallComplex_d (k : ℕ) :
    (smallComplex τ U).d (k+1) k=ModuleCat.ofHom (smallD τ U k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (smallGroup τ U j))
    (fun j : ℕ => ModuleCat.ofHom (smallD τ U j)) k

theorem small_d_apply (k : ℕ) (q : smallGroup τ U (k+1)) :
    (smallComplex τ U).d (k+1) k q=smallD τ U k q :=
  congrArg (fun g : (smallComplex τ U).X (k+1) ⟶ (smallComplex τ U).X k => g q)
    (smallComplex_d τ U k)

theorem large_d_apply (k : ℕ) (q : ChainGroup τ (k+1)) :
    (SignedChainComplex.complex τ).d (k+1) k q=boundary τ k q :=
  congrArg (fun g : (SignedChainComplex.complex τ).X (k+1) ⟶
    (SignedChainComplex.complex τ).X k => g q) (SignedChainComplex.complex_d τ k)

/-- Inclusion retains the original signed chain, without a new representative. -/
def inclusion : smallComplex τ U ⟶ SignedChainComplex.complex τ :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (smallGroup τ U k).subtype) (fun k => by
    rw [smallComplex_d,SignedChainComplex.complex_d]
    rfl)

theorem small_d_outgoing (k : ℕ) (q : smallGroup τ U k) :
    ((smallComplex τ U).d k (k-1) q).val=outgoing τ k q.val := by
  cases k with
  | zero =>
    rw [(smallComplex τ U).shape 0 0 (by decide)]
    rfl
  | succ k =>
    exact congrArg Subtype.val (small_d_apply τ U k q)

theorem large_d_outgoing (k : ℕ) (q : ChainGroup τ k) :
    (SignedChainComplex.complex τ).d k (k-1) q=outgoing τ k q := by
  cases k with
  | zero =>
    rw [(SignedChainComplex.complex τ).shape 0 0 (by decide)]
    rfl
  | succ k =>
    exact large_d_apply τ k q

def smallCycle (k : ℕ) (q : smallGroup τ U k) (h : outgoing τ k q.val=0) :
    ((smallComplex τ U).sc' (k+1) k (k-1)).g.hom.ker :=
  ⟨q,by
    change (smallComplex τ U).d k (k-1) q=0
    apply Subtype.ext
    rw [small_d_outgoing]
    exact h⟩

/-- The homology map is the original inclusion, in every degree
including zero. The cover may be infinite and the space may be empty. -/
theorem inclusion_homology_isIso (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j)
    (k : ℕ) : IsIso (homologyMap (inclusion τ U) k) := by
  apply chain_isIso (inclusion τ U) k
  apply isIso_of_representatives_and_fillings (chainArrow (inclusion τ U) k)
  · intro y
    let q : ChainGroup τ k := y.val
    have hy : outgoing τ k q=0 :=
      (large_d_outgoing τ k q).symm.trans y.property
    have rep : ∃ s∈smallGroup τ U k,outgoing τ k s=0 ∧
        ∃ b : ChainGroup τ (k+1),boundary τ k b=q-s := by
      cases k with
      | zero =>
        obtain ⟨s,hs,b,hb⟩ := SignedSingular.small_zero_representative τ U hU cover q
        exact ⟨s,hs,rfl,b,hb⟩
      | succ k =>
        exact SignedSingular.small_cycle_representative τ U hU cover q hy
    obtain ⟨s,hs,hz,b,hb⟩ := rep
    refine ⟨smallCycle τ U k ⟨s,hs⟩ hz,b,?_⟩
    change (SignedChainComplex.complex τ).d (k+1) k b=q-s
    exact (large_d_apply τ k b).trans hb
  · intro x hb
    obtain ⟨b,hb⟩ := hb
    let q : smallGroup τ U k := x.val
    let b₀ : ChainGroup τ (k+1) := b
    have h : boundary τ k b₀=q.val :=
      (large_d_apply τ k b₀).symm.trans hb
    have small : boundary τ k b₀∈smallGroup τ U k := by rw [h]; exact q.property
    obtain ⟨a,ha,eq⟩ := SignedSingular.small_filling τ U hU cover b₀ small
    refine ⟨⟨a,ha⟩,?_⟩
    change (smallComplex τ U).d (k+1) k ⟨a,ha⟩=q
    exact (small_d_apply τ U k ⟨a,ha⟩).trans (Subtype.ext (eq.trans h))

def smallHomologyIso (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) :
    (smallComplex τ U).homology k ≅ (SignedChainComplex.complex τ).homology k := by
  letI := inclusion_homology_isIso τ U hU cover k
  exact asIso (homologyMap (inclusion τ U) k)

theorem smallHomologyIso_hom (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) :
    (smallHomologyIso τ U hU cover k).hom=homologyMap (inclusion τ U) k := rfl

/-- A degreewise inclusion of the original support modules is a chain
map; it commutes literally with their inclusions into the ambient complex. -/
def refineCover {K : Type*} (V : K → Set X)
    (h : ∀ k,smallGroup τ U k≤smallGroup τ V k) : smallComplex τ U ⟶ smallComplex τ V :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (Submodule.inclusion (h k))) (fun k => by
    rw [smallComplex_d,smallComplex_d]
    rfl)

theorem refineCover_inclusion {K : Type*} (V : K → Set X)
    (h : ∀ k,smallGroup τ U k≤smallGroup τ V k) :
    refineCover τ U V h ≫ inclusion τ V=inclusion τ U := by
  apply HomologicalComplex.hom_ext
  intro k
  rfl

theorem refineCover_homology_isIso {K : Type*} (V : K → Set X)
    (h : ∀ k,smallGroup τ U k≤smallGroup τ V k)
    (hU : ∀ j,IsOpen (U j)) (coverU : ∀ x,∃ j,x∈U j)
    (hV : ∀ j,IsOpen (V j)) (coverV : ∀ x,∃ j,x∈V j) (k : ℕ) :
    IsIso (homologyMap (refineCover τ U V h) k) := by
  let e := smallHomologyIso τ U hU coverU k
  let f := smallHomologyIso τ V hV coverV k
  have he : homologyMap (refineCover τ U V h) k=e.hom ≫ f.inv := by
    apply (cancel_mono f.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k
    rw [← homologyMap_comp,refineCover_inclusion]
  rw [he]
  infer_instance

#print axioms inclusion_homology_isIso
#print axioms smallHomologyIso_hom
#print axioms refineCover_homology_isIso

end CriticalEmbedding.Coefficients.SignedCoverHomology
