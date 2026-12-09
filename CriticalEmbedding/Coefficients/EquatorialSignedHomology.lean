import CriticalEmbedding.Coefficients.EquatorialMarkedHomology
import CriticalEmbedding.Coefficients.SignedTopologicalHomotopy

/-!
# Signed integral homology of the original equatorial inclusion

The original equatorial homotopy fixes the mark and the point of every
marking cover. Its actual lifted prism therefore commutes with the deck
map. The small inclusion induces an isomorphism on signed integral
homology, with precisely that deck map in both chain quotients.
No orientation or sheet is chosen. The statement precedes deletion of
the exceptional locus and does not assert that such deletion is harmless.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function CategoryTheory HomologicalComplex Stress AngularPolynomial
  Incidence.OldRows Incidence.FundedGraph
open scoped Classical Topology InnerProductSpace

variable {n : ℕ} {E V J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J]
variable (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
  (kernel : Torus (n/20) → Submodule ℝ V)
  (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
  (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)

local notation "Mk" => ProjectiveMark (E := E) A

variable {O : Type} [TopologicalSpace O]
local notation "Lift" π:max => MarkedPullback (E := E) (O := O) A kernel row c radius π
local notation "Little" π:max => {t : Lift π // PullbackSmall A kernel row c radius π t}
local notation "equiv" π:max => pullbackSmallEquiv (E := E) (O := O) A kernel row c radius π

def originalSmallHomotopy (π : C(O,Mk)) :
    TopCat.Homotopy
      ((TopCat.ofHom (equiv π).toFun) ≫ (TopCat.ofHom (equiv π).invFun))
      (𝟙 (TopCat.of (Little π))) where
  toFun z := ⟨pullbackHomotopy A kernel row c radius π z.1 z.2.val,
    pullbackHomotopy_small A kernel row c radius π z.1 z.2.val z.2.property⟩
  continuous_toFun := ((pullbackHomotopy_continuous A kernel row c radius π).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := rfl
  map_one_left x := Subtype.ext (pullbackHomotopy_one A kernel row c radius π x.val)

def originalLargeHomotopy (π : C(O,Mk)) :
    TopCat.Homotopy
      ((TopCat.ofHom (equiv π).invFun) ≫ (TopCat.ofHom (equiv π).toFun))
      (𝟙 (TopCat.of (Lift π))) where
  toFun z := pullbackHomotopy A kernel row c radius π z.1 z.2
  continuous_toFun := pullbackHomotopy_continuous A kernel row c radius π
  map_zero_left x := rfl
  map_one_left := pullbackHomotopy_one A kernel row c radius π

variable (π : C(O, ProjectiveMark (E := E) A)) (δ : C(O,O)) (overBase : ∀ o,π (δ o)=π o)

def pullbackDeck : TopCat.of (Lift π) ⟶ TopCat.of (Lift π) :=
  TopCat.ofHom (pullbackMap A kernel row c radius π π δ overBase)

def smallPullbackDeck : TopCat.of (Little π) ⟶ TopCat.of (Little π) :=
  TopCat.ofHom (pullbackSmallMap A kernel row c radius π π δ overBase)

theorem pullbackDeck_involutive (hδ : Involutive δ) :
    Involutive (pullbackDeck A kernel row c radius π δ overBase) := by
  intro x
  apply Subtype.ext
  exact Prod.ext rfl (hδ x.val.2)

theorem smallPullbackDeck_involutive (hδ : Involutive δ) :
    Involutive (smallPullbackDeck A kernel row c radius π δ overBase) := by
  intro x
  apply Subtype.ext
  exact pullbackDeck_involutive A kernel row c radius π δ overBase hδ x.val

theorem pullbackDeck_forward :
    smallPullbackDeck A kernel row c radius π δ overBase ≫ TopCat.ofHom (equiv π).toFun=
      TopCat.ofHom (equiv π).toFun ≫ pullbackDeck A kernel row c radius π δ overBase := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

theorem pullbackDeck_inverse :
    pullbackDeck A kernel row c radius π δ overBase ≫ TopCat.ofHom (equiv π).invFun=
      TopCat.ofHom (equiv π).invFun ≫ smallPullbackDeck A kernel row c radius π δ overBase := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- Equivariance holds throughout the actual original homotopy. -/
theorem originalSmallHomotopy_equivariant (t : unitInterval) (x : Little π) :
    originalSmallHomotopy (E := E) (O := O) A kernel row c radius π
        (t,smallPullbackDeck A kernel row c radius π δ overBase x)=
      smallPullbackDeck A kernel row c radius π δ overBase
        (originalSmallHomotopy (E := E) (O := O) A kernel row c radius π (t,x)) := rfl

theorem originalLargeHomotopy_equivariant (t : unitInterval) (x : Lift π) :
    originalLargeHomotopy (E := E) (O := O) A kernel row c radius π
        (t,pullbackDeck A kernel row c radius π δ overBase x)=
      pullbackDeck A kernel row c radius π δ overBase
        (originalLargeHomotopy (E := E) (O := O) A kernel row c radius π (t,x)) := rfl

/-- The forward map is induced by the very same polynomial-zero
inclusion, on the two actual signed chain complexes. -/
def signedPullbackHomologyIso (k : ℕ) :
    (SignedChainComplex.complex (smallPullbackDeck A kernel row c radius π δ overBase)).homology k ≅
      (SignedChainComplex.complex (pullbackDeck A kernel row c radius π δ overBase)).homology k :=
  EquivariantSingularHomotopy.signed_homologyIso
    (smallPullbackDeck A kernel row c radius π δ overBase)
    (pullbackDeck A kernel row c radius π δ overBase)
    (TopCat.ofHom (equiv π).toFun) (TopCat.ofHom (equiv π).invFun)
    (pullbackDeck_forward A kernel row c radius π δ overBase)
    (pullbackDeck_inverse A kernel row c radius π δ overBase)
    (originalSmallHomotopy (E := E) (O := O) A kernel row c radius π)
    (originalLargeHomotopy (E := E) (O := O) A kernel row c radius π)
    (originalSmallHomotopy_equivariant A kernel row c radius π δ overBase)
    (originalLargeHomotopy_equivariant A kernel row c radius π δ overBase) k

@[simp] theorem signedPullbackHomologyIso_hom (k : ℕ) :
    (signedPullbackHomologyIso A kernel row c radius π δ overBase k).hom=
      homologyMap (SignedChainComplex.mapComplex
        (smallPullbackDeck A kernel row c radius π δ overBase)
        (pullbackDeck A kernel row c radius π δ overBase)
        (TopCat.ofHom (equiv π).toFun)
        (pullbackDeck_forward A kernel row c radius π δ overBase)) k := rfl

@[simp] theorem signedPullbackHomologyIso_inv (k : ℕ) :
    (signedPullbackHomologyIso A kernel row c radius π δ overBase k).inv=
      homologyMap (SignedChainComplex.mapComplex
        (pullbackDeck A kernel row c radius π δ overBase)
        (smallPullbackDeck A kernel row c radius π δ overBase)
        (TopCat.ofHom (equiv π).invFun)
        (pullbackDeck_inverse A kernel row c radius π δ overBase)) k := rfl

#print axioms pullbackDeck_involutive
#print axioms originalSmallHomotopy_equivariant
#print axioms signedPullbackHomologyIso
#print axioms signedPullbackHomologyIso_hom

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
