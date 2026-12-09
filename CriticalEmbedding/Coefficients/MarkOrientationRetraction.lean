import CriticalEmbedding.Coefficients.EquatorialSignedHomology
import CriticalEmbedding.Coefficients.SignedOrientationFiber

/-!
# The original equatorial inclusion with the marked determinant coefficients

The signed singular complex uses the two primitive generators of the
actual marked determinant group and its continuous negation. The
small-to-large map is the polynomial-zero inclusion. No regularity
of a root or any deletion is used to construct this isomorphism.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function CategoryTheory HomologicalComplex Stress AngularPolynomial IntegralOrientationCover
  Incidence.OldRows Incidence.FundedGraph
open scoped Classical Topology InnerProductSpace

variable {n : ℕ} {E V J ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [Fintype ι] [Fintype κ]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (K : Torus (n/20) → Submodule ℝ V)
  (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ) (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)
local notation "Marks" => ProjectiveMark (E := E) A
variable (T : @Atlas Marks Marks _ (fun k : Marks => markOrientation (E := E) A K ι κ k)
  (fun k => AddSubgroup.toAddCommGroup (markOrientation (E := E) A K ι κ k)))

def orientationProjection : C(T.Total,Marks) := ⟨T.proj,T.isCoveringMap.continuous⟩
def orientationDeck : C(T.Total,T.Total) := ⟨T.deck,T.continuous_deck⟩

local notation "πₒ" => orientationProjection A K T
local notation "τₒ" => orientationDeck A K T

theorem orientationDeck_over (v : T.Total) : πₒ (τₒ v)=πₒ v := rfl
theorem orientationDeck_class (v : T.Total) : (T.primitive (τₒ v)).val= -(T.primitive v).val := T.deck_primitive v

def orientedSmallDeck := smallPullbackDeck A K row c radius πₒ τₒ (orientationDeck_over A K T)
def orientedLargeDeck := pullbackDeck A K row c radius πₒ τₒ (orientationDeck_over A K T)

def markedDeterminantHomologyIso (k : ℕ) :
    (SignedChainComplex.complex (orientedSmallDeck A K row c radius T)).homology k ≅
    (SignedChainComplex.complex (orientedLargeDeck A K row c radius T)).homology k :=
  signedPullbackHomologyIso A K row c radius πₒ τₒ (orientationDeck_over A K T) k

theorem markedDeterminantHomologyIso_hom (k : ℕ) :
    (markedDeterminantHomologyIso A K row c radius T k).hom=
      homologyMap (SignedChainComplex.mapComplex
        (orientedSmallDeck A K row c radius T) (orientedLargeDeck A K row c radius T)
        (TopCat.ofHom (pullbackSmallEquiv A K row c radius πₒ).toFun)
        (pullbackDeck_forward A K row c radius πₒ τₒ (orientationDeck_over A K T))) k := rfl

/-- The coefficient at the original mark is its determinant lattice.
This forward evaluation is intrinsic even though a local read at the
point is used to prove it is invertible. -/
def originalMarkedCoefficient (k : Marks) :
    SignedOrientationFiber.Coefficient (markOrientation A K ι κ k) ≃ₗ[ℤ] markOrientation A K ι κ k :=
  SignedOrientationFiber.coefficientEquiv (T.read (T.atPoint k) k)

theorem originalMarkedCoefficient_class (k : Marks) (v : Primitive (markOrientation A K ι κ k)) :
    originalMarkedCoefficient A K T k (SignedOrientationFiber.classOf v)=v.val := SignedOrientationFiber.read_class v

#print axioms markedDeterminantHomologyIso
#print axioms markedDeterminantHomologyIso_hom
#print axioms originalMarkedCoefficient_class

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
