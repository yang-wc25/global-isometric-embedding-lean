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

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

local instance (k : Marks) : AddCommGroup ↥(markOrientation (E := E) A K ι κ k) :=
  AddSubgroup.toAddCommGroup (markOrientation (E := E) A K ι κ k)
local notation "MarkFibers" => (fun k : Marks => ↥(markOrientation (E := E) A K ι κ k))
local notation "MarkGroups" => (fun k : Marks => AddSubgroup.toAddCommGroup (markOrientation (E := E) A K ι κ k))
variable (T : @Atlas Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups)
local notation "MarkSheets" => (@Atlas.Total Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T)

include T

def orientationProjection : C(MarkSheets,Marks) :=
  ⟨@Atlas.proj Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T,
    (@Atlas.isCoveringMap Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T).continuous⟩
def orientationDeck : C(MarkSheets,MarkSheets) :=
  ⟨@Atlas.deck Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T,
    @Atlas.continuous_deck Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T⟩

local notation "πₒ" => orientationProjection (E := E) (ι := ι) (κ := κ) A K T
local notation "τₒ" => orientationDeck (E := E) (ι := ι) (κ := κ) A K T

theorem orientationDeck_over (v : MarkSheets) : πₒ (τₒ v)=πₒ v := rfl
theorem orientationDeck_class (v : MarkSheets) :
    (@Atlas.primitive Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T (τₒ v)).val=
      -(@Atlas.primitive Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T v).val :=
  @Atlas.deck_primitive Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T v

def orientedSmallDeck := smallPullbackDeck (E := E) (O := MarkSheets) A K row c radius πₒ τₒ (orientationDeck_over (E := E) (ι := ι) (κ := κ) A K T)
def orientedLargeDeck := pullbackDeck (E := E) (O := MarkSheets) A K row c radius πₒ τₒ (orientationDeck_over (E := E) (ι := ι) (κ := κ) A K T)

def markedDeterminantHomologyIso (k : ℕ) :
    (SignedChainComplex.complex (orientedSmallDeck (E := E) (ι := ι) (κ := κ) A K row c radius T)).homology k ≅
    (SignedChainComplex.complex (orientedLargeDeck (E := E) (ι := ι) (κ := κ) A K row c radius T)).homology k :=
  signedPullbackHomologyIso (E := E) (O := MarkSheets) A K row c radius πₒ τₒ (orientationDeck_over (E := E) (ι := ι) (κ := κ) A K T) k

theorem markedDeterminantHomologyIso_hom (k : ℕ) :
    (markedDeterminantHomologyIso (E := E) (ι := ι) (κ := κ) A K row c radius T k).hom=
      homologyMap (SignedChainComplex.mapComplex
        (orientedSmallDeck (E := E) (ι := ι) (κ := κ) A K row c radius T) (orientedLargeDeck (E := E) (ι := ι) (κ := κ) A K row c radius T)
        (TopCat.ofHom (pullbackSmallEquiv (E := E) (O := MarkSheets) A K row c radius πₒ).toFun)
        (pullbackDeck_forward (E := E) (O := MarkSheets) A K row c radius πₒ τₒ (orientationDeck_over (E := E) (ι := ι) (κ := κ) A K T))) k := rfl

/-- The coefficient at the original mark is its determinant lattice.
This forward evaluation is intrinsic even though a local read at the
point is used to prove it is invertible. -/
def originalMarkedCoefficient (k : Marks) :
    SignedOrientationFiber.Coefficient (markOrientation A K ι κ k) ≃ₗ[ℤ] markOrientation A K ι κ k :=
  SignedOrientationFiber.coefficientEquiv (@Atlas.read Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T
    (@Atlas.atPoint Marks Marks (inferInstanceAs (TopologicalSpace Marks)) MarkFibers MarkGroups T k) k)

theorem originalMarkedCoefficient_class (k : Marks) (v : Primitive (markOrientation A K ι κ k)) :
    originalMarkedCoefficient (E := E) (ι := ι) (κ := κ) A K T k (SignedOrientationFiber.classOf v)=v.val := SignedOrientationFiber.read_class v

#print axioms markedDeterminantHomologyIso
#print axioms markedDeterminantHomologyIso_hom
#print axioms originalMarkedCoefficient_class

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
