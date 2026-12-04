import CriticalEmbedding.Foundations.Phase1.NormalBundle
import CriticalEmbedding.Foundations.Phase1.TrueFormBundle
import CriticalEmbedding.Foundations.Phase1.KernelLift

/-! The actual second fundamental form, on the symmetric square of the true
tangent fiber, is a smooth morphism to the Euclidean normal bundle of the
same immersion. The target is the literal submodule used by the original
second fundamental form. -/

noncomputable section

open Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped ContDiff TensorProduct

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] normalCotangentModelInner

private local instance normalFormRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance normalFormSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {N : ℕ}

private local instance normalFormStressNormed (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance normalFormStressSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance normalFormStressSmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

private local instance normalFormCotangentNormed (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))

private local instance normalFormCotangentSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))

local notation "A" => EuclideanSpace ℝ (Fin N)
local notation "Z" => KernelAtlasModel A (StrongDual ℝ E)

/-- Restricting the ambient form to the known normal subspace gives exactly
the existing normal-valued second form on each stress fiber. -/
theorem stressTrueSecondFormNormal_eq_codRestrict (F : M → A) (hF : ContMDiff I 𝓘(ℝ, A) ∞ F)
    (x : M) :
    stressTrueSecondFormNormal F hF x = (stressTrueSecondFormAmbient F hF x).codRestrict
      (normalSpace (I := I) F x) (stressTrueSecondFormAmbient_mem_normal F hF x) := by
  ext q
  rfl

/-- For a smooth immersion, its original second form is a smooth Hom-section
from its actual stress bundle to its actual normal bundle. -/
theorem contMDiff_stressTrueSecondFormNormal (F : M → A) (hF : ContMDiff I 𝓘(ℝ, A) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, A) F x)) :
    let p := immersionNormalPrebundle F hF hi
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] Z)) ∞
      (fun x ↦ TotalSpace.mk' (SymmetricSquare E →L[ℝ] Z)
        (E := fun y : M ↦ (stressBundleCore I M).Fiber y →L[ℝ] normalSpace (I := I) F y) x (stressTrueSecondFormNormal F hF x)) := by
  let D := stressTrueSecondFormAmbient F hF
  let P := fun (K : M → Submodule ℝ A) (p : VectorPrebundle ℝ Z (fun x ↦ K x)) ↦
    ∀ hc : ∀ x u, D x u ∈ K x,
      letI := p.totalSpaceTopology
      letI := p.toFiberBundle
      letI := p.toVectorBundle
      ContMDiff I (I.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] Z)) ∞
        (fun x ↦ TotalSpace.mk' (SymmetricSquare E →L[ℝ] Z)
          (E := fun y : M ↦ (stressBundleCore I M).Fiber y →L[ℝ] K y) x ((D x).codRestrict (K x) (hc x)))
  have hn : P (normalSpace (I := I) F) (immersionNormalPrebundle F hF hi) := by
    apply immersionNormalPrebundle_induction F hF hi P
    intro hc
    exact bundleKernelCodRestrict_contMDiff I A (StrongDual ℝ E) (Bundle.Trivial M A)
      (fun x ↦ StrongDual ℝ (TangentSpace I x)) (immersionNormalRow (I := I) F)
      (contMDiff_immersionNormalRow F hF) (fun x ↦ immersionNormalRow_surjective F x (hi x))
      (SymmetricSquare E) (stressBundleCore I M).Fiber D hc (contMDiff_stressTrueSecondFormAmbient F hF hi)
  have heq : stressTrueSecondFormNormal F hF = fun x ↦
      (D x).codRestrict (normalSpace (I := I) F x) (stressTrueSecondFormAmbient_mem_normal F hF x) :=
    funext (stressTrueSecondFormNormal_eq_codRestrict F hF)
  rw [heq]
  exact hn (stressTrueSecondFormAmbient_mem_normal F hF)

end CriticalEmbedding.Phase1
