import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.NativePhysicalRowRank

/-! Invertible row Grams throughout the closed tube of a sampling template. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Manifold MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff Matrix.Norms.Elementwise

variable {n N m h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
variable {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
  {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

local notation "Model" => CriticalEmbedding.E n
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
local notation "Yout" => CriticalEmbedding.E h

/-- Vary only the row in the template's perturbation box. The marked
section stays in the guard and gives a physical sample for that row. -/
theorem ReferenceOutputRoom.SamplingTemplate.row_gram_isInvertible
    {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ Model}
    {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d, Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (F : S →L[ℝ] Yout)
    (close : ‖F - outputOrbitShape (i.shape packet) z.val‖ ≤ ρ) :
    (CriticalEmbedding.Phase1.metricRowGram metric F).IsInvertible := by
  obtain ⟨k,hk⟩ := T.cover z
  have works := (T.haar_box k z hk z.val (by simpa only [dist_self] using T.positive.le)
    F close (outputOrbitJet (i.jet angular) z.val)
    (by simpa only [sub_self, norm_zero] using T.positive.le)
    (σ z.val.1) (by simpa only [sub_self, norm_zero] using T.positive.le)
    (sg z.val.1) (by simpa only [sub_self, abs_zero] using T.positive.le)).1
  obtain ⟨guard,_,_,_,_,_,_,_,_,_,_,onGuard,_,_⟩ := works
  exact ((onGuard _ guard).1).gram_isInvertible

/-- The same full closed tube has full row rank through its canonical right inverse. -/
theorem ReferenceOutputRoom.SamplingTemplate.surjective_row
    {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ Model}
    {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d, Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (F : S →L[ℝ] Yout)
    (close : ‖F - outputOrbitShape (i.shape packet) z.val‖ ≤ ρ) :
    Function.Surjective F :=
  fun y => ⟨CriticalEmbedding.Phase1.metricRowRightInverse metric F y,
    (T.row_gram_isInvertible z F close).self_apply_inverse y⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.row_gram_isInvertible
#print axioms ReferenceOutputRoom.SamplingTemplate.surjective_row

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
