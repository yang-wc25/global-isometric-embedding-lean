import CriticalEmbedding.SignedPencils.P02.ExteriorProjectorBundle
import CriticalEmbedding.SignedPencils.P02.ProjectiveGapBundleIso

/-! # Rank cutoff for the actual small bundles in the gap polynomial -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module FiniteProjectorBundle

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Both high coefficients vanish on the same projective gap. The rank
bound is obtained from the spectral projections of the actual pencil. -/
theorem projectiveGap_exterior_truncation {n q : ℕ} (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) (A : V →L[ℝ] (E →L[ℝ] F)) (k : Fin n) (hq : n - k.val < q) :
    kClass ((rightSmallBundle A hE k).exterior q) = 0 ∧
      kClass ((leftSmallBundle A hE hF k).exterior q) = 0 :=
  ⟨exterior_class_eq_zero _ (fun x => (rightSmallBundle_rank A hE k x).le) hq,
   exterior_class_eq_zero _ (fun x => (leftSmallBundle_rank A hE hF k x).le) hq⟩

/-- The complementary isomorphism induces a genuine isomorphism on
each exterior coefficient, before any cancellation of formal series. -/
def projectiveGap_largeExteriorIso {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (A : V →L[ℝ] (E →L[ℝ] F)) (k : Fin n) (q : ℕ) :
    Iso ((rightLargeBundle A hE k).exterior q) ((leftLargeBundle A hE hF k).exterior q) :=
  (projectiveGapComplementIso A hE hF k).exterior q

#print axioms projectiveGap_exterior_truncation
#print axioms projectiveGap_largeExteriorIso

end CriticalEmbedding.SignedPencils.P02
