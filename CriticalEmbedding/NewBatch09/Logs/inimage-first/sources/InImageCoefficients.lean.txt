import GlobalEmbedding.Paper.FrameGramInverseIdentities
import GlobalEmbedding.Paper.SmoothFrameGramCoefficients

/-! Coefficients for a forcing in the image of a finite independent family.
The factor one half compensates for the two ordered terms in the normal
strain (TeX 2586–2595 and 3055–3058). -/

noncomputable section
set_option autoImplicit false
open GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Half of the actual Gram coefficient vector for the family A. -/
def halfFrameCoefficient (A : E →L[ℝ] H) (w : H) : E :=
  (1/2 : ℝ) • ((A.adjoint.comp A).inverse (A.adjoint w))

/-- A genuine image forcing is recovered by twice the synthesized half-coefficient. -/
theorem twice_map_halfFrameCoefficient (A : E →L[ℝ] H) (w : H)
    (hA : Function.Injective A) (hw : w ∈ A.range) :
    (2 : ℝ) • A (halfFrameCoefficient A w) = w := by
  obtain ⟨v, rfl⟩ := hw
  have hleft : (A.adjoint.comp A).inverse (A.adjoint (A v)) = v :=
    congrArg (fun L : E →L[ℝ] E => L v) (frame_gram_inverse_identities A hA).1
  change (2 : ℝ) • A ((1/2 : ℝ) • ((A.adjoint.comp A).inverse (A.adjoint (A v)))) = A v
  rw [hleft, map_smul, smul_smul]
  norm_num

/-- Every coefficient recovering the same image forcing equals its Gram coefficient. -/
theorem halfFrameCoefficient_unique (A : E →L[ℝ] H) (w : H)
    (hA : Function.Injective A) (hw : w ∈ A.range) {e : E} (he : (2 : ℝ) • A e = w) :
    e = halfFrameCoefficient A w := by
  apply hA
  have h := congrArg (fun z : H => (1/2 : ℝ) • z)
    (he.trans (twice_map_halfFrameCoefficient A w hA hw).symm)
  simpa only [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] using h

/-- Regularity of the explicit coefficient field follows from regularity
of the true Gram inverse and evaluation on the prescribed forcing. -/
theorem contDiffOn_halfFrameCoefficient {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → E →L[ℝ] H) (w : X → H) {O : Set X} {k : ℕ∞ω}
    (hAreg : ContDiffOn ℝ k A O) (hwreg : ContDiffOn ℝ k w O)
    (hinj : ∀ x ∈ O, Function.Injective (A x)) :
    ContDiffOn ℝ k (fun x => halfFrameCoefficient (A x) (w x)) O := by
  have hleft := (smooth_frame_gram_coefficients A hAreg.contMDiffOn hinj).contDiffOn
  exact (hleft.clm_apply hwreg).const_smul (1/2 : ℝ)

end CriticalEmbedding.NewBatch09
