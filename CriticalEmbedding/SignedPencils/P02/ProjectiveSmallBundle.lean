import CriticalEmbedding.SignedPencils.P02.GramSpectralProjector
import CriticalEmbedding.SignedPencils.P02.ProjectiveGapCover
import CriticalEmbedding.SignedPencils.P02.ProjectorCharts

namespace CriticalEmbedding.SignedPencils.P02

open Set Module Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (A : V →L[ℝ] (E →L[ℝ] F))

/-- The right Gram operator is unchanged by the sign of a unit representative
of the projective parameter. It acts on the untwisted coordinate space. -/
noncomputable def projectiveGram : ProjectiveTestPlane V → (E →L[ℝ] E) :=
  Quotient.lift (fun u => pencilGram (A u.val)) (by
    rintro u v (rfl | rfl)
    · rfl
    · simp only [coe_neg_sphere, map_neg]
      apply ContinuousLinearMap.ext
      intro x
      change (-(A v.val).toLinearMap).adjoint ((-(A v.val).toLinearMap) x) = _
      simp [pencilGram])

theorem continuous_projectiveGram : Continuous (projectiveGram A) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_pencilGram.comp (A.continuous.comp continuous_subtype_val))

/-- The cut in decreasing ordering. Its open set is the manuscript's `U_j`
for `j=n-k>0`. -/
def projectiveCut {n : ℕ} (k : Fin n) : Set (ProjectiveTestPlane V) :=
  {x | projectiveSingularValue A k x < projectiveSingularValue A (k.val - 1) x}

theorem isOpen_projectiveCut {n : ℕ} (k : Fin n) : IsOpen (projectiveCut A k) :=
  isOpen_lt (continuous_projectiveSingularValue A _) (continuous_projectiveSingularValue A _)

noncomputable def projectiveSmallProjector {n : ℕ} (k : Fin n) (x : ProjectiveTestPlane V) :
    E →L[ℝ] E :=
  clusterProjector (projectiveGram A x) (fun i : Fin n => projectiveSingularValue A i x ^ 2)
    (Finset.Iio k).toList (Finset.Ici k).toList

theorem projectiveSmallProjector_mk {n : ℕ} (k : Fin n) (u : sphere (0 : V) 1) :
    projectiveSmallProjector A k (Quotient.mk _ u) = gramSmallProjector k (A u.val) := rfl

theorem continuousOn_projectiveSmallProjector {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) :
    ContinuousOn (projectiveSmallProjector A k) (projectiveCut A k) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_clusterProjector
  · exact (continuous_projectiveGram A).comp continuous_subtype_val
  · intro i
    exact ((continuous_projectiveSingularValue A i).comp continuous_subtype_val).pow 2
  · rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with | _ u =>
    let T := (A u.val).toLinearMap
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
    refine ⟨b.toBasis, ?_⟩
    intro i
    change (T.adjoint ∘ₗ T) (b i) = T.singularValues i ^ 2 • b i
    rw [T.sq_singularValues_fin hn i]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
  · intro i
    simp [lt_or_ge i k]
  · rintro ⟨x, hx⟩ i hi j hj
    simp only [Finset.mem_toList, Finset.mem_Iio] at hi
    simp only [Finset.mem_toList, Finset.mem_Ici] at hj
    induction x using Quotient.inductionOn with | _ u =>
    let T := (A u.val).toLinearMap
    change T.singularValues k < T.singularValues (k.val - 1) at hx
    have hlt := ((T.singularValues_antitone hj).trans_lt hx).trans_le
      (T.singularValues_antitone (by omega : i.val ≤ k.val - 1))
    exact (pow_lt_pow_left₀ hlt (T.singularValues_nonneg _) (by decide : 2 ≠ 0)).ne'

theorem projectiveSmallProjector_rank {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (x : projectiveCut A k) :
    let P := projectiveSmallProjector A k x.val
    P * P = P ∧ finrank ℝ P.toLinearMap.range = n - k.val := by
  rcases x with ⟨x,hx⟩
  induction x using Quotient.inductionOn with | _ u =>
  exact gramSmallProjector_rank hn k (A u.val) hx

/-- Actual local continuous linear charts of the rank-`n-k` image subbundle
in the projective *coordinate* bundle. For the domain of the pencil the
paper's bundle is subsequently tensored with the tautological line. -/
theorem projectiveSmallProjector_local_chart {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (x₀ : projectiveCut A k) :
    let P (x : projectiveCut A k) := projectiveSmallProjector A k x.val
    ∃ U : Set (projectiveCut A k), IsOpen U ∧ x₀ ∈ U ∧
      ∃ L M : U → (E →L[ℝ] E), Continuous L ∧ Continuous M ∧
        (∀ y, L y * M y = 1 ∧ M y * L y = 1) ∧
        (∀ y, L y * P x₀ = P y.val * L y ∧ M y * P y.val = P x₀ * M y) ∧
        (∀ y, (P x₀).toLinearMap.range.map (L y).toLinearMap = (P y.val).toLinearMap.range) := by
  let := FiniteDimensional.complete ℝ E
  exact projector_local_chart _ (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_projectiveSmallProjector A hn k)) (fun x => (projectiveSmallProjector_rank A hn k x).1) x₀

#print axioms projectiveSmallProjector_rank
#print axioms projectiveSmallProjector_local_chart

end CriticalEmbedding.SignedPencils.P02
