import CriticalEmbedding.SignedPencils.P04.CubicBadProductTargets

/-! # Parametrizing actual failures of the four physical readings

At each group the three alternating matrices are the matrices of the
actual physical bilinear readings. Failure of their evaluation is a
projective low-rank combination. Together with the symmetric rank
alternative this gives a finite list of smooth deficient charts.
-/
noncomputable section

open Module Matrix Set CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise BigOperators

namespace CriticalEmbedding.SignedPencils.P04

abbrev CubicFailureIndex :=
  (Σ r : Fin 9, ((Fin r.val ⊕ Fin (96-r.val)) ≃ Fin 96) × Sym2 (Fin r.val)) ⊕
    (Fin 3 × CubicPairPivot)

def cubicFailureDim : CubicFailureIndex → ℕ
  | .inl ⟨r,_,i⟩ => finrank ℝ ((ℝ × StressRankParameters i (96-r.val)) × (Fin 3 → CubicAlternatingCoordinates))
  | .inr _ => finrank ℝ (CubicSymmetricCoordinates × CubicCombinationParameters)

private def stdSource (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (Fin (finrank ℝ E) → ℝ) ≃L[ℝ] E := (finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv

def cubicFailureChart : (i : CubicFailureIndex) → (Fin (cubicFailureDim i) → ℝ) → CubicStructuredTarget
  | .inl ⟨r,e,i⟩ => cubicSymmetricFailureTarget e i ∘ stdSource _
  | .inr ⟨i,e⟩ => cubicCombinationFailureTarget i e ∘ stdSource _

theorem cubicFailureChart_smooth (i : CubicFailureIndex) : ContDiff ℝ ∞ (cubicFailureChart i) := by
  rcases i with ⟨r,e,i⟩ | ⟨i,e⟩
  · apply ContDiff.comp _ (stdSource _).contDiff
    apply ContDiff.prodMk _ contDiff_snd
    apply contDiff_pi.mpr
    intro j
    apply contDiff_pi.mpr
    intro k
    exact (contDiff_pi.mp (contDiff_pi.mp (cubicSymmetricRankChart_smooth e i) _) j).comp contDiff_fst
  · exact (contDiff_fst.prodMk ((cubicCombinationChart_smooth i e).comp contDiff_snd)).comp (stdSource _).contDiff

theorem cubicFailureChart_dimension (i : CubicFailureIndex) :
    cubicFailureDim i + 3916 ≤ finrank ℝ CubicStructuredTarget := by
  rcases i with ⟨r,e,i⟩ | ⟨i,e⟩
  · exact cubicSymmetricFailureTarget_codimension (by have := r.isLt; omega) i
  · have := cubicCombinationFailureTarget_codimension
    change finrank ℝ (CubicSymmetricCoordinates × CubicCombinationParameters) + 3916 ≤ _
    omega

variable {ι : Type*} [Fintype ι]

def physicalAlternatingMatrices (X F : Matrix ι (Fin 96) ℂ) (i : Fin 3) : CubicRankMatrix :=
  LinearMap.BilinForm.toMatrix' (physicalReadingForms X F i)

def physicalCubicTarget (X F : Matrix ι (Fin 96) ℂ) : CubicStructuredTarget :=
  (symmetricCubicEntries ((phaseRowGram X F).map Complex.re),fun i => alternatingCubicEntries (physicalAlternatingMatrices X F i))

theorem physicalAlternatingMatrices_skew (X F : Matrix ι (Fin 96) ℂ) (i : Fin 3) :
    (physicalAlternatingMatrices X F i).transpose = -(physicalAlternatingMatrices X F i) := by
  apply Matrix.ext
  intro a b
  let B := physicalReadingForms X F i
  let x : Fin 96 → ℝ := Pi.single a 1
  let y : Fin 96 → ℝ := Pi.single b 1
  have h := physicalReadingForms_isAlt X F i
  have hz : B (x+y) (x+y) = 0 := h _
  simp only [map_add,LinearMap.add_apply] at hz
  change B y x = -(B x y)
  linarith [h x,h y]

/-- Dependence at every vector of the *actual* three readings gives a
nonzero coefficient with a rank-two matrix combination in the original
stress basis. -/
theorem physical_failure_low_rank_combination (X F : Matrix ι (Fin 96) ℂ)
    (hbad : ¬ ∃ x : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i x)) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ (∑ i, c i • physicalAlternatingMatrices X F i).rank ≤ 2 := by
  let E := Fin 96 → ℝ
  let read : Module.Dual ℝ E →ₗ[ℝ] E :=
    LinearMap.pi fun k => LinearMap.applyₗ (R := ℝ) (Pi.single k 1)
  let B := fun i => read.comp (physicalReadingForms X F i)
  have hb (x : E) : finrank ℝ (Submodule.span ℝ (range fun i => B i x)) ≤ 2 := by
    by_contra! hh
    have he : LinearIndependent ℝ (fun i => B i x) :=
      linearIndependent_iff_card_le_finrank_span.mpr (by
        change 3 ≤ finrank ℝ (Submodule.span ℝ (range fun i => B i x))
        exact hh)
    exact hbad ⟨x,LinearIndependent.of_comp read he⟩
  obtain ⟨c,hc,_,hr⟩ := exists_rank_le_two_combination B hb
  let M := ∑ i, c i • physicalAlternatingMatrices X F i
  let L := ∑ i, c i • B i
  have he : M.transpose = LinearMap.toMatrix' L := by
    apply Matrix.ext
    intro a b
    change (∑ i, c i • physicalAlternatingMatrices X F i) b a = LinearMap.toMatrix' L a b
    simp only [L,LinearMap.toMatrix'_apply,Matrix.sum_apply,Matrix.smul_apply,LinearMap.sum_apply,
      LinearMap.smul_apply]
    calc
      _ = ∑ i, (c i • (B i) (Pi.single b 1)) a := by
        apply Finset.sum_congr rfl
        intro i _
        rfl
      _ = _ := (map_sum (LinearMap.proj a : (Fin 96 → ℝ) →ₗ[ℝ] ℝ)
        (fun i => c i • (B i) (Pi.single b 1)) Finset.univ).symm
  refine ⟨c,hc,?_⟩
  change M.rank ≤ 2
  rw [← M.rank_transpose,he]
  change finrank ℝ (Matrix.toLin' (LinearMap.toMatrix' L)).range ≤ 2
  rw [Matrix.toLin'_toMatrix']
  exact hr

theorem physical_cubic_failure_chart_covers (X F : Matrix ι (Fin 96) ℂ)
    (hbad : ¬ (9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
      ∃ x : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i x))) :
    ∃ i : CubicFailureIndex, physicalCubicTarget X F ∈ range (cubicFailureChart i) := by
  let S := (phaseRowGram X F).map Complex.re
  let A := physicalAlternatingMatrices X F
  have hS : S.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mp (physicalRealForm_isSymm X F)
  by_cases hr : 9 ≤ S.rank
  · obtain ⟨c,hc,hlo⟩ := physical_failure_low_rank_combination X F (fun h => hbad ⟨hr,h⟩)
    obtain ⟨i,e,w,he⟩ := cubicCombinationChart_covers A (physicalAlternatingMatrices_skew X F) c hc hlo
    let p := (symmetricCubicEntries S,w)
    refine ⟨.inr (i,e),(stdSource _).symm p,?_⟩
    change cubicCombinationFailureTarget i e (stdSource _ ((stdSource _).symm p)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext rfl he
  · obtain ⟨r,e,i,w,he⟩ := cubicSymmetricRankChart_covers S hS (by omega)
    let p := (w,fun k => alternatingCubicEntries (A k))
    refine ⟨.inl ⟨r,e,i⟩,(stdSource _).symm p,?_⟩
    change cubicSymmetricFailureTarget e i (stdSource _ ((stdSource _).symm p)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (congrArg symmetricCubicEntries he) rfl

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.physical_failure_low_rank_combination
#print axioms CriticalEmbedding.SignedPencils.P04.physical_cubic_failure_chart_covers
