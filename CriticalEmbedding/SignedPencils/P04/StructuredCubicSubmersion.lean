import CriticalEmbedding.SignedPencils.P04.PhysicalCubicFailureCharts
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicTables

/-! # The actual four-table submersion onto the independent real readings

The independent entries are precisely all symmetric and all three alternating
coordinates. Extend each triangular list to its full matrix and use the
explicit four-table section. Its composition with the physical contraction
returns the original list.
-/
noncomputable section
open Matrix Module CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

private def extendSymmetric (v : CubicSymmetricCoordinates) : CubicRankMatrix :=
  fun i j => if h : i.val ≤ j.val then v j ⟨i.val,Nat.lt_succ_of_le h⟩
    else v i ⟨j.val,by omega⟩

private def extendAlternating (v : CubicAlternatingCoordinates) : CubicRankMatrix :=
  fun i j => if h : i.val < j.val then v j ⟨i.val,h⟩
    else if h' : j.val < i.val then -v i ⟨j.val,h'⟩ else 0

private theorem extendSymmetric_transpose (v : CubicSymmetricCoordinates) : (extendSymmetric v).transpose = extendSymmetric v := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [extendSymmetric,show i.val ≤ j.val from h.le,show ¬ j.val ≤ i.val from not_le.mpr h]
  · rfl
  · simp [extendSymmetric,show j.val ≤ i.val from h.le,show ¬ i.val ≤ j.val from not_le.mpr h]

private theorem extendAlternating_transpose (v : CubicAlternatingCoordinates) : (extendAlternating v).transpose = -extendAlternating v := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [extendAlternating,show i.val < j.val from h,show ¬ j.val < i.val from h.asymm]
  · simp [extendAlternating]
  · simp [extendAlternating,show j.val < i.val from h,show ¬ i.val < j.val from h.asymm]

private theorem symmetric_entries_extend (v : CubicSymmetricCoordinates) : symmetricCubicEntries (extendSymmetric v) = v := by
  funext j k
  simp [symmetricCubicEntries,extendSymmetric,Nat.le_of_lt_succ k.isLt]

private theorem alternating_entries_extend (v : CubicAlternatingCoordinates) : alternatingCubicEntries (extendAlternating v) = v := by
  funext j k
  simp [alternatingCubicEntries,extendAlternating,k.isLt]

abbrev RawPhysicalCubic := Fin 2 → Fin 2 → CubicRankMatrix

def contractionStructuredTarget (R : RawPhysicalCubic) : CubicStructuredTarget :=
  let h := contractionReadings R
  (symmetricCubicEntries (h.2.map Complex.re),![alternatingCubicEntries (h.1.map Complex.re),
    alternatingCubicEntries (h.1.map Complex.im),alternatingCubicEntries (h.2.map Complex.im)])

private theorem contractionReadings_add (R S : RawPhysicalCubic) :
    contractionReadings (R+S) = contractionReadings R + contractionReadings S := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j <;> apply Complex.ext <;>
    simp [contractionReadings,columnsOfRealImag,Matrix.conjTranspose_apply,Complex.mul_re,Complex.mul_im] <;> ring

private theorem contractionReadings_smul (c : ℝ) (R : RawPhysicalCubic) :
    contractionReadings (c • R) = c • contractionReadings R := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j <;> apply Complex.ext <;>
    simp [contractionReadings,columnsOfRealImag,Matrix.conjTranspose_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

def cubicStructuredReading : RawPhysicalCubic →L[ℝ] CubicStructuredTarget :=
  LinearMap.toContinuousLinearMap {
    toFun := contractionStructuredTarget
    map_add' := by
      intro R S
      unfold contractionStructuredTarget
      rw [contractionReadings_add]
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> rfl
    map_smul' := by
      intro c R
      unfold contractionStructuredTarget
      rw [contractionReadings_smul]
      apply Prod.ext
      · funext j k
        simp [symmetricCubicEntries,Complex.real_smul,Complex.mul_re]
      · funext i j k
        fin_cases i <;> simp [alternatingCubicEntries,Complex.real_smul,Complex.mul_re,Complex.mul_im] }

theorem cubicStructuredReading_surjective : Function.Surjective cubicStructuredReading := by
  rintro ⟨S,A⟩
  let a := fun i => extendAlternating (A i)
  let q := extendSymmetric S
  refine ⟨prescribedContractionTables (a 0) (a 1) (a 2) q,?_⟩
  change contractionStructuredTarget _ = _
  unfold contractionStructuredTarget
  rw [contractionReadings_prescribed _ _ _ _ (extendAlternating_transpose _) (extendAlternating_transpose _)
    (extendAlternating_transpose _) (extendSymmetric_transpose _)]
  apply Prod.ext
  · exact symmetric_entries_extend _
  · funext i
    fin_cases i <;> exact alternating_entries_extend _

theorem cubicStructuredReading_physical {ι : Type*} [Fintype ι]
    (R : RawPhysicalCubic) (X F : Matrix ι (Fin 96) ℂ)
    (h : contractionReadings R = (phaseCompatibilityMatrix X F,phaseRowGram X F)) :
    cubicStructuredReading R = physicalCubicTarget X F := by
  change contractionStructuredTarget R = _
  unfold contractionStructuredTarget
  rw [h]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [physicalCubicTarget,physicalAlternatingMatrices,physicalReadingForms,
        physicalCompatibilityRealForm,physicalCompatibilityImagForm,physicalImagForm]

variable {G V P : Type*} [Fintype G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev CubicGroupObservation (V G : Type*) := V × (G × Fin 2 → Fin 2 → CubicRankMatrix)

def cubicValueAndStructured (V G : Type*) [Fintype G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    CubicGroupObservation V G →L[ℝ] V × (G → CubicStructuredTarget) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1,fun g => cubicStructuredReading (fun ν μ => z.2 (g,μ) ν))
    map_add' := by
      intro x y
      refine Prod.ext ?_ ?_
      · rfl
      funext g
      exact map_add cubicStructuredReading (fun ν μ => x.2 (g,μ) ν) (fun ν μ => y.2 (g,μ) ν)
    map_smul' := by
      intro c x
      refine Prod.ext ?_ ?_
      · rfl
      funext g
      exact map_smul cubicStructuredReading c (fun ν μ => x.2 (g,μ) ν) }

theorem cubicValueAndStructured_surjective : Function.Surjective (cubicValueAndStructured V G) := by
  rintro ⟨v,f⟩
  choose R hR using fun g => cubicStructuredReading_surjective (f g)
  exact ⟨(v,fun i ν => R i.1 ν i.2),Prod.ext rfl (funext hR)⟩

/-- The fixed-value lifting still surjects after discarding the algebraically
redundant raw entries. -/
theorem cubicValueAndStructured_fderiv (read : P → CubicGroupObservation V G) (x : P)
    (hs : DifferentiableAt ℝ read x) (hd : Function.Surjective (fderiv ℝ read x)) :
    Function.Surjective (fderiv ℝ ((cubicValueAndStructured V G) ∘ read) x) := by
  rw [((cubicValueAndStructured V G).hasFDerivAt.comp x hs.hasFDerivAt).fderiv]
  exact cubicValueAndStructured_surjective.comp hd

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.cubicStructuredReading_surjective
#print axioms CriticalEmbedding.SignedPencils.P04.cubicValueAndStructured_fderiv
