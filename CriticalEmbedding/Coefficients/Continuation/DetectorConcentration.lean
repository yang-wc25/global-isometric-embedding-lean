module

public import Mathlib.Probability.Moments.SubGaussian

/-! The finite-test probability bill used by the small-prime detector election,
manuscript lines 1123–1138. The row distribution and its means are supplied by
the actual finite-field construction. Independence between different tested
nonzero vectors is not required. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

variable {Ω I T : Type*} [MeasurableSpace Ω] [Fintype I]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A lower tail for independent random variables in `[0,1]`, with their actual
expectations. The displayed exponent is the usual `-2 τ² / numberOfRows`. -/
theorem boundedIndependentLowerTail (X : I → Ω → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 1) (τ : ℝ) (hτ : 0 ≤ τ) :
    μ.real {ω | (∑ i, X i ω) ≤ (∑ i, ∫ a, X i a ∂μ) - τ} ≤
      Real.exp (-τ ^ 2 / ((Fintype.card I : ℝ) / 2)) := by
  let Y : I → Ω → ℝ := fun i ω => (∫ a, X i a ∂μ) - X i ω
  have hYind : iIndepFun Y μ := hind.comp
    (fun i a => (∫ ω, X i ω ∂μ) - a) (fun _ => measurable_const.sub measurable_id)
  have hYG (i : I) : HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) μ := by
    have h := (hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1)
      (hmeas i) (hbounded i)).neg
    convert h using 1
    · funext ω
      simp [Y]
    · norm_num
  have hsum (ω : Ω) : (∑ i, Y i ω) = (∑ i, ∫ a, X i a ∂μ) - ∑ i, X i ω := by
    simp [Y, Finset.sum_sub_distrib]
  have hset : {ω | (∑ i, X i ω) ≤ (∑ i, ∫ a, X i a ∂μ) - τ} =
      {ω | τ ≤ ∑ i, Y i ω} := by
    ext ω
    simp only [mem_ofPred_eq, hsum]
    constructor <;> intro h <;> linarith
  rw [hset]
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYind
    (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hYG i) hτ
  convert H using 1
  congr 1
  simp
  ring

/-- The sum of all one-vector tail bills being less than one elects one common
sample which detects every test. Only rows for a fixed test need be independent. -/
theorem existsCommonIndependentDetections [Fintype T] (X : T → I → Ω → ℝ)
    (hind : ∀ t, iIndepFun (X t) μ) (hmeas : ∀ t i, AEMeasurable (X t i) μ)
    (hbounded : ∀ t i, ∀ᵐ ω ∂μ, X t i ω ∈ Icc 0 1) (threshold : T → ℝ)
    (hmean : ∀ t, threshold t ≤ ∑ i, ∫ a, X t i a ∂μ)
    (hbudget : (∑ t, Real.exp (-((∑ i, ∫ a, X t i a ∂μ) - threshold t) ^ 2 /
      ((Fintype.card I : ℝ) / 2))) < 1) :
    ∃ ω : Ω, ∀ t, threshold t ≤ ∑ i, X t i ω := by
  classical
  let bad (t : T) : Set Ω := {ω | (∑ i, X t i ω) ≤ threshold t}
  have htail (t : T) : μ.real (bad t) ≤
      Real.exp (-((∑ i, ∫ a, X t i a ∂μ) - threshold t) ^ 2 /
        ((Fintype.card I : ℝ) / 2)) := by
    simpa only [bad, sub_sub_cancel] using boundedIndependentLowerTail μ (X t)
      (hind t) (hmeas t) (hbounded t) ((∑ i, ∫ a, X t i a ∂μ) - threshold t)
      (sub_nonneg.mpr (hmean t))
  by_contra! hnone
  have hcover : (⋃ t, bad t) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨t, ht⟩ := hnone ω
    exact mem_iUnion.mpr ⟨t, ht.le⟩
  have hmass : (1 : ℝ) ≤ ∑ t, Real.exp (-((∑ i, ∫ a, X t i a ∂μ) - threshold t) ^ 2 /
      ((Fintype.card I : ℝ) / 2)) := by
    calc
      1 = μ.real (⋃ t, bad t) := by simp [hcover]
      _ ≤ ∑ t, μ.real (bad t) := measureReal_iUnion_fintype_le _
      _ ≤ _ := Finset.sum_le_sum fun t _ => htail t
  exact (not_lt_of_ge hmass) hbudget

#print axioms boundedIndependentLowerTail
#print axioms existsCommonIndependentDetections

end CriticalEmbedding.Coefficients.Continuation
