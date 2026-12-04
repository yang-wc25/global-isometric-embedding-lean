module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.Tactic.FieldSimp

/-! The uniform law of reading one random row against a fixed nonzero vector
and the independent rows used at manuscript lines 1123–1138 and 1149–1158. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory ProbabilityTheory

variable {I K : Type*} [Fintype I] [Field K]

private def rowReadout (v : I → K) : (I → K) →+ K where
  toFun x := dotProduct x v
  map_zero' := zero_dotProduct v
  map_add' x y := add_dotProduct x y v

theorem rowReadoutSurjective (v : I → K) (hv : v ≠ 0) :
    Function.Surjective (fun x => dotProduct x v) := by
  classical
  have hn : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hn
  intro b
  refine ⟨Pi.single i (b / v i), ?_⟩
  simpa only [single_dotProduct] using div_mul_cancel₀ b hi

/-- A nonzero reading has fibers of the same cardinality over any two outputs. -/
theorem rowReadoutFiberCard (v : I → K) (hv : v ≠ 0) (s t : K) :
    Nat.card {x : I → K // dotProduct x v = s} = Nat.card {x : I → K // dotProduct x v = t} := by
  have hs : Function.Surjective (rowReadout v) := rowReadoutSurjective v hv
  exact Nat.card_congr (AddMonoidHom.fiberEquivOfSurjective hs s t)

variable [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The exact real probability of each field value under the uniform law on actual rows. -/
theorem uniformDotReadoutReal (v : I → K) (hv : v ≠ 0) (t : K) :
    (uniformOn (Set.univ : Set (I → K))).real {x | dotProduct x v = t} =
      1 / (Fintype.card K : ℝ) := by
  classical
  let fiber (y : K) := {x : I → K | dotProduct x v = y}
  have heq (s : K) : Fintype.card (fiber s) = Fintype.card (fiber t) := by
    calc
      _ = Nat.card (fiber s) := Nat.card_eq_fintype_card.symm
      _ = Nat.card (fiber t) := rowReadoutFiberCard v hv s t
      _ = _ := Nat.card_eq_fintype_card
  have htotal : Fintype.card (I → K) = Fintype.card K * Fintype.card (fiber t) := by
    calc
      _ = Fintype.card (Σ y : K, {x : I → K // dotProduct x v = y}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : I → K => dotProduct x v))).symm
      _ = ∑ y : K, Fintype.card (fiber y) := Fintype.card_sigma
      _ = ∑ _y : K, Fintype.card (fiber t) := Finset.sum_congr rfl fun y _ => heq y
      _ = _ := by simp
  obtain ⟨w, hw⟩ := rowReadoutSurjective v hv t
  have hne : Nonempty (fiber t) := ⟨⟨w, hw⟩⟩
  have hc : (Fintype.card (fiber t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr hne).ne'
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change (uniformOn (Set.univ : Set (I → K))).real (fiber t) = _
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finite (fiber t) (fiber t).toFinite,
    Set.toFinite_toFinset, Set.toFinset_card, htotal]
  simp only [ENNReal.toReal_div, Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp

noncomputable def rowDetectionIndicator (v : I → K) : (I → K) → ℝ :=
  ({x | dotProduct x v = 0}ᶜ : Set (I → K)).indicator 1

omit [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem rowDetectionIndicator_apply [DecidableEq K] (v x : I → K) :
    rowDetectionIndicator v x = if dotProduct x v = 0 then 0 else 1 := by
  classical
  by_cases h : dotProduct x v = 0 <;> simp [rowDetectionIndicator, h]

theorem uniformRowDetectionMean (v : I → K) (hv : v ≠ 0) :
    (∫ x, rowDetectionIndicator v x ∂uniformOn (Set.univ : Set (I → K))) =
      1 - 1 / (Fintype.card K : ℝ) := by
  have hs : MeasurableSet {x : I → K | dotProduct x v = 0} := Set.toFinite _ |>.measurableSet
  rw [rowDetectionIndicator, integral_indicator_one hs.compl, probReal_compl_eq_one_sub hs,
    uniformDotReadoutReal v hv 0]

/-- Row detections are genuinely independent in the product law on the full finite table. -/
theorem iIndepUniformRowDetection {J : Type*} [Fintype J] (v : I → K) :
    iIndepFun (fun (i : J) (A : J → I → K) => rowDetectionIndicator v (A i))
      (Measure.pi fun _ : J => uniformOn (Set.univ : Set (I → K))) := by
  exact iIndepFun_pi (X := fun _ : J => rowDetectionIndicator v)
    (fun _ => (measurable_of_finite _).aemeasurable)

/-- The exact mean used by the small-prime election, on the full random table. -/
theorem zmodUniformArrayDetectionMean {m : ℕ} [Fact m.Prime]
    {J : Type*} [Fintype J] (v : I → ZMod m) (hv : v ≠ 0) (i : J) :
    (∫ A : J → I → ZMod m, rowDetectionIndicator v (A i)
      ∂Measure.pi fun _ : J => uniformOn (Set.univ : Set (I → ZMod m))) = 1 - 1 / (m : ℝ) := by
  rw [integral_comp_eval (μ := fun _ : J => uniformOn (Set.univ : Set (I → ZMod m)))
    (i := i) (f := rowDetectionIndicator v) (measurable_of_finite _).aestronglyMeasurable]
  simpa only [ZMod.card] using uniformRowDetectionMean v hv

#print axioms rowReadoutSurjective
#print axioms rowReadoutFiberCard
#print axioms uniformDotReadoutReal
#print axioms rowDetectionIndicator_apply
#print axioms uniformRowDetectionMean
#print axioms iIndepUniformRowDetection
#print axioms zmodUniformArrayDetectionMean

end CriticalEmbedding.Coefficients.Continuation
