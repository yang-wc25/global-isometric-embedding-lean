module

import CriticalEmbedding.CompactParametrix.LpPullback
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Applications of Hölder naturality to actual pullbacks between two measures. -/

namespace CriticalEmbedding.CompactParametrix

open MeasureTheory
open scoped ENNReal

-- Pulling back a bounded complex symbol intertwines its multiplication operator on L².
example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (φ : α → β) (hφ : MeasurePreserving φ μ ν)
    (f : Lp ℂ ∞ ν) :
    let U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
      (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap
    U.comp (((ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2) f) =
      (((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2)
        (Lp.compMeasurePreserving φ hφ f)).comp U := by
  apply ContinuousLinearMap.ext
  intro x
  exact compMeasurePreserving_holder φ hφ (ContinuousLinearMap.mul ℂ ℂ) f x

private noncomputable abbrev fairBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private theorem fairBool_fst :
    MeasurePreserving Prod.fst (fairBool.prod fairBool) fairBool := by
  let : IsProbabilityMeasure fairBool := ⟨by
    simp only [fairBool, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ENNReal.inv_two_add_inv_two]⟩
  exact measurePreserving_fst

-- Both outcomes have positive mass. Forgetting the second fair coin is noninjective.
example (u v : Lp ℝ 2 fairBool) :
    (¬ Function.Injective (Prod.fst : Bool × Bool → Bool)) ∧
      Lp.compMeasurePreserving Prod.fst fairBool_fst
        ((ContinuousLinearMap.mul ℝ ℝ).holder 1 u v) =
      (ContinuousLinearMap.mul ℝ ℝ).holder 1
        (Lp.compMeasurePreserving Prod.fst fairBool_fst u)
        (Lp.compMeasurePreserving Prod.fst fairBool_fst v) := by
  constructor
  · intro h
    have heq : (false, false) = (false, true) := h rfl
    exact Bool.noConfusion (congrArg Prod.snd heq)
  · exact compMeasurePreserving_holder Prod.fst fairBool_fst (ContinuousLinearMap.mul ℝ ℝ) u v

-- The output is a pair of real-valued coordinates with exponent strictly below one.
example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (φ : α → β) (hφ : MeasurePreserving φ μ ν)
    (u : Lp ℝ ∞ ν) (v : Lp (ℝ × ℝ) (1 / 2) ν) :
    let B : ℝ →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    Lp.compMeasurePreserving φ hφ (B.holder (1 / 2) u v) =
      B.holder (1 / 2) (Lp.compMeasurePreserving φ hφ u) (Lp.compMeasurePreserving φ hφ v) := by
  exact compMeasurePreserving_holder φ hφ (ContinuousLinearMap.lsmul ℝ ℝ) u v

-- A constant map between finite discrete spaces preserves the zero measures.
example (u : Lp ℝ ∞ (0 : Measure Unit)) (v : Lp ℝ 2 (0 : Measure Unit)) :
    let φ : Bool → Unit := fun _ ↦ ()
    let hφ : MeasurePreserving φ (0 : Measure Bool) (0 : Measure Unit) :=
      ⟨measurable_const, Measure.map_zero φ⟩
    Lp.compMeasurePreserving φ hφ ((ContinuousLinearMap.mul ℝ ℝ).holder 2 u v) =
      (ContinuousLinearMap.mul ℝ ℝ).holder 2
        (Lp.compMeasurePreserving φ hφ u) (Lp.compMeasurePreserving φ hφ v) := by
  dsimp only
  exact compMeasurePreserving_holder _ _ (ContinuousLinearMap.mul ℝ ℝ) u v

#check @compMeasurePreserving_holder
#print axioms compMeasurePreserving_holder

end CriticalEmbedding.CompactParametrix
