module

import CriticalEmbedding.CompactParametrix.LpMultiplierAdjoint
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.ContinuousMap.Star

/-! Adjoint tests for actual real symbols, an imaginary Dirac symbol, and continuous symbols. -/

namespace CriticalEmbedding.CompactParametrix

open MeasureTheory
open scoped ENNReal

-- Real symbols on arbitrary measure spaces act by self-adjoint operators on real L².
example {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℝ ∞ μ) :
    IsSelfAdjoint (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2) f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_holderL_mul, star_trivial]

private theorem star_toLp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [CompactSpace α] (μ : Measure α) [IsFiniteMeasure μ] (g : C(α, ℂ)) :
    star (ContinuousMap.toLp ∞ μ ℂ g) = ContinuousMap.toLp ∞ μ ℂ (star g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (ContinuousMap.toLp ∞ μ ℂ g),
    g.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ, (star g).coeFn_toLp (p := ∞) (𝕜 := ℂ) μ]
    with x hstar hg hconj
  calc
    _ = star ((ContinuousMap.toLp ∞ μ ℂ g) x) := hstar
    _ = star (g x) := congrArg star hg
    _ = _ := hconj.symm

-- The non-real symbol i on a single atom distinguishes conjugation from the identity.
example :
    let μ := Measure.dirac (() : Unit)
    let g := ContinuousMap.const Unit Complex.I
    let M := ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2) (ContinuousMap.toLp ∞ μ ℂ g)
    M.adjoint = -M := by
  dsimp only
  rw [adjoint_holderL_mul, star_toLp]
  have hg : star (ContinuousMap.const Unit Complex.I) = -ContinuousMap.const Unit Complex.I := by
    exact ContinuousMap.ext fun _ ↦ Complex.conj_I
  rw [hg, map_neg, map_neg]

-- The symbol-level star commutes with the actual continuous-map embedding into L∞.
example {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [CompactSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (g : C(α, ℂ)) :
    star (ContinuousMap.toLp ∞ μ ℂ g) = ContinuousMap.toLp ∞ μ ℂ (star g) ∧
      (((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2) (ContinuousMap.toLp ∞ μ ℂ g)).adjoint =
        ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2) (ContinuousMap.toLp ∞ μ ℂ (star g)) := by
  exact ⟨star_toLp μ g, (adjoint_holderL_mul μ _).trans (congrArg _ (star_toLp μ g))⟩

#print axioms adjoint_holderL_mul

end CriticalEmbedding.CompactParametrix
