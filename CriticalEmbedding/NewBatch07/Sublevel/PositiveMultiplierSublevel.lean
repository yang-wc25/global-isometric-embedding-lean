import CriticalEmbedding.NewBatch07.Sublevel.Persistence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Ring

/-! Positive rescaling of the tested function on a compact parameter-angle
guard. The unweighted angular measure and the exponent stay fixed. -/

open Set MeasureTheory

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- One compact minimum determines the threshold and coefficient for every
parameter. The exponent in the output is exactly the input exponent; the
scaling identity in fact works for any real exponent. -/
theorem positive_multiplier_sublevel_bound
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (P₀ : Set P) (K : Set X) (hP : IsCompact P₀) (hK : IsCompact K)
    (ρ : P × X → ℝ) (hρ : ContinuousOn ρ (P₀ ×ˢ K))
    (hpos : ∀ z ∈ P₀ ×ˢ K, 0 < ρ z) (f : P → X → ℝ)
    {C ε β : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hbound : ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
      μ {x ∈ K | |f p x| ≤ t} ≤ ENNReal.ofReal (C * t ^ β)) :
    ∃ m : ℝ, 0 < m ∧ (∀ z ∈ P₀ ×ˢ K, m ≤ ρ z) ∧
      0 < C * m ^ (-β) ∧ 0 < m * ε ∧ ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < m * ε →
        μ {x ∈ K | |ρ (p, x) * f p x| ≤ t} ≤ ENNReal.ofReal ((C * m ^ (-β)) * t ^ β) := by
  obtain ⟨m, hm, hfloor, hsub⟩ := compact_radial_sublevel_subset (hP.prod hK) hρ hpos
  refine ⟨m, hm, hfloor, mul_pos hC (Real.rpow_pos_of_pos hm _), mul_pos hm hε, ?_⟩
  intro p hp t ht htε
  have hs : {x ∈ K | |ρ (p, x) * f p x| ≤ t} ⊆ {x ∈ K | |f p x| ≤ t / m} := by
    intro x hx
    have hpair : (p, x) ∈ {z ∈ P₀ ×ˢ K | |ρ z * f z.1 z.2| ≤ t} := ⟨⟨hp, hx.1⟩, hx.2⟩
    exact ⟨hx.1, (hsub (fun z => f z.1 z.2) t hpair).2⟩
  have ht' : t / m < ε := (div_lt_iff₀ hm).mpr (by rwa [mul_comm ε m])
  calc
    μ {x ∈ K | |ρ (p, x) * f p x| ≤ t}
        ≤ μ {x ∈ K | |f p x| ≤ t / m} := measure_mono hs
    _ ≤ ENNReal.ofReal (C * (t / m) ^ β) := hbound p hp (t / m) (div_pos ht hm) ht'
    _ = ENNReal.ofReal ((C * m ^ (-β)) * t ^ β) := by
      congr 1
      rw [Real.div_rpow ht.le hm.le β, Real.rpow_neg hm.le β, div_eq_mul_inv]
      ring

/-- Compose the existential compact-family estimate with a continuous positive
signal multiplier. The witness for the natural derivative order is reused. -/
theorem exists_uniform_sublevel_of_positive_multiplier
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (P₀ : Set P) (K : Set X) (hP : IsCompact P₀) (hK : IsCompact K)
    (ρ : P × X → ℝ) (hρ : ContinuousOn ρ (P₀ ×ˢ K))
    (hpos : ∀ z ∈ P₀ ×ˢ K, 0 < ρ z) (f : P → X → ℝ)
    (hbound : ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f p x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹))) :
    ∃ (C' ε' : ℝ) (A : ℕ), 0 < C' ∧ 0 < ε' ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε' →
        μ {x ∈ K | |ρ (p, x) * f p x| ≤ t} ≤ ENNReal.ofReal (C' * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨C, ε, A, hC, hε, hA, h⟩ := hbound
  obtain ⟨m, _, _, hcoef, hcut, hscaled⟩ := positive_multiplier_sublevel_bound
    μ P₀ K hP hK ρ hρ hpos f hC hε h
  exact ⟨C * m ^ (-((A : ℝ)⁻¹)), m * ε, A, hcoef, hcut, hA, hscaled⟩

end CriticalEmbedding.NewBatch07.Sublevel
