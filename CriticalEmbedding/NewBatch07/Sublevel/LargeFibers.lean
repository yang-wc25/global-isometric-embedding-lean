import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Quantitative size of the set of large fibers

A measurable set of product measure at least `L` in a rectangle with side
measure bounds `W` and `H` has a measurable set of base points of measure at
least `L / (2 * H)` whose actual fibers have measure at least `L / (2 * W)`.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set
open scoped ENNReal

/-- The positive threshold puts every large fiber over the bounding base
even when the bounding sets themselves are only outer-measure bounded. -/
theorem large_fibers_of_prod_measure_lower_bound
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) (ν : Measure X) [SFinite ν]
    {B : Set Y} {I : Set X} {S : Set (Y × X)} (hS : MeasurableSet S) (hrect : S ⊆ B ×ˢ I)
    {W H L : ℝ} (hW : 0 < W) (hH : 0 < H) (hL : 0 < L)
    (hB : μ B ≤ ENNReal.ofReal W) (hI : ν I ≤ ENNReal.ofReal H)
    (hmass : ENNReal.ofReal L ≤ (μ.prod ν) S) :
    let G := {y | ENNReal.ofReal (L / (2 * W)) ≤ ν (Prod.mk y ⁻¹' S)}
    MeasurableSet G ∧ G ⊆ B ∧ ENNReal.ofReal (L / (2 * H)) ≤ μ G := by
  classical
  let τ := L / (2 * W)
  let f (y : Y) := ν (Prod.mk y ⁻¹' S)
  let G := {y | ENNReal.ofReal τ ≤ f y}
  change MeasurableSet G ∧ G ⊆ B ∧ ENNReal.ofReal (L / (2 * H)) ≤ μ G
  have hτ : 0 < τ := div_pos hL (mul_pos zero_lt_two hW)
  have hG : MeasurableSet G := measurableSet_le measurable_const (measurable_measure_prodMk_left hS)
  have hzero (y : Y) (hy : y ∉ B) : f y = 0 := by
    have hpre : Prod.mk y ⁻¹' S = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hy (hrect (show (y, x) ∈ S from hx)).1)
    simp [f, hpre]
  have hGB : G ⊆ B := by
    intro y hy
    by_contra hnot
    have h := (show ENNReal.ofReal τ ≤ f y from hy).trans_eq (hzero y hnot)
    exact (not_lt_of_ge h) (ENNReal.ofReal_pos.mpr hτ)
  refine ⟨hG, hGB, ?_⟩
  have hcap (y : Y) : f y ≤ ENNReal.ofReal H :=
    (measure_mono (show Prod.mk y ⁻¹' S ⊆ I from
      fun x hx => (hrect (show (y, x) ∈ S from hx)).2)).trans hI
  have hmajor (y : Y) : f y ≤
      G.indicator (fun _ => ENNReal.ofReal H) y + B.indicator (fun _ => ENNReal.ofReal τ) y := by
    by_cases hyG : y ∈ G
    · rw [indicator_of_mem hyG]
      exact (hcap y).trans (le_add_of_nonneg_right zero_le)
    · by_cases hyB : y ∈ B
      · rw [indicator_of_notMem hyG, indicator_of_mem hyB, zero_add]
        exact (lt_of_not_ge hyG).le
      · simp [hzero y hyB]
  have harea : ENNReal.ofReal L ≤ ENNReal.ofReal H * μ G + ENNReal.ofReal τ * ENNReal.ofReal W := calc
    ENNReal.ofReal L ≤ (μ.prod ν) S := hmass
    _ = ∫⁻ y, f y ∂μ := Measure.prod_apply hS
    _ ≤ ∫⁻ y, G.indicator (fun _ => ENNReal.ofReal H) y +
        B.indicator (fun _ => ENNReal.ofReal τ) y ∂μ := lintegral_mono hmajor
    _ = _ + _ := lintegral_add_left (measurable_const.indicator hG) _
    _ ≤ ENNReal.ofReal H * μ G + ENNReal.ofReal τ * μ B :=
      add_le_add (lintegral_indicator_const_le G _) (lintegral_indicator_const_le B _)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hB _)
  have hfin : μ G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hGB).trans hB)
  have hfirst : 0 ≤ H * (μ G).toReal := mul_nonneg hH.le ENNReal.toReal_nonneg
  have hsecond : 0 ≤ τ * W := mul_nonneg hτ.le hW.le
  have hreal : L ≤ H * (μ G).toReal + τ * W := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hfirst hsecond)).mp
    rwa [ENNReal.ofReal_add hfirst hsecond, ENNReal.ofReal_mul hH.le,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul hτ.le]
  have hhalf : τ * W = L / 2 := by
    dsimp [τ]
    rw [← div_div, div_mul_cancel₀ _ hW.ne']
  rw [hhalf] at hreal
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mpr
  apply (div_le_iff₀ (mul_pos zero_lt_two hH)).mpr
  linarith only [hreal]

end CriticalEmbedding.NewBatch07.Sublevel
