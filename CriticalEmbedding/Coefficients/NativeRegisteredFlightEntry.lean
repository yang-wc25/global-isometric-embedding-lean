import CriticalEmbedding.Coefficients.NativeComparisonPrices

/-!
# A common entrance for the registered flight and its interpolation collar

The two scalar charges are paid before the atlas centers or the reached
state are known. One puts the entire fourfold interpolation ball inside
the smoothing window and the material collar. The other compares the
actual doubled flight with that interpolation radius. The moment estimate
uses the same two widths.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open scoped Classical ContDiff Manifold

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype idx]

/-- The material derivative price is paid at the intermediate radius `u`.
The offset and frame prices can use the same entry at the original width `β`.
Both comparisons concern the prescribed flight `t` of the reached state. -/
theorem registered_flight_entry (stage : ℕ) (gap ρ : ℝ) (hgap : 0 < gap) (hρ : 0 < ρ) :
    ∃ entry > (0:ℝ),
    ∀ {A : BufferedScalarAtlas idx n M} {c : idx → E n} {s : {r : ℝ // 0 < r}}
      {small : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
      {F : M → E (criticalDim n)} {μ : ℝ} {p : PhysicalIterationState (n:=n) (M:=M)},
      PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p →
      (blocks stage).ε = blockExponent stage/2048 → PhysicalFeedbackParameters n stage →
      p.amplitude ≤ entry →
      let h := p.amplitude
      let e := blockExponent stage
      let β := p.width*h^(blocks stage).ε
      let u := β*h^(e/1024)
      let t := 33*h^(e/2-e/640)
      0 < β ∧ β ≤ 1 ∧ 0 < u ∧ u ≤ β ∧ 0 < t ∧
      2*t = 66*Real.sqrt (h^(e-e/320)) ∧ 4*u ≤ β ∧ 4*u ≤ gap ∧
      (∀ k : ℕ, (u/β)^(512+k) ≤ β) ∧
      2*t ≤ u ∧ 2*t ≤ ρ*u ∧ 2*t ≤ ρ*β := by
  let a := blockExponent stage/1024
  let gain := physicalFeedbackMargin stage-a-blockExponent stage/512
  let room := min (1/4:ℝ) (gap/4)
  let fee := min 1 ρ
  have ha : 0 < a := div_pos (blockExponent_pos stage) (by norm_num)
  have hg : 0 < gain := by
    dsimp only [gain,a,physicalFeedbackMargin]
    linarith only [blockExponent_pos stage]
  have hr : 0 < room := lt_min (by norm_num) (div_pos hgap (by norm_num))
  have hf : 0 < fee := lt_min zero_lt_one hρ
  have h₁ : 0 ≤ (1:ℝ) := zero_le_one
  have h₆ : 0 ≤ (66:ℝ) := by norm_num
  refine ⟨min (fixedSourceThreshold 1 a room) (fixedSourceThreshold 66 gain fee),
    lt_min (fixedSourceThreshold_spec h₁ ha hr).1 (fixedSourceThreshold_spec h₆ hg hf).1,?_⟩
  intro A c s small blocks g F μ p standard exp par entered h e β u t
  let z := e-e/320
  have he : 0 < e := blockExponent_pos stage
  have hh : 0 < h := p.positive
  have allowed : blockExponent stage-blockExponent stage/256 ≤ z := by
    change e-e/256 ≤ e-e/320
    linarith only [he]
  obtain ⟨bw,bu,uh,ub,_,_,_,_,power,pay⟩ :=
    native_flight_interpolation_window standard exp par z allowed
  have factor : h^(e/1024) ≤ room := by
    have bound := native_interpolation_buffer_fee (w:=1) hh le_rfl he hr
      (entered.trans (min_le_left _ _))
    simpa only [one_mul] using bound
  have inside : 4*u ≤ β := by
    have bound : β*h^(e/1024) ≤ β*(1/4) :=
      mul_le_mul_of_nonneg_left (factor.trans (min_le_left _ _)) bw.le
    change 4*(β*h^(e/1024)) ≤ β
    linarith only [bound]
  have gapFit : 4*u ≤ gap := by
    have bound : u ≤ gap/4 :=
      (mul_le_of_le_one_left (Real.rpow_nonneg hh.le (e/1024)) bu).trans
        (factor.trans (min_le_right _ _))
    linarith only [bound]
  have th : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos hh _)
  have amount : 2*t = 66*Real.sqrt (h^z) := by
    have root : Real.sqrt (h^z) = h^(e/2-e/640) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      dsimp only [z]
      ring
    rw [root]
    change 2*(33*h^(e/2-e/640)) = _
    ring
  have paid : 2*t/u ≤ fee := by
    rw [amount,mul_div_assoc]
    exact pay 66 h₆ fee hf (entered.trans (min_le_right _ _))
  have du : 2*t ≤ u := (div_le_one uh).mp (paid.trans (min_le_left _ _))
  have fine : 2*t ≤ ρ*u := (div_le_iff₀ uh).mp (paid.trans (min_le_right _ _))
  exact ⟨bw,bu,uh,ub,th,amount,inside,gapFit,power,du,fine,
    fine.trans (mul_le_mul_of_nonneg_left ub hρ.le)⟩

#print axioms registered_flight_entry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
