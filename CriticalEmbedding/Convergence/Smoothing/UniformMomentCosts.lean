import CriticalEmbedding.Convergence.Smoothing.DisplacementMoments
import CriticalEmbedding.Convergence.Smoothing.ChartTensorBounds

/-! A single finite-order price for both actual moment remainders.
The price is chosen before the observing derivative order or the three
iteration widths. It contains the local overlap count, not the atlas size. -/

noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

theorem atlasJetCost_nonneg (O m : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    0 ≤ atlasJetCost O P J m := by
  unfold atlasJetCost
  positivity

/-- One price for mom1 and mom2 at every order i≤m. The two source bounds
may differ; neither depends on the later smoothing or iteration widths. -/
def uniformMomentCost (m O : ℕ) (P J BD BW : ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.range (m+1),
    (tensorAtlasGainCost i O P J 3 * BD + atlasJetCost O P J (i+1) * (2*BW))

theorem uniformMomentCost_pos (m O : ℕ) {P J BD BW : ℝ}
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hD : 0 ≤ BD) (hW : 0 ≤ BW) :
    0 < uniformMomentCost m O P J BD BW := by
  have hs : 0 ≤ ∑ i ∈ Finset.range (m+1),
      (tensorAtlasGainCost i O P J 3 * BD + atlasJetCost O P J (i+1) * (2*BW)) := by
    apply Finset.sum_nonneg
    intro i _
    exact add_nonneg (mul_nonneg (tensorAtlasGainCost_nonneg i O hP hJ (by norm_num)) hD)
      (mul_nonneg (atlasJetCost_nonneg O (i+1) hP hJ) (by positivity))
  unfold uniformMomentCost
  linarith

theorem tensor_moment_cost_le_uniform (m O i : ℕ) (hi : i ≤ m) {P J BD BW : ℝ}
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hD : 0 ≤ BD) (hW : 0 ≤ BW) :
    tensorAtlasGainCost i O P J 3 * BD ≤ uniformMomentCost m O P J BD BW := by
  have hn j : 0 ≤ tensorAtlasGainCost j O P J 3 * BD +
      atlasJetCost O P J (j+1) * (2*BW) :=
    add_nonneg (mul_nonneg (tensorAtlasGainCost_nonneg j O hP hJ (by norm_num)) hD)
      (mul_nonneg (atlasJetCost_nonneg O (j+1) hP hJ) (by positivity))
  have hs := Finset.single_le_sum (fun j _ => hn j)
    (Finset.mem_range.mpr (show i < m+1 by omega))
  have ht : tensorAtlasGainCost i O P J 3 * BD ≤
      tensorAtlasGainCost i O P J 3 * BD + atlasJetCost O P J (i+1) * (2*BW) :=
    le_add_of_nonneg_right (mul_nonneg (atlasJetCost_nonneg O (i+1) hP hJ) (by positivity))
  exact (ht.trans hs).trans (le_add_of_nonneg_left zero_le_one)

theorem displacement_moment_cost_le_uniform (m O i : ℕ) (hi : i ≤ m) {P J BD BW : ℝ}
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hD : 0 ≤ BD) (hW : 0 ≤ BW) :
    atlasJetCost O P J (i+1) * (2*BW) ≤ uniformMomentCost m O P J BD BW := by
  have hn j : 0 ≤ tensorAtlasGainCost j O P J 3 * BD +
      atlasJetCost O P J (j+1) * (2*BW) :=
    add_nonneg (mul_nonneg (tensorAtlasGainCost_nonneg j O hP hJ (by norm_num)) hD)
      (mul_nonneg (atlasJetCost_nonneg O (j+1) hP hJ) (by positivity))
  have hs := Finset.single_le_sum (fun j _ => hn j)
    (Finset.mem_range.mpr (show i < m+1 by omega))
  have ht : atlasJetCost O P J (i+1) * (2*BW) ≤
      tensorAtlasGainCost i O P J 3 * BD + atlasJetCost O P J (i+1) * (2*BW) :=
    le_add_of_nonneg_left (mul_nonneg (tensorAtlasGainCost_nonneg i O hP hJ (by norm_num)) hD)
  exact (ht.trans hs).trans (le_add_of_nonneg_left zero_le_one)

#print axioms atlasJetCost_nonneg
#print axioms uniformMomentCost_pos
#print axioms tensor_moment_cost_le_uniform
#print axioms displacement_moment_cost_le_uniform

end CriticalEmbedding.Convergence.Smoothing
