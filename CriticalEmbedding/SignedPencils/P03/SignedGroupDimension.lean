import CriticalEmbedding.SignedPencils.P02.AbsolutePencilDimension
import Mathlib.Analysis.Real.Sqrt

/-! # Dimension bounds for groups on a signed real sheet

The sheet, group count, rank cutoff and marking dimensions retain all
integer parts from TeX 1919–1946. A fixed square-root allowance for the
evaluation kernel can be included by choosing the dimension threshold
before the manifold and the marks.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open SignedPencilScratch (pencilTestDim)
open CriticalEmbedding.SignedPencils.P02 (absolutePencilDimension96)

/-- The three strict comparisons consumed by the two incidence exclusions
and the final simultaneous rank-cost count. -/
def SignedGroupDimensionBounds (n J : ℕ) : Prop :=
  let r := 96
  let k := n / 9
  let G := n / (17*r)
  let p := n / 20
  4 ≤ r ∧ 2 ≤ G ∧ r^2 + 1 < k ∧
    n - (97*n)/100 + r*G - 2 < k - 1 - r^2 ∧
    2*G + J < k - 1 - r^2 ∧ 2*n+p < 3916*G

private theorem fixed_signedGroup_bounds (n J : ℕ)
    (hn : 1000*(96^2+17*96+1) ≤ n) (hJ : 20*J ≤ n) :
    SignedGroupDimensionBounds n J := by
  unfold SignedGroupDimensionBounds
  refine ⟨by norm_num,?_,?_,?_,?_,?_⟩ <;> norm_num1 at hn ⊢ <;> omega

/-- A fixed real `C` pays for all integer `J ≤ C√n` at once. The new
threshold can be chosen above any earlier absolute threshold. -/
theorem signedGroupDimension_after (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ J : ℕ,
      (J : ℝ) ≤ C * Real.sqrt (n : ℝ) → SignedGroupDimensionBounds n J := by
  obtain ⟨R,hR⟩ := exists_nat_ge ((20*C)^2)
  let K : ℕ := 1000*(96^2+17*96+1)
  refine ⟨max N₀ (max R K),le_max_left _ _,?_⟩
  intro n hn J hJ
  have hRn : R ≤ n := (le_max_left R K).trans ((le_max_right N₀ _).trans hn)
  have hKn : K ≤ n := (le_max_right R K).trans ((le_max_right N₀ _).trans hn)
  have hs : 20*C ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr (hR.trans (by exact_mod_cast hRn))
  have hJ' : (20 : ℝ)*(J : ℝ) ≤ n := calc
    _ ≤ 20*(C*Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hJ (by norm_num)
    _ = (20*C)*Real.sqrt (n : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ Real.sqrt (n : ℝ)*Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  exact fixed_signedGroup_bounds n J hKn (by exact_mod_cast hJ')

/-- A single absolute threshold pays for the P02 test plane and all three
signed group comparisons. Its only external datum is the fixed growth
constant for the weak-kernel estimate. -/
theorem absoluteSignedGroupDimension (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 96 ≤ n ∧ pencilTestDim 96 n + 1 ≤ n / 9 ∧
      ∀ J : ℕ, (J : ℝ) ≤ C * Real.sqrt (n : ℝ) → SignedGroupDimensionBounds n J := by
  obtain ⟨N₀,h₀⟩ := absolutePencilDimension96
  obtain ⟨N,hN,h⟩ := signedGroupDimension_after C hC N₀
  refine ⟨N,?_⟩
  intro n hn
  exact ⟨(h₀ n (hN.trans hn)).1,(h₀ n (hN.trans hn)).2,h n hn⟩

/-- The estimates also apply to the actual earlier spans in the inductive
selection of groups, before the two spans reach their worst allowed sizes. -/
theorem signedGroupDimension_earlier_spans {n J : ℕ} (h : SignedGroupDimensionBounds n J)
    {H t : ℕ} (hH : H ≤ 96*(n/(17*96))) (ht : t ≤ 2*(n/(17*96))) :
    n - (97*n)/100 + H - 2 < n/9 - 1 - 96^2 ∧ t+J < n/9 - 1 - 96^2 := by
  obtain ⟨_,_,_,hleft,hweak,_⟩ := h
  exact ⟨(Nat.sub_le_sub_right (Nat.add_le_add_left hH _) 2).trans_lt hleft,
    (Nat.add_le_add_right ht J).trans_lt hweak⟩

/-- The same explicit dimension threshold absorbs the two affine parameters
in the incidence of an earlier stress and its radical vector. -/
theorem signedGroupDimension_affine_left {n H : ℕ}
    (hn : 1000*(96^2+17*96+1) ≤ n) (hH : H ≤ 96*(n/(17*96))) :
    n - (97*n)/100 + H + 2 < n/9 - 1 - 96^2 ∧
    H + n < (n/9 - 1 - 96^2) + (97*n)/100 := by
  norm_num1 at hn hH ⊢
  constructor <;> omega

/-- The absolute threshold can be used simultaneously for the full affine
incidence and every earlier weak span with the fixed square-root allowance. -/
theorem absoluteSignedGroupDimension_affine (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      96 ≤ n ∧ pencilTestDim 96 n + 1 ≤ n / 9 ∧
      (∀ H : ℕ, H ≤ 96*(n/(17*96)) →
        n - (97*n)/100 + H + 2 < n/9 - 1 - 96^2 ∧
        H + n < (n/9 - 1 - 96^2) + (97*n)/100) ∧
      ∀ J : ℕ, (J : ℝ) ≤ C * Real.sqrt (n : ℝ) → SignedGroupDimensionBounds n J := by
  obtain ⟨N₀,h₀⟩ := absoluteSignedGroupDimension C hC
  let K : ℕ := 1000*(96^2+17*96+1)
  refine ⟨max N₀ K,?_⟩
  intro n hn
  obtain ⟨hr,hd,hJ⟩ := h₀ n ((le_max_left _ _).trans hn)
  exact ⟨hr,hd,fun _ hH => signedGroupDimension_affine_left ((le_max_right _ _).trans hn) hH,hJ⟩

end CriticalEmbedding.SignedPencils.P03
