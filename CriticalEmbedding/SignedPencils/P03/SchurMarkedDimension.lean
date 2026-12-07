import CriticalEmbedding.SignedPencils.P02.AbsolutePencilDimension
import Mathlib.Analysis.Real.Sqrt

/-! # The two strict simultaneous Schur dimension comparisons

The tested plane is the whole space for pairs, and has dimension
`n / 20` for 64-tuples. Both bounds pay for all `n+1+n/20` mark
coordinates, the full affine direction and witness charts, and every
corank strictly below twice the ceiling of the square root of `n`.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open SignedPencilScratch (pencilTestDim)
open CriticalEmbedding.SignedPencils.P02 (eventually_pencilTestDim_div)

def SchurMarkedDimension (n j J : ℕ) : Prop :=
  let d := pencilTestDim 96 n
  let t₀ := n-1-d
  let p := n/20
  let marks := n+1+p
  2*n+marks < 2*t₀+2*(n-(J+2*j+1)) ∧
  64*n+marks < 64*t₀+64*(p-(J+64*j+1))

theorem absoluteSchurMarkedDimension (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ j J : ℕ, j < 2*⌈Real.sqrt (n : ℝ)⌉₊ →
        (J : ℝ) ≤ C*Real.sqrt (n : ℝ) → SchurMarkedDimension n j J := by
  obtain ⟨D,hD⟩ := eventually_pencilTestDim_div 96 1000 (by norm_num) (by norm_num)
  let A := 1000*C+256000
  obtain ⟨R,hR⟩ := exists_nat_ge (A^2)
  refine ⟨max N₀ (max D (max R 1000)),le_max_left _ _,?_⟩
  intro n hn j J hj hJ
  have h₁ := (le_max_right N₀ _).trans hn
  have hDn := (le_max_left D _).trans h₁
  have h₂ := (le_max_right D _).trans h₁
  have hRn := (le_max_left R _).trans h₂
  have hn' : 1000 ≤ n := (le_max_right R _).trans h₂
  let s := Real.sqrt (n : ℝ)
  have hs : A ≤ s := (Real.le_sqrt (by dsimp [A]; positivity) (Nat.cast_nonneg n)).mpr
    (hR.trans (by exact_mod_cast hRn))
  have hs' : 1 ≤ s := by dsimp [A] at hs; linarith
  have he : s*s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hbound {B : ℝ} (h : B ≤ A) : B*s ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (h.trans hs) (Real.sqrt_nonneg _)).trans_eq he
  have hJ' : 1000*J ≤ n := by
    have h₃ : (1000 : ℝ) * J ≤ (1000*C)*s := by
      calc
        _ ≤ 1000*(C*s) := mul_le_mul_of_nonneg_left hJ (by norm_num)
        _ = _ := (mul_assoc _ _ _).symm
    exact_mod_cast h₃.trans (hbound (by dsimp [A]; linarith))
  have hj' : 64000*j ≤ n := by
    have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    have hjR : (j : ℝ) < 2*(⌈s⌉₊ : ℝ) := by exact_mod_cast hj
    have hj₁ : (j : ℝ) ≤ 4*s := by change (⌈s⌉₊ : ℝ) < s+1 at hceil; linarith
    have h₃ : (64000 : ℝ) * j ≤ 256000*s := by linarith
    exact_mod_cast h₃.trans (hbound (by dsimp [A]; linarith))
  have hd := (hD n hDn).2
  unfold SchurMarkedDimension
  constructor <;> omega

/-- Once a joint chart has its proved cost, the same integer bound covers
the graph of arbitrary marking variables before recovery of the
independent direction fibers. -/
theorem schurMarkedDimension_chart_cost {n j J base m marks : ℕ}
    (h : SchurMarkedDimension n j J) (hmarks : marks ≤ n+1+n/20) :
    (m+2*(n-(J+2*j+1)) ≤ base+2*n → m+marks < base+2*(n-1-pencilTestDim 96 n)) ∧
    (m+64*(n/20-(J+64*j+1)) ≤ base+64*n → m+marks < base+64*(n-1-pencilTestDim 96 n)) := by
  obtain ⟨h₂,h₆₄⟩ := h
  constructor <;> intro hm <;> omega

end CriticalEmbedding.SignedPencils.P03
