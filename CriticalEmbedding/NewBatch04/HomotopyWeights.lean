module

public import CriticalEmbedding.NewBatch04.HardyModel

/-! The bounded Hardy coefficient factor of the Koszul homotopy in each exterior degree. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

/-- In polynomial degree `k` and exterior degree `q`, the scalar is `(k+m-1)/(k+q)`.
At `k=q=0`, real division gives zero. -/
def koszulHomotopyWeight (m q : ℕ) (a : HardyIndex m) : ℝ :=
  ((degree a : ℝ) + m - 1) / ((degree a : ℝ) + q)

theorem koszulHomotopyWeight_nonneg {m : ℕ} (hm : 0 < m) (q : ℕ) (a : HardyIndex m) :
    0 ≤ koszulHomotopyWeight m q a := by
  unfold koszulHomotopyWeight
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  apply div_nonneg _ (by positivity)
  have hk : 0 ≤ (degree a : ℝ) := by positivity
  linarith

theorem koszulHomotopyWeight_le {m : ℕ} (hm : 0 < m) (q : ℕ) (a : HardyIndex m) :
    koszulHomotopyWeight m q a ≤ (m : ℝ) := by
  unfold koszulHomotopyWeight
  by_cases hd : degree a + q = 0
  · have hd' : (degree a : ℝ) + q = 0 := by exact_mod_cast hd
    rw [hd', div_zero]
    positivity
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have hd' : (1 : ℝ) ≤ (degree a : ℝ) + q := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd')).2
    have hprod := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hd')
    have hq : 0 ≤ (q : ℝ) := by positivity
    nlinarith only [hprod, hq]

@[simp] theorem koszulHomotopyWeight_zero (m : ℕ) :
    koszulHomotopyWeight m 0 (0 : HardyIndex m) = 0 := by
  simp [koszulHomotopyWeight, degree]

/-- The diagonal operator multiplying each Hardy coefficient by its homotopy weight. -/
def hardyHomotopyWeight {m : ℕ} (hm : 0 < m) (q : ℕ) : HardySpace m →L[ℂ] HardySpace m :=
  weightedDiagonal (fun a => (koszulHomotopyWeight m q a : ℂ)) m (by positivity) fun a => by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (koszulHomotopyWeight_nonneg hm q a)]
      using koszulHomotopyWeight_le hm q a

theorem hardyHomotopyWeight_apply {m : ℕ} (hm : 0 < m) (q : ℕ)
    (x : HardySpace m) (a : HardyIndex m) :
    hardyHomotopyWeight hm q x a = (koszulHomotopyWeight m q a : ℂ) * x a :=
  weightedDiagonal_apply _ _ _ _ _ _

theorem hardyHomotopyWeight_single {m : ℕ} (hm : 0 < m) (q : ℕ)
    (a : HardyIndex m) (z : ℂ) :
    hardyHomotopyWeight hm q (lp.single 2 a z) =
      lp.single 2 a ((koszulHomotopyWeight m q a : ℂ) * z) :=
  weightedDiagonal_single _ _ _ _ _ _

theorem hardyHomotopyWeight_norm_le {m : ℕ} (hm : 0 < m) (q : ℕ) :
    ‖hardyHomotopyWeight hm q‖ ≤ (m : ℝ) :=
  weightedDiagonal_norm_le _ _ _ _

end CriticalEmbedding.NewBatch04
