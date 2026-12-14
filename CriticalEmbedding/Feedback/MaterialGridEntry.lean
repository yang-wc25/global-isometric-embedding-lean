import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# Simultaneous entry for a material grid and its angular rule

Fix the three orders and costs before the incoming state. The entry
pays the continuum, Gaussian lattice and angular errors at the same
amplitude, for every admissible width and both observer bands.
-/

noncomputable section
namespace CriticalEmbedding.Convergence

/-- Any larger order remains admissible, so an independent lower bound
on the number of angular moments can be included before costs are set. -/
theorem exists_material_observer_order {β : ℝ} (positive : 0 < β) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, ∀ e ≥ β, (9/8:ℝ) < (k:ℝ)*e := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((9/8:ℝ)/β)
  have paid : (9/8:ℝ) < (N:ℝ)*β := (div_lt_iff₀ positive).mp hN
  have pos : 0 < N := by
    by_contra! bad
    rw [show N = 0 by omega] at paid
    norm_num at paid
  refine ⟨N,pos,?_⟩
  intro k hk e he
  exact paid.trans_le (mul_le_mul (by exact_mod_cast hk) he positive.le (Nat.cast_nonneg _))

private def observerPowerEntry (k : ℕ) (b e K ε : ℝ) : ℝ :=
  fixedSourceThreshold (b^k*K) ((k:ℝ)*e-9/8) ε

private theorem observerPowerEntry_spec {k : ℕ} {b e K ε : ℝ}
    (base : 0 ≤ b) (cost : 0 ≤ K) (tol : 0 < ε) (gap : (9/8:ℝ) < (k:ℝ)*e) :
    0 < observerPowerEntry k b e K ε ∧ observerPowerEntry k b e K ε < 1 ∧
    ∀ a : ℝ, 0 < a → a ≤ observerPowerEntry k b e K ε →
    ∀ y : ℝ, 0 ≤ y → y ≤ b*a^e → y^k*K ≤ ε*a^(9/8:ℝ) := by
  let power := (k:ℝ)*e-9/8
  have nn := mul_nonneg (pow_nonneg base k) cost
  have bought := fixedSourceThreshold_spec nn (sub_pos.mpr gap) tol
  refine ⟨bought.1,bought.2.1,?_⟩
  intro a ha entry y hy upper
  have paid : a^power*(b^k*K) ≤ ε := by
    simpa only [one_mul,pow_one] using
      bought.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl _ nn le_rfl
  have split : (a^e)^k = a^power*a^(9/8:ℝ) := by
    rw [← Real.rpow_mul_natCast ha.le,← Real.rpow_add ha]
    congr 1
    dsimp only [power]
    ring
  calc
    _ ≤ (b*a^e)^k*K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy upper _) cost
    _ = (a^power*(b^k*K))*a^(9/8:ℝ) := by rw [mul_pow,split]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg ha.le _)

/-- The width term is shared by the continuum and spatial grid. The
mesh term has a separate rate. The last allowance uses the fixed moment
order and the original angular radius. -/
def materialGridEntry (β η : ℝ) (p mesh degree : ℕ) (grid cont angular radius ε : ℝ) : ℝ :=
  min (observerPowerEntry (p+1) 128 (β+η) (max grid cont) (ε/2))
    (min (observerPowerEntry mesh 1 β grid (ε/2))
      (observerPowerEntry (degree+1) radius β angular ε))

/-- The selected grid step is kept fixed in all three estimates.
Here the actual angular radius can be smaller than the reserved one. -/
theorem materialGridEntry_spec {β η : ℝ} {p mesh degree : ℕ} {grid cont angular radius ε : ℝ}
    (positive : 0 < β) (gridNN : 0 ≤ grid)
    (angularNN : 0 ≤ angular) (radiusNN : 0 ≤ radius) (tol : 0 < ε)
    (widthGap : (9/8:ℝ) < ((p+1:ℕ):ℝ)*(β+η))
    (meshGap : (9/8:ℝ) < (mesh:ℝ)*β)
    (angularGap : (9/8:ℝ) < ((degree+1:ℕ):ℝ)*β) :
    let entry := materialGridEntry β η p mesh degree grid cont angular radius ε
    0 < entry ∧ entry < 1 ∧ ∀ a : ℝ, 0 < a → a ≤ entry →
    ∀ d w step r : ℝ, 0 < d → 0 < w → d/w ≤ 128*a^(β+η) → step = d*a^β →
    0 ≤ r → r ≤ radius*a^β →
    0 < step ∧ step ≤ d ∧
    ((d/w)^(p+1)+(step/d)^mesh)*grid + ε*a^(9/8:ℝ) ≤ 2*ε*a^(9/8:ℝ) ∧
    cont*(d/w)^(p+1) ≤ ε*a^(9/8:ℝ) ∧ r^(degree+1)*angular ≤ ε*a^(9/8:ℝ) := by
  intro entry
  have broad := observerPowerEntry_spec (show (0:ℝ) ≤ 128 by norm_num)
    (gridNN.trans (le_max_left grid cont)) (half_pos tol) widthGap
  have lattice := observerPowerEntry_spec zero_le_one gridNN (half_pos tol) meshGap
  have angle := observerPowerEntry_spec radiusNN angularNN tol angularGap
  have small : entry < 1 := lt_of_le_of_lt (min_le_left _ _) broad.2.1
  refine ⟨lt_min broad.1 (lt_min lattice.1 angle.1),small,?_⟩
  intro a ha used d w step r hd hw width installed hr rad
  have rate : 0 < a^β := Real.rpow_pos_of_pos ha _
  have stepPos : 0 < step := by rw [installed]; exact mul_pos hd rate
  have paid := broad.2.2 a ha (used.trans (min_le_left _ _)) _ (div_nonneg hd.le hw.le) width
  have paidMesh := lattice.2.2 a ha (used.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (step/d) (div_nonneg stepPos.le hd.le)
    (by rw [installed, one_mul]; exact le_of_eq (by field_simp))
  have amount : 0 ≤ (d/w)^(p+1) := pow_nonneg (div_nonneg hd.le hw.le) _
  have first := (mul_le_mul_of_nonneg_left (le_max_left grid cont) amount).trans paid
  have second := (mul_le_mul_of_nonneg_left (le_max_right grid cont) amount).trans paid
  refine ⟨stepPos,?_,?_,?_,
    angle.2.2 a ha (used.trans ((min_le_right _ _).trans (min_le_right _ _))) r hr rad⟩
  · rw [installed]
    exact mul_le_of_le_one_right hd.le (Real.rpow_le_one ha.le (used.trans small.le) positive.le)
  · rw [add_mul]
    linarith only [first,paidMesh]
  · rw [mul_comm]
    exact second.trans (mul_le_mul_of_nonneg_right (half_le_self tol.le) (Real.rpow_nonneg ha.le _))

end CriticalEmbedding.Convergence
end
