import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature

/-!
# An exterior sample on the actual lattice

Choose one original grid center in the inner ball before choosing a
direction. Five packet widths from that center is outside the repaired
core, but still in the plateau of the physical bump. The denominator
of its square normalization is bounded by the original overlap count.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Metric CriticalEmbedding.Endpoint
open scoped Classical

variable {n : ℕ}

theorem exterior_lattice_center
    (c : CriticalEmbedding.E n) (step w : {t : ℝ // 0 < t})
    (fit : (n+1:ℝ)*(step:ℝ) ≤ (w:ℝ)) :
    ∃ m ∈ physicalLatticeSites (closedBall c (16*(w:ℝ))) (isCompact_closedBall _ _) step,
      dist (physicalLatticeSite (step:ℝ) m) c ≤ (w:ℝ) := by
  let m := fun j : Fin n => ⌊-c j/(step:ℝ)⌋
  let z := physicalLatticeSite (step:ℝ) m
  have hp := step.property
  have side (j : Fin n) : ‖(z-c) j‖ ≤ (step:ℝ) := by
    change ‖-(step:ℝ)*(m j:ℝ)-c j‖ ≤ (step:ℝ)
    have lo : (m j:ℝ)*(step:ℝ) ≤ -c j := (le_div_iff₀ hp).mp (Int.floor_le _)
    have hi : -c j < ((m j:ℝ)+1)*(step:ℝ) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [lo,hi,hp]
  have square : ‖z-c‖^2 ≤ (n:ℝ)*(step:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (step:ℝ)^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (side j) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have bound : dist z c ≤ (w:ℝ) := by
    rw [dist_eq_norm]
    apply le_trans _ fit
    by_contra! big
    have strict := mul_self_lt_mul_self (by positivity : 0 ≤ (n+1:ℝ)*(step:ℝ)) big
    have size : (n:ℝ) ≤ (n+1:ℝ)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    have scaled := mul_le_mul_of_nonneg_right size (sq_nonneg (step:ℝ))
    nlinarith only [square,strict,scaled]
  refine ⟨m,(mem_physicalLatticeSites _ _ _ _).mpr (mem_closedBall.mpr ?_),bound⟩
  exact bound.trans (by linarith only [w.property])

theorem normalized_bump_lower {I : Type*} [Fintype I] (b : I → ℝ)
    (range : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (i : I) (one : b i = 1) (overlap : ℕ)
    (size : (Finset.univ.filter (fun j => b j ≠ 0)).card ≤ overlap) :
    1 / Real.sqrt (1+(overlap:ℝ)) ≤ b i * (Real.sqrt (∑ j, (b j)^2))⁻¹ := by
  let active := Finset.univ.filter (fun j => b j ≠ 0)
  have exactSum : (∑ j, (b j)^2) = ∑ j ∈ active, (b j)^2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ out
    have zero : b j = 0 := Classical.byContradiction fun live =>
      out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩)
    rw [zero,zero_pow (by decide : 2 ≠ 0)]
  have hi : (∑ j, (b j)^2) ≤ 1+(overlap:ℝ) := by
    rw [exactSum]
    calc
      _ ≤ ∑ _j ∈ active, (1:ℝ) := Finset.sum_le_sum fun j _ =>
        pow_le_one₀ (range j).1 (range j).2
      _ = (active.card:ℝ) := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      _ ≤ (overlap:ℝ) := by exact_mod_cast size
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have pos : 0 < ∑ j, (b j)^2 := by
    have member := Finset.single_le_sum (f:=fun j => (b j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    exact (by rw [one,one_pow]; exact zero_lt_one : 0 < (b i)^2).trans_le member
  rw [one,one_mul,one_div]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr pos)).mpr
    (Real.sqrt_le_sqrt hi)

/-- The point lies in the open support of the actual cut. Its positive
value is bounded below using only the overlap and raw damping prices. -/
theorem exterior_carrier_site
    (c z u : CriticalEmbedding.E n) (nz : u ≠ 0) (d w ρ : ℝ)
    (hd : 0 < d) (hp : 0 ≤ ρ) (small : 5*ρ < 1) (fit : 5*d ≤ w)
    (close : dist z c ≤ w)
    (mask χ : CriticalEmbedding.E n → ℝ) (m : ℝ) (mp : 0 < m)
    (plateau : ∀ y, dist y c ≤ 2*w → m ≤ mask y)
    (cut : ∀ q, ‖q‖ < 1 → χ q = 1)
    (damping : CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n))
    {K : ℝ} (price : ‖damping‖ ≤ K) :
    let t := 5*d/‖u‖
    let x := z+t • u
    let q := d⁻¹ • (x-z)
    let hit := fun y => mask (z+d • y) * χ (ρ • y)
    0 < t ∧ ‖q‖ = 5 ∧ dist x c ≤ 2*w ∧ χ (ρ • q) = 1 ∧
      q ∈ Function.support hit ∧
      m*Real.exp (-(25*K)/2) ≤ hit q * Real.exp (-(damping q q)/2) := by
  intro t x q hit
  have un := norm_pos_iff.mpr nz
  have tp : 0 < t := div_pos (by positivity) un
  have radius : ‖x-z‖ = 5*d := by
    dsimp only [x]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg tp.le]
    exact div_mul_cancel₀ _ un.ne'
  have length : ‖q‖ = 5 := by
    dsimp only [q]
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,radius]
    field_simp [hd.ne']
  have live : χ (ρ • q) = 1 := cut _ (by
    rw [norm_smul,Real.norm_of_nonneg hp,length,mul_comm]
    exact small)
  have near : dist x c ≤ 2*w := by
    refine (dist_triangle x z c).trans ?_
    rw [dist_eq_norm x z,radius,two_mul]
    exact add_le_add fit close
  have active : m ≤ hit q := by
    dsimp only [hit]
    rw [live,mul_one,show z+d • q = x by
      dsimp only [q]
      rw [smul_inv_smul₀ hd.ne',add_comm,sub_add_cancel]]
    exact plateau x near
  have upper : damping q q ≤ ‖damping‖*‖q‖*‖q‖ := (le_abs_self (damping q q)).trans
    (by simpa only [Real.norm_eq_abs] using damping.le_opNorm₂ q q)
  rw [length] at upper
  refine ⟨tp,length,near,live,(mp.trans_le active).ne',?_⟩
  exact mul_le_mul active (Real.exp_le_exp.mpr (by linarith only [price,upper]))
    (Real.exp_pos _).le (mp.trans_le active).le

#print axioms exterior_lattice_center
#print axioms normalized_bump_lower
#print axioms exterior_carrier_site
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
