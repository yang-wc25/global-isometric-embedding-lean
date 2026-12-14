import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets

/-!
# Joint width and space prices at a prescribed positive density

The lower bound comes from the common tensor and the selected template.
It may be arbitrarily small. The same finite compact interval buys both
square roots in the position columns and reciprocals in the signed rows.
-/

noncomputable section
open Set Function CriticalEmbedding.Installation CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

local notation "Pos" => {x : ℝ // 0 < x}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalization uses exactly the spatial weight on the first derivative.
This estimate includes both endpoints of the width interval. -/
private theorem density_width_unit (N : ℕ) (w : Pos) (K : Set (ℝ × V))
    (fit : ∀ u ∈ K, |u.1| ≤ (w:ℝ)) :
    WeightedJetBound N w K (fun u ↦ u.1/(w:ℝ)) 1 := by
  let fst : ℝ × V →L[ℝ] ℝ := (w:ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ V
  have eq : (fun u : ℝ × V ↦ u.1/(w:ℝ)) = fst := by
    funext u
    simp [fst,div_eq_mul_inv,mul_comm]
  have op : ‖fst‖ ≤ (w:ℝ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr w.property.le) (fun u ↦ by
      change ‖(w:ℝ)⁻¹ • u.1‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.property)]
      exact mul_le_mul_of_nonneg_left (le_max_left ‖u.1‖ ‖u.2‖) (inv_nonneg.mpr w.property.le))
  rw [eq]
  refine ⟨zero_le_one,?_⟩
  intro k _ u hu
  rcases k with _ | k
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,← eq,Real.norm_eq_abs,
      abs_div,abs_of_pos w.property]
    exact (div_le_one w.property).mpr (fit u hu)
  rcases k with _ | k
  · rw [pow_one,norm_iteratedFDeriv_one,fst.fderiv]
    exact (mul_le_mul_of_nonneg_left op w.property.le).trans_eq (mul_inv_cancel₀ w.property.ne')
  · have same : fderiv ℝ (fst : ℝ × V → ℝ) = (fun _ ↦ fst) := funext fun u ↦ fst.fderiv
    rw [← norm_iteratedFDeriv_fderiv,same,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]
    exact zero_le_one

private theorem density_width_product (N : ℕ) (w : Pos) (K : Set (ℝ × V))
    (fit : ∀ u ∈ K, |u.1| ≤ (w:ℝ)) (g : ℝ × V → ℝ) (smooth : ContDiff ℝ ∞ g)
    {C : ℝ} (paid : WeightedJetBound N w K g C) (k : ℕ) :
    WeightedJetBound N w K (fun u ↦ (u.1/(w:ℝ))^k*g u) (((2:ℝ)^N)^k*C) := by
  have width : ContDiff ℝ ∞ (fun u : ℝ × V ↦ u.1/(w:ℝ)) := contDiff_fst.div_const _
  induction k with
  | zero => simpa only [pow_zero,one_mul] using paid
  | succ k ih =>
    have result := weighted_jet_scalar_product (fun u : ℝ × V ↦ u.1/(w:ℝ))
      (fun u ↦ (u.1/(w:ℝ))^k*g u) isOpen_univ width.contDiffOn
      ((width.pow k).mul smooth).contDiffOn (subset_univ K) w N
      (density_width_unit N w K fit) ih
    simpa only [smul_eq_mul,pow_succ',mul_one,mul_assoc] using result

private theorem density_monomial_price {N : ℕ} {w : Pos} {O : Set V} {I : Set ℝ}
    (fit : ∀ d ∈ I, |d| ≤ (w:ℝ)) (g : V → ℝ) (smooth : ContDiff ℝ ∞ g)
    (k : ℕ) {C : ℝ} (paid : WeightedJetBound N w O (fun z ↦ (w:ℝ)^k • g z) C) :
    WeightedJetBound N w (I ×ˢ O) (fun u ↦ u.1^k*g u.2) (((2:ℝ)^N)^(k+1)*|C|) := by
  let proj := ContinuousLinearMap.snd ℝ ℝ V
  have contraction : ‖proj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u ↦ by
      rw [one_mul]
      change ‖u.2‖ ≤ max ‖u.1‖ ‖u.2‖
      exact le_max_right _ _)
  have lifted := weighted_jet_precompose_contraction proj contraction
    (fun z ↦ (w:ℝ)^k • g z) (Ω:=univ) (B:=O) (K:=I ×ˢ O)
    isOpen_univ (smooth.const_smul _).contDiffOn (subset_univ _) (fun _ hu ↦ hu.2) w N paid
  have exactPrice := density_width_product N w (I ×ˢ O) (fun u hu ↦ fit _ hu.1) _
    ((smooth.const_smul _).comp proj.contDiff) lifted k
  have same : (fun u : ℝ × V ↦ u.1^k*g u.2) =
      (fun u ↦ (u.1/(w:ℝ))^k * (((fun z ↦ (w:ℝ)^k • g z) ∘ proj) u)) := by
    funext u
    change u.1^k*g u.2 = (u.1/(w:ℝ))^k*((w:ℝ)^k*g u.2)
    rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
  have cheaper : ((2:ℝ)^N)^k*C ≤ ((2:ℝ)^N)^(k+1)*|C| := by
    rw [abs_of_nonneg paid.1]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_succ _)) paid.1
  rw [same]
  exact ⟨exactPrice.1.trans cheaper,fun j hj u hu ↦ (exactPrice.2 j hj u hu).trans cheaper⟩

/-- A common coefficient table pays the jet of the actual polynomial
in the width coordinate and all center coordinates together. -/
theorem weighted_density_polynomial (p N J : ℕ) (fitOrder : N+p ≤ J)
    (w : Pos) (O : Set V) (I : Set ℝ) (fit : ∀ d ∈ I, |d| ≤ (w:ℝ))
    (f : ℕ → V → ℝ) (smooth : ∀ k ≤ p, ContDiff ℝ ∞ (f k)) (C : ℕ → ℝ)
    (source : ∀ k ≤ p, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • f k z) (C k)) :
    let rho := fun u : ℝ × V ↦ ∑ k : Fin (p+1), u.1^k.val * f k.val u.2
    let R := ∑ k : Fin (p+1), ((2:ℝ)^N)^(k.val+1) * |C k.val|
    ContDiff ℝ ∞ rho ∧ WeightedJetBound N w (I ×ˢ O) rho R := by
  intro rho R
  let term := fun (k : Fin (p+1)) (u : ℝ × V) ↦ u.1^k.val * f k.val u.2
  have regular (k : Fin (p+1)) : ContDiff ℝ ∞ (term k) :=
    (contDiff_fst.pow _).mul ((smooth _ (Nat.le_of_lt_succ k.isLt)).comp contDiff_snd)
  have paid (k : Fin (p+1)) :
      WeightedJetBound N w (I ×ˢ O) (term k) (((2:ℝ)^N)^(k.val+1) * |C k.val|) := by
    have hk := Nat.le_of_lt_succ k.isLt
    have cost := source k.val hk
    exact density_monomial_price fit (f k.val) (smooth k.val hk) k.val
      ⟨cost.1,fun j hj x hx ↦ cost.2 j (by omega) x hx⟩
  refine ⟨ContDiff.sum (s:=Finset.univ) (fun k _ ↦ regular k),
    Finset.sum_nonneg (fun k _ ↦ (paid k).1),?_⟩
  intro j hj u hu
  change (w:ℝ)^j * ‖iteratedFDeriv ℝ j (fun y ↦ ∑ k : Fin (p+1), term k y) u‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun k _ ↦ (regular k).contDiffAt.of_le (by simp))]
  calc
    _ ≤ (w:ℝ)^j * ∑ k : Fin (p+1), ‖iteratedFDeriv ℝ j (term k) u‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)
    _ = ∑ k : Fin (p+1), (w:ℝ)^j * ‖iteratedFDeriv ℝ j (term k) u‖ := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ (paid k).2 j hj u hu

private def positiveDensityMap (reciprocal : Bool) : ℝ → ℝ :=
  if reciprocal then fun t ↦ t⁻¹ else Real.sqrt

private theorem positiveDensityMap_smooth (reciprocal : Bool) :
    ContDiffOn ℝ ∞ (positiveDensityMap reciprocal) (Ioi (0:ℝ)) := by
  cases reciprocal
  · exact fun x hx ↦ (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  · intro x hx
    have h : ContDiffAt ℝ ∞ (fun y : ℝ ↦ y) x := contDiffAt_id
    exact (h.inv (ne_of_gt (show (0:ℝ) < x from hx))).contDiffWithinAt

private theorem positiveDensityInterval (N : ℕ) (L : Pos) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b j, j ≤ N → ∀ x ∈ Icc (L:ℝ) R,
      ‖iteratedFDeriv ℝ j (positiveDensityMap b) x‖ ≤ C :=
  compactChartFiniteOrders N positiveDensityMap (fun _ ↦ Icc (L:ℝ) R)
    (fun _ ↦ Ioi (0:ℝ)) (fun _ ↦ isCompact_Icc) (fun _ ↦ isOpen_Ioi)
    (fun _ _ hx ↦ L.property.trans_le hx.1) (fun b ↦ (positiveDensityMap_smooth b).of_le (by simp))

def positiveDensityPrice (N : ℕ) (L : Pos) (R : ℝ) : ℝ :=
  (N.factorial:ℝ) * (positiveDensityInterval N L R).choose * (1+((N:ℝ)+1)*R)^N

/-- Only the values on the observed set require a positive lower bound.
The smoothness and jet conclusions include boundary observations. -/
theorem weighted_positive_density (N : ℕ) (L : Pos) {R : ℝ}
    {w : Pos} {K : Set V} {rho : V → ℝ} (smooth : ContDiff ℝ ∞ rho)
    (paid : WeightedJetBound N w K rho R) (lower : ∀ z ∈ K, (L:ℝ) ≤ rho z) :
    (∀ z ∈ K, ContDiffAt ℝ ∞ (Real.sqrt ∘ rho) z ∧ ContDiffAt ℝ ∞ (fun y ↦ (rho y)⁻¹) z) ∧
    WeightedJetBound N w K (Real.sqrt ∘ rho) (positiveDensityPrice N L R) ∧
    WeightedJetBound N w K (fun z ↦ (rho z)⁻¹) (positiveDensityPrice N L R) := by
  have positive (z : V) (hz : z ∈ K) : 0 < rho z := L.property.trans_le (lower z hz)
  have charge (b : Bool) :
      WeightedJetBound N w K (positiveDensityMap b ∘ rho) (positiveDensityPrice N L R) := by
    let cap := positiveDensityInterval N L R
    have nonneg := paid.1
    refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) cap.choose_spec.1.le)
      (pow_nonneg (by positivity) _),?_⟩
    intro k hk z hz
    have upper : rho z ≤ R := (le_abs_self _).trans (by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        using paid.2 0 (Nat.zero_le _) z hz)
    exact weighted_spatial_operator_comp_price rho (positiveDensityMap b) isOpen_univ isOpen_Ioi
      smooth.contDiffOn (positiveDensityMap_smooth b) z (mem_univ z) hz (positive z hz) w N R
      cap.choose paid (fun j hj ↦ cap.choose_spec.2 b j hj _ ⟨lower z hz,upper⟩) k hk
  refine ⟨?_,charge false,charge true⟩
  intro z hz
  exact ⟨(Real.contDiffAt_sqrt (positive z hz).ne').comp z smooth.contDiffAt,
    smooth.contDiffAt.inv (positive z hz).ne'⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
