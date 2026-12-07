import CriticalEmbedding.SignedPencils.P02.HardyMonomialShift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-! # Successive moments of the complex sphere

Rotate two coordinates and differentiate the inner product of two different
monomials. Orthogonality eliminates the terms whose multidegrees differ.
Summing the surviving two-coordinate identities uses the unit sphere equation.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Metric MeasureTheory Set InnerProductSpace

private def pairCoordinate {m : ℕ} (i j : Fin m) (t : ℝ) (x : Fin m → ℂ) (k : Fin m) : ℂ :=
  if k = i then (Real.cos t : ℂ) * x i + (Real.sin t : ℂ) * x j
  else if k = j then (Real.cos t : ℂ) * x j - (Real.sin t : ℂ) * x i else x k

private theorem pairCoordinate_inverse {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (t : ℝ) (x : Fin m → ℂ) (k : Fin m) :
    pairCoordinate i j (-t) (pairCoordinate i j t x) k = x k := by
  have hc : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [Complex.ofReal_cos,Complex.ofReal_sin] at hc
  by_cases hki : k = i
  · subst k
    simp [pairCoordinate,hij,Ne.symm hij]
    linear_combination (x i) * hc
  by_cases hkj : k = j
  · subst k
    simp [pairCoordinate,hij,Ne.symm hij]
    linear_combination (x j) * hc
  · simp [pairCoordinate,hki,hkj]

private theorem pair_norm_sq (t : ℝ) (x y : ℂ) :
    ‖(Real.cos t : ℂ)*x + (Real.sin t : ℂ)*y‖^2 +
      ‖(Real.cos t : ℂ)*y - (Real.sin t : ℂ)*x‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (x.re^2 + x.im^2 + y.re^2 + y.im^2) * Real.cos_sq_add_sin_sq t

private def pairRotation {m : ℕ} {i j : Fin m} (hij : i ≠ j) (t : ℝ) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun x := WithLp.toLp 2 (pairCoordinate i j t x)
  invFun x := WithLp.toLp 2 (pairCoordinate i j (-t) x)
  left_inv x := (WithLp.ext_iff 2).mpr (funext (pairCoordinate_inverse hij t x))
  right_inv x := (WithLp.ext_iff 2).mpr (funext fun k => by
    simpa only [neg_neg] using pairCoordinate_inverse hij (-t) x k)
  map_add' x y := by
    apply (WithLp.ext_iff 2).mpr
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [pairCoordinate,hi,hj,hij,Ne.symm hij,mul_add] <;> ring
  map_smul' r x := by
    apply (WithLp.ext_iff 2).mpr
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [pairCoordinate,hi,hj,hij,Ne.symm hij,Complex.real_smul] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ k, ‖pairCoordinate i j t x k‖^2 = ∑ k, ‖x k‖^2
    let s := (Finset.univ.erase i).erase j
    have hdecomp (f : Fin m → ℝ) : ∑ k, f k = f i + f j + ∑ k ∈ s, f k := by
      rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ i),
        ← (Finset.univ.erase i).add_sum_erase _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
        add_assoc]
    rw [hdecomp, hdecomp (fun k => ‖x k‖^2)]
    apply congrArg₂ (· + ·)
    · simpa only [pairCoordinate,if_pos rfl,if_neg (Ne.symm hij),if_true] using pair_norm_sq t (x i) (x j)
    · apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hkj, hki, _⟩ := (by simpa [s,Finset.mem_erase] using hk :
        k ≠ j ∧ k ≠ i ∧ k ∈ (Finset.univ : Finset (Fin m)))
      simp [pairCoordinate,hki,hkj]

private def outsideIndex {m : ℕ} (a : Fin m → ℕ) (i j k : Fin m) : ℕ :=
  if k = i ∨ k = j then 0 else a k

private def pairIndex {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) (s t : ℕ) :=
  outsideIndex a i j + s • monomialUnitIndex i + t • monomialUnitIndex j

private theorem sphereMonomial_nsmul {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    sphereMonomial (n • a) = sphereMonomial a ^ n := by
  induction n with
  | zero => simp [sphereMonomial]
  | succ n h => rw [succ_nsmul, sphereMonomial_add, h, pow_succ]

private theorem pairIndex_polynomial {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) (s t : ℕ) :
    sphereMonomial (pairIndex a i j s t) = sphereMonomial (outsideIndex a i j) *
      (hardySphereCoordinate m i)^s * (hardySphereCoordinate m j)^t := by
  simp only [pairIndex,sphereMonomial_add,sphereMonomial_nsmul,sphereMonomial_unitIndex]

private theorem outside_rotate {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j)
    (t : ℝ) (x : HardySphere m) :
    sphereMonomial (outsideIndex a i j) (sphereRotation (pairRotation hij t) x) =
      sphereMonomial (outsideIndex a i j) x := by
  simp only [sphereMonomial,ContinuousMap.prod_apply,ContinuousMap.pow_apply]
  apply Finset.prod_congr rfl
  intro k _
  change pairCoordinate i j t x.val k ^ outsideIndex a i j k = (x.val k)^outsideIndex a i j k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [outsideIndex,pairCoordinate,hi,hj]

private def rotatedPolynomial {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) (s t : ℕ) (v : ℝ) :
    C(HardySphere m, ℂ) :=
  let X := hardySphereCoordinate m i
  let Y := hardySphereCoordinate m j
  sphereMonomial (outsideIndex a i j) *
    (Real.cos v • X + Real.sin v • Y)^s * (Real.cos v • Y - Real.sin v • X)^t

private theorem rotatedPolynomial_apply {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j)
    (s t : ℕ) (v : ℝ) (x : HardySphere m) :
    rotatedPolynomial a i j s t v x =
      sphereMonomial (pairIndex a i j s t) (sphereRotation (pairRotation hij v) x) := by
  rw [pairIndex_polynomial]
  change _ = sphereMonomial (outsideIndex a i j) (sphereRotation (pairRotation hij v) x) *
    (pairCoordinate i j v x.val i)^s * (pairCoordinate i j v x.val j)^t
  rw [outside_rotate]
  simp [rotatedPolynomial,pairCoordinate,hij,Ne.symm hij,Complex.real_smul,hardySphereCoordinate] <;> rfl

private theorem real_zero_smul_sphere {m : ℕ} (f : C(HardySphere m,ℂ)) : (0 : ℝ) • f = 0 := by
  ext x
  change (0 : ℝ) • f x = (0 : ℂ)
  exact zero_smul ℝ (f x)

private theorem rotatedPolynomial_zero {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) (s t : ℕ) :
    rotatedPolynomial a i j s t 0 = sphereMonomial (pairIndex a i j s t) := by
  simp [rotatedPolynomial,pairIndex_polynomial,real_zero_smul_sphere]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem rotatedPolynomial_deriv {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) (s t : ℕ) :
    HasDerivAt (rotatedPolynomial a i j s t)
      (s • sphereMonomial (pairIndex a i j (s-1) (t+1)) -
       t • sphereMonomial (pairIndex a i j (s+1) (t-1))) 0 := by
  let X := hardySphereCoordinate m i
  let Y := hardySphereCoordinate m j
  let G := sphereMonomial (outsideIndex a i j)
  have hx : HasDerivAt (fun v : ℝ => Real.cos v • X + Real.sin v • Y) Y 0 := by
    simpa [real_zero_smul_sphere,Pi.add_def] using ((Real.hasDerivAt_cos 0).smul_const X).add ((Real.hasDerivAt_sin 0).smul_const Y)
  have hy : HasDerivAt (fun v : ℝ => Real.cos v • Y - Real.sin v • X) (-X) 0 := by
    simpa [real_zero_smul_sphere,Pi.sub_def] using ((Real.hasDerivAt_cos 0).smul_const Y).sub ((Real.hasDerivAt_sin 0).smul_const X)
  apply (((hasDerivAt_const (0:ℝ) G).mul (hx.pow s)).mul (hy.pow t)).congr_deriv
  simp [G,X,Y,pairIndex_polynomial,nsmul_eq_mul,pow_succ,real_zero_smul_sphere] <;> ring

private theorem inner_toLp_pair {m : ℕ} (f g : C(HardySphere m,ℂ)) :
    inner ℂ (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ f)
      (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ g) =
      ∫ x, inner ℂ (f x) (g x) ∂(hardySurfaceMeasure m) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (hardySurfaceMeasure m) f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (hardySurfaceMeasure m) g] with x hf hg
  rw [hf,hg]

private theorem pairIndex_at_first {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j)
    (s t : ℕ) : pairIndex a i j s t i = s := by
  simp [pairIndex,outsideIndex,monomialUnitIndex,hij,Ne.symm hij,nsmul_eq_mul]

private theorem rotated_pair_inner_zero {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j)
    (s t p q : ℕ) (hsp : s ≠ p) (v : ℝ) :
    let L := (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ :
      C(HardySphere m,ℂ) →L[ℂ] Lp ℂ 2 (hardySurfaceMeasure m))
    inner ℂ (L (rotatedPolynomial a i j s t v)) (L (rotatedPolynomial a i j p q v)) = 0 := by
  have hne : pairIndex a i j s t ≠ pairIndex a i j p q := by
    intro h
    exact hsp (by simpa only [pairIndex_at_first a hij] using congrFun h i)
  let f := sphereMonomial (pairIndex a i j s t)
  let g := sphereMonomial (pairIndex a i j p q)
  dsimp only
  rw [inner_toLp_pair]
  calc
    _ = ∫ x, inner ℂ (f (sphereRotation (pairRotation hij v) x))
          (g (sphereRotation (pairRotation hij v) x)) ∂(hardySurfaceMeasure m) := by
      simp_rw [rotatedPolynomial_apply a hij]
      rfl
    _ = ∫ x, inner ℂ (f x) (g x) ∂(hardySurfaceMeasure m) :=
      (sphereRotation_measurePreserving (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m)))
        (pairRotation hij v)).integral_comp
          (sphereRotation (pairRotation hij v)).toMeasurableEquiv.measurableEmbedding
          (fun x : HardySphere m => inner ℂ (f x) (g x))
    _ = 0 := by
      rw [← inner_toLp_pair]
      exact sphereMonomial_orthogonal hne

def sphereMonomialMoment {m : ℕ} (a : Fin m → ℕ) : ℝ := ‖hardyMonomial a‖ ^ 2

/-- Differentiating the actual unitary pullback, before taking real parts. -/
private theorem pairMoment_exchange {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j)
    (s t : ℕ) :
    (s+1 : ℝ) * sphereMonomialMoment (pairIndex a i j s (t+1)) =
      (t+1 : ℝ) * sphereMonomialMoment (pairIndex a i j (s+1) t) := by
  let L := (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ :
    C(HardySphere m,ℂ) →L[ℂ] Lp ℂ 2 (hardySurfaceMeasure m)).restrictScalars ℝ
  let M (p q : ℕ) := L (sphereMonomial (pairIndex a i j p q))
  let V (p q : ℕ) (v : ℝ) := L (rotatedPolynomial a i j p q v)
  have hV (p q : ℕ) : HasDerivAt (V p q) (p • M (p-1) (q+1) - q • M (p+1) (q-1)) 0 := by
    simpa only [V,M,Function.comp_def,map_sub,map_nsmul] using
      L.hasFDerivAt.comp_hasDerivAt 0 (rotatedPolynomial_deriv a i j p q)
  have h0 (p q : ℕ) : V p q 0 = M p q := by simp only [V,M,rotatedPolynomial_zero]
  have hz : (fun v => inner ℂ (V (s+1) t v) (V s (t+1) v)) = fun _ => 0 :=
    funext fun v => rotated_pair_inner_zero a hij (s+1) t s (t+1) (by omega) v
  have hd := (hV (s+1) t).inner ℂ (hV s (t+1))
  rw [hz] at hd
  have he := hd.unique (hasDerivAt_const (0:ℝ) (0:ℂ))
  have hort (p q u w : ℕ) (hne : p ≠ u) : inner ℂ (M p q) (M u w) = 0 := by
    apply sphereMonomial_orthogonal
    intro h
    exact hne (by simpa only [pairIndex_at_first a hij] using congrFun h i)
  simp only [h0,Nat.add_sub_cancel,inner_sub_right,inner_sub_left,inner_smul_right_eq_smul,
    inner_smul_left_eq_smul,hort (s+1) t (s-1) (t+1+1) (by omega),
    hort (s+1+1) (t-1) s (t+1) (by omega),smul_zero,zero_sub,sub_zero,nsmul_eq_mul,
    inner_self_eq_norm_sq_to_K] at he
  have hc : ((s+1 : ℕ) : ℂ) * (‖M s (t+1)‖ : ℂ)^2 =
      ((t+1 : ℕ) : ℂ) * (‖M (s+1) t‖ : ℂ)^2 := by
    linear_combination he
  have hr : ((s+1 : ℕ) : ℝ) * ‖M s (t+1)‖^2 =
      ((t+1 : ℕ) : ℝ) * ‖M (s+1) t‖^2 := by exact_mod_cast hc
  have hnorm (p q : ℕ) : ‖M p q‖ ^ 2 = sphereMonomialMoment (pairIndex a i j p q) := rfl
  rw [hnorm,hnorm] at hr
  simpa only [Nat.cast_add,Nat.cast_one] using hr

private theorem pairIndex_succ_first {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) :
    pairIndex a i j (a i + 1) (a j) = monomialUnitIndex i + a := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp_all [pairIndex,outsideIndex,monomialUnitIndex,nsmul_eq_mul,add_comm]

private theorem pairIndex_succ_second {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) :
    pairIndex a i j (a i) (a j + 1) = monomialUnitIndex j + a := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp_all [pairIndex,outsideIndex,monomialUnitIndex,nsmul_eq_mul,add_comm]

theorem sphereMonomialMoment_exchange {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) :
    (a i + 1 : ℝ) * sphereMonomialMoment (monomialUnitIndex j + a) =
      (a j + 1 : ℝ) * sphereMonomialMoment (monomialUnitIndex i + a) := by
  by_cases h : i = j
  · subst j
    rfl
  · simpa only [pairIndex_succ_first a h,pairIndex_succ_second a h] using
      pairMoment_exchange a h (a i) (a j)

theorem sphereMonomialMoment_sum {m : ℕ} (a : Fin m → ℕ) :
    ∑ j, sphereMonomialMoment (monomialUnitIndex j + a) = sphereMonomialMoment a := by
  let T := hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m)
  let z := hardySphereCoordinate m
  have h := congrArg (fun B : sphereHardySpace m →L[ℂ] sphereHardySpace m =>
    inner ℂ (hardyMonomial a) (B (hardyMonomial a))) (sphereToeplitz_sum_adjoint_comp m)
  change inner ℂ (hardyMonomial a) ((∑ j, (T (z j)).adjoint.comp (T (z j))) (hardyMonomial a)) =
    inner ℂ (hardyMonomial a) (hardyMonomial a) at h
  simp only [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,T,z,coordinateShift_monomial,inner_self_eq_norm_sq_to_K] at h
  unfold sphereMonomialMoment
  exact_mod_cast h

theorem sphereMonomialMoment_succ {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    ((m : ℝ) + ∑ i, (a i : ℝ)) * sphereMonomialMoment (monomialUnitIndex j + a) =
      (a j + 1 : ℝ) * sphereMonomialMoment a := by
  let M := sphereMonomialMoment (monomialUnitIndex j + a)
  calc
    _ = (∑ i, (a i + 1 : ℝ)) * M := by simp [M,Finset.sum_add_distrib,add_comm]
    _ = ∑ i, (a i + 1 : ℝ) * M := Finset.sum_mul _ _ _
    _ = ∑ i, (a j + 1 : ℝ) * sphereMonomialMoment (monomialUnitIndex i + a) :=
      Finset.sum_congr rfl fun i _ => sphereMonomialMoment_exchange a i j
    _ = _ := by rw [← Finset.mul_sum, sphereMonomialMoment_sum]

/-- The explicit weight in TeX 1683–1685, for the actual coordinate operator
and its genuine normalized monomial basis. Neither a Gaussian moment nor a
weight relation is an assumption. -/
theorem coordinateShift_basis_explicit {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (j : Fin m) :
    hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m)
      (hardySphereCoordinate m j) (hardyMonomialBasis hm a) =
      (Real.sqrt ((a j + 1 : ℝ) / ((m : ℝ) + ∑ i, (a i : ℝ))) : ℂ) •
        hardyMonomialBasis hm (monomialUnitIndex j + a) := by
  let M := hardyMonomial a
  let N := hardyMonomial (monomialUnitIndex j + a)
  let d : ℝ := m + ∑ i, (a i : ℝ)
  have hM : 0 < ‖M‖ := norm_pos_iff.mpr (hardyMonomial_ne_zero hm a)
  have hd : 0 < d := add_pos_of_pos_of_nonneg (by exact_mod_cast hm) (Finset.sum_nonneg (by intros; positivity))
  have hsq : (‖N‖ / ‖M‖)^2 = (a j + 1 : ℝ)/d := by
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero _ hM.ne') hd.ne').mpr
    simpa only [M,N,d,sphereMonomialMoment,mul_comm] using sphereMonomialMoment_succ a j
  rw [coordinateShift_basis]
  change ((‖N‖ : ℂ) / (‖M‖ : ℂ)) • _ = (Real.sqrt ((a j + 1 : ℝ)/d) : ℂ) • _
  rw [← hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hM.le), Complex.ofReal_div]

end CriticalEmbedding.SignedPencils.P02
