import CriticalEmbedding.Foundations.Phase1.CoordinatePencil
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets
import CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks
import CriticalEmbedding.ThirdBatch10.IntegerCarrierTreeCheck
import CriticalEmbedding.ThirdBatch10.IntegerCarrierSegmentCheck
import CriticalEmbedding.ThirdBatch10.IntegerCarrierQuadraticCheck

/-! Core entry point for the existing integer-carrier identities and jet estimates.
The occurrence-tree estimate uses the net labels after genuine cancellations;
the original phase functions and fastest surviving wavelength are unchanged. -/

namespace CriticalEmbedding.Correction.IntegerCarriers

export CriticalEmbedding.ThirdBatch10
  (normalized_carrier_fderiv_and_jet_bound
   integer_carrier_product_eq_exp
   normalized_integer_carrier_product_jet_bound
   normalized_integer_carrier_tree_jet_bound
   normalized_integer_carrier_segment_bound
   quadratic_real_carrier_formula_and_lipschitz)

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper
open scoped BigOperators NNReal

/-- Full source and frame bases identify the coordinate pencil with the
intrinsic operator on the dual kernel fiber. -/
private theorem bijective_of_full_reading_det_ne_zero
    {ι : Type*} {V : Type*} {F : Type*} {K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : Module.Basis ι ℝ V) (u : Module.Basis ι ℝ F)
    (e : F ≃L[ℝ] K) (T : V →L[ℝ] StrongDual ℝ K)
    (hnz : (fun s k => T (β k) (e (u s)) : Matrix ι ι ℝ).det ≠ 0) :
    Function.Bijective T := by
  classical
  let M : Matrix ι ι ℝ := fun s k => T (β k) (e (u s))
  let read : StrongDual ℝ K → (ι → ℝ) := fun l s => l (e (u s))
  have hread : Function.Injective read := by
    intro l₁ l₂ h
    have hlin : l₁.toLinearMap = l₂.toLinearMap :=
      (u.map e.toLinearEquiv).ext (fun s => congrFun h s)
    ext x
    exact DFunLike.congr_fun hlin x
  have hcoords (v : ι → ℝ) : read (T (β.equivFun.symm v)) = M.mulVec v := by
    funext s
    let row : V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (e (u s))).comp T
    change row (β.equivFun.symm v) = ∑ k, row (β k) * v k
    rw [β.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hrepr (v : V) : M.mulVec (β.equivFun v) = read (T v) := by
    simpa only [LinearEquiv.symm_apply_apply] using (hcoords (β.equivFun v)).symm
  have hunit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hnz)
  constructor
  · intro x y hxy
    apply β.equivFun.injective
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    rw [hrepr x, hrepr y, hxy]
  · intro l
    obtain ⟨v, hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) (read l)
    exact ⟨β.equivFun.symm v, hread ((hcoords v).trans hv)⟩

/-- On one guarded interaction ball the nominal pencil margin survives the motion of the
kernel frame and the actual normalized carrier. The resulting complex square pencil solves
every forcing reading in that same frame. -/
theorem mixed_carrier_pencil_gap_and_inverse_on_closedBall
    {Label : Type*} {ι : Type*} {E : Type*} {S : Type*} {W : Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E → S →L[ℝ] W} {i₀ : E} (c : KernelAtlasChart B F i₀)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (β : Module.Basis ι ℝ (StrongDual ℝ E))
    (u : Module.Basis ι ℝ F) (o : E) (r : ℝ) (hr : 0 ≤ r)
    (hchart : Metric.closedBall o r ⊆ c.domain)
    (m : Label →₀ ℤ) (φ : Label → E → ℝ) (wavelength : Label → ℝ)
    {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ : ∀ z ∈ Metric.closedBall o r, ∀ l ∈ m.support, ContDiffAt ℝ 2 (φ l) z)
    (hjet : ∀ z ∈ Metric.closedBall o r, ∀ l ∈ m.support,
      ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H)
    (ξ₀ : StrongDual ℝ E) (L : ℝ≥0) (e₀ eF g : ℝ) (hg : 0 < g) :
    let a : E → ℂ := fun z => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l z / wavelength l : ℝ) : ℂ))
    let κ := fun z => (-Complex.I * (w : ℂ) * (a z)⁻¹) • fderiv ℝ a z
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let A (z : E) (q : E →L[ℝ] ℂ) : Matrix ι ι ℝ := fun s k =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion z) (β k) (u s)
    dist (κ o) q₀ ≤ e₀ →
    (∀ z ∈ Metric.closedBall o r, |(A z q₀).det - (A o q₀).det| ≤ eF) →
    (∀ z ∈ Metric.closedBall o r, LipschitzOnWith L (fun q => (A z q).det)
      (Metric.closedBall q₀ (e₀ + 4 * H * r))) →
    g + eF + (L : ℝ) * (e₀ + 4 * H * r) ≤ |(A o q₀).det| →
    ∀ z (hz : z ∈ Metric.closedBall o r),
      let M : Matrix ι ι ℝ := fun s k => c.reading z (hchart hz)
        (normedMixedStressPencil j (B z) (Complex.reCLM.comp (κ z)) (β k)) (u s)
      let C : Matrix ι ι ℂ := (2 * Complex.I) • Complex.ofRealHom.mapMatrix M
      g ≤ |M.det| ∧ Function.Bijective (normedMixedStressPencil j (B z) (Complex.reCLM.comp (κ z))) ∧
        ∀ rhs : ι → ℂ, C.mulVec ((C⁻¹).mulVec rhs) = rhs := by
  classical
  intro a κ q₀ A hcenter hframe hangle hreserve z hz M C
  have ho : o ∈ Metric.closedBall o r := Metric.mem_closedBall_self hr
  have hseg : segment ℝ o z ⊆ Metric.closedBall o r :=
    (convex_closedBall o r).segment_subset ho hz
  have hmove : ‖κ z - κ o‖ ≤ (4 * H) * dist z o := by
    exact normalized_integer_carrier_segment_bound m φ wavelength hw hH hfast hm o z
      (fun y hy => hφ y (hseg hy)) (fun y hy => hjet y (hseg hy))
  have hzrad : dist z o ≤ r := Metric.mem_closedBall.mp hz
  have hnear : dist (κ z) q₀ ≤ e₀ + 4 * H * r := by
    calc
      dist (κ z) q₀ ≤ dist (κ z) (κ o) + dist (κ o) q₀ := dist_triangle _ _ _
      _ ≤ (4 * H) * r + e₀ := add_le_add
        ((show dist (κ z) (κ o) ≤ (4 * H) * dist z o by
          simpa only [dist_eq_norm] using hmove).trans (mul_le_mul_of_nonneg_left hzrad (by positivity))) hcenter
      _ = _ := add_comm _ _
  have hrad : 0 ≤ e₀ + 4 * H * r := dist_nonneg.trans hnear
  have hang := (hangle z hz).dist_le_mul (κ z) (Metric.mem_closedBall.mpr hnear)
    q₀ (Metric.mem_closedBall_self hrad)
  rw [Real.dist_eq] at hang
  have hangular : |(A z (κ z)).det - (A z q₀).det| ≤ (L : ℝ) * (e₀ + 4 * H * r) :=
    hang.trans (mul_le_mul_of_nonneg_left hnear L.coe_nonneg)
  have htriangle (x y : ℝ) : |x| ≤ |x - y| + |y| := by
    calc
      |x| = |(x - y) + y| := by rw [sub_add_cancel]
      _ ≤ |x - y| + |y| := abs_add_le _ _
  have hnom := htriangle (A o q₀).det (A z q₀).det
  rw [abs_sub_comm (A o q₀).det (A z q₀).det] at hnom
  have hact := htriangle (A z q₀).det (A z (κ z)).det
  rw [abs_sub_comm (A z q₀).det (A z (κ z)).det] at hact
  have hcoord : A z (κ z) = M := by
    ext s k
    change coordinatePencilOperator j (Complex.reCLM.comp (κ z)) (c.inclusion z) (β k) (u s) =
      c.reading z (hchart hz)
        (normedMixedStressPencil j (B z) (Complex.reCLM.comp (κ z)) (β k)) (u s)
    exact congrArg (fun P : StrongDual ℝ E →L[ℝ] StrongDual ℝ F => P (β k) (u s))
      (c.coordinatePencil_eq_reading j (Complex.reCLM.comp (κ z)) z (hchart hz))
  have hgap : g ≤ |M.det| := by
    rw [← hcoord]
    linarith only [hreserve, hnom, hact, hframe z hz, hangular]
  have hnz : M.det ≠ 0 := abs_pos.mp (hg.trans_le hgap)
  refine ⟨hgap, bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv z (hchart hz))
    (normedMixedStressPencil j (B z) (Complex.reCLM.comp (κ z))) hnz, ?_⟩
  have hcomplex : (Complex.ofRealHom.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hnz
  have hC : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    change (((2 * Complex.I) • Complex.ofRealHom.mapMatrix M).det) ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)) hcomplex
  intro rhs
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC, Matrix.one_mulVec]

/-- Solves the real and imaginary frozen principal equations for the actual integer carrier
on every stress using the chosen metric and the inverse on the true shape kernel. -/
theorem frozen_mixed_integer_carrier_principal_solve
    {ι : Type*} {V : Type*} {S : Type*} {N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (m : ι →₀ ℤ) (φ : ι → V → ℝ) (wavelength : ι → ℝ) {w : ℝ} (hw : 0 < w)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l) (x : V)
    (hφ : ∀ l ∈ m.support, ContDiffAt ℝ 1 (φ l) x)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (H : S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ q : S, q ≠ 0 → 0 < H q q) (B : S →L[ℝ] N) (hB : Function.Surjective B)
    (TR TI : StrongDual ℝ S) :
    let a : V → ℂ := fun y => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let ξ : StrongDual ℝ V :=
      ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x
    let M := normedMixedStressPencil j B ξ
    ∀ hM : Function.Bijective M,
      let E := LinearEquiv.ofBijective M.toLinearMap hM
      let π := fun T : StrongDual ℝ S => T.comp B.ker.subtypeL
      let cR := (1 / 2 : ℝ) • E.symm (π TI)
      let cI := (-1 / 2 : ℝ) • E.symm (π TR)
      let K := mixedStressCovector j ξ
      let eR := metricRowCoefficient H B (-(K cI) - (1 / 2 : ℝ) • TR)
      let eI := metricRowCoefficient H B (K cR - (1 / 2 : ℝ) • TI)
      (-Complex.I * (w : ℂ) * (a x)⁻¹) • fderiv ℝ a x = Complex.ofRealCLM.comp ξ ∧
      (∀ v : V, (w : ℂ) * fderiv ℝ a x v = Complex.I * a x * (ξ v : ℂ)) ∧
      ∀ q : S, -2 * K cI q - 2 * eR (B q) = TR q ∧
        2 * K cR q - 2 * eI (B q) = TI q := by
  classical
  intro a ξ M hM E π cR cI K eR eI
  have ha : a = fun y => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ)) :=
    integer_carrier_product_eq_exp m φ wavelength
  have hκ : (-Complex.I * (w : ℂ) * (a x)⁻¹) • fderiv ℝ a x = Complex.ofRealCLM.comp ξ := by
    rw [ha]
    exact (normalized_carrier_fderiv_and_jet_bound m φ wavelength hw hfast 0 x
      (by simpa using hφ)).1
  have ha_ne : a x ≠ 0 := by
    rw [ha]
    exact Complex.exp_ne_zero _
  have hcancel : (Complex.I * a x) * (-Complex.I * (w : ℂ) * (a x)⁻¹) = (w : ℂ) := calc
    _ = -(Complex.I * Complex.I) * (a x * (a x)⁻¹) * (w : ℂ) := by ring
    _ = _ := by simp [Complex.I_mul_I, ha_ne]
  refine ⟨hκ, ?_, ?_⟩
  · intro v
    have hv := congrArg (fun A : V →L[ℝ] ℂ => A v) hκ
    change (-Complex.I * (w : ℂ) * (a x)⁻¹) * fderiv ℝ a x v = (ξ v : ℂ) at hv
    calc
      _ = ((Complex.I * a x) * (-Complex.I * (w : ℂ) * (a x)⁻¹)) * fderiv ℝ a x v := by
        rw [hcancel]
      _ = _ := by rw [mul_assoc, hv]
  · have hR : M cR = (1 / 2 : ℝ) • π TI := by
      change E ((1 / 2 : ℝ) • E.symm (π TI)) = _
      rw [map_smul, E.apply_symm_apply]
    have hI : M cI = (-1 / 2 : ℝ) • π TR := by
      change E ((-1 / 2 : ℝ) • E.symm (π TR)) = _
      rw [map_smul, E.apply_symm_apply]
    have hzeroR : ∀ q ∈ B.ker, (-(K cI) - (1 / 2 : ℝ) • TR) q = 0 := by
      intro q hq
      have h := congrArg (fun L : StrongDual ℝ B.ker => L ⟨q, hq⟩) hI
      change K cI q = (-1 / 2 : ℝ) * TR q at h
      change -(K cI q) - (1 / 2 : ℝ) * TR q = 0
      rw [h]
      ring
    have hzeroI : ∀ q ∈ B.ker, (K cR - (1 / 2 : ℝ) • TI) q = 0 := by
      intro q hq
      have h := congrArg (fun L : StrongDual ℝ B.ker => L ⟨q, hq⟩) hR
      change K cR q = (1 / 2 : ℝ) * TI q at h
      change K cR q - (1 / 2 : ℝ) * TI q = 0
      rw [h, sub_self]
    have hnormR := metricRowCoefficient_comp H hH B hB _ hzeroR
    have hnormI := metricRowCoefficient_comp H hH B hB _ hzeroI
    intro q
    have hr := congrArg (fun L : StrongDual ℝ S => L q) hnormR
    have hi := congrArg (fun L : StrongDual ℝ S => L q) hnormI
    change eR (B q) = -(K cI q) - (1 / 2 : ℝ) * TR q at hr
    change eI (B q) = K cR q - (1 / 2 : ℝ) * TI q at hi
    constructor
    · rw [hr]
      ring
    · rw [hi]
      ring

end CriticalEmbedding.Correction.IntegerCarriers
