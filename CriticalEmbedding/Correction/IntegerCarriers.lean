import CriticalEmbedding.Correction.Phase1.PhysicalTransfer
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtension
import GlobalEmbedding.Paper.IncrementsComplexLinearizedMetric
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

open scoped ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

theorem mixed_integer_carrier_physical_metric_identity
    {ι : Type*} {S : Type*} {n p k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {Ω : Set (Eu n)} (hΩ : IsOpen Ω) (F : Eu n → Eu p)
    (hF : ContDiffOn ℝ ∞ F Ω)
    (himm : ∀ y ∈ Ω, Function.Injective (fderiv ℝ F y))
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hn : ∀ y ∈ Ω, ∀ z : Eu k, frame y (strength y z) ∈
      (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ)
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ)
    {w μ : ℝ} (hw : 0 < w) (hμ : μ ≠ 0)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (x : Eu n) (hx : x ∈ Ω) (hφ : ∀ l ∈ m.support, ContDiffAt ℝ 1 (φ l) x)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ y ∈ Ω, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ∀ y ∈ Ω, Function.Surjective (B y))
    (hshape : ∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ F) y v z)))
    (TR TI : Eu n → StrongDual ℝ S) :
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let M := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ y ∈ Ω, Function.Bijective (M y)) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (M y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    DifferentiableAt ℝ CR x → DifferentiableAt ℝ CI x →
    DifferentiableAt ℝ νR x → DifferentiableAt ℝ νI x →
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    ∀ v z : Eu n,
      let A := fderiv ℝ F x
      let Γ := (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ F) x v z))
      let L := fun C : Eu n → Eu n =>
        inner ℝ (fderiv ℝ C x v) z + inner ℝ (fderiv ℝ C x z) v - 2 * inner ℝ Γ (C x)
      let q := j.symm (symmetricSquareProduct (Eu n) v z)
      (a x)⁻¹ * ((incrementsCoordinateMetricVariation F UR x v z : ℂ) +
        Complex.I * (incrementsCoordinateMetricVariation F UI x v z : ℂ)) =
      (μ : ℂ) * (((TR x q + w * L CR : ℝ) : ℂ) +
        Complex.I * ((TI x q + w * L CI : ℝ) : ℂ)) := by
  classical
  intro a ξ M hM solve cR cI eR eI CR CI νR νI hCR hCI hνR hνI P Q UR UI v z A Γ L q
  let ψ := fun y : Eu n => ∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l
  let coeff := fun l : ι => (m l : ℝ) / wavelength l
  have hψeq : ψ = fun y : Eu n => ∑ l ∈ m.support, coeff l • φ l y := by
    funext y
    apply Finset.sum_congr rfl
    intro l _
    change (m l : ℝ) * φ l y / wavelength l = ((m l : ℝ) / wavelength l) * φ l y
    simp only [div_eq_mul_inv]
    ring
  have hψ' : HasFDerivAt ψ (∑ l ∈ m.support, coeff l • fderiv ℝ (φ l) x) x := by
    rw [hψeq]
    apply HasFDerivAt.fun_sum
    intro l hl
    exact ((hφ l hl).differentiableAt (by norm_num)).hasFDerivAt.const_smul (coeff l)
  have hξCLM : w • fderiv ℝ ψ x = ξ x := by
    rw [hψ'.fderiv]
    change w • (∑ l ∈ m.support, coeff l • fderiv ℝ (φ l) x) =
      ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_smul]
    have heq : w * coeff l = (m l : ℝ) * (w / wavelength l) := by
      simp only [coeff, div_eq_mul_inv]
      ring
    rw [heq]
  have hξ (v' : Eu n) : w * fderiv ℝ ψ x v' = ξ x v' :=
    congrArg (fun C : StrongDual ℝ (Eu n) => C v') hξCLM
  have haGE (y : Eu n) : Complex.exp ((ψ y : ℂ) * Complex.I) = a y := by
    rw [mul_comm]
    exact (congrFun (integer_carrier_product_eq_exp m φ wavelength) y).symm
  have hnegGE (y : Eu n) : Complex.exp (-(ψ y : ℂ) * Complex.I) = (a y)⁻¹ := by
    rw [neg_mul, Complex.exp_neg, haGE]

  let E := LinearEquiv.ofBijective (M x).toLinearMap (hM x hx)
  let π := fun T : StrongDual ℝ S => T.comp (B x).ker.subtypeL
  have hinv (T : Eu n → StrongDual ℝ S) : solve T x = E.symm (π (T x)) := by
    apply (hM x hx).injective
    exact ((Function.rightInverse_invFun (hM x hx).surjective) (π (T x))).trans
      (E.apply_symm_apply (π (T x))).symm
  have hcR : cR x = (1 / 2 : ℝ) • E.symm (π (TI x)) :=
    congrArg (fun t : StrongDual ℝ (Eu n) => (1 / 2 : ℝ) • t) (hinv TI)
  have hcI : cI x = (-1 / 2 : ℝ) • E.symm (π (TR x)) :=
    congrArg (fun t : StrongDual ℝ (Eu n) => (-1 / 2 : ℝ) • t) (hinv TR)
  have hprincipal := (frozen_mixed_integer_carrier_principal_solve
    m φ wavelength hw hfast x hφ j (H x) (hH x hx) (B x) (hB x hx) (TR x) (TI x)
    (hM x hx)).2.2 q
  let Kc := mixedStressCovector j (ξ x)
  change
    -2 * Kc ((-1 / 2 : ℝ) • E.symm (π (TR x))) q -
      2 * metricRowCoefficient (H x) (B x)
        (-(Kc ((-1 / 2 : ℝ) • E.symm (π (TR x)))) - (1 / 2 : ℝ) • TR x)
        (B x q) = TR x q ∧
    2 * Kc ((1 / 2 : ℝ) • E.symm (π (TI x))) q -
      2 * metricRowCoefficient (H x) (B x)
        (Kc ((1 / 2 : ℝ) • E.symm (π (TI x))) - (1 / 2 : ℝ) • TI x)
        (B x q) = TI x q at hprincipal
  rw [← hcR, ← hcI] at hprincipal
  change -2 * Kc (cI x) q - 2 * eR x (B x q) = TR x q ∧
    2 * Kc (cR x) q - 2 * eI x (B x q) = TI x q at hprincipal
  have hhalf (c : StrongDual ℝ (Eu n)) :
      2 * Kc c q = ξ x v * c z + ξ x z * c v := by
    change 2 * mixedStressCovector j (ξ x) c q = _
    rw [mixedStressCovector_apply,
      show j q = symmetricSquareProduct (Eu n) v z from j.apply_symm_apply _,
      contractionKernelCovectorEval_apply, contractionKernelQuotientMap_product]
    change 2 * (ξ x) ((1 / 2 : ℝ) • (c v • z + c z • v)) = _
    simp only [map_smul, map_add, smul_eq_mul]
    ring
  have hTR : TR x q =
      -(ξ x v * cI x z + ξ x z * cI x v) - 2 * eR x (B x q) := by
    linarith only [hprincipal.1, hhalf (cI x)]
  have hTI : TI x q =
      ξ x v * cR x z + ξ x z * cR x v - 2 * eI x (B x q) := by
    linarith only [hprincipal.2, hhalf (cR x)]

  let K := (frame x).comp (strength x)
  let II := (LinearMap.range A.toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ F) x v z)
  have hBq : B x q = μ⁻¹ • K.adjoint II := hshape x hx v z
  have hrow (e : StrongDual ℝ (Eu k)) :
      inner ℝ II (K ((InnerProductSpace.toDual ℝ (Eu k)).symm e)) = μ * e (B x q) := by
    calc
      _ = inner ℝ (K.adjoint II) ((InnerProductSpace.toDual ℝ (Eu k)).symm e) :=
        (K.adjoint_inner_left _ II).symm
      _ = e (K.adjoint II) := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
      _ = μ * e (B x q) := by
        rw [hBq, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  have hnR : inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (fderiv ℝ F) x v z)) (νR x) = μ * eR x (B x q) := hrow (eR x)
  have hnI : inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (fderiv ℝ F) x v z)) (νI x) = μ * eI x (B x q) := hrow (eI x)
  have hr (d : Eu n) : inner ℝ (CR x) d = cR x d := InnerProductSpace.toDual_symm_apply
  have hi (d : Eu n) : inner ℝ (CI x) d = cI x d := InnerProductSpace.toDual_symm_apply
  have hge := increments_complex_linearized_metric Ω hΩ F hF himm
    (fun y => (μ * w) • CR y) (fun y => (μ * w) • CI y) νR νI
    (fun y hy => hn y hy _) (fun y hy => hn y hy _) ψ 1 x hx
    (hCR.const_smul _) (hCI.const_smul _) hνR hνI hψ'.differentiableAt v z
  dsimp only at hge
  simp only [Complex.ofReal_one, div_one, hnegGE, haGE] at hge
  calc
    _ = _ := hge
    _ = _ := by
      simp only [L, Γ, A, hTR, hTI, ← hξ v, ← hξ z,
        fderiv_fun_const_smul hCR, fderiv_fun_const_smul hCI, ContinuousLinearMap.smul_apply,
        real_inner_smul_left, real_inner_smul_right, hnR, hnI, hr, hi]
      apply Complex.ext
      all_goals
        simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im]
        ring

open Filter
open scoped Topology

/-- Regularity of the actual frozen coefficients and reconstructed normal fields follows
from inversion on the fixed product of covector spaces over the good neighborhood. -/
theorem mixed_integer_carrier_coefficients_contDiffAt
    {ι : Type*} {S : Type*} {n p k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (g : ℕ) (x : Eu n) (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ)
    (wavelength : ι → ℝ) (w : ℝ)
    (hφ : ∀ l ∈ m.support, ContDiffAt ℝ (g + 1 : ℕ) (φ l) x)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ᶠ y in 𝓝 x, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffAt ℝ g B x)
    (hs : ∀ᶠ y in 𝓝 x, Function.Surjective (B y))
    (TR TI : Eu n → StrongDual ℝ S)
    (hTR : ContDiffAt ℝ g TR x) (hTI : ContDiffAt ℝ g TI x)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffAt ℝ g frame x) (hstrength : ContDiffAt ℝ g strength x) :
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let M := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ᶠ y in 𝓝 x, Function.Bijective (M y)) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (M y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    ContDiffAt ℝ g CR x ∧ ContDiffAt ℝ g CI x ∧
      ContDiffAt ℝ g νR x ∧ ContDiffAt ℝ g νI x := by
  classical
  intro ξ M hM solve cR cI eR eI CR CI νR νI
  let K := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
  let A := fun y : Eu n =>
    (K y).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
      (metricRowTranspose (B y)).comp
        (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
  have hξ : ContDiffAt ℝ g ξ x := by
    apply ContDiffAt.sum
    intro l hl
    exact ContDiffAt.const_smul _ ((hφ l hl).fderiv_right (by simp))
  have hKop : ContDiff ℝ g (fun t : StrongDual ℝ (Eu n) =>
      coordinatePencilOperator j t (ContinuousLinearMap.id ℝ S)) := by
    apply contDiff_clm_apply_iff.mpr
    intro b
    apply contDiff_clm_apply_iff.mpr
    intro q
    change ContDiff ℝ g (fun t : StrongDual ℝ (Eu n) =>
      t (contractionKernelCovectorEval (j q) b))
    exact (ContinuousLinearMap.apply ℝ ℝ (contractionKernelCovectorEval (j q) b)).contDiff
  have hK : ContDiffAt ℝ g K x := hKop.contDiffAt.comp x hξ
  have htranspose : ContDiff ℝ g (fun b : S →L[ℝ] Eu k => metricRowTranspose b) := by
    apply contDiff_clm_apply_iff.mpr
    intro e
    exact (contDiff_const (c := e)).clm_comp contDiff_id
  have hBt : ContDiffAt ℝ g (fun y => metricRowTranspose (B y)) x :=
    htranspose.contDiffAt.comp x hB
  have hA : ContDiffAt ℝ g A x :=
    (hK.clm_comp contDiffAt_const).sub (hBt.clm_comp contDiffAt_const)

  have pointSolve (y : Eu n) (hHy : ∀ t : S, t ≠ 0 → 0 < H y t t)
      (hsy : Function.Surjective (B y)) (b : StrongDual ℝ (Eu n)) (t : StrongDual ℝ S)
      (hb : M y b = t.comp (B y).ker.subtypeL) :
      A y (b, metricRowCoefficient (H y) (B y) (K y b - t)) = t := by
    have hzero : ∀ q ∈ (B y).ker, (K y b - t) q = 0 := by
      intro q hq
      exact sub_eq_zero.mpr (congrArg (fun l : StrongDual ℝ (B y).ker => l ⟨q, hq⟩) hb)
    have he := metricRowCoefficient_comp (H y) hHy (B y) hsy (K y b - t) hzero
    change K y b - (metricRowCoefficient (H y) (B y) (K y b - t)).comp (B y) = t
    rw [he]
    abel
  have invertible (y : Eu n) (hHy : ∀ t : S, t ≠ 0 → 0 < H y t t)
      (hsy : Function.Surjective (B y)) (hMy : Function.Bijective (M y)) :
      (A y).IsInvertible := by
    have hbij : Function.Bijective (A y) := by
      constructor
      · intro p q he
        have heval (s : S) : K y p.1 s - p.2 (B y s) = K y q.1 s - q.2 (B y s) :=
          congrArg (fun l : StrongDual ℝ S => l s) he
        have hb : p.1 = q.1 := by
          apply hMy.injective
          ext s
          change K y p.1 (s : S) = K y q.1 (s : S)
          have hz : B y (s : S) = 0 := s.property
          simpa only [hz, map_zero, sub_zero] using heval (s : S)
        apply Prod.ext hb
        ext z
        obtain ⟨s, rfl⟩ := hsy z
        have h := heval s
        rw [hb] at h
        linarith only [h]
      · intro t
        obtain ⟨b, hb⟩ := hMy.surjective (t.comp (B y).ker.subtypeL)
        exact ⟨(b, metricRowCoefficient (H y) (B y) (K y b - t)), pointSolve y hHy hsy b t hb⟩
    exact ⟨(LinearEquiv.ofBijective (A y).toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

  have hInv : ContDiffAt ℝ g (fun y => (A y).inverse) x :=
    (invertible x hH.self_of_nhds hs.self_of_nhds hM.self_of_nhds).contDiffAt_map_inverse.comp x hA
  have hactual : ∀ᶠ y in 𝓝 x,
      (-(cI y), eR y) = (A y).inverse ((1 / 2 : ℝ) • TR y) ∧
      (cR y, eI y) = (A y).inverse ((1 / 2 : ℝ) • TI y) := by
    filter_upwards [hH, hs, hM] with y hHy hsy hMy
    have hAy := invertible y hHy hsy hMy
    have hcR : M y (cR y) = (1 / 2 : ℝ) • (TI y).comp (B y).ker.subtypeL := by
      change M y ((1 / 2 : ℝ) • Function.invFun (M y) _) = _
      rw [map_smul, Function.rightInverse_invFun hMy.surjective]
    have hcI : M y (cI y) = (-1 / 2 : ℝ) • (TR y).comp (B y).ker.subtypeL := by
      change M y ((-1 / 2 : ℝ) • Function.invFun (M y) _) = _
      rw [map_smul, Function.rightInverse_invFun hMy.surjective]
    have hrker : M y (-(cI y)) = ((1 / 2 : ℝ) • TR y).comp (B y).ker.subtypeL := by
      rw [map_neg, hcI]
      ext q
      change -((-1 / 2 : ℝ) * TR y (q : S)) = (1 / 2 : ℝ) * TR y (q : S)
      ring
    have hr : A y (-(cI y), eR y) = (1 / 2 : ℝ) • TR y := by
      simpa only [map_neg] using pointSolve y hHy hsy (-(cI y)) ((1 / 2 : ℝ) • TR y) hrker
    have hi : A y (cR y, eI y) = (1 / 2 : ℝ) • TI y :=
      pointSolve y hHy hsy (cR y) ((1 / 2 : ℝ) • TI y) hcR
    exact ⟨(hAy.inverse_apply_eq.mpr hr.symm).symm, (hAy.inverse_apply_eq.mpr hi.symm).symm⟩

  have hpairR : ContDiffAt ℝ g (fun y => (-(cI y), eR y)) x :=
    (hInv.clm_apply (hTR.const_smul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (hactual.mono fun _ hy => hy.1)
  have hpairI : ContDiffAt ℝ g (fun y => (cR y, eI y)) x :=
    (hInv.clm_apply (hTI.const_smul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (hactual.mono fun _ hy => hy.2)
  have hcIreg : ContDiffAt ℝ g cI x := by
    simpa only [neg_neg] using hpairR.fst.neg
  let tangent := (InnerProductSpace.toDual ℝ (Eu n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let normal := (InnerProductSpace.toDual ℝ (Eu k)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨tangent.contDiff.contDiffAt.comp x hpairI.fst,
    tangent.contDiff.contDiffAt.comp x hcIreg, ?_, ?_⟩
  · exact hframe.clm_apply (hstrength.clm_apply (normal.contDiff.contDiffAt.comp x hpairR.snd))
  · exact hframe.clm_apply (hstrength.clm_apply (normal.contDiff.contDiffAt.comp x hpairI.snd))

open Manifold

/-- The same real and imaginary packet positions extend smoothly by zero from their
invertibility guard when the forcing has compact support inside it. -/
theorem mixed_integer_carrier_packet_contDiff_hasCompactSupport
    {ι : Type*} {S : Type*} {n p k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {Ω K : Set (Eu n)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (F : Eu n → Eu p) (hF : ContDiffOn ℝ ∞ F Ω)
    (himm : ∀ y ∈ Ω, Function.Injective (fderiv ℝ F y))
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w μ : ℝ)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ y ∈ Ω, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B Ω)
    (hs : ∀ y ∈ Ω, Function.Surjective (B y))
    (TR TI : Eu n → StrongDual ℝ S)
    (hTR : ContDiffOn ℝ ∞ TR Ω) (hTI : ContDiffOn ℝ ∞ TI Ω)
    (hzero : ∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame Ω) (hstrength : ContDiffOn ℝ ∞ strength Ω) :
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let M := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ y ∈ Ω, Function.Bijective (M y)) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (M y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    ContDiff ℝ ∞ ZR ∧ ContDiff ℝ ∞ ZI ∧
      tsupport ZR ⊆ K ∧ tsupport ZI ⊆ K ∧
      HasCompactSupport ZR ∧ HasCompactSupport ZI ∧
      ∀ x ∈ Ω, ZR =ᶠ[𝓝 x] UR ∧ ZI =ᶠ[𝓝 x] UI := by
  classical
  intro a ξ M hM solve cR cI eR eI CR CI νR νI P Q UR UI ZR ZI
  have hreal : UR = fun y => (a y).re • P y - (a y).im • Q y := by
    funext y
    ext i
    change (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re =
      (a y).re * P y i - (a y).im * Q y i
    simp [Complex.mul_re, Complex.mul_im]
  have himag : UI = fun y => (a y).re • Q y + (a y).im • P y := by
    funext y
    ext i
    change (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im =
      (a y).re * Q y i + (a y).im * P y i
    simp [Complex.mul_re, Complex.mul_im]
  let ψ := fun y : Eu n => ∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l
  have haexp : a = fun y => Complex.exp (Complex.I * (ψ y : ℂ)) :=
    integer_carrier_product_eq_exp m φ wavelength
  have hDf : ContMDiffOn 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu n →L[ℝ] Eu p) ∞ (fderiv ℝ F) Ω := by
    intro y hy
    exact (((hF y hy).contDiffAt (hΩ.mem_nhds hy)).fderiv_right
      (m := ∞) (by simp)).contMDiffAt.contMDiffWithinAt
  have hJ := (freeGramRightInverse_contMDiffOn (fderiv ℝ F) hDf himm).contDiffOn
  have rawAt (x : Eu n) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ UR x ∧ ContDiffAt ℝ ∞ UI x := by
    have hΩx := hΩ.mem_nhds hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩx
    have hψ : ContDiffAt ℝ ∞ ψ x := by
      apply ContDiffAt.sum
      intro l hl
      exact ((contDiffAt_const (c := (m l : ℝ))).mul
        ((hφ l hl x hx).contDiffAt hΩx)).div_const (wavelength l)
    have ha : ContDiffAt ℝ ∞ a x := by
      rw [haexp]
      exact ((contDiffAt_const (c := Complex.I)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x hψ)).cexp
    have hsmooth (g : ℕ) :
        ContDiffAt ℝ g CR x ∧ ContDiffAt ℝ g CI x ∧
          ContDiffAt ℝ g νR x ∧ ContDiffAt ℝ g νI x :=
      mixed_integer_carrier_coefficients_contDiffAt g x m φ wavelength w
        (fun l hl => contDiffAt_infty.mp ((hφ l hl x hx).contDiffAt hΩx) (g + 1))
        j H (hmem.mono fun y hy => hH y hy) B
        (contDiffAt_infty.mp ((hB x hx).contDiffAt hΩx) g)
        (hmem.mono fun y hy => hs y hy) TR TI
        (contDiffAt_infty.mp ((hTR x hx).contDiffAt hΩx) g)
        (contDiffAt_infty.mp ((hTI x hx).contDiffAt hΩx) g)
        frame strength (contDiffAt_infty.mp ((hframe x hx).contDiffAt hΩx) g)
        (contDiffAt_infty.mp ((hstrength x hx).contDiffAt hΩx) g)
        (hmem.mono fun y hy => hM y hy)
    have hcR : ContDiffAt ℝ ∞ CR x := contDiffAt_infty.mpr fun g => (hsmooth g).1
    have hcI : ContDiffAt ℝ ∞ CI x := contDiffAt_infty.mpr fun g => (hsmooth g).2.1
    have hnR : ContDiffAt ℝ ∞ νR x := contDiffAt_infty.mpr fun g => (hsmooth g).2.2.1
    have hnI : ContDiffAt ℝ ∞ νI x := contDiffAt_infty.mpr fun g => (hsmooth g).2.2.2
    have hJx := (hJ x hx).contDiffAt hΩx
    have hP : ContDiffAt ℝ ∞ P x := (hJx.clm_apply (hcR.const_smul (μ * w))).add hnR
    have hQ : ContDiffAt ℝ ∞ Q x := (hJx.clm_apply (hcI.const_smul (μ * w))).add hnI
    have har := Complex.reCLM.contDiff.contDiffAt.comp x ha
    have hai := Complex.imCLM.contDiff.contDiffAt.comp x ha
    rw [hreal, himag]
    exact ⟨(har.smul hP).sub (hai.smul hQ), (har.smul hQ).add (hai.smul hP)⟩

  have rawZero (y : Eu n) (hy : y ∈ Ω) (hyK : y ∉ K) : UR y = 0 ∧ UI y = 0 := by
    obtain ⟨hRy, hIy⟩ := hzero y hy hyK
    have hzInv : Function.invFun (M y) 0 = 0 := by
      simpa only [map_zero] using
        (Function.leftInverse_invFun (hM y hy).injective (0 : StrongDual ℝ (Eu n)))
    have hsolve (T : Eu n → StrongDual ℝ S) (hTy : T y = 0) : solve T y = 0 := by
      change Function.invFun (M y) ((T y).comp (B y).ker.subtypeL) = 0
      rw [hTy, ContinuousLinearMap.zero_comp]
      exact hzInv
    have hcR : cR y = 0 := by simp only [cR, hsolve TI hIy, smul_zero]
    have hcI : cI y = 0 := by simp only [cI, hsolve TR hRy, smul_zero]
    have hmixed : mixedStressCovector j (ξ y) 0 = 0 := by
      ext q
      change (ξ y) (contractionKernelCovectorEval (j q) 0) = 0
      simp only [map_zero]
    have hrow : metricRowCoefficient (H y) (B y) (0 : StrongDual ℝ S) = 0 :=
      ContinuousLinearMap.zero_comp _
    have heR : eR y = 0 := by
      simp only [eR, hcI, hmixed, hRy, neg_zero, smul_zero, sub_zero, hrow]
    have heI : eI y = 0 := by
      simp only [eI, hcR, hmixed, hIy, smul_zero, sub_zero, hrow]
    have hP : P y = 0 := by simp only [P, CR, νR, hcR, heR, map_zero, smul_zero, add_zero]
    have hQ : Q y = 0 := by simp only [Q, CI, νI, hcI, heI, map_zero, smul_zero, add_zero]
    rw [hreal, himag]
    simp only [hP, hQ, smul_zero, sub_zero, add_zero, and_self]
  have extend (U : Eu n → Eu p) (hU : ∀ x ∈ Ω, ContDiffAt ℝ ∞ U x)
      (hz : ∀ y ∈ Ω, y ∉ K → U y = 0) :
      ContDiff ℝ ∞ (Ω.indicator U) ∧ tsupport (Ω.indicator U) ⊆ K ∧
        HasCompactSupport (Ω.indicator U) ∧ ∀ x ∈ Ω, Ω.indicator U =ᶠ[𝓝 x] U := by
    have hout (y : Eu n) (hy : y ∉ K) : Ω.indicator U y = 0 := by
      by_cases h : y ∈ Ω
      · exact (Set.indicator_of_mem h U).trans (hz y h hy)
      · exact Set.indicator_of_notMem h U
    have hsupport : Function.support (Ω.indicator U) ⊆ K := by
      intro y hy
      by_contra h
      exact (show Ω.indicator U y ≠ 0 from hy) (hout y h)
    have hgerm (x : Eu n) (hx : x ∈ Ω) : Ω.indicator U =ᶠ[𝓝 x] U := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy U
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, closure_minimal hsupport hK.isClosed,
      HasCompactSupport.of_support_subset_isCompact hK hsupport, hgerm⟩
    intro x
    by_cases hx : x ∈ Ω
    · exact (hU x hx).congr_of_eventuallyEq (hgerm x hx)
    · apply (show ContDiffAt ℝ ∞ (fun _ : Eu n => (0 : Eu p)) x from contDiffAt_const).congr_of_eventuallyEq
      have hxK : x ∉ K := fun h => hx (hKΩ h)
      filter_upwards [hK.isClosed.compl_mem_nhds hxK] with y hy
      exact hout y hy
  have hR := extend UR (fun x hx => (rawAt x hx).1) (fun y hy h => (rawZero y hy h).1)
  have hI := extend UI (fun x hx => (rawAt x hx).2) (fun y hy h => (rawZero y hy h).2)
  exact ⟨hR.1, hI.1, hR.2.1, hI.2.1, hR.2.2.1, hI.2.2.1,
    fun x hx => ⟨hR.2.2.2 x hx, hI.2.2.2 x hx⟩⟩

/-- Places the actual mixed packet on the manifold of the same comparison map.
The two global increments preserve their original material germs throughout the guard. -/
theorem mixed_integer_carrier_global_packet
    {ι : Type*} {S : Type*} {X : Type*} {n p k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X]
    [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (G : X → Eu p) (hG : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G)
    (d : OpenPartialHomeomorph X (Eu n))
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ X)
    {Ω K : Set (Eu n)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hΩd : Ω ⊆ d.target)
    (himm : ∀ y ∈ Ω, Function.Injective (fderiv ℝ (G ∘ (d.symm : Eu n → X)) y))
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w μ : ℝ)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ y ∈ Ω, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B Ω)
    (hs : ∀ y ∈ Ω, Function.Surjective (B y))
    (TR TI : Eu n → StrongDual ℝ S)
    (hTR : ContDiffOn ℝ ∞ TR Ω) (hTI : ContDiffOn ℝ ∞ TI Ω)
    (hzero : ∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame Ω) (hstrength : ContDiffOn ℝ ∞ strength Ω) :
    let F : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let M := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ y ∈ Ω, Function.Bijective (M y)) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (M y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      ∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI := by
  classical
  intro F a ξ M hM solve cR cI eR eI CR CI νR νI P Q UR UI ZR ZI WR WI
  have hF : ContDiffOn ℝ ∞ F Ω :=
    ((hG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)).contDiffOn).mono hΩd
  obtain ⟨hZR, hZI, hsR, hsI, _, _, hraw⟩ :=
    mixed_integer_carrier_packet_contDiff_hasCompactSupport hΩ hK hKΩ F hF himm
      m φ wavelength w μ hφ j H hH B hB hs TR TI hTR hTI hzero frame strength hframe hstrength hM
  have hKt : K ⊆ d.target := hKΩ.trans hΩd
  have hImage : IsCompact (d.symm '' K) :=
    hK.image_of_continuousOn (d.continuousOn_symm.mono hKt)
  have hbuffer : closure (d.symm '' K) ⊆ d.source := by
    rw [hImage.isClosed.closure_eq]
    rintro _ ⟨y, hy, rfl⟩
    exact d.map_target (hKt hy)
  obtain ⟨hWR, hsWR, _, hgR⟩ :=
    CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
      d hd ZR hZR.contDiffOn hsR hbuffer
  obtain ⟨hWI, hsWI, _, hgI⟩ :=
    CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
      d hd ZI hZI.contDiffOn hsI hbuffer
  have hR : tsupport WR ⊆ d.symm '' K := by
    simpa only [hImage.isClosed.closure_eq] using hsWR
  have hI : tsupport WI ⊆ d.symm '' K := by
    simpa only [hImage.isClosed.closure_eq] using hsWI
  refine ⟨hWR, hWI, hR, hI, hImage.of_isClosed_subset (isClosed_tsupport WR) hR,
    hImage.of_isClosed_subset (isClosed_tsupport WI) hI, ?_⟩
  intro y hy
  exact ⟨(hgR y (hΩd hy)).symm.trans (hraw y hy).1,
    (hgI y (hΩd hy)).symm.trans (hraw y hy).2⟩

/-- In the true tangent slots of the same global comparison map, the two induced
metric curves of the placed packet have the frozen forcing and covariant envelope derivative. -/
theorem mixed_integer_carrier_global_metric_identity
    {ι : Type*} {S : Type*} {X : Type*} {n p k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X]
    [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (G : X → Eu p) (hG : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G)
    (d : OpenPartialHomeomorph X (Eu n))
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ X)
    {Ω K : Set (Eu n)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hΩd : Ω ⊆ d.target)
    (himm : ∀ y ∈ Ω, Function.Injective (fderiv ℝ (G ∘ (d.symm : Eu n → X)) y))
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ)
    {w μ : ℝ} (hw : 0 < w) (hμ : μ ≠ 0)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ y ∈ Ω, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B Ω)
    (hs : ∀ y ∈ Ω, Function.Surjective (B y))
    (TR TI : Eu n → StrongDual ℝ S)
    (hTR : ContDiffOn ℝ ∞ TR Ω) (hTI : ContDiffOn ℝ ∞ TI Ω)
    (hzero : ∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame Ω) (hstrength : ContDiffOn ℝ ∞ strength Ω) :
    let F : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    (∀ y ∈ Ω, ∀ b : Eu k, frame y (strength y b) ∈
      (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ F) y v z))) →
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let M := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ y ∈ Ω, Function.Bijective (M y)) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (M y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      ∀ x ∈ Ω, ∀ v z : Eu n,
        let push := fun u : Eu n => mfderiv 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu n) (d.symm : Eu n → X) x
          ((tangentSpaceCastModel 𝓘(ℝ, Eu n) x).symm u)
        let γ := fun (W : X → Eu p) (t : ℝ) =>
          inducedMetric (I := 𝓘(ℝ, Eu n)) (fun y => G y + t • W y) (d.symm x) (push v) (push z)
        let A := fderiv ℝ F x
        let Γ := (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ F) x v z))
        let L := fun C : Eu n → Eu n =>
          inner ℝ (fderiv ℝ C x v) z + inner ℝ (fderiv ℝ C x z) v - 2 * inner ℝ Γ (C x)
        let q := j.symm (symmetricSquareProduct (Eu n) v z)
        DifferentiableAt ℝ (γ WR) 0 ∧ DifferentiableAt ℝ (γ WI) 0 ∧
          (a x)⁻¹ * ((deriv (γ WR) 0 : ℂ) + Complex.I * (deriv (γ WI) 0 : ℂ)) =
            (μ : ℂ) * (((TR x q + w * L CR : ℝ) : ℂ) +
              Complex.I * ((TI x q + w * L CI : ℝ) : ℂ)) := by
  classical
  intro F hn hshape a ξ M hM solve cR cI eR eI CR CI νR νI P Q UR UI ZR ZI WR WI
  obtain ⟨hWR, hWI, hsR, hsI, hcR, hcI, hgerm⟩ := mixed_integer_carrier_global_packet
    G hG d hd hΩ hK hKΩ hΩd himm m φ wavelength w μ hφ j H hH B hB hs
    TR TI hTR hTI hzero frame strength hframe hstrength hM
  refine ⟨hWR, hWI, hsR, hsI, hcR, hcI, ?_⟩
  intro x hx v z push γ A Γ L q
  have hxΩ := hΩ.mem_nhds hx
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ω := hxΩ
  have hF : ContDiffOn ℝ ∞ F Ω :=
    ((hG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)).contDiffOn).mono hΩd
  obtain ⟨hCR, hCI, hνR, hνI⟩ :=
    mixed_integer_carrier_coefficients_contDiffAt 1 x m φ wavelength w
      (fun l hl => contDiffAt_infty.mp ((hφ l hl x hx).contDiffAt hxΩ) 2)
      j H (hmem.mono fun y hy => hH y hy) B
      (contDiffAt_infty.mp ((hB x hx).contDiffAt hxΩ) 1)
      (hmem.mono fun y hy => hs y hy) TR TI
      (contDiffAt_infty.mp ((hTR x hx).contDiffAt hxΩ) 1)
      (contDiffAt_infty.mp ((hTI x hx).contDiffAt hxΩ) 1)
      frame strength (contDiffAt_infty.mp ((hframe x hx).contDiffAt hxΩ) 1)
      (contDiffAt_infty.mp ((hstrength x hx).contDiffAt hxΩ) 1)
      (hmem.mono fun y hy => hM y hy)
  have hmetric := mixed_integer_carrier_physical_metric_identity hΩ F hF himm frame strength hn
    m φ wavelength hw hμ hfast x hx
    (fun l hl => contDiffAt_infty.mp ((hφ l hl x hx).contDiffAt hxΩ) 1)
    j H hH B hs hshape TR TI hM hCR.differentiableAt_one hCI.differentiableAt_one
    hνR.differentiableAt_one hνI.differentiableAt_one v z
  have hchart := contMDiffAt_symm_of_mem_maximalAtlas hd (hΩd hx)
  let vx := (tangentSpaceCastModel 𝓘(ℝ, Eu n) x).symm v
  let zx := (tangentSpaceCastModel 𝓘(ℝ, Eu n) x).symm z
  have transfer (W : X → Eu p) (hW : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ W)
      (U : Eu n → Eu p) (he : W ∘ (d.symm : Eu n → X) =ᶠ[𝓝 x] U) :
      DifferentiableAt ℝ (γ W) 0 ∧ deriv (γ W) 0 = incrementsCoordinateMetricVariation F U x v z := by
    let localMetric := fun t : ℝ => inducedMetric (I := 𝓘(ℝ, Eu n))
      (fun y => F y + t • U y) x vx zx
    have hloc : ContDiffAt ℝ ∞ (W ∘ (d.symm : Eu n → X)) x :=
      (((hW.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)).contDiffOn
        x (hΩd hx)).contDiffAt (d.open_target.mem_nhds (hΩd hx)))
    have hU : DifferentiableAt ℝ U x :=
      (hloc.congr_of_eventuallyEq he.symm).differentiableAt (by simp)
    have hfun : localMetric = γ W := by
      funext t
      let Gt := fun y : X => G y + t • W y
      have hGt : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ Gt :=
        hG.add (GlobalEmbedding.Offline.contMDiff_const_rescale W hW t)
      have hmaps : (fun y => F y + t • U y) =ᶠ[𝓝 x] Gt ∘ (d.symm : Eu n → X) := by
        filter_upwards [he] with y hy
        exact congrArg (fun u : Eu p => F y + t • u) hy.symm
      calc
        localMetric t = inducedMetric (I := 𝓘(ℝ, Eu n))
            (Gt ∘ (d.symm : Eu n → X)) x vx zx := by
          dsimp only [localMetric]
          simp only [inducedMetric_apply, mfderiv_eq_fderiv]
          change inner ℝ (fderiv ℝ (fun y => F y + t • U y) x v)
            (fderiv ℝ (fun y => F y + t • U y) x z) =
            inner ℝ (fderiv ℝ (Gt ∘ (d.symm : Eu n → X)) x v)
              (fderiv ℝ (Gt ∘ (d.symm : Eu n → X)) x z)
          rw [hmaps.fderiv_eq]
        _ = γ W t := by
          simpa only [one_pow, inv_one, one_smul, sub_zero, one_mul] using
            (CriticalEmbedding.Correction.Phase1.centered_source_pullback_metric_apply Gt
              (d.symm : Eu n → X) 0 1 x ((hGt (d.symm x)).mdifferentiableAt (by simp))
              (hchart.mdifferentiableAt (by simp)) vx zx)
    have hdlocal : DifferentiableAt ℝ localMetric 0 :=
      (increments_inducedMetric_hasDerivAt F U x v z
        (((hF x hx).contDiffAt hxΩ).differentiableAt (by simp)) hU).differentiableAt
    exact ⟨hfun ▸ hdlocal, congrArg (fun f : ℝ → ℝ => deriv f 0) hfun.symm⟩
  obtain ⟨hR, hdR⟩ := transfer WR hWR UR (hgerm x hx).1
  obtain ⟨hI, hdI⟩ := transfer WI hWI UI (hgerm x hx).2
  refine ⟨hR, hI, ?_⟩
  rw [hdR, hdI]
  exact hmetric

/-- Nominal determinant reserve on the closed interaction ball pays for the actual
mixed solve of the global packet, including both parameter derivatives of its metric. -/
theorem mixed_integer_carrier_guarded_global_metric_identity
    {ι : Type*} {J : Type*} {T : Type*} {S : Type*} {X : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X]
    [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (G : X → Eu p) (hG : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G)
    (d : OpenPartialHomeomorph X (Eu n))
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ X)
    (o : Eu n) (r : ℝ) (hr : 0 ≤ r) {K : Set (Eu n)} (hK : IsCompact K) (hKΩ : K ⊆ Metric.ball o r)
    (hΩd : Metric.ball o r ⊆ d.target)
    (himm : ∀ y ∈ Metric.ball o r, Function.Injective (fderiv ℝ (G ∘ (d.symm : Eu n → X)) y))
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ)
    {w μ : ℝ} (hw : 0 < w) (hμ : μ ≠ 0)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (H₂ : ℝ) (hH₂ : 0 ≤ H₂) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ₂ : ∀ z ∈ Metric.closedBall o r, ∀ l ∈ m.support, ContDiffAt ℝ 2 (φ l) z)
    (hjet : ∀ z ∈ Metric.closedBall o r, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H₂)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) (Metric.ball o r))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ y ∈ Metric.ball o r, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B (Metric.ball o r))
    {i₀ : Eu n} (c : KernelAtlasChart B T i₀) (hchart : Metric.closedBall o r ⊆ c.domain)
    (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ T)
    (ξ₀ : StrongDual ℝ (Eu n)) (Lip : ℝ≥0) (e₀ eF g : ℝ) (hg : 0 < g)
    (hs : ∀ y ∈ Metric.ball o r, Function.Surjective (B y))
    (TR TI : Eu n → StrongDual ℝ S)
    (hTR : ContDiffOn ℝ ∞ TR (Metric.ball o r)) (hTI : ContDiffOn ℝ ∞ TI (Metric.ball o r))
    (hzero : ∀ y ∈ Metric.ball o r, y ∉ K → TR y = 0 ∧ TI y = 0)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame (Metric.ball o r)) (hstrength : ContDiffOn ℝ ∞ strength (Metric.ball o r)) :
    let F : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    (∀ y ∈ Metric.ball o r, ∀ b : Eu k, frame y (strength y b) ∈
      (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) →
    (∀ y ∈ Metric.ball o r, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ F) y v z))) →
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let κ := fun z : Eu n => (-Complex.I * (w : ℂ) * (a z)⁻¹) • fderiv ℝ a z
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (z : Eu n) (q : Eu n →L[ℝ] ℂ) : Matrix J J ℝ := fun s k =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion z) (β k) (u s)
    dist (κ o) q₀ ≤ e₀ →
    (∀ z ∈ Metric.closedBall o r, |(mat z q₀).det - (mat o q₀).det| ≤ eF) →
    (∀ z ∈ Metric.closedBall o r, LipschitzOnWith Lip (fun q => (mat z q).det)
      (Metric.closedBall q₀ (e₀ + 4 * H₂ * r))) →
    g + eF + (Lip : ℝ) * (e₀ + 4 * H₂ * r) ≤ |(mat o q₀).det| →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let M := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (M y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := (Metric.ball o r).indicator UR
    let ZI := (Metric.ball o r).indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      ∀ x ∈ Metric.ball o r, ∀ v z : Eu n,
        let push := fun u : Eu n => mfderiv 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu n) (d.symm : Eu n → X) x
          ((tangentSpaceCastModel 𝓘(ℝ, Eu n) x).symm u)
        let γ := fun (W : X → Eu p) (t : ℝ) =>
          inducedMetric (I := 𝓘(ℝ, Eu n)) (fun y => G y + t • W y) (d.symm x) (push v) (push z)
        let A := fderiv ℝ F x
        let Γ := (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ F) x v z))
        let L := fun C : Eu n → Eu n =>
          inner ℝ (fderiv ℝ C x v) z + inner ℝ (fderiv ℝ C x z) v - 2 * inner ℝ Γ (C x)
        let q := j.symm (symmetricSquareProduct (Eu n) v z)
        DifferentiableAt ℝ (γ WR) 0 ∧ DifferentiableAt ℝ (γ WI) 0 ∧
          (a x)⁻¹ * ((deriv (γ WR) 0 : ℂ) + Complex.I * (deriv (γ WI) 0 : ℂ)) =
            (μ : ℂ) * (((TR x q + w * L CR : ℝ) : ℂ) +
              Complex.I * ((TI x q + w * L CI : ℝ) : ℂ)) := by
  classical
  intro F hn hshape a κ q₀ mat hcenter hmove hangle hreserve ξ M
  let aE := fun z : Eu n => Complex.exp (Complex.I *
    ((∑ l ∈ m.support, (m l : ℝ) * φ l z / wavelength l : ℝ) : ℂ))
  let κE := fun z : Eu n => (-Complex.I * (w : ℂ) * (aE z)⁻¹) • fderiv ℝ aE z
  have ha : a = aE := integer_carrier_product_eq_exp m φ wavelength
  have hκ (z : Eu n) : κ z = κE z :=
    congrArg (fun b : Eu n → ℂ => (-Complex.I * (w : ℂ) * (b z)⁻¹) • fderiv ℝ b z) ha
  have hcenterE : dist (κE o) q₀ ≤ e₀ := (hκ o) ▸ hcenter
  have hgap := mixed_carrier_pencil_gap_and_inverse_on_closedBall c j β u o r hr hchart
    m φ wavelength hw hH₂ hfast hm hφ₂ hjet ξ₀ Lip e₀ eF g hg
    hcenterE hmove hangle hreserve
  have hgood : ∀ z ∈ Metric.ball o r, Function.Bijective (M z) := by
    intro z hz
    have hzClosed : z ∈ Metric.closedBall o r := Metric.ball_subset_closedBall hz
    have hκE : κE z = Complex.ofRealCLM.comp (ξ z) :=
      (normalized_carrier_fderiv_and_jet_bound m φ wavelength hw hfast 1 z (hφ₂ z hzClosed)).1
    have hreal : Complex.reCLM.comp (κE z) = ξ z :=
      (congrArg (fun b : Eu n →L[ℝ] ℂ => Complex.reCLM.comp b) hκE).trans
        (ContinuousLinearMap.ext fun _ => rfl)
    change Function.Bijective (normedMixedStressPencil j (B z) (ξ z))
    rw [← hreal]
    exact (hgap z hzClosed).2.1
  exact mixed_integer_carrier_global_metric_identity G hG d hd Metric.isOpen_ball hK hKΩ
    hΩd himm m φ wavelength hw hμ hfast hφ j H hH B hB hs TR TI hTR hTI hzero
    frame strength hframe hstrength hn hshape hgood

end CriticalEmbedding.Correction.IntegerCarriers
