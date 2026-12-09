import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Probes.ActualIncrementSampleConnection
import Probes.ActualIncrementSampleGram
import Probes.ActualReconstructedOscillation
import CriticalEmbedding.ThirdBatch09.PhysicalStressImage
import Probes.ActualIncrementSampleInverse
import Smoothing.WeightedActualOperations
import CriticalEmbedding.Correction.Phase1.PhysicalTransfer
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtension
import GlobalEmbedding.Paper.IncrementsComplexLinearizedMetric
import CriticalEmbedding.Foundations.Phase1.CoordinatePencil
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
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
    (hnz : Matrix.det (fun s k => T (β k) (e (u s))) ≠ 0) :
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
    (by simpa only [Pi.smul_def] using hCR.const_smul (μ * w))
    (by simpa only [Pi.smul_def] using hCI.const_smul (μ * w))
    hνR hνI hψ'.differentiableAt v z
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

/-- On this fiber the two real solves are the inverse of the same fixed-space coupled symbol. -/
private theorem mixed_carrier_coupled_inverse_at
    {S : Type*} {n k : ℕ} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (ξ : Eu n → StrongDual ℝ (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S) (B : Eu n → S →L[ℝ] Eu k)
    (TR TI : Eu n → StrongDual ℝ S) (y : Eu n)
    (hHy : ∀ t : S, t ≠ 0 → 0 < H y t t) (hsy : Function.Surjective (B y))
    (hMy : Function.Bijective (normedMixedStressPencil j (B y) (ξ y))) :
    let M := fun z => normedMixedStressPencil j (B z) (ξ z)
    let K := fun z => coordinatePencilOperator j (ξ z) (ContinuousLinearMap.id ℝ S)
    let A := fun z =>
      (K z).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
        (metricRowTranspose (B z)).comp
          (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
    let solve := fun (T : Eu n → StrongDual ℝ S) (z : Eu n) =>
      Function.invFun (M z) ((T z).comp (B z).ker.subtypeL)
    let cR := fun z => (1 / 2 : ℝ) • solve TI z
    let cI := fun z => (-1 / 2 : ℝ) • solve TR z
    let eR := fun z => metricRowCoefficient (H z) (B z)
      (-(mixedStressCovector j (ξ z) (cI z)) - (1 / 2 : ℝ) • TR z)
    let eI := fun z => metricRowCoefficient (H z) (B z)
      (mixedStressCovector j (ξ z) (cR z) - (1 / 2 : ℝ) • TI z)
    (A y).IsInvertible ∧
      (-(cI y), eR y) = (A y).inverse ((1 / 2 : ℝ) • TR y) ∧
      (cR y, eI y) = (A y).inverse ((1 / 2 : ℝ) • TI y) := by
  classical
  intro M K A solve cR cI eR eI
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
  have hKread (v : StrongDual ℝ (Eu n)) :
      K y v = mixedStressCovector j (ξ y) v := ContinuousLinearMap.ext fun _ => rfl
  have hr : A y (-(cI y), eR y) = (1 / 2 : ℝ) • TR y := by
    change A y (-(cI y), metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)) = _
    have h := pointSolve y hHy hsy (-(cI y)) ((1 / 2 : ℝ) • TR y) hrker
    rw [map_neg (K y) (cI y), hKread (cI y)] at h
    exact h
  have hi : A y (cR y, eI y) = (1 / 2 : ℝ) • TI y := by
    change A y (cR y, metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)) = _
    simpa only [hKread] using
      pointSolve y hHy hsy (cR y) ((1 / 2 : ℝ) • TI y) hcR
  exact ⟨hAy, (hAy.inverse_apply_eq.mpr hr.symm).symm, (hAy.inverse_apply_eq.mpr hi.symm).symm⟩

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

  have hAx : (A x).IsInvertible :=
    (mixed_carrier_coupled_inverse_at j ξ H B TR TI x hH.self_of_nhds
      hs.self_of_nhds hM.self_of_nhds).1
  have hInvAt : ContDiffAt ℝ g ContinuousLinearMap.inverse (A x) :=
    hAx.contDiffAt_map_inverse
  have hInv : ContDiffAt ℝ g (fun y => (A y).inverse) x := by
    change ContDiffAt ℝ g (ContinuousLinearMap.inverse ∘ A) x
    exact hInvAt.comp x hA
  have hactual : ∀ᶠ y in 𝓝 x,
      (-(cI y), eR y) = (A y).inverse ((1 / 2 : ℝ) • TR y) ∧
      (cR y, eI y) = (A y).inverse ((1 / 2 : ℝ) • TI y) := by
    filter_upwards [hH, hs, hM] with y hHy hsy hMy
    exact (mixed_carrier_coupled_inverse_at j ξ H B TR TI y hHy hsy hMy).2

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

/-- The smooth supported correction fields and the derivatives of the two induced metrics
of the actual perturbed map in the tangent slots of the supplied chart. -/
abbrev GlobalCarrierMetricIdentity
    {S : Type*} {X : Type*} {n p k : ℕ} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (Ω K : Set (Eu n)) (w μ : ℝ)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (a : Eu n → ℂ) (ξ : Eu n → StrongDual ℝ (Eu n)) : Prop :=
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (normedMixedStressPencil j (B y) (ξ y)) ((T y).comp (B y).ker.subtypeL)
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
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ (G ∘ (d.symm : Eu n → X)) y) ((μ * w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ (G ∘ (d.symm : Eu n → X)) y) ((μ * w) • CI y) + νI y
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
        let A := fderiv ℝ (G ∘ (d.symm : Eu n → X)) x
        let Γ := (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ (G ∘ (d.symm : Eu n → X))) x v z))
        let L := fun C : Eu n → Eu n =>
          inner ℝ (fderiv ℝ C x v) z + inner ℝ (fderiv ℝ C x z) v - 2 * inner ℝ Γ (C x)
        let q := j.symm (symmetricSquareProduct (Eu n) v z)
        DifferentiableAt ℝ (γ WR) 0 ∧ DifferentiableAt ℝ (γ WI) 0 ∧
          (a x)⁻¹ * (((deriv (γ WR) (0 : ℝ) : ℝ) : ℂ) + Complex.I * ((deriv (γ WI) (0 : ℝ) : ℝ) : ℂ)) =
            (μ : ℂ) * (((TR x q + w * L CR : ℝ) : ℂ) +
              Complex.I * ((TI x q + w * L CI : ℝ) : ℂ))

open CriticalEmbedding.NewBatch09 in
/-- The actual normal fields determine the smooth normalized rows and the smooth full
shape map. The resulting metric identity then uses the solved pencil at each point. -/
theorem mixed_integer_carrier_global_metric_identity_of_physical_rows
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
    (B : Eu n → S →L[ℝ] Eu k)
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
    (∀ i : Fin k, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ F
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))) Ω) ∧
    ContDiffOn ℝ ∞ B Ω ∧
    ((∀ y ∈ Ω, Function.Surjective (B y)) → (∀ y ∈ Ω, Function.Bijective (M y)) →
      GlobalCarrierMetricIdentity G d Ω K w μ j H B TR TI frame strength a ξ) := by
  classical
  intro F hn hshape a ξ M
  have hF : ContDiffOn ℝ ∞ F Ω :=
    ((hG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)).contDiffOn).mono hΩd
  let axis (i : Fin k) (y : Eu n) := frame y (strength y (EuclideanSpace.single i (1 : ℝ)))
  have hrow (i : Fin k) : ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ F (axis i)) Ω := by
    apply contDiffOn_infty.mpr
    intro r
    have hsmooth : ContDiffOn ℝ ∞ (axis i) Ω :=
      hframe.clm_apply (hstrength.clm_apply contDiffOn_const)
    exact contDiffOn_normalizedNormalShapeRow μ F (axis i) hΩ r
      (contDiffOn_infty.mp hF (r+2)) (contDiffOn_infty.mp hsmooth r)
      (fun y hy => hn y hy (EuclideanSpace.single i 1))
  have hB : ContDiffOn ℝ ∞ B Ω := by
    obtain ⟨_, _, rebuild⟩ :=
      CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
    apply contDiffOn_infty.mpr
    intro q
    have smooth := rebuild k p (q+2) 0 μ (by omega) le_rfl Ω hΩ F frame strength B hshape
      (fun _ => 0) (fun i => contDiffOn_infty.mp (hrow i) (q+2)) (by
        intro i y hy
        simp [show q+2-1 = q+1 by omega])
    exact smooth.1.of_le (by exact_mod_cast (show q ≤ q+2 by omega))
  refine ⟨hrow, hB, ?_⟩
  intro hs hM
  delta GlobalCarrierMetricIdentity
  intro solve cR cI eR eI CR CI νR νI P Q UR UI ZR ZI WR WI
  obtain ⟨hWR, hWI, hsR, hsI, hcR, hcI, hgerm⟩ := mixed_integer_carrier_global_packet
    G hG d hd hΩ hK hKΩ hΩd himm m φ wavelength w μ hφ j H hH B hB hs
    TR TI hTR hTI hzero frame strength hframe hstrength hM
  refine ⟨hWR, hWI, hsR, hsI, hcR, hcI, ?_⟩
  intro x hx v z push γ A Γ L q
  have hxΩ := hΩ.mem_nhds hx
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ω := hxΩ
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
          simpa only [γ, push, vx, zx, Gt, Function.comp_def,
            one_pow, inv_one, one_smul, sub_zero, one_mul] using
            (CriticalEmbedding.Correction.Phase1.centered_source_pullback_metric_apply
              (I := 𝓘(ℝ, Eu n)) (J := 𝓘(ℝ, Eu n)) Gt (d.symm : Eu n → X) 0 1 x
              ((hGt (d.symm x)).mdifferentiableAt (by simp))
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
    GlobalCarrierMetricIdentity G d Ω K w μ j H B TR TI frame strength a ξ := by
  intro F hn hshape a ξ M hM
  exact (mixed_integer_carrier_global_metric_identity_of_physical_rows G hG d hd hΩ hK hKΩ hΩd
    himm m φ wavelength hw hμ hfast hφ j H hH B TR TI hTR hTI hzero frame strength
    hframe hstrength hn hshape).2.2 hs hM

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
    GlobalCarrierMetricIdentity G d (Metric.ball o r) K w μ j H B TR TI frame strength a ξ := by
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

open GlobalEmbedding.Continuation in
/-- Precondition at the observation point so that the endomorphism there is the identity.
Only the final application to the source pays for the inverse reserve. -/
private theorem slow_coupled_inverse_half_apply_at
    {D : Type*} {X : Type*} {Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set D} (hΩ : IsOpen Ω) {x : D} (hx : x ∈ Ω)
    (A : D → X →L[ℝ] Y) (hA : ContDiffOn ℝ ∞ A Ω) (hAi : ∀ y ∈ Ω, (A y).IsInvertible)
    (T : D → Y) (hT : ContDiffOn ℝ ∞ T Ω) (g : ℕ) (ell Δ b M T₀ : ℝ)
    (hell : 0 < ell) (hΔ : 0 < Δ) (hb : 0 ≤ b) (hM : 0 ≤ M) (hT₀ : 0 ≤ T₀)
    (hfloor : ∀ v, Δ * ‖v‖ ≤ b * ‖A x v‖)
    (hAj : ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ M*Δ)
    (hTj : ∀ i ≤ g, ell^i * ‖iteratedFDeriv ℝ i T x‖ ≤ T₀) :
    ∀ i ≤ g, ell^i * ‖iteratedFDeriv ℝ i (fun y => (A y).inverse ((1/2:ℝ) • T y)) x‖ ≤
      ((2:ℝ)^g * slowInverseMajorant 1 (b*M) g * b * T₀) / Δ := by
  let L := (A x).inverse
  have hL : L.IsInvertible := (hAi x hx).inverse
  have hLn : ‖L‖ ≤ b / Δ := by
    apply L.opNorm_le_bound (div_nonneg hb hΔ.le)
    intro v
    have hv := hfloor (L v)
    rw [show A x (L v) = v from (hAi x hx).self_apply_inverse v] at hv
    calc
      ‖L v‖ ≤ (b * ‖v‖) / Δ :=
        (le_div_iff₀ hΔ).mpr (by simpa only [mul_comm Δ] using hv)
      _ = b / Δ * ‖v‖ := by ring
  let J := (ContinuousLinearMap.compL ℝ X Y X) L
  let P := fun y => L.comp (A y)
  have hJn : ‖J‖ ≤ ‖L‖ := J.opNorm_le_bound (norm_nonneg L) (fun U => L.opNorm_comp_le U)
  have hP : ContDiffOn ℝ ∞ P Ω := J.contDiff.comp_contDiffOn hA
  have hPi (y : D) (hy : y ∈ Ω) : (P y).IsInvertible := hL.comp (hAi y hy)
  have hunit (y : D) (hy : y ∈ Ω) : IsUnit (P y) := (P y).isUnit_iff_bijective.mpr (hPi y hy).bijective
  have hcenter : P x = ContinuousLinearMap.id ℝ X := (hAi x hx).inverse_comp_self
  have hvalue (y : D) (hy : y ∈ ({x} : Set D)) : ‖Ring.inverse (P y)‖ ≤ (1:ℝ) := by
    rw [Set.mem_singleton_iff.mp hy]
    rw [ContinuousLinearMap.ringInverse_eq_inverse, hcenter, ContinuousLinearMap.inverse_id]
    exact ContinuousLinearMap.norm_id_le
  have hforward (i : ℕ) (hi : 1 ≤ i) (hig : i ≤ g) (y : D) (hy : y ∈ ({x} : Set D)) :
      ell^i * ‖iteratedFDeriv ℝ i P y‖ ≤ b*M := by
    rw [Set.mem_singleton_iff.mp hy]
    have h := slow_linear_jet_bound J Ω hΩ A hA i ell (M*Δ) hell.le x hx (hAj i hi hig)
    calc
      _ ≤ ‖J‖ * (M*Δ) := h
      _ ≤ (b / Δ) * (M*Δ) := mul_le_mul_of_nonneg_right (hJn.trans hLn) (mul_nonneg hM hΔ.le)
      _ = (b*M) * (Δ/Δ) := by ring
      _ = b*M := by rw [div_self hΔ.ne', mul_one]
  let R := fun y => Ring.inverse (P y)
  have hR : ContDiffOn ℝ ∞ R Ω := by
    intro y hy
    rw [show R = fun z => (P z).inverse by simp only [R, ContinuousLinearMap.ringInverse_eq_inverse]]
    exact ((hPi y hy).contDiffAt_map_inverse.comp y (hP.contDiffAt (hΩ.mem_nhds hy))).contDiffWithinAt
  let C := slowInverseMajorant 1 (b*M) g
  have hC : 0 ≤ C := slowInverseMajorant_nonneg zero_le_one (mul_nonneg hb hM) g
  have hRj (i : ℕ) (hi : i ≤ g) : ell^i * ‖iteratedFDeriv ℝ i R x‖ ≤ C :=
    actual_inverse_slow_weighted_jets_on_samples g Ω {x} hΩ (Set.singleton_subset_iff.mpr hx)
      P hP hunit ell 1 (b*M) hell zero_le_one (mul_nonneg hb hM) hvalue hforward
      g le_rfl i hi x (Set.mem_singleton x)
  let halfL : Y →L[ℝ] X := (1/2:ℝ) • L
  have hhalf : ‖halfL‖ ≤ b/Δ := by
    change ‖(1/2:ℝ) • L‖ ≤ b/Δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hLn, norm_nonneg L]
  have hsource (i : ℕ) (hi : i ≤ g) :
      ell^i * ‖iteratedFDeriv ℝ i (halfL ∘ T) x‖ ≤ b/Δ * T₀ :=
    (slow_linear_jet_bound halfL Ω hΩ T hT i ell T₀ hell.le x hx (hTj i hi)).trans
      (mul_le_mul_of_nonneg_right hhalf hT₀)
  have hidentity : (fun y => (A y).inverse ((1/2:ℝ) • T y)) = fun y => R y ((halfL ∘ T) y) := by
    funext y
    change _ = Ring.inverse (P y) ((1/2:ℝ) • L (T y))
    rw [ContinuousLinearMap.ringInverse_eq_inverse,
      show (1/2:ℝ) • L (T y) = L ((1/2:ℝ) • T y) from (map_smul L _ _).symm]
    exact ((hL.inverse_comp_apply_of_left (f := A y) (v := L ((1/2:ℝ) • T y))).trans
      (congrArg ((A y).inverse) (hL.inverse_apply_self _))).symm
  intro i hi
  rw [hidentity]
  have hj := scaled_clm_apply Ω hΩ R (halfL ∘ T) hR (halfL.contDiff.comp_contDiffOn hT)
    i 0 ell C (b/Δ*T₀) hell.le (fun d hd => hRj d (hd.trans hi))
    (fun d hd => by simpa only [Nat.add_zero] using hsource d (hd.trans hi)) hx
  have hpow : (2:ℝ)^i ≤ 2^g := pow_le_pow_right₀ (by norm_num) hi
  calc
    _ ≤ (2:ℝ)^i*C*(b/Δ*T₀) := by simpa only [Nat.add_zero] using hj
    _ ≤ (2:ℝ)^g*C*(b/Δ*T₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hC) (by positivity)
    _ = _ := by dsimp only [C]; ring

private theorem mixed_carrier_scaled_apply_up_to
    {D : Type*} {U : Type*} {V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    (F : D → U →L[ℝ] V) (u : D → U) (hF : ContDiffOn ℝ ∞ F O) (hu : ContDiffOn ℝ ∞ u O)
    (g : ℕ) (ell K J : ℝ) (hell : 0 ≤ ell) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hFj : ∀ d ≤ g, ell^d * ‖iteratedFDeriv ℝ d F x‖ ≤ K)
    (huj : ∀ d ≤ g, ell^d * ‖iteratedFDeriv ℝ d u x‖ ≤ J) :
    ∀ i ≤ g, ell^i * ‖iteratedFDeriv ℝ i (fun y => F y (u y)) x‖ ≤ (2:ℝ)^g * K * J := by
  intro i hi
  have h := scaled_clm_apply O hO F u hF hu i 0 ell K J hell
    (fun d hd => hFj d (hd.trans hi))
    (fun d hd => by simpa only [Nat.add_zero] using huj d (hd.trans hi)) hx
  have hpow : (2:ℝ)^i ≤ 2^g := pow_le_pow_right₀ (by norm_num) hi
  exact (show ell^i * ‖iteratedFDeriv ℝ i (fun y => F y (u y)) x‖ ≤ (2:ℝ)^i*K*J by
    simpa only [Nat.add_zero] using h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hK) hJ)

/-- Fixed-space inversion and projection prices for a pair of forcings, before identifying
the solution with its physical coefficients. -/
private theorem mixed_carrier_projected_pair_jets
    {X : Type*} {Y : Type*} {n k p : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (A : Eu n → X →L[ℝ] Y) (hA : ContDiffOn ℝ ∞ A Ω)
    (hAi : ∀ y ∈ Ω, (A y).IsInvertible)
    (TR TI : Eu n → Y) (hTR : ContDiffOn ℝ ∞ TR Ω) (hTI : ContDiffOn ℝ ∞ TI Ω)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame Ω) (hstrength : ContDiffOn ℝ ∞ strength Ω)
    (tan : X →L[ℝ] Eu n) (nor : X →L[ℝ] Eu k) (htan : ‖tan‖ ≤ 1) (hnor : ‖nor‖ ≤ 1)
    (g : ℕ) (b M T₀ F₀ E₀ ell Δ : ℝ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M)
    (hT₀ : 0 ≤ T₀) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) (hell : 0 < ell) (hΔ : 0 < Δ)
    (hfloor : ∀ x ∈ Z, ∀ u : X, Δ * ‖u‖ ≤ b * ‖A x u‖)
    (hAj : ∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ M*Δ)
    (hj : ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) :
    let Ctan := (2 : ℝ)^g * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) g * b * T₀
    let Cnor := (2 : ℝ)^g * F₀ * ((2 : ℝ)^g * E₀ * Ctan)
    let pair := fun (T : Eu n → Y) (y : Eu n) => (A y).inverse ((1/2:ℝ) • T y)
    let N := fun (T : Eu n → Y) (y : Eu n) => frame y (strength y (nor (pair T y)))
    ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i (tan ∘ pair TI) x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i ((-tan) ∘ pair TR) x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i (N TR) x‖ ≤ Cnor / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i (N TI) x‖ ≤ Cnor / Δ := by
  intro Ctan Cnor pair N
  have hI : ContDiffOn ℝ ∞ (fun y => (A y).inverse) Ω := by
    intro y hy
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A y) :=
      (hAi y hy).contDiffAt_map_inverse
    exact (hinv.comp y (hA.contDiffAt (hΩ.mem_nhds hy))).contDiffWithinAt
  have hpreg (T : Eu n → Y) (hT : ContDiffOn ℝ ∞ T Ω) :
      ContDiffOn ℝ ∞ (pair T) Ω := hI.clm_apply (hT.const_smul (1/2:ℝ))
  have hCtan : 0 ≤ Ctan := by
    have hC := GlobalEmbedding.Continuation.slowInverseMajorant_nonneg
      zero_le_one (mul_nonneg hb hM₀) g
    dsimp only [Ctan]
    positivity
  intro i hi x hx
  have hxΩ := hZ hx
  have hS : 0 ≤ Ctan/Δ := div_nonneg hCtan hΔ.le
  have projBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (T : Eu n → Y) (hT : ContDiffOn ℝ ∞ T Ω)
      (hTj : ∀ d ≤ g, ell^d * ‖iteratedFDeriv ℝ d T x‖ ≤ T₀)
      (L : X →L[ℝ] V) (hL : ‖L‖ ≤ 1) (d : ℕ) (hd : d ≤ g) :
      ell^d * ‖iteratedFDeriv ℝ d (L ∘ pair T) x‖ ≤ Ctan/Δ := by
    have h := slow_coupled_inverse_half_apply_at hΩ hxΩ A hA hAi
      T hT g ell Δ b M T₀ hell hΔ hb hM₀ hT₀ (hfloor x hx)
      (fun r hr hrg => hAj r hr hrg x hx) hTj d hd
    exact (GlobalEmbedding.Continuation.slow_linear_jet_bound L Ω hΩ (pair T) (hpreg T hT)
      d ell (Ctan/Δ) hell.le x hxΩ h).trans (mul_le_of_le_one_left hS hL)
  have normalBound (T : Eu n → Y) (hT : ContDiffOn ℝ ∞ T Ω)
      (hTj : ∀ d ≤ g, ell^d * ‖iteratedFDeriv ℝ d T x‖ ≤ T₀) :
      ell^i * ‖iteratedFDeriv ℝ i (N T) x‖ ≤ Cnor / Δ := by
    let ns := nor ∘ pair T
    have hns : ContDiffOn ℝ ∞ ns Ω := nor.contDiff.comp_contDiffOn (hpreg T hT)
    have hE := mixed_carrier_scaled_apply_up_to hΩ hxΩ strength ns hstrength hns
      g ell E₀ (Ctan/Δ) hell.le hE₀ hS (fun r hr => (hj r hr x hx).2.2.2)
      (projBound T hT hTj nor hnor)
    have hF := mixed_carrier_scaled_apply_up_to hΩ hxΩ frame (fun y => strength y (ns y))
      hframe (hstrength.clm_apply hns) g ell F₀ ((2:ℝ)^g*E₀*(Ctan/Δ)) hell.le hF₀
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) g) hE₀) hS)
      (fun r hr => (hj r hr x hx).2.2.1) hE
    exact (hF i hi).trans_eq (by dsimp only [Cnor]; ring)
  have hTRj (d : ℕ) (hd : d ≤ g) := (hj d hd x hx).1
  have hTIj (d : ℕ) (hd : d ≤ g) := (hj d hd x hx).2.1
  exact ⟨projBound TI hTI hTIj tan htan i hi,
    projBound TR hTR hTRj (-tan) (by simpa only [norm_neg] using htan) i hi,
    normalBound TR hTR hTRj, normalBound TI hTI hTIj⟩

/-- A representation on the fixed covector space. Each equality is only used on the
open comparison set, where it identifies all the jets of the corresponding field. -/
private structure MixedCarrierJetRep {X : Type*} {Y : Type*} {n k p : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (Eu n)) (A : Eu n → X →L[ℝ] Y) (TR TI : Eu n → Y)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (CR CI : Eu n → Eu n) (νR νI : Eu n → Eu p)
    (tan : X →L[ℝ] Eu n) (nor : X →L[ℝ] Eu k) : Prop where
  tangent_bound : ‖tan‖ ≤ 1
  normal_bound : ‖nor‖ ≤ 1
  invertible : ∀ y ∈ Ω, (A y).IsInvertible
  real_tangent : Set.EqOn CR (fun y => tan ((A y).inverse ((1/2:ℝ) • TI y))) Ω
  imag_tangent : Set.EqOn CI (fun y => (-tan) ((A y).inverse ((1/2:ℝ) • TR y))) Ω
  real_normal : Set.EqOn νR
    (fun y => frame y (strength y (nor ((A y).inverse ((1/2:ℝ) • TR y))))) Ω
  imag_normal : Set.EqOn νI
    (fun y => frame y (strength y (nor ((A y).inverse ((1/2:ℝ) • TI y))))) Ω

/-- The two inverse equalities at each point supply the four actual fields in this
representation. In particular the real forcing carries the minus sign on its tangent slot. -/
private theorem mixed_carrier_jet_rep_of_inverse {Y : Type*} {n k p : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (Eu n))
    (A : Eu n → (StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) →L[ℝ] Y)
    (TR TI : Eu n → Y) (frame : Eu n → Eu k →L[ℝ] Eu p)
    (strength : Eu n → Eu k →L[ℝ] Eu k)
    (cR cI : Eu n → StrongDual ℝ (Eu n)) (eR eI : Eu n → StrongDual ℝ (Eu k))
    (point : ∀ y ∈ Ω, (A y).IsInvertible ∧
      (-(cI y), eR y) = (A y).inverse ((1/2:ℝ) • TR y) ∧
      (cR y, eI y) = (A y).inverse ((1/2:ℝ) • TI y)) :
    ∃ tan nor, MixedCarrierJetRep Ω A TR TI frame strength
      (fun y => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y))
      (fun y => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y))
      (fun y => frame y (strength y ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y))))
      (fun y => frame y (strength y ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y))))
      tan nor := by
  let tan := (InnerProductSpace.toDual ℝ (Eu n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
  let nor := (InnerProductSpace.toDual ℝ (Eu k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
  refine ⟨tan, nor, ?_, ?_, fun y hy => (point y hy).1, ?_, ?_, ?_, ?_⟩
  · apply tan.opNorm_le_bound zero_le_one
    intro q
    change ‖(InnerProductSpace.toDual ℝ (Eu n)).symm q.1‖ ≤ 1 * ‖q‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
    exact le_max_left ‖q.1‖ ‖q.2‖
  · apply nor.opNorm_le_bound zero_le_one
    intro q
    change ‖(InnerProductSpace.toDual ℝ (Eu k)).symm q.2‖ ≤ 1 * ‖q‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
    exact le_max_right ‖q.1‖ ‖q.2‖
  · intro y hy
    exact congrArg (fun q => tan q) (point y hy).2.2
  · intro y hy
    calc
      (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y) = (-tan) (-(cI y), eR y) := by
        change _ = -((InnerProductSpace.toDual ℝ (Eu n)).symm (-(cI y)))
        rw [map_neg, neg_neg]
      _ = (-tan) ((A y).inverse ((1/2:ℝ) • TR y)) :=
        congrArg (fun q => (-tan) q) (point y hy).2.1
  · intro y hy
    exact congrArg (fun q => frame y (strength y (nor q))) (point y hy).2.1
  · intro y hy
    exact congrArg (fun q => frame y (strength y (nor q))) (point y hy).2.2

private theorem mixed_carrier_weighted_jets_of_rep
    {X : Type*} {Y : Type*} {n k p : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (A : Eu n → X →L[ℝ] Y) (hA : ContDiffOn ℝ ∞ A Ω)
    (TR TI : Eu n → Y) (hTR : ContDiffOn ℝ ∞ TR Ω) (hTI : ContDiffOn ℝ ∞ TI Ω)
    (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame Ω) (hstrength : ContDiffOn ℝ ∞ strength Ω)
    (CR CI : Eu n → Eu n) (νR νI : Eu n → Eu p)
    (rep : ∃ tan nor, MixedCarrierJetRep Ω A TR TI frame strength CR CI νR νI tan nor)
    (g : ℕ) (b M T₀ F₀ E₀ ell Δ : ℝ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M)
    (hT₀ : 0 ≤ T₀) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) (hell : 0 < ell) (hΔ : 0 < Δ)
    (hfloor : ∀ x ∈ Z, ∀ u : X, Δ * ‖u‖ ≤ b * ‖A x u‖)
    (hAj : ∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ M*Δ)
    (hj : ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) :
    let Ctan := (2:ℝ)^g * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) g * b * T₀
    let Cnor := (2:ℝ)^g * F₀ * ((2:ℝ)^g * E₀ * Ctan)
    ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i CR x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i CI x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νR x‖ ≤ Cnor / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νI x‖ ≤ Cnor / Δ := by
  obtain ⟨tan, nor, rep⟩ := rep
  intro Ctan Cnor i hi x hx
  have vicinity := hΩ.mem_nhds (hZ hx)
  have realT := (rep.real_tangent.eventuallyEq_of_mem vicinity).iteratedFDeriv ℝ i
  have imagT := (rep.imag_tangent.eventuallyEq_of_mem vicinity).iteratedFDeriv ℝ i
  have realN := (rep.real_normal.eventuallyEq_of_mem vicinity).iteratedFDeriv ℝ i
  have imagN := (rep.imag_normal.eventuallyEq_of_mem vicinity).iteratedFDeriv ℝ i
  rw [realT.eq_of_nhds, imagT.eq_of_nhds, realN.eq_of_nhds, imagN.eq_of_nhds]
  exact mixed_carrier_projected_pair_jets hΩ hZ A hA rep.invertible TR TI hTR hTI
    frame strength hframe hstrength tan nor rep.tangent_bound rep.normal_bound
    g b M T₀ F₀ E₀ ell Δ hb hM₀ hT₀ hF₀ hE₀ hell hΔ hfloor hAj hj i hi x hx

private theorem mixed_carrier_weighted_symbol_regular
    {S : Type*} {n k : ℕ} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {Ω : Set (Eu n)} (hΩ : IsOpen Ω) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (ξ : Eu n → StrongDual ℝ (Eu n)) (hξ : ContDiffOn ℝ ∞ ξ Ω)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B Ω) :
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    ContDiffOn ℝ ∞ (fun y =>
      (pencil y).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
        (metricRowTranspose (B y)).comp
          (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))) Ω := by
  intro pencil
  have hKop : ContDiff ℝ ∞ (fun t : StrongDual ℝ (Eu n) =>
      coordinatePencilOperator j t (ContinuousLinearMap.id ℝ S)) := by
    apply contDiff_clm_apply_iff.mpr
    intro b'
    apply contDiff_clm_apply_iff.mpr
    intro q
    change ContDiff ℝ ∞ (fun t : StrongDual ℝ (Eu n) => t (contractionKernelCovectorEval (j q) b'))
    exact (ContinuousLinearMap.apply ℝ ℝ (contractionKernelCovectorEval (j q) b')).contDiff
  have htranspose : ContDiff ℝ ∞ (fun b' : S →L[ℝ] Eu k => metricRowTranspose b') := by
    apply contDiff_clm_apply_iff.mpr
    intro e
    exact (contDiff_const (c := e)).clm_comp contDiff_id
  intro y hy
  have hK : ContDiffAt ℝ ∞ pencil y := hKop.contDiffAt.comp y (hξ.contDiffAt (hΩ.mem_nhds hy))
  have hBt : ContDiffAt ℝ ∞ (fun z => metricRowTranspose (B z)) y :=
    htranspose.contDiffAt.comp y (hB.contDiffAt (hΩ.mem_nhds hy))
  exact ((hK.clm_comp contDiffAt_const).sub (hBt.clm_comp contDiffAt_const)).contDiffWithinAt

/-- Slow jets of the actual two tangential and two normal mixed coefficients. The constants
are fixed before the sampling set, wavelength, gap and physical fields. -/
theorem mixed_integer_carrier_coefficients_slow_weighted_jets
    {ι : Type*} {S : Type*} {n p k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (g : ℕ) (b M T₀ F₀ E₀ : ℝ)
    (hb : 0 ≤ b) (hM₀ : 0 ≤ M) (hT₀ : 0 ≤ T₀)
    (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    let Ctan := (2 : ℝ)^g * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) g * b * T₀
    let Cnor := (2 : ℝ)^g * F₀ * ((2 : ℝ)^g * E₀ * Ctan)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    ∀ (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
      (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) →
    ContDiffOn ℝ ∞ B Ω → (∀ y ∈ Ω, Function.Surjective (B y)) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    let A := fun y : Eu n =>
      (pencil y).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
        (metricRowTranspose (B y)).comp
          (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
    (∀ y ∈ Ω, Function.Bijective (mixed y)) →
    (∀ x ∈ Z, ∀ u, Δ * ‖u‖ ≤ b * ‖A x u‖) →
    (∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ M*Δ) →
    (∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i CR x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i CI x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νR x‖ ≤ Cnor / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νI x‖ ≤ Cnor / Δ := by
  classical
  intro Ctan Cnor ell Δ hell hΔ Ω Z hΩ hZ m φ wavelength w hφ
  intro j H B TR TI frame strength hH hB hs hTR hTI hframe hstrength
  intro ξ mixed pencil A hm hfloor hAj hj solve cR cI eR eI CR CI νR νI
  have hξ : ContDiffOn ℝ ∞ ξ Ω := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro l hl
    exact ContDiffAt.const_smul _ (((hφ l hl y hy).contDiffAt (hΩ.mem_nhds hy)).fderiv_right
      (m := ∞) (by simp))
  have hA : ContDiffOn ℝ ∞ A Ω := mixed_carrier_weighted_symbol_regular hΩ j ξ hξ B hB
  have hrep : ∃ tan nor, MixedCarrierJetRep Ω A TR TI frame strength CR CI νR νI tan nor := by
    apply mixed_carrier_jet_rep_of_inverse (Y := StrongDual ℝ S) Ω A TR TI frame strength cR cI eR eI
    intro y hy
    exact mixed_carrier_coupled_inverse_at j ξ H B TR TI y (hH y hy) (hs y hy) (hm y hy)
  exact mixed_carrier_weighted_jets_of_rep
    (X := StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) (Y := StrongDual ℝ S)
    hΩ hZ A hA TR TI hTR hTI frame strength
    hframe hstrength CR CI νR νI hrep g b M T₀ F₀ E₀ ell Δ hb hM₀ hT₀ hF₀ hE₀ hell hΔ
    hfloor hAj hj

theorem mixed_integer_carrier_coefficients_slow_weighted_jets_of_pencil_reserve
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (g : ℕ) (K₀ V R_B M T₀ F₀ E₀ : ℝ)
    (hK₀ : 0 ≤ K₀) (hV : 0 ≤ V) (hR_B : 0 ≤ R_B)
    (hM₀ : 0 ≤ M) (hT₀ : 0 ≤ T₀) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^g * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) g * b * T₀
    let Cnor := (2 : ℝ)^g * F₀ * ((2 : ℝ)^g * E₀ * Ctan)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    ∀ (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
      (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) →
    ContDiffOn ℝ ∞ B Ω → (∀ y ∈ Ω, Function.Surjective (B y)) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    let A := fun y : Eu n =>
      (pencil y).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
        (metricRowTranspose (B y)).comp
          (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ‖pencil x‖ ≤ K₀) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ M*Δ) →
    (∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i CR x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i CI x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νR x‖ ≤ Cnor / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νI x‖ ≤ Cnor / Δ := by
  classical
  intro W U
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg hK₀ hW) hV
  -- Use the fixed coordinate box, with no matrix or late determinant floor chosen yet.
  let box : Set (J → J → ℝ) := Metric.closedBall 0 U
  let size : (J → J → ℝ) → ℝ := fun N => ‖fun (i l : J) => Matrix.adjugate (N : Matrix J J ℝ) i l‖
  have hsize : Continuous size := by
    apply Continuous.norm
    exact (continuous_id : Continuous (id : Matrix J J ℝ → Matrix J J ℝ)).matrix_adjugate
  obtain ⟨C, hC⟩ := (show IsCompact box from isCompact_closedBall _ _).bddAbove_image
    hsize.continuousOn
  let Cadj := max 0 C
  have hCadj : 0 ≤ Cadj := le_max_left _ _
  have hbox (N : Matrix J J ℝ) (hN : ∀ i l, |N i l| ≤ U) (i l : J) :
      |N.adjugate i l| ≤ Cadj := by
    have hmem : (fun r s => N r s) ∈ box := by
      change dist (fun r s => N r s) 0 ≤ U
      rw [dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hU).2
      intro r
      apply (pi_norm_le_iff_of_nonneg hU).2
      intro s
      simpa only [Real.norm_eq_abs] using hN r s
    calc
      |N.adjugate i l| = ‖N.adjugate i l‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fun s => N.adjugate i s‖ := norm_le_pi_norm _ l
      _ ≤ size N := norm_le_pi_norm (fun r s => N.adjugate r s) i
      _ ≤ C := hC ⟨(fun r s => N r s), hmem, rfl⟩
      _ ≤ Cadj := le_max_right _ _
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan Cnor ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hφ
    j H B TR TI frame strength hH hB hs hTR hTI hframe hstrength i₀ c hchart
    ξ mixed pencil A hdet hnorm hinc hright hAj hj
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (mul_nonneg hW (Nat.cast_nonneg _)) hCadj) hV
  have hb : 0 ≤ b := hL.trans (le_max_left _ _)
  let mat (x : Eu n) : Matrix J J ℝ := fun i l => pencil x (β l) (c.inclusion x (u i))
  have hmixed (x : Eu n) (hx : x ∈ Ω) : Function.Bijective (mixed x) := by
    apply bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv x (hchart hx)) (mixed x)
    have heq : (fun i l => mixed x (β l) (c.fiberEquiv x (hchart hx) (u i)) :
        Matrix J J ℝ) = mat x := by
      funext i l
      change mixedStressCovector j (ξ x) (β l) (c.fiberEquiv x (hchart hx) (u i) : S) =
        mixedStressCovector j (ξ x) (β l) (c.inclusion x (u i))
      rw [c.inclusion_eq x (hchart hx) (u i)]
    rw [heq]
    exact abs_pos.mp (hΔ.trans_le (hdet x hx))
  have hfloor (x : Eu n) (hx : x ∈ Z)
      (q : StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) : Δ * ‖q‖ ≤ b * ‖A x q‖ := by
    let t := A x q
    let coord := β.equivFun q.1
    let y : J → ℝ := fun i => t (c.inclusion x (u i))
    have hβ (l : J) : ‖β l‖ ≤ W :=
      Finset.single_le_sum (fun i _ => norm_nonneg (β i)) (Finset.mem_univ l)
    have hentry (i l : J) : |mat x i l| ≤ U := calc
      |mat x i l| = ‖pencil x (β l) (c.inclusion x (u i))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖pencil x (β l)‖ * ‖c.inclusion x (u i)‖ := (pencil x (β l)).le_opNorm _
      _ ≤ (‖pencil x‖ * ‖β l‖) * ‖c.inclusion x (u i)‖ :=
        mul_le_mul_of_nonneg_right ((pencil x).le_opNorm _) (norm_nonneg _)
      _ ≤ U := mul_le_mul (mul_le_mul (hnorm x hx) (hβ l) (norm_nonneg _) hK₀)
        (hinc x hx i) (norm_nonneg _) (mul_nonneg hK₀ hW)
    have hy (i : J) : |y i| ≤ V * ‖t‖ := calc
      |y i| = ‖t (c.inclusion x (u i))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖t‖ * ‖c.inclusion x (u i)‖ := t.le_opNorm _
      _ ≤ ‖t‖ * V := mul_le_mul_of_nonneg_left (hinc x hx i) (norm_nonneg _)
      _ = _ := mul_comm _ _
    have hcoords : (mat x).mulVec coord = y := by
      funext i
      let point := c.inclusion x (u i)
      let row := (ContinuousLinearMap.apply ℝ ℝ point).comp (pencil x)
      have hnull : B x point = 0 := by
        dsimp only [point]
        rw [c.inclusion_eq x (hchart (hZ hx)) (u i)]
        exact (c.fiberEquiv x (hchart (hZ hx)) (u i)).property
      change (∑ l, row (β l) * coord l) = row q.1 - q.2 (B x point)
      rw [hnull, map_zero, sub_zero]
      calc
        (∑ l, row (β l) * coord l) = ∑ l, coord l * row (β l) := by
          apply Finset.sum_congr rfl
          intro l _
          exact mul_comm _ _
        _ = row (∑ l, coord l • β l) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = row q.1 := congrArg row (β.sum_equivFun q.1)
    have hscaled : (mat x).adjugate.mulVec y = (mat x).det • coord := by
      rw [← hcoords, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    let Tbound := (Fintype.card J : ℝ) * Cadj * V * ‖t‖
    have hcoord (l : J) : Δ * |coord l| ≤ Tbound := by
      have hcomp := congrFun hscaled l
      change (∑ i, (mat x).adjugate l i * y i) = (mat x).det * coord l at hcomp
      calc
        Δ * |coord l| ≤ |(mat x).det| * |coord l| :=
          mul_le_mul_of_nonneg_right (hdet x (hZ hx)) (abs_nonneg _)
        _ = |∑ i, (mat x).adjugate l i * y i| := by rw [← abs_mul, hcomp]
        _ ≤ ∑ i, |(mat x).adjugate l i * y i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : J, Cadj * (V * ‖t‖) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul (hbox (mat x) hentry l i) (hy i) (abs_nonneg _) hCadj
        _ = Tbound := by
          simp only [Tbound, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    have hsum : ‖q.1‖ ≤ ∑ l, |coord l| * ‖β l‖ := calc
      ‖q.1‖ = ‖∑ l, coord l • β l‖ := congrArg norm (β.sum_equivFun q.1).symm
      _ ≤ ∑ l, ‖coord l • β l‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
    have htan : Δ * ‖q.1‖ ≤ L * ‖t‖ := calc
      Δ * ‖q.1‖ ≤ Δ * ∑ l, |coord l| * ‖β l‖ := mul_le_mul_of_nonneg_left hsum hΔ.le
      _ = ∑ l, (Δ * |coord l|) * ‖β l‖ := by simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ l, Tbound * ‖β l‖ := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (hcoord l) (norm_nonneg _)
      _ = L * ‖t‖ := by rw [← Finset.mul_sum]; dsimp only [Tbound, L, W]; ring
    let R := metricRowRightInverse (H x) (B x)
    have he : q.2 = (pencil x q.1 - t).comp R := by
      ext z
      change q.2 z = pencil x q.1 (R z) - (pencil x q.1 (R z) - q.2 (B x (R z)))
      rw [show B x (R z) = z from
        metricRowRightInverse_rightInverse (H x) (hH x (hZ hx)) (B x) (hs x (hZ hx)) z]
      ring
    have hen : ‖q.2‖ ≤ (K₀ * ‖q.1‖ + ‖t‖) * R_B := calc
      ‖q.2‖ = ‖(pencil x q.1 - t).comp R‖ := congrArg norm he
      _ ≤ ‖pencil x q.1 - t‖ * ‖R‖ := (pencil x q.1 - t).opNorm_comp_le _
      _ ≤ (‖pencil x q.1‖ + ‖t‖) * R_B :=
        mul_le_mul (norm_sub_le _ _) (hright x hx) (norm_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add
        (((pencil x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm x hx) (norm_nonneg _)))
        (le_refl ‖t‖)) hR_B
    have hnor : Δ * ‖q.2‖ ≤ R_B * (K₀ * L + 1) * ‖t‖ := calc
      Δ * ‖q.2‖ ≤ Δ * ((K₀ * ‖q.1‖ + ‖t‖) * R_B) := mul_le_mul_of_nonneg_left hen hΔ.le
      _ = R_B * (K₀ * (Δ * ‖q.1‖) + Δ * ‖t‖) := by ring
      _ ≤ R_B * (K₀ * (L * ‖t‖) + 1 * ‖t‖) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left htan hK₀)
          (mul_le_mul_of_nonneg_right hΔ₁ (norm_nonneg _))) hR_B
      _ = _ := by ring
    change Δ * max ‖q.1‖ ‖q.2‖ ≤ b * ‖t‖
    rcases le_total ‖q.1‖ ‖q.2‖ with hd | hd
    · rw [max_eq_right hd]
      exact hnor.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · rw [max_eq_left hd]
      exact htan.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact mixed_integer_carrier_coefficients_slow_weighted_jets (ι := ι) g b M T₀ F₀ E₀
    hb hM₀ hT₀ hF₀ hE₀ ell Δ hell hΔ Ω Z hΩ hZ m φ wavelength w hφ
    j H B TR TI frame strength hH hB hs hTR hTI hframe hstrength
    hmixed hfloor hAj hj


/-- The real normalized covector has the jets of the logarithmic derivative of
the actual product, since postcomposition with the real inclusion is isometric. -/
private theorem mixed_carrier_physical_phase_prices
    {ι : Type*} {n : ℕ} {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) {w : ℝ}
    (hw : 0 < w) (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    (g : ℕ) {ell Δ P₀ P₁ : ℝ} (hell : 0 < ell) (hΔ : 0 < Δ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hval : ∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀)
    (hjet : ∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) :
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    ContDiffOn ℝ ∞ ξ Ω ∧ ∀ x ∈ Z, ‖ξ x‖ ≤ 4*P₀ ∧
      ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i ξ x‖ ≤ 4*P₁*Δ := by
  classical
  intro ξ
  let a : Eu n → ℂ := fun y => ∏ l ∈ m.support,
    Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
  let aE : Eu n → ℂ := fun y => Complex.exp (Complex.I *
    ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
  have ha : a = aE := integer_carrier_product_eq_exp m φ wavelength
  let κ := fun y : Eu n => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
  let lift : StrongDual ℝ (Eu n) →ₗᵢ[ℝ] (Eu n →L[ℝ] ℂ) := Complex.ofRealLI.postcomp
  have hξ : ContDiffOn ℝ ∞ ξ Ω := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro l hl
    exact ContDiffAt.const_smul _ (((hφ l hl y hy).contDiffAt (hΩ.mem_nhds hy)).fderiv_right
      (m := ∞) (by simp))
  have heq (y : Eu n) (hy : y ∈ Ω) : κ y = lift (ξ y) := by
    have h := (normalized_carrier_fderiv_and_jet_bound m φ wavelength hw hfast 0 y
      (fun l hl => contDiffAt_infty.mp ((hφ l hl y hy).contDiffAt (hΩ.mem_nhds hy)) 1)).1
    exact (congrArg (fun f : Eu n → ℂ => (-Complex.I * (w:ℂ) * (f y)⁻¹) • fderiv ℝ f y) ha).trans h
  refine ⟨hξ, ?_⟩
  intro x hx
  have hxΩ := hZ hx
  have hnear : κ =ᶠ[𝓝 x] lift ∘ ξ := by
    filter_upwards [hΩ.mem_nhds hxΩ] with y hy
    exact heq y hy
  have bound (i : ℕ) (C : ℝ) (hC : 0 ≤ C)
      (hc : ∀ l ∈ m.support, ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ C) :
      ‖iteratedFDeriv ℝ i ξ x‖ ≤ 4*C := by
    calc
      _ = ‖iteratedFDeriv ℝ i (lift ∘ ξ) x‖ :=
        (lift.norm_iteratedFDeriv_comp_left (hξ.contDiffAt (hΩ.mem_nhds hxΩ)) (by simp)).symm
      _ = ‖iteratedFDeriv ℝ i κ x‖ := congrArg norm (hnear.iteratedFDeriv ℝ i).eq_of_nhds.symm
      _ ≤ 4*C := normalized_integer_carrier_product_jet_bound m φ wavelength hw hfast i x
        (fun l hl => contDiffAt_infty.mp ((hφ l hl x hxΩ).contDiffAt (hΩ.mem_nhds hxΩ)) (i+1))
        hC hm hc
  constructor
  · calc
      ‖ξ x‖ = ‖iteratedFDeriv ℝ 0 ξ x‖ := by rw [norm_iteratedFDeriv_zero]
      _ ≤ 4*P₀ := bound 0 P₀ hP₀ (fun l hl => by
        change ‖iteratedFDeriv ℝ 1 (φ l) x‖ ≤ P₀
        rw [norm_iteratedFDeriv_one]
        exact hval x hx l hl)
  · intro i hi hig
    have hpow : 0 < ell^i := pow_pos hell i
    have hc (l : ι) (hl : l ∈ m.support) :
        ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ / ell^i :=
      (le_div_iff₀ hpow).mpr (by simpa only [mul_comm (ell^i)] using hjet i hi hig x hx l hl)
    calc
      _ ≤ ell^i * (4*(P₁*Δ / ell^i)) :=
        mul_le_mul_of_nonneg_left (bound i _ (div_nonneg (mul_nonneg hP₁ hΔ.le) hpow.le) hc) hpow.le
      _ = (4*P₁*Δ) * (ell^i / ell^i) := by ring
      _ = _ := by rw [div_self hpow.ne', mul_one]

private theorem mixed_carrier_slow_linear_jet_bound_of_apply
    {D : Type*} {X : Type*} {Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (O : Set D) (hO : IsOpen O) (f : D → X) (hf : ContDiffOn ℝ ∞ f O)
    (i : ℕ) (ell M c : ℝ) (hell : 0 ≤ ell) (hc : 0 ≤ c) (x : D) (hx : x ∈ O)
    (hfprice : ell^i * ‖iteratedFDeriv ℝ i f x‖ ≤ M) (happly : ∀ u, ‖L u‖ ≤ c * ‖u‖) :
    ell^i * ‖iteratedFDeriv ℝ i (L ∘ f) x‖ ≤ c * M := by
  have hM : 0 ≤ M :=
    (mul_nonneg (pow_nonneg hell i) (norm_nonneg (iteratedFDeriv ℝ i f x))).trans hfprice
  exact (GlobalEmbedding.Continuation.slow_linear_jet_bound L O hO f hf i ell M hell x hx hfprice).trans
    (mul_le_mul_of_nonneg_right (L.opNorm_le_bound hc happly) hM)

section ForwardSymbolPrices

private theorem mixed_carrier_difference_jet_price
    {D : Type*} {U : Type*} {V : Type*} {Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : U →L[ℝ] Y) (R : V →L[ℝ] Y) (f : D → U) (g : D → V) (F : D → Y)
    (hsplit : ∀ y, F y = L (f y) - R (g y)) (O : Set D) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (x : D) (hx : x ∈ O)
    (i : ℕ) (ell M T c : ℝ) (hell : 0 ≤ ell) (hc : 0 ≤ c)
    (hM : ell^i * ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hT : ell^i * ‖iteratedFDeriv ℝ i g x‖ ≤ T)
    (hL : ∀ u, ‖L u‖ ≤ c * ‖u‖) (hR : ∀ v, ‖R v‖ ≤ 1 * ‖v‖) :
    ell^i * ‖iteratedFDeriv ℝ i F x‖ ≤ c*M + 1*T := by
  have hfg : F = (L ∘ f) - (R ∘ g) := funext hsplit
  have hfL : ContDiffAt ℝ i (L ∘ f) x :=
    ((L.contDiff.comp_contDiffOn hf).contDiffAt (hO.mem_nhds hx)).of_le (by simp)
  have hgR : ContDiffAt ℝ i (R ∘ g) x :=
    ((R.contDiff.comp_contDiffOn hg).contDiffAt (hO.mem_nhds hx)).of_le (by simp)
  have hleft := mixed_carrier_slow_linear_jet_bound_of_apply
    L O hO f hf i ell M c hell hc x hx hM hL
  have hright := mixed_carrier_slow_linear_jet_bound_of_apply
    R O hO g hg i ell T 1 hell zero_le_one x hx hT hR
  rw [hfg, iteratedFDeriv_sub_apply hfL hgR]
  calc
    _ ≤ ell^i * (‖iteratedFDeriv ℝ i (L ∘ f) x‖ + ‖iteratedFDeriv ℝ i (R ∘ g) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hell i)
    _ = _ + _ := mul_add _ _ _
    _ ≤ _ := add_le_add hleft hright

private structure MixedCarrierForwardMapRep {U : Type*} {V : Type*} {Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : ℝ) (p : U → ℝ) (s : U → V → Y) : Prop where
  maps : ∃ (L : U →L[ℝ] Y) (R : V →L[ℝ] Y),
    (∀ u, p u ≤ K * ‖u‖) ∧ (∀ u, ‖L u‖ ≤ K * ‖u‖) ∧
    (∀ v, ‖R v‖ ≤ 1 * ‖v‖) ∧ ∀ u v, s u v = L u - R v

private theorem mixed_carrier_forward_jet_price_of_representation
    {D : Type*} {U : Type*} {V : Type*} {Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : ℝ} {p : U → ℝ} {s : U → V → Y} (rep : MixedCarrierForwardMapRep K p s)
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    (f : D → U) (hf : ContDiffOn ℝ ∞ f O) (b : D → V) (hb : ContDiffOn ℝ ∞ b O)
    (g : ℕ) (ell Δ P₀ P₁ B₁ : ℝ) (hell : 0 ≤ ell) (hK : 0 ≤ K)
    (hf₀ : ‖f x‖ ≤ 4 * P₀)
    (hfj : ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i f x‖ ≤ 4 * P₁ * Δ)
    (hbj : ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i b x‖ ≤ B₁ * Δ) :
    p (f x) ≤ 4 * K * P₀ ∧ ∀ i, 1 ≤ i → i ≤ g →
      ell^i * ‖iteratedFDeriv ℝ i (fun y => s (f y) (b y)) x‖ ≤ (4*K*P₁+B₁)*Δ := by
  obtain ⟨L, R, hp, hL, hR, hsplit⟩ := rep.maps
  constructor
  · exact (hp (f x)).trans ((mul_le_mul_of_nonneg_left hf₀ hK).trans_eq (by ring))
  · intro i hi hig
    calc
      _ ≤ K*(4*P₁*Δ) + 1*(B₁*Δ) :=
        mixed_carrier_difference_jet_price L R f b (fun y => s (f y) (b y))
          (fun y => hsplit (f y) (b y)) O hO hf hb x hx i ell (4*P₁*Δ) (B₁*Δ) K
          hell hK (hfj i hi hig) (hbj i hi hig) hL hR
      _ = _ := by ring

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem mixed_carrier_forward_symbol_maps
    {S : Type*} {n k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    MixedCarrierForwardMapRep
      (U := StrongDual ℝ (Eu n)) (V := S →L[ℝ] Eu k)
      (Y := (StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) →L[ℝ] StrongDual ℝ S) Kj
      (fun η => ‖coordinatePencilOperator j η (ContinuousLinearMap.id ℝ S)‖)
      (fun η d =>
        (coordinatePencilOperator j η (ContinuousLinearMap.id ℝ S)).comp
            (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
          (metricRowTranspose d).comp
            (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))) := by
  intro Kj
  constructor
  let T := contractionKernelCovectorOperator j.toLinearMap
  let Jread : StrongDual ℝ (Eu n) →L[ℝ] StrongDual ℝ (Eu n) →L[ℝ] StrongDual ℝ S :=
    (ContinuousLinearMap.precomp (StrongDual ℝ S) T).comp
      (ContinuousLinearMap.compL ℝ S (Eu n) ℝ)
  let fst : (StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) →L[ℝ] StrongDual ℝ (Eu n) :=
    ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))
  let snd : (StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) →L[ℝ] StrongDual ℝ (Eu k) :=
    ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))
  let Fp : StrongDual ℝ (Eu n) →L[ℝ] (StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) →L[ℝ] StrongDual ℝ S :=
    (ContinuousLinearMap.precomp (StrongDual ℝ S) fst).comp Jread
  let transpose : (S →L[ℝ] Eu k) →L[ℝ] StrongDual ℝ (Eu k) →L[ℝ] StrongDual ℝ S :=
    (ContinuousLinearMap.compL ℝ S (Eu k) ℝ).flip
  let Fb : (S →L[ℝ] Eu k) →L[ℝ] (StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k)) →L[ℝ] StrongDual ℝ S :=
    (ContinuousLinearMap.precomp (StrongDual ℝ S) snd).comp transpose
  have hfst : ‖fst‖ ≤ 1 := by
    apply fst.opNorm_le_bound zero_le_one
    intro v
    change ‖v.1‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact norm_fst_le v
  have hsnd : ‖snd‖ ≤ 1 := by
    apply snd.opNorm_le_bound zero_le_one
    intro v
    change ‖v.2‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact norm_snd_le v
  have hKj : 0 ≤ Kj := norm_nonneg T
  have hread (η : StrongDual ℝ (Eu n)) : ‖Jread η‖ ≤ Kj * ‖η‖ := by
    apply (Jread η).opNorm_le_bound (mul_nonneg hKj (norm_nonneg η))
    intro v
    change ‖η.comp (T v)‖ ≤ _
    calc
      ‖η.comp (T v)‖ ≤ ‖η‖ * ‖T v‖ := η.opNorm_comp_le _
      _ ≤ ‖η‖ * (Kj * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg η)
      _ = _ := by ring
  have hFp (η : StrongDual ℝ (Eu n)) : ‖Fp η‖ ≤ Kj * ‖η‖ := by
    change ‖(Jread η).comp fst‖ ≤ _
    exact ((Jread η).opNorm_comp_le fst).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hfst).trans (hread η))
  have htranspose (d : S →L[ℝ] Eu k) : ‖transpose d‖ ≤ ‖d‖ := by
    apply (transpose d).opNorm_le_bound (norm_nonneg _)
    intro e
    change ‖e.comp d‖ ≤ _
    exact (e.opNorm_comp_le d).trans_eq (mul_comm _ _)
  have hFb (d : S →L[ℝ] Eu k) : ‖Fb d‖ ≤ 1 * ‖d‖ := by
    change ‖(transpose d).comp snd‖ ≤ 1 * ‖d‖
    rw [one_mul]
    exact ((transpose d).opNorm_comp_le snd).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hsnd).trans (htranspose d))
  refine ⟨Fp, Fb, ?_, hFp, hFb, ?_⟩
  · intro η
    have hp : coordinatePencilOperator j η (ContinuousLinearMap.id ℝ S) = Jread η :=
      ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext (fun q => rfl))
    rw [hp]
    exact hread η
  · intro η d
    exact ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext (fun q => rfl))

/-- The two legs of the actual symbol are fixed linear functions of the frequency and the
physical row. This transports their weighted forward budgets on the same sample. -/
private theorem mixed_carrier_forward_symbol_prices_at
    {S : Type*} {n k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {Ω : Set (Eu n)} (hΩ : IsOpen Ω) {x : Eu n} (hx : x ∈ Ω)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (ξ : Eu n → StrongDual ℝ (Eu n)) (hξ : ContDiffOn ℝ ∞ ξ Ω)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B Ω)
    (g : ℕ) (ell Δ P₀ P₁ B₁ : ℝ) (hell : 0 ≤ ell)
    (hξ₀ : ‖ξ x‖ ≤ 4 * P₀)
    (hξj : ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i ξ x‖ ≤ 4 * P₁ * Δ)
    (hBj : ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i B x‖ ≤ B₁ * Δ) :
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    let A := fun y : Eu n =>
      (pencil y).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
        (metricRowTranspose (B y)).comp
          (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
    ‖pencil x‖ ≤ 4 * Kj * P₀ ∧
      ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ (4*Kj*P₁+B₁)*Δ := by
  intro Kj pencil A
  have priced := mixed_carrier_forward_jet_price_of_representation
    (mixed_carrier_forward_symbol_maps (k := k) j) hΩ hx ξ hξ B hB g ell Δ P₀ P₁ B₁ hell
    (norm_nonneg (contractionKernelCovectorOperator j.toLinearMap)) hξ₀ hξj hBj
  exact priced

end ForwardSymbolPrices

open Set in
/-- Localize the physical closed-row estimate at each observation point. -/
private theorem physical_shape_jets_of_local_row_bounds
    {D E W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q g : ℕ} {Ω Z : Set D} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (row : Fin q → D → E) (B : D → W)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (row i) Ω)
    (K ell R₀ Δ : ℝ) (hK : 0 ≤ K) (hell : 0 ≤ ell)
    (hprod : ∀ (U : Set D), IsOpen U → U ⊆ Ω → ∀ (r : ℕ) (b : ℝ),
      1 ≤ r → 0 ≤ b → ∀ R : Fin q → ℝ,
      (∀ i, ContDiffOn ℝ r (row i) U) →
      (∀ i, ∀ y ∈ U, b^(r-1) * ‖iteratedFDeriv ℝ r (row i) y‖ ≤ R i) →
      ContDiffOn ℝ r B U ∧ ∀ y ∈ U, b^(r-1) * ‖iteratedFDeriv ℝ r B y‖ ≤ K * ∑ i, R i)
    (hbudget : ∀ r, 1 ≤ r → r ≤ g → ∀ x ∈ Z,
      (∑ i, ell^r * ‖iteratedFDeriv ℝ r (row i) x‖) ≤ R₀ * Δ) :
    ContDiffOn ℝ ∞ B Ω ∧ ∀ r, 1 ≤ r → r ≤ g → ∀ x ∈ Z,
      ell^r * ‖iteratedFDeriv ℝ r B x‖ ≤ (K * R₀) * Δ := by
  classical
  constructor
  · apply contDiffOn_infty.mpr
    intro d
    have h := hprod Ω hΩ Subset.rfl (d+2) 0 (by omega) le_rfl (fun _ => 0)
      (fun i => contDiffOn_infty.mp (hrow i) (d+2)) (by
        intro i y hy
        simp [show d+2-1 = d+1 by omega])
    exact h.1.of_le (by exact_mod_cast (show d ≤ d+2 by omega))
  · intro r hr hrg x hx
    let N (i : Fin q) (y : D) := ‖iteratedFDeriv ℝ r (row i) y‖
    have hxΩ := hZ hx
    have hN (i : Fin q) : ContinuousAt (N i) x := by
      exact (((hrow i).contDiffAt (hΩ.mem_nhds hxΩ)).continuousAt_iteratedFDeriv
        (k := r) (by simp)).norm
    have hεbound (ε : ℝ) (hε : 0 < ε) :
        ‖iteratedFDeriv ℝ r B x‖ ≤ K * ∑ i, (N i x + ε) := by
      let W₀ := {y : D | y ∈ Ω ∧ ∀ i, N i y < N i x + ε}
      have hnear : ∀ᶠ y in 𝓝 x, ∀ i, N i y < N i x + ε :=
        Filter.eventually_all.mpr fun i => (hN i).eventually_lt continuousAt_const
          (lt_add_of_pos_right _ hε)
      have hxW : x ∈ interior W₀ := by
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [hΩ.mem_nhds hxΩ, hnear] with y hy hy'
        exact ⟨hy, hy'⟩
      have hWΩ : interior W₀ ⊆ Ω := fun y hy => (interior_subset hy : y ∈ W₀).1
      have h := hprod (interior W₀) isOpen_interior hWΩ r 1 hr zero_le_one
        (fun i => N i x + ε) (fun i => (contDiffOn_infty.mp (hrow i) r).mono hWΩ) (by
          intro i y hy
          simpa only [one_pow, one_mul, N] using
            ((interior_subset hy : y ∈ W₀).2 i).le)
      simpa only [one_pow, one_mul] using h.2 x hxW
    have hlimit : Tendsto (fun ε : ℝ => K * ∑ i, (N i x + ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (K * ∑ i, N i x)) := by
      have hc : Continuous (fun ε : ℝ => K * ∑ i, (N i x + ε)) := by fun_prop
      simpa only [add_zero] using
        (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    have hpoint : ‖iteratedFDeriv ℝ r B x‖ ≤ K * ∑ i, N i x := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hεbound ε hε
    calc
      ell^r * ‖iteratedFDeriv ℝ r B x‖ ≤ ell^r * (K * ∑ i, N i x) :=
        mul_le_mul_of_nonneg_left hpoint (pow_nonneg hell r)
      _ = K * (∑ i, ell^r * N i x) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ K * (R₀ * Δ) := mul_le_mul_of_nonneg_left (hbudget r hr hrg x hx) hK
      _ = (K * R₀) * Δ := (mul_assoc _ _ _).symm

/-- From the actual carrier phases and true projected Hessian rows, the two tangential and
normal coefficient pairs have a uniform slow-jet price on the sampled invertibility guard. -/
theorem mixed_integer_carrier_coefficients_slow_weighted_jets_of_physical_rows
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape : ℝ, 0 < Kshape ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V R_B T₀ F₀ E₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 ≤ R_B →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ →
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^g * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) g * b * T₀
    let Cnor := (2 : ℝ)^g * F₀ * ((2 : ℝ)^g * E₀ * Ctan)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : Eu n → Eu p) (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ g → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i CR x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i CI x‖ ≤ Ctan / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νR x‖ ≤ Cnor / Δ ∧
      ell^i * ‖iteratedFDeriv ℝ i νI x‖ ≤ Cnor / Δ := by
  classical
  obtain ⟨Kshape, hKs, hsource⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  refine ⟨Kshape, hKs, ?_⟩
  intro β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀ Kj K₀ M W U
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀, Kj]; positivity
  have hM : 0 ≤ M := by dsimp only [M, Kj]; positivity
  obtain ⟨Cadj, hCadj, hbox, hreserve⟩ :=
    mixed_integer_carrier_coefficients_slow_weighted_jets_of_pencil_reserve
      (ι := ι) (S := S) (p := p) (k := k) β u g K₀ V R_B M T₀ F₀ E₀
      hK₀ hV hR_B hM hT₀ hF₀ hE₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan Cnor ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hfast hm hφ hφ₀ hφ₁
    G μ H B TR TI frame strength hH hs hshape row hrow hrowj
    hTR hTI hframe hstrength i₀ c hchart ξ mixed pencil hdet hframeval hright hcost
  have hprod (O : Set (Eu n)) (hO : IsOpen O) (hOΩ : O ⊆ Ω)
      (r : ℕ) (b' : ℝ) (hr : 1 ≤ r) (hb' : 0 ≤ b') (R : Fin k → ℝ)
      (hreg : ∀ i, ContDiffOn ℝ r (row i) O)
      (hR : ∀ i, ∀ y ∈ O, b'^(r-1) * ‖iteratedFDeriv ℝ r (row i) y‖ ≤ R i) :
      ContDiffOn ℝ r B O ∧ ∀ y ∈ O,
        b'^(r-1) * ‖iteratedFDeriv ℝ r B y‖ ≤ Kshape * ∑ i, R i :=
    hsource k p r b' μ hr hb' O hO G frame strength B (fun y hy => hshape y (hOΩ hy)) R hreg hR
  obtain ⟨hB, hBj⟩ := physical_shape_jets_of_local_row_bounds (g := g) hΩ hZ
    row B hrow Kshape ell R₀ Δ hKs.le hell.le hprod hrowj
  obtain ⟨hξ, hξprice⟩ :=
    mixed_carrier_physical_phase_prices hΩ hZ m φ wavelength hw hfast hm hφ g hell hΔ hP₀ hP₁ hφ₀ hφ₁
  let A := fun y : Eu n =>
    (pencil y).comp (ContinuousLinearMap.fst ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k))) -
      (metricRowTranspose (B y)).comp
        (ContinuousLinearMap.snd ℝ (StrongDual ℝ (Eu n)) (StrongDual ℝ (Eu k)))
  have hprice (x : Eu n) (hx : x ∈ Z) :
      ‖pencil x‖ ≤ K₀ ∧ ∀ i, 1 ≤ i → i ≤ g → ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ M*Δ :=
    mixed_carrier_forward_symbol_prices_at hΩ (hZ hx) j ξ hξ B hB g ell Δ P₀ P₁
      (Kshape*R₀) hell.le (hξprice x hx).1 (hξprice x hx).2 (fun i hi hig => hBj i hi hig x hx)
  exact hreserve ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hφ j H B TR TI frame strength
    hH hB hs hTR hTI hframe hstrength i₀ c hchart hdet (fun x hx => (hprice x hx).1)
    hframeval hright (fun i hi hig x hx => (hprice x hx).2 i hi hig) hcost

/-- Bound one of the two physical envelopes using the literal Gram reconstruction of the
chart derivative. The normal field is added after scaling the reconstructed tangent field. -/
private theorem mixed_carrier_gram_packet_envelope_price
    {n p : ℕ} {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (G : Eu n → Eu p) (hG : ContDiffOn ℝ ∞ G Ω)
    (himm : ∀ y ∈ Ω, Function.Injective (fderiv ℝ G y))
    (N : ℕ) (ell cG G₀ μ w Δ Ctan Cnor : ℝ)
    (hell : 0 < ell) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hw : 0 ≤ w)
    (hΔ : 0 < Δ) (hCtan : 0 ≤ Ctan)
    (hreserve : ∀ y ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G y v‖^2)
    (hGj : ∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀)
    (C : Eu n → Eu n) (ν : Eu n → Eu p)
    (hC : ContDiffOn ℝ ∞ C Ω) (hν : ContDiffOn ℝ ∞ ν Ω)
    (hCj : ∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i C x‖ ≤ Ctan / Δ)
    (hνj : ∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i ν x‖ ≤ Cnor / Δ) :
    let Cgram := (2:ℝ)^N * G₀ * GlobalEmbedding.Continuation.slowInverseMajorant
      cG⁻¹ ((2:ℝ)^N * G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • C y) + ν y
    ContDiffOn ℝ ∞ P Ω ∧ ∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i P x‖ ≤ (|μ| * w*CT+Cnor)/Δ := by
  intro Cgram CT P
  let R := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y)
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hG.fderiv_of_isOpen hΩ (by simp)
  have hDFj (i : ℕ) (hi : i ≤ N) (x : Eu n) (hx : x ∈ Z) :
      ell^i * ‖iteratedFDeriv ℝ i (fderiv ℝ G) x‖ ≤ G₀ := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hGj i hi x hx
  obtain ⟨hR, hRj⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) Ω Z hΩ hZ hDF himm N ell cG G₀ hell hcG hG₀ hreserve hDFj
  have hCgram : 0 ≤ Cgram := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg
      (inv_nonneg.mpr hcG.le) (mul_nonneg (by positivity) (sq_nonneg G₀)) N)
  let tan := fun y : Eu n => R y (C y)
  have htan : ContDiffOn ℝ ∞ tan Ω := hR.clm_apply hC
  have hP : ContDiffOn ℝ ∞ P Ω := (hR.clm_apply (hC.const_smul (μ*w))).add hν
  have hsplit : P = (μ*w) • tan + ν := by
    funext y
    change R y ((μ*w) • C y) + ν y = (μ*w) • R y (C y) + ν y
    rw [map_smul]
  refine ⟨hP, ?_⟩
  intro i hi x hx
  have htj := scaled_clm_apply Ω hΩ R C hR hC i 0 ell Cgram (Ctan/Δ) hell.le
    (fun s hs => hRj s (hs.trans hi) x hx)
    (fun s hs => by simpa only [Nat.add_zero] using hCj s (hs.trans hi) x hx) (hZ hx)
  have htanb : ell^i * ‖iteratedFDeriv ℝ i tan x‖ ≤ CT/Δ := calc
    _ ≤ (2:ℝ)^i * Cgram * (Ctan/Δ) := by simpa only [Nat.add_zero] using htj
    _ ≤ (2:ℝ)^N * Cgram * (Ctan/Δ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hCgram)
        (div_nonneg hCtan hΔ.le)
    _ = CT/Δ := by dsimp only [CT]; ring
  have ht : ContDiffAt ℝ i tan x := (htan.contDiffAt (hΩ.mem_nhds (hZ hx))).of_le (by simp)
  have hn : ContDiffAt ℝ i ν x := (hν.contDiffAt (hΩ.mem_nhds (hZ hx))).of_le (by simp)
  have hm : ContDiffAt ℝ i ((μ*w) • tan) x := ht.const_smul (μ*w)
  rw [hsplit, iteratedFDeriv_add_apply hm hn, iteratedFDeriv_const_smul_apply ht]
  calc
    _ ≤ ell^i * (‖(μ*w) • iteratedFDeriv ℝ i tan x‖ + ‖iteratedFDeriv ℝ i ν x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hell.le i)
    _ = (|μ| * w) * (ell^i * ‖iteratedFDeriv ℝ i tan x‖) +
        ell^i * ‖iteratedFDeriv ℝ i ν x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      ring
    _ ≤ (|μ| * w) * (CT/Δ) + Cnor/Δ :=
      add_le_add (mul_le_mul_of_nonneg_left htanb (mul_nonneg (abs_nonneg _) hw)) (hνj i hi x hx)
    _ = _ := by ring

open GlobalEmbedding.Continuation in
/-- Normalize the observation scale in both fields before applying the Euclidean fast multiplier. -/
private theorem mixed_carrier_fast_trig_price
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {p : ℕ}
    (sine : Bool) (N : ℕ) (O : Set D) (hO : IsOpen O)
    (ψ : D → ℝ) (R : D → Eu p) (hψ : ContDiffOn ℝ ∞ ψ O) (hR : ContDiffOn ℝ ∞ R O)
    (x : D) (hx : x ∈ O) (w ell M K : ℝ) (hw : 0 < w) (hwℓ : w ≤ ell) (hK : 0 ≤ K)
    (hphase : ∀ i < N, ell^i * ‖iteratedFDeriv ℝ (i+1) ψ x‖ ≤ M)
    (hamp : ∀ i ≤ N, ell^i * ‖iteratedFDeriv ℝ i R x‖ ≤ K) :
    ∀ r ≤ N, w^r * ‖iteratedFDeriv ℝ r (actualTrigModulation sine ψ w R) x‖ ≤
      euclideanTargetCoordinateCost p * incrementsFastMultiplierConstant N M * K := by
  let e : D ≃L[ℝ] D := slowDilation w hw.ne'
  let x' := e.symm x
  let O' : Set D := e ⁻¹' O
  have hO' : IsOpen O' := hO.preimage e.continuous
  have hx' : x' ∈ O' := by
    change e (e.symm x) ∈ O
    simpa only [e.apply_symm_apply] using hx
  have hcenter : w • x' = x := e.apply_symm_apply x
  have hscale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : D → Y) (i : ℕ) :
      ‖iteratedFDeriv ℝ i (f ∘ e) x'‖ = w^i * ‖iteratedFDeriv ℝ i f x‖ := by
    change ‖iteratedFDeriv ℝ i (f ∘ slowDilation w hw.ne') x'‖ = _
    rw [norm_iteratedFDeriv_slowDilation f w hw i x', hcenter]
  let χ : D → ℝ := (w⁻¹ : ℝ) • (ψ ∘ e)
  have hψd : ContDiffOn ℝ ∞ (ψ ∘ e) O' := hψ.comp e.contDiff.contDiffOn (fun _ hy => hy)
  have hχ : ContDiffOn ℝ ∞ χ O' := ContDiffOn.const_smul w⁻¹ hψd
  have hRd : ContDiffOn ℝ ∞ (R ∘ e) O' := hR.comp e.contDiff.contDiffOn (fun _ hy => hy)
  have hχj (i : ℕ) (hi : i < N) :
      (1:ℝ)^i * ‖iteratedFDeriv ℝ (i+1) χ x'‖ ≤ M := by
    have hiψ : ContDiffAt ℝ (i+1 : ℕ) (ψ ∘ e) x' :=
      (contDiffOn_infty.mp hψd (i+1)).contDiffAt (hO'.mem_nhds hx')
    have h := iteratedFDeriv_const_smul_apply (a := w⁻¹) hiψ
    change (1:ℝ)^i * ‖iteratedFDeriv ℝ (i+1) ((w⁻¹ : ℝ) • (ψ ∘ e)) x'‖ ≤ M
    rw [one_pow, one_mul, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw.le),
      hscale ψ (i+1), pow_succ]
    calc
      _ = (w⁻¹ * w) * (w^i * ‖iteratedFDeriv ℝ (i+1) ψ x‖) := by ring
      _ = w^i * ‖iteratedFDeriv ℝ (i+1) ψ x‖ := by rw [inv_mul_cancel₀ hw.ne', one_mul]
      _ ≤ ell^i * ‖iteratedFDeriv ℝ (i+1) ψ x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hwℓ i) (norm_nonneg _)
      _ ≤ M := hphase i hi
  have hRj (i : ℕ) (hi : i ≤ N) :
      (1:ℝ)^i * ‖iteratedFDeriv ℝ i (R ∘ e) x'‖ ≤ K := by
    rw [one_pow, one_mul, hscale R i]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hwℓ i) (norm_nonneg _)).trans
      (hamp i hi)
  have hmod : actualTrigModulation sine χ 1 (R ∘ e) =
      (actualTrigModulation sine ψ w R) ∘ e := by
    funext y
    have hχy : χ y / 1 = ψ (e y) / w := by
      change (w⁻¹ * ψ (e y)) / 1 = ψ (e y) / w
      rw [div_one, div_eq_mul_inv, mul_comm w⁻¹]
    simp only [actualTrigModulation, Function.comp_apply, hχy]
  intro r hr
  have h := actualTrigModulation_weighted_jet_bound sine N r hr O' hO' χ (R ∘ e) hχ hRd
    x' hx' 1 1 M K zero_lt_one le_rfl le_rfl hK hχj hRj
  simpa only [one_pow, one_mul, hmod, hscale (actualTrigModulation sine ψ w R) r] using h

open GlobalEmbedding.Continuation in
/-- The two real fields are sums of fast modulations of the same two Euclidean envelopes. -/
private theorem mixed_carrier_real_position_prices
    {ι : Type*} {n p : ℕ} {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) {w ell Δ P₀ P₁ : ℝ}
    (hw : 0 < w) (hwℓ : w ≤ ell) (hell : 0 < ell) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    (N : ℕ) (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hval : ∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀)
    (hjet : ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ)
    (P Q : Eu n → Eu p) (hP : ContDiffOn ℝ ∞ P Ω) (hQ : ContDiffOn ℝ ∞ Q Ω)
    (K : ℝ) (hK : 0 ≤ K)
    (hPj : ∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i P x‖ ≤ K)
    (hQj : ∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i Q x‖ ≤ K) :
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let C := euclideanTargetCoordinateCost p * incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ContDiffOn ℝ ∞ UR Ω ∧ ContDiffOn ℝ ∞ UI Ω ∧ ∀ i ≤ N, ∀ x ∈ Z,
      w^i * ‖iteratedFDeriv ℝ i UR x‖ ≤ 2*C*K ∧ w^i * ‖iteratedFDeriv ℝ i UI x‖ ≤ 2*C*K := by
  classical
  intro a UR UI C
  let coeff (l : ι) := (m l : ℝ) * (w / wavelength l)
  let ψ := fun y : Eu n => ∑ l ∈ m.support, coeff l • φ l y
  let ξ := fun y : Eu n => ∑ l ∈ m.support, coeff l • fderiv ℝ (φ l) y
  have hψ : ContDiffOn ℝ ∞ ψ Ω := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro l hl
    exact ContDiffAt.const_smul _ ((hφ l hl y hy).contDiffAt (hΩ.mem_nhds hy))
  have hDf (y : Eu n) (hy : y ∈ Ω) : fderiv ℝ ψ y = ξ y := by
    have hD : HasFDerivAt ψ (ξ y) y := by
      apply HasFDerivAt.fun_sum
      intro l hl
      exact (((hφ l hl y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.const_smul (coeff l)
    exact hD.fderiv
  have price := (mixed_carrier_physical_phase_prices hΩ hZ m φ wavelength hw hfast hm hφ N
    hell hΔ hP₀ hP₁ hval hjet).2
  have hphase (x : Eu n) (hx : x ∈ Z) (i : ℕ) (hi : i < N) :
      ell^i * ‖iteratedFDeriv ℝ (i+1) ψ x‖ ≤ 4*max P₀ P₁ := by
    have hg : fderiv ℝ ψ =ᶠ[𝓝 x] ξ := by
      filter_upwards [hΩ.mem_nhds (hZ hx)] with y hy
      exact hDf y hy
    rw [← norm_iteratedFDeriv_fderiv, (hg.iteratedFDeriv ℝ i).eq_of_nhds]
    cases i with
    | zero =>
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      exact (price x hx).1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    | succ i =>
      exact ((price x hx).2 _ (Nat.succ_le_succ (Nat.zero_le i)) hi.le).trans
        ((mul_le_of_le_one_right (mul_nonneg (by norm_num) hP₁) hΔ₁).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  have hψdiv (y : Eu n) :
      ψ y / w = ∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l := by
    simp only [ψ, Finset.sum_div, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    apply (div_eq_iff hw.ne').mpr
    simp only [coeff, div_eq_mul_inv]
    ring
  have ha (y : Eu n) : a y = Complex.exp (((ψ y / w : ℝ) : ℂ) * Complex.I) := by
    rw [hψdiv, mul_comm _ Complex.I]
    exact congrFun (integer_carrier_product_eq_exp m φ wavelength) y
  have har (y : Eu n) : (a y).re = Real.cos (ψ y / w) :=
    (congrArg Complex.re (ha y)).trans (Complex.exp_ofReal_mul_I_re _)
  have hai (y : Eu n) : (a y).im = Real.sin (ψ y / w) :=
    (congrArg Complex.im (ha y)).trans (Complex.exp_ofReal_mul_I_im _)
  let modulate := fun (s : Bool) (R : Eu n → Eu p) => actualTrigModulation s ψ w R
  have hr : UR = modulate false P - modulate true Q := by
    funext y
    ext i
    change (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re =
      Real.cos (ψ y / w) * P y i - Real.sin (ψ y / w) * Q y i
    simp [Complex.mul_re, Complex.mul_im, har, hai]
  have hi : UI = modulate false Q + modulate true P := by
    funext y
    ext i
    change (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im =
      Real.cos (ψ y / w) * Q y i + Real.sin (ψ y / w) * P y i
    simp [Complex.mul_re, Complex.mul_im, har, hai]
  have hs (s : Bool) (R : Eu n → Eu p) (hR : ContDiffOn ℝ ∞ R Ω) :
      ContDiffOn ℝ ∞ (modulate s R) Ω := actualTrigModulation_contDiffOn s ψ w R Ω hψ hR
  rw [hr, hi]
  refine ⟨(hs false P hP).sub (hs true Q hQ), (hs false Q hQ).add (hs true P hP), ?_⟩
  intro i hi x hx
  have reg (s : Bool) (R : Eu n → Eu p) (hR : ContDiffOn ℝ ∞ R Ω) :
      ContDiffAt ℝ i (modulate s R) x :=
    (contDiffOn_infty.mp (hs s R hR) i).contDiffAt (hΩ.mem_nhds (hZ hx))
  have bound (s : Bool) (R : Eu n → Eu p) (hR : ContDiffOn ℝ ∞ R Ω)
      (hj : ∀ d ≤ N, ∀ y ∈ Z, ell^d * ‖iteratedFDeriv ℝ d R y‖ ≤ K) :
      w^i * ‖iteratedFDeriv ℝ i (modulate s R) x‖ ≤ C*K :=
    mixed_carrier_fast_trig_price s N Ω hΩ ψ R hψ hR x (hZ hx) w ell (4*max P₀ P₁) K
      hw hwℓ hK (hphase x hx) (fun d hd => hj d hd x hx) i hi
  rw [iteratedFDeriv_sub_apply (reg false P hP) (reg true Q hQ),
    iteratedFDeriv_add_apply (reg false Q hQ) (reg true P hP)]
  constructor
  · calc
      _ ≤ w^i * (‖iteratedFDeriv ℝ i (modulate false P) x‖ +
          ‖iteratedFDeriv ℝ i (modulate true Q) x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hw.le i)
      _ = _ + _ := mul_add _ _ _
      _ ≤ C*K + C*K := add_le_add (bound false P hP hPj) (bound true Q hQ hQj)
      _ = _ := by ring
  · calc
      _ ≤ w^i * (‖iteratedFDeriv ℝ i (modulate false Q) x‖ +
          ‖iteratedFDeriv ℝ i (modulate true P) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hw.le i)
      _ = _ + _ := mul_add _ _ _
      _ ≤ C*K + C*K := add_le_add (bound false Q hQ hQj) (bound true P hP hPj)
      _ = _ := by ring

/-- Sampled slow envelope and fast position and velocity bounds for the physical packet. -/
theorem mixed_integer_carrier_physical_packet_weighted_position_velocity
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape : ℝ, 0 < Kshape ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 ≤ R_B →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : Eu n → Eu p) (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    ContDiffOn ℝ ∞ G Ω → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let Epacket := |μ| * w * CT + Cnor
    ContDiffOn ℝ ∞ P Ω ∧ ContDiffOn ℝ ∞ Q Ω ∧
      ContDiffOn ℝ ∞ UR Ω ∧ ContDiffOn ℝ ∞ UI Ω ∧
      (∀ i ≤ N, ∀ x ∈ Z,
        ell^i * ‖iteratedFDeriv ℝ i P x‖ ≤ Epacket / Δ ∧
        ell^i * ‖iteratedFDeriv ℝ i Q x‖ ≤ Epacket / Δ ∧
        w^i * ‖iteratedFDeriv ℝ i UR x‖ ≤ Cfast*Epacket / Δ ∧
        w^i * ‖iteratedFDeriv ℝ i UI x‖ ≤ Cfast*Epacket / Δ) ∧
      ∀ i ≤ g, ∀ x ∈ Z,
        w^i * ‖iteratedFDeriv ℝ i (fderiv ℝ UR) x‖ ≤ Cfast*Epacket / (w*Δ) ∧
        w^i * ‖iteratedFDeriv ℝ i (fderiv ℝ UI) x‖ ≤ Cfast*Epacket / (w*Δ) := by
  classical
  obtain ⟨Kshape, hKs, hrows⟩ :=
    mixed_integer_carrier_coefficients_slow_weighted_jets_of_physical_rows
      (ι := ι) (J := J) (F := F) (p := p) (k := k) j
  refine ⟨Kshape, hKs, ?_⟩
  intro β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀
    hcG hG₀ N Kj K₀ M W U
  obtain ⟨Cadj, hCadj, hbox, hphys⟩ :=
    hrows β u N P₀ P₁ R₀ V R_B T₀ F₀ E₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ G μ H B TR TI frame strength hG himm hreserve hGj
    hH hs hshape row hrow hrowj hTR hTI hframe hstrength i₀ c hchart ξ mixed pencil
    hdet hframeval hright hcost solve cR cI eR eI CR CI νR νI a P Q UR UI Epacket
  have hcoeff := hphys ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hfast hm
    hφ hφ₀ hφ₁ G μ H B TR TI frame strength hH hs hshape hrow hrowj hTR hTI
    hframe hstrength i₀ c hchart hdet hframeval hright hcost
  obtain ⟨Kreg, _, hBsrc⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  have hB : ContDiffOn ℝ ∞ B Ω := by
    apply contDiffOn_infty.mpr
    intro d
    have h := hBsrc k p (d+2) 0 μ (by omega) le_rfl Ω hΩ G frame strength B hshape
      (fun _ => 0) (fun i => contDiffOn_infty.mp (hrow i) (d+2)) (by
        intro i y hy
        simp [show d+2-1 = d+1 by omega])
    exact h.1.of_le (by exact_mod_cast (show d ≤ d+2 by omega))
  let mat (x : Eu n) : Matrix J J ℝ := fun i l => pencil x (β l) (c.inclusion x (u i))
  have hmixed (x : Eu n) (hx : x ∈ Ω) : Function.Bijective (mixed x) := by
    apply bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv x (hchart hx)) (mixed x)
    have heq : (fun i l => mixed x (β l) (c.fiberEquiv x (hchart hx) (u i)) :
        Matrix J J ℝ) = mat x := by
      funext i l
      change mixedStressCovector j (ξ x) (β l) (c.fiberEquiv x (hchart hx) (u i) : S) =
        mixedStressCovector j (ξ x) (β l) (c.inclusion x (u i))
      rw [c.inclusion_eq x (hchart hx) (u i)]
    rw [heq]
    exact abs_pos.mp (hΔ.trans_le (hdet x hx))
  have hfield (x : Eu n) (hx : x ∈ Ω) (d : ℕ) :
      ContDiffAt ℝ d CR x ∧ ContDiffAt ℝ d CI x ∧
        ContDiffAt ℝ d νR x ∧ ContDiffAt ℝ d νI x := by
    have hΩx := hΩ.mem_nhds hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩx
    exact mixed_integer_carrier_coefficients_contDiffAt d x m φ wavelength w
      (fun l hl => contDiffAt_infty.mp ((hφ l hl x hx).contDiffAt hΩx) (d+1))
      j H (hmem.mono fun y hy => hH y hy) B (contDiffAt_infty.mp ((hB x hx).contDiffAt hΩx) d)
      (hmem.mono fun y hy => hs y hy) TR TI (contDiffAt_infty.mp ((hTR x hx).contDiffAt hΩx) d)
      (contDiffAt_infty.mp ((hTI x hx).contDiffAt hΩx) d) frame strength
      (contDiffAt_infty.mp ((hframe x hx).contDiffAt hΩx) d)
      (contDiffAt_infty.mp ((hstrength x hx).contDiffAt hΩx) d) (hmem.mono fun y hy => hmixed y hy)
  have hCR : ContDiffOn ℝ ∞ CR Ω := fun y hy =>
    (contDiffAt_infty.mpr (fun d => (hfield y hy d).1)).contDiffWithinAt
  have hCI : ContDiffOn ℝ ∞ CI Ω := fun y hy =>
    (contDiffAt_infty.mpr (fun d => (hfield y hy d).2.1)).contDiffWithinAt
  have hνR : ContDiffOn ℝ ∞ νR Ω := fun y hy =>
    (contDiffAt_infty.mpr (fun d => (hfield y hy d).2.2.1)).contDiffWithinAt
  have hνI : ContDiffOn ℝ ∞ νI Ω := fun y hy =>
    (contDiffAt_infty.mpr (fun d => (hfield y hy d).2.2.2)).contDiffWithinAt
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => norm_nonneg (β i))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hb : 0 ≤ b := hL.trans (le_max_left _ _)
  have hM : 0 ≤ M := by dsimp only [M, Kj]; positivity
  have hmaj := GlobalEmbedding.Continuation.slowInverseMajorant_nonneg zero_le_one (mul_nonneg hb hM) N
  have hCtan : 0 ≤ Ctan := by dsimp only [Ctan]; positivity
  have hCnor : 0 ≤ Cnor := by dsimp only [Cnor]; positivity
  have hcgmaj := GlobalEmbedding.Continuation.slowInverseMajorant_nonneg
    (inv_nonneg.mpr hcG.le) (mul_nonneg (show (0:ℝ) ≤ 2^N by positivity) (sq_nonneg G₀)) N
  have hCgram : 0 ≤ Cgram := by dsimp only [Cgram]; positivity
  have hCT : 0 ≤ CT := by dsimp only [CT]; positivity
  have hEpacket : 0 ≤ Epacket := by dsimp only [Epacket]; positivity
  obtain ⟨hP, hPj⟩ := mixed_carrier_gram_packet_envelope_price hΩ hZ G hG himm
    N ell cG G₀ μ w Δ Ctan Cnor hell hcG hG₀ hw.le hΔ hCtan hreserve hGj
    CR νR hCR hνR (fun i hi x hx => (hcoeff i hi x hx).1)
    (fun i hi x hx => (hcoeff i hi x hx).2.2.1)
  obtain ⟨hQ, hQj⟩ := mixed_carrier_gram_packet_envelope_price hΩ hZ G hG himm
    N ell cG G₀ μ w Δ Ctan Cnor hell hcG hG₀ hw.le hΔ hCtan hreserve hGj
    CI νI hCI hνI (fun i hi x hx => (hcoeff i hi x hx).2.1)
    (fun i hi x hx => (hcoeff i hi x hx).2.2.2)
  obtain ⟨hUR, hUI, hMod⟩ := mixed_carrier_real_position_prices hΩ hZ m φ wavelength
    hw hwℓ hell hΔ hΔ₁ hfast hm hφ N hP₀ hP₁ hφ₀ hφ₁ P Q hP hQ
    (Epacket/Δ) (div_nonneg hEpacket hΔ.le) hPj hQj
  have hscale : 2 * (GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      incrementsFastMultiplierConstant N (4 * max P₀ P₁)) * (Epacket / Δ) = Cfast*Epacket/Δ := by
    dsimp only [Cfast]
    ring
  have hposition (i : ℕ) (hi : i ≤ N) (x : Eu n) (hx : x ∈ Z) :
      w^i * ‖iteratedFDeriv ℝ i UR x‖ ≤ Cfast*Epacket/Δ ∧
      w^i * ‖iteratedFDeriv ℝ i UI x‖ ≤ Cfast*Epacket/Δ :=
    ⟨(hMod i hi x hx).1.trans_eq hscale, (hMod i hi x hx).2.trans_eq hscale⟩
  refine ⟨hP, hQ, hUR, hUI, fun i hi x hx =>
    ⟨hPj i hi x hx, hQj i hi x hx, hposition i hi x hx⟩, ?_⟩
  intro i hi x hx
  have hj := hposition (i+1) (Nat.succ_le_succ hi) x hx
  have velocity (U' : Eu n → Eu p)
      (hj' : w^(i+1) * ‖iteratedFDeriv ℝ (i+1) U' x‖ ≤ Cfast*Epacket/Δ) :
      w^i * ‖iteratedFDeriv ℝ i (fderiv ℝ U') x‖ ≤ Cfast*Epacket/(w*Δ) := by
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ ≤ (Cfast*Epacket/Δ)/w := (le_div_iff₀ hw).mpr (by
        calc
          _ = w^(i+1) * ‖iteratedFDeriv ℝ (i+1) U' x‖ := by rw [pow_succ]; ring
          _ ≤ _ := hj')
      _ = _ := by ring
  exact ⟨velocity UR hj.1, velocity UI hj.2⟩

section ActualConnectionPrice

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open GlobalEmbedding.Continuation in
/-- The scalar connection correction in the physical metric formula, on the same
open chart and with quantitative estimates only on its prescribed samples. -/
private theorem mixed_carrier_actual_connection_LC_price
    {n p : ℕ} {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (G : Eu n → Eu p) (hG : ContDiffOn ℝ ∞ G Ω)
    (himm : ∀ y ∈ Ω, Function.Injective (fderiv ℝ G y))
    (g : ℕ) (ell cG G₀ Δ Ctan : ℝ)
    (hell : 0 < ell) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hΔ : 0 < Δ) (hCtan : 0 ≤ Ctan)
    (hreserve : ∀ y ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G y v‖^2)
    (hGj : ∀ i ≤ g+1, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀)
    (C : Eu n → Eu n) (hC : ContDiffOn ℝ ∞ C Ω)
    (hCj : ∀ i ≤ g+1, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i C x‖ ≤ Ctan/Δ)
    (v z : Eu n) :
    let Γ := fun y : Eu n =>
      let A := fderiv ℝ G y
      (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ G) y v z))
    let L := fun y : Eu n => inner ℝ (fderiv ℝ C y v) z + inner ℝ (fderiv ℝ C y z) v -
      2 * inner ℝ (Γ y) (C y)
    ContDiffOn ℝ ∞ L Ω ∧ ∀ i ≤ g, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i L x‖ ≤
      (2 * (1+(2:ℝ)^g*actualConnectionSlowConstant g cG G₀ G₀)*Ctan)/(ell*Δ)*‖v‖*‖z‖ := by
  intro Γ L
  let A := fderiv ℝ G
  let H := fderiv ℝ A
  let B := actualConnectionFromJets A H
  let K := actualConnectionSlowConstant g cG G₀ G₀
  have hK : 0 ≤ K := actualConnectionSlowConstant_nonneg g hcG hG₀ hG₀
  have hA : ContDiffOn ℝ ∞ A Ω := hG.fderiv_of_isOpen hΩ (by simp)
  have hH : ContDiffOn ℝ ∞ H Ω := hA.fderiv_of_isOpen hΩ (by simp)
  have hAj (i : ℕ) (hi : i ≤ g) (x : Eu n) (hx : x ∈ Z) :
      ell^i * ‖iteratedFDeriv ℝ i A x‖ ≤ G₀ := by
    simpa only [A, norm_iteratedFDeriv_fderiv] using hGj i (Nat.le_succ_of_le hi) x hx
  have hHj (i : ℕ) (hi : i ≤ g) (x : Eu n) (hx : x ∈ Z) :
      ell^(i+1) * ‖iteratedFDeriv ℝ i H x‖ ≤ G₀ := by
    simpa only [H, A, norm_iteratedFDeriv_fderiv] using hGj (i+1) (Nat.succ_le_succ hi) x hx
  obtain ⟨hB, hBj⟩ := actualConnectionFromJets_shift_one_jets_on_samples A H Ω Z hΩ hZ hA hH
    himm g ell cG G₀ G₀ hell hcG hG₀ hG₀ hreserve hAj hHj
  have unshift {i : ℕ} {d t : ℝ} (h : ell^(i+1) * d ≤ t) : ell^i * d ≤ t/ell :=
    (le_div_iff₀ hell).2 (by simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h)
  let ev : (Eu n →L[ℝ] Eu n →L[ℝ] Eu n) →L[ℝ] Eu n :=
    (ContinuousLinearMap.apply ℝ (Eu n) z).comp (ContinuousLinearMap.apply ℝ (Eu n →L[ℝ] Eu n) v)
  have hΓeq : Γ = ev ∘ B := rfl
  have hev (T : Eu n →L[ℝ] Eu n →L[ℝ] Eu n) :
      ‖T v z‖ ≤ ‖v‖*‖z‖*‖T‖ := by
    calc
      _ ≤ ‖T v‖*‖z‖ := (T v).le_opNorm z
      _ ≤ (‖T‖*‖v‖)*‖z‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have hΓ : ContDiffOn ℝ ∞ Γ Ω := by
    rw [hΓeq]
    exact ev.contDiff.comp_contDiffOn hB
  have hΓj (i : ℕ) (hi : i ≤ g) (x : Eu n) (hx : x ∈ Z) :
      ell^i * ‖iteratedFDeriv ℝ i Γ x‖ ≤ ‖v‖*‖z‖*(K/ell) := by
    rw [hΓeq]
    exact mixed_carrier_slow_linear_jet_bound_of_apply ev Ω hΩ B hB i ell (K/ell)
      (‖v‖*‖z‖) hell.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) x (hZ hx)
      (unshift (hBj i hi x hx)) hev
  let dc := fderiv ℝ C
  have hdc : ContDiffOn ℝ ∞ dc Ω := hC.fderiv_of_isOpen hΩ (by simp)
  let read (u w : Eu n) : (Eu n →L[ℝ] Eu n) →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Eu n)).flip w).comp (ContinuousLinearMap.apply ℝ (Eu n) u)
  let D (u w : Eu n) := read u w ∘ dc
  have hD (u w : Eu n) : ContDiffOn ℝ ∞ (D u w) Ω := (read u w).contDiff.comp_contDiffOn hdc
  have hDj (u w : Eu n) (i : ℕ) (hi : i ≤ g) (x : Eu n) (hx : x ∈ Z) :
      ell^i * ‖iteratedFDeriv ℝ i (D u w) x‖ ≤ ‖u‖*‖w‖*(Ctan/Δ/ell) := by
    have hread : ‖read u w‖ ≤ ‖u‖*‖w‖ := by
      refine (read u w).opNorm_le_bound (by positivity) (fun T => ?_)
      change ‖inner ℝ (T u) w‖ ≤ ‖u‖*‖w‖*‖T‖
      calc
        _ ≤ ‖T u‖*‖w‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖*‖u‖)*‖w‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
        _ = _ := by ring
    have hdj : ell^(i+1) * ‖iteratedFDeriv ℝ i dc x‖ ≤ Ctan/Δ := by
      simpa only [dc, norm_iteratedFDeriv_fderiv] using hCj (i+1) (Nat.succ_le_succ hi) x hx
    exact (slow_linear_jet_bound (read u w) Ω hΩ dc hdc i ell (Ctan/Δ/ell) hell.le x
      (hZ hx) (unshift hdj)).trans
      (mul_le_mul_of_nonneg_right hread (div_nonneg (div_nonneg hCtan hΔ.le) hell.le))
  let J := fun y => inner ℝ (Γ y) (C y)
  have hJ : ContDiffOn ℝ ∞ J Ω :=
    ((innerSL ℝ (E := Eu n)).contDiff.comp_contDiffOn hΓ).clm_apply hC
  have hJj (i : ℕ) (hi : i ≤ g) (x : Eu n) (hx : x ∈ Z) :
      ell^i * ‖iteratedFDeriv ℝ i J x‖ ≤ (2:ℝ)^g*(‖v‖*‖z‖*(K/ell))*(Ctan/Δ) := by
    let b := ‖v‖*‖z‖*(K/ell)
    have hb : 0 ≤ b := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (div_nonneg hK hell.le)
    have hj := slow_bilinear_jet_bound (innerSL ℝ (E := Eu n)) (norm_innerSL_le ℝ) Ω hΩ Γ C
      hΓ hC i ell b (Ctan/Δ) hell.le hb x (hZ hx)
      (fun a ha => hΓj a (ha.trans hi) x hx)
      (fun a ha => hCj a (Nat.le_succ_of_le (ha.trans hi)) x hx)
    exact hj.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hb)
      (div_nonneg hCtan hΔ.le))
  have heq : L = (D v z + D z v) - (2:ℝ) • J := rfl
  rw [heq]
  refine ⟨((hD v z).add (hD z v)).sub (hJ.const_smul (2:ℝ)), ?_⟩
  intro i hi x hx
  have hxΩ := hΩ.mem_nhds (hZ hx)
  have h₁ := (contDiffOn_infty.mp (hD v z) i).contDiffAt hxΩ
  have h₂ := (contDiffOn_infty.mp (hD z v) i).contDiffAt hxΩ
  have h₃ := (contDiffOn_infty.mp hJ i).contDiffAt hxΩ
  have hsum : ContDiffAt ℝ i (D v z + D z v) x := h₁.add h₂
  have htwo : ContDiffAt ℝ i ((2:ℝ) • J) x := h₃.const_smul (2:ℝ)
  rw [iteratedFDeriv_sub_apply hsum htwo,
    iteratedFDeriv_add_apply h₁ h₂, iteratedFDeriv_const_smul_apply h₃]
  let U := iteratedFDeriv ℝ i (D v z) x
  let V := iteratedFDeriv ℝ i (D z v) x
  let W := iteratedFDeriv ℝ i J x
  calc
    ell^i * ‖(U+V) - (2:ℝ) • W‖ ≤ ell^i * (‖U‖ + ‖V‖ + ‖(2:ℝ) • W‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le U V) (le_refl ‖(2:ℝ) • W‖))) (pow_nonneg hell.le i)
    _ = ell^i*‖U‖ + ell^i*‖V‖ + 2*(ell^i*‖W‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ ≤ ‖v‖*‖z‖*(Ctan/Δ/ell) + ‖z‖*‖v‖*(Ctan/Δ/ell) +
        2*((2:ℝ)^g*(‖v‖*‖z‖*(K/ell))*(Ctan/Δ)) :=
      add_le_add (add_le_add (hDj v z i hi x hx) (hDj z v i hi x hx))
        (mul_le_mul_of_nonneg_left (hJj i hi x hx) (by norm_num))
    _ = _ := by
      simp only [K, div_eq_mul_inv, mul_inv_rev]
      ring

end ActualConnectionPrice

open GlobalEmbedding.Continuation in
/-- Both real components of the transport error use the same integer carrier and the same
two scalar amplitudes. Their sampled jet bounds are measured at the carrier width. -/
private theorem mixed_carrier_transport_re_im_prices
    {ι : Type*} {n : ℕ} {Ω Z : Set (Eu n)} (hΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) {w ell Δ P₀ P₁ : ℝ}
    (hw : 0 < w) (hwℓ : w ≤ ell) (hell : 0 < ell) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    (g : ℕ) (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hval : ∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀)
    (hjet : ∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ)
    (LR LI : Eu n → ℝ) (hLR : ContDiffOn ℝ ∞ LR Ω) (hLI : ContDiffOn ℝ ∞ LI Ω)
    (T : ℝ) (hT : 0 ≤ T) (v z : Eu n)
    (hslow : ∀ i ≤ g, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i LR x‖ ≤ T/(ell*Δ)*‖v‖*‖z‖ ∧
      ell^i * ‖iteratedFDeriv ℝ i LI x‖ ≤ T/(ell*Δ)*‖v‖*‖z‖) :
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let ER := fun y : Eu n => w * (a y * ((LR y : ℂ) + Complex.I * (LI y : ℂ))).re
    let EI := fun y : Eu n => w * (a y * ((LR y : ℂ) + Complex.I * (LI y : ℂ))).im
    let Cf := (2 * euclideanTargetCoordinateCost 1 *
      incrementsFastMultiplierConstant g (4 * max P₀ P₁)) * w * T / (ell*Δ) * ‖v‖ * ‖z‖
    ContDiffOn ℝ ∞ ER Ω ∧ ContDiffOn ℝ ∞ EI Ω ∧
      ∀ i ≤ g, ∀ x ∈ Z,
        w^i * ‖iteratedFDeriv ℝ i ER x‖ ≤ Cf ∧ w^i * ‖iteratedFDeriv ℝ i EI x‖ ≤ Cf := by
  classical
  intro a ER EI Cf
  let e : ℝ ≃ₗᵢ[ℝ] Eu 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let lift := e.toContinuousLinearEquiv.toContinuousLinearMap
  let read : Eu 1 →L[ℝ] ℝ := w • PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1)
  have hlift (t : ℝ) (i : Fin 1) : lift t i = t :=
    OrthonormalBasis.singleton_repr t i
  have hLn : ‖lift‖ ≤ 1 := by
    apply lift.opNorm_le_bound zero_le_one
    intro t
    change ‖e t‖ ≤ 1 * ‖t‖
    rw [e.norm_map, one_mul]
  have hRn : ‖read‖ ≤ w := by
    apply read.opNorm_le_bound hw.le
    intro b
    change ‖w * b (0 : Fin 1)‖ ≤ w * ‖b‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le b 0) hw.le
  let K := T/(ell*Δ)*‖v‖*‖z‖
  let C := euclideanTargetCoordinateCost 1 * incrementsFastMultiplierConstant g (4 * max P₀ P₁)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have lift_jet (f : Eu n → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (i : ℕ) (x : Eu n)
      (hx : x ∈ Z) (hb : ell^i * ‖iteratedFDeriv ℝ i f x‖ ≤ K) :
      ell^i * ‖iteratedFDeriv ℝ i (lift ∘ f) x‖ ≤ K :=
    (slow_linear_jet_bound lift Ω hΩ f hf i ell K hell.le x (hZ hx) hb).trans
      (mul_le_of_le_one_left hK hLn)
  let FR : Eu n → Eu 1 := fun y => WithLp.toLp 2 (fun i : Fin 1 =>
    (a y * ((lift (LR y) i : ℂ) + Complex.I * (lift (LI y) i : ℂ))).re)
  let FI : Eu n → Eu 1 := fun y => WithLp.toLp 2 (fun i : Fin 1 =>
    (a y * ((lift (LR y) i : ℂ) + Complex.I * (lift (LI y) i : ℂ))).im)
  obtain ⟨hFR, hFI, hmod⟩ := mixed_carrier_real_position_prices hΩ hZ m φ wavelength
    hw hwℓ hell hΔ hΔ₁ hfast hm hφ g hP₀ hP₁ hval hjet (lift ∘ LR) (lift ∘ LI)
    (lift.contDiff.comp_contDiffOn hLR) (lift.contDiff.comp_contDiffOn hLI) K hK
    (fun i hi x hx => lift_jet LR hLR i x hx (hslow i hi x hx).1)
    (fun i hi x hx => lift_jet LI hLI i x hx (hslow i hi x hx).2)
  have hER : ER = read ∘ FR := by
    funext y
    change w * (a y * ((LR y : ℂ) + Complex.I * (LI y : ℂ))).re =
      w * (a y * ((lift (LR y) 0 : ℂ) + Complex.I * (lift (LI y) 0 : ℂ))).re
    simp only [hlift]
  have hEI : EI = read ∘ FI := by
    funext y
    change w * (a y * ((LR y : ℂ) + Complex.I * (LI y : ℂ))).im =
      w * (a y * ((lift (LR y) 0 : ℂ) + Complex.I * (lift (LI y) 0 : ℂ))).im
    simp only [hlift]
  rw [hER, hEI]
  refine ⟨read.contDiff.comp_contDiffOn hFR, read.contDiff.comp_contDiffOn hFI, ?_⟩
  intro i hi x hx
  have estimate (f : Eu n → Eu 1) (hf : ContDiffOn ℝ ∞ f Ω)
      (hb : w^i * ‖iteratedFDeriv ℝ i f x‖ ≤ 2*C*K) :
      w^i * ‖iteratedFDeriv ℝ i (read ∘ f) x‖ ≤ Cf := by
    have hpos := (mul_nonneg (pow_nonneg hw.le i) (norm_nonneg _)).trans hb
    calc
      _ ≤ ‖read‖ * (2*C*K) := slow_linear_jet_bound read Ω hΩ f hf i w (2*C*K) hw.le x (hZ hx) hb
      _ ≤ w * (2*C*K) := mul_le_mul_of_nonneg_right hRn hpos
      _ = Cf := by dsimp only [C, K, Cf]; ring
  exact ⟨estimate FR hFR (hmod i hi x hx).1, estimate FI hFI (hmod i hi x hx).2⟩

/-- The connection coefficients, modulation and transported real and imaginary errors
of one physical packet, with a supplied form for the final sampling-width estimate. -/
abbrev PhysicalPacketTransportEstimate
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (estimate : ℕ → ℝ → ℝ → Set (Eu n) → (Eu n → ℝ) → (Eu n → ℝ) → Prop) : Prop :=
    ∃ Kshape : ℝ, 0 < Kshape ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 ≤ R_B →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let CΓ := GlobalEmbedding.Continuation.actualConnectionSlowConstant g cG G₀ G₀
    let Ct := 2 * (1 + (2:ℝ)^g * CΓ) * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost 1 *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant g (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : Eu n → Eu p) (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    ContDiffOn ℝ ∞ G Ω → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    ∀ v z : Eu n,
    let Γ := fun y : Eu n =>
      let A := fderiv ℝ G y
      (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ G) y v z))
    let L := fun (C : Eu n → Eu n) (y : Eu n) =>
      inner ℝ (fderiv ℝ C y v) z + inner ℝ (fderiv ℝ C y z) v - 2 * inner ℝ (Γ y) (C y)
    let LR := L CR
    let LI := L CI
    let ER := fun y : Eu n => w * (a y * ((LR y : ℂ) + Complex.I * (LI y : ℂ))).re
    let EI := fun y : Eu n => w * (a y * ((LR y : ℂ) + Complex.I * (LI y : ℂ))).im
    let slowPrice := Ct / (ell*Δ) * ‖v‖ * ‖z‖
    let fastPrice := Cfast * w * Ct / (ell*Δ) * ‖v‖ * ‖z‖
    ContDiffOn ℝ ∞ LR Ω ∧ ContDiffOn ℝ ∞ LI Ω ∧ ContDiffOn ℝ ∞ ER Ω ∧ ContDiffOn ℝ ∞ EI Ω ∧
      (∀ i ≤ g, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ i LR x‖ ≤ slowPrice ∧
        ell^i * ‖iteratedFDeriv ℝ i LI x‖ ≤ slowPrice) ∧
      estimate g w fastPrice Z ER EI

private theorem physicalPacketTransportEstimate_of_carrier_width
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (estimate : ℕ → ℝ → ℝ → Set (Eu n) → (Eu n → ℝ) → (Eu n → ℝ) → Prop)
    (pay : ∀ (g : ℕ) (w fee : ℝ) (Z : Set (Eu n)) (ER EI : Eu n → ℝ), 0 < w →
      (∀ i ≤ g, ∀ x ∈ Z, w^i * ‖iteratedFDeriv ℝ i ER x‖ ≤ fee ∧
        w^i * ‖iteratedFDeriv ℝ i EI x‖ ≤ fee) → estimate g w fee Z ER EI) :
    PhysicalPacketTransportEstimate (ι := ι) (J := J) (F := F) (p := p) (k := k) j estimate := by
  classical
  delta PhysicalPacketTransportEstimate
  obtain ⟨Kshape, hKs, hrows⟩ :=
    mixed_integer_carrier_coefficients_slow_weighted_jets_of_physical_rows
      (ι := ι) (J := J) (F := F) (p := p) (k := k) j
  refine ⟨Kshape, hKs, ?_⟩
  intro β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀
    hcG hG₀ N Kj K₀ M W U
  obtain ⟨Cadj, hCadj, hbox, hphys⟩ :=
    hrows β u N P₀ P₁ R₀ V R_B T₀ F₀ E₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan CΓ Ct Cfast ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ G μ H B TR TI frame strength hG himm hreserve hGj
    hH hs hshape row hrow hrowj hTR hTI hframe hstrength i₀ c hchart ξ mixed pencil
    hdet hframeval hright hcost solve cR cI CR CI a v z Γ Lcov LR LI ER EI slowPrice fastPrice
  have hcoeff := hphys ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hfast hm
    hφ hφ₀ hφ₁ G μ H B TR TI frame strength hH hs hshape hrow hrowj hTR hTI
    hframe hstrength i₀ c hchart hdet hframeval hright hcost
  obtain ⟨Kreg, _, hBsrc⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  have hB : ContDiffOn ℝ ∞ B Ω := by
    apply contDiffOn_infty.mpr
    intro d
    have h := hBsrc k p (d+2) 0 μ (by omega) le_rfl Ω hΩ G frame strength B hshape
      (fun _ => 0) (fun i => contDiffOn_infty.mp (hrow i) (d+2)) (by
        intro i y hy
        simp [show d+2-1 = d+1 by omega])
    exact h.1.of_le (by exact_mod_cast (show d ≤ d+2 by omega))
  let mat (x : Eu n) : Matrix J J ℝ := fun i l => pencil x (β l) (c.inclusion x (u i))
  have hmixed (x : Eu n) (hx : x ∈ Ω) : Function.Bijective (mixed x) := by
    apply bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv x (hchart hx)) (mixed x)
    have heq : (fun i l => mixed x (β l) (c.fiberEquiv x (hchart hx) (u i)) :
        Matrix J J ℝ) = mat x := by
      funext i l
      change mixedStressCovector j (ξ x) (β l) (c.fiberEquiv x (hchart hx) (u i) : S) =
        mixedStressCovector j (ξ x) (β l) (c.inclusion x (u i))
      rw [c.inclusion_eq x (hchart hx) (u i)]
    rw [heq]
    exact abs_pos.mp (hΔ.trans_le (hdet x hx))
  have hfield (x : Eu n) (hx : x ∈ Ω) (d : ℕ) :
      ContDiffAt ℝ d CR x ∧ ContDiffAt ℝ d CI x := by
    have hΩx := hΩ.mem_nhds hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩx
    have h := mixed_integer_carrier_coefficients_contDiffAt d x m φ wavelength w
      (fun l hl => contDiffAt_infty.mp ((hφ l hl x hx).contDiffAt hΩx) (d+1))
      j H (hmem.mono fun y hy => hH y hy) B (contDiffAt_infty.mp ((hB x hx).contDiffAt hΩx) d)
      (hmem.mono fun y hy => hs y hy) TR TI (contDiffAt_infty.mp ((hTR x hx).contDiffAt hΩx) d)
      (contDiffAt_infty.mp ((hTI x hx).contDiffAt hΩx) d) frame strength
      (contDiffAt_infty.mp ((hframe x hx).contDiffAt hΩx) d)
      (contDiffAt_infty.mp ((hstrength x hx).contDiffAt hΩx) d) (hmem.mono fun y hy => hmixed y hy)
    exact ⟨h.1, h.2.1⟩
  have hCR : ContDiffOn ℝ ∞ CR Ω := fun y hy =>
    (contDiffAt_infty.mpr (fun d => (hfield y hy d).1)).contDiffWithinAt
  have hCI : ContDiffOn ℝ ∞ CI Ω := fun y hy =>
    (contDiffAt_infty.mpr (fun d => (hfield y hy d).2)).contDiffWithinAt
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => norm_nonneg (β i))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hb : 0 ≤ b := hL.trans (le_max_left _ _)
  have hM : 0 ≤ M := by dsimp only [M, Kj]; positivity
  have hmaj := GlobalEmbedding.Continuation.slowInverseMajorant_nonneg zero_le_one (mul_nonneg hb hM) N
  have hCtan : 0 ≤ Ctan := by dsimp only [Ctan]; positivity
  have hCΓ : 0 ≤ CΓ :=
    GlobalEmbedding.Continuation.actualConnectionSlowConstant_nonneg g hcG hG₀ hG₀
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  obtain ⟨hLR, hLRj⟩ := mixed_carrier_actual_connection_LC_price hΩ hZ G hG himm g
    ell cG G₀ Δ Ctan hell hcG hG₀ hΔ hCtan hreserve hGj CR hCR
    (fun i hi x hx => (hcoeff i hi x hx).1) v z
  obtain ⟨hLI, hLIj⟩ := mixed_carrier_actual_connection_LC_price hΩ hZ G hG himm g
    ell cG G₀ Δ Ctan hell hcG hG₀ hΔ hCtan hreserve hGj CI hCI
    (fun i hi x hx => (hcoeff i hi x hx).2.1) v z
  have hslow (i : ℕ) (hi : i ≤ g) (x : Eu n) (hx : x ∈ Z) :
      ell^i * ‖iteratedFDeriv ℝ i LR x‖ ≤ slowPrice ∧
      ell^i * ‖iteratedFDeriv ℝ i LI x‖ ≤ slowPrice :=
    ⟨hLRj i hi x hx, hLIj i hi x hx⟩
  obtain ⟨hER, hEI, herr⟩ := mixed_carrier_transport_re_im_prices hΩ hZ m φ wavelength
    hw hwℓ hell hΔ hΔ₁ hfast hm hφ g hP₀ hP₁ hφ₀
    (fun i hi hig => hφ₁ i hi (hig.trans (Nat.le_succ g)))
    LR LI hLR hLI Ct hCt v z hslow
  exact ⟨hLR, hLI, hER, hEI, hslow, pay g w fastPrice Z ER EI hw herr⟩


/-- At every nonnegative observation width, the transport errors of the actual
carrier cost at most the original fee times the order-dependent width ratio. -/
theorem mixed_integer_carrier_physical_packet_weighted_transport_at_width
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    PhysicalPacketTransportEstimate (ι := ι) (J := J) (F := F) (p := p) (k := k) j fun g w fee Z ER EI =>
      ∀ δ : ℝ, 0 ≤ δ → ∀ i ≤ g, ∀ x ∈ Z,
        δ^i * ‖iteratedFDeriv ℝ i ER x‖ ≤ max 1 ((δ/w)^g) * fee ∧
        δ^i * ‖iteratedFDeriv ℝ i EI x‖ ≤ max 1 ((δ/w)^g) * fee := by
  refine physicalPacketTransportEstimate_of_carrier_width (ι := ι) (J := J) (F := F) (p := p) (k := k) j _ ?_
  intro g w fee Z ER EI hw carrier δ hδ i hi x hx
  have hratio : 0 ≤ δ/w := div_nonneg hδ hw.le
  have power : (δ/w)^i ≤ max 1 ((δ/w)^g) := by
    rcases le_total (δ/w) 1 with small | large
    · exact (pow_le_one₀ hratio small).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ large hi).trans (le_max_right _ _)
  have rescale (b : ℝ) (hb : 0 ≤ b) (paid : w^i * b ≤ fee) :
      δ^i * b ≤ max 1 ((δ/w)^g) * fee := by
    calc
      _ = (δ/w)^i * (w^i*b) := by rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hw.ne']
      _ ≤ (δ/w)^i * fee := mul_le_mul_of_nonneg_left paid (pow_nonneg hratio _)
      _ ≤ _ := mul_le_mul_of_nonneg_right power ((mul_nonneg (pow_nonneg hw.le _) hb).trans paid)
  exact ⟨rescale _ (norm_nonneg _) (carrier i hi x hx).1,
    rescale _ (norm_nonneg _) (carrier i hi x hx).2⟩

/-- The original transport fee applies at every width up to the carrier width. -/
theorem mixed_integer_carrier_physical_packet_weighted_transport
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    PhysicalPacketTransportEstimate (ι := ι) (J := J) (F := F) (p := p) (k := k) j fun g w fee Z ER EI =>
      ∀ ν : ℝ, 0 ≤ ν → ν ≤ w → ∀ i ≤ g, ∀ x ∈ Z,
        ν^i * ‖iteratedFDeriv ℝ i ER x‖ ≤ fee ∧ ν^i * ‖iteratedFDeriv ℝ i EI x‖ ≤ fee := by
  refine physicalPacketTransportEstimate_of_carrier_width (ι := ι) (J := J) (F := F) (p := p) (k := k) j _ ?_
  intro g w fee Z ER EI _ carrier ν hν hνw i hi x hx
  have power := pow_le_pow_left₀ hν hνw i
  exact ⟨(mul_le_mul_of_nonneg_right power (norm_nonneg _)).trans (carrier i hi x hx).1,
    (mul_le_mul_of_nonneg_right power (norm_nonneg _)).trans (carrier i hi x hx).2⟩

/-- A chart germ transports the packet value and every sampled positive derivative to the
actual global field, at the requested width even when it exceeds the carrier width. -/
private theorem mixed_carrier_chart_germ_native_price
    {X : Type*} [TopologicalSpace X] {n p : ℕ} (d : OpenPartialHomeomorph X (Eu n))
    {x : Eu n} (hx : x ∈ d.target) (U : Eu n → Eu p) (W : X → Eu p)
    (hg : W ∘ (d.symm : Eu n → X) =ᶠ[𝓝 x] U)
    (g : ℕ) {w A : ℝ} (hw : 0 < w) (hvalue : ‖U x‖ ≤ A)
    (hjet : ∀ i ≤ g, w^i * ‖iteratedFDeriv ℝ (i+1) U x‖ ≤ A/w)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let Price := max A (max 1 ((δ/w)^g) * (A/w))
    ‖W (d.symm x)‖ ≤ Price ∧ ∀ i ≤ g,
      δ^i * ‖iteratedFDerivWithin ℝ (i+1) (W ∘ (d.symm : Eu n → X)) d.target x‖ ≤ Price := by
  intro Price
  have hratio : 0 ≤ δ/w := div_nonneg hδ hw.le
  have hA : 0 ≤ A/w := div_nonneg ((norm_nonneg _).trans hvalue) hw.le
  constructor
  · change ‖(W ∘ (d.symm : Eu n → X)) x‖ ≤ Price
    rw [hg.eq_of_nhds]
    exact hvalue.trans (le_max_left _ _)
  · intro i hi
    have hpow : (δ/w)^i ≤ max 1 ((δ/w)^g) := by
      rcases le_total (δ/w) 1 with hsmall | hlarge
      · exact (pow_le_one₀ hratio hsmall).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ hlarge hi).trans (le_max_right _ _)
    rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := W ∘ (d.symm : Eu n → X))
      (i+1) d.open_target hx, (hg.iteratedFDeriv ℝ (i+1)).eq_of_nhds]
    calc
      _ = (δ/w)^i * (w^i * ‖iteratedFDeriv ℝ (i+1) U x‖) := by
        rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hw.ne']
      _ ≤ (δ/w)^i * (A/w) := mul_le_mul_of_nonneg_left (hjet i hi) (pow_nonneg hratio i)
      _ ≤ max 1 ((δ/w)^g) * (A/w) := mul_le_mul_of_nonneg_right hpow hA
      _ ≤ Price := le_max_right _ _

/-- Both compactly supported physical fields and their native velocity tables on the carrier chart. -/
theorem mixed_integer_carrier_global_packet_weighted_jets
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {X : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape : ℝ, 0 < Kshape ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 ≤ R_B →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (K : Set (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Eu n) ∞ X →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target →
    let f : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) f x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ f) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ f
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    let Epacket := |μ| * w * CT + Cnor
    let A := Cfast * Epacket / Δ
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      (∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ Z,
        let price := max A (max 1 ((δ / w)^g) * (A / w))
        (‖WR (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WR ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) ∧
        (‖WI (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WI ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) := by
  classical
  obtain ⟨Kshape, hKs, hpacket⟩ :=
    mixed_integer_carrier_physical_packet_weighted_position_velocity
      (ι := ι) (J := J) (F := F) (p := p) (k := k) j
  refine ⟨Kshape, hKs, ?_⟩
  intro β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀
    hcG hG₀ N Kj K₀ M W U
  obtain ⟨Cadj, hCadj, hbox, hcoord⟩ :=
    hpacket β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR_B hT₀ hF₀ hE₀ hcG hG₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ G d K hG hd hK hKΩ hΩd f μ H B TR TI frame strength
    himm hreserve hGj hH hs hshape row hrow hrowj hTR hTI hzero hframe hstrength
    i₀ c hchart ξ mixed pencil hdet hframeval hright hcost solve cR cI eR eI CR CI νR νI
    a P Q UR UI ZR ZI WR WI Epacket A
  have hf : ContDiffOn ℝ ∞ f Ω :=
    ((hG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hd)).contDiffOn).mono hΩd
  obtain ⟨_, _, _, _, hpos, hvel⟩ := hcoord ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ f μ H B TR TI frame strength hf himm hreserve hGj hH hs hshape
    hrow hrowj hTR hTI hframe hstrength i₀ c hchart hdet hframeval hright hcost
  obtain ⟨Kreg, _, hBsrc⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  have hB : ContDiffOn ℝ ∞ B Ω := by
    apply contDiffOn_infty.mpr
    intro d
    have h := hBsrc k p (d+2) 0 μ (by omega) le_rfl Ω hΩ f frame strength B hshape
      (fun _ => 0) (fun i => contDiffOn_infty.mp (hrow i) (d+2)) (by
        intro i y hy
        simp [show d+2-1 = d+1 by omega])
    exact h.1.of_le (by exact_mod_cast (show d ≤ d+2 by omega))
  let mat (x : Eu n) : Matrix J J ℝ := fun i l => pencil x (β l) (c.inclusion x (u i))
  have hmixed (x : Eu n) (hx : x ∈ Ω) : Function.Bijective (mixed x) := by
    apply bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv x (hchart hx)) (mixed x)
    have heq : (fun i l => mixed x (β l) (c.fiberEquiv x (hchart hx) (u i)) :
        Matrix J J ℝ) = mat x := by
      funext i l
      change mixedStressCovector j (ξ x) (β l) (c.fiberEquiv x (hchart hx) (u i) : S) =
        mixedStressCovector j (ξ x) (β l) (c.inclusion x (u i))
      rw [c.inclusion_eq x (hchart hx) (u i)]
    rw [heq]
    exact abs_pos.mp (hΔ.trans_le (hdet x hx))
  obtain ⟨hWR, hWI, hSR, hSI, hKR, hKI, hgerm⟩ := mixed_integer_carrier_global_packet
    G hG d hd hΩ hK hKΩ hΩd himm m φ wavelength w μ hφ j H hH B hB hs
    TR TI hTR hTI hzero frame strength hframe hstrength hmixed
  refine ⟨hWR, hWI, hSR, hSI, hKR, hKI, hgerm, ?_⟩
  intro δ hδ x hx price
  have h0 := hpos 0 (Nat.zero_le N) x hx
  have hvR : ‖UR x‖ ≤ A := by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0.2.2.1
  have hvI : ‖UI x‖ ≤ A := by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0.2.2.2
  have hprice : Cfast*Epacket/(w*Δ) = A/w := by dsimp only [A]; ring
  have hjR (i : ℕ) (hi : i ≤ g) : w^i * ‖iteratedFDeriv ℝ (i+1) UR x‖ ≤ A/w := by
    have h : w^i * ‖iteratedFDeriv ℝ i (fderiv ℝ UR) x‖ ≤ Cfast*Epacket/(w*Δ) := (hvel i hi x hx).1
    simpa only [norm_iteratedFDeriv_fderiv] using h.trans_eq hprice
  have hjI (i : ℕ) (hi : i ≤ g) : w^i * ‖iteratedFDeriv ℝ (i+1) UI x‖ ≤ A/w := by
    have h : w^i * ‖iteratedFDeriv ℝ i (fderiv ℝ UI) x‖ ≤ Cfast*Epacket/(w*Δ) := (hvel i hi x hx).2
    simpa only [norm_iteratedFDeriv_fderiv] using h.trans_eq hprice
  have he := hgerm x (hZ hx)
  exact ⟨mixed_carrier_chart_germ_native_price d (hΩd (hZ hx)) UR WR he.1 g hw hvR hjR δ hδ,
    mixed_carrier_chart_germ_native_price d (hΩd (hZ hx)) UI WI he.2 g hw hvI hjI δ hδ⟩

open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation in
theorem mixed_carrier_shape_row_conorm_transfer
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Krow : ℝ, 0 < Krow ∧ ∀ (p k : ℕ) (μ : ℝ) (G : Eu n → Eu p)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
      (B : Eu n → S →L[ℝ] Eu k) (x : Eu n),
      (∀ v t : Eu n, B x (j.symm (symmetricSquareProduct (Eu n) v t)) =
        μ⁻¹ • ((frame x).comp (strength x)).adjoint
          ((LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) x v t))) →
      ∀ z : Eu k, ‖normalRowSynthesis μ G
        (fun (i : Fin k) y => frame y (strength y (EuclideanSpace.single i 1))) x z‖ ≤
        Krow * ‖(B x).adjoint z‖ := by
  classical
  let J : Eu n →L[ℝ] Eu n →L[ℝ] S :=
    ((symmetricSquareProduct (Eu n)).compr₂ j.symm.toLinearMap).toContinuousBilinearMap
  refine ⟨1 + ‖J‖, by positivity, ?_⟩
  intro p k μ G frame strength B x hshape z
  let U := fun (i : Fin k) (y : Eu n) => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))
  let row := fun i : Fin k => normalizedNormalShapeRow μ G (U i) x
  let Q := normalRowSynthesis μ G U x z
  let b := (B x).adjoint z
  have hread (i : Fin k) (v t : Eu n) : (B x (J v t)) i = row i v t := by
    change (B x (j.symm (symmetricSquareProduct (Eu n) v t))) i =
      normalizedNormalShapeRow μ G
        (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))) x v t
    rw [hshape v t, normalizedNormalShapeRow_frame_apply, ContinuousLinearMap.adjoint_comp]
    change μ⁻¹ * ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray G x v t))) i =
      ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray G x v t))) i / μ
    rw [div_eq_mul_inv, mul_comm]
  have hvalue (v t : Eu n) : Q v t = inner ℝ b (J v t) := by
    change normalRowSynthesis μ G U x z v t = inner ℝ ((B x).adjoint z) (J v t)
    rw [(B x).adjoint_inner_left, normalRowSynthesis_apply, PiLp.inner_apply]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Real.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun h : ℝ => z i * h) (hread i v t).symm
  have hQ : ‖Q‖ ≤ ‖J‖ * ‖b‖ := by
    apply Q.opNorm_le_bound₂ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg J) (norm_nonneg b))
    intro v t
    rw [hvalue]
    calc
      ‖inner ℝ b (J v t)‖ ≤ ‖b‖ * ‖J v t‖ := norm_inner_le_norm _ _
      _ ≤ ‖b‖ * (‖J‖ * ‖v‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left (J.le_opNorm₂ v t) (norm_nonneg _)
      _ = ‖J‖ * ‖b‖ * ‖v‖ * ‖t‖ := by ring
  exact hQ.trans (mul_le_mul_of_nonneg_right (by linarith : ‖J‖ ≤ 1 + ‖J‖) (norm_nonneg _))

/-- The lower bound on the real Hilbert adjoint controls the actual Riesz row section. -/
theorem mixed_carrier_riesz_row_inverse_norm_le
    {S : Type*} {k : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (B : S →L[ℝ] Eu k) (hs : Function.Surjective B) {αB : ℝ} (hα : 0 < αB)
    (hcov : ∀ z : Eu k, αB * ‖z‖ ≤ ‖B.adjoint z‖) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B‖ ≤ αB⁻¹ := by
  let H₀ := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse H₀ B
  have hpos (v : S) (hv : v ≠ 0) : 0 < H₀ v v := real_inner_self_pos.mpr hv
  have hright : Function.RightInverse R B := metricRowRightInverse_rightInverse H₀ hpos B hs
  change ‖R‖ ≤ αB⁻¹
  apply R.opNorm_le_bound (inv_nonneg.mpr hα.le)
  intro w
  by_cases hu₀ : R w = 0
  · rw [hu₀, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg _)
  let η : StrongDual ℝ (Eu k) := (metricRowGram H₀ B).inverse w
  let z := (InnerProductSpace.toDual ℝ (Eu k)).symm η
  have hu : R w = B.adjoint z := by
    apply (InnerProductSpace.toDual ℝ S).injective
    apply ContinuousLinearMap.ext
    intro s
    change inner ℝ (H₀.symm (metricRowTranspose B η)) s = inner ℝ (B.adjoint z) s
    calc
      _ = (metricRowTranspose B η) s := InnerProductSpace.toDual_symm_apply
      _ = η (B s) := rfl
      _ = inner ℝ z (B s) := InnerProductSpace.toDual_symm_apply.symm
      _ = inner ℝ (B.adjoint z) s := (B.adjoint_inner_left s z).symm
  have henergy : ‖R w‖^2 ≤ ‖z‖ * ‖w‖ := calc
    ‖R w‖^2 = inner ℝ (R w) (R w) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (B.adjoint z) (R w) := congrArg (fun y : S => inner ℝ y (R w)) hu
    _ = inner ℝ z (B (R w)) := B.adjoint_inner_left _ _
    _ = inner ℝ z w := congrArg (fun y : Eu k => inner ℝ z y) (hright w)
    _ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm _ _
  have hz : αB * ‖z‖ ≤ ‖R w‖ := (hcov z).trans_eq (congrArg norm hu.symm)
  apply (le_inv_mul_iff₀ hα).mpr
  apply (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hu₀)).mp
  calc
    (αB * ‖R w‖) * ‖R w‖ = αB * ‖R w‖^2 := by ring
    _ ≤ αB * (‖z‖ * ‖w‖) := mul_le_mul_of_nonneg_left henergy hα.le
    _ = (αB * ‖z‖) * ‖w‖ := (mul_assoc _ _ _).symm
    _ ≤ ‖R w‖ * ‖w‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ‖w‖ * ‖R w‖ := mul_comm _ _

/-- Global physical packet estimates from the lower bound of the same normalized shape rows. -/
theorem mixed_integer_carrier_global_packet_weighted_jets_of_shape_floor
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {X : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape Krow : ℝ, 0 < Kshape ∧ 0 < Krow ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 < α →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let R_B := Krow / α
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (K : Set (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Eu n) ∞ X →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target →
    let f : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) f x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ f) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ f
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ∀ v : Eu k, α * ‖v‖ ≤
      ‖CriticalEmbedding.NewBatch09.normalRowSynthesis μ f
        (fun i y => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))) x v‖) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    let Epacket := |μ| * w * CT + Cnor
    let A := Cfast * Epacket / Δ
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      (∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ Z,
        let price := max A (max 1 ((δ / w)^g) * (A / w))
        (‖WR (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WR ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) ∧
        (‖WI (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WI ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) := by
  classical
  obtain ⟨Kshape, hKs, hpacket⟩ := mixed_integer_carrier_global_packet_weighted_jets
    (ι := ι) (J := J) (F := F) (X := X) (p := p) (k := k) j
  obtain ⟨Krow, hKr, hrowEstimate⟩ := mixed_carrier_shape_row_conorm_transfer j
  refine ⟨Kshape, Krow, hKs, hKr, ?_⟩
  intro β u g P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hα hT₀ hF₀ hE₀
    hcG hG₀ R_B N Kj K₀ M W U
  obtain ⟨Cadj, hCadj, hbox, hglobal⟩ :=
    hpacket β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV (div_nonneg hKr.le hα.le)
      hT₀ hF₀ hE₀ hcG hG₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ G d K hG hd hK hKΩ hΩd f μ H B TR TI frame strength
    himm hreserve hGj hH hs hshape row hrow hrowj hTR hTI hzero hframe hstrength
    i₀ c hchart ξ mixed pencil hdet hframeval hshapeFloor hcost solve cR cI eR eI CR CI νR νI
    a P Q UR UI ZR ZI WR WI Epacket A
  let mat (x : Eu n) : Matrix J J ℝ := fun i l => pencil x (β l) (c.inclusion x (u i))
  have hmixed (x : Eu n) (hx : x ∈ Ω) : Function.Bijective (mixed x) := by
    apply bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv x (hchart hx)) (mixed x)
    have heq : (fun i l => mixed x (β l) (c.fiberEquiv x (hchart hx) (u i)) :
        Matrix J J ℝ) = mat x := by
      funext i l
      change mixedStressCovector j (ξ x) (β l) (c.fiberEquiv x (hchart hx) (u i) : S) =
        mixedStressCovector j (ξ x) (β l) (c.inclusion x (u i))
      rw [c.inclusion_eq x (hchart hx) (u i)]
    rw [heq]
    exact abs_pos.mp (hΔ.trans_le (hdet x hx))
  let H₀ : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have hH₀ (q : S) (hq : q ≠ 0) : 0 < H₀ q q := real_inner_self_pos.mpr hq
  let Haux := fun y : Eu n => if y ∈ Ω then H₀ else H y
  have hposAux (y : Eu n) (hy : y ∈ Ω) (q : S) (hq : q ≠ 0) : 0 < Haux y q q := by
    simpa only [Haux, if_pos hy] using hH₀ q hq
  let readR (H' : Eu n → S ≃L[ℝ] StrongDual ℝ S) (y : Eu n) := metricRowCoefficient (H' y) (B y)
    (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
  let readI (H' : Eu n → S ≃L[ℝ] StrongDual ℝ S) (y : Eu n) := metricRowCoefficient (H' y) (B y)
    (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
  have hread (y : Eu n) : readR Haux y = readR H y ∧ readI Haux y = readI H y := by
    by_cases hy : y ∈ Ω
    · have aux := mixed_carrier_coupled_inverse_at j ξ Haux B TR TI y (hposAux y hy) (hs y hy)
        (hmixed y hy)
      have orig := mixed_carrier_coupled_inverse_at j ξ H B TR TI y (hH y hy) (hs y hy)
        (hmixed y hy)
      let snd := fun q : StrongDual ℝ (Eu n) × StrongDual ℝ (Eu k) => q.2
      exact ⟨congrArg snd (aux.2.1.trans orig.2.1.symm),
        congrArg snd (aux.2.2.trans orig.2.2.symm)⟩
    · simp [readR, readI, Haux, hy]
  have hright (x : Eu n) (hx : x ∈ Z) : ‖metricRowRightInverse (Haux x) (B x)‖ ≤ R_B := by
    have hcov (z : Eu k) : (α/Krow) * ‖z‖ ≤ ‖(B x).adjoint z‖ := by
      have h := (hshapeFloor x hx z).trans (hrowEstimate p k μ f frame strength B x
        (hshape x (hZ hx)) z)
      calc
        _ = (α * ‖z‖)/Krow := by ring
        _ ≤ _ := (div_le_iff₀ hKr).mpr (h.trans_eq (mul_comm _ _))
    have h := mixed_carrier_riesz_row_inverse_norm_le (B x) (hs x (hZ hx)) (div_pos hα hKr) hcov
    simpa only [Haux, if_pos (hZ hx), H₀, R_B, inv_div] using h
  let packetProperty (eR eI : Eu n → StrongDual ℝ (Eu k)) : Prop :=
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CI y) + νI y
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
      (∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ Z,
        let price := max A (max 1 ((δ / w)^g) * (A / w))
        (‖WR (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WR ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) ∧
        (‖WI (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WI ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price)
  have paid : packetProperty (readR Haux) (readI Haux) :=
    hglobal ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
      G d K hG hd hK hKΩ hΩd μ Haux B TR TI frame strength himm hreserve hGj hposAux hs
      hshape hrow hrowj hTR hTI hzero hframe hstrength i₀ c hchart hdet hframeval hright hcost
  change packetProperty (readR H) (readI H)
  exact (congrArg₂ packetProperty (funext fun y => (hread y).1)
    (funext fun y => (hread y).2)).mp paid

/-- The integer product and the exponential of its complete phase define the same
normalized derivative everywhere. At a regular point its real part reads the actual
pencil on precisely the two supplied bases. -/
theorem mixed_carrier_actual_pencil_coordinate
    {Label : Type*} {J : Type*} {E : Type*} {S : Type*} {W : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E → S →L[ℝ] W} {i₀ : E} (c : KernelAtlasChart B F i₀)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (β : Module.Basis J ℝ (StrongDual ℝ E))
    (u : Module.Basis J ℝ F) (m : Label →₀ ℤ) (φ : Label → E → ℝ)
    (wavelength : Label → ℝ) {w : ℝ} (hw : 0 < w)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l) :
    let a := fun y : E => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let aE := fun y : E => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
    let κ := fun y : E => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    let κE := fun y : E => (-Complex.I * (w : ℂ) * (aE y)⁻¹) • fderiv ℝ aE y
    let ξ := fun y : E => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    a = aE ∧ κ = κE ∧ ∀ (y : E) (hy : y ∈ c.domain),
      (∀ l ∈ m.support, ContDiffAt ℝ 2 (φ l) y) →
      Complex.reCLM.comp (κE y) = ξ y ∧
      (fun i l => c.reading y hy
        (normedMixedStressPencil j (B y) (Complex.reCLM.comp (κE y)) (β l)) (u i) :
          Matrix J J ℝ) =
        (fun i l => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
          (β l) (c.inclusion y (u i))) := by
  classical
  intro a aE κ κE ξ
  have ha : a = aE := integer_carrier_product_eq_exp m φ wavelength
  have hκ : κ = κE := congrArg (fun f : E → ℂ => fun y : E =>
    (-Complex.I * (w : ℂ) * (f y)⁻¹) • fderiv ℝ f y) ha
  refine ⟨ha, hκ, ?_⟩
  intro y hy hφ
  have hlift : κE y = Complex.ofRealCLM.comp (ξ y) :=
    (normalized_carrier_fderiv_and_jet_bound m φ wavelength hw hfast 1 y hφ).1
  have hreal : Complex.reCLM.comp (κE y) = ξ y :=
    (congrArg (fun b : E →L[ℝ] ℂ => Complex.reCLM.comp b) hlift).trans
      (ContinuousLinearMap.ext fun _ => rfl)
  refine ⟨hreal, ?_⟩
  rw [hreal]
  funext i l
  calc
    c.reading y hy (normedMixedStressPencil j (B y) (ξ y) (β l)) (u i) =
        coordinatePencilOperator j (ξ y) (c.inclusion y) (β l) (u i) :=
      (congrArg (fun P : StrongDual ℝ E →L[ℝ] StrongDual ℝ F => P (β l) (u i))
        (c.coordinatePencil_eq_reading j (ξ y) y hy)).symm
    _ = coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
        (β l) (c.inclusion y (u i)) := rfl

/-- For each point of the open guard the concentric closed ball through that point stays
inside the guard. The nominal margin on the full angular neighborhood therefore pays for
the intrinsic real determinant at this point. -/
theorem mixed_carrier_nominal_gap_on_open_ball
    {Label : Type*} {J : Type*} {V : Type*} {S : Type*} {W : Type*} {F : Type*}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : V → S →L[ℝ] W} {i₀ : V} (c : KernelAtlasChart B F i₀)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : Module.Basis J ℝ (StrongDual ℝ V))
    (u : Module.Basis J ℝ F) (o : V) (r : ℝ) (hchart : Metric.ball o r ⊆ c.domain)
    (m : Label →₀ ℤ) (φ : Label → V → ℝ) (wavelength : Label → ℝ)
    {w H₂ Δ : ℝ} (hw : 0 < w) (hH₂ : 0 ≤ H₂) (hΔ : 0 < Δ)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) (Metric.ball o r))
    (hjet : ∀ z ∈ Metric.ball o r, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H₂)
    (ξ₀ : StrongDual ℝ V) (Lip : ℝ≥0) (e₀ eF : ℝ) :
    let aE := fun z : V => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l z / wavelength l : ℝ) : ℂ))
    let κE := fun z : V => (-Complex.I * (w : ℂ) * (aE z)⁻¹) • fderiv ℝ aE z
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (z : V) (q : V →L[ℝ] ℂ) : Matrix J J ℝ := fun s l =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion z) (β l) (u s)
    dist (κE o) q₀ ≤ e₀ →
    (∀ z ∈ Metric.ball o r, |(mat z q₀).det - (mat o q₀).det| ≤ eF) →
    (∀ z ∈ Metric.ball o r, LipschitzOnWith Lip (fun q => (mat z q).det)
      (Metric.closedBall q₀ (e₀ + 4*H₂*r))) →
    Δ + eF + (Lip : ℝ) * (e₀ + 4*H₂*r) ≤ |(mat o q₀).det| →
    ∀ y (hy : y ∈ Metric.ball o r), Δ ≤ |Matrix.det (fun i l =>
      c.reading y (hchart hy) (normedMixedStressPencil j (B y) (Complex.reCLM.comp (κE y))
        (β l)) (u i))| := by
  intro aE κE q₀ mat hcenter hframe hangle hmargin y hy
  let ρ := dist y o
  have hρ : 0 ≤ ρ := dist_nonneg
  have hρr : ρ < r := Metric.mem_ball.mp hy
  have hsmall : Metric.closedBall o ρ ⊆ Metric.ball o r := Metric.closedBall_subset_ball hρr
  have hyρ : y ∈ Metric.closedBall o ρ := Metric.mem_closedBall.mpr (le_refl (dist y o))
  have hwidth : e₀ + 4*H₂*ρ ≤ e₀ + 4*H₂*r :=
    add_le_add (le_refl e₀) (mul_le_mul_of_nonneg_left hρr.le (by positivity : 0 ≤ 4*H₂))
  have hmarginρ : Δ + eF + (Lip : ℝ) * (e₀ + 4*H₂*ρ) ≤ |(mat o q₀).det| :=
    (add_le_add (le_refl (Δ + eF)) (mul_le_mul_of_nonneg_left hwidth Lip.coe_nonneg)).trans hmargin
  have hregular (z : V) (hz : z ∈ Metric.closedBall o ρ) (l : Label) (hl : l ∈ m.support) :
      ContDiffAt ℝ 2 (φ l) z :=
    (contDiffOn_infty.mp (hφ l hl) 2).contDiffAt (Metric.isOpen_ball.mem_nhds (hsmall hz))
  have hdet := mixed_carrier_pencil_gap_and_inverse_on_closedBall c j β u o ρ hρ
    (hsmall.trans hchart) m φ wavelength hw hH₂ hfast hm hregular
    (fun z hz => hjet z (hsmall hz)) ξ₀ Lip e₀ eF Δ hΔ hcenter
    (fun z hz => hframe z (hsmall hz))
    (fun z hz => (hangle z (hsmall hz)).mono (Metric.closedBall_subset_closedBall hwidth))
    hmarginρ y hyρ
  exact hdet.1

/-- The nominal determinant margin and phase Hessian estimates on the open observation ball
control the chart derivatives of the same compactly supported global packet. -/
theorem mixed_integer_carrier_global_packet_weighted_jets_of_nominal_guard
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {X : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape Krow : ℝ, 0 < Kshape ∧ 0 < Krow ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 < α →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let R_B := Krow / α
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (o : Eu n) (r : ℝ) (Z : Set (Eu n)),
    let Ω := Metric.ball o r
    Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (K : Set (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Eu n) ∞ X →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target →
    let f : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) f x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ f) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ f
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    ∀ (ξ₀ : StrongDual ℝ (Eu n)) (Lip : ℝ≥0) (e₀ eF H₂ : ℝ), 0 ≤ H₂ →
    (∀ y ∈ Ω, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) y‖ ≤ H₂) →
    let κ := fun y : Eu n => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (y : Eu n) (q : Eu n →L[ℝ] ℂ) : Matrix J J ℝ := fun i l =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion y) (β l) (u i)
    dist (κ o) q₀ ≤ e₀ →
    (∀ y ∈ Ω, |(mat y q₀).det - (mat o q₀).det| ≤ eF) →
    (∀ y ∈ Ω, LipschitzOnWith Lip (fun q => (mat y q).det)
      (Metric.closedBall q₀ (e₀ + 4 * H₂ * r))) →
    Δ + eF + (Lip : ℝ) * (e₀ + 4 * H₂ * r) ≤ |(mat o q₀).det| →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ∀ v : Eu k, α * ‖v‖ ≤
      ‖CriticalEmbedding.NewBatch09.normalRowSynthesis μ f
        (fun i y => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))) x v‖) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    let Epacket := |μ| * w * CT + Cnor
    let A := Cfast * Epacket / Δ
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      (∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ Z,
        let price := max A (max 1 ((δ / w)^g) * (A / w))
        (‖WR (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WR ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) ∧
        (‖WI (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WI ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) := by
  classical
  obtain ⟨Kshape, Krow, hKs, hKr, hpacket⟩ :=
    mixed_integer_carrier_global_packet_weighted_jets_of_shape_floor
      (ι := ι) (J := J) (F := F) (X := X) (p := p) (k := k) j
  refine ⟨Kshape, Krow, hKs, hKr, ?_⟩
  intro β u g P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hα hT₀ hF₀ hE₀
    hcG hG₀ R_B N Kj K₀ M W U
  obtain ⟨Cadj, hCadj, hbox, hglobal⟩ :=
    hpacket β u g P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hα hT₀ hF₀ hE₀ hcG hG₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ o r Z Ω hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ G d K hG hd hK hKΩ hΩd f μ H B TR TI frame strength
    himm hreserve hGj hH hs hshape row hrow hrowj hTR hTI hzero hframe hstrength
    i₀ c hchart a ξ₀ Lip e₀ eF H₂ hH₂ hjet κ q₀ mat hcenter hframeDet hLip hmargin
    ξ mixed hframeval hshapeFloor hcost
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  let aE := fun y : Eu n => Complex.exp (Complex.I *
    ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
  let κE := fun y : Eu n => (-Complex.I * (w : ℂ) * (aE y)⁻¹) • fderiv ℝ aE y
  obtain ⟨_, hκ, hread⟩ :=
    mixed_carrier_actual_pencil_coordinate c j β u m φ wavelength hw hfast
  have hcenterE : dist (κE o) q₀ ≤ e₀ := by
    have he : κ o = κE o := congrFun hκ o
    calc
      dist (κE o) q₀ = dist (κ o) q₀ := congrArg (fun q : Eu n →L[ℝ] ℂ => dist q q₀) he.symm
      _ ≤ e₀ := hcenter
  have hgap := mixed_carrier_nominal_gap_on_open_ball c j β u o r hchart
    m φ wavelength hw hH₂ hΔ hfast hm hφ hjet ξ₀ Lip e₀ eF hcenterE hframeDet hLip hmargin
  have hdet (y : Eu n) (hy : y ∈ Ω) : Δ ≤
      |Matrix.det (fun i l => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
        (β l) (c.inclusion y (u i)))| := by
    have hφ₂ (l : ι) (hl : l ∈ m.support) : ContDiffAt ℝ 2 (φ l) y :=
      (contDiffAt_infty.mp ((hφ l hl y hy).contDiffAt (hΩ.mem_nhds hy))) 2
    have he := (hread y (hchart hy) hφ₂).2
    exact (hgap y hy).trans_eq (congrArg (fun T : Matrix J J ℝ => |T.det|) he)
  exact hglobal ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    G d K hG hd hK hKΩ hΩd μ H B TR TI frame strength himm hreserve hGj hH hs hshape
    hrow hrowj hTR hTI hzero hframe hstrength i₀ c hchart hdet hframeval hshapeFloor hcost

/-- Choose a determinant Lipschitz constant on the entrywise supremum ball before
choosing the kernel frame and the angular covectors. -/
private theorem mixed_carrier_det_box_price (J : Type*) [Fintype J] [DecidableEq J]
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ Kdet : ℝ≥0, LipschitzOnWith Kdet (fun N : J → J → ℝ => Matrix.det (N : Matrix J J ℝ))
      (Metric.closedBall (0 : J → J → ℝ) U) := by
  let D : ContinuousMultilinearMap ℝ (fun _ : J => J → ℝ) ℝ :=
    { toMultilinearMap := (Matrix.detRowAlternating (n := J) (R := ℝ)).toMultilinearMap
      cont := (continuous_id : Continuous (id : Matrix J J ℝ → Matrix J J ℝ)).matrix_det }
  let C := ‖D‖ * (Fintype.card J : ℝ)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  let K : ℝ≥0 := ⟨C * U^(Fintype.card J - 1), mul_nonneg hC (pow_nonneg hU _)⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro A hA B hB
  have norm_le (M : J → J → ℝ) (hM : M ∈ Metric.closedBall (0 : J → J → ℝ) U) :
      ‖M‖ ≤ U := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hM
  have hpow : (max ‖A‖ ‖B‖)^(Fintype.card J - 1) ≤ U^(Fintype.card J - 1) :=
    pow_le_pow_left₀ ((norm_nonneg A).trans (le_max_left _ _))
      (max_le (norm_le A hA) (norm_le B hB)) _
  simp only [dist_eq_norm]
  change ‖D A - D B‖ ≤ (C * U^(Fintype.card J - 1)) * ‖A - B‖
  exact (D.norm_image_sub_le A B).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (norm_nonneg _))

/-- Entry bounds for changing the covector or the frame inclusion in the actual
pencil. The common constant uses the original full covector basis. -/
private theorem mixed_carrier_coordinate_pencil_entry_prices
    {J : Type*} {E : Type*} {S : Type*} {F : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (β : Module.Basis J ℝ (StrongDual ℝ E))
    (u : Module.Basis J ℝ F) (J₁ J₂ : F →L[ℝ] S) (q q' : E →L[ℝ] ℂ) (i l : J) :
    let kcol := ‖contractionKernelCovectorOperator j.toLinearMap‖ * ∑ h, ‖β h‖
    let R := fun (A : F →L[ℝ] S) (η : E →L[ℝ] ℂ) =>
      coordinatePencilOperator j (Complex.reCLM.comp η) A (β l) (u i)
    |R J₁ q| ≤ kcol * ‖q‖ * ‖J₁ (u i)‖ ∧
    |R J₁ q - R J₁ q'| ≤ (kcol * ‖J₁ (u i)‖) * dist q q' ∧
    |R J₁ q - R J₂ q| ≤ (kcol * ‖q‖) * ‖J₁ (u i) - J₂ (u i)‖ := by
  classical
  intro kcol R
  let T := contractionKernelCovectorOperator j.toLinearMap
  have hβ : ‖β l‖ ≤ ∑ h, ‖β h‖ :=
    Finset.single_le_sum (fun h _ => norm_nonneg (β h)) (Finset.mem_univ l)
  have hT : ‖T (β l)‖ ≤ kcol :=
    (T.le_opNorm (β l)).trans (mul_le_mul_of_nonneg_left hβ (norm_nonneg _))
  have hread (A : F →L[ℝ] S) (η : E →L[ℝ] ℂ) :
      R A η = (η (T (β l) (A (u i)))).re := rfl
  have bound (v : S) (η : E →L[ℝ] ℂ) :
      |(η (T (β l) v)).re| ≤ kcol * ‖η‖ * ‖v‖ := by
    calc
      |(η (T (β l) v)).re| ≤ ‖η (T (β l) v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖η‖ * ‖T (β l) v‖ := η.le_opNorm _
      _ ≤ ‖η‖ * (‖T (β l)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((T (β l)).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖η‖ * (kcol * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hread J₁ q]
    exact bound (J₁ (u i)) q
  · have hangular : R J₁ q - R J₁ q' = ((q - q') (T (β l) (J₁ (u i)))).re := by
      rw [hread J₁ q, hread J₁ q', _root_.sub_apply, Complex.sub_re]
    calc
      |R J₁ q - R J₁ q'| = |((q - q') (T (β l) (J₁ (u i)))).re| := congrArg abs hangular
      _ ≤ kcol * ‖q - q'‖ * ‖J₁ (u i)‖ := bound (J₁ (u i)) (q - q')
      _ = _ := by rw [dist_eq_norm]; ring
  · have hframe : R J₁ q - R J₂ q = (q (T (β l) (J₁ (u i) - J₂ (u i)))).re := by
      rw [hread J₁ q, hread J₂ q, (T (β l)).map_sub, q.map_sub, Complex.sub_re]
    rw [hframe]
    exact bound (J₁ (u i) - J₂ (u i)) q

/-- Choose a determinant price before choosing the inclusion field. Bounds on its
full basis columns on the spatial ball control both the center drift and angular variation. -/
theorem mixed_carrier_determinant_prices_of_kernel_columns
    {J : Type*} {E : Type*} {S : Type*} {F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (β : Module.Basis J ℝ (StrongDual ℝ E))
    (u : Module.Basis J ℝ F) (V : ℝ) (hV : 0 ≤ V) (Qbar : ℝ≥0) :
    let kcol := ‖contractionKernelCovectorOperator j.toLinearMap‖ * ∑ l, ‖β l‖
    ∃ Kdet : ℝ≥0, LipschitzOnWith Kdet (fun N : J → J → ℝ => Matrix.det (N : Matrix J J ℝ))
      (Metric.closedBall (0 : J → J → ℝ) (kcol * V * (Qbar : ℝ))) ∧
    ∀ (Dcol : ℝ≥0) (o : E) (r : ℝ) (inc : E → F →L[ℝ] S)
      (q₀ : E →L[ℝ] ℂ) (angleRadius : ℝ),
    ‖q₀‖ + max 0 angleRadius ≤ (Qbar : ℝ) →
    (∀ y ∈ Metric.ball o r, ∀ i, ‖inc y (u i)‖ ≤ V) →
    (∀ y ∈ Metric.ball o r, ∀ i, ‖inc y (u i) - inc o (u i)‖ ≤ (Dcol : ℝ)) →
    let mat (y : E) (q : E →L[ℝ] ℂ) : Matrix J J ℝ := fun i l =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (inc y) (β l) (u i)
    (∀ y ∈ Metric.ball o r, |(mat y q₀).det - (mat o q₀).det| ≤
      (Kdet : ℝ) * kcol * (Qbar : ℝ) * (Dcol : ℝ)) ∧
    (∀ y ∈ Metric.ball o r, LipschitzOnWith (Kdet * Real.toNNReal (kcol * V))
      (fun q => (mat y q).det) (Metric.closedBall q₀ angleRadius)) := by
  classical
  intro kcol
  have hW : 0 ≤ ∑ l, ‖β l‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hkcol : 0 ≤ kcol :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg (contractionKernelCovectorOperator j.toLinearMap)) hW
  have hKV : 0 ≤ kcol * V := mul_nonneg hkcol hV
  let rad := kcol * V * (Qbar : ℝ)
  have hrad : 0 ≤ rad := mul_nonneg hKV Qbar.coe_nonneg
  obtain ⟨Kdet, hdetBox⟩ := mixed_carrier_det_box_price J rad hrad
  refine ⟨Kdet, hdetBox, ?_⟩
  intro Dcol o r inc q₀ angleRadius hcap hcols hdiff mat
  let Ω := Metric.ball o r
  let Lip : ℝ≥0 := Kdet * Real.toNNReal (kcol * V)
  let eF := (Kdet : ℝ) * kcol * (Qbar : ℝ) * (Dcol : ℝ)
  have hq₀ : ‖q₀‖ ≤ (Qbar : ℝ) := by
    linarith only [hcap, le_max_left 0 angleRadius]
  have hqball (q : E →L[ℝ] ℂ) (hq : q ∈ Metric.closedBall q₀ angleRadius) :
      ‖q‖ ≤ (Qbar : ℝ) := by
    have ht := dist_triangle q q₀ 0
    simp only [dist_zero_right] at ht
    linarith only [hcap, ht, Metric.mem_closedBall.mp hq, le_max_right 0 angleRadius]
  have hsup (A : J → J → ℝ) {s : ℝ} (hs : 0 ≤ s) (he : ∀ i l, |A i l| ≤ s) :
      ‖A‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg hs).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hs).2
    intro l
    simpa only [Real.norm_eq_abs] using he i l
  have hentry (y y' : E) (q q' : E →L[ℝ] ℂ) (i l : J) :=
    mixed_carrier_coordinate_pencil_entry_prices j β u (inc y) (inc y') q q' i l
  have hinBox (y : E) (hy : y ∈ Ω) (q : E →L[ℝ] ℂ) (hq : ‖q‖ ≤ (Qbar : ℝ)) :
      (fun i l => mat y q i l) ∈ Metric.closedBall (0 : J → J → ℝ) rad := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    apply hsup _ hrad
    intro i l
    calc
      |mat y q i l| ≤ kcol * ‖q‖ * ‖inc y (u i)‖ := (hentry y y q q i l).1
      _ ≤ (kcol * (Qbar : ℝ)) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq hkcol) (hcols y hy i) (norm_nonneg _)
          (mul_nonneg hkcol Qbar.coe_nonneg)
      _ = rad := by dsimp only [rad]; ring
  have hframeDet (y : E) (hy : y ∈ Ω) : |(mat y q₀).det - (mat o q₀).det| ≤ eF := by
    have ho : o ∈ Ω := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy))
    have hmoved : ‖(fun i l => mat y q₀ i l) - (fun i l => mat o q₀ i l)‖ ≤
        (kcol * (Qbar : ℝ)) * (Dcol : ℝ) := by
      apply hsup _ (mul_nonneg (mul_nonneg hkcol Qbar.coe_nonneg) Dcol.coe_nonneg)
      intro i l
      calc
        |mat y q₀ i l - mat o q₀ i l| ≤ (kcol * ‖q₀‖) * ‖inc y (u i) - inc o (u i)‖ :=
          (hentry y o q₀ q₀ i l).2.2
        _ ≤ (kcol * (Qbar : ℝ)) * (Dcol : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq₀ hkcol) (hdiff y hy i) (norm_nonneg _)
            (mul_nonneg hkcol Qbar.coe_nonneg)
    have h := hdetBox.dist_le_mul _ (hinBox y hy q₀ hq₀) _ (hinBox o ho q₀ hq₀)
    rw [Real.dist_eq, dist_eq_norm] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hmoved Kdet.coe_nonneg)).trans_eq
      (by dsimp only [eF]; ring)
  have hangle (y : E) (hy : y ∈ Ω) : LipschitzOnWith Lip (fun q => (mat y q).det)
      (Metric.closedBall q₀ angleRadius) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq q' hq'
    have hmoved : ‖(fun i l => mat y q i l) - (fun i l => mat y q' i l)‖ ≤
        (kcol * V) * dist q q' := by
      apply hsup _ (mul_nonneg hKV dist_nonneg)
      intro i l
      calc
        |mat y q i l - mat y q' i l| ≤ (kcol * ‖inc y (u i)‖) * dist q q' :=
          (hentry y y q q' i l).2.1
        _ ≤ (kcol * V) * dist q q' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcols y hy i) hkcol) dist_nonneg
    have h := hdetBox.dist_le_mul _ (hinBox y hy q (hqball q hq)) _ (hinBox y hy q' (hqball q' hq'))
    rw [dist_eq_norm (fun i l => mat y q i l) (fun i l => mat y q' i l)] at h
    calc
      dist (mat y q).det (mat y q').det ≤ (Kdet : ℝ) * ‖(fun i l => mat y q i l) - (fun i l => mat y q' i l)‖ := h
      _ ≤ (Kdet : ℝ) * ((kcol * V) * dist q q') := mul_le_mul_of_nonneg_left hmoved Kdet.coe_nonneg
      _ = (Lip : ℝ) * dist q q' := by
        simp only [Lip, NNReal.coe_mul, Real.coe_toNNReal _ hKV, mul_assoc]
  exact ⟨hframeDet, hangle⟩

/-- The actual frame columns and their changes from the center control the global packet
through a determinant bound chosen on a fixed coordinate box. -/
theorem mixed_integer_carrier_global_packet_weighted_jets_of_frame_columns
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {X : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape Krow : ℝ, 0 < Kshape ∧ 0 < Krow ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 < α →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let R_B := Krow / α
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    ∀ Qbar : ℝ≥0,
    let kcol := Kj * W
    ∃ Kdet : ℝ≥0, LipschitzOnWith Kdet (fun N : J → J → ℝ => Matrix.det (N : Matrix J J ℝ))
      (Metric.closedBall (0 : J → J → ℝ) (kcol * V * (Qbar : ℝ))) ∧
    ∀ Dcol : ℝ≥0,
    let Lip : ℝ≥0 := Kdet * Real.toNNReal (kcol * V)
    let eF := (Kdet : ℝ) * kcol * (Qbar : ℝ) * (Dcol : ℝ)
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (o : Eu n) (r : ℝ) (Z : Set (Eu n)),
    let Ω := Metric.ball o r
    Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (K : Set (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Eu n) ∞ X →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target →
    let f : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) f x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ f) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ f
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    ∀ (ξ₀ : StrongDual ℝ (Eu n)) (e₀ H₂ : ℝ), 0 ≤ H₂ →
    (∀ y ∈ Ω, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) y‖ ≤ H₂) →
    let κ := fun y : Eu n => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (y : Eu n) (q : Eu n →L[ℝ] ℂ) : Matrix J J ℝ := fun i l =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion y) (β l) (u i)
    ‖q₀‖ + max 0 (e₀ + 4 * H₂ * r) ≤ (Qbar : ℝ) →
    dist (κ o) q₀ ≤ e₀ →
    (∀ y ∈ Ω, ∀ i, ‖c.inclusion y (u i)‖ ≤ V) →
    (∀ y ∈ Ω, ∀ i, ‖c.inclusion y (u i) - c.inclusion o (u i)‖ ≤ (Dcol : ℝ)) →
    Δ + eF + (Lip : ℝ) * (e₀ + 4 * H₂ * r) ≤ |(mat o q₀).det| →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ x ∈ Z, ∀ v : Eu k, α * ‖v‖ ≤
      ‖CriticalEmbedding.NewBatch09.normalRowSynthesis μ f
        (fun i y => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))) x v‖) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    let Epacket := |μ| * w * CT + Cnor
    let A := Cfast * Epacket / Δ
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      (∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ Z,
        let price := max A (max 1 ((δ / w)^g) * (A / w))
        (‖WR (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WR ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) ∧
        (‖WI (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WI ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) := by
  classical
  obtain ⟨Kshape, Krow, hKs, hKr, hpacket⟩ :=
    mixed_integer_carrier_global_packet_weighted_jets_of_nominal_guard
      (ι := ι) (J := J) (F := F) (X := X) (p := p) (k := k) j
  refine ⟨Kshape, Krow, hKs, hKr, ?_⟩
  intro β u g P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hα hT₀ hF₀ hE₀
    hcG hG₀ R_B N Kj K₀ M W U
  obtain ⟨Cadj, hCadj, hbox, hglobal⟩ :=
    hpacket β u g P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hα hT₀ hF₀ hE₀ hcG hG₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro Qbar kcol
  obtain ⟨Kdet, hdetBox, hprices⟩ :=
    mixed_carrier_determinant_prices_of_kernel_columns j β u V hV Qbar
  refine ⟨Kdet, hdetBox, ?_⟩
  intro Dcol Lip eF L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ o r Z Ω hZ
    m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁ G d K hG hd hK hKΩ hΩd
    f μ H B TR TI frame strength himm hreserve hGj hH hs hshape row hrow hrowj
    hTR hTI hzero hframe hstrength i₀ c hchart a ξ₀ e₀ H₂ hH₂ hjet κ q₀ mat
    hcap hcenter hcols hdiff hmargin ξ mixed hshapeFloor hcost
  obtain ⟨hframeDet, hangle⟩ :=
    hprices Dcol o r c.inclusion q₀ (e₀ + 4 * H₂ * r) hcap hcols hdiff
  exact hglobal ell Δ hell hΔ hΔ₁ o r Z hZ m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    G d K hG hd hK hKΩ hΩd μ H B TR TI frame strength himm hreserve hGj hH hs hshape
    hrow hrowj hTR hTI hzero hframe hstrength i₀ c hchart ξ₀ Lip e₀ eF H₂ hH₂ hjet
    hcenter hframeDet hangle hmargin (fun x hx => hcols x (hZ hx)) hshapeFloor hcost

/-- The actual inclusion columns have fixed kernel coordinates. A lower bound for
the center coordinate and row readings controls both their values and their drift. -/
theorem mixed_carrier_kernel_columns_of_row_drift
    {J : Type*} {E : Type*} {S : Type*} {W : Type*} {F : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E → S →L[ℝ] W} {i₀ : E} (c : KernelAtlasChart B F i₀)
    (u : Module.Basis J ℝ F) (o : E) (r : ℝ) (hchart : Metric.ball o r ⊆ c.domain)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hεγ : ε < γ)
    (hanchor : o ∈ Metric.ball o r → ∀ s : S, γ * ‖s‖ ≤ ‖c.coordinates s‖ + ‖B o s‖)
    (hdrift : ∀ y ∈ Metric.ball o r, ‖B y - B o‖ ≤ ε) :
    let V := (∑ i, ‖u i‖) / (γ - ε)
    (∀ y ∈ Metric.ball o r, ∀ i, ‖c.inclusion y (u i)‖ ≤ V) ∧
    (∀ y ∈ Metric.ball o r, ∀ i, ‖c.inclusion y (u i) - c.inclusion o (u i)‖ ≤
      ε * V / γ) := by
  classical
  intro V
  have hker (y : E) (hy : y ∈ c.domain) (v : F) : B y (c.inclusion y v) = 0 := by
    rw [c.inclusion_eq y hy v]
    exact (c.fiberEquiv y hy v).property
  have hcoord (y : E) (hy : y ∈ c.domain) (v : F) : c.coordinates (c.inclusion y v) = v := by
    rw [c.inclusion_eq y hy v, c.coordinates_eq y hy, ContinuousLinearEquiv.symm_apply_apply]
  have hcenterRow (y : E) (hy : y ∈ Metric.ball o r) (v : F) :
      ‖B o (c.inclusion y v)‖ ≤ ε * ‖c.inclusion y v‖ := by
    have heq : B o (c.inclusion y v) = (B o - B y) (c.inclusion y v) := by
      rw [_root_.sub_apply, hker y (hchart hy) v, sub_zero]
    have hnorm : ‖B o - B y‖ ≤ ε := by
      rw [norm_sub_rev (B o) (B y)]
      exact hdrift y hy
    calc
      ‖B o (c.inclusion y v)‖ = ‖(B o - B y) (c.inclusion y v)‖ := congrArg norm heq
      _ ≤ ‖B o - B y‖ * ‖c.inclusion y v‖ := (B o - B y).le_opNorm _
      _ ≤ ε * ‖c.inclusion y v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  have hcols (y : E) (hy : y ∈ Metric.ball o r) (i : J) : ‖c.inclusion y (u i)‖ ≤ V := by
    have ho : o ∈ Metric.ball o r := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy))
    have h := hanchor ho (c.inclusion y (u i))
    rw [hcoord y (hchart hy)] at h
    have hcol := h.trans (add_le_add (le_refl ‖u i‖) (hcenterRow y hy (u i)))
    have hui : ‖u i‖ ≤ ∑ l, ‖u l‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg (u l)) (Finset.mem_univ i)
    change ‖c.inclusion y (u i)‖ ≤ (∑ l, ‖u l‖) / (γ - ε)
    apply (le_div_iff₀ (sub_pos.mpr hεγ)).2
    calc
      ‖c.inclusion y (u i)‖ * (γ - ε) =
          γ * ‖c.inclusion y (u i)‖ - ε * ‖c.inclusion y (u i)‖ := by ring
      _ ≤ ‖u i‖ := sub_le_iff_le_add.mpr hcol
      _ ≤ ∑ l, ‖u l‖ := hui
  refine ⟨hcols, ?_⟩
  intro y hy i
  have ho : o ∈ Metric.ball o r := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy))
  have h := hanchor ho (c.inclusion y (u i) - c.inclusion o (u i))
  have hcoordDiff : c.coordinates (c.inclusion y (u i) - c.inclusion o (u i)) = 0 := by
    rw [map_sub, hcoord y (hchart hy), hcoord o (hchart ho), sub_self]
  have hrowDiff : B o (c.inclusion y (u i) - c.inclusion o (u i)) = B o (c.inclusion y (u i)) := by
    rw [map_sub, hker o (hchart ho), sub_zero]
  rw [hcoordDiff, norm_zero, zero_add, hrowDiff] at h
  apply (le_div_iff₀ hγ).2
  calc
    ‖c.inclusion y (u i) - c.inclusion o (u i)‖ * γ = γ * ‖c.inclusion y (u i) - c.inclusion o (u i)‖ :=
      mul_comm _ _
    _ ≤ ‖B o (c.inclusion y (u i))‖ := h
    _ ≤ ε * ‖c.inclusion y (u i)‖ := hcenterRow y hy (u i)
    _ ≤ ε * V := mul_le_mul_of_nonneg_left (hcols y hy i) hε

/-- A single lower bound for the center row and its kernel coordinates, together with
the variation of the actual row on the open ball, controls the global packet. -/
theorem mixed_integer_carrier_global_packet_weighted_jets_of_kernel_row_drift
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {X : Type*} {n p k : ℕ}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape Krow : ℝ, 0 < Kshape ∧ 0 < Krow ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ ε γ α T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ ε → ε < γ → 0 < α →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let U₀ := ∑ i, ‖u i‖
    let V := U₀ / (γ - ε)
    let Dcol : ℝ≥0 := Real.toNNReal (ε * V / γ)
    let R_B := Krow / α
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj : ℝ, 0 ≤ Cadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    ∀ Qbar : ℝ≥0,
    let kcol := Kj * W
    ∃ Kdet : ℝ≥0, LipschitzOnWith Kdet (fun N : J → J → ℝ => Matrix.det (N : Matrix J J ℝ))
      (Metric.closedBall (0 : J → J → ℝ) (kcol * V * (Qbar : ℝ))) ∧
    let Lip : ℝ≥0 := Kdet * Real.toNNReal (kcol * V)
    let eF := (Kdet : ℝ) * kcol * (Qbar : ℝ) * (Dcol : ℝ)
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost p *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (o : Eu n) (r : ℝ) (Z : Set (Eu n)),
    let Ω := Metric.ball o r
    Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (K : Set (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Eu n) ∞ X →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target →
    let f : Eu n → Eu p := G ∘ (d.symm : Eu n → X)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k),
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) f x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ f) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ f
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    ∀ (ξ₀ : StrongDual ℝ (Eu n)) (e₀ H₂ : ℝ), 0 ≤ H₂ →
    (∀ y ∈ Ω, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) y‖ ≤ H₂) →
    let κ := fun y : Eu n => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (y : Eu n) (q : Eu n →L[ℝ] ℂ) : Matrix J J ℝ := fun i l =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion y) (β l) (u i)
    ‖q₀‖ + max 0 (e₀ + 4 * H₂ * r) ≤ (Qbar : ℝ) →
    dist (κ o) q₀ ≤ e₀ →
    (o ∈ Ω → ∀ z : S, γ * ‖z‖ ≤ ‖c.coordinates z‖ + ‖B o z‖) →
    (∀ y ∈ Ω, ‖B y - B o‖ ≤ ε) →
    Δ + eF + (Lip : ℝ) * (e₀ + 4 * H₂ * r) ≤ |(mat o q₀).det| →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    (∀ x ∈ Z, ∀ v : Eu k, α * ‖v‖ ≤
      ‖CriticalEmbedding.NewBatch09.normalRowSynthesis μ f
        (fun i y => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))) x v‖) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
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
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ f y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin p =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let ZR := Ω.indicator UR
    let ZI := Ω.indicator UI
    let WR := d.source.indicator (ZR ∘ (d : X → Eu n))
    let WI := d.source.indicator (ZI ∘ (d : X → Eu n))
    let Epacket := |μ| * w * CT + Cnor
    let A := Cfast * Epacket / Δ
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WR ∧ ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      (∀ y ∈ Ω, WR ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UR ∧
        WI ∘ (d.symm : Eu n → X) =ᶠ[𝓝 y] UI) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ Z,
        let price := max A (max 1 ((δ / w)^g) * (A / w))
        (‖WR (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WR ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) ∧
        (‖WI (d.symm x)‖ ≤ price ∧ ∀ i ≤ g,
          δ^i * ‖iteratedFDerivWithin ℝ (i+1) (WI ∘ (d.symm : Eu n → X)) d.target x‖ ≤ price) := by
  classical
  obtain ⟨Kshape, Krow, hKs, hKr, hpacket⟩ :=
    mixed_integer_carrier_global_packet_weighted_jets_of_frame_columns
      (ι := ι) (J := J) (F := F) (X := X) (p := p) (k := k) j
  refine ⟨Kshape, Krow, hKs, hKr, ?_⟩
  intro β u g P₀ P₁ R₀ ε γ α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hε hεγ hα hT₀ hF₀ hE₀
    hcG hG₀ U₀ V Dcol R_B N Kj K₀ M W U
  have hγ : 0 < γ := hε.trans_lt hεγ
  have hV : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (u i)) (sub_pos.mpr hεγ).le
  have hD : (Dcol : ℝ) = ε * V / γ := Real.coe_toNNReal _ (div_nonneg (mul_nonneg hε hV) hγ.le)
  obtain ⟨Cadj, hCadj, hbox, hQ⟩ :=
    hpacket β u g P₀ P₁ R₀ V α T₀ F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hα hT₀ hF₀ hE₀ hcG hG₀
  refine ⟨Cadj, hCadj, hbox, ?_⟩
  intro Qbar kcol
  obtain ⟨Kdet, hdetBox, hglobal⟩ := hQ Qbar
  refine ⟨Kdet, hdetBox, ?_⟩
  intro Lip eF L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ o r Z Ω hZ
    m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁ G d K hG hd hK hKΩ hΩd
    f μ H B TR TI frame strength himm hreserve hGj hH hs hshape row hrow hrowj
    hTR hTI hzero hframe hstrength i₀ c hchart a ξ₀ e₀ H₂ hH₂ hjet κ q₀ mat
    hcap hcenter hanchor hdrift hmargin ξ mixed hshapeFloor hcost
  obtain ⟨hcols, hdiff⟩ := mixed_carrier_kernel_columns_of_row_drift c u o r hchart γ ε
    hγ hε hεγ hanchor hdrift
  exact hglobal Dcol ell Δ hell hΔ hΔ₁ o r Z hZ m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    G d K hG hd hK hKΩ hΩd μ H B TR TI frame strength himm hreserve hGj hH hs hshape
    hrow hrowj hTR hTI hzero hframe hstrength i₀ c hchart ξ₀ e₀ H₂ hH₂ hjet hcap hcenter
    hcols (fun y hy i => (hdiff y hy i).trans_eq hD.symm) hmargin hshapeFloor hcost

/-- A bound for the first derivatives of the physical normal rows controls how far
the full shape operator moves between any two points of an open convex set. -/
theorem exists_physical_shape_row_lipschitz_price
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kdrift : ℝ, 0 < Kdrift ∧ ∀ (k p : ℕ) (μ : ℝ) (G : Eu n → Eu p)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
      (B : Eu n → S →L[ℝ] Eu k) (Ω : Set (Eu n)), IsOpen Ω → Convex ℝ Ω →
      (∀ y ∈ Ω, ∀ v z : Eu n,
        B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
          μ⁻¹ • ((frame y).comp (strength y)).adjoint
            ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
              (fderiv ℝ (fderiv ℝ G) y v z))) →
      let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
        (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
      (∀ i, ContDiffOn ℝ ∞ (row i) Ω) → ∀ R₁ : ℝ≥0,
      (∀ y ∈ Ω, (∑ i : Fin k, ‖iteratedFDeriv ℝ 1 (row i) y‖) ≤ (R₁ : ℝ)) →
      ContDiffOn ℝ ∞ B Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖B y - B x‖ ≤ (Kdrift * (R₁ : ℝ)) * ‖y - x‖ := by
  classical
  obtain ⟨Kdrift, hK, hsource⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  refine ⟨Kdrift, hK, ?_⟩
  intro k p μ G frame strength B Ω hΩ hconv hshape row hrow R₁ hsum
  have hbudget (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 1) (y : Eu n) (hy : y ∈ Ω) :
      (∑ i, (1 : ℝ)^r * ‖iteratedFDeriv ℝ r (row i) y‖) ≤ (R₁ : ℝ) * 1 := by
    have hr₁ : r = 1 := le_antisymm hr' hr
    subst r
    simpa only [one_pow, one_mul, mul_one] using hsum y hy
  obtain ⟨hB, hBjet⟩ := physical_shape_jets_of_local_row_bounds (g := 1) (Z := Ω)
    hΩ (by intro _ hx; exact hx) row B hrow Kdrift 1 (R₁ : ℝ) 1 hK.le zero_le_one
    (fun U hU hUΩ r b hr hb R hreg hR =>
      hsource k p r b μ hr hb U hU G frame strength B (fun y hy => hshape y (hUΩ hy))
        R hreg hR) hbudget
  have hderiv (y : Eu n) (hy : y ∈ Ω) : DifferentiableAt ℝ B y :=
    (hB.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hbound (y : Eu n) (hy : y ∈ Ω) : ‖fderiv ℝ B y‖ ≤ Kdrift * (R₁ : ℝ) := by
    simpa only [one_pow, one_mul, mul_one, norm_iteratedFDeriv_one] using
      hBjet 1 le_rfl le_rfl y hy
  exact ⟨hB, fun _ hx _ hy =>
    hconv.norm_image_sub_le_of_norm_fderiv_le hderiv hbound hx hy⟩

/-- A priced right inverse bounds the distance to the true kernel in the original
Hilbert norm. The comparison vector uses the same shape reading as the projection. -/
private theorem mixed_carrier_kernel_projection_error
    {S : Type*} {W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : S →L[ℝ] W) (R : W →L[ℝ] S) (hright : Function.RightInverse R b)
    (R_B : ℝ) (hnorm : ‖R‖ ≤ R_B) (z : S) :
    ‖z - (b.ker.orthogonalProjectionOnto z : S)‖ ≤ R_B * ‖b z‖ := by
  let k : b.ker := ⟨z - R (b z), by
    change b (z - R (b z)) = 0
    rw [map_sub, hright (b z), sub_self]⟩
  calc
    ‖z - (b.ker.orthogonalProjectionOnto z : S)‖ = ⨅ x : b.ker, ‖z - (x : S)‖ :=
      Submodule.starProjection_minimal (U := b.ker) z
    _ ≤ ‖z - (k : S)‖ :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ k
    _ = ‖R (b z)‖ := congrArg norm (show z - (z - R (b z)) = R (b z) by abel)
    _ ≤ ‖R‖ * ‖b z‖ := R.le_opNorm _
    _ ≤ R_B * ‖b z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

/-- Isometric coordinates on the reference kernel retain the two-term center price. -/
private theorem mixed_carrier_kernel_projection_joint_floor
    {S : Type*} {W : Type*} {F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : S →L[ℝ] W) (R : W →L[ℝ] S) (hright : Function.RightInverse R b)
    (R_B : ℝ) (hnorm : ‖R‖ ≤ R_B) (e : b.ker ≃ₗᵢ[ℝ] F) (z : S) :
    (1 / max 1 R_B) * ‖z‖ ≤ ‖e (b.ker.orthogonalProjectionOnto z)‖ + ‖b z‖ := by
  let p := b.ker.orthogonalProjectionOnto z
  let C := max 1 R_B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 R_B)
  have herror := mixed_carrier_kernel_projection_error b R hright R_B hnorm z
  have htotal : ‖z‖ ≤ C * (‖e p‖ + ‖b z‖) := by
    calc
      ‖z‖ = ‖(p : S) + (z - (p : S))‖ := congrArg norm (by abel)
      _ ≤ ‖(p : S)‖ + ‖z - (p : S)‖ := norm_add_le _ _
      _ ≤ ‖(p : S)‖ + R_B * ‖b z‖ := add_le_add (le_refl ‖(p : S)‖) herror
      _ = 1 * ‖e p‖ + R_B * ‖b z‖ := by simp only [Submodule.norm_coe, e.norm_map, one_mul]
      _ ≤ C * ‖e p‖ + C * ‖b z‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left 1 R_B) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right 1 R_B) (norm_nonneg _))
      _ = _ := (mul_add _ _ _).symm
  calc
    (1 / max 1 R_B) * ‖z‖ = ‖z‖ / C := by
      change (1 / C) * ‖z‖ = ‖z‖ / C
      simpa only [div_eq_mul_inv, one_mul] using mul_comm C⁻¹ ‖z‖
    _ ≤ _ := (div_le_iff₀ hC).mpr (htotal.trans_eq (mul_comm C _))

private theorem mixed_carrier_kernel_right_block_invertible_of_drift
    {S : Type*} {W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : S →L[ℝ] W) (hb : Function.Surjective b) (R : W →L[ℝ] S)
    (hright : Function.RightInverse R b) (R_B ε : ℝ) (hnorm : ‖R‖ ≤ R_B)
    (hsmall : R_B * ε < 1) (C : S →L[ℝ] W) (hdrift : ‖C - b‖ ≤ ε) :
    (supportedKernelRightBlock (supportedRankKernelChartOperator b hb C)).IsInvertible := by
  let A := supportedKernelRightBlock (supportedRankKernelChartOperator b hb C)
  have hRB : 0 ≤ R_B := (norm_nonneg R).trans hnorm
  have hker (u : b.kerᗮ) (hu : A u = 0) : u = 0 := by
    change (supportedRankKernelComplementEquiv b hb).symm (C (0 + (u : S))) = 0 at hu
    rw [zero_add] at hu
    have hCu : C (u : S) = 0 :=
      (supportedRankKernelComplementEquiv b hb).symm.injective (hu.trans (map_zero _).symm)
    have hbound : ‖b (u : S)‖ ≤ ε * ‖(u : S)‖ := calc
      ‖b (u : S)‖ = ‖(C - b) (u : S)‖ := by
        simp only [ContinuousLinearMap.sub_apply, hCu, zero_sub, norm_neg]
      _ ≤ ‖C - b‖ * ‖(u : S)‖ := (C - b).le_opNorm _
      _ ≤ ε * ‖(u : S)‖ := mul_le_mul_of_nonneg_right hdrift (norm_nonneg _)
    have hproj : b.ker.orthogonalProjectionOnto (u : S) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal u.property
    have hcontract : ‖(u : S)‖ ≤ (R_B * ε) * ‖(u : S)‖ := calc
      ‖(u : S)‖ ≤ R_B * ‖b (u : S)‖ := by
        simpa only [hproj, Submodule.coe_zero, sub_zero] using
          mixed_carrier_kernel_projection_error b R hright R_B hnorm (u : S)
      _ ≤ (R_B * ε) * ‖(u : S)‖ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound hRB
    have hzero : ‖(u : S)‖ = 0 := by
      by_contra h
      have hpos : 0 < ‖(u : S)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      have hlt := mul_lt_mul_of_pos_right hsmall hpos
      rw [one_mul] at hlt
      exact (not_lt_of_ge hcontract) hlt
    exact Subtype.ext (norm_eq_zero.mp hzero)
  have hinj : Function.Injective A := by
    intro u v huv
    apply sub_eq_zero.mp
    exact hker (u - v) (by rw [map_sub, huv, sub_self])
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- Choose normalized coordinates for the actual kernels throughout the prescribed open
set. The rows may vary by less than the reciprocal of the center section bound.
At the center the chart uses the chosen isometry on the orthogonal kernel projection. -/
theorem exists_normalized_kernel_chart_of_row_drift
    {X : Type*} {S : Type*} {W : Type*} {F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R_B ε : ℝ) (hsmall : R_B * ε < 1)
    (B : X → S →L[ℝ] W) {Ω : Set X} (hΩ : IsOpen Ω) (o : X) (ho : o ∈ Ω)
    (hB : ContDiffOn ℝ ∞ B Ω) (R : W →L[ℝ] S)
    (hright : Function.RightInverse R (B o)) (hnorm : ‖R‖ ≤ R_B)
    (hdrift : ∀ y ∈ Ω, ‖B y - B o‖ ≤ ε)
    (e : (B o).ker ≃ₗᵢ[ℝ] F) :
    let γ : ℝ := 1 / max 1 R_B
    ∃ c : KernelAtlasChart B F o, c.domain = Ω ∧
      c.coordinates = e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B o).ker.orthogonalProjectionOnto ∧
      c.inclusion o = (B o).ker.subtypeL.comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      0 < γ ∧ ∀ z : S, γ * ‖z‖ ≤ ‖c.coordinates z‖ + ‖B o z‖ := by
  classical
  let b := B o
  have hb : Function.Surjective b := hright.surjective
  let A := fun y : X => supportedKernelParametrization b hb (B y)
  have hinv (y : X) (hy : y ∈ Ω) :
      (supportedKernelRightBlock (supportedRankKernelChartOperator b hb (B y))).IsInvertible :=
    mixed_carrier_kernel_right_block_invertible_of_drift b hb R hright R_B ε hnorm hsmall
      (B y) (hdrift y hy)
  have hA : ContDiffOn ℝ ∞ A Ω := by
    intro y hy
    obtain ⟨T, hT⟩ := hinv y hy
    exact (supportedKernelParametrization_contDiffAt b hb (B y) T hT.symm).comp_contDiffWithinAt
      y (hB y hy)
  have hchart (y : X) (hy : y ∈ Ω) :
      ∃ φ : b.ker ≃L[ℝ] (B y).ker,
        (∀ v, (φ v : S) = A y v) ∧
        ∀ z : (B y).ker, φ.symm z = b.ker.orthogonalProjectionOnto (z : S) :=
    kernelParametrization_chart b hb (B y) (hinv y hy)
  choose φ hforward hback using hchart
  let c : KernelAtlasChart B F o := {
    domain := Ω
    isOpen_domain := hΩ
    center_mem := ho
    inclusion := fun y => (A y).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    smooth_inclusion := hA.clm_comp contDiffOn_const
    coordinates := e.toContinuousLinearEquiv.toContinuousLinearMap.comp b.ker.orthogonalProjectionOnto
    fiberEquiv := fun y hy => e.symm.toContinuousLinearEquiv.trans (φ y hy)
    inclusion_eq := fun y hy v => (hforward y hy (e.symm v)).symm
    coordinates_eq := fun y hy z => congrArg (fun v : b.ker => e v) (hback y hy z).symm }
  refine ⟨c, rfl, rfl, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have hfix (z : b.ker) : (φ o ho).symm z = z :=
      (hback o ho z).trans (b.ker.orthogonalProjectionOnto_mem_subspace_eq_self z)
    have hcenter : φ o ho (e.symm v) = e.symm v :=
      (hfix (φ o ho (e.symm v))).symm.trans ((φ o ho).symm_apply_apply (e.symm v))
    exact (hforward o ho (e.symm v)).symm.trans
      (congrArg (fun z : b.ker => (z : S)) hcenter)
  · exact one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 R_B))
  · intro z
    exact mixed_carrier_kernel_projection_joint_floor b R hright R_B hnorm e z

open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation in
/-- A floor for the installed normal rows gives a section of the same center row and
normalized kernel columns on the prescribed ball. The columns use the center isometry
that enters the nominal determinant of the integer carrier. -/
theorem exists_normalized_kernel_chart_of_physical_row_floor
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Krow : ℝ, 0 < Krow ∧ ∀ {p k : ℕ} {F : Type*} {J : Type*} [NormedAddCommGroup F]
      [NormedSpace ℝ F] [Fintype J] (u : Module.Basis J ℝ F)
      (μ : ℝ) (G : Eu n → Eu p) (frame : Eu n → Eu k →L[ℝ] Eu p)
      (strength : Eu n → Eu k →L[ℝ] Eu k) (B : Eu n → S →L[ℝ] Eu k)
      (o : Eu n) (r α ε : ℝ), 0 < r → 0 < α →
      ContDiffOn ℝ ∞ B (Metric.ball o r) →
      (∀ v t : Eu n, B o (j.symm (symmetricSquareProduct (Eu n) v t)) =
        μ⁻¹ • ((frame o).comp (strength o)).adjoint
          ((LinearMap.range (fderiv ℝ G o).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) o v t))) →
      (∀ z : Eu k, α * ‖z‖ ≤ ‖normalRowSynthesis μ G
        (fun (i : Fin k) y => frame y (strength y (EuclideanSpace.single i 1))) o z‖) →
      (∀ y ∈ Metric.ball o r, ‖B y - B o‖ ≤ ε) → ∀ e : (B o).ker ≃ₗᵢ[ℝ] F,
      let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B o)
      let R_B := Krow / α
      let γ := 1 / max 1 R_B
      let V := (∑ i, ‖u i‖) / (γ - ε)
      ε < γ → Function.RightInverse R (B o) ∧ ‖R‖ ≤ R_B ∧
        ∃ c : KernelAtlasChart B F o, c.domain = Metric.ball o r ∧
          c.inclusion o = (B o).ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
          (∀ y ∈ Metric.ball o r, Function.Surjective (B y)) ∧
          (∀ z : S, γ * ‖z‖ ≤ ‖c.coordinates z‖ + ‖B o z‖) ∧
          (∀ y ∈ Metric.ball o r, ∀ i, ‖c.inclusion y (u i)‖ ≤ V) ∧
          ∀ y ∈ Metric.ball o r, ∀ i, ‖c.inclusion y (u i) - c.inclusion o (u i)‖ ≤ ε * V / γ := by
  obtain ⟨Krow, hKrow, transfer⟩ := mixed_carrier_shape_row_conorm_transfer j
  refine ⟨Krow, hKrow, ?_⟩
  intro p k F J _ _ _ u μ G frame strength B o r α ε hr hα hB hshape hfloor hdrift e
    R R_B γ V hεγ
  have hadj (z : Eu k) : (α / Krow) * ‖z‖ ≤ ‖(B o).adjoint z‖ := by
    calc
      _ = (α * ‖z‖) / Krow := by ring
      _ ≤ _ := (div_le_iff₀ hKrow).mpr
        ((hfloor z).trans ((transfer p k μ G frame strength B o hshape z).trans_eq (mul_comm _ _)))
  have hs : Function.Surjective (B o) := by
    let L := (B o).comp (B o).adjoint
    have ker (z : Eu k) (hz : L z = 0) : z = 0 := by
      have adjZero : (B o).adjoint z = 0 := by
        by_contra hn
        have pos : 0 < inner ℝ ((B o).adjoint z) ((B o).adjoint z) := real_inner_self_pos.mpr hn
        rw [(B o).adjoint_inner_left, show B o ((B o).adjoint z) = 0 from hz, inner_zero_right] at pos
        exact (lt_irrefl _ pos)
      have h := hadj z
      rw [adjZero, norm_zero] at h
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos (div_pos hα hKrow) (norm_pos_iff.mpr hn))
    have hinj : Function.Injective L := by
      intro x y h
      exact sub_eq_zero.mp (ker (x - y) (by rw [map_sub, h, sub_self]))
    intro w
    obtain ⟨z, hz⟩ := ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj) w
    exact ⟨(B o).adjoint z, hz⟩
  have hR : Function.RightInverse R (B o) := metricRowRightInverse_rightInverse
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (fun z hz => real_inner_self_pos.mpr hz) (B o) hs
  have hnorm : ‖R‖ ≤ R_B := by
    simpa only [R, R_B, inv_div] using
      mixed_carrier_riesz_row_inverse_norm_le (B o) hs (div_pos hα hKrow) hadj
  have ho : o ∈ Metric.ball o r := Metric.mem_ball_self hr
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hdrift o ho)
  have hmax : 0 < max 1 R_B := zero_lt_one.trans_le (le_max_left _ _)
  have hsmall : R_B * ε < 1 := calc
    R_B * ε = ε * R_B := mul_comm _ _
    _ ≤ ε * max 1 R_B := mul_le_mul_of_nonneg_left (le_max_right _ _) hε
    _ < 1 := (lt_div_iff₀ hmax).mp hεγ
  obtain ⟨c, hdom, _, hcenter, hγ, hanchor⟩ := exists_normalized_kernel_chart_of_row_drift
    R_B ε hsmall B Metric.isOpen_ball o ho hB R hR hnorm hdrift e
  have hchart : Metric.ball o r ⊆ c.domain := hdom.ge
  have onto (y : Eu n) (hy : y ∈ Metric.ball o r) : Function.Surjective (B y) := by
    have hker : Module.finrank ℝ (B y).ker = Module.finrank ℝ (B o).ker :=
      ((c.fiberEquiv y (hchart hy)).symm.trans (c.fiberEquiv o (hchart ho))).toLinearEquiv.finrank_eq
    have top : (B o).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hs
    have full : Module.finrank ℝ (B o).toLinearMap.range = Module.finrank ℝ (Eu k) := calc
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (Eu k)) :=
        congrArg (fun V : Submodule ℝ (Eu k) => Module.finrank ℝ V) top
      _ = _ := by simp
    have atCenter := (B o).toLinearMap.finrank_range_add_finrank_ker
    have atPoint := (B y).toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ (B y).toLinearMap.ker = Module.finrank ℝ (B o).toLinearMap.ker at hker
    rw [full] at atCenter
    rw [hker] at atPoint
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    omega
  have hcols := mixed_carrier_kernel_columns_of_row_drift c u o r
    hchart γ ε hγ hε hεγ (fun _ => hanchor) hdrift
  exact ⟨hR, hnorm, c, hdom, hcenter, onto, hanchor, hcols.1, hcols.2⟩

open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation in
/-- A physical row floor at the center and a nominal determinant reserve on the prescribed
ball produce the global metric variation for the actual integer carrier. Both perturbed
maps use the original chart, phase, metric and forcing. -/
theorem mixed_integer_carrier_global_metric_identity_of_physical_row_floor
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Krow : ℝ, 0 < Krow ∧
    ∀ {ι : Type*} {J : Type*} {F : Type*} {X : Type*} {p k : ℕ}
      [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace X] [T2Space X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X]
      (G : X → Eu p) (d : OpenPartialHomeomorph X (Eu n)) (o : Eu n) (r : ℝ) (K : Set (Eu n))
      (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w μ : ℝ)
      (H : Eu n → S ≃L[ℝ] StrongDual ℝ S) (B : Eu n → S →L[ℝ] Eu k)
      (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu p) (strength : Eu n → Eu k →L[ℝ] Eu k)
      (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (e : (B o).ker ≃ₗᵢ[ℝ] F) (α ε : ℝ),
    let Ω := Metric.ball o r
    let f := G ∘ (d.symm : Eu n → X)
    0 < r → 0 < w → μ ≠ 0 → 0 < α →
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu p) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ X →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target → (∀ y ∈ Ω, Function.Injective (fderiv ℝ f y)) →
    (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ y ∈ Ω, ∀ t : S, t ≠ 0 → 0 < H y t t) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    (∀ y ∈ Ω, ∀ b : Eu k, frame y (strength y b) ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ) →
    (∀ y ∈ Ω, ∀ v z : Eu n, B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
      μ⁻¹ • ((frame y).comp (strength y)).adjoint
        ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ f) y v z))) →
    (∀ z : Eu k, α * ‖z‖ ≤ ‖normalRowSynthesis μ f
      (fun (i : Fin k) y => frame y (strength y (EuclideanSpace.single i 1))) o z‖) →
    (∀ y ∈ Ω, ‖B y - B o‖ ≤ ε) →
    let γ := 1 / max 1 (Krow / α)
    let V := (∑ i, ‖u i‖) / (γ - ε)
    let Dcol := Real.toNNReal (ε * V / γ)
    let kcol := ‖contractionKernelCovectorOperator j.toLinearMap‖ * ∑ l, ‖β l‖
    ε < γ → ∀ Qbar : ℝ≥0, ∃ Kdet : ℝ≥0,
      LipschitzOnWith Kdet (fun N : J → J → ℝ => Matrix.det (N : Matrix J J ℝ))
        (Metric.closedBall 0 (kcol * V * (Qbar : ℝ))) ∧
      let Lip := Kdet * Real.toNNReal (kcol * V)
      let eF := (Kdet : ℝ) * kcol * (Qbar : ℝ) * (Dcol : ℝ)
      let a := fun y : Eu n => ∏ l ∈ m.support, Complex.exp (Complex.I *
        ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
      let ξ := fun y : Eu n => ∑ l ∈ m.support,
        ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
      ∀ (ξ₀ : StrongDual ℝ (Eu n)) (e₀ H₂ Δ : ℝ), 0 ≤ H₂ → 0 < Δ →
        (∀ y ∈ Ω, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) y‖ ≤ H₂) →
        let q₀ := Complex.ofRealCLM.comp ξ₀
        let width := e₀ + 4 * H₂ * r
        let center := (B o).ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
        let nominal : Matrix J J ℝ := fun i l =>
          coordinatePencilOperator j (Complex.reCLM.comp q₀) center (β l) (u i)
        ‖q₀‖ + max 0 width ≤ (Qbar : ℝ) →
        dist ((-Complex.I * (w : ℂ) * (a o)⁻¹) • fderiv ℝ a o) q₀ ≤ e₀ →
        Δ + eF + (Lip : ℝ) * width ≤ |nominal.det| →
        GlobalCarrierMetricIdentity G d Ω K w μ j H B TR TI frame strength a ξ := by
  classical
  obtain ⟨Krow, hKrow, chart⟩ := exists_normalized_kernel_chart_of_physical_row_floor j
  refine ⟨Krow, hKrow, ?_⟩
  intro ι J F X p k _ _ _ _ _ _ _ _ G d o r K m φ wavelength w μ H B TR TI frame strength
    β u e α ε Ω f hr hw hμ hα hG hd hK hKΩ hΩd himm hfast hm hφ hH hTR hTI hzero
    hframe hstrength hn hshape hfloor hdrift γ V Dcol kcol hεγ Qbar
  have ho : o ∈ Ω := Metric.mem_ball_self hr
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  obtain ⟨_, hB, metric⟩ := mixed_integer_carrier_global_metric_identity_of_physical_rows
    G hG d hd hΩ hK hKΩ hΩd himm m φ wavelength hw hμ hfast hφ j H hH B
    TR TI hTR hTI hzero frame strength hframe hstrength hn hshape
  obtain ⟨_, _, c, hdom, hcenter, hs, _, hcols, hdiff⟩ :=
    chart u μ f frame strength B o r α ε hr hα hB (hshape o ho) hfloor hdrift e hεγ
  have hchart : Ω ⊆ c.domain := hdom.ge
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hdrift o ho)
  have hγ : 0 < γ := hε.trans_lt hεγ
  have hV : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (u i)) (sub_pos.mpr hεγ).le
  have hD : (Dcol : ℝ) = ε * V / γ := Real.coe_toNNReal _ (div_nonneg (mul_nonneg hε hV) hγ.le)
  obtain ⟨Kdet, hbox, prices⟩ := mixed_carrier_determinant_prices_of_kernel_columns j β u V hV Qbar
  refine ⟨Kdet, hbox, ?_⟩
  intro Lip eF a ξ ξ₀ e₀ H₂ Δ hH₂ hΔ hjet q₀ width center nominal hcap hbase hmargin
  obtain ⟨hmove, hangle⟩ := prices Dcol o r c.inclusion q₀ width hcap hcols
    (fun y hy i => (hdiff y hy i).trans_eq hD.symm)
  obtain ⟨_, hκ, reading⟩ := mixed_carrier_actual_pencil_coordinate c j β u m φ wavelength hw hfast
  let aE := fun y : Eu n => Complex.exp (Complex.I *
    ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
  let κE := fun y : Eu n => (-Complex.I * (w : ℂ) * (aE y)⁻¹) • fderiv ℝ aE y
  have hbaseE : dist (κE o) q₀ ≤ e₀ := calc
    dist (κE o) q₀ = dist ((-Complex.I * (w : ℂ) * (a o)⁻¹) • fderiv ℝ a o) q₀ :=
      congrArg (fun q : Eu n →L[ℝ] ℂ => dist q q₀) (congrFun hκ o).symm
    _ ≤ e₀ := hbase
  have hgap := mixed_carrier_nominal_gap_on_open_ball c j β u o r hchart m φ wavelength
    hw hH₂ hΔ hfast hm hφ hjet ξ₀ Lip e₀ eF hbaseE hmove hangle
    (by simpa only [hcenter] using hmargin)
  have hsolve (y : Eu n) (hy : y ∈ Ω) :
      Function.Bijective (normedMixedStressPencil j (B y) (ξ y)) := by
    have hreg (l : ι) (hl : l ∈ m.support) : ContDiffAt ℝ 2 (φ l) y :=
      (contDiffOn_infty.mp (hφ l hl) 2).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    have gap := hgap y hy
    rw [(reading y (hchart hy) hreg).1] at gap
    exact bijective_of_full_reading_det_ne_zero β u (c.fiberEquiv y (hchart hy))
      (normedMixedStressPencil j (B y) (ξ y)) (abs_pos.mp (hΔ.trans_le gap))
  exact metric hs hsolve

end CriticalEmbedding.Correction.IntegerCarriers

