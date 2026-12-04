import CriticalEmbedding.Convergence.ErrorTransferJets

/-! The physical residual inputs to the chart-series metric limit (TeX 3664–3694).
A single chart through the observation point is enough. -/

noncomputable section
open Manifold Bundle Set Filter
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence

open Correction.Phase1 Installation

/-- Componentwise eventual bounds in one basis control any fixed pair of
vectors. Each of the finitely many components may have a different threshold
and a different bound. -/
theorem eventually_bounded_bilinear_of_basis {d : ℕ} {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (T : ℕ → LinearMap.BilinForm ℝ Z) (J : E d →ₗ[ℝ] Z) (hJ : Function.Surjective J)
    (hb : ∀ k l : Fin d, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖T j (J (EuclideanSpace.single k 1)) (J (EuclideanSpace.single l 1))‖ ≤ C)
    (v w : Z) : ∃ C : ℝ, ∀ᶠ j in atTop, ‖T j v w‖ ≤ C := by
  classical
  obtain ⟨p, rfl⟩ := hJ v
  obtain ⟨q, rfl⟩ := hJ w
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  choose C hC using hb
  have hall : ∀ᶠ j in atTop, ∀ k l : Fin d, ‖T j (J (b k)) (J (b l))‖ ≤ C k l :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => by
      simpa only [b, EuclideanSpace.basisFun_apply] using hC k l
  refine ⟨∑ k, ∑ l, ‖b.repr p k‖ * (‖b.repr q l‖ * C k l), ?_⟩
  filter_upwards [hall] with j hj
  have hsum : T j (J p) (J q) =
      ∑ k, ∑ l, (b.repr p k) * ((b.repr q l) * T j (J (b k)) (J (b l))) := by
    conv_lhs => rw [← b.sum_repr p, ← b.sum_repr q]
    simp [map_sum, LinearMap.sum_apply, map_smul, Finset.mul_sum, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [norm_mul, norm_mul]
  gcongr
  exact hj k l


variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

theorem inverseChartTangent_surjective (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) {z : E n} (hz : z ∈ e.target) :
    Function.Surjective (inverseChartTangent e z) := by
  have hd : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) := ⟨
    (contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  exact (hd.symm.mfderiv_surjective hz).comp (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.surjective

theorem tangent_eventually_bound_of_chartComponents (H : ℕ → TensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source)
    (hb : ∀ k l : Fin n, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖chartBilinCoefficient e (H j) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (e x)‖ ≤ C) :
    ∀ v w : TangentSpace 𝓘(ℝ,E n) x, ∃ C : ℝ, ∀ᶠ j in atTop, ‖H j x v w‖ ≤ C := by
  have h' := eventually_bounded_bilinear_of_basis (fun j => H j (e.symm (e x)))
    (inverseChartTangent e (e x)).toLinearMap (inverseChartTangent_surjective e he (e.map_source hx))
    hb
  have hback : e.symm (e x) = x := e.left_inv hx
  rw [hback] at h'
  exact h'


/-- Only physical quantities enter the original normalized defect. -/
def physicalDividedResidual [IsManifold 𝓘(ℝ,E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (Fseq : ℕ → M → E (criticalDim n)) (μ : ℝ) (h : ℕ → ℝ) (j : ℕ) :
    TensorSection (I := 𝓘(ℝ,E n)) (M := M) :=
  fun x => ((μ^2) * h j)⁻¹ • originalResidual g (Fseq j) x

/-- In a dilated native chart, the normalized physical coefficient is exactly
the divided difference of the original metric and the actual native Gram
coefficient. The center and the chart length may be fixed across the sequence. -/
theorem physicalDividedResidual_native_component [IsManifold 𝓘(ℝ,E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (Fseq : ℕ → M → E (criticalDim n)) (μ : ℝ) (h : ℕ → ℝ) (j : ℕ)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (Fseq j))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y v w : E n) (hy : c + (s:ℝ) • y ∈ e.target) :
    let z := c + (s:ℝ) • y
    let J := inverseChartTangent e z
    let D := fderiv ℝ (nativePosition (Fseq j ∘ (e.symm : E n → M)) c s) y
    chartBilinCoefficient e (physicalDividedResidual g Fseq μ h j) v w z =
      ((μ^2)*h j)⁻¹ * (g.inner (e.symm z) (J v) (J w) - inner ℝ (D v) (D w)) := by
  let z := c + (s:ℝ) • y
  let J := inverseChartTangent e z
  have hn := Smoothing.native_originalResidual_apply g (Fseq j) hF e he c s y v w hy
  have hs := Smoothing.normalized_covariant_pullback_apply
    (originalResidual g (Fseq j) (e.symm z)) J.toLinearMap s.property.ne' v w
  exact congrArg (fun t : ℝ => ((μ^2)*h j)⁻¹ * t) (hn.trans hs).symm

/-- Divide the L03 outgoing defect by the next amplitude on the very same
physical map and the same chart component. This exposes the remaining h^(1/64)
in the L05 standardized tensor. -/
theorem physicalDividedResidual_next_component_le [IsManifold 𝓘(ℝ,E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (Fseq : ℕ → M → E (criticalDim n)) (μ : ℝ) (h : ℕ → ℝ) (j : ℕ)
    (hj : 0 < h j) (hn : h (j+1) = (h j) ^ (65/32 : ℝ))
    (e : OpenPartialHomeomorph M (E n)) (v w z : E n) (C : ℝ)
    (hao : ‖chartBilinCoefficient e (fun x => (μ^2)⁻¹ • originalResidual g (Fseq (j+1)) x)
       v w z‖ ≤ C * (h j)^(65/32+1/64 : ℝ)) :
    ‖chartBilinCoefficient e (physicalDividedResidual g Fseq μ h (j+1)) v w z‖ ≤
      C * (h j)^(1/64 : ℝ) := by
  have hnpos := Real.rpow_pos_of_pos hj (65/32 : ℝ)
  have hfactor : chartBilinCoefficient e (physicalDividedResidual g Fseq μ h (j+1)) v w z =
      (h (j+1))⁻¹ * chartBilinCoefficient e
        (fun x => (μ^2)⁻¹ • originalResidual g (Fseq (j+1)) x) v w z := by
    simp only [physicalDividedResidual, chartBilinCoefficient, mul_inv_rev, LinearMap.smul_apply,
      smul_eq_mul, mul_assoc]
  rw [hfactor, norm_mul, Real.norm_eq_abs, hn, abs_of_pos (inv_pos.mpr hnpos)]
  apply (mul_le_mul_of_nonneg_left hao (inv_nonneg.mpr hnpos.le)).trans_eq
  rw [Real.rpow_add hj]
  field_simp

/-- All three defect hypotheses of the pinned series theorem for the same
actual physical maps and the same independently prescribed metric. Each x may
use its own chart, component bounds and starting indices. -/
theorem physical_residual_limit_inputs [IsManifold 𝓘(ℝ,E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (Fseq : ℕ → M → E (criticalDim n)) {μ : ℝ} (hμ : μ ≠ 0)
    (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j) (hlim : Tendsto h atTop (𝓝 0))
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (E n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ x ∈ e.source ∧
      ∀ k l : Fin n, ∃ C : ℝ, ∀ᶠ j in atTop, ‖chartBilinCoefficient e
        (physicalDividedResidual g Fseq μ h j)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (e x)‖ ≤ C) :
    Tendsto (fun j => μ * Real.sqrt (h j)) atTop (𝓝 0) ∧
    (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x), ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖physicalDividedResidual g Fseq μ h j x v w‖ ≤ C) ∧
    (∀ j x, (g.inner x).toLinearMap₁₂ -
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ,E n)) (Fseq j) x =
        (μ * Real.sqrt (h j))^2 • physicalDividedResidual g Fseq μ h j x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Real.sqrt_zero, mul_zero] using hlim.sqrt.const_mul μ
  · intro x
    obtain ⟨e,he,hx,hb⟩ := hchart x
    exact tangent_eventually_bound_of_chartComponents (physicalDividedResidual g Fseq μ h)
      e he x hx hb
  · intro j x
    change originalResidual g (Fseq j) x = _ • (_ • originalResidual g (Fseq j) x)
    rw [smul_smul, mul_pow, Real.sq_sqrt (hpos j).le,
      mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 hμ) (hpos j).ne'), one_smul]

#print axioms eventually_bounded_bilinear_of_basis
#print axioms inverseChartTangent_surjective
#print axioms tangent_eventually_bound_of_chartComponents
#print axioms physicalDividedResidual
#print axioms physicalDividedResidual_native_component
#print axioms physicalDividedResidual_next_component_le
#print axioms physical_residual_limit_inputs

end CriticalEmbedding.Convergence
