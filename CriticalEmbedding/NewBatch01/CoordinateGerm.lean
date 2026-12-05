module

public import CriticalEmbedding.NewBatch01.CoordinateDetection
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Tactic.Ring

/-!
# Detecting a quadratic through a differentiable coordinate germ

Only the first derivative of the coordinate map is used. The constant and linear
parts are removed before dividing the quadratic term by the squared ray parameter.
No claim is made that composition with a nonlinear map preserves polynomial degree.
-/

public section

noncomputable section

open Filter Topology

namespace CriticalEmbedding.NewBatch01

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite-dimensional real quadratic form is continuous by its actual associated
bilinear form, with no additional continuity oracle. -/
theorem continuous_quadratic_of_finiteDimensional [FiniteDimensional ℝ F]
    (Q : QuadraticForm ℝ F) : Continuous Q := by
  have h : Continuous (fun x : F => Q.associated x x) :=
    (Q.associated.toContinuousBilinearMap).continuous₂.comp₂
    (continuous_id : Continuous (fun x : F => x)) continuous_id
  simpa only [QuadraticMap.associated, QuadraticMap.associated_eq_self_apply] using h

/-- The normalized ray in a genuine differentiable chart tends to its actual
derivative, on the punctured neighborhood required for division. -/
theorem tendsto_coordinate_ray (φ : E → F) (A : E →L[ℝ] F)
    (hφ : HasFDerivAt φ A 0) (h0 : φ 0 = 0) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ • φ (t • v)) (𝓝[≠] 0) (𝓝 (A v)) := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hc : HasDerivAt (fun t : ℝ => φ (t • v)) (A v) 0 := by
    simpa only [Function.comp_def] using hφ.comp_hasDerivAt_of_eq 0 hv (by simp)
  simpa only [zero_add, zero_smul, h0, sub_zero] using hc.tendsto_slope_zero

/-- Vanishing on the images of each detector ray near the chart center kills
all homogeneous parts. The permitted neighborhood may depend on the ray. -/
theorem affine_parts_eq_zero_of_coordinate_rays
    (b : Module.Basis ι ℝ E) (S : Set E) (hS0 : (0 : E) ∈ S)
    (haxis : ∀ i, b i ∈ S) (hpair : ∀ i j, b i + b j ∈ S)
    (φ : E → F) (A : E ≃L[ℝ] F)
    (hφ : HasFDerivAt φ A.toContinuousLinearMap 0) (h0 : φ 0 = 0)
    (c : ℝ) (L : F →L[ℝ] ℝ) (Q : QuadraticForm ℝ F) (hQ : Continuous Q)
    (hz : ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, c + L (φ (t • v)) + Q (φ (t • v)) = 0) :
    c = 0 ∧ L = 0 ∧ Q = 0 := by
  have hc : c = 0 := by
    simpa only [zero_smul, h0, map_zero, add_zero] using (hz 0 hS0).self_of_nhds
  subst c
  have hLv (v : E) (hv : v ∈ S) : L (A v) = 0 := by
    let g : ℝ → F := fun t => t⁻¹ • φ (t • v)
    have hg : Tendsto g (𝓝[≠] 0) (𝓝 (A v)) :=
      tendsto_coordinate_ray φ A.toContinuousLinearMap hφ h0 v
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t => L (g t) + t * Q (g t))
        (𝓝[≠] 0) (𝓝 (L (A v))) := by
      simpa only [zero_mul, add_zero, Function.comp_apply] using
        (L.continuous.continuousAt.tendsto.comp hg).add
          (ht.mul (hQ.continuousAt.tendsto.comp hg))
    have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, L (g t) + t * Q (g t) = 0 := by
      filter_upwards [(hz v hv).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t hzt htn
      have ht0 : t ≠ 0 := htn
      have hrepr : φ (t • v) = t • g t := by
        dsimp [g]
        rw [smul_inv_smul₀ ht0]
      have hm : t * (L (g t) + t * Q (g t)) = 0 := by
        have hh := hzt
        rw [hrepr, map_smul, QuadraticMap.map_smul] at hh
        simp only [zero_add, smul_eq_mul] at hh
        calc
          t * (L (g t) + t * Q (g t)) = t * L (g t) + (t * t) * Q (g t) := by ring
          _ = 0 := hh
      exact (mul_eq_zero.mp hm).resolve_left ht0
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  have hL : L = 0 := by
    have hl : L.toLinearMap.comp A.toLinearMap = 0 := by
      apply b.ext
      intro i
      exact hLv (b i) (haxis i)
    ext x
    obtain ⟨v, rfl⟩ := A.surjective x
    exact congrArg (fun f : E →ₗ[ℝ] ℝ => f v) hl
  have hQv (v : E) (hv : v ∈ S) : Q (A v) = 0 := by
    have hg := tendsto_coordinate_ray φ A.toContinuousLinearMap hφ h0 v
    have hlim := hQ.continuousAt.tendsto.comp hg
    have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, Q (t⁻¹ • φ (t • v)) = 0 := by
      filter_upwards [(hz v hv).filter_mono nhdsWithin_le_nhds] with t hzt
      have hq : Q (φ (t • v)) = 0 := by simpa [hL] using hzt
      rw [QuadraticMap.map_smul, hq, smul_zero]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  exact ⟨rfl, hL, quadratic_eq_zero_of_equiv_basis_tests b A.toLinearEquiv Q
    (fun i => hQv (b i) (haxis i)) (fun i j => hQv (b i + b j) (hpair i j))⟩

end CriticalEmbedding.NewBatch01
