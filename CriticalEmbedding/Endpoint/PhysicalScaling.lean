import Smoothing.WeightedActualInverse

/-!
# The increment in a single physical coordinate chart

Manuscript lines 3314–3316 and 3664–3669 use the same positive spatial
scale `s` for every operation. Its order `k` derivative contributes a
factor `(s * μ) * (s⁻¹)^k`, including the position estimate at `k = 0`.
-/

open Set GlobalEmbedding.Continuation

namespace CriticalEmbedding.Endpoint

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact tensor identity for an increment in physical coordinates. The native
representative needs order `k` regularity only on its open coordinate domain. -/
theorem physicalIncrement_iteratedFDeriv (s : {r : ℝ // 0 < r}) (μ : ℝ)
    (c : X) (native : X → V) (k : ℕ) {O : Set X} (hO : IsOpen O)
    (hreg : ContDiffOn ℝ k native O) {x : X} (hx : (s : ℝ)⁻¹ • (x - c) ∈ O) :
    iteratedFDeriv ℝ k (fun z ↦ ((s : ℝ) * μ) • native ((s : ℝ)⁻¹ • (z - c))) x =
      (((s : ℝ) * μ) * ((s : ℝ)⁻¹)^k) • iteratedFDeriv ℝ k native ((s : ℝ)⁻¹ • (x - c)) := by
  let L := slowDilation (D := X) (s : ℝ)⁻¹ (inv_ne_zero s.property.ne')
  have hy : L (x - c) ∈ O := hx
  have hcomp : ContDiffAt ℝ k (native ∘ L) (x - c) :=
    (hreg.contDiffAt (hO.mem_nhds hy)).comp _ L.contDiff.contDiffAt
  have hjet : iteratedFDeriv ℝ k (native ∘ L) (x - c) =
      ((s : ℝ)⁻¹)^k • iteratedFDeriv ℝ k native (L (x - c)) :=
    iteratedFDeriv_slowDilation native (s : ℝ)⁻¹ (inv_ne_zero s.property.ne') k (x - c)
  change iteratedFDeriv ℝ k (fun z ↦ (fun y ↦ ((s : ℝ) * μ) • (native ∘ L) y) (z - c)) x = _
  rw [iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun y ↦ ((s : ℝ) * μ) • (native ∘ L) y) k c x,
    iteratedFDeriv_const_smul_apply' hcomp, hjet, smul_smul]
  simp only [L, slowDilation_apply]

/-- An actual physical chart representative equal to the rescaled increment
on a window inherits the native derivative bound throughout that window. -/
theorem physicalIncrement_norm_le (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (c : X) (native actual : X → V) (k : ℕ) {O P : Set X} (hO : IsOpen O) (hP : IsOpen P)
    (hreg : ContDiffOn ℝ k native O) (hmap : MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) P O)
    (hid : EqOn actual (fun z ↦ ((s : ℝ) * μ) • native ((s : ℝ)⁻¹ • (z - c))) P)
    {B : ℝ} (hbound : ∀ y ∈ O, ‖iteratedFDeriv ℝ k native y‖ ≤ B) {x : X} (hx : x ∈ P) :
    ‖iteratedFDerivWithin ℝ k actual P x‖ ≤ ((s : ℝ) * μ) * ((s : ℝ)⁻¹)^k * B := by
  have hfactor : 0 ≤ ((s : ℝ) * μ) * ((s : ℝ)⁻¹)^k :=
    mul_nonneg (mul_nonneg s.property.le hμ) (pow_nonneg (inv_nonneg.mpr s.property.le) _)
  rw [iteratedFDerivWithin_congr hid hx k, iteratedFDerivWithin_of_isOpen k hP hx,
    physicalIncrement_iteratedFDeriv s μ c native k hO hreg (hmap hx), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hfactor]
  exact mul_le_mul_of_nonneg_left (hbound _ (hmap hx)) hfactor

end CriticalEmbedding.Endpoint
