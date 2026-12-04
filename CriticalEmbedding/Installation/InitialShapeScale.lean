import CriticalEmbedding.Installation.InitialShapeRadius
/-!
# Native shape estimates at the coupled installation scales

TeX 2026–2032 and 2284–2287 set the physical normalization to A/r.
At a smaller scale rτ the corresponding slope is Aτ. Both estimates
below evaluate the two coordinate slots at the same physical chart point.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation
private theorem jet_norm_smul {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {j : ℕ}
    (a : ℝ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) W) :
    ‖a • T‖ = ‖a‖ * ‖T‖ := norm_smul a T
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The normalized derivative of the actual native projected Hessian is the
weighted physical derivative divided by A/r. This identity holds for every
positive ratio. The inequality τ ≤ 1 is used only for the bound below. -/
theorem coupled_weighted_physical_shape_norm (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (r τ A : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hA : 0 < A) (j : ℕ) (y : E n)
    (hy : c + (r*τ) • y ∈ e.target) :
    let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
    ‖iteratedFDeriv ℝ j (nativeSecondFormArray (nativePosition (F ∘ (e.symm : E n → M)) c s)) y‖ / (A*τ) =
      (s : ℝ)^j * ‖iteratedFDeriv ℝ j (chartSecondFormArray F e) (c + (s : ℝ) • y)‖ / (A / r) := by
  intro s
  rw [iteratedFDeriv_nativeSecondFormArray F hF hi e he c s j y hy, jet_norm_smul,
    Real.norm_eq_abs, abs_of_pos (pow_pos s.property _), pow_succ]
  change (r*τ)^j * (r*τ) * _ / (A*τ) = (r*τ)^j * _ / (A/r)
  field_simp [hA.ne', hr.ne', hτ.ne']

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- One physical chart family and one fixed smooth immersion admit a common
radius before the base radius, positive scale ratio, center and observation
point. There is no positive lower bound on the ratio. -/
theorem exists_finite_coupled_initial_shape_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (J : ℕ) :
    ∃ rmax > (0 : ℝ), ∀ r : ℝ, ∀ hr : 0 < r, r ≤ rmax →
      ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 → ∀ i (c y : E n), c + (r*τ) • y ∈ K i →
      ∀ j ≤ J,
        let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
        ‖iteratedFDeriv ℝ j (nativeSecondFormArray
          (nativePosition (F ∘ ((e i).symm : E n → M)) c s)) y‖ / (A*τ) ≤ ε := by
  obtain ⟨rmax, hmax, hbase⟩ :=
    exists_finite_native_initial_shape_radius F hF hi e he K hK hKe A ε hA hε J
  refine ⟨rmax, hmax, ?_⟩
  intro r hr hrmax τ hτ hτ1 i c y hz j hj s
  let z := c + (r*τ) • y
  have hz0 : z + (r*(1 : ℝ)) • (0 : E n) ∈ (e i).target := by
    simpa only [smul_zero, add_zero] using hKe i hz
  have hid := coupled_weighted_physical_shape_norm F hF hi (e i) (he i)
    z r 1 A hr one_pos hA j 0 hz0
  simp only [mul_one, smul_zero, add_zero] at hid
  have base := hbase i ⟨r, hr⟩ hrmax z 0 (by simpa only [smul_zero, add_zero] using hz) j hj
  have hp : r^j * ‖iteratedFDeriv ℝ j (chartSecondFormArray F (e i)) z‖ / (A/r) ≤ ε :=
    hid.symm.trans_le base
  apply (coupled_weighted_physical_shape_norm F hF hi (e i) (he i)
    c r τ A hr hτ hA j y (hKe i hz)).trans_le
  have hs : r*τ ≤ r := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ1 hr.le
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr.le hτ.le) hs j)
      (norm_nonneg _)) (div_nonneg hA.le hr.le)).trans hp

#print axioms coupled_weighted_physical_shape_norm
#print axioms exists_finite_coupled_initial_shape_radius
end CriticalEmbedding.Installation
