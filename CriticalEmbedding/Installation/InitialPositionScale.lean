import CriticalEmbedding.Installation.SlowRadius

/-!
# Actual initial position jets at the coupled stage scales

For the fixed physical map, TeX 2278–2287 chooses a base radius only after
the amplitude and the map. At scale rτ the stage slope is Aτ. A positive
derivative of the initial first frame gains the base radius even when τ
has no positive lower bound. The estimates keep the same physical point.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.Installation

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- The actual centered position has one fewer scale factor than its order.
For order j+2, division by the coupled slope cancels one more factor. -/
theorem coupled_weighted_physical_position_norm (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (r τ A : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hA : 0 < A)
    (j : ℕ) (y : E n) (hy : c + (r*τ) • y ∈ e.target) :
    let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
    ‖iteratedFDeriv ℝ (j+2)
      (nativePosition (F ∘ (e.symm : E n → M)) c s) y‖ / (A*τ) =
      (s : ℝ)^j * ‖iteratedFDeriv ℝ (j+2) (F ∘ (e.symm : E n → M))
        (c + (s : ℝ) • y)‖ / (A/r) := by
  intro s
  have hsmooth : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) (c + (s : ℝ) • y) :=
    ((hF (e.symm _)).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he hy)).contDiffAt
  rw [iteratedFDeriv_nativePosition_succ _ c s (j+1) y
    (hsmooth.of_le (by simp)), norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos s.property _), pow_succ]
  change (r*τ)^j * (r*τ) * _ / (A*τ) = (r*τ)^j * _ / (A/r)
  field_simp [hA.ne', hr.ne', hτ.ne']

/-- The same smooth global map and finite physical chart menu admit one
base radius for all positive stage ratios at most one, every center,
and the complete requested finite family of higher position derivatives. -/
theorem exists_finite_coupled_initial_position_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hKe : ∀ i, K i ⊆ (e i).target)
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (J : ℕ) :
    ∃ rmax > (0 : ℝ), ∀ r : ℝ, ∀ hr : 0 < r, r ≤ rmax →
      ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 → ∀ i (c y : E n),
        c + (r*τ) • y ∈ K i → ∀ j ≤ J,
        let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
        ‖iteratedFDeriv ℝ (j+2)
          (nativePosition (F ∘ ((e i).symm : E n → M)) c s) y‖ / (A*τ) ≤ ε := by
  obtain ⟨rmax, hmax, hbase⟩ := exists_finite_native_slow_radius F hF e he
    (fun _ _ => (0 : ℝ)) (fun _ => contDiffOn_const) K hK hKe A ε hA hε (J+2)
  refine ⟨rmax, hmax, ?_⟩
  intro r hr hrmax τ hτ hτ1 i c y hz j hj s
  let z := c + (r*τ) • y
  have hz0 : z + (r*(1 : ℝ)) • (0 : E n) ∈ (e i).target := by
    simpa only [smul_zero, add_zero] using hKe i hz
  have hid := coupled_weighted_physical_position_norm F hF (e i) (he i)
    z r 1 A hr one_pos hA j 0 hz0
  simp only [mul_one, smul_zero, add_zero] at hid
  have base := (hbase i ⟨r, hr⟩ hrmax z 0
    (by simpa only [smul_zero, add_zero] using hz)).1 (j+2) (by omega) (by omega)
  have hp : r^j * ‖iteratedFDeriv ℝ (j+2) (F ∘ ((e i).symm : E n → M)) z‖ /
      (A/r) ≤ ε := hid.symm.trans_le base
  apply (coupled_weighted_physical_position_norm F hF (e i) (he i)
    c r τ A hr hτ hA j y (hKe i hz)).trans_le
  have hs : r*τ ≤ r := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ1 hr.le
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hr.le hτ.le) hs j) (norm_nonneg _))
    (div_nonneg hA.le hr.le)).trans hp

#print axioms coupled_weighted_physical_position_norm
#print axioms exists_finite_coupled_initial_position_radius

end CriticalEmbedding.Installation
