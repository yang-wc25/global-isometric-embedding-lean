import CriticalEmbedding.Installation.NativeResidualJets

/-!
# The zero-order norm of the actual H2 discrepancy

In TeX 2278–2291 the choice of H2 accuracy controls the zeroth coefficient.
Real polarization transfers the diagonal inequality to the full operator
norm with constant one. Shrinking the terminal radius then controls the
positive derivatives of the same normalized tensor and the same slow map.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.Installation

open Phase1

/-- On a real inner product space, a diagonal quadratic bound for a
symmetric continuous bilinear form bounds its full operator norm. -/
theorem norm_symmetric_bilinear_le_of_diagonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (Q : X →L[ℝ] X →L[ℝ] ℝ)
    (hsym : ∀ v w, Q v w = Q w v) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ v, |Q v v| ≤ C * ‖v‖ ^ 2) : ‖Q‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro w hw
  have hpolar : Q (v+w) (v+w) - Q (v-w) (v-w) = 4 * Q v w := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym w v]
    ring
  have hpar := congrArg (fun t : ℝ => C * t) (parallelogram_law_with_norm ℝ v w)
  rw [hv, hw] at hpar
  have hp := abs_le.mp (hdiag (v+w))
  have hm := abs_le.mp (hdiag (v-w))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith only [hpolar, hpar, hp.1, hp.2, hm.1, hm.2]

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The actual H2 diagonal bound in the reduced metric and the chart upper
bound for the original metric control both inverse-chart slots together. -/
theorem initialSlowDefectCoordinates_norm_le (g g' : Reference.Draft.Metric n M)
    (hcomp : ∀ x v, g'.inner x v v ≤ g.inner x v v)
    (H : CovariantTwoTensorField n M) (hH : ∀ x, ((H x).toLinearMap₁₂).IsSymm) (u : M → E N)
    {η B : ℝ} (hη : 0 ≤ η)
    (herr : ∀ x v, v ≠ 0 →
      let d := g'.inner x v v - H x v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v v
      0 < d ∧ d < η * g'.inner x v v)
    (e : OpenPartialHomeomorph M (E n)) (z : E n)
    (hupper : ∀ v : E n, let D := inverseChartDifferential e z
      g.inner (e.symm z) (D v) (D v) ≤ B ^ 2 * ‖v‖ ^ 2) :
    ‖initialSlowDefectCoordinates g' H u e z‖ ≤ η * B ^ 2 := by
  let D := inverseChartDifferential e z
  let x := e.symm z
  apply norm_symmetric_bilinear_le_of_diagonal _ _ (mul_nonneg hη (sq_nonneg _))
  · intro v
    by_cases hzero : D v = 0
    · change |g'.inner x (D v) (D v) - H x (D v) (D v) -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x (D v) (D v)| ≤ _
      rw [hzero]
      simpa only [map_zero, LinearMap.zero_apply, zero_apply, sub_zero, abs_zero]
        using mul_nonneg (mul_nonneg hη (sq_nonneg B)) (sq_nonneg ‖v‖)
    · obtain ⟨hpos, hlt⟩ := herr x (D v) hzero
      change |g'.inner x (D v) (D v) - H x (D v) (D v) -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x (D v) (D v)| ≤ _
      rw [abs_of_pos hpos]
      exact hlt.le.trans ((mul_le_mul_of_nonneg_left ((hcomp x (D v)).trans (hupper v)) hη).trans_eq
        (mul_assoc _ _ _).symm)
  · intro v w
    change g'.inner x (D v) (D w) - H x (D v) (D w) -
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x (D v) (D w) = _
    have hdebit : H x (D v) (D w) = H x (D w) (D v) := (hH x).eq _ _
    rw [g'.symm x (D v) (D w), hdebit,
      (GlobalEmbedding.Paper.inducedMetric_isPosSemidef (I := 𝓘(ℝ, E n)) u x).isSymm.eq (D v) (D w)]
    rfl

private theorem norm_inv_sq_smul_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : X) {μ C : ℝ} (hμ : 0 < μ) (hq : ‖q‖ ≤ C) : ‖(μ^2)⁻¹ • q‖ ≤ C / μ^2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hμ)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (sq_nonneg μ))

set_option synthInstance.maxHeartbeats 120000 in
/-- Normalization by the positive slope square divides precisely the H2
zeroth-order price. -/
theorem normalized_initialSlowDefectCoordinates_norm_le (g g' : Reference.Draft.Metric n M)
    (hcomp : ∀ x v, g'.inner x v v ≤ g.inner x v v)
    (H : CovariantTwoTensorField n M) (hH : ∀ x, ((H x).toLinearMap₁₂).IsSymm) (u : M → E N)
    {η B μ : ℝ} (hη : 0 ≤ η) (hμ : 0 < μ)
    (herr : ∀ x v, v ≠ 0 →
      let d := g'.inner x v v - H x v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v v
      0 < d ∧ d < η * g'.inner x v v)
    (e : OpenPartialHomeomorph M (E n)) (z : E n)
    (hupper : ∀ v : E n, let D := inverseChartDifferential e z
      g.inner (e.symm z) (D v) (D v) ≤ B ^ 2 * ‖v‖ ^ 2) :
    ‖(μ ^ 2)⁻¹ • initialSlowDefectCoordinates g' H u e z‖ ≤ η * B ^ 2 / μ ^ 2 := by
  have h := initialSlowDefectCoordinates_norm_le g g' hcomp H hH u hη herr e z hupper
  exact norm_inv_sq_smul_le (initialSlowDefectCoordinates g' H u e z) hμ h

set_option synthInstance.maxHeartbeats 120000 in
/-- With the H2 zeroth-order price inside the prescribed tolerance, one
radius controls every discrepancy derivative through order J, as well as
all slow position derivatives from order two. -/
theorem exists_finite_initialSlowDefect_all_orders {ι : Type*} [Finite ι]
    (g g' : Reference.Draft.Metric n M) (hcomp : ∀ x v, g'.inner x v v ≤ g.inner x v v)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (u : M → E N) (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ u)
    (e : ι → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    {η B μ ε : ℝ} (hη : 0 ≤ η) (hμ : 0 < μ) (hε : 0 < ε) (hbudget : η * B ^ 2 / μ ^ 2 ≤ ε)
    (hupper : ∀ i, ∀ z ∈ K i, ∀ v : E n, let D := inverseChartDifferential (e i) z
      g.inner ((e i).symm z) (D v) (D v) ≤ B ^ 2 * ‖v‖ ^ 2)
    (herr : ∀ x v, v ≠ 0 →
      let d := g'.inner x v v - H x v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v v
      0 < d ∧ d < η * g'.inner x v v) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ i, ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ s₀ →
      ∀ (c y : E n), c + (s : ℝ) • y ∈ K i →
        (∀ k, 2 ≤ k → k ≤ J →
          ‖iteratedFDeriv ℝ k (nativePosition (u ∘ ((e i).symm : E n → M)) c s) y‖ / μ ≤ ε) ∧
        (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ ^ 2)⁻¹ •
          initialSlowDefectCoordinates g' H u (e i) (c + (s : ℝ) • z)) y‖ ≤ ε) := by
  obtain ⟨s₀, hs₀, hs⟩ := exists_finite_initialSlowDefect_radius g' H hH u hu e he K hK hKe μ ε hμ hε J
  refine ⟨s₀, hs₀, ?_⟩
  intro i s hsmall c y hy
  obtain ⟨hm, hd⟩ := hs i s hsmall c y hy
  refine ⟨hm, ?_⟩
  intro j hj
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (normalized_initialSlowDefectCoordinates_norm_le g g' hcomp H hH.1 u hη hμ herr
      (e i) _ (hupper i _ hy)).trans hbudget
  | succ j => exact hd (j+1) (by omega) hj

#print axioms norm_symmetric_bilinear_le_of_diagonal
#print axioms initialSlowDefectCoordinates_norm_le
#print axioms normalized_initialSlowDefectCoordinates_norm_le
#print axioms exists_finite_initialSlowDefect_all_orders

end CriticalEmbedding.Installation
