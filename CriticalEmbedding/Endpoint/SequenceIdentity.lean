import CriticalEmbedding.Installation.Bridges
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Identities for the physical correction sequence

TeX 3295–3316, 3518–3529 and 3662–3676. Here `U j` is the increment in
physical coordinates, including the fixed spatial and displacement scales.
The initial term is the installed `F 0`. The size of the admissible
corrections and their chart estimates are supplied by the construction.
-/

open Bundle Filter Manifold
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.Endpoint

/-- The actual recurrence identifies each map with the finite sum through
the previous operation, as an equality of functions usable under a derivative. -/
theorem actualIterate_eq_partialSum {X V : Type*} [AddCommMonoid V]
    (F U : ℕ → X → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x) (j : ℕ) :
    F j = fun x ↦ F 0 x + ∑ i ∈ Finset.range j, U i x := by
  funext x
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hstep j x, ih, Finset.sum_range_succ, add_assoc]

/-- The physical iterates converge pointwise to the precise series map
appearing in the metric limit theorem. -/
theorem actualIterate_tendsto_series {X V : Type*} [NormedAddCommGroup V]
    (F U : ℕ → X → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (x : X) (hs : Summable (fun j ↦ U j x)) :
    Tendsto (fun j ↦ F j x) atTop (𝓝 (F 0 x + ∑' j, U j x)) := by
  apply (hs.hasSum.tendsto_sum_nat.const_add (F 0 x)).congr'
  exact Eventually.of_forall fun j ↦ (congrFun (actualIterate_eq_partialSum F U hstep j) x).symm

/-- With fixed μ, the defect factor δ = μ√h vanishes along the same operations. -/
theorem physicalDefectScale_tendsto_zero (μ : ℝ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j ↦ μ * Real.sqrt (h j)) atTop (𝓝 0) := by
  simpa using hh.sqrt.const_mul μ

/-- The amplitude update does not restart at block boundaries (TeX 3485,
3591–3594 and 3674). Positivity and decay follow for the actual operation index. -/
theorem amplitude_of_power_recurrence (h : ℕ → ℝ) (q : ℝ) (hq : 1 < q)
    (hpos : 0 < h 0) (hsmall : h 0 < 1) (hnext : ∀ j, h (j + 1) = (h j) ^ q) :
    (∀ j : ℕ, h j = h 0 ^ (q ^ j)) ∧ (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) := by
  have hformula (j : ℕ) : h j = h 0 ^ (q ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [hnext j, ih, pow_succ, Real.rpow_mul hpos.le]
  refine ⟨hformula, ?_, ?_⟩
  · intro j
    rw [hformula j]
    exact Real.rpow_pos_of_pos hpos _
  · have hlim := (tendsto_rpow_atTop_of_base_lt_one (h 0)
        (neg_one_lt_zero.trans hpos) hsmall).comp (tendsto_pow_atTop_atTop_of_one_lt hq)
    exact hlim.congr' (Eventually.of_forall fun j ↦ (hformula j).symm)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)

/-- The normalized full physical deficit of the given original metric at P
(TeX 3353–3355). The formulas below use the positive scales of the iteration. -/
noncomputable def normalizedPhysicalResidual
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (P : M → E (criticalDim n)) (μ a : ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace IM x) :=
  (μ ^ 2 * a)⁻¹ • Installation.originalResidual g P x

/-- Undo the normalization on the entire original bilinear tensor. -/
theorem originalResidual_eq_smul_normalized
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (P : M → E (criticalDim n)) (μ a : ℝ) (hμ : 0 < μ) (ha : 0 < a) (x : M) :
    Installation.originalResidual g P x =
      (μ ^ 2 * a) • normalizedPhysicalResidual g P μ a x := by
  have hw : μ ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ.ne') ha.ne'
  simp only [normalizedPhysicalResidual, smul_smul, mul_inv_cancel₀ hw, one_smul]

/-- A physical estimate on a fixed tangent pair gives the normalized
estimate on that same pair. The constant may depend on the point and vectors. -/
theorem norm_normalizedPhysicalResidual_apply_le
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (P : M → E (criticalDim n)) (μ a : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (x : M) (v w : TangentSpace IM x) {C : ℝ}
    (hbound : ‖Installation.originalResidual g P x v w‖ ≤ (μ ^ 2 * a) * C) :
    ‖normalizedPhysicalResidual g P μ a x v w‖ ≤ C := by
  have hpos : 0 < μ ^ 2 * a := mul_pos (pow_pos hμ _) ha
  calc
    ‖normalizedPhysicalResidual g P μ a x v w‖ =
        (μ ^ 2 * a)⁻¹ * ‖Installation.originalResidual g P x v w‖ := by
      simp only [normalizedPhysicalResidual, LinearMap.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hpos]
    _ ≤ (μ ^ 2 * a)⁻¹ * ((μ ^ 2 * a) * C) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Estimates for the physical residual in any one finite basis at `x` give
the required estimate on every tangent pair at that point. The basis is fixed
throughout the sequence but may be chosen separately at each point. -/
theorem originalResidual_bound_of_basis {ι : Type*} [Finite ι]
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → E (criticalDim n)) (weight : ℕ → ℝ) (x : M)
    (e : Module.Basis ι ℝ (TangentSpace IM x))
    (hentries : ∀ i k : ι, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Installation.originalResidual g (F j) x (e i) (e k)‖ ≤ weight j * C)
    (v w : TangentSpace IM x) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖Installation.originalResidual g (F j) x v w‖ ≤ weight j * C := by
  classical
  let R := fun j ↦ Installation.originalResidual g (F j) x
  choose C hC using hentries
  have hevent : ∀ᶠ j in atTop, ∀ i k, ‖R j (e i) (e k)‖ ≤ weight j * C i k :=
    eventually_all.mpr fun i ↦ eventually_all.mpr (hC i)
  let s := (e.repr v).support
  let t := (e.repr w).support
  let a := fun i ↦ e.repr v i
  let b := fun k ↦ e.repr w k
  let cost := fun i k ↦ ‖a i‖ * (‖b k‖ * C i k)
  refine ⟨∑ i ∈ s, ∑ k ∈ t, cost i k, hevent.mono fun j hj ↦ ?_⟩
  have hterm (i k : ι) : ‖a i * (b k * R j (e i) (e k))‖ ≤ weight j * cost i k := by
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖a i‖ * (‖b k‖ * (weight j * C i k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hj i k) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [cost]; ac_rfl
  calc
    ‖R j v w‖ = ‖∑ i ∈ s, ∑ k ∈ t, a i * (b k * R j (e i) (e k))‖ :=
      congrArg (fun z : ℝ ↦ ‖z‖) (LinearMap.sum_repr_mul_repr_mul e e (B := R j) v w).symm
    _ ≤ ∑ i ∈ s, ‖∑ k ∈ t, a i * (b k * R j (e i) (e k))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ∑ k ∈ t, weight j * cost i k := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm i k)
    _ = _ := by simp only [Finset.mul_sum]

/-- Convert the construction's original physical deficit, μ² h D, to the
exact finite-sum, δ² D identity of the pinned smooth series theorem. -/
theorem originalDefect_eq_scaled_partialSum
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F U : ℕ → M → E (criticalDim n))
    (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (μ : ℝ) (h : ℕ → ℝ) (D : ℕ → ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace IM x))
    (hnonneg : ∀ j, 0 ≤ h j)
    (hphys : ∀ j x, Installation.originalResidual g (F j) x = (μ ^ 2 * h j) • D j x)
    (j : ℕ) (x : M) :
    (g.inner x).toLinearMap₁₂ - GlobalEmbedding.Paper.inducedMetric (I := IM)
      (fun y ↦ F 0 y + ∑ i ∈ Finset.range j, U i y) x =
        (μ * Real.sqrt (h j)) ^ 2 • D j x := by
  rw [← actualIterate_eq_partialSum F U hstep j, mul_pow, Real.sq_sqrt (hnonneg j)]
  exact hphys j x

/-- Evaluating the original deficit on a tangent pair gives the *opposite*
residual sign used by `Phase1.prescribed_metric_of_derivative_limit`. -/
theorem gram_sub_metric_tendsto_zero_of_physical_defect
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → E (criticalDim n))
    (μ : ℝ) (h : ℕ → ℝ) (D : ℕ → ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace IM x))
    (hh : Tendsto h atTop (𝓝 0))
    (hphys : ∀ j x, Installation.originalResidual g (F j) x = (μ ^ 2 * h j) • D j x)
    (x : M) (v w : TangentSpace IM x)
    (hbounded : ∃ C : ℝ, ∀ᶠ j in atTop, ‖D j x v w‖ ≤ C) :
    Tendsto (fun j ↦ GlobalEmbedding.Paper.inducedMetric (I := IM) (F j) x v w -
      g.inner x v w) atTop (𝓝 0) := by
  have hscale : Tendsto (fun j ↦ μ ^ 2 * h j) atTop (𝓝 0) := by
    simpa using hh.const_mul (μ ^ 2)
  obtain ⟨C, hC⟩ := hbounded
  have hnorm : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ ‖D j x v w‖) := ⟨C, hC⟩
  have hprod : Tendsto (fun j ↦ (μ ^ 2 * h j) * D j x v w) atTop (𝓝 0) := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
      NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hscale hnorm
  have heval (j : ℕ) : g.inner x v w -
      GlobalEmbedding.Paper.inducedMetric (I := IM) (F j) x v w =
        (μ ^ 2 * h j) * D j x v w := by
    simpa only [Installation.originalResidual, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace IM x) ↦ B v w) (hphys j x)
  have hdef : Tendsto (fun j ↦ g.inner x v w -
      GlobalEmbedding.Paper.inducedMetric (I := IM) (F j) x v w) atTop (𝓝 0) :=
    hprod.congr' (Eventually.of_forall fun j ↦ (heval j).symm)
  simpa only [neg_sub, neg_zero] using hdef.neg

end CriticalEmbedding.Endpoint
