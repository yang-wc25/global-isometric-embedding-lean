import CriticalEmbedding.Endpoint.NativeAngularGround

/-! Right-column recovery across normal frames for the same reference.
This argument reads the two ambient columns and the common frequency.
It does not identify bases chosen by separate nullspace solvers. -/

noncomputable section
open Set Metric Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open GlobalEmbedding.Upgrade
open scoped Topology ContDiff BigOperators Classical NNReal InnerProductSpace
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open Convergence Convergence.Smoothing GaussianPrimary Correction.Phase1 Installation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k k' : ℕ} {M S S' : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [FiniteDimensional ℝ S']
  {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ}
local notation "X" => CriticalEmbedding.E n
namespace NormalMeanChart

private theorem right_diagonal (N : NormalMeanChart S k F e σ) {z : X} (hz : z ∈ N.domain)
    {ξ b : StrongDual ℝ X} (null : mixedStressPencil N.stress (N.row z) ξ b = 0) (u : X) :
    σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ (F ∘ (e.symm : X → M))) z u u)
      (N.groundVector z ξ b) = ξ u * b u := by
  let q := N.stress.symm (symmetricSquareProduct X u u)
  let H := fderiv ℝ (fderiv ℝ (F ∘ (e.symm : X → M))) z u u
  let II := (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) z).toLinearMap)ᗮ.starProjection H
  let c := metricRowCoefficient (N.metric z) (N.row z) (mixedStressCovector N.stress ξ b)
  have recovered : c.comp (N.row z) = mixedStressCovector N.stress ξ b :=
    N.groundVector_recovered hz ξ b ((mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
      ((mem_mixedStressPencil_ker_iff _ _ _ _).mp null))
  have swap : inner ℝ H (N.groundVector z ξ b) = inner ℝ II (N.groundVector z ξ b) := by
    have h := Submodule.starProjection_inner_eq_zero H (N.groundVector z ξ b)
      (N.groundVector_normal hz ξ b)
    rwa [inner_sub_left,sub_eq_zero] at h
  have pair : inner ℝ II (N.groundVector z ξ b) = c ((N.frame z).adjoint II) := by
    calc
      _ = inner ℝ ((N.frame z).adjoint II) ((InnerProductSpace.toDual ℝ (E k)).symm c) :=
        ((N.frame z).adjoint_inner_left _ II).symm
      _ = _ := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  have shape : N.row z q = σ⁻¹ • (N.frame z).adjoint II := N.shape z hz u u
  change σ⁻¹ * inner ℝ H (N.groundVector z ξ b) = _
  calc
    _ = c (N.row z q) := by rw [swap,pair,shape,map_smul,smul_eq_mul]
    _ = mixedStressCovector N.stress ξ b q := DFunLike.congr_fun recovered q
    _ = _ := by
      dsimp only [q]
      rw [mixedStressCovector_apply,N.stress.apply_symm_apply,contractionKernelCovectorEval_apply,
        contractionKernelQuotientMap_product]
      simp only [map_smul,map_add,smul_eq_mul] <;> ring!

private theorem cancel_diagonal {ξ b c : StrongDual ℝ X} (nonzero : ξ ≠ 0)
    (same : ∀ u, ξ u * b u = ξ u * c u) : b = c := by
  obtain ⟨u,hu⟩ : ∃ u, ξ u ≠ 0 := by
    by_contra! h
    exact nonzero (ContinuousLinearMap.ext h)
  have seed := mul_left_cancel₀ hu (same u)
  apply ContinuousLinearMap.ext
  intro v
  by_cases hv : ξ v = 0
  · have h := same (u+v)
    simp only [map_add,hv,add_zero,seed] at h
    exact add_left_cancel (mul_left_cancel₀ hu h)
  exact mul_left_cancel₀ hv (same v)

/-- Under an actual rescaling of frequency and ground coefficient,
the right column is forced to scale by their quotient. The reference,
chart and physical normalization are fixed across the comparison. -/
theorem recover_scaled_right (N : NormalMeanChart S k F e σ) (T : NormalMeanChart S' k' F e σ)
    {z : X} (hz : z ∈ N.domain) (ht : z ∈ T.domain)
    {ξ ζ b c : StrongDual ℝ X} (nonzero : ξ ≠ 0)
    (old : mixedStressPencil N.stress (N.row z) ξ b = 0)
    (fresh : mixedStressPencil T.stress (T.row z) ζ c = 0)
    {a g : ℝ} (pos : 0 < a) (freq : ζ = a • ξ)
    (same : T.groundVector z ζ c = g • N.groundVector z ξ b) :
    c = (g/a) • b := by
  apply cancel_diagonal nonzero
  intro u
  have x := right_diagonal N hz old u
  have y := right_diagonal T ht fresh u
  rw [same,real_inner_smul_right,mul_left_comm _ g,x,freq,
    ContinuousLinearMap.smul_apply,smul_eq_mul] at y
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = g * (ξ u * b u) := by rw [← mul_assoc,y]
    _ = _ := by field_simp <;> ring

#print axioms recover_scaled_right

/-- Pay the radial transport by the outer, fixed radius. Setting
the dilation to one also transports the unrescaled sheet. -/
theorem prepaid_radial_right (N : NormalMeanChart S k F e σ) (T : NormalMeanChart S' k' F e σ)
    {z : X} (hz : z ∈ N.domain) (ht : z ∈ T.domain)
    {ξ ζ : StrongDual ℝ X} {b c : Fin 2 → StrongDual ℝ X} (nonzero : ξ ≠ 0)
    (old : ∀ l, mixedStressPencil N.stress (N.row z) ξ (b l) = 0)
    (fresh : ∀ l, mixedStressPencil T.stress (T.row z) ζ (c l) = 0)
    {a r B : ℝ} (span : a ∈ Icc 1 (1+r)) (freq : ζ = a • ξ)
    (same : ∀ l, T.groundVector z ζ (c l) =
      (Real.sqrt (Real.sqrt (a^n))/a) • N.groundVector z ξ (b l))
    (paid : ∀ l, ‖b l‖ ≤ B) :
    ζ ≠ 0 ∧ ∀ l, ‖c l‖ ≤ (1+r)^n * B := by
  have pos := zero_lt_one.trans_le span.1
  refine ⟨fun h => (smul_ne_zero pos.ne' nonzero) (freq.symm.trans h),?_⟩
  intro l
  have root {t : ℝ} (ht : 1 ≤ t) : Real.sqrt t ≤ t := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans ht),ht,sq_nonneg (Real.sqrt t-1)]
  have step : 1 ≤ a^n := one_le_pow₀ span.1 n
  have one : 1 ≤ Real.sqrt (a^n) := by simpa using Real.sqrt_le_sqrt step
  have factor : Real.sqrt (Real.sqrt (a^n))/a/a ≤ (1+r)^n :=
    (div_le_self (div_nonneg (Real.sqrt_nonneg _) pos.le) span.1).trans
      ((div_le_self (Real.sqrt_nonneg _) span.1).trans ((root one).trans
        ((root step).trans (pow_le_pow_left₀ pos.le span.2 n))))
  have nn : 0 ≤ Real.sqrt (Real.sqrt (a^n))/a/a := by positivity
  rw [recover_scaled_right N T hz ht nonzero (old l) (fresh l) pos freq (same l),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
  exact mul_le_mul factor (paid l) (norm_nonneg _) (nn.trans factor)

#print axioms prepaid_radial_right
end NormalMeanChart
end CriticalEmbedding.Endpoint
