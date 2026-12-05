import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows
import CriticalEmbedding.NewBatch09.Normal.ProjectedNormalStrain
import CriticalEmbedding.NewBatch08.PacketFamilyJets

/-! The divided linear strain of an actual finite sum of normal positions
is determined by the normalized shape rows of the same fields. Every
coefficient in the sum is allowed to vary over the material window. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

variable {n p : ℕ} {ι : Type*}
local notation "D" => E n
local notation "V" => E p
local notation "Hess" => D →L[ℝ] D →L[ℝ] V
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private local instance mapNorm : NormedAddCommGroup (D →L[ℝ] V) := inferInstance
private local instance mapSpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance hessNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- Form the actual finite displacement before taking its mixed Gram.
True normality on the open window identifies its two ordered terms with
the divided shape rows, including the factor minus two. -/
theorem finite_normal_strain_eqOn (s : Finset ι) (μ : ℝ) (F : D → V)
    (c : ι → D → ℝ) (U : ι → D → V) {O : Set D} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    (hc : ∀ i ∈ s, DifferentiableOn ℝ (c i) O) (hU : ∀ i ∈ s, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i ∈ s, ∀ y ∈ O, U i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    EqOn (fun y => μ⁻¹ • normalMixedTensor F (fun z => ∑ i ∈ s, c i z • U i z) y)
      (fun y => (-2 : ℝ) • ∑ i ∈ s, c i y • normalizedNormalShapeRow μ F (U i) y) O := by
  let W := fun y => ∑ i ∈ s, c i y • U i y
  have hW : DifferentiableOn ℝ W O := DifferentiableOn.fun_sum fun i hi => (hc i hi).smul (hU i hi)
  have hnormal : ∀ y ∈ O, W y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ := by
    intro y hy
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hn i hi y hy)
  intro y hy
  let L : V →L[ℝ] Form :=
    (normalHessianPair : V →L[ℝ] Hess →L[ℝ] Form).flip (Installation.nativeSecondFormArray F y)
  calc
    μ⁻¹ • normalMixedTensor F W y = μ⁻¹ • ((-2 : ℝ) • L (W y)) :=
      congrArg (fun T : Form => μ⁻¹ • T) (normalMixedTensor_eqOn_projectedHessian F W hO hF hW hnormal hy)
    _ = _ := by
      change μ⁻¹ • ((-2 : ℝ) • L (∑ i ∈ s, c i y • U i y)) =
        (-2 : ℝ) • ∑ i ∈ s, c i y • (μ⁻¹ • L (U i y))
      rw [smul_comm μ⁻¹ (-2 : ℝ)]
      apply congrArg (fun T : Form => (-2 : ℝ) • T)
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      exact smul_comm μ⁻¹ (c i y) (L (U i y))

/-- The full jet is bounded by the binomial products of the coefficient
jets and the actual normalized row jets. Each normal field itself needs
only the differentiability used to establish the strain identity. -/
theorem finite_normal_strain_jet_le (s : Finset ι) (μ : ℝ) (F : D → V)
    (c : ι → D → ℝ) (U : ι → D → V) {O : Set D} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ 2 F O) (hc : ∀ i ∈ s, ContDiffOn ℝ (max 1 k : ℕ) (c i) O)
    (hU : ∀ i ∈ s, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i ∈ s, ∀ y ∈ O, U i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ)
    (hrow : ∀ i ∈ s, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O)
    {x : D} (hx : x ∈ O) :
    ‖iteratedFDeriv ℝ k
      (fun y => μ⁻¹ • normalMixedTensor F (fun z => ∑ i ∈ s, c i z • U i z) y) x‖ ≤
      2 * ∑ i ∈ s, ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) * ‖iteratedFDeriv ℝ d (c i) x‖ *
        ‖iteratedFDeriv ℝ (k-d) (normalizedNormalShapeRow μ F (U i)) x‖ := by
  have hc₁ (i) (hi : i ∈ s) : ContDiffOn ℝ 1 (c i) O :=
    (hc i hi).of_le (by exact_mod_cast (le_max_left 1 k))
  have hck (i) (hi : i ∈ s) : ContDiffOn ℝ k (c i) O :=
    (hc i hi).of_le (by exact_mod_cast (le_max_right 1 k))
  let T := fun i y => c i y • normalizedNormalShapeRow μ F (U i) y
  let b := fun i => ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) * ‖iteratedFDeriv ℝ d (c i) x‖ *
    ‖iteratedFDeriv ℝ (k-d) (normalizedNormalShapeRow μ F (U i)) x‖
  have hT (i) (hi : i ∈ s) : ContDiffOn ℝ k (T i) O := (hck i hi).smul (hrow i hi)
  have hpaid (i) (hi : i ∈ s) : (1 : ℝ)^k * ‖iteratedFDerivWithin ℝ k (T i) O x‖ ≤ b i := by
    have h := norm_iteratedFDerivWithin_smul_le (hck i hi) (hrow i hi) hO.uniqueDiffOn hx (n := k) le_rfl
    simpa only [T, b, one_pow, one_mul, iteratedFDerivWithin_of_isOpen _ hO hx] using h
  have hs : ‖iteratedFDeriv ℝ k (fun y => ∑ i ∈ s, T i y) x‖ ≤ ∑ i ∈ s, b i := by
    have h := NewBatch08.weighted_finset_sum_jet_le s hO.uniqueDiffOn hx T
      (fun i hi => hT i hi x hx) (by norm_num : (0 : ℝ) ≤ 1) b hpaid
    simpa only [one_pow, one_mul, iteratedFDerivWithin_of_isOpen _ hO hx] using h
  have hsum : ContDiffOn ℝ k (fun y => ∑ i ∈ s, T i y) O := ContDiffOn.sum hT
  have heq := finite_normal_strain_eqOn s μ F c U hO hF
    (fun i hi => (hc₁ i hi).differentiableOn (by norm_num)) hU hn
  have hnear : (fun y => μ⁻¹ • normalMixedTensor F (fun z => ∑ i ∈ s, c i z • U i z) y)
      =ᶠ[𝓝 x] (-2 : ℝ) • (fun y => ∑ i ∈ s, T i y) :=
    Filter.eventually_of_mem (hO.mem_nhds hx) (fun _ hy => heq hy)
  rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (hsum.contDiffAt (hO.mem_nhds hx)), norm_smul]
  simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    using mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)

end CriticalEmbedding.NewBatch09
