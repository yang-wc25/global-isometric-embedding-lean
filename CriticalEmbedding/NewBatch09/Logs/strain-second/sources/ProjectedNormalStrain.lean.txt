import CriticalEmbedding.NewBatch09.Normal.ProjectedHessianPair
import CriticalEmbedding.NewBatch09.Normal.NormalStrainJets

/-! Graded normal strain in terms of the actual projected second form.
The moving normal projection is the one determined by the given map.
The estimate uses the regularity of this projected array on the open window. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation

variable {n p : ℕ}
local notation "X" => E n
local notation "V" => E p
local notation "Hess" => X →L[ℝ] X →L[ℝ] V
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private local instance mapNorm : NormedAddCommGroup (X →L[ℝ] V) := inferInstance
private local instance mapSpace : NormedSpace ℝ (X →L[ℝ] V) := inferInstance
private local instance hessNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance
private local instance dualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- On the normality window, the projected array pairs with the displacement
to give both ordered Gram terms in the full tensor. -/
theorem normalMixedTensor_eqOn_projectedHessian (F N : X → V) {O : Set X} (hO : IsOpen O)
    (hF : ContDiffOn ℝ 2 F O) (hN : DifferentiableOn ℝ N O)
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    EqOn (normalMixedTensor F N)
      (fun y => (-2 : ℝ) • normalHessianPair (N y) (nativeSecondFormArray F y)) O := by
  intro y hy
  rw [normalMixedTensor_eqOn_hessian F N hO hF hN hn hy]
  exact congrArg (fun T : Form => (-2 : ℝ) • T)
    (normalHessianPair_nativeSecondFormArray F y (N y) (hn y hy)).symm

/-- The jet of the full tensor uses only the jets of the normal displacement
and the actual projected shape. Regularity of the moving projected shape is
an explicit premise at the requested grade. -/
theorem normalMixedTensor_projected_jet_le (F N : X → V) {O : Set X} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ 2 F O) (hN : ContDiffOn ℝ (max 1 k : ℕ) N O)
    (hII : ContDiffOn ℝ k (nativeSecondFormArray F) O)
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) {x : X} (hx : x ∈ O) :
    ‖iteratedFDeriv ℝ k (normalMixedTensor F N) x‖ ≤
      2 * ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) * ‖iteratedFDeriv ℝ d N x‖ *
        ‖iteratedFDeriv ℝ (k-d) (nativeSecondFormArray F) x‖ := by
  have hN₁ : ContDiffOn ℝ 1 N O := hN.of_le (by exact_mod_cast (le_max_left 1 k))
  have hNk : ContDiffOn ℝ k N O := hN.of_le (by exact_mod_cast (le_max_right 1 k))
  let q := fun y => normalHessianPair (N y) (nativeSecondFormArray F y)
  have hq : ContDiffOn ℝ k q O :=
    ((normalHessianPair : V →L[ℝ] Hess →L[ℝ] Form).contDiff.comp_contDiffOn hNk).clm_apply hII
  have heq := normalMixedTensor_eqOn_projectedHessian F N hO hF
    (hN₁.differentiableOn (by norm_num)) hn
  have hnear : normalMixedTensor F N =ᶠ[𝓝 x] (-2 : ℝ) • q :=
    Filter.eventually_of_mem (hO.mem_nhds hx) (fun _ hy => heq hy)
  have h := (normalHessianPair : V →L[ℝ] Hess →L[ℝ] Form).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hNk hII hO.uniqueDiffOn hx (n := k) le_rfl norm_normalHessianPair_le_one
  have hb : ‖iteratedFDeriv ℝ k q x‖ ≤
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) * ‖iteratedFDeriv ℝ d N x‖ *
        ‖iteratedFDeriv ℝ (k-d) (nativeSecondFormArray F) x‖ := by
    simpa only [q, iteratedFDerivWithin_of_isOpen _ hO hx] using h
  rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply
    (hq.contDiffAt (hO.mem_nhds hx)), norm_smul]
  simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)

/-- The grade-k scale splits across the two genuine factors of the projected
strain, including the undifferentiated displacement and second form. -/
theorem normalMixedTensor_projected_weighted_jet_le
    (F N : X → V) {O : Set X} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ 2 F O) (hN : ContDiffOn ℝ (max 1 k : ℕ) N O)
    (hII : ContDiffOn ℝ k (nativeSecondFormArray F) O)
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) {x : X} (hx : x ∈ O)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    δ^k * ‖iteratedFDeriv ℝ k (normalMixedTensor F N) x‖ ≤
      2 * ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
        (δ^d * ‖iteratedFDeriv ℝ d N x‖) *
        (δ^(k-d) * ‖iteratedFDeriv ℝ (k-d) (nativeSecondFormArray F) x‖) := by
  refine (mul_le_mul_of_nonneg_left (normalMixedTensor_projected_jet_le F N hO k hF hN hII hn hx)
    (pow_nonneg hδ k)).trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hdk : d ≤ k := by simpa using hd
  have hsplit : δ^k = δ^d * δ^(k-d) := by rw [← pow_add, Nat.add_sub_of_le hdk]
  rw [hsplit]
  ring

end CriticalEmbedding.NewBatch09
