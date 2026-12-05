import CriticalEmbedding.NewBatch09.Normal.HessianPair
import CriticalEmbedding.NewBatch09.GramOperators
import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.Installation.NormalStrain
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Complete mixed Gram tensor of a chart map and a genuine normal field
(TeX 2575–2585 and 3529–3540). Differentiating their orthogonality on an
open set transfers one derivative from the normal displacement to the map. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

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

/-- Both ordered mixed terms in the first variation of the complete Gram tensor. -/
def normalMixedTensor (F N : X → V) (x : X) : Form :=
  orderedGram (fderiv ℝ F x) (fderiv ℝ N x) + orderedGram (fderiv ℝ N x) (fderiv ℝ F x)

/-- The actual neighborhood normality converts the two mixed terms into
a single contraction with the Hessian on the whole material window. -/
theorem normalMixedTensor_eqOn_hessian (F N : X → V) {O : Set X} (hO : IsOpen O)
    (hF : ContDiffOn ℝ 2 F O) (hN : DifferentiableOn ℝ N O)
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    EqOn (normalMixedTensor F N)
      (fun y => (-2 : ℝ) • normalHessianPair (N y) (fderiv ℝ (fderiv ℝ F) y)) O := by
  intro y hy
  have hnear := hO.mem_nhds hy
  ext v w
  change inner ℝ (fderiv ℝ F y v) (fderiv ℝ N y w) +
    inner ℝ (fderiv ℝ N y v) (fderiv ℝ F y w) =
      (-2 : ℝ) * inner ℝ (N y) (fderiv ℝ (fderiv ℝ F) y v w)
  rw [Installation.NormalStrain.mixed_terms_hessian F N y v w (hF.contDiffAt hnear)
    ((hN y hy).differentiableAt hnear) (Filter.eventually_of_mem hnear hn),
    real_inner_comm (N y) _]
  ring

/-- The complete order-k tensor costs derivatives of the true normal field
only through order k. At order zero, differentiability of N still supplies
the differentiated orthogonality identity. -/
theorem normalMixedTensor_jet_le (F N : X → V) {O : Set X} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ (k + 2 : ℕ) F O) (hN : ContDiffOn ℝ (max 1 k : ℕ) N O)
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) {x : X} (hx : x ∈ O) :
    ‖iteratedFDeriv ℝ k (normalMixedTensor F N) x‖ ≤
      2 * ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d N x‖ * ‖iteratedFDeriv ℝ (k-d+2) F x‖ := by
  have hF₂ : ContDiffOn ℝ 2 F O :=
    hF.of_le (by exact_mod_cast (show 2 ≤ k+2 by omega))
  have hN₁ : ContDiffOn ℝ 1 N O := hN.of_le (by exact_mod_cast (le_max_left 1 k))
  have hNk : ContDiffOn ℝ k N O := hN.of_le (by exact_mod_cast (le_max_right 1 k))
  have hDF : ContDiffOn ℝ (k+1 : ℕ) (fderiv ℝ F) O :=
    hF.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hDDF : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ F)) O :=
    hDF.fderiv_of_isOpen hO (by simp)
  let q := fun y => normalHessianPair (N y) (fderiv ℝ (fderiv ℝ F) y)
  have hq : ContDiffOn ℝ k q O :=
    ((normalHessianPair : V →L[ℝ] Hess →L[ℝ] Form).contDiff.comp_contDiffOn hNk).clm_apply hDDF
  have heq := normalMixedTensor_eqOn_hessian F N hO hF₂ (hN₁.differentiableOn (by norm_num)) hn
  have hnear : normalMixedTensor F N =ᶠ[𝓝 x] (-2 : ℝ) • q :=
    Filter.eventually_of_mem (hO.mem_nhds hx) (fun _ hy => heq hy)
  have h := (normalHessianPair : V →L[ℝ] Hess →L[ℝ] Form).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hNk hDDF hO.uniqueDiffOn hx (n := k) le_rfl norm_normalHessianPair_le_one
  have hb : ‖iteratedFDeriv ℝ k q x‖ ≤
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d N x‖ * ‖iteratedFDeriv ℝ (k-d+2) F x‖ := by
    simpa only [q, iteratedFDerivWithin_of_isOpen _ hO hx, norm_iteratedFDeriv_fderiv] using h
  rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply
    (hq.contDiffAt (hO.mem_nhds hx)), norm_smul]
  simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)

/-- The material scale splits over a normal derivative and the remaining
derivatives of the Hessian, including scale zero and derivative order zero. -/
theorem normalMixedTensor_weighted_jet_le (F N : X → V) {O : Set X} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ (k + 2 : ℕ) F O) (hN : ContDiffOn ℝ (max 1 k : ℕ) N O)
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) {x : X} (hx : x ∈ O)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    δ^k * ‖iteratedFDeriv ℝ k (normalMixedTensor F N) x‖ ≤
      2 * ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
        (δ^d * ‖iteratedFDeriv ℝ d N x‖) * (δ^(k-d) * ‖iteratedFDeriv ℝ (k-d+2) F x‖) := by
  refine (mul_le_mul_of_nonneg_left (normalMixedTensor_jet_le F N hO k hF hN hn hx)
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
