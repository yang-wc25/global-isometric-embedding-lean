import CriticalEmbedding.Feedback.FundedNormalTangent
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter
open Installation.PolarGap
open scoped BigOperators ContDiff Topology InnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable {n d : ℕ}
local notation "X" => CriticalEmbedding.E n

private theorem funded_tangent_dual (T : X →L[ℝ] E d) (w : E d) {α C : ℝ}
    (ha : 0 < α) (hc : 0 ≤ C) (lower : ∀ v, α * ‖v‖ ≤ ‖T v‖)
    (dual : ∀ v, ‖inner ℝ (T v) w‖ ≤ ‖v‖ * C) :
    ‖T.range.starProjection w‖ ≤ C / α := by
  let p := T.range.starProjection w
  change ‖p‖ ≤ C / α
  by_cases zero : ‖p‖ = 0
  · rw [zero]
    positivity
  have hp : p ∈ T.range := Submodule.starProjection_apply_mem _ _
  obtain ⟨v,hv⟩ := hp
  change T v = p at hv
  have orth : inner ℝ (w-p) p = 0 := Submodule.starProjection_inner_eq_zero w p hp
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at orth
  have swap : inner ℝ p w = inner ℝ w p := real_inner_comm _ _
  have price : ‖v‖ ≤ ‖p‖ / α := (le_div_iff₀' ha).mpr ((lower v).trans_eq (congrArg norm hv))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne' (norm_nonneg p) zero)
  calc
    ‖p‖ * ‖p‖ = ‖inner ℝ (T v) w‖ := by
      rw [hv, swap, orth, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    _ ≤ ‖v‖ * C := dual v
    _ ≤ (‖p‖ / α) * C := mul_le_mul_of_nonneg_right price hc
    _ = _ := by ring

/-- The tangential price of the k-th moving jet uses only orders
strictly below k of the total normal field. -/
def fundedTangentJetSum (T : X → X →L[ℝ] E d) (Z : X → E d) (z : X) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (k.choose i:ℝ) * ‖iteratedFDeriv ℝ i Z z‖ *
    ‖iteratedFDeriv ℝ (k-i) T z‖

/-- The field Z is normal at each moving point. A term with values
in the normal space at z can be removed from it before differentiating.
No derivative of the removed term appears on the right. -/
theorem funded_tangent_motion_jet
    (T : X → X →L[ℝ] E d) (Z R : X → E d) {z : X} {U : Set X}
    (op : IsOpen U) (hz : z ∈ U) (dt : ContDiffOn ℝ ∞ T U)
    (dz : ContDiffOn ℝ ∞ Z U) (k : ℕ) (dr : ContDiffAt ℝ k R z)
    {α : ℝ} (ha : 0 < α) (lower : ∀ v, α * ‖v‖ ≤ ‖T z v‖)
    (normal : ∀ᶠ y in 𝓝 z, Z y ∈ firstJetNormal (T y))
    (frozen : ∀ᶠ y in 𝓝 z, Z y - R y ∈ firstJetNormal (T z)) :
    let J := iteratedFDeriv ℝ k R z
    let C := fundedTangentJetSum T Z z k / α
    ‖(T z).range.starProjection.compContinuousMultilinearMap J‖ ≤ C ∧
    ‖J‖^2 ≤ C^2 + ‖(firstJetNormal (T z)).starProjection.compContinuousMultilinearMap J‖^2 := by
  intro J C
  let S := fundedTangentJetSum T Z z k
  have hs : 0 ≤ S := by
    unfold S fundedTangentJetSum
    exact Finset.sum_nonneg (fun i _ ↦ by positivity)
  have hc : 0 ≤ C := div_nonneg hs ha.le
  have slot (v : X) : ‖iteratedFDeriv ℝ k (innerSL ℝ (T z v) ∘ R) z‖ ≤ ‖v‖ * S := by
    let H := (fun _ : X ↦ T z v) - (fun y ↦ T y v)
    have dh : ContDiffOn ℝ ∞ H U := contDiffOn_const.sub (dt.clm_apply contDiffOn_const)
    have same : innerSL ℝ (T z v) ∘ R =ᶠ[𝓝 z] fun y ↦ inner ℝ (Z y) (H y) := by
      filter_upwards [normal,frozen] with y move still
      have a : inner ℝ (T z v) (Z y - R y) = 0 := still _ ⟨v,rfl⟩
      have b : inner ℝ (T y v) (Z y) = 0 := move _ ⟨v,rfl⟩
      rw [inner_sub_right, sub_eq_zero] at a
      have flip : inner ℝ (Z y) (T z v - T y v) = inner ℝ (T z v - T y v) (Z y) :=
        real_inner_comm _ _
      change inner ℝ (T z v) (R y) = inner ℝ (Z y) (T z v - T y v)
      rw [flip,inner_sub_left,b,sub_zero,a]
    rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
    have paid := (innerSL ℝ (E:=E d)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      dz dh op.uniqueDiffOn hz (show (k:ℕ∞ω) ≤ ∞ by simp) (norm_innerSL_le ℝ)
    simp only [iteratedFDerivWithin_of_isOpen _ op hz] at paid
    refine paid.trans ?_
    have vanish : H z = 0 := sub_self (T z v)
    rw [Finset.sum_range_succ,Nat.sub_self,norm_iteratedFDeriv_zero,vanish,norm_zero,mul_zero,add_zero]
    unfold S fundedTangentJetSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have ne : k-i ≠ 0 := (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne'
    have reg : ContDiffAt ℝ (k-i : ℕ) T z := (dt.contDiffAt (op.mem_nhds hz)).of_le (by simp)
    have price : ‖iteratedFDeriv ℝ (k-i) H z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (k-i) T z‖ := by
      dsimp only [H]
      rw [iteratedFDeriv_sub_apply (contDiffAt_const (c:=T z v))
          (reg.clm_apply (contDiffAt_const (c:=v))),
        iteratedFDeriv_const_of_ne ne (T z v),Pi.zero_apply,zero_sub,norm_neg]
      exact norm_iteratedFDeriv_clm_apply_const (c:=v) reg le_rfl
    exact (mul_le_mul_of_nonneg_left price (by positivity)).trans_eq (by ring)
  have tangent : ‖(T z).range.starProjection.compContinuousMultilinearMap J‖ ≤ C := by
    apply ContinuousMultilinearMap.opNorm_le_bound hc
    intro m
    change ‖(T z).range.starProjection (J m)‖ ≤ S / α * ∏ i, ‖m i‖
    rw [div_mul_eq_mul_div]
    apply funded_tangent_dual (T z) (J m) ha (by positivity) lower
    intro v
    have eq := congrArg (fun L ↦ L m) ((innerSL ℝ (T z v)).iteratedFDeriv_comp_left dr le_rfl)
    change iteratedFDeriv ℝ k (innerSL ℝ (T z v) ∘ R) z m = inner ℝ (T z v) (J m) at eq
    rw [← eq]
    exact (ContinuousMultilinearMap.le_opNorm _ m).trans
      ((mul_le_mul_of_nonneg_right (slot v) (by positivity)).trans_eq (by ring))
  refine ⟨tangent,?_⟩
  let B := ‖(firstJetNormal (T z)).starProjection.compContinuousMultilinearMap J‖
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
  apply ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _)
  intro m
  have ht : ‖(T z).range.starProjection (J m)‖ ≤ C * ∏ i, ‖m i‖ :=
    (((T z).range.starProjection.compContinuousMultilinearMap J).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right tangent (by positivity))
  have hn : ‖(firstJetNormal (T z)).starProjection (J m)‖ ≤ B * ∏ i, ‖m i‖ :=
    ((firstJetNormal (T z)).starProjection.compContinuousMultilinearMap J).le_opNorm m
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [(T z).range.norm_sq_eq_add_norm_sq_starProjection (J m), mul_pow,
    Real.sq_sqrt (by positivity), add_mul]
  exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (mul_pow _ _ _))
    ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow _ _ _))

#print axioms funded_tangent_motion_jet
end CriticalEmbedding.Convergence
end
