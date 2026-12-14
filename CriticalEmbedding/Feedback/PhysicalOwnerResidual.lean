import CriticalEmbedding.Feedback.PhysicalOwnerGram
import CriticalEmbedding.Feedback.PhysicalOwnerOccupancy

/-! Transfer the projection estimate to the actual Hermite fields.
Only labels whose physical support reaches the observation contribute
to the discrepancy. No normality of the returned fields is assumed. -/
noncomputable section
open Set Function
open scoped Classical BigOperators InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {n k stage sheets slots : ℕ} {J : Type*} [Fintype J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E k
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_return_residual (par : PhysicalFeedbackParameters n stage)
    {first second : ℕ} (ns : sheets ≤ first) (nt : slots ≤ second) {B : ℝ} (nn : 0 ≤ B)
    {h : ℝ} (hp : 0 < h) (small : h ≤ ((owner_return_entry par first second B).choose:ℝ))
    (r d : Pos) (mesh : (r:ℝ) = (d:ℝ)*h^par.β)
    {S : Finset (Fin n → ℤ)} (tag : J ↪ Fin sheets × ↥S × Fin slots)
    (x : X) (live : Finset J)
    (close : ∀ j ∈ live, ‖x-physicalLatticeSite (r:ℝ) (tag j).2.1.val‖ ≤
      (d:ℝ)*(2/h^par.β))
    (K : Submodule ℝ Y) (before after : J → Y) (sign : J → ℝ)
    (scale : ∀ j, |sign j| ≤ h^(-par.η))
    (off : ∀ j, j ∉ live → after j = before j)
    (delta : ∀ j ∈ live, ‖after j-before j‖ ≤ B*h^(blockExponent stage/1024)) :
    let old := ∑ j, sign j • before j
    let now := ∑ j, sign j • after j
    ‖old-K.starProjection old‖ ≤ h^(blockExponent stage/2048) →
      ‖now-K.starProjection now‖ ≤ h^(blockExponent stage/8192) := by
  intro old now nominal
  obtain ⟨unit,charge⟩ := (owner_return_entry par first second B).choose_spec h hp small
  have count := owner_return_count par hp unit r d mesh tag ns nt x live close
  let γ := h^(blockExponent stage/1024)
  let bill := h^(-par.η)*(B*γ)
  have bn : 0 ≤ bill := by unfold bill γ; positivity
  have same : now-old = ∑ j ∈ live, sign j • (after j-before j) := by
    unfold now old
    rw [← Finset.sum_sub_distrib]
    simp only [smul_sub]
    exact (Finset.sum_subset (Finset.subset_univ live) (fun j _ no => by
      rw [off j no,sub_self])).symm
  have error : ‖now-old‖ ≤ (first:ℝ)*second*7^n*h^(-(2*(n:ℝ)*par.β))*bill := by
    rw [same]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ live, bill := by
        refine Finset.sum_le_sum ?_
        intro j hj
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (scale j) (delta j hj) (norm_nonneg _) (Real.rpow_nonneg hp.le _)
      _ = (live.card:ℝ)*bill := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count bn
  have split : now-K.starProjection now = old-K.starProjection old +
      Kᗮ.starProjection (now-old) := by
    rw [Submodule.starProjection_orthogonal_val,map_sub]
    abel
  rw [split]
  exact (norm_add_le _ _).trans ((add_le_add nominal
    ((Kᗮ.norm_starProjection_apply_le _).trans error)).trans charge)

#print axioms owner_return_residual

theorem owner_returned_gram (K : Submodule ℝ Y) (v w : Y)
    {h : ℝ} (hp : 0 < h)
    (a : ‖v-K.starProjection v‖ ≤ h^(blockExponent stage/8192))
    (b : ‖w-K.starProjection w‖ ≤ h^(blockExponent stage/8192)) :
    |inner ℝ v w-inner ℝ (K.starProjection v) (K.starProjection w)| ≤
      h^(blockExponent stage/4096) := by
  rw [owner_projection_remainder]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul a b (norm_nonneg _)
    (Real.rpow_nonneg hp.le _)).trans_eq ?_)
  rw [← Real.rpow_add hp,show blockExponent stage/8192 + blockExponent stage/8192 =
    blockExponent stage/4096 by ring]

#print axioms owner_returned_gram
end CriticalEmbedding.Feedback.PhysicalBand
