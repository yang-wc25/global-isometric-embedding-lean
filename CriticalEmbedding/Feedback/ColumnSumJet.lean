import CriticalEmbedding.Feedback.PhysicalColumnSum
import CriticalEmbedding.Feedback.SimultaneousSampling

/-! Moving the observation mask to the actual sample centres costs
only the ratio to the mask width. It does not require that the
coefficient field still varies at that slow width. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function MeasureTheory
open scoped BigOperators ContDiff Topology Classical NNReal
open Endpoint Convergence Convergence.Smoothing Installation Endpoint.GaussianPrimary
open Installation.NativeAccelerationJets
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 200000
variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {t : ℝ // 0 < t}

theorem packetOffset_norm (H : X × X → B) (sm : ContDiff ℝ ∞ H) (k : ℕ) (z y : X) :
    ‖iteratedFDeriv ℝ k (fun w => H (z,w)) y‖ ≤ ‖iteratedFDeriv ℝ k H (z,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ X X
  have shift (w : X) : (z,(0:X)) + L w = (z,w) := by simp [L]
  have h := material_affine_slice_jet H sm (z,(0:X)) L y k
  simp only [shift] at h
  rw [h]
  apply ((iteratedFDeriv ℝ k H (z,y)).norm_compContinuousLinearMap_le _).trans
  have one : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    simp [L,Prod.norm_def]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) one)


#print axioms packetOffset_norm

theorem column_sum_jet (n J : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ (W : E n → ℝ), ContDiff ℝ ∞ W →
      ∀ (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      ∀ P : ℝ, WeightedJetBound (J+1) w univ W P →
      ∀ (S : Finset (Fin n → ℤ)) (F : ↥S → E n → B), (∀ i, ContDiff ℝ ∞ (F i)) →
      ∀ M ≥ (0:ℝ), (∀ i y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (F i) y‖ ≤ M * Real.exp (-c*‖y‖^2)) →
      ForcingJet J d univ univ
        (fun x => ∑ i : ↥S, physicalColumn W r d i.val (F i) x) (C*P*M*((d:ℝ)/w)) := by
  obtain ⟨C,hC,pay⟩ := physical_column_total (V:=B) n J c hc
  refine ⟨C,hC,?_⟩
  intro W sw r d w fine narrow P price S F sf M nn paid
  let T := fun i : Fin n → ℤ => if hi : i ∈ S then F ⟨i,hi⟩ else (fun _ => (0:B))
  have reg (i) (hi : i ∈ S) : ContDiff ℝ ∞ (T i) := by
    dsimp only [T]
    rw [dif_pos hi]
    exact sf _
  have bound (i) (hi : i ∈ S) (y) (k) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k (T i) y‖ ≤ M * Real.exp (-c*‖y‖^2) := by
    dsimp only [T]
    rw [dif_pos hi]
    exact paid _ y k hk
  have cols (i : ↥S) : ContDiff ℝ ∞ (physicalColumn W r d i.val (F i)) :=
    ((sw.sub contDiff_const).smul ((sf i).comp
      ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹))).const_smul _
  have smooth := ContDiff.sum (s:=Finset.univ) (fun i _ => cols i)
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),?_,?_⟩
  · have a := d.property
    have b := w.property
    have p := price.1
    positivity
  intro k hk x _
  have total := pay W sw r d w fine narrow P price S T reg M nn bound x k hk
  rw [← Finset.sum_coe_sort S (fun i => (d:ℝ)^k * ‖iteratedFDeriv ℝ k
      (physicalColumn W r d i (T i)) x‖)] at total
  simp only [T,dif_pos (Subtype.property _)] at total
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((cols i).contDiffAt).of_le (by simp))]
  apply le_trans _ total
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d.property.le k)

#print axioms column_sum_jet

end CriticalEmbedding.Feedback
