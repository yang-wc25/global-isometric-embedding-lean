import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import CriticalEmbedding.NewBatch08.PacketFamilyJets

/-! Finite-order material budgets for the faithful reading of the forcing
and the actual finite operator that synthesizes normalized shape rows. -/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

private local instance dualNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

private theorem fixed_map_weightedJetBound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Y →L[ℝ] Z) {O : Set X} (hO : IsOpen O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (f : X → Y) (hf : ContDiffOn ℝ J f O)
    {T C : ℝ} (hT : WeightedJetBound J δ O f T) (hL : ‖L‖ ≤ C) :
    WeightedJetBound J δ O (fun x => L (f x)) (C * T) := by
  refine ⟨mul_nonneg (L.opNorm_nonneg.trans hL) hT.1, ?_⟩
  intro k hk x hx
  have hk' : (k : ℕ∞ω) ≤ J := by exact_mod_cast hk
  have h := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hO.mem_nhds hx)) (n := k) hk'
  calc
    _ ≤ (δ : ℝ)^k * (‖L‖ * ‖iteratedFDeriv ℝ k f x‖) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg δ.property.le _)
    _ = ‖L‖ * ((δ : ℝ)^k * ‖iteratedFDeriv ℝ k f x‖) := by ring
    _ ≤ ‖L‖ * T := mul_le_mul_of_nonneg_left (hT.2 k hk x hx) L.opNorm_nonneg
    _ ≤ C * T := mul_le_mul_of_nonneg_right hL hT.1

/-- Reading every ordered entry costs the norm of the fixed reading operator
at every derivative order, including zero. -/
theorem bilinearEntries_weightedJetBound (n J : ℕ) (δ : {r : ℝ // 0 < r})
    {O : Set (E n)} (hO : IsOpen O) (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ) (T : ℝ)
    (hW : ContDiffOn ℝ J W O) (hT : WeightedJetBound J δ O W T) :
    WeightedJetBound J δ O (fun x => bilinearEntries n (W x)) (‖bilinearEntries n‖ * T) :=
  fixed_map_weightedJetBound (bilinearEntries n) hO J δ W hW hT le_rfl

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ
local notation "Entries" => EuclideanSpace ℝ (Fin n × Fin n)

private local instance outputNorm : NormedAddCommGroup (E q →L[ℝ] Entries) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance outputSpace : NormedSpace ℝ (E q →L[ℝ] Entries) := inferInstance

/-- Summing the actual row prices controls the same full entry map used for
the Gram coefficient. Each coordinate of the coefficient vector has norm at most one. -/
theorem normalRowEntryMap_weightedJetBound (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) {O : Set (E n)} (hO : IsOpen O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (R : Fin q → ℝ)
    (hreg : ∀ i, ContDiffOn ℝ J (normalizedNormalShapeRow μ F (U i)) O)
    (hR : ∀ i, WeightedJetBound J δ O (normalizedNormalShapeRow μ F (U i)) (R i)) :
    WeightedJetBound J δ O (normalRowEntryMap μ F U) (‖bilinearEntries n‖ * ∑ i, R i) := by
  let row := fun i => normalizedNormalShapeRow μ F (U i)
  let coord : Fin q → E q →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin q => ℝ)
  let insertRow := fun i : Fin q => ContinuousLinearMap.smulRightL ℝ (E q) Entries (coord i)
  let L := fun i => (insertRow i).comp (bilinearEntries n)
  have hcoord (i : Fin q) : ‖coord i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul, coord, PiLp.proj_apply] using PiLp.norm_apply_le v i
  have hinsert (i : Fin q) : ‖insertRow i‖ ≤ 1 := by
    calc
      _ ≤ ‖ContinuousLinearMap.smulRightL ℝ (E q) Entries‖ * ‖coord i‖ :=
        (ContinuousLinearMap.smulRightL ℝ (E q) Entries).le_opNorm (coord i)
      _ ≤ 1 * 1 := mul_le_mul ContinuousLinearMap.norm_smulRightL_le (hcoord i)
        (coord i).opNorm_nonneg zero_le_one
      _ = 1 := one_mul _
  have hL (i : Fin q) : ‖L i‖ ≤ ‖bilinearEntries n‖ := by
    calc
      _ ≤ ‖insertRow i‖ * ‖bilinearEntries n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖bilinearEntries n‖ :=
        mul_le_mul_of_nonneg_right (hinsert i) (bilinearEntries n).opNorm_nonneg
      _ = _ := one_mul _
  let f := fun (i : Fin q) (x : E n) => L i (row i x)
  have hf (i : Fin q) : ContDiffOn ℝ J (f i) O :=
    (L i).contDiff.comp_contDiffOn (hreg i)
  have hcost (i : Fin q) : WeightedJetBound J δ O (f i) (‖bilinearEntries n‖ * R i) :=
    fixed_map_weightedJetBound (L i) hO J δ (row i) (hreg i) (hR i) (hL i)
  have heq : normalRowEntryMap μ F U = fun x => ∑ i, f i x := by
    funext x
    apply ContinuousLinearMap.ext
    intro e
    rw [normalRowEntryMap_apply, map_sum, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (bilinearEntries n).map_smul (e i) (normalizedNormalShapeRow μ F (U i) x)
  rw [heq]
  refine ⟨mul_nonneg (bilinearEntries n).opNorm_nonneg (Finset.sum_nonneg fun i _ => (hR i).1), ?_⟩
  intro k hk x hx
  have hk' : (k : ℕ∞ω) ≤ J := by exact_mod_cast hk
  have h := NewBatch08.weighted_finset_sum_jet_le Finset.univ hO.uniqueDiffOn hx f
    (fun i _ => (hf i x hx).of_le hk') δ.property.le (fun i => ‖bilinearEntries n‖ * R i)
    (fun i _ => by
      rw [iteratedFDerivWithin_of_isOpen _ hO hx]
      exact (hcost i).2 k hk x hx)
  simpa only [iteratedFDerivWithin_of_isOpen _ hO hx, Finset.mul_sum] using h

end CriticalEmbedding.NewBatch09
