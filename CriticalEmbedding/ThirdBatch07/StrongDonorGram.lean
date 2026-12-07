import CriticalEmbedding.ThirdBatch07.TerminalMixedGram
import CriticalEmbedding.Installation.NativeAccelerationJets

/-! # The strong donor Gram with unit zeroth-order columns

Strong corrections may share a direction and overlap in their supports.
The bound below uses the Gram of the complete position sum.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram

namespace CriticalEmbedding.ThirdBatch07.StrongDonorGram
variable {n N : ℕ} {κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem separate_price {H B₀ B₁ C t : ℝ} (hH : 0 ≤ H) (hB₀ : 0 ≤ B₀)
    (hB₁ : 0 ≤ B₁) (hC : 1 ≤ C) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    H^3 * (B₀+t*B₁)^2 / C^2 ≤ H^3 * B₀^2 / C^2 + t * H^3 * (2*B₀*B₁ + B₁^2) := by
  have ht₂ : t^2 ≤ t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hslow := div_le_self (show 0 ≤ H^3 * (2*t*B₀*B₁ + t^2*B₁^2) by positivity)
    (one_le_pow₀ hC (n := 2))
  calc
    _ = H^3*B₀^2/C^2 + H^3*(2*t*B₀*B₁ + t^2*B₁^2)/C^2 := by ring
    _ ≤ H^3*B₀^2/C^2 + H^3*(2*t*B₀*B₁ + t^2*B₁^2) := add_le_add le_rfl hslow
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₂ (sq_nonneg B₁))
        (pow_nonneg hH 3)]

/-- Full normalized Riesz Gram operator of the actual strong position. Its
leading price depends on the scalar amplitudes; all differentiated-column
prices occur with the small native width ratio. -/
theorem strong_gramOperator_divided_slow_column_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (L : Finset κ) (b : κ → D → ℝ) (Vd : κ → D → V) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : 0 < μ) (hC : 1 ≤ C) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hb : ∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hV : ∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O)
    (bV : ∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1)
    (hQ : ∀ j ∈ L, 0 ≤ Q j)
    (dV : ∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) :
    let strong := (μ / (2*C)) • packetPosition L b Vd
    let H := (2 : ℝ)^J
    let B₀ := ∑ j ∈ L, B j
    let B₁ := ∑ j ∈ L, B j * Q j
    JetBudget J nativeScale O S (fun x => (μ^2)⁻¹ • gramOperator strong x)
      (H^3 * B₀^2 / C^2 + t * H^3 * (2*B₀*B₁ + B₁^2)) := by
  classical
  intro strong H B₀ B₁
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have columns (j : κ) (hj : j ∈ L) :
      WeightedJetBound (J+1) nativeScale S (Vd j) (1+t*Q j) := by
    have htQ := mul_nonneg ht (hQ j hj)
    refine ⟨by positivity, ?_⟩
    intro k hk x hx
    cases k with
    | zero =>
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        (bV j hj x hx).trans (le_add_of_nonneg_right htQ)
    | succ k =>
      simp only [one_pow, one_mul]
      exact ((dV j hj).2 k (by omega) x hx).trans (le_add_of_nonneg_left zero_le_one)
  have hsum : (∑ j ∈ L, (2:ℝ)^(J+1) * B j * (1+t*Q j)) =
      (2*H) * (B₀ + t*B₁) := by
    calc
      _ = ∑ j ∈ L, (2*H) * (B j + t*(B j*Q j)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [H]
        rw [pow_succ]
        ring
      _ = _ := by
        dsimp only [B₀, B₁]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have same : totalPosition L b Vd μ C = strong := by
    funext x
    simp only [totalPosition, DonorJets.position, strong, Pi.smul_apply, packetPosition,
      rowPosition, Finset.smul_sum, smul_smul]
  have raw := total_gram_jets L J O S hO hSO b Vd μ C hμ.le hCpos B (fun j => 1+t*Q j)
    (fun j hj => (hb j hj).1) hV (fun j hj => (hb j hj).2) columns
  rw [same, hsum] at raw
  have packetSmooth : ContDiffOn ℝ (J+1 : ℕ) (packetPosition L b Vd) O :=
    ContDiffOn.sum (fun j hj => (hb j hj).1.smul (hV j hj))
  have hs : ContDiffOn ℝ (J+1 : ℕ) strong O := packetSmooth.const_smul (μ/(2*C))
  have hd : ContDiffOn ℝ J (fderiv ℝ strong) O := hs.fderiv_of_isOpen hO (by simp)
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)
  have hG : ContDiffOn ℝ J (gramOperator strong) O := (adj.contDiff.comp_contDiffOn hd).clm_comp hd
  have paid := JetBudget.const_smul hO hSO (μ^2)⁻¹
    (show JetBudget J nativeScale O S (gramOperator strong) _ from ⟨hG, raw⟩)
  apply JetBudget.le paid
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg μ))]
  have hH : 0 ≤ H := pow_nonneg (by norm_num) _
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun j hj => (hb j hj).2.1
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun j hj => mul_nonneg (hb j hj).2.1 (hQ j hj)
  calc
    _ = ((μ^2)⁻¹ * μ^2) * (H^3 * (B₀+t*B₁)^2) / C^2 := by
      change (μ^2)⁻¹ * (μ^2 / C^2 * (H/4 * ((2*H) * (B₀+t*B₁))^2)) = _
      ring
    _ = H^3 * (B₀+t*B₁)^2 / C^2 := by rw [inv_mul_cancel₀ (pow_ne_zero _ hμ.ne'), one_mul]
    _ ≤ _ := separate_price hH hB₀ hB₁ hC ht ht₁

end CriticalEmbedding.ThirdBatch07.StrongDonorGram

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram
namespace CriticalEmbedding.ThirdBatch07
variable {n N : ℕ} {κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

theorem strong_donor_uniform_gram_consumer
    (J : ℕ) (L : Finset κ) (B : κ → ℝ) (hB : ∀ j ∈ L, 0 ≤ B j) :
    ∃ K > (0 : ℝ), ∀ (Q : κ → ℝ), (∀ j ∈ L, 0 ≤ Q j) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ j ∈ L, Q j)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (μ C t : ℝ), 0 < μ → 1 ≤ C → 0 ≤ t → t ≤ δ →
        ∀ (O S : Set D) (b : κ → D → ℝ) (Vd : κ → D → V),
          IsOpen O → S ⊆ O →
          (∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j)) →
          (∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O) →
          (∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1) →
          (∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) →
          let strong := (μ/(2*C)) • packetPosition L b Vd
          JetBudget J nativeScale O S
            (fun x => (μ^2)⁻¹ • gramOperator strong x) (K / C^2) := by
  classical
  let H := (2 : ℝ)^J
  let A := ∑ j ∈ L, B j
  have hA : 0 ≤ A := Finset.sum_nonneg hB
  have hH : 0 ≤ H := pow_nonneg (by norm_num) _
  refine ⟨1+4*H^3*A^2, by positivity, ?_⟩
  intro Q hQ
  let denom := 1 + ∑ j ∈ L, Q j
  have hone : 1 ≤ denom := le_add_of_nonneg_right (Finset.sum_nonneg hQ)
  have hd : 0 < denom := zero_lt_one.trans_le hone
  refine ⟨denom⁻¹, inv_pos.mpr hd, rfl, (inv_le_one₀ hd).2 hone, ?_⟩
  intro μ C t hμ hC ht htδ O S b Vd hO hSO hb hV bV dV strong
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have columns (j : κ) (hj : j ∈ L) : positiveJets J S (Vd j) (1 * (1 : ℝ)) := by
    have hq : Q j ≤ denom := (Finset.single_le_sum hQ hj).trans (le_add_of_nonneg_left zero_le_one)
    have bounded : t*Q j ≤ 1 :=
      (mul_le_mul_of_nonneg_right htδ (hQ j hj)).trans ((inv_mul_le_one₀ hd).2 hq)
    have bound : t*Q j ≤ 1*(1:ℝ) := by simpa only [one_mul] using bounded
    exact ⟨(mul_nonneg ht (hQ j hj)).trans bound,
      fun k hk x hx => ((dV j hj).2 k hk x hx).trans bound⟩
  have raw := StrongDonorGram.strong_gramOperator_divided_slow_column_jets J O S hO hSO
    L b Vd B (fun _ => 1) (μ/C) 1 1 (div_pos hμ hCpos) le_rfl zero_le_one le_rfl
    hb hV bV (fun _ _ => zero_le_one) columns
  change JetBudget J nativeScale O S
    (fun x => ((μ/C)^2)⁻¹ • gramOperator (((μ/C)/(2*(1:ℝ))) • packetPosition L b Vd) x)
    (H^3*A^2/(1:ℝ)^2 + 1*H^3*(2*A*(∑ j ∈ L, B j*1) + (∑ j ∈ L, B j*1)^2)) at raw
  have same : ((μ/C)/(2*(1:ℝ))) • packetPosition L b Vd = strong := by
    have factor : (μ/C)/(2*(1:ℝ)) = μ/(2*C) := by field_simp [hCpos.ne'] <;> ring
    exact congrArg (fun a : ℝ => a • packetPosition L b Vd) factor
  have price : H^3*A^2/(1:ℝ)^2 + 1*H^3*(2*A*(∑ j ∈ L, B j*1) + (∑ j ∈ L, B j*1)^2) =
      4*H^3*A^2 := by
    simp only [A, mul_one, one_pow, div_one, one_mul]
    ring
  rw [same, price] at raw
  have scaled := JetBudget.const_smul hO hSO (C^2)⁻¹ raw
  have factor : (C^2)⁻¹ * ((μ/C)^2)⁻¹ = (μ^2)⁻¹ := by
    field_simp [hCpos.ne', hμ.ne'] <;> ring
  have normalized :
      (C^2)⁻¹ • (fun x : D => ((μ/C)^2)⁻¹ • gramOperator strong x) =
      (fun x : D => (μ^2)⁻¹ • gramOperator strong x) := by
    funext x
    change (C^2)⁻¹ • (((μ/C)^2)⁻¹ • gramOperator strong x) = (μ^2)⁻¹ • gramOperator strong x
    rw [smul_smul, factor]
  rw [normalized] at scaled
  apply JetBudget.le scaled
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg C))]
  calc
    _ = (4*H^3*A^2)/C^2 := by ring
    _ ≤ (1+4*H^3*A^2)/C^2 :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg C)

end CriticalEmbedding.ThirdBatch07
