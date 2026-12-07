import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)
local notation "Frame" => X →L[ℝ] Y

theorem exists_weighted_frameResponse_jets_of_amplitude
    (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (A H : X → Frame),
        ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖A x v‖) →
        (∀ x ∈ O, ‖H x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O A M →
        WeightedJetBound (J + 1) σ O H (M * ρ) →
        JetBudget J σ O O (NormalResponse.frameResponse A H μ) (K * ρ)
    := by
  obtain ⟨K₀, hK₀, hframe⟩ :=
    exists_weighted_frameResponse_jets (n := n) (N := N) J a M ha hM
  let c : ℝ := 1 + 12 * M / a
  have hc₁ : 1 ≤ c := by
    have hterm : 0 ≤ 12 * M / a := by positivity
    dsimp only [c]
    linarith only [hterm]
  have hMc : M ≤ (a / 12) * c := by
    have hid : (a / 12) * c = a / 12 + M := by
      dsimp only [c]
      field_simp [ha.ne'] <;> ring
    rw [hid]
    linarith only [ha]
  refine ⟨c * K₀, mul_pos (zero_lt_one.trans_le hc₁) hK₀, ?_⟩
  intro ρ hρ hρ₁ σ μ hμ hμ₁ O hO A H hA hH hlower hsmall bA bH
  let δ : ℝ := min 1 (c * ρ)
  have hρδ : ρ ≤ δ := by
    apply le_min hρ₁
    calc
      ρ = 1 * ρ := (one_mul ρ).symm
      _ ≤ c * ρ := mul_le_mul_of_nonneg_right hc₁ hρ.le
  have hδ : 0 < δ := hρ.trans_le hρδ
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ c * ρ := min_le_right _ _
  let Hhat : X → Frame := δ⁻¹ • H
  have hHhat : ContDiffOn ℝ ∞ Hhat O := hH.const_smul (δ⁻¹ : ℝ)
  have hbudget : JetBudget (J+1) σ O O H (M * ρ) := ⟨hH.of_le (by simp), bH⟩
  have hscaled : JetBudget (J+1) σ O O Hhat (|δ⁻¹| * (M * ρ)) :=
    JetBudget.const_smul hO Set.Subset.rfl δ⁻¹ hbudget
  have hcancel (v : ℝ) : δ⁻¹ * (v * δ) = v := by
    calc
      _ = (δ⁻¹ * δ) * v := by ring
      _ = v := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
  have hprice : |δ⁻¹| * (M * ρ) ≤ M := by
    rw [abs_of_pos (inv_pos.mpr hδ)]
    calc
      _ ≤ δ⁻¹ * (M * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρδ hM) (inv_pos.mpr hδ).le
      _ = M := hcancel M
  have hhatSmall (x : X) (hx : x ∈ O) : ‖Hhat x‖ ≤ a / 12 := by
    have hvalue : ‖H x‖ ≤ M * ρ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using bH.2 0 (Nat.zero_le _) x hx
    have hboth : ‖H x‖ ≤ (a / 12) * δ := by
      dsimp only [δ]
      rcases le_total (1 : ℝ) (c * ρ) with h | h
      · simpa only [min_eq_left h, mul_one] using hsmall x hx
      · rw [min_eq_right h]
        calc
          _ ≤ M * ρ := hvalue
          _ ≤ ((a / 12) * c) * ρ := mul_le_mul_of_nonneg_right hMc hρ.le
          _ = (a / 12) * (c * ρ) := mul_assoc _ _ _
    change ‖δ⁻¹ • H x‖ ≤ a / 12
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    calc
      _ ≤ δ⁻¹ * ((a / 12) * δ) := mul_le_mul_of_nonneg_left hboth (inv_pos.mpr hδ).le
      _ = a / 12 := hcancel _
  have hnew := hframe σ (μ * δ) (mul_pos hμ hδ)
    ((mul_le_of_le_one_right hμ.le hδ₁).trans hμ₁)
    O hO A Hhat hA hHhat hlower hhatSmall bA (hscaled.le hprice).2
  have harg (x : X) : (μ * δ) • Hhat x = μ • H x := by
    change (μ * δ) • (δ⁻¹ • H x) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one]
  have hmult : δ * (μ * δ)⁻¹ = μ⁻¹ := by
    field_simp [hμ.ne', hδ.ne'] <;> ring
  have hsame : NormalResponse.frameResponse A H μ =
      δ • NormalResponse.frameResponse A Hhat (μ * δ) := by
    funext x
    change μ⁻¹ • UniformPolar.transportRemainder (A x, μ • H x) =
      δ • ((μ * δ)⁻¹ • UniformPolar.transportRemainder (A x, (μ * δ) • Hhat x))
    rw [harg x, smul_smul, hmult]
  rw [hsame]
  apply (JetBudget.const_smul hO Set.Subset.rfl δ hnew).le
  rw [abs_of_pos hδ]
  calc
    _ ≤ (c * ρ) * K₀ := mul_le_mul_of_nonneg_right hδc hK₀.le
    _ = (c * K₀) * ρ := by ring

end CriticalEmbedding.ThirdBatch09
end
