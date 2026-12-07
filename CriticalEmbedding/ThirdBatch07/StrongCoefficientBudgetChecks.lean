import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets
namespace CriticalEmbedding.ThirdBatch07
variable {n : ℕ} {ι : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)


private theorem coefficient_sum_budget {g : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (a : ι → D → ℝ) (P : ι → ℝ)
    (ha : ∀ i ∈ I, JetBudget g nativeScale O S (a i) (P i)) :
    JetBudget g nativeScale O S (fun y => ∑ i ∈ I, a i y) (∑ i ∈ I, P i) := by
  refine ⟨ContDiffOn.sum (fun i hi => (ha i hi).1), Finset.sum_nonneg (fun i hi => (ha i hi).2.1), ?_⟩
  intro j hj y hy
  have hj' : (j : ℕ∞ω) ≤ g := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((ha i hi).1.contDiffAt (hO.mem_nhds (hSO hy))).of_le hj')]
  simp only [one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    by simpa [nativeScale] using (ha i hi).2.2 j hj y hy)

theorem strong_coefficient_budget_consumer
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω)
    (V : ι → ℝ) (hV : ∀ i ∈ I, 0 ≤ V i) :
    ∃ B > (0 : ℝ), ∀ (Q : ι → ℝ), (∀ i ∈ I, 0 ≤ Q i) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ i ∈ I, Q i)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (c : D) (s : {w : ℝ // 0 < w}) (r : ι → {w : ℝ // 0 < w}),
        (s : ℝ) ≤ 1 → (∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ δ) →
        ∀ (O S : Set D) (q : ι → D → ℝ) (angle : ι → ℝ),
          let point := fun y : D => c + (s : ℝ) • y
          IsOpen O → S ⊆ O → Set.MapsTo point O Ω → Set.MapsTo point S K →
          (∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (q i) Ω) →
          (∀ i ∈ I, ∀ z ∈ point '' S, |q i z| ≤ V i) →
          (∀ i ∈ I, ∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ z ∈ point '' S,
            (r i : ℝ)^k * ‖iteratedFDeriv ℝ k (q i) z‖ ≤ Q i) →
          JetBudget (J+1) nativeScale O S
            (fun y => ∑ i ∈ I, q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) B := by
  classical
  have profile (i : {i // i ∈ I}) :=
    exists_native_periodic_profile_jet_bound (φ i) hK hΩ hKΩ (hφ i i.property)
      Real.cos Real.contDiff_cos (period := 2 * Real.pi) (by positivity) Real.cos_periodic (J+1)
  choose P hP hprofile using profile
  let price (i : ι) : ℝ :=
    if hi : i ∈ I then (2:ℝ)^(J+1)*(V i+1)*P ⟨i, hi⟩ else 0
  have hprice (i : ι) (hi : i ∈ I) : 0 ≤ price i := by
    simp only [price, dite_eq_left hi]
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (hV i hi) zero_le_one)) (hP _).le
  refine ⟨1+∑ i ∈ I, price i, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hprice), ?_⟩
  intro Q hQ
  let denom := 1 + ∑ i ∈ I, Q i
  have hsum : 0 ≤ ∑ i ∈ I, Q i := Finset.sum_nonneg hQ
  have hone : 1 ≤ denom := le_add_of_nonneg_right hsum
  have hden : 0 < denom := zero_lt_one.trans_le hone
  have hinv : denom⁻¹ ≤ 1 := (inv_le_one₀ hden).2 hone
  refine ⟨denom⁻¹, inv_pos.mpr hden, rfl, hinv, ?_⟩
  intro c s r hs hratio O S q angle point hO hSO hmap hobs hreg hvalue hder
  have affine : ContDiffOn ℝ (J+1 : ℕ) point O :=
    (contDiff_const.add (contDiff_id.const_smul (s : ℝ))).contDiffOn
  have rows (i : ι) (hi : i ∈ I) : JetBudget (J+1) nativeScale O S
      (fun y => q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) (price i) := by
    have width : (s : ℝ) ≤ (r i : ℝ) := (div_le_one (r i).property).mp ((hratio i hi).trans hinv)
    have hqi : Q i ≤ ∑ j ∈ I, Q j := Finset.single_le_sum hQ hi
    have hδ : denom⁻¹ * Q i ≤ 1 :=
      (inv_mul_le_one₀ hden).2 (hqi.trans (le_add_of_nonneg_left zero_le_one))
    have hsmall := (mul_le_mul_of_nonneg_right (hratio i hi) (hQ i hi)).trans hδ
    have pos := previous_width_positiveJets J S (q i) c s (r i) width (Q i) (hQ i hi)
      (fun k hk y hy => hder i hi (k+1) (by omega) (by omega) (point y) ⟨y, hy, rfl⟩)
    have physical : JetBudget (J+1) nativeScale O S (fun y => q i (point y)) (V i+1) := by
      refine ⟨(hreg i hi).comp affine hmap, add_nonneg (hV i hi) zero_le_one, ?_⟩
      intro k hk y hy
      cases k with
      | zero =>
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact (hvalue i hi (point y) ⟨y, hy, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)
      | succ k =>
        simp only [one_pow, one_mul]
        exact ((pos.2 k (by omega) y hy).trans hsmall).trans (le_add_of_nonneg_left (hV i hi))
    have phaseReg : ContDiffOn ℝ (J+1 : ℕ) (φ i) Ω := (hφ i hi).of_le (by simp)
    have nativeReg : ContDiffOn ℝ (J+1 : ℕ) (nativePhase (φ i) c s) O :=
      (phaseReg.comp affine hmap).const_smul (s : ℝ)⁻¹
    have cosine : JetBudget (J+1) nativeScale O S
        (fun y => Real.cos (angle i + nativePhase (φ i) c s y)) (P ⟨i, hi⟩) := by
      refine ⟨(contDiffOn_const.add nativeReg).cos, (hP _).le, ?_⟩
      intro k hk y hy
      simpa [nativeScale] using hprofile ⟨i, hi⟩ (angle i) c s hs y (hobs hy) k hk
    simpa only [price, dite_eq_left hi, smul_eq_mul] using JetBudget.smul hO hSO physical cosine
  apply JetBudget.le (coefficient_sum_budget hO hSO I
    (fun i y => q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) price rows)
  exact le_add_of_nonneg_left zero_le_one

example
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω)
    (V : ι → ℝ) (hV : ∀ i ∈ I, 0 ≤ V i) :
    ∃ B > (0 : ℝ), ∀ (Q : ι → ℝ), (∀ i ∈ I, 0 ≤ Q i) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ i ∈ I, Q i)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (c : D) (s : {w : ℝ // 0 < w}) (r : ι → {w : ℝ // 0 < w}),
        (s : ℝ) ≤ 1 → (∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ δ) →
        ∀ (O S : Set D) (q : ι → D → ℝ) (angle : ι → ℝ),
          let point := fun y : D => c + (s : ℝ) • y
          IsOpen O → S ⊆ O → Set.MapsTo point O Ω → Set.MapsTo point S K →
          (∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (q i) Ω) →
          (∀ i ∈ I, ∀ z ∈ point '' S, |q i z| ≤ V i) →
          (∀ i ∈ I, ∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ z ∈ point '' S,
            (r i : ℝ)^k * ‖iteratedFDeriv ℝ k (q i) z‖ ≤ Q i) →
          JetBudget (J+1) nativeScale O S
            (fun y => ∑ i ∈ I, q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) B :=
  strong_coefficient_budget_consumer (n := n) (ι := ι)
    J I φ K Ω hK hΩ hKΩ hφ V hV

#check @strong_coefficient_budget_consumer
#print axioms strong_coefficient_budget_consumer

end CriticalEmbedding.ThirdBatch07
