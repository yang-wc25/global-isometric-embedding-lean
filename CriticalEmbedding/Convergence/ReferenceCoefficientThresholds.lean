import CriticalEmbedding.Convergence.UniformPhysicalThresholds
import CriticalEmbedding.Convergence.GradientTable

/-!
# Higher coefficients of the same fixed reference at later blocks

After the reference and the physical scale have been fixed, its derivatives
at every finite order are bounded on the compact native observation sets.
The block smoothing width can pay every strictly positive power in a
coefficient table. The unweighted low entries retain their original guards;
they are not asserted to become small with the amplitude.

The resulting allowance is fixed before any incoming displacement, block
duration or future state. It may depend on the attained reference and its
fixed scale, as allowed for later blocks in manuscript lines 3503–3516.
-/

noncomputable section

open Manifold Bundle Set Filter GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Smoothing

section CompactCoefficients

variable {X Z «ι» : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype «ι»]

/-- The price is derived from the actual finite collection of smooth
coefficient functions, including an empty collection or empty supports. -/
theorem exists_compact_coefficient_jet_price (T : «ι» → Set X) (compact : ∀ a, IsCompact (T a))
    (f : «ι» → X → Z) (smooth : ∀ a z, z ∈ T a → ContDiffAt ℝ ∞ (f a) z)
    (offset m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a k, k ≤ m → ∀ z ∈ T a,
      ‖iteratedFDeriv ℝ (k + offset) (f a) z‖ ≤ K := by
  classical
  have each (a : «ι») (k : Fin (m + 1)) :
      ∃ C : ℝ, ∀ z ∈ T a, ‖iteratedFDeriv ℝ (k.val + offset) (f a) z‖ ≤ C := by
    apply (compact a).exists_bound_of_continuousOn
    intro z hz
    exact ((smooth a z hz).iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose C cost using each
  let K : ℝ := ∑ p : «ι» × Fin (m + 1), max 0 (C p.1 p.2)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun p _ ↦ le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro a k hk z hz
  let i : Fin (m + 1) := ⟨k, by omega⟩
  exact ((cost a i z hz).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (s := Finset.univ) (f := fun p : «ι» × Fin (m + 1) ↦ max 0 (C p.1 p.2))
      (fun p _ ↦ le_max_left _ _) (Finset.mem_univ (a, i)))

/-- An explicit price for a fixed source. The added one makes this allowance
positive even when all of its sampled jets vanish. -/
def fixedSourceThreshold (K ε target : ℝ) : ℝ :=
  min (1 / 2) ((target / (K + 1)) ^ ε⁻¹)

theorem fixedSourceThreshold_spec {K ε target : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (htarget : 0 < target) :
    0 < fixedSourceThreshold K ε target ∧ fixedSourceThreshold K ε target < 1 ∧
      ∀ (h u : ℝ), 0 < h → h ≤ fixedSourceThreshold K ε target → 0 < u → u ≤ 1 →
      ∀ (j : ℕ), 1 ≤ j → ∀ (Z : ℝ), 0 ≤ Z → Z ≤ K → (u * h ^ ε) ^ j * Z ≤ target := by
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos htarget hK1) _),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro h u hh ht hu hu1 j hj Z hZ hZK
  have hh1 : h ≤ 1 := (ht.trans (min_le_left _ _)).trans (by norm_num)
  have gain : h ^ ε ≤ target / (K + 1) := by
    have small := Real.rpow_le_rpow hh.le (ht.trans (min_le_right _ _)) hε.le
    rwa [Real.rpow_inv_rpow (div_nonneg htarget.le hK1.le) hε.ne'] at small
  have width : 0 ≤ u * h ^ ε := mul_nonneg hu.le (Real.rpow_nonneg hh.le _)
  have widthGain : u * h ^ ε ≤ h ^ ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 (Real.rpow_nonneg hh.le _)
  have widthOne : u * h ^ ε ≤ 1 := widthGain.trans (Real.rpow_le_one hh.le hh1 hε.le)
  calc
    _ ≤ (u * h ^ ε) * Z :=
      mul_le_mul_of_nonneg_right (pow_le_of_le_one width widthOne (by omega)) hZ
    _ ≤ h ^ ε * K := mul_le_mul widthGain hZK hZ (Real.rpow_nonneg hh.le _)
    _ ≤ (target / (K + 1)) * K := mul_le_mul_of_nonneg_right gain hK
    _ ≤ (target / (K + 1)) * (K + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg htarget.le hK1.le)
    _ = target := div_mul_cancel₀ _ hK1.ne'

/-- One actual source price yields all positive-weight entries. `loss` is
arbitrary: the norm of the jet is derived before this loss is selected. -/
theorem exists_fixed_source_weighted_table (T : «ι» → Set X) (compact : ∀ a, IsCompact (T a))
    (f : «ι» → X → Z) (smooth : ∀ a z, z ∈ T a → ContDiffAt ℝ ∞ (f a) z)
    (offset m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ε target : ℝ), 0 < ε → 0 < target →
      0 < fixedSourceThreshold K ε target ∧ fixedSourceThreshold K ε target < 1 ∧
      ∀ (h u : ℝ), 0 < h → h ≤ fixedSourceThreshold K ε target → 0 < u → u ≤ 1 →
      ∀ (loss : ℕ) (a : «ι») (k : ℕ), loss < k → k ≤ m → ∀ z ∈ T a,
        (u * h ^ ε) ^ (k - loss) * ‖iteratedFDeriv ℝ (k + offset) (f a) z‖ ≤ target := by
  obtain ⟨K, hK, jets⟩ := exists_compact_coefficient_jet_price T compact f smooth offset m
  refine ⟨K, hK, ?_⟩
  intro ε target hε htarget
  have spec := fixedSourceThreshold_spec hK hε htarget
  refine ⟨spec.1, spec.2.1, ?_⟩
  intro h u hh ht hu hu1 loss a k hloss hk z hz
  exact spec.2.2 h u hh ht hu hu1 (k - loss) (by omega) _ (norm_nonneg _) (jets a k hk z hz)

/-- A separate low table is preserved verbatim. The amplitude only pays
entries whose assigned width exponent is strictly positive. -/
theorem fixed_source_full_table {T : «ι» → Set X} {f : «ι» → X → Z} {offset m loss : ℕ}
    {K ε target h u : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (htarget : 0 < target)
    (hh : 0 < h) (ht : h ≤ fixedSourceThreshold K ε target) (hu : 0 < u) (hu1 : u ≤ 1)
    (low : ∀ a k, k ≤ loss → k ≤ m → ∀ z ∈ T a,
      ‖iteratedFDeriv ℝ (k + offset) (f a) z‖ ≤ target)
    (high : ∀ a k, loss < k → k ≤ m → ∀ z ∈ T a,
      ‖iteratedFDeriv ℝ (k + offset) (f a) z‖ ≤ K) :
    ∀ a k, k ≤ m → ∀ z ∈ T a,
      (u * h ^ ε) ^ (k - loss) * ‖iteratedFDeriv ℝ (k + offset) (f a) z‖ ≤ target := by
  intro a k hk z hz
  by_cases hlow : k ≤ loss
  · simpa only [Nat.sub_eq_zero_of_le hlow, pow_zero, one_mul] using low a k hlow hk z hz
  · exact (fixedSourceThreshold_spec hK hε htarget).2.2 h u hh ht hu hu1 (k - loss)
      (by omega) _ (norm_nonneg _) (high a k (by omega) hk z hz)

end CompactCoefficients

section PhysicalReference

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- The reference in common native target units. A constant choice of target
origin is immaterial to its first array and all its subsequent derivatives. -/
def nativeReferenceMap (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (Fstar : M → Y) (a : «ι») : X → Y :=
  (s : ℝ)⁻¹ • (Fstar ∘ (A.nativeCharts c s a).symm)

theorem nativeReferenceMap_smooth (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) :
    ContDiffAt ℝ ∞ (nativeReferenceMap A c s Fstar a) z := by
  have target := nativeOuterCutoff_support_in_chart (A.supportCutoff a) (c a) s hz
  have coordinate := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s) target
  have regular : ContDiffAt ℝ ∞ (Fstar ∘ ((A.nativeCharts c s a).symm : X → M)) z :=
    (hstar.contMDiffAt.comp z coordinate).contDiffAt
  exact regular.const_smul ((s : ℝ)⁻¹)

/-- Book the later block's first-array coefficient table on this same fixed
reference and fixed physical scale. The low first-array entries are not
inputs to this high-only conclusion. -/
theorem exists_fixed_reference_first_array_cap (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧ ∀ (h u : ℝ), 0 < h → h ≤ cap → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ m → ∀ z ∈ A.observationSet c s a,
        (u * h ^ ε) ^ (j - 1) *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar a)) z‖ ≤ 1 := by
  obtain ⟨K, hK, price⟩ := exists_fixed_source_weighted_table (A.observationSet c s)
    (fun a ↦ nativeOuterCutoff_hasCompactSupport (A.compactCutoff a) (c a) s)
    (nativeReferenceMap A c s Fstar) (nativeReferenceMap_smooth A c s Fstar hstar) 1 m
  have spec := price ε 1 hε zero_lt_one
  refine ⟨fixedSourceThreshold K ε 1, spec.1, spec.2.1, ?_⟩
  intro h u hh ht hu hu1 a j hj hm z hz
  rw [norm_iteratedFDeriv_fderiv]
  exact spec.2.2 h u hh ht hu hu1 1 a j (by omega) hm z hz

/-- All later grades of the same attained source have their own positive
allowances. The entire sequence of allowances precedes every future incoming
map and every finite duration of the blocks. -/
theorem exists_fixed_reference_block_caps (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (m : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ r, 0 < ε r) :
    ∃ cap : ℕ → ℝ, (∀ r, 0 < cap r ∧ cap r < 1) ∧
      ∀ r (h u : ℝ), 0 < h → h ≤ cap r → 0 < u → u ≤ 1 →
        ∀ a j, 2 ≤ j → j ≤ m r → ∀ z ∈ A.observationSet c s a,
          (u * h ^ ε r) ^ (j - 1) *
            ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar a)) z‖ ≤ 1 := by
  choose cap positive small table using fun r ↦
    exists_fixed_reference_first_array_cap A c s Fstar hstar (m r) (ε r) (hε r)
  exact ⟨cap, fun r ↦ ⟨positive r, small r⟩, table⟩

/-- Reserve the original block-zero allowance and only price the later
source tables from the now attained reference. This is the order of choices
needed when the initial reference itself was built after h₀ was fixed. -/
theorem exists_reference_tail_caps (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (m : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ r, 0 < ε r) (first : ℝ) (hfirst : 0 < first) :
    ∃ analytic : ℕ → ℝ, analytic 0 = first ∧ (∀ r, 0 < analytic r) ∧
      ∀ r (h u : ℝ), 0 < h → h ≤ analytic (r + 1) → 0 < u → u ≤ 1 →
        ∀ a j, 2 ≤ j → j ≤ m (r + 1) → ∀ z ∈ A.observationSet c s a,
          (u * h ^ ε (r + 1)) ^ (j - 1) *
            ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar a)) z‖ ≤ 1 := by
  obtain ⟨cap, positive, table⟩ := exists_fixed_reference_block_caps A c s Fstar hstar
    (fun r ↦ m (r + 1)) (fun r ↦ ε (r + 1)) (fun r ↦ hε (r + 1))
  let analytic : ℕ → ℝ
    | 0 => first
    | r + 1 => cap r
  refine ⟨analytic, rfl, ?_, table⟩
  intro r
  cases r with
  | zero => exact hfirst
  | succ r => exact (positive r).1

/-- The high coefficients of the later source can be paid without changing
the initial amplitude already required of the installed map. -/
theorem exists_reference_caps_preserving_initial_amplitude
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar) (b : ℕ → TransferBlock)
    (initial : ℕ → ℝ) (hi : 0 < initial 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧
      physicalInitialAmplitude A b analytic ρ hρ = physicalInitialAmplitude A b initial ρ hρ ∧
      ∀ r (h u : ℝ), 0 < h → h ≤ physicalUniformThreshold A b analytic ρ hρ (r + 1) →
      0 < u → u ≤ 1 → ∀ a j, 2 ≤ j → j ≤ (b (r + 2)).grade →
      ∀ z ∈ A.observationSet c s a,
        (u * h ^ (b (r + 1)).ε) ^ (j - 1) *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar a)) z‖ ≤ 1 := by
  obtain ⟨analytic, same, positive, table⟩ := exists_reference_tail_caps A c s Fstar hstar
    (fun r ↦ (b (r + 1)).grade) (fun r ↦ (b r).ε) (fun r ↦ (b r).ε_pos) (initial 0) hi
  refine ⟨analytic, positive, physicalInitialAmplitude_initial_congr A b b analytic initial ρ hρ rfl same, ?_⟩
  intro r h u hh ht hu hu1 a j hj hm z hz
  exact table r h u hh
    (ht.trans (physicalUniformThreshold_spec A b analytic ρ hρ positive (r + 1)).2.2.1)
    hu hu1 a j hj hm z hz

end PhysicalReference

#print axioms exists_compact_coefficient_jet_price
#print axioms fixedSourceThreshold_spec
#print axioms fixed_source_full_table
#print axioms exists_fixed_reference_first_array_cap
#print axioms exists_fixed_reference_block_caps
#print axioms exists_reference_caps_preserving_initial_amplitude

end CriticalEmbedding.Convergence
end
