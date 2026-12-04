import CriticalEmbedding.Stress.KernelSurjectivityPersistence
import Mathlib.Tactic.Linarith

/-! A uniform bound for solving the residual equation on the actual held
kernel. A fixed linear right inverse is used only near each initial joint
operator. Compactness combines the local bounds without a global inverse field. -/

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

variable {S H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Near an onto map, one positive norm bound works for preimages under all
nearby operators. The target may be zero dimensional. -/
theorem exists_bounded_preimages_near_surjection (F : S →L[ℝ] H) (hF : Function.Surjective F) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ G in 𝓝 F, ∀ y : H, ∃ w : S, G w = y ∧ ‖w‖ ≤ L * ‖y‖ := by
  obtain ⟨Rₗ, hR⟩ := F.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hF)
  let R := Rₗ.toContinuousLinearMap
  have hr : Function.RightInverse R F := LinearMap.ext_iff.mp hR
  let T : (S →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) := (ContinuousLinearMap.compL ℝ H S H).flip R
  let I := ContinuousLinearMap.id ℝ H
  have hId : T F = I := ContinuousLinearMap.ext hr
  have hclose : IsOpen {G : S →L[ℝ] H | ‖I - T G‖ < (1 / 2 : ℝ)} :=
    isOpen_lt (continuous_const.sub T.continuous).norm continuous_const
  have hclose₀ : ‖I - T F‖ < (1 / 2 : ℝ) := by rw [hId, sub_self, norm_zero]; norm_num
  have honto : IsOpen {G : S →L[ℝ] H | Function.Surjective (T G)} :=
    isOpen_surjective_finite_target.preimage T.continuous
  have honto₀ : Function.Surjective (T F) := by rw [hId]; exact fun y => ⟨y, rfl⟩
  refine ⟨2 * ‖R‖ + 1, by linarith [norm_nonneg R], ?_⟩
  filter_upwards [hclose.mem_nhds hclose₀, honto.mem_nhds honto₀] with G hsmall hsur
  change ‖I - T G‖ < (1 / 2 : ℝ) at hsmall
  change Function.Surjective (T G) at hsur
  intro y
  obtain ⟨v, hv⟩ := hsur y
  have herr : ‖v - T G v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
    ((I - T G).le_opNorm v).trans (mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg v))
  have hvnorm : ‖v‖ ≤ 2 * ‖y‖ := by
    rw [← hv]
    linarith [norm_sub_norm_le v (T G v)]
  refine ⟨R v, hv, ?_⟩
  calc
    ‖R v‖ ≤ ‖R‖ * ‖v‖ := R.le_opNorm v
    _ ≤ ‖R‖ * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hvnorm (norm_nonneg R)
    _ ≤ (2 * ‖R‖ + 1) * ‖y‖ := by nlinarith [norm_nonneg y]

variable {P K : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]

/-- Compact induction combines local preimage bounds by taking their maximum
and intersects their parameter neighborhoods. An empty mark set needs no choice. -/
theorem exists_uniform_preimage_bound_of_compact_marks
    (F : P × K → S →L[ℝ] H) (p₀ : P) (hF : ∀ k, ContinuousAt F (p₀, k))
    (h₀ : ∀ k, Function.Surjective (F (p₀, k))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (y : H), ∃ w : S,
      F (p, k) w = y ∧ ‖w‖ ≤ L * ‖y‖ := by
  let good (L : ℝ) (z : P × K) := ∀ y : H, ∃ w : S, F z w = y ∧ ‖w‖ ≤ L * ‖y‖
  let works (s : Set K) := ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k ∈ s, good L (p, k)
  have enlarge {z : P × K} {a b : ℝ} (hab : a ≤ b) (h : good a z) : good b z := by
    intro y
    obtain ⟨w, hw, hn⟩ := h y
    exact ⟨w, hw, hn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg y))⟩
  have hall : works (univ : Set K) := by
    refine isCompact_univ.induction_on (p := works) ?_ ?_ ?_ ?_
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hk => False.elim hk⟩
    · intro s t hst ht
      obtain ⟨L, hL, h⟩ := ht
      exact ⟨L, hL, h.mono fun p hp k hk => hp k (hst hk)⟩
    · intro s t hs ht
      obtain ⟨a, ha, he⟩ := hs
      obtain ⟨b, _, hf⟩ := ht
      refine ⟨max a b, ha.trans_le (le_max_left a b), ?_⟩
      filter_upwards [he, hf] with p hp hq
      intro k hk
      rcases hk with hks | hkt
      · exact enlarge (le_max_left _ _) (hp k hks)
      · exact enlarge (le_max_right _ _) (hq k hkt)
    · intro k _
      obtain ⟨L, hL, h⟩ := exists_bounded_preimages_near_surjection (F (p₀, k)) (h₀ k)
      have hm : {z : P × K | good L z} ∈ 𝓝 (p₀, k) := (hF k).tendsto h
      obtain ⟨u, hu, v, hV, huv⟩ := mem_nhds_prod_iff.mp hm
      refine ⟨v, mem_nhdsWithin_of_mem_nhds hV, L, hL, ?_⟩
      filter_upwards [hu] with p hp
      exact fun j hj => huv ⟨hp, hj⟩
  obtain ⟨L, hL, h⟩ := hall
  exact ⟨L, hL, h.mono fun p hp k => hp k (mem_univ k)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The *same* bound solves the residual equation on the true moving held
kernel at all nearby parameters and all marks. The stacked target uses the
ordinary product norm, for which the norm of `(0, y)` is exactly `‖y‖`. -/
theorem exists_uniform_held_kernel_preimage_bound
    (B : P × K → S →L[ℝ] H) (C : P × K → S →L[ℝ] E) (p₀ : P)
    (hB : ∀ k, ContinuousAt B (p₀, k)) (hC : ∀ k, ContinuousAt C (p₀, k))
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧ Function.Surjective
      ((C (p₀, k)).toLinearMap.domRestrict (B (p₀, k)).ker)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (y : E), ∃ w : S,
      B (p, k) w = 0 ∧ C (p, k) w = y ∧ ‖w‖ ≤ L * ‖y‖ := by
  let F (z : P × K) := (B z).prod (C z)
  have hcont (k : K) : ContinuousAt F (p₀, k) :=
    (ContinuousLinearMap.prodₗᵢ (E := S) (F := H) (G := E) ℝ).continuous.continuousAt.comp
      ((hB k).prodMk (hC k))
  have hbase (k : K) : Function.Surjective (F (p₀, k)) :=
    (surjective_prod_iff_held_kernel (B (p₀, k)).toLinearMap (C (p₀, k)).toLinearMap).mpr (h₀ k)
  obtain ⟨L, hL, h⟩ := exists_uniform_preimage_bound_of_compact_marks F p₀ hcont hbase
  refine ⟨L, hL, h.mono ?_⟩
  intro p hp k y
  obtain ⟨w, hw, hn⟩ := hp k (0, y)
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw, by simpa [Prod.norm_mk] using hn⟩

#print axioms exists_bounded_preimages_near_surjection
#print axioms exists_uniform_preimage_bound_of_compact_marks
#print axioms exists_uniform_held_kernel_preimage_bound

end CriticalEmbedding.Stress
