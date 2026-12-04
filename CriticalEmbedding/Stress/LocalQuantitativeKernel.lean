import CriticalEmbedding.Stress.LocalKernelSurjectivity
import CriticalEmbedding.Stress.QuantitativeKernelSurjectivity

/-! Quantitative solutions on the actual held kernel using individual bundle
coordinates. The inverse source coordinate and the forward residual coordinate
both contribute their actual operator norms. No global frame or orthogonal
projection transport is asserted. -/

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

section Coordinates

variable {V H E Sₘ Hₘ Eₘ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Sₘ] [NormedSpace ℝ Sₘ]
  [AddCommGroup Hₘ] [Module ℝ Hₘ]
  [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]

/-- Transport a bounded solution through the same source coordinates for the
held and residual equations. Only injectivity of the held target coordinate is
used. The exact norm loss is `‖s.symm‖ * L * ‖t‖`. -/
theorem held_kernel_preimage_bound_in_coordinates
    (B : V →ₗ[ℝ] H) (C : V →ₗ[ℝ] E)
    (Bₘ : Sₘ →ₗ[ℝ] Hₘ) (Cₘ : Sₘ →ₗ[ℝ] Eₘ)
    (s : V ≃L[ℝ] Sₘ) (h : H ≃ₗ[ℝ] Hₘ) (t : E ≃L[ℝ] Eₘ)
    (hB : ∀ w, Bₘ (s w) = h (B w)) (hC : ∀ w, Cₘ (s w) = t (C w))
    (L : ℝ) (hL : 0 ≤ L)
    (hsolve : ∀ y : Eₘ, ∃ w : Sₘ,
      Bₘ w = 0 ∧ Cₘ w = y ∧ ‖w‖ ≤ L * ‖y‖) :
    ∀ y : E, ∃ w : V, B w = 0 ∧ C w = y ∧
      ‖w‖ ≤ (‖s.symm.toContinuousLinearMap‖ * L * ‖t.toContinuousLinearMap‖) * ‖y‖ := by
  intro y
  obtain ⟨v, hvB, hvC, hv⟩ := hsolve (t y)
  refine ⟨s.symm v, ?_, ?_, ?_⟩
  · apply h.injective
    rw [map_zero, ← hB, s.apply_symm_apply, hvB]
  · apply t.injective
    rw [← hC, s.apply_symm_apply, hvC]
  · calc
      ‖s.symm v‖ ≤ ‖s.symm.toContinuousLinearMap‖ * ‖v‖ :=
        s.symm.toContinuousLinearMap.le_opNorm v
      _ ≤ ‖s.symm.toContinuousLinearMap‖ * (L * ‖t y‖) :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ ‖s.symm.toContinuousLinearMap‖ * (L *
          (‖t.toContinuousLinearMap‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (t.toContinuousLinearMap.le_opNorm y) hL)
          (norm_nonneg _)
      _ = _ := by ring

end Coordinates

section LocalModels

variable {P K : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  {V H E : P × K → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, NormedSpace ℝ (V z)]
  [∀ z, AddCommGroup (H z)] [∀ z, Module ℝ (H z)]
  [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {Sₘ Hₘ Eₘ : K → Type*}
  [∀ k, NormedAddCommGroup (Sₘ k)] [∀ k, NormedSpace ℝ (Sₘ k)]
  [∀ k, NormedAddCommGroup (Hₘ k)] [∀ k, NormedSpace ℝ (Hₘ k)]
  [∀ k, FiniteDimensional ℝ (Hₘ k)]
  [∀ k, NormedAddCommGroup (Eₘ k)] [∀ k, NormedSpace ℝ (Eₘ k)]
  [∀ k, FiniteDimensional ℝ (Eₘ k)]

/-- A single positive bound for solutions in all actual fibers near the base
parameter. Model spaces may vary with the anchor. The hypotheses require local
bounds for the inverse source and forward residual coordinates, separately
from continuity of the actual coordinate representatives of the two maps.
Empty compact mark spaces and zero dimensional targets are permitted. -/
theorem exists_uniform_held_kernel_bound_of_local_coordinates
    (B : (z : P × K) → V z →ₗ[ℝ] H z) (C : (z : P × K) → V z →ₗ[ℝ] E z)
    (Bₘ : (k : K) → P × K → Sₘ k →L[ℝ] Hₘ k)
    (Cₘ : (k : K) → P × K → Sₘ k →L[ℝ] Eₘ k)
    (p₀ : P) (hBₘ : ∀ k, ContinuousAt (Bₘ k) (p₀, k))
    (hCₘ : ∀ k, ContinuousAt (Cₘ k) (p₀, k))
    (hcharts : ∀ k, ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧
      ∀ᶠ z in 𝓝 (p₀, k),
        ∃ (s : V z ≃L[ℝ] Sₘ k) (h : H z ≃ₗ[ℝ] Hₘ k) (t : E z ≃L[ℝ] Eₘ k),
          (∀ w, Bₘ k z (s w) = h (B z w)) ∧
          (∀ w, Cₘ k z (s w) = t (C z w)) ∧
          ‖s.symm.toContinuousLinearMap‖ ≤ a ∧ ‖t.toContinuousLinearMap‖ ≤ b)
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧
      Function.Surjective ((C (p₀, k)).domRestrict (B (p₀, k)).ker)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (y : E (p, k)), ∃ w : V (p, k),
      B (p, k) w = 0 ∧ C (p, k) w = y ∧ ‖w‖ ≤ L * ‖y‖ := by
  let good (L : ℝ) (z : P × K) := ∀ y : E z, ∃ w : V z,
    B z w = 0 ∧ C z w = y ∧ ‖w‖ ≤ L * ‖y‖
  have enlarge {z : P × K} {a b : ℝ} (hab : a ≤ b) (h : good a z) : good b z := by
    intro y
    obtain ⟨w, hB, hC, hn⟩ := h y
    exact ⟨w, hB, hC, hn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg y))⟩
  have hlocal (k : K) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 (p₀, k), good L z := by
    obtain ⟨a, ha, b, hb, hcoord⟩ := hcharts k
    obtain ⟨s₀, h₀', t₀, hB₀, hC₀, _, _⟩ := hcoord.self_of_nhds
    let F (z : P × K) := (Bₘ k z).prod (Cₘ k z)
    have hbase : Function.Surjective (F (p₀, k)) := by
      apply (surjective_prod_iff_held_kernel
        (Bₘ k (p₀, k)).toLinearMap (Cₘ k (p₀, k)).toLinearMap).mpr
      exact (held_kernel_surjective_iff_in_coordinates (B (p₀, k)) (C (p₀, k))
        (Bₘ k (p₀, k)).toLinearMap (Cₘ k (p₀, k)).toLinearMap
        s₀.toLinearEquiv h₀' t₀.toLinearEquiv hB₀ hC₀).mp (h₀ k)
    have hcont : ContinuousAt F (p₀, k) :=
      (ContinuousLinearMap.prodₗᵢ (E := Sₘ k) (F := Hₘ k) (G := Eₘ k) ℝ).continuous.continuousAt.comp
        ((hBₘ k).prodMk (hCₘ k))
    obtain ⟨L, hL, hnear⟩ := exists_bounded_preimages_near_surjection (F (p₀, k)) hbase
    refine ⟨a * L * b, mul_pos (mul_pos ha hL) hb, ?_⟩
    filter_upwards [hcoord, hcont.tendsto hnear] with z hz hsolve
    obtain ⟨s, h, t, hB, hC, hs, ht⟩ := hz
    have hsolve₀ : ∀ y : Eₘ k, ∃ w : Sₘ k,
        Bₘ k z w = 0 ∧ Cₘ k z w = y ∧ ‖w‖ ≤ L * ‖y‖ := by
      intro y
      obtain ⟨w, hw, hn⟩ := hsolve (0, y)
      exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw,
        by simpa [Prod.norm_mk] using hn⟩
    have hactual := held_kernel_preimage_bound_in_coordinates (B z) (C z)
      (Bₘ k z).toLinearMap (Cₘ k z).toLinearMap s h t hB hC L hL.le hsolve₀
    apply enlarge _ hactual
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right hs hL.le) ht (norm_nonneg _)
      (mul_nonneg ha.le hL.le)
  let works (s : Set K) := ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k ∈ s, good L (p, k)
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
      obtain ⟨L, hL, h⟩ := hlocal k
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp h
      refine ⟨v, mem_nhdsWithin_of_mem_nhds hv, L, hL, ?_⟩
      filter_upwards [hu] with p hp
      exact fun j hj => huv ⟨hp, hj⟩
  obtain ⟨L, hL, h⟩ := hall
  exact ⟨L, hL, h.mono fun p hp k => hp k (mem_univ k)⟩

end LocalModels

#print axioms held_kernel_preimage_bound_in_coordinates
#print axioms exists_uniform_held_kernel_bound_of_local_coordinates

end CriticalEmbedding.Stress
