import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Extraction of a low-rank combination at maximal evaluation rank

For the real coefficient pencil in manuscript line 1948, evaluating at a fixed
coefficient in the kernel of a maximizing map gives a vector in the image of
that same maximizing map at every other parameter. The three-row result returns
a nonzero coefficient vector even when its associated form vanishes.
-/

open Filter Topology

namespace CriticalEmbedding.SignedPencils.P04

variable {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem rankAtZero_le_of_posLine (A H : D →L[ℝ] Y) (r : ℕ)
    (h : ∀ t : ℝ, 0 < t → Module.finrank ℝ (A + t • H).range ≤ r) :
    Module.finrank ℝ A.range ≤ r := by
  by_contra! h0
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := D) (F := Y) (r + 1)
  have hmem : A ∈ {f : D →L[ℝ] Y | ((r+1 : ℕ) : Cardinal) ≤ f.toLinearMap.rank} := by
    change ((r+1 : ℕ) : Cardinal) ≤ Module.rank ℝ A.range
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h0
  have ht : Tendsto (fun t : ℝ => A + t • H) (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous (fun t : ℝ => A + t • H) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  have he := ht.eventually (hopen.mem_nhds hmem)
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hpos, hg⟩ := (hpositive.and he).exists
  change ((r+1 : ℕ) : Cardinal) ≤ Module.rank ℝ (A + t • H).range at hg
  rw [← Module.finrank_eq_rank] at hg
  have hge : r+1 ≤ Module.finrank ℝ (A + t • H).range := by exact_mod_cast hg
  have hle := h t hpos
  omega

/-- Along a real pencil whose rank is maximized at A, the derivative sends
the kernel of A into the fixed range of A. -/
theorem image_of_kernel_at_maxRank (A H : D →L[ℝ] Y)
    (hr : ∀ t : ℝ, 0 < t →
      Module.finrank ℝ (A + t • H).range ≤ Module.finrank ℝ A.range)
    {b : D} (hb : A b = 0) : H b ∈ A.range := by
  let col : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight (H b)
  let F : D × ℝ →L[ℝ] Y := A.coprod col
  let G : D × ℝ →L[ℝ] Y := H.coprod 0
  have hle (t : ℝ) (ht : 0 < t) : (F + t • G).range ≤ (A + t • H).range := by
    rintro _ ⟨⟨x,s⟩, rfl⟩
    refine ⟨x + (s / t) • b, ?_⟩
    change (A+t • H) (x + (s/t) • b) = (F+t • G) (x,s)
    have hbt : (A+t • H) b = t • H b := by simp [hb]
    rw [map_add, map_smul, hbt, smul_smul, div_mul_cancel₀ _ ht.ne']
    simp [F, G, col, add_assoc, add_left_comm, add_comm]
  have hrF : Module.finrank ℝ F.range ≤ Module.finrank ℝ A.range :=
    rankAtZero_le_of_posLine F G _ fun t ht => (Submodule.finrank_mono (hle t ht)).trans (hr t ht)
  have hAF : A.range ≤ F.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x,0), by simp [F, col]⟩
  have heq : A.range = F.range := Submodule.eq_of_le_of_finrank_le hAF hrF
  rw [heq]
  exact ⟨(0,1), by simp [F, col]⟩

private theorem bounded_rank_attained {X : Type*} (f : X → ℕ) (x₁ : X) (r : ℕ)
    (h : ∀ x, f x ≤ r) : ∃ x₀, ∀ x, f x ≤ f x₀ := by
  induction r with
  | zero =>
    exact ⟨x₁, fun x => (h x).trans (Nat.zero_le _)⟩
  | succ r ih =>
    by_cases he : ∃ x, f x = r+1
    · obtain ⟨x₀,h0⟩ := he
      exact ⟨x₀, fun x => by simpa only [h0] using h x⟩
    · apply ih
      intro x
      have hh := h x
      have hn : f x ≠ r+1 := fun eq => he ⟨x,eq⟩
      omega

/-- For the pencil of coefficient evaluations, one nonzero coefficient
combination has range inside a single space of dimension at most r. At line
1948 take D = ℝ³, r = 2, and B x a the weighted sum of the three rows at x. -/
theorem exists_lowRank_combination {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] (D →L[ℝ] Y)) (r : ℕ) (hd : r < Module.finrank ℝ D)
    (h : ∀ x, Module.finrank ℝ (B x).range ≤ r) :
    ∃ c : D, c ≠ 0 ∧ ∃ x₀ : X, Module.finrank ℝ (B x₀).range ≤ r ∧
      ∀ x, B x c ∈ (B x₀).range := by
  obtain ⟨x₀, hmax⟩ := bounded_rank_attained (fun x => Module.finrank ℝ (B x).range) 0 r h
  have hk : 0 < Module.finrank ℝ (B x₀).ker := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (B x₀).toLinearMap
    have hle := h x₀
    change Module.finrank ℝ (B x₀).range + Module.finrank ℝ (B x₀).ker = _ at hsum
    omega
  have : Nontrivial (B x₀).ker := Module.nontrivial_of_finrank_pos hk
  obtain ⟨c,hc⟩ := exists_ne (0 : (B x₀).ker)
  refine ⟨c, fun hc₀ => hc (Subtype.ext hc₀), x₀, h x₀, ?_⟩
  intro x
  refine image_of_kernel_at_maxRank (B x₀) (B x) ?_ c.property
  intro t _
  have heq : B (x₀ + t • x) = B x₀ + t • B x := by rw [map_add, map_smul]
  rw [← heq]
  exact hmax _

noncomputable def combinationEvaluation {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Type*} [Fintype ι] (A : ι → X →ₗ[ℝ] Y) : X →ₗ[ℝ] ((ι → ℝ) →L[ℝ] Y) where
  toFun x := ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (A i x)
  map_add' x y := by
    ext c
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    ext c
    simp only [map_smul, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

@[simp] theorem combinationEvaluation_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Type*} [Fintype ι] (A : ι → X →ₗ[ℝ] Y) (x : X) (c : ι → ℝ) :
    combinationEvaluation A x c = ∑ i, c i • A i x := by
  simp [combinationEvaluation]

/-- The coefficient-combination conclusion used for the three alternating
rows in line 1948. Alternation imposes no extra requirement in this argument. -/
theorem exists_rank_le_two_combination {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : Fin 3 → X →ₗ[ℝ] Y)
    (h : ∀ x, Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => A i x)) ≤ 2) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ FiniteDimensional ℝ (∑ i, c i • A i).range ∧
      Module.finrank ℝ (∑ i, c i • A i).range ≤ 2 := by
  let B := combinationEvaluation A
  have hB (x : X) : Module.finrank ℝ (B x).range ≤ 2 := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i => A i x)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    apply le_trans (Submodule.finrank_mono (s := (B x).range)
      (t := Submodule.span ℝ (Set.range fun i => A i x)) ?_) (h x)
    rintro _ ⟨c, rfl⟩
    change B x c ∈ Submodule.span ℝ (Set.range fun i => A i x)
    rw [show B x c = ∑ i, c i • A i x from combinationEvaluation_apply A x c]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨c, hc, x₀, hbound, hall⟩ := exists_lowRank_combination B 2 (by simp) hB
  have him : (∑ i, c i • A i).range ≤ (B x₀).range := by
    rintro _ ⟨x,rfl⟩
    simpa [B, LinearMap.sum_apply] using hall x
  exact ⟨c, hc, FiniteDimensional.of_injective (Submodule.inclusion him)
    (Submodule.inclusion_injective him), (Submodule.finrank_mono him).trans hbound⟩

/-- If no evaluation gives three independent covectors, the three alternating
forms admit a nonzero coefficient vector with an alternating combination of
rank at most two. This includes evaluation rank zero and one. -/
theorem exists_lowRank_alternating_combination {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : Fin 3 → X →ₗ[ℝ] (X →L[ℝ] ℝ))
    (halt : ∀ i x, A i x x = 0)
    (hdep : ¬ ∃ x, LinearIndependent ℝ (fun i => A i x)) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧
      (∀ x : X, (∑ i, c i • A i) x x = 0) ∧
      FiniteDimensional ℝ (∑ i, c i • A i).range ∧
      Module.finrank ℝ (∑ i, c i • A i).range ≤ 2 := by
  have hspan (x : X) : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => A i x)) ≤ 2 := by
    by_contra! h
    apply hdep
    refine ⟨x, linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
    change 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => A i x))
    omega
  obtain ⟨c, hc, hf, hr⟩ := exists_rank_le_two_combination A hspan
  refine ⟨c, hc, ?_, hf, hr⟩
  intro x
  simp [LinearMap.sum_apply, halt]

#print axioms exists_lowRank_alternating_combination
#print axioms exists_rank_le_two_combination
#print axioms image_of_kernel_at_maxRank
#print axioms exists_lowRank_combination

end CriticalEmbedding.SignedPencils.P04
