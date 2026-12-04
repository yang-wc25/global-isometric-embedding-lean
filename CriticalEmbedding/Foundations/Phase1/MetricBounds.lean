import GlobalEmbedding.Paper.MatrixCompactPositiveOperatorBound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.VectorBundle.Riemannian

/-! # Uniform bounds for a positive metric in the original chart norm

The constants depend on the field and compact parameter set. Positive definiteness
is only needed on that set. The upper estimate uses the operator norm of the
given bilinear form. The lower estimate uses the compact positive-operator
bound in a Euclidean model and carries the estimate back through its inverse.
-/

noncomputable section

open Set
open scoped InnerProductSpace BigOperators

namespace CriticalEmbedding.Phase1

variable {Q V : Type*} [TopologicalSpace Q] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Set Q}

private theorem compactHilbertMetric_lower {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (hK : IsCompact K)
    (H : Q → U →L[ℝ] U →L[ℝ] ℝ) (hc : ContinuousOn H K)
    (hp : ∀ x ∈ K, ∀ u : U, u ≠ 0 → 0 < H x u u) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ u : U, c * ‖u‖ ^ 2 ≤ H x u u := by
  letI : CompleteSpace U := FiniteDimensional.complete ℝ U
  let A : Q → U →L[ℝ] U := fun x => InnerProductSpace.continuousLinearMapOfBilin (H x)
  have hA : ContinuousOn A K := continuousOn_const.clm_comp hc
  have ha (x : Q) (u : U) : ⟪A x u, u⟫_ℝ = H x u u :=
    InnerProductSpace.continuousLinearMapOfBilin_apply (H x) u u
  simpa only [ha] using GlobalEmbedding.Paper.compact_positive_operator_lower_bound hK A hA
    (fun x hx u hu => (ha x u).symm ▸ hp x hx u hu)

/-- A continuous field of positive definite forms has a single pair of positive
quadratic bounds in the chosen finite-dimensional norm on any compact set.
The compact set can be empty and the vector space can be zero-dimensional. -/
theorem compactMetric_quadratic_bounds [FiniteDimensional ℝ V] (hK : IsCompact K)
    (H : Q → V →L[ℝ] V →L[ℝ] ℝ) (hc : ContinuousOn H K)
    (hp : ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < H x v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ K, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ H x v v ∧ H x v v ≤ C * ‖v‖ ^ 2 := by
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] U := toEuclidean
  let j := e.symm.toContinuousLinearMap
  let H' : Q → U →L[ℝ] U →L[ℝ] ℝ := fun x =>
    (ContinuousLinearMap.precomp ℝ j).comp ((H x).comp j)
  have hc' : ContinuousOn H' K :=
    continuousOn_const.clm_comp (hc.clm_comp continuousOn_const)
  have hp' (x : Q) (hx : x ∈ K) (u : U) (hu : u ≠ 0) : 0 < H' x u u := by
    apply hp x hx (e.symm u)
    exact fun h => hu (e.symm.injective (h.trans (map_zero e.symm).symm))
  obtain ⟨δ, hδ, hδv⟩ := compactHilbertMetric_lower hK H' hc' hp'
  have hbnd : ContinuousOn (fun x => ‖H x‖) K :=
    (continuous_norm (E := V →L[ℝ] V →L[ℝ] ℝ)).comp_continuousOn hc
  obtain ⟨b, hb⟩ := hK.bddAbove_image hbnd
  let L := ‖j‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨δ / L ^ 2, max b 1, div_pos hδ (sq_pos_of_pos hL),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx v
  have hn : ‖v‖ ≤ L * ‖e v‖ := calc
    ‖v‖ = ‖j (e v)‖ := congrArg norm (e.symm_apply_apply v).symm
    _ ≤ ‖j‖ * ‖e v‖ := j.le_opNorm _
    _ ≤ L * ‖e v‖ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
  have hn₂ : ‖v‖ ^ 2 ≤ L ^ 2 * ‖e v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _
  constructor
  · have hm := hδv x hx (e v)
    change δ * ‖e v‖ ^ 2 ≤ H x (e.symm (e v)) (e.symm (e v)) at hm
    rw [e.symm_apply_apply] at hm
    calc
      _ ≤ δ / L ^ 2 * (L ^ 2 * ‖e v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hn₂ (div_nonneg hδ.le (sq_nonneg _))
      _ = δ * ‖e v‖ ^ 2 := by field_simp [hL.ne']
      _ ≤ H x v v := hm
  · have hnorm : ‖H x‖ ≤ max b 1 := (hb ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    calc
      H x v v ≤ ‖H x v v‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (H x v v)
      _ ≤ ‖H x‖ * ‖v‖ * ‖v‖ := (H x).le_opNorm₂ v v
      _ ≤ max b 1 * ‖v‖ ^ 2 := by rw [sq, ← mul_assoc]; gcongr

section Bundle

open Bundle

/-- On a compact set inside one bundle chart, the given fiber metric on all
actual fiber vectors is uniformly comparable to the model norm of their
chart coordinates. The constants are allowed to depend on the chart. -/
theorem compactRiemannianMetric_chart_bounds [FiniteDimensional ℝ V]
    {E : Q → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    (g : ContinuousRiemannianMetric V E) (i : Q) (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt V E i).baseSet) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, ∀ hx : x ∈ K, ∀ v : E x,
      c * ‖(trivializationAt V E i).continuousLinearEquivAt ℝ x (hchart hx) v‖ ^ 2 ≤ g.inner x v v ∧
      g.inner x v v ≤ C * ‖(trivializationAt V E i).continuousLinearEquivAt ℝ x (hchart hx) v‖ ^ 2 := by
  let H : Q → V →L[ℝ] V →L[ℝ] ℝ := fun x =>
    ContinuousLinearMap.inCoordinates V E (V →L[ℝ] ℝ) (fun y => E y →L[ℝ] ℝ)
      i x i x (g.inner x)
  let t := trivializationAt (V →L[ℝ] V →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) i
  have hc : ContinuousOn H K := by
    apply (t.continuousOn.comp g.continuous.continuousOn ?_).snd
    intro x hx
    exact t.mem_source.mpr ⟨hchart hx, hchart hx, Set.mem_univ x⟩
  have heval (x : Q) (hx : x ∈ K) (u : V) :
      H x u u = g.inner x (((trivializationAt V E i).continuousLinearEquivAt ℝ x (hchart hx)).symm u)
        (((trivializationAt V E i).continuousLinearEquivAt ℝ x (hchart hx)).symm u) := by
    simpa using (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : Q => ℝ)
      (ϕ := g.inner x) (v := u) (w := u) (hchart hx) (hchart hx) (Set.mem_univ x))
  have hp (x : Q) (hx : x ∈ K) (u : V) (hu : u ≠ 0) : 0 < H x u u := by
    rw [heval x hx u]
    exact g.pos x _ (((trivializationAt V E i).continuousLinearEquivAt ℝ x (hchart hx)).symm.map_ne_zero_iff.mpr hu)
  obtain ⟨c, C, hc₀, hC₀, hb⟩ := compactMetric_quadratic_bounds hK H hc hp
  refine ⟨c, C, hc₀, hC₀, ?_⟩
  intro x hx v
  let e := (trivializationAt V E i).continuousLinearEquivAt ℝ x (hchart hx)
  have h : H x (e v) (e v) = g.inner x v v := (heval x hx (e v)).trans (by
    change g.inner x (e.symm (e v)) (e.symm (e v)) = _
    rw [e.symm_apply_apply])
  simpa only [h] using hb x hx (e v)

private theorem compactMetricBundle_domination [R1Space Q] [FiniteDimensional ℝ V]
    {E : Q → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    (g h : ContinuousRiemannianMetric V E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : E x, g.inner x v v ≤ C * h.inner x v v := by
  classical
  let U := fun i : Q => (trivializationAt V E i).baseSet
  have hU (i : Q) : IsOpen (U i) := (trivializationAt V E i).open_baseSet
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (fun x _ => Set.mem_iUnion.mpr ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩)
  obtain ⟨L, hLc, hLU, hcover⟩ := hK.finite_compact_cover t U (fun i _ => hU i) ht
  have hloc (i : Q) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ L i, ∀ v : E x,
      g.inner x v v ≤ C * h.inner x v v := by
    obtain ⟨_, G, _, hG, hbG⟩ := compactRiemannianMetric_chart_bounds g i (hLc i) (hLU i)
    obtain ⟨c, _, hc, _, hbc⟩ := compactRiemannianMetric_chart_bounds h i (hLc i) (hLU i)
    refine ⟨G / c, div_pos hG hc, ?_⟩
    intro x hx v
    let n := ‖(trivializationAt V E i).continuousLinearEquivAt ℝ x (hLU i hx) v‖ ^ 2
    calc
      _ ≤ G * n := (hbG x hx v).2
      _ = G / c * (c * n) := by field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbc x hx v).1 (div_nonneg hG.le hc.le)
  choose C hC hbound using hloc
  have hs : 0 ≤ ∑ i ∈ t, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨1 + ∑ i ∈ t, C i, by linarith, ?_⟩
  intro x hx v
  rw [hcover] at hx
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
  have hiC : C i ≤ ∑ j ∈ t, C j := Finset.single_le_sum (fun j _ => (hC j).le) hi
  have hv : 0 ≤ h.inner x v v := by
    by_cases hz : v = 0
    · simp [hz]
    · exact (h.pos x v hz).le
  exact (hbound i x hx v).trans (mul_le_mul_of_nonneg_right (by linarith) hv)

/-- Uniform comparison of two actual metrics on a compact set in a bundle
over an R₁ base. No common trivialization of the compact set is required. -/
theorem compactRiemannianMetric_comparison [R1Space Q] [FiniteDimensional ℝ V]
    {E : Q → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    (g h : ContinuousRiemannianMetric V E) (hK : IsCompact K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ K, ∀ v : E x,
      c * h.inner x v v ≤ g.inner x v v ∧ g.inner x v v ≤ C * h.inner x v v := by
  obtain ⟨a, ha, hlow⟩ := compactMetricBundle_domination h g hK
  obtain ⟨b, hb, hupp⟩ := compactMetricBundle_domination g h hK
  refine ⟨a⁻¹, b, inv_pos.mpr ha, hb, ?_⟩
  intro x hx v
  exact ⟨by
    calc
      _ ≤ a⁻¹ * (a * g.inner x v v) := mul_le_mul_of_nonneg_left (hlow x hx v) (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp [ha.ne'], hupp x hx v⟩

end Bundle

end CriticalEmbedding.Phase1
