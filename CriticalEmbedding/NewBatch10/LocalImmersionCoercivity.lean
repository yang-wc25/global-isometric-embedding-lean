module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Local lower bound for a chord paired with its endpoint derivative -/

public section

namespace CriticalEmbedding.NewBatch10

open scoped NNReal Topology

/-- Near a point where the derivative is injective, the chord paired with the
derivative at its second endpoint controls the squared distance in the source. -/
theorem exists_local_chord_tangent_coercivity {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 1 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U,
      c * ‖x - y‖ ^ 2 ≤ inner ℝ (f x - f y) ((fderiv ℝ f y) (x - y)) := by
  let A := fderiv ℝ f a
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj
  obtain ⟨m, hm, hA⟩ :=
    (antilipschitzWith_iff_exists_mul_le_norm (f := A.toLinearMap)).mp ⟨K, hK⟩
  let δ : ℝ := m / 4
  have hδ : 0 < δ := div_pos hm (by norm_num)
  have hmδ : m = 4 * δ := by dsimp [δ]; ring
  let r : ℝ≥0 := ⟨δ, hδ.le⟩
  have hr : 0 < r := hδ
  obtain ⟨U, hU, happrox⟩ := (hf.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c := r) (Or.inr hr)
  let V := (fderiv ℝ f) ⁻¹' Metric.ball A δ
  have hV : V ∈ 𝓝 a :=
    (hf.continuousAt_fderiv one_ne_zero).preimage_mem_nhds (Metric.ball_mem_nhds A hδ)
  refine ⟨3 * δ ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hδ), U ∩ V,
    Filter.inter_mem hU hV, ?_⟩
  intro x hx y hy
  let h := x - y
  let q := f x - f y
  let t := (fderiv ℝ f y) h
  have hchord : ‖q - A h‖ ≤ δ * ‖h‖ := happrox x hx.1 y hy.1
  have hop : ‖fderiv ℝ f y - A‖ ≤ δ := by
    have hball : fderiv ℝ f y ∈ Metric.ball A δ := hy.2
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hball).le
  have htangent : ‖t - A h‖ ≤ δ * ‖h‖ := calc
    ‖t - A h‖ = ‖(fderiv ℝ f y - A) h‖ := rfl
    _ ≤ ‖fderiv ℝ f y - A‖ * ‖h‖ := (fderiv ℝ f y - A).le_opNorm h
    _ ≤ _ := mul_le_mul_of_nonneg_right hop (norm_nonneg h)
  have herr : ‖t - q‖ ≤ 2 * δ * ‖h‖ := calc
    ‖t - q‖ ≤ ‖t - A h‖ + ‖A h - q‖ := by
      simpa only [dist_eq_norm] using dist_triangle t (A h) q
    _ = ‖t - A h‖ + ‖q - A h‖ := by rw [norm_sub_rev (A h) q]
    _ ≤ δ * ‖h‖ + δ * ‖h‖ := add_le_add htangent hchord
    _ = _ := by ring
  have hreverse : ‖A h‖ - ‖t‖ ≤ ‖t - A h‖ := by
    rw [norm_sub_rev t (A h)]
    exact norm_sub_norm_le (A h) t
  have hlow : 3 * δ * ‖h‖ ≤ ‖t‖ := calc
    3 * δ * ‖h‖ = m * ‖h‖ - δ * ‖h‖ := by rw [hmδ]; ring
    _ ≤ ‖A h‖ - ‖t - A h‖ := sub_le_sub (hA h) htangent
    _ ≤ ‖t‖ := by linarith only [hreverse]
  have hgap : δ * ‖h‖ ≤ ‖t‖ - 2 * δ * ‖h‖ := by linarith only [hlow]
  have hinner := (real_inner_le_norm (t - q) t).trans
    (mul_le_mul_of_nonneg_right herr (norm_nonneg t))
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner
  change 3 * δ ^ 2 * ‖h‖ ^ 2 ≤ inner ℝ q t
  calc
    3 * δ ^ 2 * ‖h‖ ^ 2 = (3 * δ * ‖h‖) * (δ * ‖h‖) := by ring
    _ ≤ ‖t‖ * (‖t‖ - 2 * δ * ‖h‖) :=
      mul_le_mul hlow hgap (mul_nonneg hδ.le (norm_nonneg h)) (norm_nonneg t)
    _ ≤ inner ℝ q t := by nlinarith only [hinner]

end CriticalEmbedding.NewBatch10

#print axioms CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity

namespace CriticalEmbedding.NewBatch10

open Manifold
open scoped Topology

/-- A map from a compact boundaryless manifold has finitely many zeros if its
derivative is injective at every zero. -/
theorem finite_zeroSet_of_injective_mvfderiv
    {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : M → Y) (hf : ContMDiff I 𝓘(ℝ, Y) 1 f)
    (hinj : ∀ x, f x = 0 → Function.Injective (mvfderiv I f x)) :
    {x : M | f x = 0}.Finite := by
  classical
  have hcompact : IsCompact {x : M | f x = 0} :=
    (isClosed_eq hf.continuous continuous_const).isCompact
  apply hcompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  change f x = 0 at hx
  let e := extChartAt I x
  let g : E → Y := f ∘ e.symm
  have hlocal : ContDiffWithinAt ℝ 1 g (Set.range I) (e x) :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (hf x))
  have hg : ContDiffAt ℝ 1 g (e x) := by
    simpa only [I.range_eq_univ, contDiffWithinAt_univ] using hlocal
  have hD : mvfderiv I f x = fderiv ℝ g (e x) := by
    rw [(hf.mdifferentiableAt (x := x) (by simp)).mvfderiv]
    change fderivWithin ℝ g (Set.range I) (e x) = fderiv ℝ g (e x)
    rw [I.range_eq_univ, fderivWithin_univ]
  have hg_inj : Function.Injective (fderiv ℝ g (e x)) := hD ▸ hinj x hx
  obtain ⟨c, hc, V, hV, hbound⟩ := exists_local_chord_tangent_coercivity hg hg_inj
  have hxsrc : x ∈ e.source := mem_extChartAt_source x
  have hN : e.source ∩ e ⁻¹' V ∈ 𝓝 x := Filter.inter_mem
    (extChartAt_source_mem_nhds (I := I) x)
    ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds hV)
  obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.mp hN
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hy⟩
    change f y = 0 at hy
    have hyN := hUN hyU
    have hyg : g (e y) = 0 := (congrArg f (e.left_inv hyN.1)).trans hy
    have hxg : g (e x) = 0 := (congrArg f (e.left_inv hxsrc)).trans hx
    have hle := hbound (e y) hyN.2 (e x) (mem_of_mem_nhds hV)
    rw [hyg, hxg, sub_self, inner_zero_left] at hle
    have heq : e y = e x := by
      by_contra hne
      exact (not_lt_of_ge hle) (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
    exact Set.mem_singleton_iff.mpr (e.injOn hyN.1 hxsrc heq)
  · intro hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hxU, hx⟩

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

open Manifold
open scoped ContDiff NNReal Topology

/-- On one square around the diagonal, strict differentiability controls the
chord between points with the same first coordinate by the partial derivative. -/
private theorem exists_fiber_isolation_nhds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E × E → F) (a : E) (hg : ContDiffAt ℝ 1 g (a, a))
    (hinj : Function.Injective (fderiv ℝ (fun z : E ↦ g (a, z)) a)) :
    ∃ V ∈ 𝓝 a, ∀ x ∈ V, ∀ y ∈ V, g (x, y) = g (x, x) → y = x := by
  let A := fderiv ℝ g (a, a)
  let B := A.comp (ContinuousLinearMap.inr ℝ E E)
  have hs : HasFDerivAt (fun z : E ↦ g (a, z)) B a :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a a)
  have hBi : Function.Injective B := hs.fderiv ▸ hinj
  obtain ⟨C, _, hC⟩ := B.toLinearMap.injective_iff_antilipschitz.mp hBi
  obtain ⟨m, hm, hB⟩ :=
    (antilipschitzWith_iff_exists_mul_le_norm (f := B.toLinearMap)).mp ⟨C, hC⟩
  let r : ℝ≥0 := ⟨m / 2, (half_pos hm).le⟩
  have hr : 0 < r := half_pos hm
  obtain ⟨N, hN, happrox⟩ := (hg.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c := r) (Or.inr hr)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp hN
  refine ⟨P ∩ Q, Filter.inter_mem hP hQ, ?_⟩
  intro x hx y hy heq
  have hest : ‖g (x, y) - g (x, x) - A ((x, y) - (x, x))‖ ≤
      (m / 2) * ‖(x, y) - (x, x)‖ :=
    happrox (x, y) (hPQ ⟨hx.1, hy.2⟩) (x, x) (hPQ ⟨hx.1, hx.2⟩)
  have hdiff : (x, y) - (x, x) = ((0 : E), y - x) := Prod.ext (sub_self x) rfl
  rw [heq, sub_self, zero_sub, norm_neg, hdiff, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg (y - x))] at hest
  have hsmall : ‖B (y - x)‖ ≤ (m / 2) * ‖y - x‖ := hest
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge ((hB (y - x)).trans hsmall))
    (mul_lt_mul_of_pos_right (half_lt_self hm) hpos)

/-- A jointly smooth family whose material derivative is injective at each
diagonal point separates its diagonal value from the other values in the same
fiber on a symmetric open neighborhood of the diagonal. -/
theorem exists_open_diagonal_fiber_isolation
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G : M × M → F) (hG : ContMDiff (I.prod I) 𝓘(ℝ, F) ∞ G)
    (hinj : ∀ x : M, Function.Injective (mvfderiv I (fun y : M ↦ G (x, y)) x)) :
    ∃ U : Set (M × M), IsOpen U ∧ Set.diagonal M ⊆ U ∧
      (∀ x y : M, (x, y) ∈ U ↔ (y, x) ∈ U) ∧
      ∀ x y : M, (x, y) ∈ U → G (x, y) = G (x, x) → y = x := by
  classical
  have hpatch (c : M) : ∃ W : Set M, IsOpen W ∧ c ∈ W ∧
      ∀ x ∈ W, ∀ y ∈ W, G (x, y) = G (x, x) → y = x := by
    let e := extChartAt I c
    let a := e c
    let g (p : E × E) : F := G (e.symm p.1, e.symm p.2)
    have hGc : ContMDiffAt (I.prod I) 𝓘(ℝ, F) 1 G (c, c) := (hG (c, c)).of_le (by simp)
    have hmod := contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp hGc)
    simp only [(I.prod I).range_eq_univ, contDiffWithinAt_univ, extChartAt_prod] at hmod
    have hg : ContDiffAt ℝ 1 g (a, a) := hmod
    let s (y : M) := G (c, y)
    have hs : ContMDiff I 𝓘(ℝ, F) ∞ s :=
      hG.comp (show ContMDiff I (I.prod I) ∞ (fun y : M ↦ (c, y)) from
        contMDiff_const.prodMk contMDiff_id)
    have hcsrc : c ∈ e.source := mem_extChartAt_source c
    have hslice : (fun z : E ↦ g (a, z)) = s ∘ e.symm := by
      funext z
      change G (e.symm (e c), e.symm z) = G (c, e.symm z)
      rw [e.left_inv hcsrc]
    have hD : mvfderiv I s c = fderiv ℝ (s ∘ e.symm) a := by
      rw [(hs.mdifferentiableAt (x := c) (by simp)).mvfderiv]
      change fderivWithin ℝ (s ∘ e.symm) (Set.range I) a = fderiv ℝ (s ∘ e.symm) a
      rw [I.range_eq_univ, fderivWithin_univ]
    have hi : Function.Injective (fderiv ℝ (fun z : E ↦ g (a, z)) a) := by
      rw [hslice, ← hD]
      exact hinj c
    obtain ⟨V, hV, hiso⟩ := exists_fiber_isolation_nhds g a hg hi
    have hN : e.source ∩ e ⁻¹' V ∈ 𝓝 c := Filter.inter_mem
      (extChartAt_source_mem_nhds (I := I) c)
      ((continuousAt_extChartAt (I := I) c).preimage_mem_nhds hV)
    obtain ⟨W, hWN, hW, hc⟩ := mem_nhds_iff.mp hN
    refine ⟨W, hW, hc, ?_⟩
    intro x hx y hy heq
    have hxN := hWN hx
    have hyN := hWN hy
    apply e.injOn hyN.1 hxN.1
    apply hiso (e x) hxN.2 (e y) hyN.2
    change G (e.symm (e x), e.symm (e y)) = G (e.symm (e x), e.symm (e x))
    simpa only [e.left_inv hxN.1, e.left_inv hyN.1] using heq
  choose W hW hmem hiso using hpatch
  refine ⟨⋃ c : M, W c ×ˢ W c, isOpen_iUnion (fun c ↦ (hW c).prod (hW c)), ?_, ?_, ?_⟩
  · apply Set.diagonal_subset_iff.mpr
    intro x
    exact Set.mem_iUnion.mpr ⟨x, hmem x, hmem x⟩
  · intro x y
    constructor <;> intro h <;> obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h <;>
      exact Set.mem_iUnion.mpr ⟨c, hc.2, hc.1⟩
  · intro x y h heq
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
    exact hiso c x hc.1 y hc.2 heq

end CriticalEmbedding.NewBatch10
