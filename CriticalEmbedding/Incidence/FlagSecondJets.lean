import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Ring

/-!
# Quadratic variations for a fixed flag potential

The constant, linear and symmetric bilinear coefficients prescribe the complete
second jet at the chart center. The Hessian is the Fréchet derivative of the
first-derivative map in that chart (manuscript lines 388 and 636).
-/

open scoped Topology ContDiff Manifold

namespace CriticalEmbedding.Incidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic variation centered at `x` with the given Taylor coefficients. -/
noncomputable def flagQuadratic (x : E) (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (y : E) : ℝ :=
  a + L (y - x) + (2 : ℝ)⁻¹ • B (y - x) (y - x)

variable {x : E} {a : ℝ} {L : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}

theorem flagQuadratic_contDiff : ContDiff ℝ ∞ (flagQuadratic x a L B) := by
  unfold flagQuadratic
  fun_prop

@[simp] theorem flagQuadratic_center : flagQuadratic x a L B x = a := by
  simp [flagQuadratic]

/-- The derivative field of the same polynomial has affine coefficients. -/
theorem flagQuadratic_hasFDerivAt (hsym : ∀ u v, B u v = B v u) (y : E) :
    HasFDerivAt (flagQuadratic x a L B) (L + B (y - x)) y := by
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hlin := (L.hasFDerivAt.comp y hshift).const_add a
  have hquad := (B.hasFDerivAt_of_bilinear hshift hshift).const_smul (2 : ℝ)⁻¹
  apply (hlin.add hquad).congr_fderiv
  ext v
  change L v + (2 : ℝ)⁻¹ * (B (y - x) v + B v (y - x)) = L v + B (y - x) v
  rw [hsym v (y - x)]
  ring

/-- The derivative of the actual derivative field is the prescribed Hessian at every point. -/
theorem flagQuadratic_hasHessian (hsym : ∀ u v, B u v = B v u) (y : E) :
    HasFDerivAt (fderiv ℝ (flagQuadratic x a L B)) B y := by
  have hfield : fderiv ℝ (flagQuadratic x a L B) = fun z => L + B (z - x) :=
    funext fun z => (flagQuadratic_hasFDerivAt hsym z).fderiv
  rw [hfield]
  exact ((B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add L)

/-- Any function with this germ has the prescribed two-jet in the chosen chart. -/
theorem flagQuadratic_germ_twoJet {f : E → ℝ} (hsym : ∀ u v, B u v = B v u)
    (hgerm : f =ᶠ[𝓝 x] flagQuadratic x a L B) :
    f x = a ∧ fderiv ℝ f x = L ∧ fderiv ℝ (fderiv ℝ f) x = B := by
  rw [hgerm.eq_of_nhds, hgerm.fderiv_eq (𝕜 := ℝ), hgerm.fderiv.fderiv_eq (𝕜 := ℝ)]
  exact ⟨flagQuadratic_center, by simpa only [sub_self, map_zero, add_zero] using
      (flagQuadratic_hasFDerivAt (x := x) (a := a) (L := L) hsym x).fderiv,
    (flagQuadratic_hasHessian hsym x).fderiv⟩

/-- The same coefficient family works at every test point. Translating its
center changes just the constant and linear coefficients. -/
theorem flagQuadratic_recenter (hsym : ∀ u v, B u v = B v u) (o : E) :
    flagQuadratic o (flagQuadratic x a L B o) (L + B (o - x)) B = flagQuadratic x a L B := by
  funext y
  have hsplit : y - x = (y - o) + (o - x) := (sub_add_sub_cancel y o x).symm
  unfold flagQuadratic
  rw [hsplit]
  simp only [map_add, add_apply, smul_eq_mul]
  rw [hsym (y - o) (o - x)]
  ring

section Chart

variable [fdE : FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {c z : M}

/-- One chart and one bump are fixed for all the coefficients of this family. -/
noncomputable def chartFlagVariation (b : SmoothBumpFunction I c) (a : ℝ)
    (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (y : M) : ℝ :=
  b y • flagQuadratic (extChartAt I c c) a L B (extChartAt I c y)

theorem chartFlagVariation_contMDiff [T2Space M] [IsManifold I ∞ M]
    (b : SmoothBumpFunction I c) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartFlagVariation b a L B) := by
  apply b.contMDiff_smul
  exact flagQuadratic_contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt

theorem chartFlagVariation_tsupport (b : SmoothBumpFunction I c) :
    tsupport (chartFlagVariation b a L B) ⊆ tsupport (b : M → ℝ) :=
  tsupport_smul_subset_left _ _

/-- The pullback in this fixed chart equals the same polynomial near each
point where the cutoff is identically one in a neighborhood. -/
theorem chartFlagVariation_germ [I.Boundaryless] (b : SmoothBumpFunction I c)
    (hz : z ∈ (extChartAt I c).source) (hb : (b : M → ℝ) =ᶠ[𝓝 z] 1) :
    chartFlagVariation b a L B ∘ (extChartAt I c).symm =ᶠ[𝓝 (extChartAt I c z)]
      flagQuadratic (extChartAt I c c) a L B := by
  have hmap : Filter.Tendsto (extChartAt I c).symm (𝓝 (extChartAt I c z)) (𝓝 z) := by
    apply le_of_eq
    simpa only [I.range_eq_univ, nhdsWithin_univ] using map_extChartAt_symm_nhdsWithin_range' hz
  filter_upwards [hmap.eventually hb, extChartAt_target_mem_nhds' ((extChartAt I c).map_source hz)]
    with y hy hyT
  change b ((extChartAt I c).symm y) • _ = _
  change b ((extChartAt I c).symm y) = 1 at hy
  rw [hy, one_smul]
  exact congrArg _ ((extChartAt I c).right_inv hyT)

/-- For a fixed chart and fixed bump, one member of its polynomial family
realizes any prescribed second jet at a point of its unit plateau. -/
theorem chartFlagVariation_realizes_twoJet [I.Boundaryless] (b : SmoothBumpFunction I c)
    (hz : z ∈ (extChartAt I c).source) (hb : (b : M → ℝ) =ᶠ[𝓝 z] 1)
    (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u) :
    ∃ (a₀ : ℝ) (L₀ : E →L[ℝ] ℝ),
      let f := chartFlagVariation b a₀ L₀ B ∘ (extChartAt I c).symm
      let x := extChartAt I c z
      f x = a ∧ fderiv ℝ f x = L ∧ fderiv ℝ (fderiv ℝ f) x = B := by
  let o := extChartAt I c c
  let x := extChartAt I c z
  refine ⟨flagQuadratic x a L B o, L + B (o - x), ?_⟩
  apply flagQuadratic_germ_twoJet hsym
  apply (chartFlagVariation_germ b hz hb).trans
  exact Filter.Eventually.of_forall (congrFun (flagQuadratic_recenter hsym o))

/-- Rescaling all polynomial coefficients rescales the field inside the same
chart family. -/
theorem chartFlagVariation_smul (b : SmoothBumpFunction I c) (t : ℝ) :
    chartFlagVariation b (t * a) (t • L) (t • B) = t • chartFlagVariation b a L B := by
  funext y
  simp [chartFlagVariation, flagQuadratic, smul_eq_mul]
  ring

/-- A single fixed flag is a linear reading of scalar fields. If its expanded
coefficient at a free input `i` is nonzero, perturbing only that input realizes
all two-jets of this reading on the chart plateau. -/
theorem fixedFlagReading_realizes_twoJet [I.Boundaryless] (b : SmoothBumpFunction I c)
    (hz : z ∈ (extChartAt I c).source) (hb : (b : M → ℝ) =ᶠ[𝓝 z] 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (i : ι) (hi : w i ≠ 0)
    (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u) :
    ∃ (a₀ : ℝ) (L₀ : E →L[ℝ] ℝ) (B₀ : E →L[ℝ] E →L[ℝ] ℝ),
      let field := fun y : M => ∑ j, w j * (if j = i then chartFlagVariation b a₀ L₀ B₀ y else 0)
      let f := field ∘ (extChartAt I c).symm
      let x := extChartAt I c z
      f x = a ∧ fderiv ℝ f x = L ∧ fderiv ℝ (fderiv ℝ f) x = B := by
  obtain ⟨v, l, hj⟩ := chartFlagVariation_realizes_twoJet b hz hb a L B hsym
  refine ⟨(w i)⁻¹ * v, (w i)⁻¹ • l, (w i)⁻¹ • B, ?_⟩
  have heq : (fun y : M => ∑ j, w j * (if j = i then
      chartFlagVariation b ((w i)⁻¹ * v) ((w i)⁻¹ • l) ((w i)⁻¹ • B) y else 0)) =
      chartFlagVariation b v l B := by
    funext y
    simp [mul_ite, chartFlagVariation_smul, smul_eq_mul, ← mul_assoc, hi]
  dsimp only
  rw [heq]
  exact hj

/-- The common bump for all coefficients in a chart may be chosen within a
prescribed neighborhood of its center. -/
theorem exists_flagChartBump [T2Space M] {U : Set M} (hU : U ∈ 𝓝 c) :
    ∃ b : SmoothBumpFunction I c, tsupport (b : M → ℝ) ⊆ U ∧ (b : M → ℝ) =ᶠ[𝓝 c] 1 := by
  obtain ⟨b, _, hsub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.mp hU
  exact ⟨b, hsub, b.eventuallyEq_one⟩

include fdE in
/-- All coefficients used in a single chart form a finite-dimensional real
parameter space, allowing every symmetric bilinear coefficient. -/
theorem flagQuadratic_finiteDimensional :
    Module.Finite ℝ (ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) := inferInstance

/-- Choose the chart centers and cutoffs once, before specifying any jet.
Their unit plateaus cover the compact manifold and their supports can be
subordinate to prescribed neighborhoods. -/
theorem exists_finite_flagPlateauCover [CompactSpace M] [T2Space M]
    (U : M → Set M) (hU : ∀ c, U c ∈ 𝓝 c) :
    ∃ (s : Finset M) (b : (c : s) → SmoothBumpFunction I (c : M)),
      (∀ c, tsupport (b c : M → ℝ) ⊆ U c) ∧ ∀ z : M, ∃ c : s,
        z ∈ (extChartAt I (c : M)).source ∧ (b c : M → ℝ) =ᶠ[𝓝 z] 1 := by
  classical
  choose b hsub hb using fun c => exists_flagChartBump (I := I) (hU c)
  let V : M → Set M := fun c => (extChartAt I c).source ∩ {y | b c y = 1}
  have hV : ∀ c, V c ∈ 𝓝 c := fun c =>
    Filter.inter_mem (extChartAt_source_mem_nhds (I := I) c) (hb c)
  obtain ⟨s, hs⟩ := finite_cover_nhds_interior hV
  refine ⟨s, fun c => b c, fun c => hsub c, ?_⟩
  intro z
  have hz : z ∈ ⋃ c ∈ s, interior (V c) := by rw [hs]; trivial
  simp only [Set.mem_iUnion] at hz
  obtain ⟨c, hc, hzc⟩ := hz
  have hn := mem_interior_iff_mem_nhds.mp hzc
  exact ⟨⟨c, hc⟩, (mem_of_mem_nhds hn).1, Filter.mem_of_superset hn Set.inter_subset_right⟩

end Chart

end CriticalEmbedding.Incidence
