import CriticalEmbedding.Installation.ShapeResponse

/-! # Bilinear operator of a physical normalized shape row

Each finite row is constructed from the true Hessians and moving polar
columns of the two specified maps. Evaluation and spatial differentiation
commute. The operator norm therefore follows by testing all tangent inputs,
without selecting a basis of either tangent or normal spaces.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.ShapeOperator

open FirstJetClass NormalColumns ShapeResponse PolarGap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private local instance firstJetNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance firstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance secondJetNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance secondJetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance thirdJetNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

abbrev RowForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

private local instance covectorNormed : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
private local instance covectorSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
private local instance rowNormed : NormedAddCommGroup (RowForm E) := inferInstance
private local instance rowSpace : NormedSpace ℝ (RowForm E) := inferInstance
private local instance derivativeNormed : NormedAddCommGroup (E →L[ℝ] RowForm E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private def pairHessian : F →L[ℝ] (E →L[ℝ] E →L[ℝ] F) →L[ℝ] RowForm E :=
  ContinuousLinearMap.precompR E (ContinuousLinearMap.precompR E (innerSL ℝ (E := F)))

private theorem evaluation_fderiv (T : E → RowForm E) (x : E)
    (hT : DifferentiableAt ℝ T x) (v w d : E) :
    fderiv ℝ (fun y => T y v w) x d = fderiv ℝ T x d v w := by
  let ev : RowForm E →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have he := ev.hasFDerivAt.comp x hT.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L d) he.fderiv

/-- Every unit pair controls both the full bilinear form and its
trilinear spatial derivative, with the same numerical upper bound. -/
theorem operator_bounds_of_entries (T : E → RowForm E) (x : E)
    (hT : DifferentiableAt ℝ T x) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → firstNorm (fun y => T y v w) x ≤ C) :
    ‖T x‖ ≤ C ∧ ‖fderiv ℝ T x‖ ≤ C := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro w hw
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h v w hv.le hw.le)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro d hd
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro w hw
    rw [← evaluation_fderiv T x hT v w d]
    have hD : ‖fderiv ℝ (fun y => T y v w) x‖ ≤ C :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (h v w hv.le hw.le)
    simpa only [hd, mul_one] using ((fderiv ℝ (fun y => T y v w) x).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg d))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The actual differentiated row is defined by subtraction of the new and
old second forms, with the original finite set of multiplier entries. -/
def actualRow {ι : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : ι → E → ℝ) (x : E) : RowForm E :=
  ∑ i ∈ s, A i x • (μ⁻¹ •
    (pairHessian (transportedColumn f u μ (ν i) x) (rawHessian (f + μ • u) x) -
     pairHessian (ν i x) (rawHessian f x)))

omit [FiniteDimensional ℝ F] in
theorem actualRow_apply {ι : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : ι → E → ℝ) (x v w : E) :
    actualRow s f u μ ν A x v w = ∑ i ∈ s, A i x * dividedEntry f u μ (ν i) v w x := by
  simp only [actualRow, sum_apply, smul_apply, sub_apply, smul_eq_mul]
  rfl

/-- The two terms of the normalized shape response, bundled before evaluating
on either of the two tangent inputs. -/
def responseRow {ι : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : ι → E → ℝ) (x : E) : RowForm E :=
  ∑ i ∈ s, A i x • (pairHessian (actualColumnResponse f u μ (ν i) x) (rawHessian f x) +
    pairHessian (transportedColumn f u μ (ν i) x) (rawHessian u x))

omit [FiniteDimensional ℝ F] in
/-- The same open chart gives one common germ for the entire bilinear
operator identity, for all directions simultaneously. -/
theorem actualRow_eventuallyEq_responseRow {ι : Type*} (s : Finset ι) (f u : E → F)
    {μ : ℝ} (hμ : μ ≠ 0) (ν : ι → E → F) (A : ι → E → ℝ)
    (Ω : Set E) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (x : E) (hx : x ∈ Ω) :
    actualRow s f u μ ν A =ᶠ[𝓝 x] responseRow s f u μ ν A := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [actualRow_apply]
  simp only [responseRow, sum_apply, smul_apply, add_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [(dividedEntry_eventuallyEq f u hμ (ν i) v w Ω hΩ hf hu y hy).eq_of_nhds]
  rfl

omit [FiniteDimensional ℝ F] in
/-- Evaluation of the spatial derivative differentiates the complete scalar
row, including every moving multiplier and every normal column. -/
theorem actualRow_fderiv_apply {ι : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : ι → E → ℝ) (x v w d : E)
    (hd : DifferentiableAt ℝ (actualRow s f u μ ν A) x) :
    fderiv ℝ (actualRow s f u μ ν A) x d v w =
      fderiv ℝ (fun y => ∑ i ∈ s, A i y * dividedEntry f u μ (ν i) v w y) x d := by
  rw [← evaluation_fderiv _ x hd v w d]
  simp only [actualRow_apply]

/-- Differentiability of the bilinear-valued row is proved before taking an
operator norm, using the true graph, its polar columns and both Hessians. -/
theorem actualRow_differentiableAt {ι : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : ι → E → ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 3 f Ω) (hu : ContDiffOn ℝ 3 u Ω) (x : E) (hx : x ∈ Ω)
    (B a : ℝ) (ha : 0 < a) (hfx : fderiv ℝ f x ∈ firstJets B a)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hd : ‖fderiv ℝ u x‖ ≤ a/6)
    (hcols : ∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧ DifferentiableAt ℝ (A i) x ∧
      ∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) :
    DifferentiableAt ℝ (actualRow s f u μ ν A) x := by
  have hH {g : E → F} (hg : ContDiffOn ℝ 3 g Ω) : DifferentiableAt ℝ (rawHessian g) x :=
    ((((hg x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have pair {b : E → F} {H : E → (E →L[ℝ] E →L[ℝ] F)} (hb : DifferentiableAt ℝ b x)
      (hH' : DifferentiableAt ℝ H x) :
      DifferentiableAt ℝ (fun y => pairHessian (b y) (H y)) x := by
    let P := pairHessian (E := E) (F := F)
    have hP : DifferentiableAt ℝ (P ∘ b) x := P.differentiableAt.comp x hb
    exact hP.clm_apply hH'
  obtain ⟨_,_,_,_,hc⟩ := exists_uniform_actual_column_bounds (E := E) (F := F) B a ha
  apply DifferentiableAt.fun_sum
  intro i hi
  obtain ⟨hν,hA,hn⟩ := hcols i hi
  have hQ := (hc f u Ω hΩ (hf.of_le (by norm_num)) (hu.of_le (by norm_num)) x hx hfx
    μ hμ hμ1 hd (ν i) hν hn).1
  have hN : DifferentiableAt ℝ (transportedColumn f u μ (ν i)) x := by
    rw [transportedColumn_eq f u hμ.ne' (ν i)]
    exact hν.add (hQ.const_smul μ)
  exact hA.smul (((pair hN (hH (hf.add (hu.const_smul μ)))).sub (pair hν (hH hf))).const_smul μ⁻¹)

/-- The fixed row cardinality and the raw jet ceilings determine K before
any actual graph, positive scale, or choice of chart point. -/
theorem exists_uniform_actualRow_operator_bound {ι : Type*} (s : Finset ι) (B a R : ℝ)
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 3 f Ω → ContDiffOn ℝ 3 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ ρ : ℝ, 0 < μ → μ ≤ 1 → 0 ≤ ρ →
      ρ ≤ 1 → ρ ≤ a/6 →
      ‖rawHessian f x‖ ≤ R → ‖fderiv ℝ (rawHessian f) x‖ ≤ R →
      ‖fderiv ℝ u x‖ ≤ ρ → ‖rawHessian u x‖ ≤ ρ → ‖fderiv ℝ (rawHessian u) x‖ ≤ ρ →
      ∀ (ν : ι → E → F) (A : ι → E → ℝ),
      (∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧ DifferentiableAt ℝ (A i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R ∧ ‖A i x‖ ≤ R ∧ ‖fderiv ℝ (A i) x‖ ≤ R) →
      DifferentiableAt ℝ (actualRow s f u μ ν A) x ∧
      ‖actualRow s f u μ ν A x‖ ≤ K*ρ ∧ ‖fderiv ℝ (actualRow s f u μ ν A) x‖ ≤ K*ρ ∧
      firstNorm (actualRow s f u μ ν A) x ≤ (2*K)*ρ := by
  obtain ⟨K,hK,hrow⟩ := exists_uniform_finite_row_bound (E := E) (F := F) s B a R ha hR
  refine ⟨K,hK,?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hs hF₂ hF₃ hU₁ hU₂ hU₃ ν A hall
  have hactual := actualRow_differentiableAt s f u μ ν A Ω hΩ hf hu x hx B a ha hfx hμ hμ1
    (hU₁.trans hs) (fun i hi => ⟨(hall i hi).1, (hall i hi).2.1, (hall i hi).2.2.1⟩)
  obtain ⟨h₀,h₁⟩ := operator_bounds_of_entries (actualRow s f u μ ν A) x hactual (K*ρ)
    (mul_nonneg hK.le hρ) (by
      intro v w hv hw
      simp only [actualRow_apply]
      exact (hrow f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hs hF₂ hF₃
        hU₁ hU₂ hU₃ ν A hall v w hv hw).2)
  refine ⟨hactual,h₀,h₁,(add_le_add h₀ h₁).trans_eq ?_⟩
  ring

end CriticalEmbedding.Installation.ShapeOperator
