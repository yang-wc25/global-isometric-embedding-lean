import CriticalEmbedding.Stress.ReferenceSeedAvoidance
import CriticalEmbedding.Stress.BundleSupportedVariations
import GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # A smooth section avoiding two endpoint lines

The fixed coordinates in the tests index a finite list of spanning sections.
The actual fiber can be a nontrivial bundle of any finite rank. -/

noncomputable section
open Bundle InnerProductSpace Manifold
open scoped ContDiff Manifold
namespace CriticalEmbedding.NewBatch05

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {N : ℕ}

private def sectionReadout (s : Fin N → V) : V →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => innerSL ℝ (s i)

private def sectionSynthesis (s : Fin N → V) : (Fin N → ℝ) →L[ℝ] V :=
  (Fintype.linearCombination ℝ s).toContinuousLinearMap

private theorem sectionReadout_injective {s : Fin N → V} (hs : Submodule.span ℝ (Set.range s) = ⊤) :
    Function.Injective (sectionReadout s) := by
  have hS := (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ s).mp hs
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (sectionReadout s).toLinearMap)
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hzero (i : Fin N) : inner ℝ (s i) x = 0 := congrFun hx i
  obtain ⟨a, ha⟩ := hS x
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  conv_lhs => lhs; rw [← ha, Fintype.linearCombination_apply]
  simp [sum_inner, real_inner_smul_left, hzero]

/-- The test measures the perpendicular component of the actual synthesized
section against all the spanning sections. Its parameter and output spaces
are both fixed, even when the section bundle is nontrivial. -/
def perpendicularSectionTest (s : Fin N → V) (e : V) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (sectionReadout s).comp ((ContinuousLinearMap.id ℝ V - rankOne ℝ e e).comp (sectionSynthesis s))

private theorem perpendicularSectionTest_apply (s : Fin N → V) (e : V) (a : Fin N → ℝ) (i : Fin N) :
    perpendicularSectionTest s e a i = inner ℝ (s i) (sectionSynthesis s a) -
      inner ℝ e (sectionSynthesis s a) * inner ℝ (s i) e := by
  change inner ℝ (s i) ((sectionSynthesis s a) - inner ℝ e (sectionSynthesis s a) • e) = _
  rw [inner_sub_right, real_inner_smul_right]

/-- A unit endpoint costs exactly one rank in the actual fiber. -/
theorem perpendicularSectionTest_rank [FiniteDimensional ℝ V] (s : Fin N → V) (e : V)
    (hs : Submodule.span ℝ (Set.range s) = ⊤) (he : ‖e‖ = 1) :
    Module.finrank ℝ (perpendicularSectionTest s e).toLinearMap.range + 1 = Module.finrank ℝ V := by
  have hne : e ≠ 0 := by intro h; simp [h] at he
  let K := (ℝ ∙ e)ᗮ
  let D := (sectionReadout s).toLinearMap.comp K.subtype
  let S := K.orthogonalProjectionOnto.toLinearMap.comp (sectionSynthesis s).toLinearMap
  have hd : Function.Injective D := (sectionReadout_injective hs).comp Subtype.val_injective
  have hs₁ : Function.Surjective (sectionSynthesis s) :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ s).mp hs
  have hs₂ : Function.Surjective K.orthogonalProjectionOnto := fun x =>
    ⟨x, K.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  have hS : S.range = ⊤ := LinearMap.range_eq_top.mpr (hs₂.comp hs₁)
  have hfactor : (perpendicularSectionTest s e).toLinearMap = D.comp S := by
    apply LinearMap.ext
    intro a
    funext i
    change inner ℝ (s i) (sectionSynthesis s a - inner ℝ e (sectionSynthesis s a) • e) =
      inner ℝ (s i) (K.orthogonalProjectionOnto (sectionSynthesis s a) : V)
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_singleton]
    simp [he]
  rw [hfactor, LinearMap.range_comp_of_range_eq_top D hS, LinearMap.finrank_range_of_inj hd]
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  simpa [K, finrank_span_singleton hne, Nat.add_comm] using h


/-- One parameter meets both moving tests. The disjoint union of mark spaces
keeps its original dimension. The two tests need not have independent images. -/
theorem exists_parameter_avoiding_two_tests
    {P G A M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold 𝓘(ℝ,G) ∞ M] [SecondCountableTopology M]
    (L₀ L₁ : M → P →L[ℝ] A)
    (h₀ : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,P →L[ℝ] A) ∞ L₀)
    (h₁ : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,P →L[ℝ] A) ∞ L₁)
    (r₀ : ∀ x, Module.finrank ℝ G < Module.finrank ℝ (L₀ x).toLinearMap.range)
    (r₁ : ∀ x, Module.finrank ℝ G < Module.finrank ℝ (L₁ x).toLinearMap.range) :
    ∃ a : P, ∀ x, L₀ x a ≠ 0 ∧ L₁ x a ≠ 0 := by
  let L : M ⊕ M → P →L[ℝ] A := Sum.elim L₀ L₁
  have hL : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,P →L[ℝ] A) ∞ L := h₀.sumElim h₁
  have hd : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,G)) 𝓘(ℝ,A) ∞ (fun z : P × (M ⊕ M) => L z.2 z.1) :=
    (hL.comp contMDiff_snd).clm_apply contMDiff_fst
  obtain ⟨a, ha⟩ := Stress.exists_parameter_avoiding_linear_marked_family L Set.univ hd (by
    rintro (x | x) _
    · exact r₀ x
    · exact r₁ x)
  exact ⟨a, fun x => ⟨ha (.inl x) (Set.mem_univ _), ha (.inr x) (Set.mem_univ _)⟩⟩

private theorem notMem_line_of_sectionTest_ne_zero (s : Fin N → V) (e : V)
    (he : ‖e‖ = 1) (a : Fin N → ℝ) (hn : perpendicularSectionTest s e a ≠ 0) :
    sectionSynthesis s a ∉ ℝ ∙ e := by
  rintro hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  apply hn
  funext i
  rw [perpendicularSectionTest_apply, ← hc, real_inner_smul_right, real_inner_smul_right,
    inner_self_eq_one_of_norm_eq_one he]
  simp

section SmoothElection

variable {G M : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold 𝓘(ℝ,G) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {D : M → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S D)] [FiberBundle S D] [VectorBundle ℝ S D]
  [ContMDiffVectorBundle ∞ S D 𝓘(ℝ,G)] [IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ S D]

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ,G) ∞ M] [FiniteDimensional ℝ S]
  [ContMDiffVectorBundle ∞ S D 𝓘(ℝ,G)] [IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ S D] in
private theorem smooth_synthesis {n : ℕ} (s : Fin n → (x : M) → D x)
    (hs : ∀ i, ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (s i x)))
    (a : Fin n → ℝ) : ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞
      (fun x => TotalSpace.mk' S x (sectionSynthesis (fun i => s i x) a)) := by
  change ContMDiff _ _ _ (fun x => TotalSpace.mk' S x (∑ i, a i • s i x))
  exact ContMDiff.sum_section fun i _ => contMDiff_const.smul_section (hs i)

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ,G) ∞ M] [FiniteDimensional ℝ S]
  [ContMDiffVectorBundle ∞ S D 𝓘(ℝ,G)] in
private theorem smooth_perpendicular_test {n : ℕ} (s : Fin n → (x : M) → D x)
    (hs : ∀ i, ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (s i x)))
    (e : (x : M) → D x) (he : ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞
      (fun x => TotalSpace.mk' S x (e x))) :
    ContMDiff 𝓘(ℝ,G) 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ∞
      (fun x => perpendicularSectionTest (fun i => s i x) (e x)) := by
  intro x
  apply (GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff _ x).2
  intro a
  apply (show ContMDiff 𝓘(ℝ,G) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun y => perpendicularSectionTest (fun i => s i y) (e y) a) from ?_) x
  apply contMDiff_pi_module_iff.mpr
  intro i
  simp only [perpendicularSectionTest_apply]
  have ha := smooth_synthesis s hs a
  exact ((hs i).inner_bundle ha).sub ((he.inner_bundle ha).mul ((hs i).inner_bundle he))

/-- From two smooth unit sections on a compact self-model smooth base, elect
one actual smooth auxiliary section meeting neither of their lines anywhere.
The strict dimension hypothesis is the rank after removing one line. -/
theorem exists_smooth_section_avoiding_two_lines [T2Space M] [CompactSpace M]
    (p k : (x : M) → D x)
    (hp : ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (p x)))
    (hk : ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (k x)))
    (hpu : ∀ x, ‖p x‖ = 1) (hku : ∀ x, ‖k x‖ = 1)
    (hdim : Module.finrank ℝ G + 1 < Module.finrank ℝ S) :
    ∃ v : (x : M) → D x,
      ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (v x)) ∧
      ∀ x, v x ∉ ℝ ∙ p x ∧ v x ∉ ℝ ∙ k x := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact G M
  let : ∀ x, FiniteDimensional ℝ (D x) := fun x => VectorBundle.finiteDimensional ℝ S D x
  obtain ⟨n, _, s, hs, _, hspan⟩ := Stress.exists_finite_supported_spanning_sections
    (I := 𝓘(ℝ,G)) (F := S) (V := D) (fun _ => Set.univ) (fun _ => Filter.univ_mem)
  let L (e : (x : M) → D x) (x : M) := perpendicularSectionTest (fun i => s i x) (e x)
  have hr (e : (x : M) → D x) (he : ∀ x, ‖e x‖ = 1) (x : M) :
      Module.finrank ℝ G < Module.finrank ℝ (L e x).toLinearMap.range := by
    have h := perpendicularSectionTest_rank (fun i => s i x) (e x) (hspan x) (he x)
    have hdimx := VectorBundle.finrank_eq ℝ S D x
    change Module.finrank ℝ G < Module.finrank ℝ (perpendicularSectionTest _ _).toLinearMap.range
    omega
  obtain ⟨a, ha⟩ := exists_parameter_avoiding_two_tests (L p) (L k)
    (smooth_perpendicular_test s hs p hp) (smooth_perpendicular_test s hs k hk) (hr p hpu) (hr k hku)
  refine ⟨fun x => sectionSynthesis (fun i => s i x) a, smooth_synthesis s hs a, ?_⟩
  intro x
  exact ⟨notMem_line_of_sectionTest_ne_zero _ _ (hpu x) a (ha x).1,
    notMem_line_of_sectionTest_ne_zero _ _ (hku x) a (ha x).2⟩

/-- Normalize the elected vector in its original fiber. The result is a
smooth unit section avoiding the two antipodes in the order needed for the
successive normalized chords. -/
theorem exists_smooth_unit_section_avoiding_two_antipodes [T2Space M] [CompactSpace M]
    (p k : (x : M) → D x)
    (hp : ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (p x)))
    (hk : ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (k x)))
    (hpu : ∀ x, ‖p x‖ = 1) (hku : ∀ x, ‖k x‖ = 1)
    (hdim : Module.finrank ℝ G + 1 < Module.finrank ℝ S) :
    ∃ q : (x : M) → D x,
      ContMDiff 𝓘(ℝ,G) (𝓘(ℝ,G).prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (q x)) ∧
      (∀ x, ‖q x‖ = 1) ∧ (∀ x, q x ≠ -p x) ∧ (∀ x, k x ≠ -q x) := by
  obtain ⟨v, hv, hav⟩ := exists_smooth_section_avoiding_two_lines p k hp hk hpu hku hdim
  have hn (x : M) : v x ≠ 0 := by
    intro h
    apply (hav x).1
    rw [h]
    exact (ℝ ∙ p x).zero_mem
  have hnorm : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,ℝ) ∞ (fun x => ‖v x‖) := by
    simp only [norm_eq_sqrt_real_inner]
    intro x
    exact (Real.contDiffAt_sqrt (inner_self_ne_zero.mpr (hn x))).comp_contMDiffAt
      (f := fun y : M => inner ℝ (v y) (v y)) ((hv.inner_bundle hv) x)
  let q (x : M) : D x := ‖v x‖⁻¹ • v x
  have avoided (x : M) (e : D x) (h : v x ∉ ℝ ∙ e) : q x ≠ -e := by
    intro he
    apply h
    apply ((ℝ ∙ e).smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr (hn x)))).mp
    change q x ∈ ℝ ∙ e
    rw [he]
    exact (ℝ ∙ e).neg_mem (Submodule.mem_span_singleton_self e)
  refine ⟨q, (hnorm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul_section hv,
    fun x => norm_smul_inv_norm (𝕜 := ℝ) (hn x), fun x => avoided x _ (hav x).1, ?_⟩
  intro x h
  exact avoided x _ (hav x).2 (by simp [h])

end SmoothElection

#print axioms perpendicularSectionTest
#print axioms perpendicularSectionTest_rank
#print axioms exists_parameter_avoiding_two_tests
#print axioms exists_smooth_section_avoiding_two_lines
#print axioms exists_smooth_unit_section_avoiding_two_antipodes

end CriticalEmbedding.NewBatch05
