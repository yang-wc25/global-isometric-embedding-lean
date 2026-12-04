import CriticalEmbedding.Incidence.FlagSecondJets
import CriticalEmbedding.Incidence.BoundaryConsistency
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # One finite family of scalar perturbations on the material manifold

The atlas and its cutoffs are chosen before the material point and before the
requested jet. Each original scalar input has independent polynomial parameters
in each of the finitely many charts (manuscript lines 388, 390, 456–462, 636).
-/

open scoped Topology ContDiff Manifold

namespace CriticalEmbedding.Incidence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*}

/-- Finite chart and bump data shared by every parameter and every scalar slot. -/
structure FiniteJetAtlas (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  centers : Finset M
  bump : (c : centers) → SmoothBumpFunction I (c : M)
  covers : ∀ z : M, ∃ c : centers,
    z ∈ (extChartAt I (c : M)).source ∧ (bump c : M → ℝ) =ᶠ[𝓝 z] 1

variable (A : FiniteJetAtlas I M)

/-- The single finite atlas can be fixed subordinate to prescribed neighborhoods. -/
theorem exists_subordinate_finiteJetAtlas [CompactSpace M] [T2Space M]
    (U : M → Set M) (hU : ∀ c, U c ∈ 𝓝 c) :
    ∃ A : FiniteJetAtlas I M, ∀ c, tsupport (A.bump c : M → ℝ) ⊆ U c := by
  obtain ⟨s, b, hsub, hcover⟩ := exists_finite_flagPlateauCover (I := I) U hU
  exact ⟨⟨s, b, hcover⟩, hsub⟩

/-- Parameters at one chart and one slot. -/
abbrev ScalarJetCoefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)

/-- The full parameter array is indexed by all fixed chart and scalar names. -/
abbrev FiniteJetParameters (ι : Type*) := (c : A.centers) → ι → ScalarJetCoefficients E

theorem finiteJetParameters_finite [Fintype ι] : Module.Finite ℝ (FiniteJetParameters A ι) := by
  let : Module.Finite ℝ (ScalarJetCoefficients E) := flagQuadratic_finiteDimensional
  infer_instance

/-- The actual perturbation of one slot is the sum over the fixed charts. -/
noncomputable def finiteJetField (p : FiniteJetParameters A ι) (i : ι) (z : M) : ℝ :=
  ∑ c : A.centers, chartFlagVariation (A.bump c) (p c i).1 (p c i).2.1 (p c i).2.2 z

theorem finiteJetField_contMDiff [T2Space M] [IsManifold I ∞ M] (p : FiniteJetParameters A ι)
    (i : ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (finiteJetField A p i) :=
  contMDiff_finsetSum fun c _ => chartFlagVariation_contMDiff (A.bump c)

/-- Setting every other chart parameter to zero reproduces all the named
fields of a single chart inside the same global family. -/
theorem finiteJetField_oneChart (c : A.centers) (q : ι → ScalarJetCoefficients E) :
    ∃ p : FiniteJetParameters A ι, ∀ i, finiteJetField A p i =
      chartFlagVariation (A.bump c) (q i).1 (q i).2.1 (q i).2.2 := by
  classical
  let p : FiniteJetParameters A ι := fun d i => if d = c then q i else 0
  refine ⟨p, fun i => ?_⟩
  funext z
  unfold finiteJetField
  rw [Finset.sum_eq_single c]
  · simp [p]
  · intro d _ hd
    simp [p, hd, chartFlagVariation, flagQuadratic]
  · simp

/-- In any covering plateau chart, one global parameter realizes arbitrary
second jets in every named slot at the same point. -/
theorem finiteJetField_realizes_twoJets [I.Boundaryless] {z : M} (c : A.centers)
    (hz : z ∈ (extChartAt I (c : M)).source) (hb : (A.bump c : M → ℝ) =ᶠ[𝓝 z] 1)
    (a : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (B : ι → E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ i u v, B i u v = B i v u) :
    ∃ p : FiniteJetParameters A ι, ∀ i,
      let f := finiteJetField A p i ∘ (extChartAt I (c : M)).symm
      let x := extChartAt I (c : M) z
      f x = a i ∧ fderiv ℝ f x = L i ∧ fderiv ℝ (fderiv ℝ f) x = B i := by
  choose v l hj using fun i =>
    chartFlagVariation_realizes_twoJet (A.bump c) hz hb (a i) (L i) (B i) (hsym i)
  obtain ⟨p, hp⟩ := finiteJetField_oneChart A c (fun i => (v i, l i, B i))
  exact ⟨p, fun i => by dsimp only; rw [hp]; exact hj i⟩

omit [FiniteDimensional ℝ E] in
/-- Convert a first derivative calculated in any source chart back to the
actual cotangent fiber at `z`. -/
theorem mvfderiv_eq_chart_first [I.Boundaryless] [IsManifold I 1 M] {c z : M}
    (hz : z ∈ (extChartAt I c).source) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f z) :
    mvfderiv I f z = (fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c z)).comp
      (mvfderiv I (extChartAt I c) z) := by
  let e := extChartAt I c
  have hinv : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e z) := by
    simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (e.map_source hz)
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) e z :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)
  have hrepr : (f ∘ e.symm) ∘ e =ᶠ[𝓝 z] f :=
    Filter.mem_of_superset (extChartAt_source_mem_nhds' hz) fun y hy => congrArg f (e.left_inv hy)
  have hd : mvfderiv I ((f ∘ e.symm) ∘ e) z = mvfderiv I f z := by
    ext v
    exact congrArg (fun T => T v) (hrepr.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)))
  rw [← hd, mvfderiv_comp z (hf.comp_of_eq _ hinv (e.left_inv hz)) hchart,
    mvfderiv_eq_fderiv]
  rfl

/-- The fixed global family realizes arbitrary values and intrinsic cotangent
vectors simultaneously in every scalar slot at every material point. -/
theorem finiteJetField_realizes_firstJets [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (z : M) (a : ι → ℝ) (J : ι → TangentSpace I z →L[ℝ] ℝ) :
    ∃ p : FiniteJetParameters A ι, ∀ i,
      finiteJetField A p i z = a i ∧ mvfderiv I (finiteJetField A p i) z = J i := by
  obtain ⟨c, hz, hb⟩ := A.covers z
  let e := extChartAt I (c : M)
  obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt hz
  let T := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z))
  have hT : (T : TangentSpace I z →L[ℝ] E) = mvfderiv I e z := by
    unfold mvfderiv
    rw [← hD]
    rfl
  obtain ⟨p, hp⟩ := finiteJetField_realizes_twoJets A c hz hb a
    (fun i => (J i).comp (T.symm : E →L[ℝ] TangentSpace I z)) (fun _ => 0) (by simp)
  refine ⟨p, fun i => ?_⟩
  obtain ⟨hv, hfirst, _⟩ := hp i
  refine ⟨by simpa only [Function.comp_apply, (extChartAt I (c : M)).left_inv hz] using hv, ?_⟩
  rw [mvfderiv_eq_chart_first hz ((finiteJetField_contMDiff A p i).mdifferentiableAt (by simp)),
    hfirst, ← hT]
  ext v
  exact congrArg (J i) (T.symm_apply_apply v)

/-- For one expanded flag with a nonzero coefficient on a free register, the
same global array offers all chart two-jets of that flag at every point. Only
one chart and that one input need nonzero coefficients. -/
theorem finiteJetField_realizes_flag [I.Boundaryless] [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (i : ι) (hi : w i ≠ 0) (z : M) :
    ∃ c : A.centers, z ∈ (extChartAt I (c : M)).source ∧
      ∀ (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ), (∀ u v, B u v = B v u) →
      ∃ p : FiniteJetParameters A ι,
        let f := (fun y => ∑ j, w j * finiteJetField A p j y) ∘ (extChartAt I (c : M)).symm
        let x := extChartAt I (c : M) z
        f x = a ∧ fderiv ℝ f x = L ∧ fderiv ℝ (fderiv ℝ f) x = B := by
  obtain ⟨c, hz, hb⟩ := A.covers z
  refine ⟨c, hz, ?_⟩
  intro a L B hsym
  obtain ⟨v, l, Q, hflag⟩ := fixedFlagReading_realizes_twoJet (A.bump c) hz hb w i hi a L B hsym
  let q : ι → ScalarJetCoefficients E := fun j => if j = i then (v, l, Q) else 0
  obtain ⟨p, hp⟩ := finiteJetField_oneChart A c q
  have heq (j : ι) (y : M) : finiteJetField A p j y =
      (if j = i then chartFlagVariation (A.bump c) v l Q y else 0) := by
    rw [hp]
    by_cases hj : j = i
    · simp [q, hj]
    · simp [q, hj, chartFlagVariation, flagQuadratic]
  exact ⟨p, by dsimp only; simp_rw [heq]; exact hflag⟩

/-- At a positive value of the common cutoff, all slots independently admit
arbitrary first variations at fixed value, using a single global parameter. -/
theorem finiteJetField_positive_rewrite [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    {z : M} (φ F : ι → M → ℝ) (ρ : M → ℝ)
    (hφ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) z)
    (hF : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (F i) z)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ z) (hpos : 0 < ρ z)
    (J : ι → TangentSpace I z →L[ℝ] ℝ) :
    ∃ p : FiniteJetParameters A ι, ∀ i,
      (φ i + ρ * (F i + finiteJetField A p i)) z = (φ i + ρ * F i) z ∧
      mvfderiv I (φ i + ρ * (F i + finiteJetField A p i)) z =
        mvfderiv I (φ i + ρ * F i) z + J i := by
  obtain ⟨p, hp⟩ := finiteJetField_realizes_firstJets A z (fun _ => 0) (fun i => (ρ z)⁻¹ • J i)
  refine ⟨p, fun i => ?_⟩
  have ⟨hv, hd⟩ := hp i
  obtain ⟨hval, hfirst⟩ := cutoff_rewrite_first_jet_variation (hφ i) hρ (hF i)
    ((finiteJetField_contMDiff A p i).mdifferentiableAt (by simp)) hv
  exact ⟨hval, by simpa only [hd, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] using hfirst⟩

/-- The fixed array supports variations through any initial parameter. Along
an affine parameter line, every actual scalar field varies along the same line. -/
theorem finiteJetField_parameter_line (p q : FiniteJetParameters A ι) (t : ℝ) (i : ι) :
    finiteJetField A (p + t • q) i = finiteJetField A p i + t • finiteJetField A q i := by
  funext z
  simp only [finiteJetField, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp [chartFlagVariation, flagQuadratic, smul_eq_mul]
  ring

/-- The same parameter space maps onto the product of all first-jet fibers. -/
theorem finiteJetField_firstJet_surjective [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (z : M) : Function.Surjective (fun p : FiniteJetParameters A ι => fun i =>
      (finiteJetField A p i z, mvfderiv I (finiteJetField A p i) z)) := by
  intro j
  obtain ⟨p, hp⟩ := finiteJetField_realizes_firstJets A z (fun i => (j i).1) (fun i => (j i).2)
  exact ⟨p, funext fun i => Prod.ext (hp i).1 (hp i).2⟩

/-- A plateau chart is selected for the point before any requested second jets.
The atlas, parameter type and field family were already fixed for all points. -/
theorem finiteJetField_twoJets_at_every_point [I.Boundaryless] (z : M) :
    ∃ c : A.centers, z ∈ (extChartAt I (c : M)).source ∧
      ∀ (a : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (B : ι → E →L[ℝ] E →L[ℝ] ℝ),
      (∀ i u v, B i u v = B i v u) → ∃ p : FiniteJetParameters A ι, ∀ i,
        let f := finiteJetField A p i ∘ (extChartAt I (c : M)).symm
        let x := extChartAt I (c : M) z
        f x = a i ∧ fderiv ℝ f x = L i ∧ fderiv ℝ (fderiv ℝ f) x = B i := by
  obtain ⟨c, hz, hb⟩ := A.covers z
  exact ⟨c, hz, finiteJetField_realizes_twoJets A c hz hb⟩

end CriticalEmbedding.Incidence
