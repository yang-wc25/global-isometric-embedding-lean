import CriticalEmbedding.NewBatch05.TorusSmoothness
import CriticalEmbedding.NewBatch05.ChecksTorusApproximation
import CriticalEmbedding.NewBatch05.PullbackKernelAtlas
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Analytic physical angular weights and smooth sampled sections of the actual pullback -/

noncomputable section

universe u

open Bundle Manifold
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar
open GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch05.ChecksTorusSmoothness

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)

/-- One set of analytic angular weights retains the target-independent sampling estimate. -/
theorem exists_analytic_torus_sampling_weights
    {P : Type*} [Fintype P] (ε δ M : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      (∀ j, ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) ω
        (torusPolynomial (p j))) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (θ : AngularTorus P) (v : Fin m → E) (w : E),
        (∀ j, ‖v j‖ ≤ M) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε := by
  let _ : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
  let _ : ChartedSpace (P → AngleModel) (AngularTorus P) :=
    freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
  obtain ⟨m, τ, p, herr⟩ := exists_torusPolynomial_sampling.{u, _} (P := P) ε δ M hε hδ hM
  exact ⟨m, τ, p, fun j => (contMDiff_integerRowCharacter_and_torusPolynomial P ω).2 (p j), herr⟩

/-- Finite sampled coefficients are smooth slow sections and jointly reconstruct a smooth pullback section. -/
theorem contMDiff_sampled_frequency_sections
    {P : Type*} [Fintype P] {m : ℕ}
    (τ : Fin m → AngularTorus P)
    (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
    (S : Finset (P → ℤ))
    {G H Y W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {I : ModelWithCorners ℝ G H} [TopologicalSpace Y] [ChartedSpace H Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Y → Type*} [∀ y, TopologicalSpace (V y)]
    [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    (F : (y : Y) → AngularTorus P → V y)
    (hτ : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
      (fun y => TotalSpace.mk' W (E := V) y (F y (τ j)))) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    let IT := 𝓘(ℝ, P → AngleModel)
    let πY : ContMDiffMap (I.prod IT) I (Y × AngularTorus P) Y ∞ :=
      ⟨Prod.fst, contMDiff_fst⟩
    letI : FiberBundle W ((πY : Y × AngularTorus P → Y) *ᵖ V) :=
      FiberBundle.pullback (B' := Y × AngularTorus P) (F := W) (E := V) πY
    let a : (P → ℤ) → (∀ y, V y) := fun k y =>
      ∑ j, (p j).1 k • F y (τ j)
    let b : (P → ℤ) → (∀ y, V y) := fun k y =>
      ∑ j, (p j).2 k • F y (τ j)
    let Q : ∀ y, AngularTorus P → V y := fun y θ =>
      ∑ k ∈ S, ((integerRowCharacter k θ).cos • a k y +
        (integerRowCharacter k θ).sin • b k y)
    (∀ k : P → ℤ,
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (a k y)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (b k y))) ∧
    ContMDiff (I.prod IT) ((I.prod IT).prod 𝓘(ℝ, W)) ∞
      (fun z : Y × AngularTorus P =>
        TotalSpace.mk' W (E := (πY : Y × AngularTorus P → Y) *ᵖ V) z (Q z.1 z.2)) := by
  classical
  let _ : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
  let _ : ChartedSpace (P → AngleModel) (AngularTorus P) :=
    freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
  let IT := 𝓘(ℝ, P → AngleModel)
  let J := I.prod IT
  let B := Y × AngularTorus P
  let πY : ContMDiffMap J I B Y ∞ := ⟨Prod.fst, contMDiff_fst⟩
  let _ : FiberBundle W ((πY : B → Y) *ᵖ V) :=
    FiberBundle.pullback (B' := B) (F := W) (E := V) πY
  let _ : ∀ z : B, AddCommGroup (((πY : B → Y) *ᵖ V) z) :=
    fun z => inferInstanceAs (AddCommGroup (V (πY z)))
  let _ : VectorBundle ℝ W ((πY : B → Y) *ᵖ V) :=
    VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := W) (E := V) πY
  let a (k : P → ℤ) (y : Y) := ∑ j, (p j).1 k • F y (τ j)
  let b (k : P → ℤ) (y : Y) := ∑ j, (p j).2 k • F y (τ j)
  have hcoeff (c : Fin m → ℝ) :
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (∑ j, c j • F y (τ j))) := by
    exact ContMDiff.sum_section (s := Finset.univ) (t := fun j y => c j • F y (τ j))
      (fun j _ => (hτ j).const_smul_section (a := c j))
  have ha (k : P → ℤ) := hcoeff (fun j => (p j).1 k)
  have hb (k : P → ℤ) := hcoeff (fun j => (p j).2 k)
  have hpull (s : ∀ y, V y)
      (hs : ContMDiff I (I.prod 𝓘(ℝ, W)) ∞ (fun y => TotalSpace.mk' W (E := V) y (s y))) :
      ContMDiff J (J.prod 𝓘(ℝ, W)) ∞
        (fun z : B => TotalSpace.mk' W (E := (πY : B → Y) *ᵖ V) z (s (πY z))) := by
    apply (contMDiff_into_pullback_iff (F := W) (E := V) J πY _).mpr
    exact ⟨contMDiff_id, hs.comp πY.contMDiff⟩
  refine ⟨fun k => ⟨ha k, hb k⟩, ?_⟩
  apply ContMDiff.sum_section (I := J) (F := W) (V := (πY : B → Y) *ᵖ V)
    (s := S) (t := fun (k : P → ℤ) (z : B) =>
    (integerRowCharacter k z.2).cos • a k z.1 + (integerRowCharacter k z.2).sin • b k z.1)
  intro k _
  have hrow := (contMDiff_integerRowCharacter_and_torusPolynomial P ∞).1 k
  have hc : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z : B => (integerRowCharacter k z.2).cos) :=
    hrow.2.1.comp contMDiff_snd
  have hs : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z : B => (integerRowCharacter k z.2).sin) :=
    hrow.2.2.comp contMDiff_snd
  exact (hc.smul_section (V := (πY : B → Y) *ᵖ V) (hpull (a k) (ha k))).add_section
    (V := (πY : B → Y) *ᵖ V) (hs.smul_section (V := (πY : B → Y) *ᵖ V) (hpull (b k) (hb k)))

-- Take the coefficient witnesses once; the pullback regularity and numerical reading concern the same Q.
example {P : Type*} [Fintype P] (ε δ M : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M)
    {G H Y W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {I : ModelWithCorners ℝ G H} [TopologicalSpace Y] [ChartedSpace H Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Y → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    (F : ∀ y, AngularTorus P → V y) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    let IT := 𝓘(ℝ, P → AngleModel)
    let πY : ContMDiffMap (I.prod IT) I (Y × AngularTorus P) Y ∞ :=
      ⟨Prod.fst, contMDiff_fst⟩
    letI : FiberBundle W ((πY : Y × AngularTorus P → Y) *ᵖ V) :=
      FiberBundle.pullback (B' := Y × AngularTorus P) (F := W) (E := V) πY
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)) (S : Finset (P → ℤ)),
      let a (k : P → ℤ) (y : Y) := ∑ j, (p j).1 k • F y (τ j)
      let b (k : P → ℤ) (y : Y) := ∑ j, (p j).2 k • F y (τ j)
      let Q := fun y θ => ∑ k ∈ S, ((integerRowCharacter k θ).cos • a k y +
        (integerRowCharacter k θ).sin • b k y)
      ((∀ j, ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
          (fun y => TotalSpace.mk' W (E := V) y (F y (τ j)))) →
        ContMDiff (I.prod IT) ((I.prod IT).prod 𝓘(ℝ, W)) ∞ (fun z : Y × AngularTorus P =>
          TotalSpace.mk' W (E := (πY : Y × AngularTorus P → Y) *ᵖ V) z (Q z.1 z.2))) ∧
      ∀ y θ, Q y θ = (∑ j, torusPolynomial (p j) θ • F y (τ j)) ∧
        ((∀ j, ‖F y (τ j)‖ ≤ M) →
          (∀ j, dist (τ j) θ < δ → ‖F y (τ j) - F y θ‖ ≤ ε / 2) →
          ‖Q y θ - F y θ‖ < ε) := by
  obtain ⟨m, τ, p, S, _, hval⟩ :=
    ChecksTorusApproximation.sampled_family_frequency_coefficients (P := P) ε δ M hε hδ hM
  exact ⟨m, τ, p, S, fun hj => (contMDiff_sampled_frequency_sections τ p S F hj).2, hval Y V F⟩

#print axioms contMDiff_integerRowCharacter_and_torusPolynomial
#print axioms exists_analytic_torus_sampling_weights
#print axioms contMDiff_sampled_frequency_sections

end CriticalEmbedding.NewBatch05.ChecksTorusSmoothness
