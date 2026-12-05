import CriticalEmbedding.NewBatch05.HomEvaluation
import CriticalEmbedding.NewBatch05.OriginalMaterialKernelHom
import CriticalEmbedding.NewBatch05.AngleAtlas
import CriticalEmbedding.Installation.TerminalHaar
import GlobalEmbedding.Paper.FreeFiniteProductManifold

/-! Independent checks for transport of a given material epimorphism and
the coordinate quotient on the original radian angular torus. -/

noncomputable section

open Bundle Manifold
open scoped ContDiff unitInterval

namespace CriticalEmbedding.NewBatch05.ChecksHomAngle

open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section MaterialEpimorphism

private local instance testMaterialPullNorm {A B : Type*} {E : A → Type*}
    [∀ a, NormedAddCommGroup (E a)] (f : B → A) (b : B) : NormedAddCommGroup ((f *ᵖ E) b) :=
  inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance testMaterialPullSpace {A B : Type*} {E : A → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
    (f : B → A) (b : B) : NormedSpace ℝ ((f *ᵖ E) b) := inferInstanceAs (NormedSpace ℝ (E (f b)))

variable {GM GT M Θ F : Type*} [NormedAddCommGroup GM] [NormedSpace ℝ GM]
  [TopologicalSpace M] [ChartedSpace GM M]
  [NormedAddCommGroup GT] [NormedSpace ℝ GT] [TopologicalSpace Θ] [ChartedSpace GT Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : M → Type*}
  [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

local notation "Z" => (M × I) × Θ
local notation "IM" => 𝓘(ℝ, GM)
local notation "IT" => 𝓘(ℝ, GT)
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) IT

private abbrev testMaterialProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "pZ" => testMaterialProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V

private local instance testMaterialSourceFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance testMaterialSourceVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E : M → Type*} [∀ m, TopologicalSpace (E m)] [∀ m, AddCommGroup (E m)]
  [∀ m, Module ℝ (E m)] [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul ℝ (E m)]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]

local notation "EZ" => (pZ : Z → M) *ᵖ E

private local instance testTargetAdd (z : (M × I) × Θ) : AddCommGroup (EZ z) :=
  inferInstanceAs (AddCommGroup (E z.1.1))

private local instance testTargetModule (z : (M × I) × Θ) : Module ℝ (EZ z) :=
  inferInstanceAs (Module ℝ (E z.1.1))

private local instance testTargetTopologicalAdd (z : (M × I) × Θ) : IsTopologicalAddGroup (EZ z) :=
  inferInstanceAs (IsTopologicalAddGroup (E z.1.1))

private local instance testTargetSMul (z : (M × I) × Θ) : ContinuousSMul ℝ (EZ z) :=
  inferInstanceAs (ContinuousSMul ℝ (E z.1.1))

private local instance testTargetFiber : FiberBundle G EZ :=
  FiberBundle.pullback (B' := Z) (F := G) (E := E) pZ

private local instance testTargetVector : VectorBundle ℝ G EZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := G) (E := E) pZ

variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "QQ" => Q →L[ℝ] Q

private abbrev testMaterialRowRegular (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := fun t => VZ t →L[ℝ] (Bundle.Trivial Z W) t) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : testMaterialRowRegular (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev testMaterialFixedRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
local notation "L₀" => testMaterialFixedRow H d₀ θ₀

include hH in
private theorem testMaterialFixedRow_smooth :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := fun t => V t →L[ℝ] (Bundle.Trivial M W) t) m (L₀ m)) :=
  (contMDiff_material_fixed_mark_rows (F := F) (V := V) («IM» := IM) (ID := 𝓡∂ 1)
    («IT» := IT) H hH d₀ θ₀).1

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]

private local instance testMaterialSourceSmooth : ContMDiffVectorBundle ∞ F VZ IZ :=
  ContMDiffVectorBundle.pullback F V IZ pZ

variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]

local notation "AZ" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "A₀" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀
    (testMaterialFixedRow_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀)
    (fun m => ho ((m, d₀), θ₀)))
local notation "UZ" => NestedRows.kernelFiber H
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "KZ" => (pZ : Z → M) *ᵖ K₀

local notation "QG" => Q →L[ℝ] G
local notation "CZ" => ModelWithCorners.prod IZ 𝓘(ℝ, Q)

set_option maxHeartbeats 1800000 in
/-- One comparison transports every given smooth material epimorphism to
a smooth epimorphism in the actual Hom bundle on the original base. -/
theorem original_material_epimorphism_transport
    (g : ContMDiffRiemannianMetric IM ∞ F V)
    (hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q) :
    let originalAtlas := AZ
    let materialAtlas := A₀
    letI : TopologicalSpace (TotalSpace Q UZ) := originalAtlas.totalSpaceTopology
    letI : FiberBundle Q UZ := originalAtlas.toFiberBundle
    letI : VectorBundle ℝ Q UZ := originalAtlas.toVectorBundle
    letI : TopologicalSpace (TotalSpace Q K₀) := materialAtlas.totalSpaceTopology
    letI : FiberBundle Q K₀ := materialAtlas.toFiberBundle
    letI : VectorBundle ℝ Q K₀ := materialAtlas.toVectorBundle
    letI : TopologicalSpace (TotalSpace Q KZ) := Pullback.TotalSpace.topologicalSpace Q K₀ (pZ : Z → M)
    letI : FiberBundle Q KZ := FiberBundle.pullback (B' := Z) (F := Q) (E := K₀) pZ
    letI : VectorBundle ℝ Q KZ := VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := Q) (E := K₀) pZ
    ∃ S : (z : Z) → UZ z ≃L[ℝ] KZ z,
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QQ)) ∞
        (fun z => TotalSpace.mk' QQ (E := fun t => UZ t →L[ℝ] KZ t) z (S z).toContinuousLinearMap) ∧
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QQ)) ∞
        (fun z => TotalSpace.mk' QQ (E := fun t => KZ t →L[ℝ] UZ t) z (S z).symm.toContinuousLinearMap) ∧
      ∃ Ψ : Diffeomorph (ModelWithCorners.prod IZ 𝓘(ℝ, Q)) (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
          (TotalSpace Q UZ) (TotalSpace Q KZ) ∞,
        (∀ z, Ψ z = TotalSpace.mk' Q (E := KZ) z.proj (S z.proj z.snd)) ∧
        (∀ z, Ψ.symm z = TotalSpace.mk' Q (E := UZ) z.proj ((S z.proj).symm z.snd)) ∧
        ∀ R : (m : M) → K₀ m →L[ℝ] E m,
          ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, QG)) ∞
            (fun m => TotalSpace.mk' QG (E := fun a => K₀ a →L[ℝ] E a) m (R m)) →
          (∀ m, Function.Surjective (R m)) →
            let T (z : Z) : UZ z →L[ℝ] EZ z := (R z.1.1).comp (S z).toContinuousLinearMap
            (∀ z, Function.Surjective (T z)) ∧
            ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QG)) ∞
              (fun z => TotalSpace.mk' QG (E := fun b => UZ b →L[ℝ] EZ b) z (T z)) := by
  let originalAtlas := AZ
  let materialAtlas := A₀
  let _ : TopologicalSpace (TotalSpace Q UZ) := originalAtlas.totalSpaceTopology
  let _ : FiberBundle Q UZ := originalAtlas.toFiberBundle
  let _ : VectorBundle ℝ Q UZ := originalAtlas.toVectorBundle
  let _ : TopologicalSpace (TotalSpace Q K₀) := materialAtlas.totalSpaceTopology
  let _ : FiberBundle Q K₀ := materialAtlas.toFiberBundle
  let _ : VectorBundle ℝ Q K₀ := materialAtlas.toVectorBundle
  let _ : TopologicalSpace (TotalSpace Q KZ) := Pullback.TotalSpace.topologicalSpace Q K₀ (pZ : Z → M)
  let _ : FiberBundle Q KZ := FiberBundle.pullback (B' := Z) (F := Q) (E := K₀) pZ
  let _ : VectorBundle ℝ Q KZ := VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := Q) (E := K₀) pZ
  obtain ⟨S, hS, hSi, raw, hf, hi⟩ := exists_original_material_kernel_hom_comparison
    (GM := GM) (GT := GT) (F := F) (V := V) H hH ho d₀ θ₀ g hdim
  let Ψ : Diffeomorph CZ CZ (TotalSpace Q UZ) (TotalSpace Q KZ) ∞ := raw
  have hΨ (u : TotalSpace Q UZ) :
      Ψ u = TotalSpace.mk' Q (E := KZ) u.proj (S u.proj u.snd) := hf u
  refine ⟨S, hS, hSi, Ψ, hΨ, hi, ?_⟩
  intro R hR honto
  let T (z : Z) : UZ z →L[ℝ] EZ z := (R z.1.1).comp (S z).toContinuousLinearMap
  refine ⟨fun z => (honto z.1.1).comp (S z).surjective, ?_⟩
  apply (contMDiff_bundleHom_iff_totalSpace («I» := IZ) (F := Q) (G := G) (U := UZ) (V := EZ) T).mpr
  have hr := (contMDiff_bundleHom_iff_totalSpace («I» := IM) (F := Q) (G := G)
    (U := K₀) (V := E) R).mp hR
  have hl := ((contMDiff_into_pullback_iff (F := Q) (E := K₀) CZ pZ
    (id : TotalSpace Q KZ → TotalSpace Q KZ)).mp contMDiff_id).2
  apply (contMDiff_into_pullback_iff (F := G) (E := E) CZ pZ
    (fun u : TotalSpace Q UZ => TotalSpace.mk' G (E := EZ) u.proj (T u.proj u.snd))).mpr
  refine ⟨Bundle.contMDiff_proj UZ, ?_⟩
  apply (hr.comp (hl.comp Ψ.contMDiff)).congr
  intro u
  exact congrArg (fun a : TotalSpace Q KZ =>
    TotalSpace.mk' G (E := E) (pZ a.proj) (R (pZ a.proj) a.snd)) (hΨ u).symm

end MaterialEpimorphism

section AngularQuotient

open GlobalEmbedding.Paper
open CriticalEmbedding.Installation.TerminalHaar

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)

/-- The coordinate quotient into the genuine radian torus is regular at
every order, including analytic order, and evaluates each phase in radians. -/
theorem angular_torus_quotient_contMDiff (P : Type*) [Fintype P] (n : ℕ∞ω) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    let phase (x : P → ℝ) : AngularTorus P := fun i => (x i : Real.Angle)
    IsManifold 𝓘(ℝ, P → AngleModel) n (AngularTorus P) ∧
      ContMDiff 𝓘(ℝ, P → ℝ) 𝓘(ℝ, P → AngleModel) n phase ∧
      ∀ (x : P → ℝ) (i : P), (phase x i).toCircle = Circle.exp (x i) := by
  let _ : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
  let _ : IsManifold (𝓡 1) n Real.Angle := realAngle_isManifold n
  let _ : ChartedSpace (P → AngleModel) (AngularTorus P) :=
    freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
  let e : Diffeomorph (𝓡 1) (𝓡 1) Real.Angle Circle n := realAngleCircleDiffeomorph n
  have hreal (r : ℝ) : (r : Real.Angle) = e.symm (Circle.exp r) := by
    apply e.injective
    exact (realAngleCircleDiffeomorph_apply n (r : Real.Angle)).trans
      ((AddCircle.homeomorphCircle'_apply_mk r).trans (e.apply_symm_apply _).symm)
  have hquot : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) n (fun r : ℝ => (r : Real.Angle)) :=
    (e.symm.contMDiff.comp contMDiff_circleExp).congr hreal
  refine ⟨free_finite_product_isManifold (fun _ : P => AngleModel) (fun _ : P => Real.Angle) n,
    ?_, fun x i => AddCircle.homeomorphCircle'_apply_mk (x i)⟩
  rw [← free_finite_product_model_eq (fun _ : P => AngleModel)]
  apply contMDiff_pi_iff.mpr
  intro i
  exact hquot.comp (contDiff_apply ℝ (fun _ : P => ℝ) i).contMDiff

end AngularQuotient

#print axioms contMDiff_bundleHom_iff_totalSpace
#print axioms contMDiff_bundleEquiv_of_totalSpace_diffeomorph
#print axioms exists_original_material_kernel_hom_comparison
#print axioms realAngleChartedSpace
#print axioms realAngle_isManifold
#print axioms realAngleCircleDiffeomorph
#print axioms realAngleCircleDiffeomorph_apply
#print axioms realAngleCircleDiffeomorph_symm_apply
#print axioms original_material_epimorphism_transport
#print axioms angular_torus_quotient_contMDiff

end CriticalEmbedding.NewBatch05.ChecksHomAngle
