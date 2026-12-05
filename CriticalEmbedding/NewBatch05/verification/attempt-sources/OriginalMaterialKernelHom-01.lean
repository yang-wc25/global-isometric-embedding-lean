import CriticalEmbedding.NewBatch05.OriginalMaterialKernelComparison
import CriticalEmbedding.NewBatch05.HomEvaluation

/-! # The forward and inverse Hom sections of the original material comparison -/

noncomputable section

open Bundle Manifold
open scoped ContDiff unitInterval

namespace CriticalEmbedding.NewBatch05

open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private local instance materialHomPullNorm {A B : Type*} {E : A → Type*}
    [∀ a, NormedAddCommGroup (E a)] (f : B → A) (b : B) : NormedAddCommGroup ((f *ᵖ E) b) :=
  inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance materialHomPullSpace {A B : Type*} {E : A → Type*}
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

private abbrev materialHomProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "pZ" => materialHomProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V

private local instance materialHomSourceFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance materialHomSourceVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "QQ" => Q →L[ℝ] Q

private abbrev materialHomRowRegular (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := fun t => VZ t →L[ℝ] (Bundle.Trivial Z W) t) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : materialHomRowRegular (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev materialHomFixedRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
local notation "L₀" => materialHomFixedRow H d₀ θ₀

include hH in
private theorem materialHomFixedRow_smooth :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := fun t => V t →L[ℝ] (Bundle.Trivial M W) t) m (L₀ m)) :=
  (contMDiff_material_fixed_mark_rows (F := F) (V := V) («IM» := IM) (ID := 𝓡∂ 1)
    («IT» := IT) H hH d₀ θ₀).1

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]

private local instance materialHomSourceSmooth : ContMDiffVectorBundle ∞ F VZ IZ :=
  ContMDiffVectorBundle.pullback F V IZ pZ

variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]

local notation "AZ" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "A₀" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀
    (materialHomFixedRow_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀)
    (fun m => ho ((m, d₀), θ₀)))
local notation "UZ" => NestedRows.kernelFiber H
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "KZ" => (pZ : Z → M) *ᵖ K₀

set_option maxHeartbeats 1600000 in
/-- On the original marked base, the chosen comparison and its inverse are
smooth Hom sections. The same diffeomorphism acts by these two fiber maps. -/
theorem exists_original_material_kernel_hom_comparison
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
        ∀ z, Ψ.symm z = TotalSpace.mk' Q (E := UZ) z.proj ((S z.proj).symm z.snd) := by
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
  obtain ⟨S, Ψraw, hf, hi⟩ := exists_original_material_kernel_comparison
    (GM := GM) (GT := GT) (F := F) (V := V) H hH ho d₀ θ₀ g hdim
  let Ψ : Diffeomorph (ModelWithCorners.prod IZ 𝓘(ℝ, Q)) (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
      (TotalSpace Q UZ) (TotalSpace Q KZ) ∞ := Ψraw
  obtain ⟨hS, hSi⟩ := contMDiff_bundleEquiv_of_totalSpace_diffeomorph
    («I» := IZ) (F := Q) (G := Q) (U := UZ) (V := KZ) S Ψ hf hi
  exact ⟨S, hS, hSi, Ψ, hf, hi⟩

end CriticalEmbedding.NewBatch05
