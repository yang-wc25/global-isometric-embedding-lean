import CriticalEmbedding.NewBatch05.IteratedMaterialKernelPullback
import CriticalEmbedding.NewBatch05.SmoothHeldKernelComparison

/-! # The moving full kernel and the kernel fixed at both material marks -/

noncomputable section

open Bundle Manifold
open scoped ContDiff unitInterval

namespace CriticalEmbedding.NewBatch05

open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Instances

variable {A X F : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {V : A → Type*}

private local instance fixedPullNorm (f : X → A) [∀ a, NormedAddCommGroup (V a)] (x : X) :
    NormedAddCommGroup ((f *ᵖ V) x) := inferInstanceAs (NormedAddCommGroup (V (f x)))

private local instance fixedPullSpace (f : X → A) [∀ a, NormedAddCommGroup (V a)]
    [∀ a, NormedSpace ℝ (V a)] (x : X) : NormedSpace ℝ ((f *ᵖ V) x) :=
  inferInstanceAs (NormedSpace ℝ (V (f x)))

variable {EA HA EX HX : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  [ChartedSpace HA A] {IA : ModelWithCorners ℝ EA HA}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}

private local instance fixedPullFiber [TopologicalSpace F] [∀ a, TopologicalSpace (V a)]
    [∀ a, Nonempty (V a)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    (f : ContMDiffMap IX IA X A ∞) : FiberBundle F ((f : X → A) *ᵖ V) :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) f

end Instances

attribute [local instance] fixedPullNorm fixedPullSpace fixedPullFiber

variable {GM GT M Θ F : Type*} [NormedAddCommGroup GM] [NormedSpace ℝ GM]
  [TopologicalSpace M] [ChartedSpace GM M]
  [NormedAddCommGroup GT] [NormedSpace ℝ GT] [TopologicalSpace Θ] [ChartedSpace GT Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : M → Type*}
  [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

local notation "A" => M × Θ
local notation "B" => (M × Θ) × I
local notation "Z" => (M × I) × Θ
local notation "IM" => 𝓘(ℝ, GM)
local notation "IT" => 𝓘(ℝ, GT)
local notation "IA" => 𝓘(ℝ, GM × GT)
local notation "IB" => ModelWithCorners.prod IA (𝓡∂ 1)
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) IT

private local instance fixedProductChart : ChartedSpace (GM × GT) A := prodChartedSpace GM M GT Θ

private abbrev fixedMaterialProjection : ContMDiffMap IA IM A M ∞ :=
  ⟨Prod.fst, by rw [modelWithCornersSelf_prod]; exact contMDiff_fst⟩

private abbrev fixedPulseProjection : ContMDiffMap IB IA B A ∞ := ⟨Prod.fst, contMDiff_fst⟩

private abbrev originalMaterialProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "p" => fixedMaterialProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "s" => fixedPulseProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "pZ" => originalMaterialProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (p : A → M) *ᵖ V
local notation "VB" => (s : B → A) *ᵖ VA

private local instance fixedOriginalFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance fixedOriginalVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

private local instance fixedReferenceFiber : FiberBundle F VA :=
  FiberBundle.pullback (B' := A) (F := F) (E := V) p

private local instance fixedReferenceVector : VectorBundle ℝ F VA :=
  VectorBundle.pullback (B' := A) (𝕜 := ℝ) (F := F) (E := V) p

private local instance fixedMovingFiber : FiberBundle F VB :=
  FiberBundle.pullback (B' := B) (F := F) (E := VA) s

private local instance fixedMovingVector : VectorBundle ℝ F VB :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := F) (E := VA) s

variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "HZ" => fun z => VZ z →L[ℝ] (Bundle.Trivial Z W) z
local notation "HA" => fun a => VA a →L[ℝ] (Bundle.Trivial A W) a
local notation "HB" => fun b => VB b →L[ℝ] (Bundle.Trivial B W) b
local notation "HM" => fun m => V m →L[ℝ] (Bundle.Trivial M W) m

private abbrev originalMaterialRowSmooth (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := HZ) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : originalMaterialRowSmooth (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev fixedBaseRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
private abbrev fixedReferenceRow (a : A) : VA a →L[ℝ] W := H ((a.1, d₀), θ₀)
private abbrev reorderedMovingRow (b : B) : VB b →L[ℝ] W := H ((b.1.1, b.2), b.1.2)

local notation "L₀" => fixedBaseRow H d₀ θ₀
local notation "R" => fixedReferenceRow (GM := GM) (GT := GT) H d₀ θ₀
local notation "Hm" => reorderedMovingRow (GM := GM) (GT := GT) H

include hH in
private theorem fixedMaterialRows_smooth :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := HM) m (L₀ m)) ∧
    ContMDiff IA (ModelWithCorners.prod IA 𝓘(ℝ, FW)) ∞
      (fun a => TotalSpace.mk' FW (E := HA) a (R a)) ∧
    ContMDiff IB (ModelWithCorners.prod IB 𝓘(ℝ, FW)) ∞
      (fun b => TotalSpace.mk' FW (E := HB) b (Hm b)) := by
  obtain ⟨h₀, hR, hm⟩ := contMDiff_material_fixed_mark_rows (F := F) (V := V)
    («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) H hH d₀ θ₀
  exact ⟨h₀, by simpa only [modelWithCornersSelf_prod (𝕜 := ℝ) (E := GM) (F := GT)] using hR,
    by simpa only [modelWithCornersSelf_prod (𝕜 := ℝ) (E := GM) (F := GT)] using hm⟩

local notation "hr" => fixedMaterialRows_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀
local notation "honto" => material_fixed_mark_rows_surjective (V := V) («W» := W) (fun z => H z) ho d₀ θ₀

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]

private local instance fixedReferenceSmooth : ContMDiffVectorBundle ∞ F VA IA :=
  ContMDiffVectorBundle.pullback F V IA p

private local instance fixedMovingSmooth : ContMDiffVectorBundle ∞ F VB IB :=
  ContMDiffVectorBundle.pullback F VA IB s

variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]

private local instance fixedProductManifold : IsManifold IA ∞ A := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod («I» := IM) (I' := IT) (n := ∞) M Θ

local notation "AM" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IB VB (Bundle.Trivial B W) Hm (And.right (And.right hr)) (And.right (And.right honto)))
local notation "A₀" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀ (And.left hr) (And.left honto))
local notation "AR" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IA VA (Bundle.Trivial A W) R (And.left (And.right hr)) (And.left (And.right honto)))
local notation "U" => NestedRows.kernelFiber Hm
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "PN" => (s : B → A) *ᵖ (NestedRows.kernelFiber R)
local notation "Kf" => (ContMDiffMap.comp p s : B → M) *ᵖ K₀

set_option maxHeartbeats 1600000 in
/-- The full moving kernel admits a smooth fiberwise linear comparison
to the material kernel selected by the same fixed pulse and angle. -/
theorem exists_fixed_material_kernel_comparison
    (g : ContMDiffRiemannianMetric IM ∞ F V)
    (hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q) :
    let movingAtlas := AM
    let materialAtlas := A₀
    letI := movingAtlas.totalSpaceTopology
    letI := movingAtlas.toFiberBundle
    letI := materialAtlas.totalSpaceTopology
    letI := materialAtlas.toFiberBundle
    ∃ S : (b : B) → U b ≃L[ℝ] K₀ b.1.1,
      ∃ Ψ : Diffeomorph (ModelWithCorners.prod IB 𝓘(ℝ, Q)) (ModelWithCorners.prod IB 𝓘(ℝ, Q))
          (TotalSpace Q U) (TotalSpace Q Kf) ∞,
        (∀ z, Ψ z = TotalSpace.mk' Q (E := Kf) z.proj (S z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' Q (E := U) z.proj ((S z.proj).symm z.snd) := by
  let movingAtlas := AM
  let materialAtlas := A₀
  let referenceAtlas := AR
  let _ := movingAtlas.totalSpaceTopology
  let _ := movingAtlas.toFiberBundle
  let _ := materialAtlas.totalSpaceTopology
  let _ := materialAtlas.toFiberBundle
  let _ := referenceAtlas.totalSpaceTopology
  let _ := referenceAtlas.toFiberBundle
  let _ : FiberBundle Q PN := FiberBundle.pullback (B' := B) (F := Q)
    (E := NestedRows.kernelFiber R) s
  let gA : ContMDiffRiemannianMetric IA ∞ F VA := pullbackRiemannianMetric g p
  have hd : Module.finrank ℝ (GM × GT) < Module.finrank ℝ F - q := by
    simpa only [Module.finrank_prod] using hdim
  obtain ⟨S, _, _, Ψ, hΨ, hΨi⟩ := exists_smooth_held_kernel_comparison
    (G := GM × GT) (F := F) (E := VA) gA Hm R (hr).2.2 (hr).2.1 (honto).2.2 (honto).2.1 hd
  let Ψ₀ : Diffeomorph (ModelWithCorners.prod IB 𝓘(ℝ, Q)) (ModelWithCorners.prod IB 𝓘(ℝ, Q))
      (TotalSpace Q U) (TotalSpace Q PN) ∞ := Ψ
  let J : Diffeomorph (ModelWithCorners.prod IB 𝓘(ℝ, Q)) (ModelWithCorners.prod IB 𝓘(ℝ, Q))
      (TotalSpace Q PN) (TotalSpace Q Kf) ∞ :=
    iteratedMaterialKernelPullbackDiffeomorph F W V L₀ (hr).1 (honto).1 p s
  refine ⟨S, Ψ₀.trans J, ?_, ?_⟩
  · intro z
    exact congrArg (fun x => J x) (hΨ z)
  · intro z
    exact hΨi (J.symm z)

end CriticalEmbedding.NewBatch05
