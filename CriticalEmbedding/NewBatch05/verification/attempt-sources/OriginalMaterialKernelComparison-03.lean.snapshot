import CriticalEmbedding.NewBatch05.FixedMaterialKernelComparison
import CriticalEmbedding.NewBatch05.MaterialOrderTransport

/-! # The constructed material kernel comparison in the original parameter order -/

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

private local instance originalComparisonPullNorm (f : X → A) [∀ a, NormedAddCommGroup (V a)] (x : X) :
    NormedAddCommGroup ((f *ᵖ V) x) := inferInstanceAs (NormedAddCommGroup (V (f x)))

private local instance originalComparisonPullSpace (f : X → A) [∀ a, NormedAddCommGroup (V a)]
    [∀ a, NormedSpace ℝ (V a)] (x : X) : NormedSpace ℝ ((f *ᵖ V) x) :=
  inferInstanceAs (NormedSpace ℝ (V (f x)))

variable {EA HA EX HX : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  [ChartedSpace HA A] {IA : ModelWithCorners ℝ EA HA}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}

private local instance originalComparisonPullFiber [TopologicalSpace F] [∀ a, TopologicalSpace (V a)]
    [∀ a, Nonempty (V a)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    (f : ContMDiffMap IX IA X A ∞) : FiberBundle F ((f : X → A) *ᵖ V) :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) f

end Instances

attribute [local instance] originalComparisonPullNorm originalComparisonPullSpace originalComparisonPullFiber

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
local notation "IA" => ModelWithCorners.prod IM IT
local notation "IB" => ModelWithCorners.prod IA (𝓡∂ 1)
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) IT

private local instance originalComparisonProductChart : ChartedSpace (GM × GT) A := prodChartedSpace GM M GT Θ

private abbrev originalComparisonMaterialProjection : ContMDiffMap IA IM A M ∞ :=
  ⟨Prod.fst, contMDiff_fst⟩

private abbrev originalComparisonPulseProjection : ContMDiffMap IB IA B A ∞ := ⟨Prod.fst, contMDiff_fst⟩

private abbrev originalComparisonProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "p" => originalComparisonMaterialProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "s" => originalComparisonPulseProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "pZ" => originalComparisonProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (p : A → M) *ᵖ V
local notation "VB" => (s : B → A) *ᵖ VA

private local instance originalComparisonOriginalFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance originalComparisonOriginalVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

private local instance originalComparisonReferenceFiber : FiberBundle F VA :=
  FiberBundle.pullback (B' := A) (F := F) (E := V) p

private local instance originalComparisonReferenceVector : VectorBundle ℝ F VA :=
  VectorBundle.pullback (B' := A) (𝕜 := ℝ) (F := F) (E := V) p

private local instance originalComparisonMovingFiber : FiberBundle F VB :=
  FiberBundle.pullback (B' := B) (F := F) (E := VA) s

private local instance originalComparisonMovingVector : VectorBundle ℝ F VB :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := F) (E := VA) s

variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "HZ" => fun z => VZ z →L[ℝ] (Bundle.Trivial Z W) z
local notation "HA" => fun a => VA a →L[ℝ] (Bundle.Trivial A W) a
local notation "HB" => fun b => VB b →L[ℝ] (Bundle.Trivial B W) b
local notation "HM" => fun m => V m →L[ℝ] (Bundle.Trivial M W) m

private abbrev originalComparisonRowSmooth (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := HZ) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : originalComparisonRowSmooth (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev originalComparisonBaseRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
private abbrev originalComparisonReferenceRow (a : A) : VA a →L[ℝ] W := H ((a.1, d₀), θ₀)
private abbrev originalComparisonMovingRow (b : B) : VB b →L[ℝ] W := H ((b.1.1, b.2), b.1.2)

local notation "L₀" => originalComparisonBaseRow H d₀ θ₀
local notation "R" => originalComparisonReferenceRow (GM := GM) (GT := GT) H d₀ θ₀
local notation "Hm" => originalComparisonMovingRow (GM := GM) (GT := GT) H

include hH in
private theorem originalComparisonMaterialRows_smooth :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := HM) m (L₀ m)) ∧
    ContMDiff IA (ModelWithCorners.prod IA 𝓘(ℝ, FW)) ∞
      (fun a => TotalSpace.mk' FW (E := HA) a (R a)) ∧
    ContMDiff IB (ModelWithCorners.prod IB 𝓘(ℝ, FW)) ∞
      (fun b => TotalSpace.mk' FW (E := HB) b (Hm b)) := by
  exact contMDiff_material_fixed_mark_rows (F := F) (V := V)
    («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) H hH d₀ θ₀

local notation "hr" => originalComparisonMaterialRows_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀
local notation "honto" => material_fixed_mark_rows_surjective (V := V) («W» := W) (fun z => H z) ho d₀ θ₀

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]

private local instance originalComparisonOriginalSmooth : ContMDiffVectorBundle ∞ F VZ IZ :=
  ContMDiffVectorBundle.pullback F V IZ pZ

private local instance originalComparisonReferenceSmooth : ContMDiffVectorBundle ∞ F VA IA :=
  ContMDiffVectorBundle.pullback F V IA p

private local instance originalComparisonMovingSmooth : ContMDiffVectorBundle ∞ F VB IB :=
  ContMDiffVectorBundle.pullback F VA IB s

variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]

private local instance originalComparisonProductManifold : IsManifold IA ∞ A := by
  exact IsManifold.prod («I» := IM) (I' := IT) (n := ∞) M Θ

local notation "AM" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IB VB (Bundle.Trivial B W) Hm (And.right (And.right hr)) (And.right (And.right honto)))
local notation "A₀" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀ (And.left hr) (And.left honto))
local notation "AR" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IA VA (Bundle.Trivial A W) R (And.left (And.right hr)) (And.left (And.right honto)))
local notation "U" => NestedRows.kernelFiber Hm
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "Kf" => (ContMDiffMap.comp p s : B → M) *ᵖ K₀
local notation "Kt" => (s : B → A) *ᵖ ((p : A → M) *ᵖ K₀)


local notation "AZ" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "UZ" => NestedRows.kernelFiber H
local notation "KZ" => (pZ : Z → M) *ᵖ K₀

set_option maxHeartbeats 1600000 in
/-- One selected smooth fiberwise linear comparison, in the original
parameter order and the genuine fixed material-kernel pullback atlas. -/
theorem exists_original_material_kernel_comparison
    (g : ContMDiffRiemannianMetric IM ∞ F V)
    (hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q) :
    let originalAtlas := AZ
    let materialAtlas := A₀
    letI : TopologicalSpace (TotalSpace Q UZ) := originalAtlas.totalSpaceTopology
    letI : FiberBundle Q UZ := originalAtlas.toFiberBundle
    letI : TopologicalSpace (TotalSpace Q K₀) := materialAtlas.totalSpaceTopology
    letI : FiberBundle Q K₀ := materialAtlas.toFiberBundle
    ∃ S : (z : Z) → UZ z ≃L[ℝ] K₀ z.1.1,
      ∃ Ψ : Diffeomorph (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
          (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
          (TotalSpace Q UZ) (TotalSpace Q KZ) ∞,
        (∀ z, Ψ z = TotalSpace.mk' Q (E := KZ) z.proj (S z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' Q (E := UZ) z.proj ((S z.proj).symm z.snd) := by
  let originalAtlas := AZ
  let materialAtlas := A₀
  let movingAtlas := AM
  let _ : TopologicalSpace (TotalSpace Q UZ) := originalAtlas.totalSpaceTopology
  let _ : FiberBundle Q UZ := originalAtlas.toFiberBundle
  let _ : TopologicalSpace (TotalSpace Q K₀) := materialAtlas.totalSpaceTopology
  let _ : FiberBundle Q K₀ := materialAtlas.toFiberBundle
  let _ : TopologicalSpace (TotalSpace Q U) := movingAtlas.totalSpaceTopology
  let _ : FiberBundle Q U := movingAtlas.toFiberBundle
  let _ : FiberBundle Q ((p : A → M) *ᵖ K₀) :=
    FiberBundle.pullback (B' := A) (F := Q) (E := K₀) p
  let _ : FiberBundle Q Kt :=
    FiberBundle.pullback (B' := B) (F := Q) (E := (p : A → M) *ᵖ K₀) s
  let _ : FiberBundle Q Kf :=
    FiberBundle.pullback (B' := B) (F := Q) (E := K₀) (ContMDiffMap.comp p s)
  obtain ⟨S, Ψraw, hΨ, hΨi⟩ := exists_fixed_material_kernel_comparison
    (GM := GM) (GT := GT) (M := M) (Θ := Θ) (F := F) (V := V)
    H hH ho d₀ θ₀ g hdim
  let Ψnative : Diffeomorph
      (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, GM × GT) (𝓡∂ 1)) 𝓘(ℝ, Q))
      (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, GM × GT) (𝓡∂ 1)) 𝓘(ℝ, Q))
      (TotalSpace Q U) (TotalSpace Q Kf) ∞ := Ψraw
  have hTot := congrArg
    (fun K : ModelWithCorners ℝ (GM × GT) (GM × GT) =>
      ModelWithCorners.prod (ModelWithCorners.prod K (𝓡∂ 1)) 𝓘(ℝ, Q))
    (modelWithCornersSelf_prod (𝕜 := ℝ) (E := GM) (F := GT))
  let Ψ : Diffeomorph ((IB).prod 𝓘(ℝ, Q)) ((IB).prod 𝓘(ℝ, Q))
      (TotalSpace Q U) (TotalSpace Q Kf) ∞ := {
    toEquiv := Ψnative.toEquiv
    contMDiff_toFun := by simpa only [hTot] using Ψnative.contMDiff_toFun
    contMDiff_invFun := by simpa only [hTot] using Ψnative.contMDiff_invFun }
  let Ksigma : Diffeomorph ((IZ).prod 𝓘(ℝ, Q)) ((IB).prod 𝓘(ℝ, Q))
      (TotalSpace Q UZ) (TotalSpace Q U) ∞ :=
    materialOrderKernelDiffeomorph
      («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) F W V H hH ho
  let Cambient : Diffeomorph ((IZ).prod 𝓘(ℝ, Q)) ((IB).prod 𝓘(ℝ, Q))
      (TotalSpace Q KZ) (TotalSpace Q Kt) ∞ :=
    materialOrderAmbientDiffeomorph
      (M := M) (D := I) (Θ := Θ) («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) Q K₀
  let Ccompose : Diffeomorph ((IB).prod 𝓘(ℝ, Q)) ((IB).prod 𝓘(ℝ, Q))
      (TotalSpace Q Kt) (TotalSpace Q Kf) ∞ := pullbackCompositionDiffeomorph Q K₀ p s
  let C₀ : Diffeomorph ((IZ).prod 𝓘(ℝ, Q)) ((IB).prod 𝓘(ℝ, Q))
      (TotalSpace Q KZ) (TotalSpace Q Kf) ∞ := Cambient.trans Ccompose
  let S₀ (z : Z) : UZ z ≃L[ℝ] K₀ z.1.1 := S ((z.1.1,z.2),z.1.2)
  refine ⟨S₀, Ksigma.trans (Ψ.trans C₀.symm), ?_, ?_⟩
  · intro z
    exact congrArg (fun w => C₀.symm w) (hΨ (Ksigma z))
  · intro z
    exact congrArg (fun w => Ksigma.symm w) (hΨi (C₀ z))

#print axioms exists_original_material_kernel_comparison

end CriticalEmbedding.NewBatch05

