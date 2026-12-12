import CriticalEmbedding.NewBatch05.OriginalMaterialKernelHom
import CriticalEmbedding.NewBatch05.MetricKernelExtension
import CriticalEmbedding.NewBatch05.CompactMetricFloor

/-! Integrate the physical marked kernel comparison, its prescribed metric
extension, and a single restricted-adjoint lower bound on the entire original parameter space. -/

noncomputable section

open Bundle Manifold
open scoped ContDiff unitInterval

namespace CriticalEmbedding.NewBatch05.ChecksMaterialFloor

open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section MaterialFloor

private local instance floorMaterialPullNorm {A B : Type*} {E : A → Type*}
    [∀ a, NormedAddCommGroup (E a)] (f : B → A) (b : B) : NormedAddCommGroup ((f *ᵖ E) b) :=
  inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance floorMaterialPullSpace {A B : Type*} {E : A → Type*}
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

private abbrev floorMaterialProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "pZ" => floorMaterialProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V

private local instance floorMaterialSourceFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance floorMaterialSourceVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E : M → Type*} [∀ m, TopologicalSpace (E m)] [∀ m, AddCommGroup (E m)]
  [∀ m, Module ℝ (E m)] [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul ℝ (E m)]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]

local notation "EZ" => (pZ : Z → M) *ᵖ E

private local instance floorTargetAdd (z : (M × I) × Θ) : AddCommGroup (EZ z) :=
  inferInstanceAs (AddCommGroup (E z.1.1))

private local instance floorTargetModule (z : (M × I) × Θ) : Module ℝ (EZ z) :=
  inferInstanceAs (Module ℝ (E z.1.1))

private local instance floorTargetTopologicalAdd (z : (M × I) × Θ) : IsTopologicalAddGroup (EZ z) :=
  inferInstanceAs (IsTopologicalAddGroup (E z.1.1))

private local instance floorTargetSMul (z : (M × I) × Θ) : ContinuousSMul ℝ (EZ z) :=
  inferInstanceAs (ContinuousSMul ℝ (E z.1.1))

private local instance floorTargetFiber : FiberBundle G EZ :=
  FiberBundle.pullback (B' := Z) (F := G) (E := E) pZ

private local instance floorTargetVector : VectorBundle ℝ G EZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := G) (E := E) pZ

variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "QQ" => Q →L[ℝ] Q

private abbrev floorMaterialRowRegular (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := fun t => VZ t →L[ℝ] (Bundle.Trivial Z W) t) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : floorMaterialRowRegular (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev floorMaterialFixedRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
local notation "L₀" => floorMaterialFixedRow H d₀ θ₀

include hH in
private theorem floorMaterialFixedRow_smooth :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := fun t => V t →L[ℝ] (Bundle.Trivial M W) t) m (L₀ m)) :=
  (contMDiff_material_fixed_mark_rows (F := F) (V := V) («IM» := IM) (ID := 𝓡∂ 1)
    («IT» := IT) H hH d₀ θ₀).1

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]

private local instance floorMaterialSourceSmooth : ContMDiffVectorBundle ∞ F VZ IZ :=
  ContMDiffVectorBundle.pullback F V IZ pZ

variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]

local notation "AZ" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "A₀" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀
    (floorMaterialFixedRow_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀)
    (fun m => ho ((m, d₀), θ₀)))
local notation "UZ" => NestedRows.kernelFiber H
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "KZ" => (pZ : Z → M) *ᵖ K₀

local notation "QG" => Q →L[ℝ] G
local notation "CZ" => ModelWithCorners.prod IZ 𝓘(ℝ, Q)

private abbrev floorPulseMetric (g : ContMDiffRiemannianMetric IM ∞ F V) :
    ContMDiffRiemannianMetric IZ ∞ F VZ := pullbackRiemannianMetric g pZ

private abbrev floorProjection (g : ContMDiffRiemannianMetric IM ∞ F V) (z : Z) :
    VZ z →L[ℝ] (H z).ker :=
  (bundleMetricProjection (floorPulseMetric (GT := GT) (Θ := Θ) g) W (D := Bundle.Trivial Z W) H z).codRestrict
    (H z).ker (bundleMetricProjection_mem (floorPulseMetric (GT := GT) (Θ := Θ) g) W
      (D := Bundle.Trivial Z W) H z (ho z))

set_option maxHeartbeats 2400000 in
/-- For every given material row, one original comparison and projection
define its ambient extension. Its restricted adjoint pairs in the prescribed
metrics, and for a smooth onto row one positive floor holds on all marks. -/
theorem original_material_extension_with_uniform_floor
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
    let Pker : (z : Z) → VZ z →L[ℝ] (H z).ker := floorProjection (GM := GM) (GT := GT) (F := F) (V := V) H ho g
    ∃ S : (z : Z) → UZ z ≃L[ℝ] KZ z,
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QQ)) ∞
        (fun z => TotalSpace.mk' QQ (E := fun t => UZ t →L[ℝ] KZ t) z (S z).toContinuousLinearMap) ∧
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QQ)) ∞
        (fun z => TotalSpace.mk' QQ (E := fun t => KZ t →L[ℝ] UZ t) z (S z).symm.toContinuousLinearMap) ∧
      ∃ Ψ : Diffeomorph CZ CZ (TotalSpace Q UZ) (TotalSpace Q KZ) ∞,
        (∀ u, Ψ u = TotalSpace.mk' Q (E := KZ) u.proj (S u.proj u.snd)) ∧
        (∀ v, Ψ.symm v = TotalSpace.mk' Q (E := UZ) v.proj ((S v.proj).symm v.snd)) ∧
        ∀ R : (m : M) → K₀ m →L[ℝ] E m,
          let T (z : Z) : UZ z →L[ℝ] EZ z := (R (pZ z)).comp (S z).toContinuousLinearMap
          let A (z : Z) : VZ z →L[ℝ] EZ z := (T z).comp (Pker z)
          ∀ gE : ContinuousRiemannianMetric G EZ,
            ∃ D : (z : Z) → EZ z →L[ℝ] (H z).ker,
              (∀ (z : Z) (y : EZ z) (w : (H z).ker),
                g.inner (pZ z) (D z y).val w.val = gE.inner z y (A z w.val)) ∧
              (ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, QG)) ∞
                  (fun m => TotalSpace.mk' QG (E := fun t => K₀ t →L[ℝ] E t) m (R m)) →
                (∀ m, Function.Surjective (R m)) →
                  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, F →L[ℝ] G)) ∞
                    (fun z => TotalSpace.mk' (F →L[ℝ] G) (E := fun t => VZ t →L[ℝ] EZ t) z (A z)) ∧
                  (∀ (z : Z) (w : UZ z), A z w.val = R (pZ z) (S z w)) ∧
                  ∃ κ : ℝ, 0 < κ ∧ ∀ (z : Z) (y : EZ z),
                    κ * Real.sqrt (gE.inner z y y) ≤
                      Real.sqrt (g.inner (pZ z) (D z y).val (D z y).val)) := by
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
  refine ⟨S, hS, hSi, Ψ, hf, hi, ?_⟩
  intro R
  dsimp only
  intro gE
  let gZ : ContMDiffRiemannianMetric IZ ∞ F VZ := floorPulseMetric g
  let Pker : (z : Z) → VZ z →L[ℝ] (H z).ker := floorProjection (GM := GM) (GT := GT) (F := F) (V := V) H ho g
  let T (z : Z) : UZ z →L[ℝ] EZ z := (R (pZ z)).comp (S z).toContinuousLinearMap
  let A (z : Z) : VZ z →L[ℝ] EZ z := (T z).comp (Pker z)
  obtain ⟨D, hpair, hfloor⟩ := exists_compact_prescribed_metric_kernel_adjoint_floor
    (P := M × I) (K := Θ) (S := F) (T := W) («R» := G) (V := VZ) («W» := Bundle.Trivial Z W)
    (E := EZ) gZ.toContinuousRiemannianMetric gE H A
  refine ⟨D, hpair, ?_⟩
  intro hR honto
  let bZ := bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho
  let b₀ := bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀
    (floorMaterialFixedRow_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀)
    (fun m => ho ((m, d₀), θ₀))
  let _ := bundleKernelPrebundle_isContMDiff F W IZ VZ (Bundle.Trivial Z W) H hH ho
  let _ := euclideanModelPrebundle_isContMDiff IZ bZ (k := ∞)
  let _ : ContMDiffVectorBundle ∞ Q UZ IZ := originalAtlas.contMDiffVectorBundle (n := ∞) IZ
  let _ := bundleKernelPrebundle_isContMDiff F W IM V (Bundle.Trivial M W) L₀
    (floorMaterialFixedRow_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀)
    (fun m => ho ((m, d₀), θ₀))
  let _ := euclideanModelPrebundle_isContMDiff IM b₀ (k := ∞)
  let _ : ContMDiffVectorBundle ∞ Q K₀ IM := materialAtlas.contMDiffVectorBundle (n := ∞) IM
  have hpR := contMDiff_pullback_bundle_row (S := Q) (F := K₀) (D := E) G R pZ hR
  have hT := contMDiff_bundle_comp (S := Q) (T := Q) (U := G) (F := UZ) (D := KZ) (G := EZ)
    (fun z => (S z).toContinuousLinearMap) (fun z => R (pZ z)) hS hpR
  obtain ⟨hA, hres, _, hsurj⟩ := smooth_metric_kernel_extension
    («I» := IZ) (F := F) («W» := W) (G := G) (V := VZ) (D := Bundle.Trivial Z W) (E := EZ)
    gZ H hH ho T hT
  refine ⟨hA, ?_, ?_⟩
  · intro z w
    exact congrArg (fun L : UZ z →L[ℝ] EZ z => L w) (hres z)
  · exact hfloor hH.continuous hA.continuous
      (fun z => ⟨ho z, hsurj (fun t => (honto (pZ t)).comp (S t).surjective) z⟩)

end MaterialFloor

#print axioms exists_compact_prescribed_metric_kernel_adjoint_floor
#print axioms original_material_extension_with_uniform_floor

end CriticalEmbedding.NewBatch05.ChecksMaterialFloor
