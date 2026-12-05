import CriticalEmbedding.Foundations.Phase1.BundleMetricProjection
import CriticalEmbedding.Foundations.Phase1.NestedKernel
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # The kernel of a pulled-back row and the pullback of its kernel -/

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

open Phase1

variable {EA HA A EB HB B : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] [TopologicalSpace A] [ChartedSpace HA A]
  {IA : ModelWithCorners ℝ EA HA} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B]
  {IB : ModelWithCorners ℝ EB HB}

section Parameters

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : A → Type*} [∀ a, TopologicalSpace (E a)] [∀ a, Nonempty (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [TopologicalSpace Y] [ChartedSpace HY Y] (J : ModelWithCorners ℝ EY HY)

private local instance atlasPullbackFiberBundle (f : ContMDiffMap IB IA B A ∞) :
    FiberBundle F ((f : B → A) *ᵖ E) :=
  FiberBundle.pullback (B' := B) (F := F) (E := E) f

/-- A parameterized vector in the pullback is smooth exactly when its base
point in the new base and its lift to the original total space are smooth. -/
theorem contMDiff_into_pullback_iff (f : ContMDiffMap IB IA B A ∞)
    (p : Y → TotalSpace F ((f : B → A) *ᵖ E)) :
    ContMDiff J (IB.prod 𝓘(ℝ, F)) ∞ p ↔
      ContMDiff J IB ∞ (fun y => (p y).proj) ∧
      ContMDiff J (IA.prod 𝓘(ℝ, F)) ∞ (fun y => Pullback.lift (f : B → A) (p y)) := by
  constructor
  · intro hp
    refine ⟨fun y => (contMDiffAt_totalSpace.mp (hp y)).1, ?_⟩
    intro y
    obtain ⟨hb, hv⟩ := contMDiffAt_totalSpace.mp (hp y)
    exact contMDiffAt_totalSpace.mpr ⟨(f.contMDiff _).comp y hb, hv⟩
  · rintro ⟨hb, hv⟩ y
    exact contMDiffAt_totalSpace.mpr ⟨hb y, (contMDiffAt_totalSpace.mp (hv y)).2⟩

end Parameters

section Kernel

set_option backward.isDefEq.respectTransparency false

attribute [local instance] atlasPullbackFiberBundle

variable (S W : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (V T : A → Type*) [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V IA] [ContMDiffVectorBundle ∞ W T IA]
  (L : (a : A) → V a →L[ℝ] T a)
  (hL : ContMDiff IA (IA.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun a => TotalSpace.mk' (S →L[ℝ] W) a (L a)))
  (hs : ∀ a, Function.Surjective (L a)) (f : ContMDiffMap IB IA B A ∞)

private local instance atlasPullbackNormed {Z : A → Type*} [∀ x, NormedAddCommGroup (Z x)]
    (u : B → A) (b : B) : NormedAddCommGroup ((u *ᵖ Z) b) :=
  inferInstanceAs (NormedAddCommGroup (Z (u b)))

private local instance atlasPullbackSpace {Z : A → Type*} [∀ x, NormedAddCommGroup (Z x)]
    [∀ x, NormedSpace ℝ (Z x)] (u : B → A) (b : B) : NormedSpace ℝ ((u *ᵖ Z) b) :=
  inferInstanceAs (NormedSpace ℝ (Z (u b)))

local notation "Vf" => (f : B → A) *ᵖ V
local notation "Tf" => (f : B → A) *ᵖ T

private local instance nativeSourceBundle : FiberBundle S Vf :=
  FiberBundle.pullback (B' := B) (F := S) (E := V) f

private local instance nativeTargetBundle : FiberBundle W Tf :=
  FiberBundle.pullback (B' := B) (F := W) (E := T) f

private local instance nativeSourceVectorBundle : VectorBundle ℝ S Vf :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := S) (E := V) f

private local instance nativeTargetVectorBundle : VectorBundle ℝ W Tf :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := W) (E := T) f

private local instance nativeSourceSmoothBundle : ContMDiffVectorBundle ∞ S Vf IB :=
  ContMDiffVectorBundle.pullback S V IB f

private local instance nativeTargetSmoothBundle : ContMDiffVectorBundle ∞ W Tf IB :=
  ContMDiffVectorBundle.pullback W T IB f

private abbrev atlasPulledRow (b : B) : Vf b →L[ℝ] Tf b := L (f b)

local notation "Lf" => atlasPulledRow V T L f
local notation "hf" => contMDiff_pullback_bundle_row (F := V) (D := T) W L f hL
local notation "ho" => fun b => hs (f b)
local notation "K₀" => KernelAtlasModel S W
local notation "K₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ W))

private abbrev atlasKernel (a : A) : Type _ := (L a).ker
local notation "K" => atlasKernel V T L
local notation "Kf" => (f : B → A) *ᵖ K
private abbrev atlasPulledKernel (b : B) : Type _ := (Lf b).ker
local notation "N" => atlasPulledKernel V T L f

local notation "𝒜" => euclideanModelPrebundle (bundleKernelPrebundle S W IA V T L hL hs)
local notation "𝒟" => bundleKernelPrebundle S W IB Vf Tf Lf hf ho

/-- A common test for a parameterization of the true pulled-row kernel in
its native atlas and in the pullback of the original Euclidean kernel atlas. -/
theorem pullbackKernel_param_contMDiff_iff
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [TopologicalSpace Y] [ChartedSpace HY Y] (J : ModelWithCorners ℝ EY HY)
    (p : Y → TotalSpace K₀ N) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒟).totalSpaceTopology
    letI := (𝒟).toFiberBundle
    ContMDiff J (IB.prod 𝓘(ℝ, K₀)) ∞ p ↔
      ContMDiff J (IB.prod 𝓘(ℝ, K₂)) ∞
        (fun y => TotalSpace.mk' K₂ (E := Kf) (p y).proj (p y).snd) := by
  let _ := (𝒜).totalSpaceTopology
  let _ := (𝒜).toFiberBundle
  let _ := (𝒟).totalSpaceTopology
  let _ := (𝒟).toFiberBundle
  let v (y : Y) : TotalSpace S Vf := ⟨(p y).proj, (p y).snd.val⟩
  let k (y : Y) : TotalSpace K₂ Kf := ⟨(p y).proj, (p y).snd⟩
  have h₁ := bundleKernel_param_contMDiff_iff IB S W Vf Tf Lf hf ho J p
  have h₂ := contMDiff_into_pullback_iff (E := V) J f v
  have h₃ := euclideanKernel_param_contMDiff_iff IA S W V T L hL hs J
    (fun y => Pullback.lift (f : B → A) (k y))
  have h₄ := contMDiff_into_pullback_iff (E := K) J f k
  exact h₁.trans (h₂.trans ((and_congr_right fun _ => h₃.symm).trans h₄.symm))

/-- The native kernel of the pulled-back row is diffeomorphic to the
pullback of the original kernel. Both maps preserve the base and the vector. -/
def pullbackKernelDiffeomorph :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒟).totalSpaceTopology
    letI := (𝒟).toFiberBundle
    Diffeomorph (IB.prod 𝓘(ℝ, K₀)) (IB.prod 𝓘(ℝ, K₂))
      (TotalSpace K₀ N) (TotalSpace K₂ Kf) ∞ := by
  let _ := (𝒜).totalSpaceTopology
  let _ := (𝒜).toFiberBundle
  let _ := (𝒟).totalSpaceTopology
  let _ := (𝒟).toFiberBundle
  let e : TotalSpace K₀ N ≃ TotalSpace K₂ Kf :=
    ⟨fun p => ⟨p.proj, p.snd⟩, fun p => ⟨p.proj, p.snd⟩, fun _ => rfl, fun _ => rfl⟩
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (pullbackKernel_param_contMDiff_iff S W V T L hL hs f (IB.prod 𝓘(ℝ, K₀)) id).mp contMDiff_id
  · exact (pullbackKernel_param_contMDiff_iff S W V T L hL hs f (IB.prod 𝓘(ℝ, K₂)) e.symm).mpr contMDiff_id

theorem pullbackKernelDiffeomorph_apply (p : TotalSpace K₀ N) :
    pullbackKernelDiffeomorph S W V T L hL hs f p =
      TotalSpace.mk' K₂ (E := Kf) p.proj p.snd := rfl

theorem pullbackKernelDiffeomorph_symm_apply (p : TotalSpace K₂ Kf) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒟).totalSpaceTopology
    letI := (𝒟).toFiberBundle
    (pullbackKernelDiffeomorph S W V T L hL hs f).symm p =
      TotalSpace.mk' K₀ (E := N) p.proj p.snd := rfl

end Kernel

end CriticalEmbedding.NewBatch05
