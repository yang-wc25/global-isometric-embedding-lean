import CriticalEmbedding.NewBatch05.MaterialKernelPullback

/-! # The fixed material kernel along two base maps -/

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

open Phase1

set_option autoImplicit false

variable {EM HM M EX HX X : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [TopologicalSpace X] [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}

private local instance iteratedPullbackBundle {F : Type*} [TopologicalSpace F]
    {V : M → Type*} [∀ m, TopologicalSpace (V m)] [∀ m, Nonempty (V m)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] (p : ContMDiffMap IX IM X M ∞) :
    FiberBundle F ((p : X → M) *ᵖ V) :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p

section Kernel

set_option backward.isDefEq.respectTransparency false

variable (F W : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V : M → Type*) [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IM]
  (L : (m : M) → V m →L[ℝ] W)
  (hL : ContMDiff IM (IM.prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun m =>
    TotalSpace.mk' (F →L[ℝ] W) (E := fun b => V b →L[ℝ] (Bundle.Trivial M W) b) m (L m)))
  (ho : ∀ m, Function.Surjective (L m)) (p : ContMDiffMap IX IM X M ∞)

local notation "PV" => (p : X → M) *ᵖ V
local notation "TM" => Bundle.Trivial M W
local notation "TX" => Bundle.Trivial X W
local notation "K₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))

private local instance iteratedRowNorm (x : X) : NormedAddCommGroup (PV x) :=
  inferInstanceAs (NormedAddCommGroup (V (p x)))

private local instance iteratedRowSpace (x : X) : NormedSpace ℝ (PV x) :=
  inferInstanceAs (NormedSpace ℝ (V (p x)))

private local instance iteratedRowSourceBundle : FiberBundle F PV :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p

private local instance iteratedRowVector : VectorBundle ℝ F PV :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := F) (E := V) p

private local instance iteratedRowSmooth : ContMDiffVectorBundle ∞ F PV IX :=
  ContMDiffVectorBundle.pullback F V IX p

private abbrev iteratedPulledRow (x : X) : PV x →L[ℝ] TX x := L (p x)

local notation "Lp" => iteratedPulledRow W V L p

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IM] in
include hL in
private theorem iteratedPulledRow_smooth :
    ContMDiff IX (IX.prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun x =>
      TotalSpace.mk' (F →L[ℝ] W) (E := fun b => PV b →L[ℝ] TX b) x (Lp x)) :=
  (contMDiff_pullback_row_iff_material_lift (F := F) (V := V) IX p id Lp).mpr
    ⟨contMDiff_id, hL.comp p.contMDiff⟩

local notation "hLp" => iteratedPulledRow_smooth F W V L hL p
local notation "Ak" => euclideanModelPrebundle (bundleKernelPrebundle F W IM V TM L hL ho)
local notation "Ax" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IX PV TX Lp hLp (fun x => ho (p x)))
private abbrev iteratedFixedKernel (m : M) : Type _ := (L m).ker
private abbrev iteratedPulledKernel (x : X) : Type _ := (Lp x).ker
local notation "K" => iteratedFixedKernel W V L
local notation "N" => iteratedPulledKernel W V L p

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B] {IB : ModelWithCorners ℝ EB HB}
  (s : ContMDiffMap IB IX B X ∞)

local notation "SN" => (s : B → X) *ᵖ N
local notation "PK" => (p : X → M) *ᵖ K
local notation "CK" => (p.comp s : B → M) *ᵖ K

/-- Transport the kernel smoothness test along the second base map.
Both parameterizations use the original material vector. -/
theorem iteratedMaterialKernelPullback_param_contMDiff_iff
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [TopologicalSpace Y] [ChartedSpace HY Y] (J : ModelWithCorners ℝ EY HY)
    (u : Y → TotalSpace K₂ SN) :
    letI := (Ak).totalSpaceTopology
    letI := (Ak).toFiberBundle
    letI := (Ax).totalSpaceTopology
    letI := (Ax).toFiberBundle
    ContMDiff J (IB.prod 𝓘(ℝ, K₂)) ∞ u ↔
      ContMDiff J (IB.prod 𝓘(ℝ, K₂)) ∞
        (fun y => TotalSpace.mk' K₂ (E := CK) (u y).proj (u y).snd) := by
  let _ := (Ak).totalSpaceTopology
  let _ := (Ak).toFiberBundle
  let _ := (Ax).totalSpaceTopology
  let _ := (Ax).toFiberBundle
  let v (y : Y) : TotalSpace K₂ N := Pullback.lift (s : B → X) (u y)
  let k (y : Y) : TotalSpace K₂ PK := ⟨s (u y).proj, (u y).snd⟩
  let w (y : Y) : TotalSpace K₂ CK := ⟨(u y).proj, (u y).snd⟩
  have hs := contMDiff_into_pullback_iff (E := N) J s u
  have hm := materialKernelPullback_param_contMDiff_iff F W V L hL ho p J v
  have hp := contMDiff_into_pullback_iff (E := K) J p k
  have hc := contMDiff_into_pullback_iff (E := K) J (p.comp s) w
  constructor
  · intro hu
    obtain ⟨hb, hv⟩ := hs.mp hu
    exact hc.mpr ⟨hb, (hp.mp (hm.mp hv)).2⟩
  · intro hw
    obtain ⟨hb, hv⟩ := hc.mp hw
    exact hs.mpr ⟨hb, hm.mpr (hp.mpr ⟨s.contMDiff.comp hb, hv⟩)⟩

/-- Identify the pullback of the native kernel over the intermediate base
with the fixed material kernel pulled back along the composite. -/
def iteratedMaterialKernelPullbackDiffeomorph :
    letI := (Ak).totalSpaceTopology
    letI := (Ak).toFiberBundle
    letI := (Ax).totalSpaceTopology
    letI := (Ax).toFiberBundle
    Diffeomorph (IB.prod 𝓘(ℝ, K₂)) (IB.prod 𝓘(ℝ, K₂))
      (TotalSpace K₂ SN) (TotalSpace K₂ CK) ∞ := by
  let _ := (Ak).totalSpaceTopology
  let _ := (Ak).toFiberBundle
  let _ := (Ax).totalSpaceTopology
  let _ := (Ax).toFiberBundle
  let e : TotalSpace K₂ SN ≃ TotalSpace K₂ CK :=
    ⟨fun u => ⟨u.proj, u.snd⟩, fun u => ⟨u.proj, u.snd⟩, fun _ => rfl, fun _ => rfl⟩
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (iteratedMaterialKernelPullback_param_contMDiff_iff F W V L hL ho p s
      (IB.prod 𝓘(ℝ, K₂)) id).mp contMDiff_id
  · exact (iteratedMaterialKernelPullback_param_contMDiff_iff F W V L hL ho p s
      (IB.prod 𝓘(ℝ, K₂)) e.symm).mpr contMDiff_id

theorem iteratedMaterialKernelPullbackDiffeomorph_apply (u : TotalSpace K₂ SN) :
    iteratedMaterialKernelPullbackDiffeomorph F W V L hL ho p s u =
      TotalSpace.mk' K₂ (E := CK) u.proj u.snd := rfl

theorem iteratedMaterialKernelPullbackDiffeomorph_symm_apply (u : TotalSpace K₂ CK) :
    letI := (Ak).totalSpaceTopology
    letI := (Ak).toFiberBundle
    letI := (Ax).totalSpaceTopology
    letI := (Ax).toFiberBundle
    (iteratedMaterialKernelPullbackDiffeomorph F W V L hL ho p s).symm u =
      TotalSpace.mk' K₂ (E := SN) u.proj u.snd := rfl

end Kernel

end CriticalEmbedding.NewBatch05
