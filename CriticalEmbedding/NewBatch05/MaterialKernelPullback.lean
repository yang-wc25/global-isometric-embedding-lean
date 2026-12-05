import CriticalEmbedding.NewBatch05.MaterialRowPullback

/-! # Pullbacks of fixed material kernels and composition of pullbacks -/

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

private theorem fiberNonemptyOfModel (F : Type*) [TopologicalSpace F] [Nonempty F]
    (V : M → Type*) [∀ m, TopologicalSpace (V m)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] (m : M) : Nonempty (V m) := by
  obtain ⟨⟨b, v⟩, rfl⟩ := FiberBundle.surjective_proj F V m
  exact ⟨v⟩

private local instance comparisonPullbackBundle {F : Type*} [TopologicalSpace F] [Nonempty F]
    {V : M → Type*} [∀ m, TopologicalSpace (V m)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] (p : ContMDiffMap IX IM X M ∞) :
    FiberBundle F ((p : X → M) *ᵖ V) := by
  let _ : ∀ m, Nonempty (V m) := fiberNonemptyOfModel F V
  exact FiberBundle.pullback (B' := X) (F := F) (E := V) p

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

private local instance materialComparisonNorm (x : X) : NormedAddCommGroup (PV x) :=
  inferInstanceAs (NormedAddCommGroup (V (p x)))

private local instance materialComparisonSpace (x : X) : NormedSpace ℝ (PV x) :=
  inferInstanceAs (NormedSpace ℝ (V (p x)))

private local instance materialComparisonSourceBundle : FiberBundle F PV :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p

private local instance materialComparisonVector : VectorBundle ℝ F PV :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := F) (E := V) p

private local instance materialComparisonSmooth : ContMDiffVectorBundle ∞ F PV IX :=
  ContMDiffVectorBundle.pullback F V IX p

private abbrev materialComparisonRow (x : X) : PV x →L[ℝ] TX x := L (p x)

local notation "Lp" => materialComparisonRow W V L p

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IM] in
include hL in
private theorem materialComparisonRow_smooth :
    ContMDiff IX (IX.prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun x =>
      TotalSpace.mk' (F →L[ℝ] W) (E := fun b => PV b →L[ℝ] TX b) x (Lp x)) :=
  (contMDiff_pullback_row_iff_material_lift (F := F) (V := V) IX p id Lp).mpr
    ⟨contMDiff_id, hL.comp p.contMDiff⟩

local notation "hLp" => materialComparisonRow_smooth F W V L hL p
local notation "Ak" => euclideanModelPrebundle (bundleKernelPrebundle F W IM V TM L hL ho)
local notation "Ax" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IX PV TX Lp hLp (fun x => ho (p x)))
private abbrev materialKernelFamily (m : M) : Type _ := (L m).ker
private abbrev materialPulledKernelFamily (x : X) : Type _ := (Lp x).ker
local notation "K" => materialKernelFamily W V L
local notation "PK" => (p : X → M) *ᵖ K
local notation "N" => materialPulledKernelFamily W V L p

/-- The material kernel and the kernel of the same row on the pulled source
detect the same smooth parameterizations of physical vectors. -/
theorem materialKernelPullback_param_contMDiff_iff
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [TopologicalSpace Y] [ChartedSpace HY Y] (J : ModelWithCorners ℝ EY HY)
    (u : Y → TotalSpace K₂ N) :
    letI := (Ak).totalSpaceTopology
    letI := (Ak).toFiberBundle
    letI := (Ax).totalSpaceTopology
    letI := (Ax).toFiberBundle
    ContMDiff J (IX.prod 𝓘(ℝ, K₂)) ∞ u ↔
      ContMDiff J (IX.prod 𝓘(ℝ, K₂)) ∞
        (fun y => TotalSpace.mk' K₂ (E := PK) (u y).proj (u y).snd) := by
  let _ := (Ak).totalSpaceTopology
  let _ := (Ak).toFiberBundle
  let _ := (Ax).totalSpaceTopology
  let _ := (Ax).toFiberBundle
  let v (y : Y) : TotalSpace F PV := ⟨(u y).proj, (u y).snd.val⟩
  let k (y : Y) : TotalSpace K₂ PK := ⟨(u y).proj, (u y).snd⟩
  have h₁ := euclideanKernel_param_contMDiff_iff IX F W PV TX Lp hLp (fun x => ho (p x)) J u
  have h₂ := contMDiff_into_pullback_iff (E := V) J p v
  have h₃ := euclideanKernel_param_contMDiff_iff IM F W V TM L hL ho J
    (fun y => Pullback.lift (p : X → M) (k y))
  have h₄ := contMDiff_into_pullback_iff (E := K) J p k
  exact h₁.trans (h₂.trans ((and_congr_right fun _ => h₃.symm).trans h₄.symm))

/-- Identify the Euclidean-model kernel over the new base with the
actual pullback of the Euclidean-model kernel on the material base. -/
def materialKernelPullbackDiffeomorph :
    letI := (Ak).totalSpaceTopology
    letI := (Ak).toFiberBundle
    letI := (Ax).totalSpaceTopology
    letI := (Ax).toFiberBundle
    Diffeomorph (IX.prod 𝓘(ℝ, K₂)) (IX.prod 𝓘(ℝ, K₂))
      (TotalSpace K₂ N) (TotalSpace K₂ PK) ∞ := by
  let _ := (Ak).totalSpaceTopology
  let _ := (Ak).toFiberBundle
  let _ := (Ax).totalSpaceTopology
  let _ := (Ax).toFiberBundle
  let e : TotalSpace K₂ N ≃ TotalSpace K₂ PK :=
    ⟨fun u => ⟨u.proj, u.snd⟩, fun u => ⟨u.proj, u.snd⟩, fun _ => rfl, fun _ => rfl⟩
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (materialKernelPullback_param_contMDiff_iff F W V L hL ho p
      (IX.prod 𝓘(ℝ, K₂)) id).mp contMDiff_id
  · exact (materialKernelPullback_param_contMDiff_iff F W V L hL ho p
      (IX.prod 𝓘(ℝ, K₂)) e.symm).mpr contMDiff_id

theorem materialKernelPullbackDiffeomorph_apply (u : TotalSpace K₂ N) :
    materialKernelPullbackDiffeomorph F W V L hL ho p u = TotalSpace.mk' K₂ (E := PK) u.proj u.snd := rfl

theorem materialKernelPullbackDiffeomorph_symm_apply (u : TotalSpace K₂ PK) :
    letI := (Ak).totalSpaceTopology
    letI := (Ak).toFiberBundle
    letI := (Ax).totalSpaceTopology
    letI := (Ax).toFiberBundle
    (materialKernelPullbackDiffeomorph F W V L hL ho p).symm u =
      TotalSpace.mk' K₂ (E := N) u.proj u.snd := rfl

end Kernel

section Composition

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B] {IB : ModelWithCorners ℝ EB HB}
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [∀ m, TopologicalSpace (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  (p : ContMDiffMap IX IM X M ∞) (s : ContMDiffMap IB IX B X ∞)

local notation "PV" => (p : X → M) *ᵖ V
local notation "SPV" => (s : B → X) *ᵖ PV
local notation "CV" => (p.comp s : B → M) *ᵖ V

/-- A parameterization in either pullback is smooth exactly when its
base map and its lift to the original total space are smooth. -/
theorem pullbackComposition_param_contMDiff_iff
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [TopologicalSpace Y] [ChartedSpace HY Y] (J : ModelWithCorners ℝ EY HY)
    (u : Y → TotalSpace F SPV) :
    ContMDiff J (IB.prod 𝓘(ℝ, F)) ∞ u ↔
      ContMDiff J (IB.prod 𝓘(ℝ, F)) ∞
        (fun y => TotalSpace.mk' F (E := CV) (u y).proj (u y).snd) := by
  let _ : ∀ m, Nonempty (V m) := fiberNonemptyOfModel F V
  let k (y : Y) : TotalSpace F CV := ⟨(u y).proj, (u y).snd⟩
  have h₁ := contMDiff_into_pullback_iff (E := PV) J s u
  have h₂ := contMDiff_into_pullback_iff (E := V) J p (fun y => Pullback.lift (s : B → X) (u y))
  have h₃ := contMDiff_into_pullback_iff (E := V) J (p.comp s) k
  constructor
  · intro hu
    obtain ⟨hb, hs⟩ := h₁.mp hu
    exact h₃.mpr ⟨hb, (h₂.mp hs).2⟩
  · intro hk
    obtain ⟨hb, hv⟩ := h₃.mp hk
    exact h₁.mpr ⟨hb, h₂.mpr ⟨s.contMDiff.comp hb, hv⟩⟩

/-- The usual comparison between iterated pullback and pullback along
a composite is a diffeomorphism of their actual total spaces. -/
def pullbackCompositionDiffeomorph :
    Diffeomorph (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) (TotalSpace F SPV) (TotalSpace F CV) ∞ := by
  let e : TotalSpace F SPV ≃ TotalSpace F CV :=
    ⟨fun u => ⟨u.proj, u.snd⟩, fun u => ⟨u.proj, u.snd⟩, fun _ => rfl, fun _ => rfl⟩
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (pullbackComposition_param_contMDiff_iff F V p s (IB.prod 𝓘(ℝ, F)) id).mp contMDiff_id
  · exact (pullbackComposition_param_contMDiff_iff F V p s (IB.prod 𝓘(ℝ, F)) e.symm).mpr contMDiff_id

theorem pullbackCompositionDiffeomorph_apply (u : TotalSpace F SPV) :
    pullbackCompositionDiffeomorph F V p s u = TotalSpace.mk' F (E := CV) u.proj u.snd := rfl

theorem pullbackCompositionDiffeomorph_symm_apply (u : TotalSpace F CV) :
    (pullbackCompositionDiffeomorph F V p s).symm u = TotalSpace.mk' F (E := SPV) u.proj u.snd := rfl

end Composition

end CriticalEmbedding.NewBatch05
