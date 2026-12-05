import CriticalEmbedding.NewBatch05.PullbackKernelAtlas

/-! # Actual Hom coordinates of a material row under pullback -/

noncomputable section

open Bundle Manifold Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

section Pullback

variable {EM HM M EX HX X : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
  {IM : ModelWithCorners ℝ EM HM} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners ℝ EX HX}
  {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {V : M → Type*}
  [∀ m, AddCommGroup (V m)] [∀ m, Module ℝ (V m)] [∀ m, TopologicalSpace (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

private local instance materialPullbackGroup (u : X → M) (x : X) : AddCommGroup ((u *ᵖ V) x) :=
  inferInstanceAs (AddCommGroup (V (u x)))

private local instance materialPullbackFiber (p : ContMDiffMap IX IM X M ∞) :
    FiberBundle F ((p : X → M) *ᵖ V) :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p

private local instance materialPullbackVector (p : ContMDiffMap IX IM X M ∞) :
    VectorBundle ℝ F ((p : X → M) *ᵖ V) :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := F) (E := V) p

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
  (J : ModelWithCorners ℝ EY HY) (p : ContMDiffMap IX IM X M ∞) (k : Y → X)
  (L : (y : Y) → V (p (k y)) →L[ℝ] W)

local notation "PV" => (p : X → M) *ᵖ V
local notation "TX" => Bundle.Trivial X W
local notation "TM" => Bundle.Trivial M W
local notation "XF" => fun x => PV x →L[ℝ] TX x
local notation "MF" => fun m => V m →L[ℝ] TM m
local notation "FW" => F →L[ℝ] W

private theorem materialRow_coordinates {x₀ x : X}
    (hx : p x ∈ (trivializationAt F V (p x₀)).baseSet) (A : V (p x) →L[ℝ] W) :
    ContinuousLinearMap.inCoordinates F PV W TX x₀ x x₀ x A =
      ContinuousLinearMap.inCoordinates F V W TM (p x₀) (p x) (p x₀) (p x) A := by
  let e := trivializationAt F V (p x₀)
  have hsrc : x ∈ (trivializationAt F PV x₀).baseSet := hx
  have htx : x ∈ (trivializationAt W TX x₀).baseSet := Set.mem_univ _
  have htm : p x ∈ (trivializationAt W TM (p x₀)).baseSet := Set.mem_univ _
  erw [ContinuousLinearMap.inCoordinates_eq (ϕ := (show PV x →L[ℝ] TX x from A)) hsrc htx,
    ContinuousLinearMap.inCoordinates_eq (ϕ := (show V (p x) →L[ℝ] TM (p x) from A)) hx htm]
  ext v
  change A ((e.pullback p).symm x v) = A (e.symm (p x) v)
  rw [(e.pullback p).symm_apply hsrc]
  rfl

/-- Smooth rows evaluated over a parameter have the same material operator
coordinates in the pulled source chart and in the original chart. -/
theorem contMDiff_pullback_row_iff_material_lift :
    ContMDiff J (IX.prod 𝓘(ℝ, FW)) ∞ (fun y => TotalSpace.mk' FW (E := XF) (k y) (L y)) ↔
      ContMDiff J IX ∞ k ∧
        ContMDiff J (IM.prod 𝓘(ℝ, FW)) ∞
          (fun y => TotalSpace.mk' FW (E := MF) (p (k y)) (L y)) := by
  let cX (i y : Y) := ContinuousLinearMap.inCoordinates F PV W TX (k i) (k y) (k i) (k y) (L y)
  let cM (i y : Y) := ContinuousLinearMap.inCoordinates F V W TM
    (p (k i)) (p (k y)) (p (k i)) (p (k y)) (L y)
  have hc (i : Y) (hk : ContinuousAt k i) : cX i =ᶠ[𝓝 i] cM i := by
    let e := trivializationAt F V (p (k i))
    filter_upwards [(p.contMDiff.continuous.continuousAt.comp hk).preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (p (k i))))] with y hy
    exact materialRow_coordinates (F := F) (V := V) p hy (L y)
  constructor
  · intro h
    have hk : ContMDiff J IX ∞ k := fun y => ((contMDiffAt_hom_bundle _).mp (h y)).1
    refine ⟨hk, fun y => (contMDiffAt_hom_bundle _).mpr ⟨(p.contMDiff.comp hk) y, ?_⟩⟩
    exact ((contMDiffAt_hom_bundle _).mp (h y)).2.congr_of_eventuallyEq
      (hc y (hk y).continuousAt).symm
  · rintro ⟨hk, h⟩ y
    exact (contMDiffAt_hom_bundle _).mpr ⟨hk y,
      ((contMDiffAt_hom_bundle _).mp (h y)).2.congr_of_eventuallyEq (hc y (hk y).continuousAt)⟩

/-- The same parameterized operators in the pullback of the material Hom
bundle and the Hom bundle of the pulled source have the same smoothness. -/
theorem contMDiff_pullback_row_iff_pullback_hom :
    ContMDiff J (IX.prod 𝓘(ℝ, FW)) ∞ (fun y => TotalSpace.mk' FW (E := XF) (k y) (L y)) ↔
      ContMDiff J (IX.prod 𝓘(ℝ, FW)) ∞
        (fun y => TotalSpace.mk' FW (E := (p : X → M) *ᵖ MF) (k y) (L y)) :=
  (contMDiff_pullback_row_iff_material_lift (F := F) J p k L).trans
    (contMDiff_into_pullback_iff (F := FW) (E := MF) J p
      (fun y => TotalSpace.mk' FW (E := (p : X → M) *ᵖ MF) (k y) (L y))).symm

end Pullback

section Marks

attribute [local instance] materialPullbackGroup materialPullbackFiber materialPullbackVector

variable {EM HM M ED HD D ET HT Θ : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
  [TopologicalSpace D] [ChartedSpace HD D] {ID : ModelWithCorners ℝ ED HD}
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [TopologicalSpace Θ] [ChartedSpace HT Θ] {IT : ModelWithCorners ℝ ET HT}
  {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {V : M → Type*}
  [∀ m, AddCommGroup (V m)] [∀ m, Module ℝ (V m)] [∀ m, TopologicalSpace (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

private abbrev materialFirst (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ ED HD) :
    ContMDiffMap (I.prod J) I (M × D) M ∞ := ⟨Prod.fst, contMDiff_fst⟩

local notation "Z" => (M × D) × Θ
local notation "A" => M × Θ
local notation "B" => (M × Θ) × D
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM ID) IT
local notation "IA" => ModelWithCorners.prod IM IT
local notation "IB" => ModelWithCorners.prod (ModelWithCorners.prod IM IT) ID
local notation "pZ" => ContMDiffMap.comp (materialFirst (M := M) (D := D) IM ID)
  (materialFirst (M := M × D) (D := Θ) (ModelWithCorners.prod IM ID) IT)
local notation "pA" => materialFirst (M := M) (D := Θ) IM IT
local notation "pB" => materialFirst (M := M × Θ) (D := D) (ModelWithCorners.prod IM IT) ID
local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (pA : A → M) *ᵖ V
local notation "VB" => (pB : B → A) *ᵖ VA
local notation "FW" => F →L[ℝ] W
local notation "HZ" => fun z => VZ z →L[ℝ] (Bundle.Trivial Z W) z
local notation "HA" => fun a => VA a →L[ℝ] (Bundle.Trivial A W) a
local notation "HB" => fun b => VB b →L[ℝ] (Bundle.Trivial B W) b
local notation "HMrow" => fun m => V m →L[ℝ] (Bundle.Trivial M W) m

private local instance markedSourceFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance markedSourceVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

private local instance angleSourceFiber : FiberBundle F VA :=
  FiberBundle.pullback (B' := A) (F := F) (E := V) pA

private local instance angleSourceVector : VectorBundle ℝ F VA :=
  VectorBundle.pullback (B' := A) (𝕜 := ℝ) (F := F) (E := V) pA

private local instance pulseSourceFiber : FiberBundle F VB :=
  FiberBundle.pullback (B' := B) (F := F) (E := VA) pB

private local instance pulseSourceVector : VectorBundle ℝ F VB :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := F) (E := VA) pB

/-- Restrict the same original row at both fixed marks. The moving row
uses the reordered marks on the iterated pullback and the reference row
is pulled from the material base. -/
theorem contMDiff_material_fixed_mark_rows
    (H : (z : Z) → V z.1.1 →L[ℝ] W)
    (hH : ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
      (fun z => TotalSpace.mk' FW (E := HZ) z (H z))) (d₀ : D) (θ₀ : Θ) :
    ContMDiff IM (IM.prod 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := HMrow) m (H ((m,d₀),θ₀))) ∧
    ContMDiff IA (ModelWithCorners.prod IA 𝓘(ℝ, FW)) ∞
      (fun a => TotalSpace.mk' FW (E := HA) a (H ((a.1,d₀),θ₀))) ∧
    ContMDiff IB (ModelWithCorners.prod IB 𝓘(ℝ, FW)) ∞
      (fun b => TotalSpace.mk' FW (E := HB) b (H ((b.1.1,b.2),b.1.2))) := by
  let σ (m : M) : Z := ((m,d₀),θ₀)
  let τ (b : B) : Z := ((b.1.1,b.2),b.1.2)
  have hσ : ContMDiff IM IZ ∞ σ := (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
  have hτ : ContMDiff IB IZ ∞ τ :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_fst)
  have hmat := ((contMDiff_pullback_row_iff_material_lift (F := F) (V := V)
    IZ pZ id H).mp hH).2
  have h₀ : ContMDiff IM (IM.prod 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := HMrow) m (H (σ m))) := hmat.comp hσ
  have href := (contMDiff_pullback_row_iff_material_lift (F := F) (V := V)
    IA pA id (fun a => H (σ a.1))).mpr ⟨contMDiff_id, h₀.comp (pA).contMDiff⟩
  have hma := (contMDiff_pullback_row_iff_material_lift (F := F) (V := V)
    IB pA (pB : B → A) (fun b => H (τ b))).mpr ⟨(pB).contMDiff, hmat.comp hτ⟩
  exact ⟨h₀, href, (contMDiff_pullback_row_iff_material_lift (F := F) (V := VA)
    IB pB id (fun b => H (τ b))).mpr ⟨contMDiff_id, hma⟩⟩

end Marks

/-- Surjectivity at the same material point is preserved at every fixed
or reordered mark. -/
theorem material_fixed_mark_rows_surjective
    {M D Θ W : Type*} {V : M → Type*}
    (H : (z : (M × D) × Θ) → V z.1.1 → W) (ho : ∀ z, Function.Surjective (H z))
    (d₀ : D) (θ₀ : Θ) :
    (∀ m, Function.Surjective (H ((m,d₀),θ₀))) ∧
    (∀ a : M × Θ, Function.Surjective (H ((a.1,d₀),θ₀))) ∧
    (∀ b : (M × Θ) × D, Function.Surjective (H ((b.1.1,b.2),b.1.2))) :=
  ⟨fun m => ho ((m,d₀),θ₀), fun a => ho ((a.1,d₀),θ₀), fun b => ho ((b.1.1,b.2),b.1.2)⟩

end CriticalEmbedding.NewBatch05
