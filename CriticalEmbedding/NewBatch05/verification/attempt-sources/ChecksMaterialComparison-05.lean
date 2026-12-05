import CriticalEmbedding.NewBatch05.IteratedMaterialKernelPullback
import CriticalEmbedding.NewBatch05.FixedMaterialKernelComparison
import CriticalEmbedding.NewBatch05.MaterialOrderTransport
import CriticalEmbedding.NewBatch05.OriginalMaterialKernelComparison

/-! Independent smoothness, change-of-order and reading tests on actual material kernels. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff unitInterval

namespace CriticalEmbedding.NewBatch05.ChecksMaterialComparison
open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Instances

variable {A X F : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {V : A → Type*}

private local instance readerPullNorm (f : X → A) [∀ a, NormedAddCommGroup (V a)] (x : X) :
    NormedAddCommGroup ((f *ᵖ V) x) := inferInstanceAs (NormedAddCommGroup (V (f x)))

private local instance readerPullSpace (f : X → A) [∀ a, NormedAddCommGroup (V a)]
    [∀ a, NormedSpace ℝ (V a)] (x : X) : NormedSpace ℝ ((f *ᵖ V) x) :=
  inferInstanceAs (NormedSpace ℝ (V (f x)))

variable {EA HA EX HX : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  [ChartedSpace HA A] {IA : ModelWithCorners ℝ EA HA}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}

private local instance readerPullFiber [TopologicalSpace F] [∀ a, TopologicalSpace (V a)]
    [∀ a, Nonempty (V a)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    (f : ContMDiffMap IX IA X A ∞) : FiberBundle F ((f : X → A) *ᵖ V) :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) f

end Instances

attribute [local instance] readerPullNorm readerPullSpace readerPullFiber


section Iterated

variable {EM HM M EX HX X : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [TopologicalSpace X] [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}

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

private local instance readerIteratedFiber : FiberBundle F PV :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p

private local instance iteratedRowVector : VectorBundle ℝ F PV :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := F) (E := V) p

private local instance iteratedRowSmooth : ContMDiffVectorBundle ∞ F PV IX :=
  ContMDiffVectorBundle.pullback F V IX p

private abbrev readerPulledRow (x : X) : PV x →L[ℝ] TX x := L (p x)

local notation "Lp" => readerPulledRow W V L p

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IM] in
include hL in
private theorem readerPulledRow_smooth :
    ContMDiff IX (IX.prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun x =>
      TotalSpace.mk' (F →L[ℝ] W) (E := fun b => PV b →L[ℝ] TX b) x (Lp x)) :=
  (contMDiff_pullback_row_iff_material_lift (F := F) (V := V) IX p id Lp).mpr
    ⟨contMDiff_id, hL.comp p.contMDiff⟩

local notation "hLp" => readerPulledRow_smooth F W V L hL p
local notation "Ak" => euclideanModelPrebundle (bundleKernelPrebundle F W IM V TM L hL ho)
local notation "Ax" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IX PV TX Lp hLp (fun x => ho (p x)))
private abbrev readerFixedKernel (m : M) : Type _ := (L m).ker
private abbrev readerPulledKernel (x : X) : Type _ := (Lp x).ker
local notation "K" => readerFixedKernel W V L
local notation "N" => readerPulledKernel W V L p

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B] {IB : ModelWithCorners ℝ EB HB}
  (s : ContMDiffMap IB IX B X ∞)

local notation "SN" => (s : B → X) *ᵖ N
local notation "CK" => (p.comp s : B → M) *ᵖ K

/-- Test a twice-based native kernel curve using its actual base and ambient vector. -/
theorem iterated_material_kernel_curve_iff_ambient
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [TopologicalSpace Y] [ChartedSpace HY Y] (J : ModelWithCorners ℝ EY HY)
    (u : Y → TotalSpace K₂ SN) :
    letI : TopologicalSpace (TotalSpace K₂ N) := (Ax).totalSpaceTopology
    letI : FiberBundle K₂ N := (Ax).toFiberBundle
    ContMDiff J (IB.prod 𝓘(ℝ, K₂)) ∞ u ↔
      ContMDiff J IB ∞ (fun y => (u y).proj) ∧
      ContMDiff J (IM.prod 𝓘(ℝ, F)) ∞
        (fun y => TotalSpace.mk' F (E := V) (p (s (u y).proj)) (u y).snd.val) := by
  let _ : TopologicalSpace (TotalSpace K₂ N) := (Ax).totalSpaceTopology
  let _ : FiberBundle K₂ N := (Ax).toFiberBundle
  let _ : TopologicalSpace (TotalSpace K₂ K) := (Ak).totalSpaceTopology
  let _ : FiberBundle K₂ K := (Ak).toFiberBundle
  let v (y : Y) : TotalSpace K₂ CK := ⟨(u y).proj, (u y).snd⟩
  have hk := iteratedMaterialKernelPullback_param_contMDiff_iff F W V L hL ho p s J u
  have hp := contMDiff_into_pullback_iff (F := K₂) (E := K) J (p.comp s) v
  have ha := euclideanKernel_param_contMDiff_iff IM F W V TM L hL ho J
    (fun y => Pullback.lift (p.comp s : B → M) (v y))
  exact hk.trans (hp.trans (and_congr_right fun _ => ha))

end Iterated

section Order

variable {EM HM M ED HD D ET HT Θ : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
  [TopologicalSpace D] [ChartedSpace HD D] {ID : ModelWithCorners ℝ ED HD}
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [TopologicalSpace Θ] [ChartedSpace HT Θ] {IT : ModelWithCorners ℝ ET HT}

private abbrev readerFirst (leftModel : ModelWithCorners ℝ EM HM)
    (rightModel : ModelWithCorners ℝ ED HD) :
    ContMDiffMap (leftModel.prod rightModel) leftModel (M × D) M ∞ := ⟨Prod.fst, contMDiff_fst⟩

local notation "Z" => (M × D) × Θ
local notation "A" => M × Θ
local notation "B" => (M × Θ) × D
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM ID) IT
local notation "IA" => ModelWithCorners.prod IM IT
local notation "IB" => ModelWithCorners.prod (ModelWithCorners.prod IM IT) ID
local notation "pZ" => ContMDiffMap.comp (readerFirst (M := M) (D := D) IM ID)
  (readerFirst (M := M × D) (D := Θ) (ModelWithCorners.prod IM ID) IT)
local notation "pA" => readerFirst (M := M) (D := Θ) IM IT
local notation "pB" => readerFirst (M := M × Θ) (D := D) (ModelWithCorners.prod IM IT) ID
local notation "pC" => ContMDiffMap.comp pA pB

variable (F W : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (V : M → Type*)
  [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IM]
local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (pA : A → M) *ᵖ V
local notation "VB" => (pB : B → A) *ᵖ VA
local notation "K₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
private local instance readerOriginalFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance readerOriginalVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

private local instance readerOriginalSmooth : ContMDiffVectorBundle ∞ F VZ IZ :=
  ContMDiffVectorBundle.pullback F V IZ pZ

private local instance readerAngleFiber : FiberBundle F VA :=
  FiberBundle.pullback (B' := A) (F := F) (E := V) pA

private local instance readerAngleVector : VectorBundle ℝ F VA :=
  VectorBundle.pullback (B' := A) (𝕜 := ℝ) (F := F) (E := V) pA

private local instance readerAngleSmooth : ContMDiffVectorBundle ∞ F VA IA :=
  ContMDiffVectorBundle.pullback F V IA pA

private local instance readerPulseFiber : FiberBundle F VB :=
  FiberBundle.pullback (B' := B) (F := F) (E := VA) pB

private local instance readerPulseVector : VectorBundle ℝ F VB :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := F) (E := VA) pB

private local instance readerPulseSmooth : ContMDiffVectorBundle ∞ F VB IB :=
  ContMDiffVectorBundle.pullback F VA IB pB

variable (H : (z : (M × D) × Θ) → V z.1.1 →L[ℝ] W)
private abbrev readerOrderSmooth : Prop :=
  ContMDiff IZ ((IZ).prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun z =>
    TotalSpace.mk' (F →L[ℝ] W) (E := fun x => VZ x →L[ℝ] (Bundle.Trivial Z W) x) z (H z))
variable (hH : readerOrderSmooth (IM := IM) (ID := ID) (IT := IT) F W V H)
  (ho : ∀ z, Function.Surjective (H z))

private abbrev reorderedRow (b : (M × Θ) × D) : V b.1.1 →L[ℝ] W := H ((b.1.1,b.2),b.1.2)
local notation "Hm" => reorderedRow W V H
omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IM] in
include hH in
private theorem reorderedRowSmooth :
    ContMDiff IB ((IB).prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun b => TotalSpace.mk' (F →L[ℝ] W)
      (E := fun x => VB x →L[ℝ] (Bundle.Trivial B W) x) b ((Hm) b)) :=
  fun b => (contMDiff_material_fixed_mark_rows (F := F) (IM := IM) (ID := ID) (IT := IT)
    H hH b.2 b.1.2).2.2 b

omit [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace Θ] in
include ho in
private theorem reorderedRowOnto (b : (M × Θ) × D) : Function.Surjective ((Hm) b) :=
  ho ((b.1.1, b.2), b.1.2)

local notation "AZord" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "ABord" => euclideanModelPrebundle (bundleKernelPrebundle F W IB VB (Bundle.Trivial B W)
  Hm (reorderedRowSmooth F W V H hH) (reorderedRowOnto W V H ho))
local notation "Kz" => NestedRows.kernelFiber H
local notation "Kb" => NestedRows.kernelFiber (reorderedRow W V H)
local notation "κ" => materialOrderKernelDiffeomorph (IM := IM) (ID := ID) (IT := IT) F W V H hH ho
local notation "amb" => materialOrderAmbientDiffeomorph (IM := IM) (ID := ID) (IT := IT) F V

/-- Both changes of parameter order commute with the actual kernel inclusions. -/
theorem material_order_commutes_with_kernel_inclusion :
    letI : TopologicalSpace (TotalSpace K₂ Kz) := (AZord).totalSpaceTopology
    letI : FiberBundle K₂ Kz := (AZord).toFiberBundle
    letI : TopologicalSpace (TotalSpace K₂ Kb) := (ABord).totalSpaceTopology
    letI : FiberBundle K₂ Kb := (ABord).toFiberBundle
    let e : Diffeomorph ((IZ).prod 𝓘(ℝ, K₂)) ((IB).prod 𝓘(ℝ, K₂))
      (TotalSpace K₂ Kz) (TotalSpace K₂ Kb) ∞ := κ
    let f : Diffeomorph ((IZ).prod 𝓘(ℝ, F)) ((IB).prod 𝓘(ℝ, F))
      (TotalSpace F VZ) (TotalSpace F VB) ∞ := amb
    let iZ (u : TotalSpace K₂ Kz) := TotalSpace.mk' F (E := VZ) u.proj u.snd.val
    let iB (v : TotalSpace K₂ Kb) := TotalSpace.mk' F (E := VB) v.proj v.snd.val
    (∀ u, iB (e u) = f (iZ u)) ∧ ∀ v, iZ (e.symm v) = f.symm (iB v) := by
  let iZ (u : TotalSpace K₂ Kz) := TotalSpace.mk' F (E := VZ) u.proj u.snd.val
  let iB (v : TotalSpace K₂ Kb) := TotalSpace.mk' F (E := VB) v.proj v.snd.val
  constructor
  · intro u
    exact (congrArg iB (materialOrderKernelDiffeomorph_apply
      (IM := IM) (ID := ID) (IT := IT) F W V H hH ho u)).trans
      (materialOrderAmbientDiffeomorph_apply (IM := IM) (ID := ID) (IT := IT) F V (iZ u)).symm
  · intro v
    exact (congrArg iZ (materialOrderKernelDiffeomorph_symm_apply
      (IM := IM) (ID := ID) (IT := IT) F W V H hH ho v)).trans
      (materialOrderAmbientDiffeomorph_symm_apply (IM := IM) (ID := ID) (IT := IT) F V (iB v)).symm

end Order

section Readings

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

private abbrev readerCompareProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "pZ" => readerCompareProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V
private local instance readerCompareOriginalFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := Z) (F := F) (E := V) pZ

private local instance readerCompareOriginalVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := F) (E := V) pZ

variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "HZ" => fun z => VZ z →L[ℝ] (Bundle.Trivial Z W) z
local notation "HM" => fun m => V m →L[ℝ] (Bundle.Trivial M W) m

private abbrev readerCompareRowSmooth (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := HZ) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : readerCompareRowSmooth (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev readerCompareBaseRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
local notation "L₀" => readerCompareBaseRow H d₀ θ₀
include hH in
private theorem readerFixedRowSmooth :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ, FW)) ∞
      (fun m => TotalSpace.mk' FW (E := HM) m (L₀ m)) :=
  (contMDiff_material_fixed_mark_rows (F := F) (V := V)
    («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) H hH d₀ θ₀).1

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]

private local instance readerCompareOriginalSmooth : ContMDiffVectorBundle ∞ F VZ IZ :=
  ContMDiffVectorBundle.pullback F V IZ pZ

variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]

local notation "A₀" => euclideanModelPrebundle (bundleKernelPrebundle F W IM V (Bundle.Trivial M W)
  L₀ (readerFixedRowSmooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀) (fun m => ho ((m, d₀), θ₀)))
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "AZ" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "UZ" => NestedRows.kernelFiber H
local notation "KZ" => (pZ : Z → M) *ᵖ K₀

local notation "CZ" => ModelWithCorners.prod IZ 𝓘(ℝ, Q)
local notation "CM" => ModelWithCorners.prod IM 𝓘(ℝ, Q)
local notation "TS" => TotalSpace Q UZ
local notation "TT" => TotalSpace Q KZ
local notation "TM" => TotalSpace Q K₀

set_option maxHeartbeats 1800000 in
/-- One choice works on all original-order curves in both directions and transfers
every smooth reading on the material kernel to the moving curve. -/
theorem original_material_curves_and_reading (g : ContMDiffRiemannianMetric IM ∞ F V)
    (hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q) :
    letI : TopologicalSpace TS := (AZ).totalSpaceTopology
    letI : FiberBundle Q UZ := (AZ).toFiberBundle
    letI : TopologicalSpace TM := (A₀).totalSpaceTopology
    letI : FiberBundle Q K₀ := (A₀).toFiberBundle
    ∃ S : (z : Z) → UZ z ≃L[ℝ] K₀ z.1.1, ∃ Ψ : Diffeomorph CZ CZ TS TT ∞,
      (∀ u, Ψ u = TotalSpace.mk' Q (E := KZ) u.proj (S u.proj u.snd)) ∧
      (∀ v, Ψ.symm v = TotalSpace.mk' Q (E := UZ) v.proj ((S v.proj).symm v.snd)) ∧
      (∀ c : ℝ → TS, ContMDiff 𝓘(ℝ, ℝ) CZ ∞ c →
        ContMDiff 𝓘(ℝ, ℝ) CZ ∞
          (fun t => TotalSpace.mk' Q (E := KZ) (c t).proj (S (c t).proj (c t).snd))) ∧
      (∀ a : ℝ → TT, ContMDiff 𝓘(ℝ, ℝ) CZ ∞ a →
        ContMDiff 𝓘(ℝ, ℝ) CZ ∞
          (fun t => TotalSpace.mk' Q (E := UZ) (a t).proj ((S (a t).proj).symm (a t).snd))) ∧
      ∀ r : TM → ℝ, ContMDiff CM 𝓘(ℝ, ℝ) ∞ r →
        (∀ c : ℝ → TS, ContMDiff 𝓘(ℝ, ℝ) CZ ∞ c →
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
            (fun t => r (TotalSpace.mk' Q (E := K₀) (c t).proj.1.1 (S (c t).proj (c t).snd))) ∧
          ∀ t, r (TotalSpace.mk' Q (E := K₀) (c t).proj.1.1 (S (c t).proj (c t).snd)) =
            r (Pullback.lift (pZ : Z → M) (Ψ (c t)))) ∧
        ∀ (a : ℝ → TT) (t : ℝ), r (Pullback.lift (pZ : Z → M) (Ψ (Ψ.symm (a t)))) =
          r (TotalSpace.mk' Q (E := K₀) (a t).proj.1.1 (a t).snd) := by
  let _ : TopologicalSpace TS := (AZ).totalSpaceTopology
  let _ : FiberBundle Q UZ := (AZ).toFiberBundle
  let _ : TopologicalSpace TM := (A₀).totalSpaceTopology
  let _ : FiberBundle Q K₀ := (A₀).toFiberBundle
  obtain ⟨S, raw, h, hi⟩ := exists_original_material_kernel_comparison
    (GM := GM) (GT := GT) (F := F) (V := V) H hH ho d₀ θ₀ g hdim
  let Ψ : Diffeomorph CZ CZ TS TT ∞ := raw
  have hΨ (u : TS) : Ψ u = TotalSpace.mk' Q (E := KZ) u.proj (S u.proj u.snd) := h u
  have hΨi (v : TT) : Ψ.symm v = TotalSpace.mk' Q (E := UZ) v.proj ((S v.proj).symm v.snd) := hi v
  refine ⟨S, Ψ, hΨ, hΨi, ?_, ?_, ?_⟩
  · intro c hc
    simpa only [Function.comp_def, hΨ] using Ψ.contMDiff.comp hc
  · intro a ha
    simpa only [Function.comp_def, hΨi] using Ψ.symm.contMDiff.comp ha
  · intro r hr
    constructor
    · intro c hc
      let k (t : ℝ) : TT := ⟨(c t).proj, S (c t).proj (c t).snd⟩
      have he : (fun t => Ψ (c t)) = k := funext fun t => hΨ (c t)
      have hk : ContMDiff 𝓘(ℝ, ℝ) CZ ∞ k := he ▸ Ψ.contMDiff.comp hc
      have hl := ((contMDiff_into_pullback_iff (F := Q) (E := K₀) 𝓘(ℝ, ℝ) pZ k).mp hk).2
      constructor
      · exact hr.comp hl
      · intro t
        exact congrArg (fun u => r (Pullback.lift (pZ : Z → M) u)) (hΨ (c t)).symm
    · intro a t
      exact congrArg (fun u => r (Pullback.lift (pZ : Z → M) u)) (Ψ.apply_symm_apply (a t))

end Readings

#print axioms iteratedMaterialKernelPullback_param_contMDiff_iff
#print axioms iteratedMaterialKernelPullbackDiffeomorph
#print axioms iteratedMaterialKernelPullbackDiffeomorph_apply
#print axioms iteratedMaterialKernelPullbackDiffeomorph_symm_apply
#print axioms exists_fixed_material_kernel_comparison
#print axioms materialOrderAmbientDiffeomorph
#print axioms materialOrderAmbientDiffeomorph_apply
#print axioms materialOrderAmbientDiffeomorph_symm_apply
#print axioms materialOrderKernelDiffeomorph
#print axioms materialOrderKernelDiffeomorph_apply
#print axioms materialOrderKernelDiffeomorph_symm_apply
#print axioms exists_original_material_kernel_comparison
#print axioms iterated_material_kernel_curve_iff_ambient
#print axioms material_order_commutes_with_kernel_inclusion
#print axioms original_material_curves_and_reading

end CriticalEmbedding.NewBatch05.ChecksMaterialComparison
