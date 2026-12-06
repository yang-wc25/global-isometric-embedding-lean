import CriticalEmbedding.NewBatch05.PullbackKernelAtlas

/-! # Operators between two pullback bundles in material Hom coordinates -/

noncomputable section

open Bundle Manifold Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

variable {EM HM M EX HX X EY HY Y : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [TopologicalSpace X] [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [TopologicalSpace Y] [ChartedSpace HY Y]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {V E : M → Type*}
  [∀ m, AddCommGroup (V m)] [∀ m, Module ℝ (V m)] [∀ m, TopologicalSpace (V m)]
  [∀ m, AddCommGroup (E m)] [∀ m, Module ℝ (E m)] [∀ m, TopologicalSpace (E m)]
  [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul ℝ (E m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]

private local instance homAtlasPullGroup {D : M → Type*} [∀ m, AddCommGroup (D m)]
    (u : X → M) (x : X) : AddCommGroup ((u *ᵖ D) x) :=
  inferInstanceAs (AddCommGroup (D (u x)))

private local instance homAtlasPullTargetAdd (u : X → M) (x : X) :
    IsTopologicalAddGroup ((u *ᵖ E) x) :=
  inferInstanceAs (IsTopologicalAddGroup (E (u x)))

private local instance homAtlasPullTargetSMul (u : X → M) (x : X) :
    ContinuousSMul ℝ ((u *ᵖ E) x) :=
  inferInstanceAs (ContinuousSMul ℝ (E (u x)))

variable (J : ModelWithCorners ℝ EY HY) (p : ContMDiffMap IX IM X M ∞)
  (k : Y → X) (L : (y : Y) → V (p (k y)) →L[ℝ] E (p (k y)))

local notation "PV" => (p : X → M) *ᵖ V
local notation "PE" => (p : X → M) *ᵖ E
local notation "FG" => F →L[ℝ] G

private local instance homAtlasSrcFiber : FiberBundle F PV :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p
private local instance homAtlasSrcVector : VectorBundle ℝ F PV :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := F) (E := V) p
private local instance homAtlasTgtFiber : FiberBundle G PE :=
  FiberBundle.pullback (B' := X) (F := G) (E := E) p
private local instance homAtlasTgtVector : VectorBundle ℝ G PE :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := G) (E := E) p

omit [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul ℝ (E m)] in
private theorem homAtlasCoordinates {x₀ x : X}
    (hv : p x ∈ (trivializationAt F V (p x₀)).baseSet)
    (he : p x ∈ (trivializationAt G E (p x₀)).baseSet)
    (A : V (p x) →L[ℝ] E (p x)) :
    ContinuousLinearMap.inCoordinates F PV G PE x₀ x x₀ x A =
      ContinuousLinearMap.inCoordinates F V G E (p x₀) (p x) (p x₀) (p x) A := by
  let e := trivializationAt F V (p x₀)
  let d := trivializationAt G E (p x₀)
  have hv' : x ∈ (trivializationAt F PV x₀).baseSet := hv
  have he' : x ∈ (trivializationAt G PE x₀).baseSet := he
  erw [ContinuousLinearMap.inCoordinates_eq (ϕ := (show PV x →L[ℝ] PE x from A)) hv' he',
    ContinuousLinearMap.inCoordinates_eq (ϕ := A) hv he]
  ext v
  change (d ⟨p x, A ((e.pullback p).symm x v)⟩).2 = (d ⟨p x, A (e.symm (p x) v)⟩).2
  rw [(e.pullback p).symm_apply hv']
  rfl

/-- A parameterized operator in the Hom of two pulled bundles is smooth exactly
when its base map and its lift into the original material Hom bundle are smooth. -/
theorem contMDiff_pullback_bundleHom_iff_material_lift :
    ContMDiff J (IX.prod 𝓘(ℝ, FG)) ∞
      (fun y => TotalSpace.mk' FG (E := fun x => PV x →L[ℝ] PE x) (k y) (L y)) ↔
      ContMDiff J IX ∞ k ∧
        ContMDiff J (IM.prod 𝓘(ℝ, FG)) ∞
          (fun y => TotalSpace.mk' FG (E := fun m => V m →L[ℝ] E m) (p (k y)) (L y)) := by
  let cX (i y : Y) := ContinuousLinearMap.inCoordinates F PV G PE (k i) (k y) (k i) (k y) (L y)
  let cM (i y : Y) := ContinuousLinearMap.inCoordinates F V G E
    (p (k i)) (p (k y)) (p (k i)) (p (k y)) (L y)
  have hc (i : Y) (hk : ContinuousAt k i) : cX i =ᶠ[𝓝 i] cM i := by
    let e := trivializationAt F V (p (k i))
    let d := trivializationAt G E (p (k i))
    have hp : ContinuousAt (fun y => p (k y)) i := p.contMDiff.continuous.continuousAt.comp hk
    filter_upwards [hp.preimage_mem_nhds (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V _)),
      hp.preimage_mem_nhds (d.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G E _))] with y hv he
    exact homAtlasCoordinates (F := F) (G := G) (V := V) (E := E) p hv he (L y)
  constructor
  · intro h
    have hk : ContMDiff J IX ∞ k := fun i => ((contMDiffAt_hom_bundle _).mp (h i)).1
    refine ⟨hk, fun i => (contMDiffAt_hom_bundle _).mpr ⟨(p.contMDiff.comp hk) i, ?_⟩⟩
    exact ((contMDiffAt_hom_bundle _).mp (h i)).2.congr_of_eventuallyEq
      (hc i (hk i).continuousAt).symm
  · rintro ⟨hk, h⟩ i
    exact (contMDiffAt_hom_bundle _).mpr ⟨hk i,
      ((contMDiffAt_hom_bundle _).mp (h i)).2.congr_of_eventuallyEq (hc i (hk i).continuousAt)⟩

#print axioms contMDiff_pullback_bundleHom_iff_material_lift

end CriticalEmbedding.NewBatch05
