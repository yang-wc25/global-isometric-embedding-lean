import CriticalEmbedding.NewBatch05.PullbackHomAtlas

noncomputable section

open Bundle Manifold
open scoped ContDiff Topology

namespace PullbackHomAtlasAudit

open CriticalEmbedding.NewBatch05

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

example :
    ContMDiff J (IX.prod 𝓘(ℝ, FG)) ∞
      (fun y => TotalSpace.mk' FG (E := fun x => PV x →L[ℝ] PE x) (k y) (L y)) ↔
      ContMDiff J IX ∞ k ∧
        ContMDiff J (IM.prod 𝓘(ℝ, FG)) ∞
          (fun y => TotalSpace.mk' FG (E := fun m => V m →L[ℝ] E m) (p (k y)) (L y)) :=
  contMDiff_pullback_bundleHom_iff_material_lift (F := F) (G := G) (V := V) (E := E) J p k L

end PullbackHomAtlasAudit

namespace PullbackHomAtlasAudit.Mark

open CriticalEmbedding.NewBatch05

local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IZ" => ModelWithCorners.prod IR IR
local notation "Opr" => ℝ →L[ℝ] ℝ
private abbrev πmark : ContMDiffMap IZ IR (ℝ × ℝ) ℝ ∞ :=
  ⟨Prod.fst, contMDiff_fst⟩
private abbrev lineBundle := Bundle.Trivial ℝ ℝ
local notation "PLine" => (πmark : ℝ × ℝ → ℝ) *ᵖ lineBundle

private local instance lineGroup (z : ℝ × ℝ) : AddCommGroup (PLine z) :=
  inferInstanceAs (AddCommGroup ℝ)
private local instance lineAdd (z : ℝ × ℝ) : IsTopologicalAddGroup (PLine z) :=
  inferInstanceAs (IsTopologicalAddGroup ℝ)
private local instance lineSmul (z : ℝ × ℝ) : ContinuousSMul ℝ (PLine z) :=
  inferInstanceAs (ContinuousSMul ℝ ℝ)
private local instance lineFiber : FiberBundle ℝ PLine :=
  FiberBundle.pullback (B' := ℝ × ℝ) (F := ℝ) (E := lineBundle) πmark
private local instance lineVector : VectorBundle ℝ ℝ PLine :=
  VectorBundle.pullback (B' := ℝ × ℝ) (𝕜 := ℝ) (F := ℝ) (E := lineBundle) πmark

private abbrev markedOperator (z : ℝ × ℝ) : Opr :=
  z.2 • ContinuousLinearMap.id ℝ ℝ

-- The two marks have exactly the same material point and different literal maps.
example :
    ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, Opr)) ∞
      (fun z => TotalSpace.mk' Opr (E := fun u => PLine u →L[ℝ] PLine u) z (markedOperator z)) ∧
      markedOperator (0, (0 : ℝ)) 1 ≠ markedOperator (0, (1 : ℝ)) 1 := by
  constructor
  · apply (contMDiff_pullback_bundleHom_iff_material_lift (F := ℝ) (G := ℝ)
      (V := lineBundle) (E := lineBundle) IZ πmark id markedOperator).mpr
    refine ⟨contMDiff_id, ?_⟩
    intro z
    refine (contMDiffAt_hom_bundle _).mpr ⟨(πmark.contMDiff z), ?_⟩
    have h : ContMDiff IZ 𝓘(ℝ, Opr) ∞ markedOperator :=
      contMDiff_snd.smul contMDiff_const
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using h z
  · norm_num [markedOperator]

end PullbackHomAtlasAudit.Mark

#check @CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift
#print axioms CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift
