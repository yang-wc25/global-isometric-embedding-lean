import CriticalEmbedding.NewBatch05.MaterialKernelPullback

/-! # Changing the order of the material parameters

Move the pulse past the angular parameter in the actual ambient and kernel total spaces.
Each map changes its base point by the product permutation and keeps the material vector.
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {EM HM M ED HD D ET HT Θ : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
  [TopologicalSpace D] [ChartedSpace HD D] {ID : ModelWithCorners ℝ ED HD}
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [TopologicalSpace Θ] [ChartedSpace HT Θ] {IT : ModelWithCorners ℝ ET HT}

private abbrev orderFirst (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ ED HD) :
    ContMDiffMap (I.prod J) I (M × D) M ∞ := ⟨Prod.fst, contMDiff_fst⟩

local notation "Z" => (M × D) × Θ
local notation "A" => M × Θ
local notation "B" => (M × Θ) × D
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM ID) IT
local notation "IA" => ModelWithCorners.prod IM IT
local notation "IB" => ModelWithCorners.prod (ModelWithCorners.prod IM IT) ID
local notation "pZ" => ContMDiffMap.comp (orderFirst (M := M) (D := D) IM ID)
  (orderFirst (M := M × D) (D := Θ) (ModelWithCorners.prod IM ID) IT)
local notation "pA" => orderFirst (M := M) (D := Θ) IM IT
local notation "pB" => orderFirst (M := M × Θ) (D := D) (ModelWithCorners.prod IM IT) ID
local notation "pC" => ContMDiffMap.comp pA pB

private def materialOrder : Diffeomorph IZ IB Z B ∞ where
  toEquiv := ((Equiv.prodAssoc M D Θ).trans
    ((Equiv.refl M).prodCongr (Diffeomorph.prodComm ID IT D Θ ∞).toEquiv)).trans
      (Equiv.prodAssoc M Θ D).symm
  contMDiff_toFun :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  contMDiff_invFun :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)

local notation "σ" => materialOrder (M := M) (D := D) (Θ := Θ) (IM := IM) (ID := ID) (IT := IT)

private theorem orderFiberNonempty (F : Type*) [TopologicalSpace F] [Nonempty F]
    (V : M → Type*) [∀ m, TopologicalSpace (V m)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] (m : M) : Nonempty (V m) := by
  obtain ⟨⟨_, v⟩, rfl⟩ := FiberBundle.surjective_proj F V m
  exact ⟨v⟩

private local instance orderPullbackBundle {F : Type*} [TopologicalSpace F] [Nonempty F]
    {V : M → Type*} [∀ m, TopologicalSpace (V m)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] (p : ContMDiffMap ID IM D M ∞) :
    FiberBundle F ((p : D → M) *ᵖ V) := by
  let _ := orderFiberNonempty F V
  exact FiberBundle.pullback (B' := D) (F := F) (E := V) p

section Ambient

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
  [∀ m, TopologicalSpace (V m)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (pA : A → M) *ᵖ V
local notation "VB" => (pB : B → A) *ᵖ VA
local notation "VC" => (pC : B → M) *ᵖ V

/-- Changing the order of the parameters on the actual material ambient bundle. -/
def materialOrderAmbientDiffeomorph :
    Diffeomorph ((IZ).prod 𝓘(ℝ, F)) ((IB).prod 𝓘(ℝ, F)) (TotalSpace F VZ) (TotalSpace F VB) ∞ := by
  let _ := orderFiberNonempty F V
  let e : TotalSpace F VZ ≃ TotalSpace F VC :=
    ⟨fun u => ⟨σ u.proj, u.snd⟩, fun v => ⟨(σ).symm v.proj, v.snd⟩, fun _ => rfl, fun _ => rfl⟩
  let f : Diffeomorph ((IZ).prod 𝓘(ℝ, F)) ((IB).prod 𝓘(ℝ, F)) (TotalSpace F VZ) (TotalSpace F VC) ∞ := {
    toEquiv := e
    contMDiff_toFun := by
      obtain ⟨hb, hv⟩ := (contMDiff_into_pullback_iff (F := F) (E := V)
        ((IZ).prod 𝓘(ℝ, F)) pZ id).mp contMDiff_id
      exact (contMDiff_into_pullback_iff (F := F) (E := V) ((IZ).prod 𝓘(ℝ, F)) pC e).mpr
        ⟨(σ).contMDiff.comp hb, hv⟩
    contMDiff_invFun := by
      obtain ⟨hb, hv⟩ := (contMDiff_into_pullback_iff (F := F) (E := V)
        ((IB).prod 𝓘(ℝ, F)) pC id).mp contMDiff_id
      exact (contMDiff_into_pullback_iff (F := F) (E := V) ((IB).prod 𝓘(ℝ, F)) pZ e.symm).mpr
        ⟨(σ).symm.contMDiff.comp hb, hv⟩ }
  exact f.trans (pullbackCompositionDiffeomorph F V pA pB).symm

local notation "amb" => materialOrderAmbientDiffeomorph (IM := IM) (ID := ID) (IT := IT) F V

theorem materialOrderAmbientDiffeomorph_apply (u : TotalSpace F VZ) :
    amb u = TotalSpace.mk' F (E := VB) ((u.proj.1.1, u.proj.2), u.proj.1.2) u.snd := rfl

theorem materialOrderAmbientDiffeomorph_symm_apply (v : TotalSpace F VB) :
    (amb).symm v = TotalSpace.mk' F (E := VZ) ((v.proj.1.1, v.proj.2), v.proj.1.2) v.snd := rfl

end Ambient

section Kernel

private local instance orderPullbackNorm {V : M → Type*} [∀ m, NormedAddCommGroup (V m)]
    (f : D → M) (d : D) : NormedAddCommGroup ((f *ᵖ V) d) :=
  inferInstanceAs (NormedAddCommGroup (V (f d)))

private local instance orderPullbackSpace {V : M → Type*} [∀ m, NormedAddCommGroup (V m)]
    [∀ m, NormedSpace ℝ (V m)] (f : D → M) (d : D) : NormedSpace ℝ ((f *ᵖ V) d) :=
  inferInstanceAs (NormedSpace ℝ (V (f d)))

private local instance orderPullbackVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (p : ContMDiffMap ID IM D M ∞) : VectorBundle ℝ F ((p : D → M) *ᵖ V) :=
  VectorBundle.pullback (B' := D) (𝕜 := ℝ) (F := F) (E := V) p

private local instance orderPullbackSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V IM]
    (p : ContMDiffMap ID IM D M ∞) : ContMDiffVectorBundle ∞ F ((p : D → M) *ᵖ V) ID :=
  ContMDiffVectorBundle.pullback F V ID p

variable (F W : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (V : M → Type*)
  [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IM]

local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (pA : A → M) *ᵖ V
local notation "VB" => (pB : B → A) *ᵖ VA
local notation "VC" => (pC : B → M) *ᵖ V

variable
  (H : (z : Z) → V z.1.1 →L[ℝ] W)
  (hH : ContMDiff IZ ((IZ).prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun z => TotalSpace.mk' (F →L[ℝ] W)
    (E := fun x => VZ x →L[ℝ] (Bundle.Trivial Z W) x) z (H z)))
  (ho : ∀ z, Function.Surjective (H z))

local notation "HMv" => fun b : B => H ((b.1.1,b.2),b.1.2)
local notation "TZ" => Bundle.Trivial Z W
local notation "TB" => Bundle.Trivial B W
local notation "K₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IM] in
private theorem orderMovingSmooth :
    ContMDiff IB ((IB).prod 𝓘(ℝ,F →L[ℝ] W)) ∞ (fun b => TotalSpace.mk' (F →L[ℝ] W)
      (E := fun x => VB x →L[ℝ] TB x) b ((HMv) b)) :=
  fun b => (contMDiff_material_fixed_mark_rows (F := F) (IM := IM) (ID := ID) (IT := IT)
    H hH b.2 b.1.2).2.2 b

local notation "hmv" => orderMovingSmooth F W V H hH
local notation "omv" => fun b : B => ho ((b.1.1,b.2),b.1.2)
local notation "Az" => euclideanModelPrebundle (bundleKernelPrebundle F W IZ VZ TZ H hH ho)
local notation "Ab" => euclideanModelPrebundle (bundleKernelPrebundle F W IB VB TB HMv hmv omv)
local notation "Kz" => fun z : Z => (H z).ker
local notation "Kb" => fun b : B => ((HMv) b).ker
local notation "amb" => materialOrderAmbientDiffeomorph (IM := IM) (ID := ID) (IT := IT) F V

/-- Changing parameter order in the original Euclidean-model atlases of the two kernels. -/
def materialOrderKernelDiffeomorph :
    letI := (Az).totalSpaceTopology
    letI := (Az).toFiberBundle
    letI := (Ab).totalSpaceTopology
    letI := (Ab).toFiberBundle
    Diffeomorph ((IZ).prod 𝓘(ℝ,K₂)) ((IB).prod 𝓘(ℝ,K₂)) (TotalSpace K₂ Kz) (TotalSpace K₂ Kb) ∞ := by
  letI := (Az).totalSpaceTopology
  letI := (Az).toFiberBundle
  letI := (Ab).totalSpaceTopology
  letI := (Ab).toFiberBundle
  let e : TotalSpace K₂ Kz ≃ TotalSpace K₂ Kb :=
    ⟨fun u => ⟨σ u.proj, u.snd⟩, fun v => ⟨(σ).symm v.proj, v.snd⟩, fun _ => rfl, fun _ => rfl⟩
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · have h₁ := (euclideanKernel_param_contMDiff_iff IZ F W VZ TZ H hH ho
      ((IZ).prod 𝓘(ℝ,K₂)) id).mp contMDiff_id
    exact (euclideanKernel_param_contMDiff_iff IB F W VB TB HMv hmv omv
      ((IZ).prod 𝓘(ℝ,K₂)) e).mpr ((amb).contMDiff.comp h₁)
  · have h₂ := (euclideanKernel_param_contMDiff_iff IB F W VB TB HMv hmv omv
      ((IB).prod 𝓘(ℝ,K₂)) id).mp contMDiff_id
    exact (euclideanKernel_param_contMDiff_iff IZ F W VZ TZ H hH ho
      ((IB).prod 𝓘(ℝ,K₂)) e.symm).mpr ((amb).symm.contMDiff.comp h₂)

local notation "κ" => materialOrderKernelDiffeomorph F W V H hH ho

theorem materialOrderKernelDiffeomorph_apply (u : TotalSpace K₂ Kz) :
    κ u = TotalSpace.mk' K₂ (E := Kb) ((u.proj.1.1, u.proj.2), u.proj.1.2) u.snd := rfl

theorem materialOrderKernelDiffeomorph_symm_apply (v : TotalSpace K₂ Kb) :
    letI := (Az).totalSpaceTopology
    letI := (Az).toFiberBundle
    letI := (Ab).totalSpaceTopology
    letI := (Ab).toFiberBundle
    (κ).symm v = TotalSpace.mk' K₂ (E := Kz) ((v.proj.1.1, v.proj.2), v.proj.1.2) v.snd := rfl

end Kernel

#print axioms materialOrderAmbientDiffeomorph
#print axioms materialOrderAmbientDiffeomorph_apply
#print axioms materialOrderAmbientDiffeomorph_symm_apply
#print axioms materialOrderKernelDiffeomorph
#print axioms materialOrderKernelDiffeomorph_apply
#print axioms materialOrderKernelDiffeomorph_symm_apply

end CriticalEmbedding.NewBatch05
