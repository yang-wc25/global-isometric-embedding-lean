import CriticalEmbedding.SignedPencils.P03.MaterialSignedGroupAssembly
import CriticalEmbedding.SignedPencils.P03.NormalizedCubicFailureCone
import CriticalEmbedding.Endpoint.SignedGroupAssembly

/-!
# Installation of one elected material group patch

The plane, its normalization functional and the whole parametrized image
are those used for group election. Translation of the source chart places
any of its actual marks at the origin of the installed chart.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule SignedPencilScratch GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {X S F Y I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y}

local notation "Cov" => StrongDual ℝ X
local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)
set_option maxHeartbeats 2000000

/-- A single actual direction with equal left and right nullities determines
whether the entire held pencil is square. -/
private theorem square_of_material_nullities
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ V)) (D : W →ₗ[ℝ] E) (u : V)
    (h : finrank ℝ (leftAt W D u) = finrank ℝ (rightAt W D u)) :
    finrank ℝ D.ker = finrank ℝ V := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let A := (kernelForm W D).flip u
  have hdual : finrank ℝ A.flip.range = finrank ℝ A.range := by
    change finrank ℝ (A.dualMap.comp (Module.evalEquiv ℝ V).toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  change finrank ℝ A.ker = finrank ℝ A.flip.ker at h
  have hleft := A.finrank_range_add_finrank_ker
  have hright := A.flip.finrank_range_add_finrank_ker
  omega

variable (a : InstalledPencilRows j C b B R) (hC : Function.Surjective C)
    {τ : C.ker} {s : ℝ} {bad : Set (StrongDual ℝ X)} {β : I → StrongDual ℝ X} {mask : I → ℝ} {k : ℕ}

/-- Every point of the elected material chart has the required physical
rank, sign and normal on the actual normalized tangent hyperplane. -/
private theorem physical_point_of_material_chart
    (H : MaterialSignedGroupPatch W₀ C₀ (a.group_surjective hC) (a.groupKernel τ)
      s bad β mask 96 (installedGroupCount n) k)
    (hsquare : finrank ℝ (C₀).ker = finrank ℝ Cov) (y : Fin H.chart.d → ℝ) (hy : y ∈ H.chart.U) :
    PhysicalSheetPoint j C τ s 96 H.plane H.chart.ell.toContinuousLinearMap (H.chart.φ y) := by
  let u := H.chart.φ y
  let l : StrongDual ℝ Cov := H.chart.ell.toContinuousLinearMap
  have hu : u ∈ H.plane := H.inPlane y hy
  have hnorm : l u = 1 := H.chart.normalized y hy
  have hrr : finrank ℝ (rightAt W₀ C₀ u) = 96 := H.chart.rightDimension y hy
  refine ⟨hu,hnorm,?_,?_,?_,?_,?_⟩
  · intro hzero
    have hz : l u = 0 := by change l (H.chart.φ y) = 0; rw [hzero, map_zero]
    exact zero_ne_one (hz.symm.trans hnorm)
  · have hs := H.chart.signed y hy
    rw [a.groupForm] at hs
    exact hs
  · rw [a.groupRight]
    exact hrr
  · exact (a.groupLeft u).finrank_eq.trans
      ((leftAt_finrank_eq_rightAt_of_square W₀ C₀ hsquare u).trans hrr)
  · exact materialChart_normal_surjective (mixedStressRieszPencil j C) H.plane H.plane le_rfl
      (⟨u,hu⟩ : H.plane) l hnorm
      ((installed_normal_iff_intrinsic_schur a H.plane u).mpr (H.normal y hy))

/-- At any chosen parameter of the original material patch, the installed
chart is a translation of that very patch. The selected frames use its
entire original image as their sheet. -/
theorem material_installed_group_patch_at [Fintype I] (hrows : a.heldTensorEntries)
    (H : MaterialSignedGroupPatch W₀ C₀ (a.group_surjective hC) (a.groupKernel τ)
      s bad β mask 96 (installedGroupCount n) k)
    (y₀ : Fin H.chart.d → ℝ) (hy₀ : y₀ ∈ H.chart.U) :
    ∃ P : InstalledGroupChart j C τ s H.plane H.chart.ell.toContinuousLinearMap (H.chart.φ y₀),
      P.carrier = H.chart.φ '' H.chart.U ∧ AnalyticOnNhd ℝ P.φ P.U ∧
        Nonempty (InstalledGroupFrames a hC τ s (H.chart.φ '' H.chart.U) β mask) := by
  classical
  obtain ⟨f⟩ := a.frames_of_steps hC hrows τ s (H.chart.φ '' H.chart.U) β mask H.step
  have hG : 0 < installedGroupCount n := by
    have hd := H.dimension
    have hk := H.planeDimension
    have hle := H.plane.finrank_le
    rw [installed_cotangent_finrank b] at hle
    unfold installedGroupCount
    omega
  let v := f.mark ⟨0,hG⟩
  have hL : finrank ℝ (leftAt W₀ C₀ v.u) = 96 := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis v.leftBasis
  have hR : finrank ℝ (rightAt W₀ C₀ v.u) = 96 := by
    obtain ⟨z,hz,he⟩ := v.onSheet
    exact he ▸ H.chart.rightDimension z hz
  have hsq := square_of_material_nullities W₀ C₀ v.u (hL.trans hR.symm)
  let t : (Fin H.chart.d → ℝ) → (Fin H.chart.d → ℝ) := fun y => y + y₀
  let U := t ⁻¹' H.chart.U
  have hopen : IsOpen U := H.chart.openU.preimage (continuous_id.add continuous_const)
  have ht : MapsTo t U H.chart.U := fun _ hy => hy
  have han : AnalyticOnNhd ℝ (H.chart.φ ∘ t) U := by
    intro y hy
    exact (H.analytic (t y) (ht hy)).comp (analyticAt_id.add analyticAt_const)
  let P : InstalledGroupChart j C τ s H.plane H.chart.ell.toContinuousLinearMap (H.chart.φ y₀) := {
    d := H.chart.d
    dimension := H.dimension.trans H.planeDimension.symm
    φ := H.chart.φ ∘ t
    read := H.chart.read
    offset := H.chart.offset - y₀
    U := U
    openU := hopen
    zero_mem := by change 0 + y₀ ∈ H.chart.U; simpa only [zero_add] using hy₀
    origin := by simp [t]
    smooth := han.contDiffOn hopen.uniqueDiffOn
    read_eq := by
      intro y hy
      change H.chart.read (H.chart.φ (t y)) + (H.chart.offset-y₀) = y
      rw [← add_sub_assoc,H.chart.read_eq (t y) (ht hy)]
      exact add_sub_cancel_right y y₀
    point := fun y hy => physical_point_of_material_chart a hC H hsq (t y) (ht hy) }
  refine ⟨P,?_,han,⟨f⟩⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨t y,ht hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have he : t (y-y₀) = y := sub_add_cancel y y₀
    refine ⟨y-y₀,show t (y-y₀) ∈ H.chart.U from he.symm ▸ hy,?_⟩
    exact congrArg H.chart.φ he

/-- The groups, patch and `onPatch` fields of the physical mark all have
one and the same elected material image. -/
theorem material_installed_group_patch [Fintype I] (hrows : a.heldTensorEntries)
    (H : MaterialSignedGroupPatch W₀ C₀ (a.group_surjective hC) (a.groupKernel τ)
      s bad β mask 96 (installedGroupCount n) k) :
    ∃ y₀ ∈ H.chart.U,
      ∃ P : InstalledGroupChart j C τ s H.plane H.chart.ell.toContinuousLinearMap (H.chart.φ y₀),
        ∃ f : InstalledGroupFrames a hC τ s (H.chart.φ '' H.chart.U) β mask,
          (H.chart.φ '' H.chart.U ⊆ P.carrier) ∧ P.carrier = H.chart.φ '' H.chart.U ∧
            AnalyticOnNhd ℝ P.φ P.U ∧ ∀ g, (f.mark g).u ∈ P.carrier := by
  obtain ⟨y₀,hy₀⟩ := H.chart.nonemptyU
  obtain ⟨P,hP,ha,⟨f⟩⟩ := material_installed_group_patch_at a hC hrows H y₀ hy₀
  have hsub : H.chart.φ '' H.chart.U ⊆ P.carrier := hP.ge
  exact ⟨y₀,hy₀,P,f,hsub,hP,ha,fun g => hsub (f.mark g).onSheet⟩

end CriticalEmbedding.SignedPencils.P03
