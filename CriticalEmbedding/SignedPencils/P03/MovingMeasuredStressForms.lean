import CriticalEmbedding.SignedPencils.P03.MeasuredMaterialCubicCone
import CriticalEmbedding.Endpoint.PencilDimensionAssembly

/-!
# The moving material operator of the measured stress table

The original ordered stress coefficients and the covector coordinates
move on the same parameter space. Pull back the material's symmetric
stress on both arguments by the very same covector coordinate map.
At each frame pivot the resulting held space and compression residual
are identified with the original measured table.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open SignedPencilScratch
open GlobalEmbedding.Paper (supportedKernelRightBlock supportedRankKernelGraph supportedRankKernelChartOperator)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
open scoped ContDiff

section Family

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {X Z S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup S] [NormedSpace ℝ S] {n : ℕ}

private abbrev D (n : ℕ) := Fin n → ℝ

@[reducible] private local instance mmsfDualDNorm : NormedAddCommGroup (D n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfDualDSpace : NormedSpace ℝ (D n →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance mmsfDualXNorm : NormedAddCommGroup (X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfDualXSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance mmsfBilinDNorm : NormedAddCommGroup (D n →L[ℝ] D n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfBilinDSpace : NormedSpace ℝ (D n →L[ℝ] D n →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance mmsfBilinXDNorm : NormedAddCommGroup (X →L[ℝ] D n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfBilinXDSpace : NormedSpace ℝ (X →L[ℝ] D n →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance mmsfBilinXNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfBilinXSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance mmsfPullDualNorm : NormedAddCommGroup ((D n →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfPullDualSpace : NormedSpace ℝ ((D n →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) := inferInstance
@[reducible] private local instance mmsfPostBilinNorm : NormedAddCommGroup ((X →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfPostBilinSpace : NormedSpace ℝ ((X →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) := inferInstance
@[reducible] private local instance mmsfPreBilinNorm : NormedAddCommGroup ((D n →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] D n →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfPreBilinSpace : NormedSpace ℝ ((D n →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] D n →L[ℝ] ℝ)) := inferInstance
@[reducible] private local instance mmsfPullNorm : NormedAddCommGroup ((D n →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mmsfPullSpace : NormedSpace ℝ ((D n →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

/-- Pull a coordinate bilinear form back by one changing map on both
inputs. The operation stays linear in the original form. -/
private def pullStressInputs (L : X →L[ℝ] D n) :
    (D n →L[ℝ] D n →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ :=
  let pull := (ContinuousLinearMap.compL ℝ X (D n) ℝ).flip L
  ((ContinuousLinearMap.compL ℝ X (D n →L[ℝ] ℝ) (X →L[ℝ] ℝ)) pull).comp
    ((ContinuousLinearMap.compL ℝ X (D n) (D n →L[ℝ] ℝ)).flip L)

/-- The stress table from the coefficient frame and a covector frame.
The two inputs may vary with the same material mark and second reading. -/
def measuredStressMaterialOperator (J : Z →L[ℝ] PencilStressCoordinates n)
    (L : X →L[ℝ] (Fin n → ℝ)) : MaterialCubicOperator Z X :=
  (pullStressInputs L).comp ((materialStress n).comp J)

@[simp] theorem measuredStressMaterialOperator_apply (J : Z →L[ℝ] PencilStressCoordinates n)
    (L : X →L[ℝ] (Fin n → ℝ)) (v : Z) (x y : X) :
    measuredStressMaterialOperator J L v x y = materialStress n (J v) (L x) (L y) := rfl

section Smooth
set_option backward.isDefEq.respectTransparency false

private theorem pullStressInputs_smooth : ContDiff ℝ ∞ (pullStressInputs (X := X) (n := n)) := by
  let pull := (ContinuousLinearMap.compL ℝ X (D n) ℝ).flip
  exact ((ContinuousLinearMap.compL ℝ X (D n →L[ℝ] ℝ) (X →L[ℝ] ℝ)).contDiff.comp pull.contDiff).clm_comp
    (ContinuousLinearMap.compL ℝ X (D n) (D n →L[ℝ] ℝ)).flip.contDiff

theorem measuredStressMaterialOperator_smooth (O : Set S)
    (J : S → Z →L[ℝ] PencilStressCoordinates n) (L : S → X →L[ℝ] (Fin n → ℝ))
    (hJ : ContDiffOn ℝ ∞ J O) (hL : ContDiffOn ℝ ∞ L O) :
    ContDiffOn ℝ ∞ (fun s => measuredStressMaterialOperator (J s) (L s)) O :=
  (pullStressInputs_smooth.comp_contDiffOn hL).clm_comp (contDiffOn_const.clm_comp hJ)

end Smooth

theorem measuredStressMaterialOperator_injective (J : Z →L[ℝ] PencilStressCoordinates n)
    (L : X →L[ℝ] (Fin n → ℝ)) (hJ : Function.Injective J) (hL : Function.Surjective L) :
    Function.Injective (materialCubicForm (measuredStressMaterialOperator J L)) := by
  intro q v hv
  apply hJ
  apply materialStress_injective n
  ext a b
  obtain ⟨x,rfl⟩ := hL a
  obtain ⟨y,rfl⟩ := hL b
  exact DFunLike.congr_fun (DFunLike.congr_fun hv x) y

theorem measuredStressMaterialOperator_symm (J : Z →L[ℝ] PencilStressCoordinates n)
    (L : X →L[ℝ] (Fin n → ℝ)) (q : materialCubicHeld (measuredStressMaterialOperator J L)) (x y : X) :
    (q : LinearMap.BilinForm ℝ X) x y=(q : LinearMap.BilinForm ℝ X) y x := by
  obtain ⟨v,hv⟩ := q.property
  change (q : LinearMap.BilinForm ℝ X) x y=(q : LinearMap.BilinForm ℝ X) y x
  rw [← hv]
  exact materialStress_symm (J v) (L x) (L y)

end Family

section Table

variable {X Z E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (J : Z →L[ℝ] PencilStressCoordinates n) (hJ : J.range=B.ker)

private def basisCoordMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : ℕ} (b : Basis (Fin n) ℝ X) : X →L[ℝ] (Fin n → ℝ) :=
  b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap

private theorem basisCoordMap_surjective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : ℕ} (b : Basis (Fin n) ℝ X) : Function.Surjective (basisCoordMap b) :=
  b.equivFun.surjective

local notation "T" => measuredStressMaterialOperator J (basisCoordMap b)

theorem measuredStressMaterialOperator_original (q : Z) :
    materialCubicForm T q=pencilStressReading b (J q) := by ext x y; rfl

include hJ in
/-- A complete actual coefficient frame recovers the whole held stress
space, including when the frame changes between material marks. -/
theorem measuredStressMaterialOperator_held : materialCubicHeld T=measuredHeldForms b B := by
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    have hv : J v ∈ B.ker := hJ ▸ (show J v ∈ J.range from ⟨v,rfl⟩)
    exact ⟨⟨J v,hv⟩,(measuredStressMaterialOperator_original b J v).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨w,hw⟩ : (v : PencilStressCoordinates n) ∈ J.range := hJ.symm ▸ v.property
    exact ⟨w,(measuredStressMaterialOperator_original b J w).trans (congrArg (pencilStressReading b) hw)⟩

/-- The actual ordered coefficient chart identifies its entire domain
with the kernel of the measured table. -/
def measuredStressCoefficientFrame (hi : Function.Injective J) : Z ≃ₗ[ℝ] B.ker :=
  (LinearEquiv.ofInjective J.toLinearMap hi).trans (LinearEquiv.ofEq _ _ hJ)

theorem measuredStressCoefficientFrame_val (hi : Function.Injective J) (z : Z) :
    (measuredStressCoefficientFrame B J hJ hi z : PencilStressCoordinates n)=J z := rfl

set_option backward.isDefEq.respectTransparency false in
set_option diagnostics true in
private theorem supportedMaterialResidual_to_measured_aux (hi : Function.Injective J) (D : B.ker →ₗ[ℝ] E)
    (T₀ : MaterialCubicOperator Z X) (hheld : materialCubicHeld T₀ = measuredHeldForms b B)
    (horig : ∀ z, materialCubicForm T₀ z = pencilStressReading b (J z))
    (hT : Function.Injective (materialCubicForm T₀)) (C : Z →L[ℝ] E)
    (hC : ∀ z, C z = D (measuredStressCoefficientFrame B J hJ hi z)) :
    (supportedMaterialResidual T₀ hT C).comp
      (LinearEquiv.ofEq (materialCubicHeld T₀) (measuredHeldForms b B) hheld).symm.toLinearMap =
      measuredHeldResidual b B D := by
  let j := measuredStressCoefficientFrame B J hJ hi
  apply LinearMap.ext
  intro q
  obtain ⟨v,rfl⟩ := (measuredHeldEquiv b B).surjective q
  obtain ⟨z,rfl⟩ := j.surjective v
  let e' := LinearEquiv.ofEq (materialCubicHeld T₀) (measuredHeldForms b B) hheld
  have he : e' (materialCubicRow T₀ z) = measuredHeldEquiv b B (j z) := by
    apply Subtype.ext
    exact horig z
  have hback : e'.symm (measuredHeldEquiv b B (j z)) = materialCubicRow T₀ z := by
    rw [← he, e'.symm_apply_apply]
  change supportedMaterialResidual T₀ hT C (e'.symm (measuredHeldEquiv b B (j z))) = _
  rw [hback, supportedMaterialResidual_row, measuredHeldResidual_apply, hC z]

set_option backward.isDefEq.respectTransparency false in
/-- Transport one material residual through equal held subspaces.
The result equals the actual residual on the complete measured table.
The equality of the two full rows is proved on every ambient input. -/
theorem supportedMaterialResidual_to_measured (hi : Function.Injective J) (D : B.ker →ₗ[ℝ] E) :
    let T₀ := measuredStressMaterialOperator J (basisCoordMap b)
    let j := measuredStressCoefficientFrame B J hJ hi
    let hT := measuredStressMaterialOperator_injective J (basisCoordMap b) hi (basisCoordMap_surjective b)
    let C := (D.comp j.toLinearMap).toContinuousLinearMap
    (supportedMaterialResidual T₀ hT C).comp
      (LinearEquiv.ofEq _ _ (measuredStressMaterialOperator_held b B J hJ)).symm.toLinearMap =
      measuredHeldResidual b B D :=
  supportedMaterialResidual_to_measured_aux b B J hJ hi D
    (measuredStressMaterialOperator J (basisCoordMap b))
    (measuredStressMaterialOperator_held b B J hJ)
    (measuredStressMaterialOperator_original b J)
    (measuredStressMaterialOperator_injective J (basisCoordMap b) hi (basisCoordMap_surjective b))
    (D.comp (measuredStressCoefficientFrame B J hJ hi).toLinearMap).toContinuousLinearMap
    (fun _ => rfl)

end Table

section Transport

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]

/-- Equality of the whole held subspace and its measurement transports
predicates of the original pencil, including its left and right kernels. -/
private theorem held_predicate_transport
    {W W' : Submodule ℝ (LinearMap.BilinForm ℝ X)} (hW : W=W') (C : W →ₗ[ℝ] E) (D : W' →ₗ[ℝ] E)
    (hD : C.comp (LinearEquiv.ofEq _ _ hW).symm.toLinearMap=D)
    (L : (A : Submodule ℝ (LinearMap.BilinForm ℝ X)) → (A →ₗ[ℝ] E) → Prop) :
    L W C ↔ L W' D := by
  subst W'
  have h : C=D := by
    calc
      C = C.comp (LinearEquiv.ofEq W W rfl).symm.toLinearMap := by ext q; rfl
      _ = D := hD
  rw [h]

end Transport

section OriginalTable

variable {M V X Z N J : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype J] {n p : ℕ}


/-- The held free-direction bounds and active label assumptions, followed
by the equation atlas on exactly the same residual pencil. -/
def measuredCubicConeConclusion (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] N) (β : J → X) (mask : J → ℝ) (n b e l : ℕ) : Prop :=
  let d := n-1-96*96
  ∀ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β j) → finrank ℝ P ≤ l →
    (∀ L : Finset J, L.card=b → span ℝ (v '' (L : Set J))=⊤) →
    e+b ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1 →
    (∀ L : Finset J, L.card=e → (∀ j ∈ L, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P v mask '' (L : Set J))=⊤) →
    ∀ J₀ R : ℕ, (∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀) →
    (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J₀) →
    (∀ w : C.ker, w ≠ 0 → R ≤ finrank ℝ (kernelForm W C w).range) →
    96*4+finrank ℝ X < d+R → 96*4+J₀ < d → MaterialCubicConicCharts W C P β mask 96

/-- At every material pivot all inputs of the cubic election now refer
to the original measured held table. A single original rotation works
for all its marks. The coefficient and coordinate frames, labels and
mask use the same moving mark and second reading. -/
theorem ae_original_measured_stress_table_cubic_cones
    (anchor : Z →L[ℝ] N) (hanchor : Function.Surjective anchor)
    (frame : M × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : M × V → X →L[ℝ] (Fin n → ℝ)) (β : M × V → J → X) (mask : M × V → J → ℝ)
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20) (U : Set (M × V)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ frame U) (hr : ContDiffOn ℝ ∞ read U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (Ω : Set (RealChartSpace p × M)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × M → Z →L[ℝ] N) (second : RealChartSpace p × M → V)
    (hpivot : ∀ z ∈ Ω, (supportedKernelRightBlock (supportedRankKernelChartOperator anchor hanchor (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor hanchor (C z),second z)) Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun q => (supportedRankKernelGraph anchor hanchor (C (q,z.2)),
      second (q,z.2))) z.1)) (b e l : ℕ) (hl : l ≤ n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a : M, (q,a) ∈ Ω →
      let s := (a,second (q,a))
      s ∈ U → ∀ (basis : Basis (Fin n) ℝ X)
        (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)),
      read s=basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      ∀ hJ : (frame s).range=B.ker, ∀ hi : Function.Injective (frame s),
      let j := measuredStressCoefficientFrame B (frame s) hJ hi
      let D := (C (q,a)).toLinearMap.comp j.symm.toLinearMap
      measuredCubicConeConclusion (measuredHeldForms basis B) (measuredHeldResidual basis B D)
        (β s) (mask s) n b e l := by
  classical
  let T := fun s => measuredStressMaterialOperator (frame s) (read s)
  have hall := ae_supported_material_cubic_cones anchor hanchor T β mask hn hZ hN hlarge hmark U hU
    (measuredStressMaterialOperator_smooth U frame read hf hr) hβ hm Ω hΩ C second hpivot hΨ hraw b e l hl
  filter_upwards [hall] with q hq
  intro a hΩ' s hs basis B hread hJ hi
  let W := materialCubicHeld (T s)
  have hr : Function.Surjective (read s) := by rw [hread]; exact basis.equivFun.surjective
  have hM := measuredStressMaterialOperator_injective (frame s) (read s) hi hr
  let D := supportedMaterialResidual (T s) hM (C (q,a))
  let j := measuredStressCoefficientFrame B (frame s) hJ hi
  let D' := (C (q,a)).toLinearMap.comp j.symm.toLinearMap
  let L := fun (A : Submodule ℝ (LinearMap.BilinForm ℝ X)) (F : A →ₗ[ℝ] N) =>
    measuredCubicConeConclusion A F (β s) (mask s) n b e l
  have hactual : L W D := by
    intro P v hv hp hgen hbudget herase J₀ R hsingle hdouble hR hleft hright
    exact hq a hΩ' hs hM P v hv hp hgen hbudget herase
      (measuredStressMaterialOperator_symm (frame s) (read s)) J₀ R hsingle hdouble hR hleft hright
  have hW : W=measuredHeldForms basis B := by
    change materialCubicHeld (measuredStressMaterialOperator (frame s) (read s))=_
    rw [hread]
    exact measuredStressMaterialOperator_held basis B (frame s) hJ
  have hD : D.comp (LinearEquiv.ofEq _ _ hW).symm.toLinearMap=measuredHeldResidual basis B D' := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (measuredHeldEquiv basis B).surjective y
    obtain ⟨z,rfl⟩ := j.surjective v
    let e' := LinearEquiv.ofEq _ _ hW
    have he : e' (materialCubicRow (T s) z)=measuredHeldEquiv basis B (j z) := by
      apply Subtype.ext
      change materialCubicForm (measuredStressMaterialOperator (frame s) (read s)) z=pencilStressReading basis (frame s z)
      rw [hread]
      exact measuredStressMaterialOperator_original basis (frame s) z
    have hback : e'.symm (measuredHeldEquiv basis B (j z))=materialCubicRow (T s) z := by rw [← he,e'.symm_apply_apply]
    change supportedMaterialResidual (T s) hM (C (q,a)) (e'.symm (measuredHeldEquiv basis B (j z)))=_
    rw [hback,supportedMaterialResidual_row,measuredHeldResidual_apply]
    change C (q,a) z=C (q,a) (j.symm (j z))
    rw [j.symm_apply_apply]
  exact (held_predicate_transport hW D (measuredHeldResidual basis B D') hD L).mp hactual

end OriginalTable

end CriticalEmbedding.SignedPencils.P03
