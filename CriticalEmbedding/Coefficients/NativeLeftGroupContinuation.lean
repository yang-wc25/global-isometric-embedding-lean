import CriticalEmbedding.Coefficients.NativeRegularSignedGroups

/-! The transpose of each elected directional pencil continues all of
its previously chosen left stresses. The common neighborhood preserves
the full simultaneous independence of all groups in one kernel frame. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Transpose

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "enc" => cubicKernelCoordinatesEquiv (Module.Dual ℝ K)

def signedLeftReading : (X →L[ℝ] Y) →ₗ[ℝ] K →ₗ[ℝ] Module.Dual ℝ X :=
  { toFun := fun A => ((enc).symm.toLinearMap.comp A.toLinearMap).flip
    map_add' := fun A B => by
      ext t v
      change (enc).symm (A v+B v) t=(enc).symm (A v) t+(enc).symm (B v) t
      rw [map_add] <;> rfl
    map_smul' := fun c A => by
      ext t v
      change (enc).symm (c • A v) t=c*(enc).symm (A v) t
      rw [map_smul] <;> rfl }

/-- The original right and left nullities agree for every member of a
square family, including at a change of rank. -/
theorem signedLeftReading_nullity (square : finrank ℝ K=finrank ℝ X) (A : X →L[ℝ] Y) :
    finrank ℝ (signedLeftReading A).ker=finrank ℝ A.ker := by
  let L := signedLeftReading A
  have kerR : L.flip.ker=A.ker := by
    ext v
    change (enc).symm (A v)=0 ↔ A v=0
    exact (enc).symm.map_eq_zero_iff
  have rank : finrank ℝ L.flip.range=finrank ℝ L.range := by
    change finrank ℝ (L.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range=_
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),LinearMap.finrank_range_dualMap_eq_finrank_range]
  have left := L.finrank_range_add_finrank_ker
  have right := L.flip.finrank_range_add_finrank_ker
  rw [rank,kerR] at right
  change finrank ℝ L.ker=_
  omega

variable {Z κ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype κ]

/-- On an open constant-right-nullity family the continuation of a
specified left basis is smooth in the original parameter. Every value
of the continued frame is a basis of the full left kernel there. -/
theorem continue_left_reader_basis (square : finrank ℝ K=finrank ℝ X)
    (A : Z → X →L[ℝ] Y) (U : Set Z) (op : IsOpen U) (z : Z) (hz : z∈U)
    (sm : ContDiffOn ℝ ∞ A U) (rank : ∀ w∈U,finrank ℝ (A w).ker=finrank ℝ (A z).ker)
    (b : Basis κ ℝ (signedLeftReading (A z)).ker) :
    ∃ (V : Set Z) (l : Z → κ → CubicKernelCoordinates K),IsOpen V ∧ z∈V ∧ V⊆U ∧
      (∀ i,l z i=cubicKernelCoordinatesEquiv K (b i:K)) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => l w i) V) ∧
      ∀ w∈V,∃ b' : Basis κ ℝ (signedLeftReading (A w)).ker,
        ∀ i,(b' i : K)=(cubicKernelCoordinatesEquiv K).symm (l w i) := by
  obtain ⟨O,frame,hO,center,initial,analytic,bases⟩ := analytic_kernel_basis_chart signedLeftReading (A z) b
  let V := U∩A ⁻¹' O
  have openV : IsOpen V := sm.continuousOn.isOpen_inter_preimage op hO
  refine ⟨V,fun w => frame (A w),openV,⟨hz,center⟩,inter_subset_left,initial,?_,?_⟩
  · intro i w hw
    exact ((analytic i (A w) hw.2).contDiffAt.comp w (sm.contDiffAt (op.mem_nhds hw.1))).contDiffWithinAt
  · intro w hw
    exact bases (A w) hw.2 ((signedLeftReading_nullity square (A w)).trans
      ((rank w hw.1).trans (signedLeftReading_nullity square (A z)).symm))

end Transpose

section Groups

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance leftFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
variable {hC : Surjective C} {τ : C.ker} {sign : ℝ} {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
  {β : J → X} {mask : J → ℝ} {n : ℕ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "G" n:arg => Fin (n/(17*96))
local notation "Op" => originalDirectionOperator W C

theorem signedLeftReading_original (u : X) : signedLeftReading (Op u)=(kernelForm W C).flip u := by
  ext t v
  change (cubicKernelCoordinatesEquiv _).symm (Op u v) t=_
  rw [originalDirectionOperator_apply,LinearEquiv.symm_apply_apply] <;> rfl

/-- The finite set of left bases can be continued simultaneously along
the selected directions. The independent objects live in one fixed
coordinate space for the original kernel, so independence is open on
the common material neighborhood. -/
theorem RegularSignedGroupFamily.continue_left_frames
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (A : G n → Z → X →L[ℝ] Y)
    (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U) (sm : ∀ j,ContDiffOn ℝ ∞ (A j) U)
    (center : ∀ j,A j z=Op (F.mark j).u) (rank : ∀ j w,w∈U → finrank ℝ (A j w).ker=96) :
    ∃ (V : Set Z) (l : G n → Z → Fin 96 → CubicKernelCoordinates C.ker),IsOpen V ∧ z∈V ∧ V⊆U ∧
      (∀ j i,l j z i=cubicKernelCoordinatesEquiv _ ((F.mark j).leftVector i)) ∧
      (∀ j i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,LinearIndependent ℝ (fun i : G n × Fin 96 => l i.1 w i.2) ∧
        ∀ j,∃ b : Basis (Fin 96) ℝ (signedLeftReading (A j w)).ker,
          ∀ i,(b i : C.ker)=(cubicKernelCoordinatesEquiv _).symm (l j w i) := by
  let e := cubicKernelCoordinatesEquiv C.ker
  have base (j : G n) : (signedLeftReading (A j z)).ker=leftAt W C (F.mark j).u := by
    rw [center,signedLeftReading_original] <;> rfl
  let b (j : G n) := (F.mark j).leftBasis.map (LinearEquiv.ofEq _ _ (base j).symm)
  have init (j : G n) (i : Fin 96) : (b j i:C.ker)=(F.mark j).leftVector i := by
    simp only [b, Module.Basis.map_apply] <;> rfl
  choose V l hV zV sub atZ smooth basis using fun j : G n =>
    continue_left_reader_basis square (A j) U op z hz (sm j)
      (fun w hw => (rank j w hw).trans (rank j z hz).symm) (b j)
  let O := U∩⋂ j,V j
  have oO : IsOpen O := op.inter (isOpen_iInter_of_finite hV)
  have zO : z∈O := ⟨hz,mem_iInter.mpr zV⟩
  have inc (j : G n) : O⊆V j := fun _ hw => mem_iInter.mp hw.2 j
  let L (w : Z) (i : G n × Fin 96) := l i.1 w i.2
  have cont : ContinuousOn L O := continuousOn_pi.mpr fun i => ((smooth i.1 i.2).mono (inc i.1)).continuousOn
  let O' := O∩L ⁻¹' {v | LinearIndependent ℝ v}
  have oO' : IsOpen O' := cont.isOpen_inter_preimage oO isOpen_setOfPred_linearIndependent
  have val (j : G n) (i : Fin 96) : l j z i=e ((F.mark j).leftVector i) :=
    (atZ j i).trans (congrArg e (init j i))
  have linear : LinearIndependent ℝ (L z) := by
    change LinearIndependent ℝ (fun i : G n × Fin 96 => l i.1 z i.2)
    simp only [val]
    exact F.left_independent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  refine ⟨O',l,oO',⟨zO,linear⟩,fun _ hw => hw.1.1,val,?_,?_⟩
  · intro j i
    exact (smooth j i).mono (fun _ hw => inc j hw.1)
  · intro w hw
    exact ⟨hw.2,fun j => basis j w (inc j hw.1)⟩

end Groups

#print axioms signedLeftReading_nullity
#print axioms RegularSignedGroupFamily.continue_left_frames

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
