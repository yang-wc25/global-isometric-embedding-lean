import CriticalEmbedding.Coefficients.NativeDiscriminantSlice
import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates
import CriticalEmbedding.SignedPencils.P03.AnalyticCubicFailureCharts
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

/-! Isolated verification of continuation of the signed groups at their genuine marks. -/
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch Equatorial
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Kernels

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The rank-Q inverse uses the Banach inverse on precisely its open
invertibility domain. The analytic order is retained in each composition. -/
theorem original_kernel_graph_analytic (B A : V →L[ℝ] H) (piv : (rankQBlockA B A).IsInvertible)
    (v : B.ker) : AnalyticAt ℝ (fun T : V →L[ℝ] H => rankQKernelGraph B T v) A := by
  have hA : ContDiff ℝ ω (rankQBlockA B) := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hN : ContDiff ℝ ω (rankQBlockN B) := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hi : ContDiffAt ℝ ω (fun T => (rankQBlockA B T).inverse) A :=
    piv.contDiffAt_map_inverse.comp A hA.contDiffAt
  have hg : ContDiffAt ℝ ω (rankQKernelGraph B) A :=
    contDiffAt_const.sub (contDiffAt_const.clm_comp (hi.clm_comp hN.contDiffAt))
  exact (hg.clm_apply contDiffAt_const).analyticAt

end Kernels
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Operators

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance cubicFormAddGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "coord" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)

/-- Coordinate the algebraic functional on the original kernel after both
direction arguments have been evaluated. -/
def originalDirectionOperator : X →L[ℝ] (X →L[ℝ] Y) :=
  let F := (rightKernelFamily W C).compr₂ (coord).toLinearMap
  ((LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] Y) ≃ₗ[ℝ] (X →L[ℝ] Y)).toLinearMap.comp F).toContinuousLinearMap

local notation "op" => originalDirectionOperator W C

theorem originalDirectionOperator_apply (u b : X) : op u b=coord (pencilAt W C u b) := rfl

theorem originalDirectionOperator_ker (u : X) : (op u).ker=rightAt W C u := by
  ext b
  change coord (pencilAt W C u b)=0 ↔ pencilAt W C u b=0
  exact (coord).map_eq_zero_iff

private theorem original_range_annihilator (u : X) :
    (pencilAt W C u).range=(leftAt W C u).dualAnnihilator := by
  let F := (kernelForm W C).flip u
  change (F.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range=F.ker.dualAnnihilator
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]

private theorem direction_read_in_range (u : X) (p : Module.Dual ℝ C.ker) :
    coord p∈(op u).range ↔ ∀ l : leftAt W C u,p l=0 := by
  have h : coord p∈(op u).range ↔ p∈(pencilAt W C u).range := by
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,(coord).injective hb⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b,rfl⟩
  rw [h,original_range_annihilator]
  exact ⟨fun hp l => (Submodule.mem_dualAnnihilator p).mp hp _ l.property,
    fun hp => (Submodule.mem_dualAnnihilator p).mpr (fun l hl => hp ⟨l,hl⟩)⟩

/-- On any fixed variation plane the vanishing of the projected
operator block is exactly the vanishing of the two original kernel
evaluations on all pairs of vectors. -/
theorem original_schur_normal_zero_iff (P : Submodule ℝ X) (u : X) (v : P) :
    (rankQNormalBlock (op u)) (op (v : X))=0 ↔ intrinsicTerminalSchur W P C u v=0 := by
  have hk := originalDirectionOperator_ker W C u
  have normal (z : Y) : (op u).rangeᗮ.orthogonalProjectionOnto z=0 ↔ z∈(op u).range := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    simp
  constructor
  · intro hz
    ext l b
    have hb : (b : X)∈(op u).ker := hk.symm ▸ b.property
    have h := DFunLike.congr_fun hz (⟨b,hb⟩ : (op u).ker)
    change (op u).rangeᗮ.orthogonalProjectionOnto (coord (pencilAt W C v b))=0 at h
    exact (direction_read_in_range W C u _).mp ((normal _).mp h) l
  · intro hz
    apply ContinuousLinearMap.ext
    intro b
    change (op u).rangeᗮ.orthogonalProjectionOnto (coord (pencilAt W C v b))=0
    apply (normal _).mpr
    apply (direction_read_in_range W C u _).mpr
    intro l
    have hb : (b : X)∈rightAt W C u := hk ▸ b.property
    exact DFunLike.congr_fun (DFunLike.congr_fun hz l) (⟨b,hb⟩ : rightAt W C u)

private theorem same_kernel_onto_iff {A B H : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ H]
    (F : A →ₗ[ℝ] B) (G : A →ₗ[ℝ] H) (kernels : F.ker=G.ker) (target : finrank ℝ B=finrank ℝ H) :
    Surjective F ↔ Surjective G := by
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [kernels] at hF
  constructor
  · intro h
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at hF
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  · intro h
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at hG
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

universe uOpB
private theorem operatorDualDim (A : Type*) (B : Type uOpB) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] :
    finrank ℝ B * finrank ℝ A = finrank ℝ (A →ₗ[ℝ] Module.Dual ℝ B) := by
  have hom (T : Type uOpB) [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T] :
      finrank ℝ (A →ₗ[ℝ] T) = finrank ℝ A * finrank ℝ T := by rw [Module.finrank_linearMap]
  exact (Nat.mul_comm _ _).trans ((congrArg (fun d => finrank ℝ A * d)
    (show finrank ℝ (Module.Dual ℝ B) = finrank ℝ B from Subspace.dual_finrank_eq).symm).trans
      (hom (Module.Dual ℝ B)).symm)

private theorem operator_space_finrank : finrank ℝ Y=finrank ℝ C.ker :=
  (coord).symm.finrank_eq.trans Subspace.dual_finrank_eq

/-- Surjectivity on the true registered plane is equivalent to
surjectivity of the actual Schur block on that very same plane. -/
theorem original_schur_normal_onto_iff (square : finrank ℝ C.ker=finrank ℝ X) (P : Submodule ℝ X) (u : X) :
    Surjective ((rankQNormalBlock (op u)).comp ((op).comp P.subtypeL)) ↔
      Surjective (intrinsicTerminalSchur W P C u) := by
  let B := op u
  let F := ((rankQNormalBlock B).comp ((op).comp P.subtypeL)).toLinearMap
  let G := intrinsicTerminalSchur W P C u
  apply same_kernel_onto_iff F G
  · ext v
    exact original_schur_normal_zero_iff W C P u v
  · have kernel : B.ker=rightAt W C u := originalDirectionOperator_ker W C u
    have orth := B.range.finrank_add_finrank_orthogonal
    have hB : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ X :=
      B.toLinearMap.finrank_range_add_finrank_ker
    have left := leftAt_finrank_eq_rightAt_of_square W C square u
    have codim : finrank ℝ B.rangeᗮ=finrank ℝ (leftAt W C u) := by
      have hy := operator_space_finrank W C
      have hk := congrArg (fun S : Submodule ℝ X => finrank ℝ S) kernel
      omega
    let e : (B.ker →ₗ[ℝ] B.rangeᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.rangeᗮ) := LinearMap.toContinuousLinearMap
    calc
      _ = finrank ℝ (B.ker →ₗ[ℝ] B.rangeᗮ) := e.symm.finrank_eq
      _ = finrank ℝ (rightAt W C u)*finrank ℝ (leftAt W C u) := by
        rw [Module.finrank_linearMap,kernel,codim]
      _ = finrank ℝ (leftAt W C u →ₗ[ℝ] Module.Dual ℝ (rightAt W C u)) := by
        exact operatorDualDim (leftAt W C u) (rightAt W C u)

end Operators
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Groups

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance groupHeldAdd : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The two costs of the independent left bases and right readings. -/
theorem signed_material_group_fees {n : ℕ} (tail : 1000000000000≤n) :
    96*(n/(17*96))+n<(n/9-1-96*96)+97*n/100 ∧
    2*(n/(17*96))+13603*(Nat.sqrt n+1)<n/9-1-96*96 := by
  have ht : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hs : 1000000*Nat.sqrt n≤n :=
    (Nat.mul_le_mul_right (Nat.sqrt n) ht).trans (by simpa only [pow_two] using Nat.sqrt_le' n)
  omega

def signedCubicGroups (hC : Surjective C) (τ : C.ker) (sign : ℝ) (S : Set X) (β : J → X)
    (mask : J → ℝ) (n : ℕ) : Prop :=
  ∃ (Q : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type u) (_ : Countable I)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U I),
    Q.d=n/9-1-96*96 ∧
    ∃ v : Fin (n/(17*96)) → SignedGroupMark W C τ sign (Z.goodPart S) β mask 96,
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (v z.1).reading hC z.2)
end Groups
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

/-! For each elected group, retain an actual parameter on the analytic
exact-corank sheet. Its two Schur submersions then hold at the selected
direction itself, along the normalized plane and along the registered
material directions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance regularSheetFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The marked vectors still carry their full original cubic columns
and independent readings. The stored parameter of each vector connects
those algebraic witnesses to the genuine differential on the common
analytic sheet. -/
structure RegularSignedGroupFamily (hC : Surjective C) (τ : C.ker) (sign : ℝ)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (β : J → X) (mask : J → ℝ) (n : ℕ) where
  sheet : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) 96
  dim : sheet.d=n/9-1-96*96
  analytic : AnalyticOnNhd ℝ sheet.φ sheet.U
  projective : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (sheet.φ y))
  registered : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W P C (sheet.φ y))
  Index : Type u
  countable : Countable Index
  bad : IntrinsicCubicBadCharts W C β mask sheet.φ sheet.U Index
  mark : Fin (n/(17*96)) → SignedGroupMark W C τ sign (bad.goodPart (univ∩(«D»:Set X)∩{u | pivot.read u=1})) β mask 96
  parameter : Fin (n/(17*96)) → Fin sheet.d → ℝ
  inside : ∀ j,parameter j ∈ sheet.U
  at_parameter : ∀ j,sheet.φ (parameter j)=(mark j).u
  left_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 96 => (mark i.1).leftVector i.2)
  weak_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 2 => (mark i.1).reading hC i.2)

variable {W C}

theorem RegularSignedGroupFamily.to_signed {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) :
    signedCubicGroups W C hC τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) β mask n :=
  ⟨F.sheet,F.Index,F.countable,F.bad,F.dim,F.mark,F.left_independent,F.weak_independent⟩

/-- Both normal maps are onto at exactly the directions whose cubic
columns and weak readings are kept. -/
theorem RegularSignedGroupFamily.at_mark {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) (j : Fin (n/(17*96))) :
    finrank ℝ (rightAt W C (F.mark j).u)=96 ∧
    Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (F.mark j).u) ∧
    Surjective (intrinsicTerminalSchur W P C (F.mark j).u) := by
  rw [←F.at_parameter j]
  exact ⟨F.sheet.rightDimension _ (F.inside j),F.projective _ (F.inside j),F.registered _ (F.inside j)⟩

private def sheetOnItsImage {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) :
    ExactSignedProjectiveSheet W C τ sign (Q.φ '' Q.U) r :=
  { d := Q.d
    φ := Q.φ
    read := Q.read
    offset := Q.offset
    ell := Q.ell
    U := Q.U
    openU := Q.openU
    nonemptyU := Q.nonemptyU
    smooth := Q.smooth
    read_eq := Q.read_eq
    normalized := Q.normalized
    onSheet := fun y hy => ⟨y,hy,rfl⟩
    signed := Q.signed
    rightDimension := Q.rightDimension }

private def forgetImage {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    {β : J → X} {mask : J → ℝ} {ChartIdx : Type u} (Q : ExactSignedProjectiveSheet W C τ sign S r)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (v : SignedGroupMark W C τ sign (Z.goodPart (Q.φ '' Q.U)) β mask r) :
    SignedGroupMark W C τ sign (Z.goodPart S) β mask r :=
  { u := v.u
    onSheet := by
      obtain ⟨y,hy,eq⟩ := v.onSheet.1
      have mem : v.u ∈ S := by
        rw [← eq]
        exact Q.onSheet y hy
      exact ⟨mem, v.onSheet.2⟩
    signed := v.signed
    leftBasis := v.leftBasis
    rightPair := v.rightPair
    cubic := v.cubic }

/-- Elect in the image of the chart, then retain a preimage of each
mark. Enlarging the sheet back to S leaves both families unchanged. -/
private theorem regularMarksOnImage {τ : C.ker} {sign : ℝ} {S : Set X} {r G : ℕ}
    {β : J → X} {mask : J → ℝ} {ChartIdx : Type u} (hC : Surjective C)
    (Q : ExactSignedProjectiveSheet W C τ sign S r)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (step : SignedGroupStep W C hC τ sign (Z.goodPart (Q.φ '' Q.U)) β mask r G) :
    ∃ (v : Fin G → SignedGroupMark W C τ sign (Z.goodPart S) β mask r)
      (y : Fin G → Fin Q.d → ℝ),
      (∀ i, y i ∈ Q.U) ∧ (∀ i, Q.φ (y i) = (v i).u) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) := by
  obtain ⟨v,hleft,hweak⟩ := exists_independent_signed_groups W C hC τ sign
    (Z.goodPart (Q.φ '' Q.U)) β mask r G step
  have param (i : Fin G) : ∃ y ∈ Q.U, Q.φ y = (v i).u := (v i).onSheet.1
  choose y hy hit using param
  exact ⟨fun i => forgetImage Q Z (v i), y, hy, hit, hleft, hweak⟩

/-- On an exact sheet with both regularity properties, pay the two
independence bounds and elect all marks in the image of this sheet. -/
private theorem regularOnExactSheet {n : ℕ} (hC : Surjective C)
    (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ) (τ : C.ker) (sign : ℝ)
    (pivot : CubicWitnessPivot X ℝ) («D» : Submodule ℝ X)
    (Q : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{x | pivot.read x=1}) 96)
    (qd : Q.d=n/9-1-96*96) (an : AnalyticOnNhd ℝ Q.φ Q.U)
    (proj : ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (Q.φ y)))
    (reg : ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W P C (Q.φ y)))
    (ChartIdx : Type u) (c : Countable ChartIdx)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (tail : 1000000000000≤n) (hn : finrank ℝ X=n)
    (dimW : finrank ℝ W=2*n-1) (square : finrank ℝ C.ker=n)
    (symm : ∀ Q : W,∀ v w : X,Q.val v w=Q.val w v)
    (double : ∀ v w : X,LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w)≤13603*(Nat.sqrt n+1))
    (minrank : ∀ Q : C.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C Q).range) :
    Nonempty (RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) := by
  letI : Countable ChartIdx := c
  let Q' := sheetOnItsImage Q
  have imageDim : Q'.d = n/9-1-96*96 := qd
  have stressDim : finrank ℝ W = 2*finrank ℝ X-1 := by
    rw [hn]
    exact dimW
  obtain ⟨left,weak⟩ := signed_material_group_fees tail
  have leftFee : 96*(n/(17*96)) + finrank ℝ X < Q'.d + 97*n/100 := by
    rw [imageDim, hn]
    exact left
  have weakFee : 2*(n/(17*96)) + 13603*(Nat.sqrt n+1) < Q'.d := by
    rw [imageDim]
    exact weak
  have step : SignedGroupStep W C hC τ sign (Z.goodPart (Q.φ '' Q.U)) β mask 96 (n/(17*96)) :=
    signedGroupStep_outside_cubic_bad_charts («ι» := ChartIdx) W C hC τ sign (Q.φ '' Q.U) β mask 96
      (97*n/100) (n/(17*96)) (13603*(Nat.sqrt n+1)) Q' Z
      stressDim (square.trans hn.symm) symm (by decide) minrank double leftFee weakFee
  obtain ⟨v,y,hy,hit,hleft,hweak⟩ :=
    regularMarksOnImage (G := n/(17*96)) hC Q Z step
  exact ⟨{
    sheet := Q
    dim := qd
    analytic := an
    projective := proj
    registered := reg
    Index := ChartIdx
    countable := c
    bad := Z
    mark := v
    parameter := y
    inside := hy
    at_parameter := hit
    left_independent := hleft
    weak_independent := hweak
  }⟩
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! Continuation at the elected projective covectors with the material
parameter kept fixed by the normal chart. The free direction variables
pay for the Schur block, so the nearby parameter itself can be prescribed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

section MarkedSection

variable {Z H N : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- A regular equation whose derivative is already onto in the second
variable allows the first variable to take every nearby value. The
lift takes the exact specified value at the center. -/
theorem continue_at_fixed_mark (F : Z×H → N) (U : Set (Z×H)) (op : IsOpen U) (z : Z)
    (here : (z,0)∈U) (smooth : ContDiffOn ℝ ∞ F U) (zero : F (z,0)=0)
    (onto : Surjective (fderiv ℝ (fun h : H => F (z,h)) 0)) :
    ∃ (V : Set Z) (lift : Z → H),IsOpen V ∧ z∈V ∧ lift z=0 ∧ ContDiffOn ℝ ∞ lift V ∧
      ∀ w∈V,(w,lift w)∈U ∧ F (w,lift w)=0 := by
  let center : Z×H := (z,0)
  let G (t : Z×H) := (t.1-z,F t)
  let «D» := fderiv ℝ F center
  let Fst := ContinuousLinearMap.fst ℝ Z H
  have sm := smooth.contDiffAt (op.mem_nhds here)
  have dF : HasFDerivAt F «D» center := (sm.differentiableAt (by simp)).hasFDerivAt
  let includeH (h : H) := (z,h)
  have inc : HasFDerivAt includeH (ContinuousLinearMap.inr ℝ Z H) (0:H) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0:H)
  have dAt : HasFDerivAt F «D» (includeH 0) := dF
  have fixedDeriv : fderiv ℝ (fun h : H => F (z,h)) 0=«D».comp (ContinuousLinearMap.inr ℝ Z H) :=
    (dAt.comp (0:H) inc).fderiv
  have derivG : fderiv ℝ G center=Fst.prod «D» := by
    have fstDeriv : HasFDerivAt (fun t : Z×H => t.1) Fst center := Fst.hasFDerivAt
    have lhs : HasFDerivAt (fun t : Z×H => t.1-z) Fst center := fstDeriv.sub_const z
    exact (lhs.prodMk dF).fderiv
  have epi : Surjective (fderiv ℝ G center) := by
    rw [derivG]
    rintro ⟨b,v⟩
    obtain ⟨h,hh⟩ := onto (v-«D» (b,0))
    rw [fixedDeriv] at hh
    have eq : «D» (0,h)=v-«D» (b,0) := hh
    refine ⟨(b,h),Prod.ext rfl ?_⟩
    change «D» (b,h)=v
    have sum : (b,h)=(b,0)+(0,h) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [sum,map_add,eq,add_comm,sub_add_cancel]
  have sG : ContDiffOn ℝ ∞ G U :=
    (contDiff_fst.contDiffOn.sub contDiffOn_const).prodMk smooth
  have atG : G center=0 := Prod.ext (sub_self z) zero
  obtain ⟨coord⟩ := ClosedIncidence.residualCoordinates G center U op here sG atG epi
  let probe (w : Z) : (fderiv ℝ G center).toLinearMap.ker × (Z×N) := (0,(w-z,0))
  have sp : ContDiff ℝ ∞ probe := contDiff_const.prodMk ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  let V := probe ⁻¹' coord.chart.target
  have hV : IsOpen V := coord.chart.open_target.preimage sp.continuous
  have origin : probe z=coord.chart center := by rw [coord.at_center]; simp [probe]
  have hz : z∈V := by
    change probe z ∈ coord.chart.target
    rw [origin]
    exact coord.chart.map_source coord.center
  let T (w : Z) := coord.chart.symm (probe w)
  have hit (w) (hw : w∈V) : T w∈U ∧ G (T w)=(w-z,0) := by
    have mem : probe w ∈ coord.chart.target := hw
    refine ⟨coord.source_le (coord.chart.map_target mem),?_⟩
    exact (coord.normal_coordinate (T w)).symm.trans (congrArg Prod.snd (coord.chart.right_inv mem))
  have fixed (w) (hw : w∈V) : (T w).1=w := by
    have eq : (T w).1-z = w-z := congrArg Prod.fst (hit w hw).2
    simpa only [sub_add_cancel] using congrArg (fun x : Z => x+z) eq
  have atCenter : T z=center := by
    change coord.chart.symm (probe z)=center
    rw [origin,coord.chart.left_inv coord.center]
  have sT : ContDiffOn ℝ ∞ T V :=
    coord.from_smooth.comp sp.contDiffOn (fun _ hw => hw)
  refine ⟨V,fun w => (T w).2,hV,hz,congrArg Prod.snd atCenter,sT.snd,?_⟩
  intro w hw
  have rep : (w,(T w).2)=T w := Prod.ext (fixed w hw).symm rfl
  rw [rep]
  exact ⟨(hit w hw).1,congrArg Prod.snd (hit w hw).2⟩

end MarkedSection

private theorem schurSectionChainRule {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Y) (g : Y → Z) (x : X) (df : X →L[ℝ] Y) (dg : Y →L[ℝ] Z)
    (hg : HasFDerivAt g dg (f x)) (hf : HasFDerivAt f df x) :
    HasFDerivAt (fun t => g (f t)) (dg.comp df) x :=
  hg.comp x hf

section Operator

variable {Z H X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The actual continued operator has the original nullity. The pivot
is kept invertible for the subsequent continuation of each elected
right vector by its kernel graph. -/
theorem continue_original_operator (A : Z×H → X →L[ℝ] Y) (z : Z)
    (U : Set (Z×H)) (op : IsOpen U) (here : (z,0)∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (onto : Surjective ((rankQNormalBlock (A (z,0))).comp (fderiv ℝ (fun h : H => A (z,h)) 0))) :
    let B := A (z,0)
    ∃ (V : Set Z) (lift : Z → H),IsOpen V ∧ z∈V ∧ lift z=0 ∧ ContDiffOn ℝ ∞ lift V ∧
      ∀ w∈V,(w,lift w)∈U ∧ (rankQBlockA B (A (w,lift w))).IsInvertible ∧
        rankQSchur B (A (w,lift w))=0 ∧ finrank ℝ (A (w,lift w)).ker=finrank ℝ B.ker := by
  intro B
  let S := {T : X →L[ℝ] Y | (rankQBlockA B T).IsInvertible}
  have openS : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (rankQBlockA_contDiff B).continuous
  let O := U ∩ A ⁻¹' S
  have opO : IsOpen O := smooth.continuousOn.isOpen_inter_preimage op openS
  have pivot : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have base : (z,0)∈O := ⟨here,pivot⟩
  let F (t : Z×H) := rankQSchur B (A t)
  have sF : ContDiffOn ℝ ∞ F O := by
    intro t ht
    have sSchur : ContDiffAt ℝ ∞ (rankQSchur B) (A t) :=
      (analyticAt_rankQSchur B (A t) ht.2).contDiffAt
    exact (sSchur.comp t (smooth.contDiffAt (op.mem_nhds ht.1))).contDiffWithinAt
  have zero : F (z,0)=0 := schur_zero_of_same_kernel_finrank B B pivot rfl
  let includeH (h : H) := (z,h)
  have inc : HasFDerivAt includeH (ContinuousLinearMap.inr ℝ Z H) (0:H) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0:H)
  have dA : HasFDerivAt A (fderiv ℝ A (z,0)) (includeH 0) :=
    ((smooth.contDiffAt (op.mem_nhds here)).differentiableAt (by simp)).hasFDerivAt
  have fixed : DifferentiableAt ℝ (fun h : H => A (z,h)) 0 :=
    (dA.comp (0:H) inc).differentiableAt
  let slice (h : H) := A (z,h)
  have dSlice : HasFDerivAt slice (fderiv ℝ slice 0) 0 := fixed.hasFDerivAt
  have dAt : HasFDerivAt (rankQSchur B) (rankQNormalBlock B) (slice 0) :=
    rankQSchur_hasFDerivAt_self B
  have diff : fderiv ℝ (fun h : H => F (z,h)) 0=
      (rankQNormalBlock B).comp (fderiv ℝ (fun h : H => A (z,h)) 0) :=
    (schurSectionChainRule (X := H) (Y := X →L[ℝ] Y) (Z := B.ker →L[ℝ] B.rangeᗮ)
      slice (rankQSchur B) (0:H) (fderiv ℝ slice 0)
      (rankQNormalBlock B) dAt dSlice).fderiv
  have ontoF : Surjective (fderiv ℝ (fun h : H => F (z,h)) 0) := by
    rw [diff]
    exact onto
  obtain ⟨V,lift,oV,hz,center,sm,stays⟩ := continue_at_fixed_mark F O opO z base sF zero ontoF
  refine ⟨V,lift,oV,hz,center,sm,?_⟩
  intro w hw
  obtain ⟨⟨inside,piv⟩,atZero⟩ := stays w hw
  change rankQSchur B (A (w,lift w))=0 at atZero
  have full : (rankQSchur B (A (w,lift w))).ker = ⊤ := by
    apply top_unique
    intro b _
    change rankQSchur B (A (w,lift w)) b = 0
    rw [atZero, zero_apply]
  refine ⟨inside,piv,atZero,?_⟩
  rw [← (rankQSchurKernelEquiv B (A (w,lift w)) piv).finrank_eq, full, finrank_top]

/-- Carry the two prescribed kernel vectors on the operator chart.
Transport the value and derivative before introducing the kernel graph. -/
private theorem continue_operator_pair (A : Z×H → X →L[ℝ] Y) (z : Z)
    (U : Set (Z×H)) (op : IsOpen U) (here : (z,0)∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (B : X →L[ℝ] Y) (L : H →L[ℝ] (X →L[ℝ] Y))
    (center : A (z,0)=B) (jac : fderiv ℝ (fun h : H => A (z,h)) 0=L)
    (onto : Surjective ((rankQNormalBlock B).comp L)) (pair : Fin 2 → B.ker) :
    ∃ (V : Set Z) (lift : Z → H) (v : Z → Fin 2 → X),
      IsOpen V ∧ z∈V ∧ lift z=0 ∧ ContDiffOn ℝ ∞ lift V ∧
      (∀ i,v z i=(pair i).val) ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,(w,lift w)∈U ∧ finrank ℝ (A (w,lift w)).ker=finrank ℝ B.ker ∧
        ∀ i,v w i∈(A (w,lift w)).ker := by
  subst L
  subst B
  let B₀ := A (z,0)
  obtain ⟨V,lift,ov,zV,lz,sm,stays⟩ := continue_original_operator A z U op here smooth onto
  let family (w : Z) := A (w,lift w)
  have familySmooth : ContDiffOn ℝ ∞ family V :=
    smooth.comp (contDiff_id.contDiffOn.prodMk sm) (fun w hw => (stays w hw).1)
  let v (w : Z) (i : Fin 2) := rankQKernelGraph B₀ (family w) (pair i)
  have fz : family z=B₀ := congrArg (fun h : H => A (z,h)) lz
  have vz (i : Fin 2) : v z i=(pair i).val := by
    change rankQKernelGraph B₀ (family z) (pair i)=_
    rw [fz]
    exact (kernelGraph_continues_on_equal_rank B₀ (pair i)).1
  have sv (i : Fin 2) : ContDiffOn ℝ ∞ (fun w => v w i) V := by
    intro w hw
    have graph : ContDiffAt ℝ ∞ (fun T => rankQKernelGraph B₀ T (pair i)) (family w) :=
      (original_kernel_graph_analytic B₀ (family w) (stays w hw).2.1 (pair i)).contDiffAt
    exact (graph.comp w (familySmooth.contDiffAt (ov.mem_nhds hw))).contDiffWithinAt
  refine ⟨V,lift,v,ov,zV,lz,sm,vz,sv,?_⟩
  intro w hw
  obtain ⟨inside,piv,zero,same⟩ := stays w hw
  refine ⟨inside,same,?_⟩
  intro i
  apply (rankQKernelGraph_mem_ker_iff B₀ (A (w,lift w)) piv (pair i)).mpr
  rw [zero, zero_apply]

/-- Lift a normalized direction, keeping the prescribed original pair
in the kernel. Only the restriction to the normalized plane enters the
derivative of the Schur block. -/
private theorem continue_normalized_pair (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (pencil : X →L[ℝ] (X →L[ℝ] Y)) (z : Z) (U : Set Z) (openU : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=pencil)
    («D» : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (x : X)
    (dx : x∈«D») (px : pivot.read x=1)
    (R : Submodule ℝ X) (rk : (pencil x).ker=R) (pair : Fin 2 → R) (baseRank : finrank ℝ R=96)
    (normal : Surjective ((rankQNormalBlock (pencil x)).comp
      (pencil.comp («D»⊓pivot.read.ker).subtypeL)))
    (guard : Set (Z×X)) (openGuard : IsOpen guard) (admitted : (z,x)∈guard) :
    ∃ (V : Set Z) (u : Z → X) (v : Z → Fin 2 → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      u z=x ∧ (∀ i,v z i=(pair i).val) ∧ ContDiffOn ℝ ∞ u V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,(w,u w)∈guard ∧ u w∈«D» ∧ pivot.read (u w)=1 ∧ finrank ℝ (A w (u w)).ker=96 ∧
        ∀ i,v w i∈(A w (u w)).ker := by
  subst R
  let H := «D»⊓pivot.read.ker
  let shifted (h : H) := x+(h:X)
  let coord (t : Z×H) := (t.1,shifted t.2)
  have sx : ContDiff ℝ ∞ shifted := contDiff_const.add H.subtypeL.contDiff
  have sc : ContDiff ℝ ∞ coord := contDiff_fst.prodMk (sx.comp contDiff_snd)
  let O := (U×ˢ(univ:Set H))∩coord ⁻¹' guard
  have op : IsOpen O := (openU.prod isOpen_univ).inter (openGuard.preimage sc.continuous)
  have shiftZero : shifted 0=x := by simp only [shifted,Submodule.coe_zero,add_zero]
  have here : (z,0)∈O := by
    refine ⟨⟨hz,mem_univ _⟩,?_⟩
    change (z,shifted 0) ∈ guard
    rw [shiftZero]
    exact admitted
  let operator (t : Z×H) := A t.1 (shifted t.2)
  have sa : ContDiffOn ℝ ∞ (fun t : Z×H => A t.1) O :=
    smooth.comp contDiff_fst.contDiffOn (fun _ ht => ht.1.1)
  have sop : ContDiffOn ℝ ∞ operator O := sa.clm_apply sc.snd.contDiffOn
  have center : operator (z,0)=pencil x := by
    change A z (shifted 0)=pencil x
    rw [shiftZero,atCenter]
  have dshift : HasFDerivAt shifted H.subtypeL (0:H) := H.subtypeL.hasFDerivAt.const_add x
  have dA : HasFDerivAt (A z) (A z) (shifted 0) := (A z).hasFDerivAt
  have jac : fderiv ℝ (fun h : H => operator (z,h)) 0=(A z).comp H.subtypeL :=
    (schurSectionChainRule (X := ↥H) (Y := X) (Z := X →L[ℝ] Y)
      shifted (A z) (0:H) H.subtypeL (A z) dA dshift).fderiv
  have jacOp : fderiv ℝ (fun h : H => operator (z,h)) 0=pencil.comp H.subtypeL :=
    jac.trans (congrArg (fun L : X →L[ℝ] (X →L[ℝ] Y) => L.comp H.subtypeL) atCenter)
  let B := pencil x
  obtain ⟨V,lift,v,ov,zV,lz,sm,vz,sv,stays⟩ :=
    continue_operator_pair operator z O op here sop B (pencil.comp H.subtypeL) center jacOp normal pair
  let u (w : Z) := shifted (lift w)
  have su : ContDiffOn ℝ ∞ u V := sx.comp_contDiffOn sm
  have sub : V⊆U := fun w hw => (stays w hw).1.1.1
  have uz : u z=x := (congrArg shifted lz).trans shiftZero
  refine ⟨V,u,v,ov,zV,sub,uz,vz,su,sv,?_⟩
  intro w hw
  refine ⟨(stays w hw).1.2,«D».add_mem dx (lift w).property.1,?_,?_,?_⟩
  · change pivot.read (x+(lift w:X))=1
    rw [map_add,px,show pivot.read (lift w:X)=0 from (lift w).property.2,add_zero]
  · exact (stays w hw).2.1.trans baseRank
  · exact (stays w hw).2.2

end Operator

section SignedDirections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance continueFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "Op" => originalDirectionOperator W C
local notation "G" n:arg => Fin (n/(17*96))

variable {hC : Surjective C} {τ : C.ker} {sign : ℝ} {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
  {β : J → X} {mask : J → ℝ} {n : ℕ}

/-- Continue a previously chosen member of the finite family. The two
right vectors are the original two at the center. The guard can include
any open conditions on the material mark and the covector. -/
theorem RegularSignedGroupFamily.continue_mark
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (j : G n)
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (z : Z) (U : Set Z) (openU : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op)
    (guard : Set (Z×X)) (openGuard : IsOpen guard) (admitted : (z,(F.mark j).u)∈guard) :
    ∃ (V : Set Z) (u : Z → X) (v : Z → Fin 2 → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      u z=(F.mark j).u ∧ (∀ i,v z i=((F.mark j).rightPair i).val) ∧ ContDiffOn ℝ ∞ u V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,(w,u w)∈guard ∧ u w∈«D» ∧ pivot.read (u w)=1 ∧ finrank ℝ (A w (u w)).ker=96 ∧
        ∀ i,v w i∈(A w (u w)).ker := by
  have facts := RegularSignedGroupFamily.at_mark (W := W) (C := C) F j
  exact continue_normalized_pair (X := X) («Y» := Y) (Z := Z) A (Op) z U openU hz smooth atCenter
    «D» pivot (F.mark j).u (F.mark j).onSheet.1.1.2 (F.mark j).onSheet.1.2
    (rightAt W C (F.mark j).u) (originalDirectionOperator_ker W C (F.mark j).u)
    (F.mark j).rightPair facts.1
    ((original_schur_normal_onto_iff W C square («D»⊓pivot.read.ker) (F.mark j).u).mpr facts.2.1)
    guard openGuard admitted

/-- Every finite group is continued on one neighborhood of the
specified parameter. Each has its own directions inside the common
elected plane and its own open guard. -/
theorem RegularSignedGroupFamily.continue_all
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X)
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (z : Z) (U : Set Z) (openU : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op)
    (guard : G n → Set (Z×X)) (openGuard : ∀ j,IsOpen (guard j)) (admitted : ∀ j,(z,(F.mark j).u)∈guard j) :
    ∃ (V : Set Z) (u : G n → Z → X) (v : G n → Z → Fin 2 → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      ∀ j,u j z=(F.mark j).u ∧ (∀ i,v j z i=((F.mark j).rightPair i).val) ∧ ContDiffOn ℝ ∞ (u j) V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v j w i) V) ∧
      ∀ w∈V,(w,u j w)∈guard j ∧ u j w∈«D» ∧ pivot.read (u j w)=1 ∧ finrank ℝ (A w (u j w)).ker=96 ∧
        ∀ i,v j w i∈(A w (u j w)).ker := by
  choose V u v op base inside init pair sm sp stays using
    fun j : G n => RegularSignedGroupFamily.continue_mark (W := W) (C := C) F square j
      A z U openU hz smooth atCenter (guard j) (openGuard j) (admitted j)
  let O := U∩⋂ j,V j
  have sub (j : G n) : O⊆V j := fun _ hx => mem_iInter.mp hx.2 j
  refine ⟨O,u,v,openU.inter (isOpen_iInter_of_finite op),⟨hz,mem_iInter.mpr base⟩,inter_subset_left,?_⟩
  exact fun j => ⟨init j,pair j,(sm j).mono (sub j),fun i => (sp j i).mono (sub j),fun w hw => stays j w (sub j hw)⟩

end SignedDirections

#print axioms continue_at_fixed_mark
#print axioms continue_original_operator
#print axioms RegularSignedGroupFamily.continue_mark
#print axioms RegularSignedGroupFamily.continue_all

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

/-! The varying pencil is expressed in the dual coordinates of the
original compressed kernel at the marked center. At every other
material point the resulting operator has exactly the physical right
kernel there. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section SmoothReadings

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A B : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
  [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]

theorem coord_map_apply (F : Z → A →ₗ[ℝ] B) (x : Z → A) (t : Z)
    (sF : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (F y)) t)
    (sx : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (x y)) t) :
    ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (F y (x y))) t := by
  let eA := cubicKernelCoordinatesEquiv A
  let eB := cubicKernelCoordinatesEquiv B
  let eF := cubicKernelCoordinatesEquiv (A →ₗ[ℝ] B)
  let enc := (((eA.arrowCongr eB).trans LinearMap.toContinuousLinearMap).toLinearMap.comp
    eF.symm.toLinearMap).toContinuousLinearMap
  have h := (enc.contDiff.contDiffAt.comp t sF).clm_apply sx
  have eq : (fun y => eB (F y (x y)))=(fun y => enc (eF (F y)) (eA (x y))) := by
    funext y
    change eB (F y (x y))=eB ((eF.symm (eF (F y))) (eA.symm (eA (x y))))
    rw [eF.symm_apply_apply,eA.symm_apply_apply]
  exact eq.symm ▸ h

theorem coord_map_of_basis (F : Z → A →ₗ[ℝ] B) (t : Z)
    (test : ∀ i,ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv B (F y (finBasis ℝ A i))) t) :
    ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (F y)) t := by
  let b := finBasis ℝ A
  let e := cubicKernelCoordinatesEquiv B
  let out := cubicKernelCoordinatesEquiv (A →ₗ[ℝ] B)
  let form := ((LinearEquiv.piCongrRight fun _ : Fin (finrank ℝ A) => e.symm).trans
    ((b.constr ℝ).trans out)).toContinuousLinearEquiv
  let entries := fun y i => e (F y (b i))
  have eq : (fun y => cubicKernelCoordinatesEquiv _ (F y))=form ∘ entries := by
    funext y
    change out (F y)=out (b.constr ℝ (fun i => e.symm (e (F y (b i)))))
    apply congrArg out
    apply b.ext
    intro i
    rw [b.constr_basis,LinearEquiv.symm_apply_apply]
  rw [eq]
  exact form.contDiff.contDiffAt.comp t (contDiffAt_pi.mpr test)

end SmoothReadings

set_option synthInstance.maxSize 4096

private local instance materialScalarFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance materialScalarFormFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

section PackedPencil

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

local notation "ScalarForm" => LinearMap.BilinForm ℝ X
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)

private def directionOfFrame (F : K →ₗ[ℝ] ScalarForm) : X →L[ℝ] (X →L[ℝ] Out) :=
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  let A : X →ₗ[ℝ] (X →L[ℝ] Out) :=
    { toFun := fun u => (enc.toLinearMap.comp (F.flip u).flip).toContinuousLinearMap
      map_add' := fun u v => by
        apply ContinuousLinearMap.ext
        intro w
        have h : (F.flip (u + v)).flip w = (F.flip u).flip w + (F.flip v).flip w := by
          apply LinearMap.ext
          intro t
          exact DFunLike.congr_fun ((F t).map_add u v) w
        exact (congrArg enc h).trans (enc.map_add _ _)
      map_smul' := fun r u => by
        apply ContinuousLinearMap.ext
        intro w
        have h : (F.flip (r • u)).flip w = r • (F.flip u).flip w := by
          apply LinearMap.ext
          intro t
          exact DFunLike.congr_fun ((F t).map_smul r u) w
        exact (congrArg enc h).trans (enc.map_smul r _) }
  A.toContinuousLinearMap

private def frameCoordinateReader {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) :
    CubicKernelCoordinates A →L[ℝ] B :=
  let L : CubicKernelCoordinates A →ₗ[ℝ] B := f.comp (cubicKernelCoordinatesEquiv A).symm.toLinearMap
  L.toContinuousLinearMap

private def frameDirectionReader :
    CubicKernelCoordinates (K →ₗ[ℝ] ScalarForm) →L[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  let raw : (K →ₗ[ℝ] ScalarForm) →ₗ[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
    { toFun := directionOfFrame
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        have h : ((a + b).flip u).flip v = (a.flip u).flip v + (b.flip u).flip v :=
          LinearMap.ext fun _ => rfl
        exact (congrArg enc h).trans (enc.map_add _ _)
      map_smul' := fun r a => by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        have h : ((r • a).flip u).flip v = r • (a.flip u).flip v :=
          LinearMap.ext fun _ => rfl
        exact (congrArg enc h).trans (enc.map_smul r _) }
  frameCoordinateReader (A := K →ₗ[ℝ] ScalarForm) (B := X →L[ℝ] (X →L[ℝ] Out)) raw

private theorem frameDirectionReader_apply (F : K →ₗ[ℝ] ScalarForm) (u v : X) :
    frameDirectionReader (X := X) (K := K) (cubicKernelCoordinatesEquiv _ F) u v =
      cubicKernelCoordinatesEquiv (Module.Dual ℝ K) ((F.flip u).flip v) := by
  let e := cubicKernelCoordinatesEquiv (K →ₗ[ℝ] ScalarForm)
  exact congrArg (fun T : K →ₗ[ℝ] ScalarForm => directionOfFrame T u v) (e.symm_apply_apply F)

private theorem frameReaderPost {Z A B : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    (F : Z → A) (z : Z) (hf : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun w => L (F w)) z :=
  L.contDiff.contDiffAt.comp z hf

end PackedPencil

private theorem smoothComposedCoordinates {Z A B E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (embed : Z → B →ₗ[ℝ] E) (rep : Z → A →ₗ[ℝ] B) (x : Z)
    (emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x)
    (rp : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (rep w)) x) :
    ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ ((embed w).comp (rep w))) x := by
  apply coord_map_of_basis (fun w => (embed w).comp (rep w)) x
  intro i
  exact coord_map_apply embed (fun w => rep w (finBasis ℝ A i)) x emb
    (coord_map_apply rep (fun _ => finBasis ℝ A i) x rp contDiffAt_const)

private theorem zeroInDualCoordinates {A B E : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup E] [Module ℝ E] (enc : Module.Dual ℝ A ≃ₗ[ℝ] E)
    (p : A → B) (onto : Surjective p) (y : E) (g : Module.Dual ℝ B)
    (evaluates : ∀ a, enc.symm y a = g (p a)) : y = 0 ↔ g = 0 := by
  constructor
  · intro hy
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := onto b
    rw [← evaluates, hy, map_zero]
    rfl
  · intro hg
    apply enc.symm.injective
    rw [map_zero]
    apply LinearMap.ext
    intro a
    rw [evaluates, hg]
    rfl

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem kernelInDualCoordinates {X A B E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (enc : Module.Dual ℝ A ≃ₗ[ℝ] E) (p : A → B) (onto : Surjective p)
    (F : X →L[ℝ] E) (g : X →ₗ[ℝ] Module.Dual ℝ B)
    (evaluates : ∀ v a,enc.symm (F v) a=g v (p a)) : F.ker=g.ker := by
  apply Submodule.ext
  exact fun v => zeroInDualCoordinates enc p onto (F v) (g v) (evaluates v)

private theorem continueInActualKernels {X E J Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {hC : Surjective C} {τ : C.ker} {sign : ℝ} {plane P : Submodule ℝ X}
    {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign plane P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X)
    (A : Z → X →L[ℝ] (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C.ker)))
    (a : Z) (U : Set Z) (openU : IsOpen U) (ha : a∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (base : A a=originalDirectionOperator W C)
    (guard : Fin (n/(17*96)) → Set (Z × X)) (op : ∀ j,IsOpen (guard j))
    (center : ∀ j,(a,(F.mark j).u)∈guard j)
    (ker : ∀ x,x∈U → X → Submodule ℝ X) (eq : ∀ x (hx : x∈U) u,(A x u).ker=ker x hx u) :
    ∃ (V : Set Z) (u : Fin (n/(17*96)) → Z → X) (right : Fin (n/(17*96)) → Z → Fin 2 → X),
      IsOpen V ∧ a∈V ∧ (∀ x∈V,x∈U) ∧
      ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
        ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
        ∀ (x : Z) (_ : x∈V),(x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
          ∃ h : x∈U,finrank ℝ (ker x h (u j x))=96 ∧ ∀ i,right j x i∈ker x h (u j x) := by
  obtain ⟨V,u,r,hV,hV₀,sub,rows⟩ := RegularSignedGroupFamily.continue_all (W := W) (C := C)
    F square A a U openU ha smooth base guard op center
  refine ⟨V,u,r,hV,hV₀,fun _ hx => sub hx,?_⟩
  intro j
  obtain ⟨uj,rj,su,sr,«near»⟩ := rows j
  refine ⟨uj,rj,su,sr,?_⟩
  intro x hx
  obtain ⟨adm,planeMem,unit,rank,membership⟩ := «near» x hx
  refine ⟨adm,planeMem,unit,sub hx,?_⟩
  rw [←eq x (sub hx) (u j x)]
  exact ⟨rank,membership⟩


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
