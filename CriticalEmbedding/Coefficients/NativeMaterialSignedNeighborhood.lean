import CriticalEmbedding.Coefficients.NativeGaugedSchurSource
import CriticalEmbedding.Coefficients.NativeRegularCubicPencil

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

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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

/-- Fix the norm on the bilinear maps before taking concrete kernel coordinates. -/
private abbrev schurOperatorSmooth {Z X Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (U : Set Z) : Prop :=
  ContDiffOn ℝ ∞ A U

private theorem schurOperatorPullback {Z B X Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (i : B → Z) (S : Set Z) (U : Set B)
    (hA : ContDiffOn ℝ ∞ A S) (hi : ContDiff ℝ ∞ i) (hm : MapsTo i U S) :
    ContDiffOn ℝ ∞ (A ∘ i) U :=
  hA.comp hi.contDiffOn hm

/-- Encode the entire algebraic frame before evaluating the direction
reader. Both steps use the same bases as the dual kernel coordinates. -/
private abbrev schurFrameReader {X K : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (F : K →ₗ[ℝ] LinearMap.BilinForm ℝ X) :
    X →L[ℝ] (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ K)) :=
  frameDirectionReader (X := X) (K := K) (cubicKernelCoordinatesEquiv _ F)

/-- Decode the coordinates at the center, move the resulting frame to
its actual space of forms, then read the corresponding pencil. -/
private theorem smoothSchurFrameReader {Z X K W : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (embed : Z → W →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (coords : Z → CubicKernelCoordinates (K →ₗ[ℝ] W)) (U : Set Z)
    (regular : ∀ x ∈ U,
      ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x ∧
      ContDiffAt ℝ ∞ coords x) :
    schurOperatorSmooth (Z := Z) (X := X) (Y := CubicKernelCoordinates (Module.Dual ℝ K))
      (fun w => schurFrameReader (X := X) (K := K)
        ((embed w).comp ((cubicKernelCoordinatesEquiv (K →ₗ[ℝ] W)).symm (coords w)))) U := by
  let J := cubicKernelCoordinatesEquiv (K →ₗ[ℝ] W)
  let rep (w : Z) := J.symm (coords w)
  have decode : (fun w => J (rep w)) = coords := funext fun _ => J.apply_symm_apply _
  intro x hx
  have hc := regular x hx
  have rp : ContDiffAt ℝ ∞ (fun w => J (rep w)) x := by
    rw [decode]
    exact hc.2
  have st := smoothComposedCoordinates (Z := Z) (A := K) (B := W)
    (E := LinearMap.BilinForm ℝ X) embed rep x hc.1 rp
  exact (frameReaderPost (Z := Z)
    (A := CubicKernelCoordinates (K →ₗ[ℝ] LinearMap.BilinForm ℝ X))
    (B := X →L[ℝ] (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ K)))
    (frameDirectionReader (X := X) (K := K))
    (fun w => cubicKernelCoordinatesEquiv _ ((embed w).comp (rep w))) x st).contDiffWithinAt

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

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ContinueSources
variable {Q B V K : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev schurContinueSourceModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

private theorem schurContinueInsert_smooth (q : Q) :
    ContDiff ℝ ∞ (fun x : B => ((q,ContinuousLinearMap.id ℝ K),(x,(0 : Fin 0 → V)))) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private abbrev schurContinueSubspaceNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (U : Submodule ℝ Y) : NormedSpace ℝ U := inferInstance

private abbrev schurContinueSubspaceFinite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (U : Submodule ℝ Y) :
    FiniteDimensional ℝ U := inferInstance

end ContinueSources

section MaterialPatchProofs
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance schurContBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance schurContBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance schurContOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance schurContOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)


variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "ContinueMarkKernel" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))

private local instance schurContinueKernelSpace : NormedSpace ℝ ↥(ContinueMarkKernel) :=
  schurContinueSubspaceNorm (Y := ↥P.domain) ContinueMarkKernel

private local instance schurContinueKernelFinite : FiniteDimensional ℝ ↥(ContinueMarkKernel) :=
  schurContinueSubspaceFinite (Y := ↥P.domain) ContinueMarkKernel

private local instance schurContinueAugmentedModule (g : ℕ) : Module ℝ (P.schurAugmentedSource g) :=
  schurContinueSourceModule (Q := Parameter) (K := ↥(ContinueMarkKernel)) (B := ChartSpace) (V := Cov) g

local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))
local notation "AtComp" src:arg inDom:arg immersion:arg =>
  MaterialKernelPatch.cubicCompression (b := b) (P := P) (Prod.fst (Prod.fst src))
    (MaterialKernelPatch.augmentedMark P src)
    (MaterialKernelPatch.within_support P
      (materialRawDecode (n := n) (Prod.fst (Prod.fst src)),Prod.fst (Prod.snd src))
      (And.left inDom)) immersion

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 4096 in
/-- Identify the whole family with a pencil of ordinary operators in
the fixed dual coordinates of its central kernel. The two input
covectors and the ordered original stress frame are unchanged by this
reindexing. -/
theorem MaterialKernelPatch.augmented_direction_family {d₀ : ℕ} (x₀ : P.schurAugmentedSource d₀)
    (h₀ : x₀∈P.augmentedDomain d₀) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s₀ := P.augmentedMark x₀
    let W₀ := Forms b P s₀
    let C₀ := AtComp x₀ h₀ imm
    let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : P.schurAugmentedSource d₀ → Cov →L[ℝ] (Cov →L[ℝ] Y),
      schurOperatorSmooth (Z := P.schurAugmentedSource d₀) (X := Cov) (Y := Y)
        A (P.augmentedDomain d₀) ∧ A x₀=originalDirectionOperator W₀ C₀ ∧
      ∀ (x : P.schurAugmentedSource d₀) (hx : x∈P.augmentedDomain d₀),
        let s := P.augmentedMark x
        let C' := AtComp x hx imm
        let e := P.augmentedKernelEquiv b x hx imm
        let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
        ∀ u : Cov,(A x u).ker=rightAt (Forms b P s) C' u ∧
          ∀ (v : Cov) (Q : C₀.ker),(cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A x u v) Q=
            pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
  intro s₀ W₀ C₀ Y
  let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
  let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
  let χ := P.augmentedSchurReadout b x₀ h₀ imm
  let J := cubicKernelCoordinatesEquiv (C₀.ker →ₗ[ℝ] W₀)
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let embed (x : P.schurAugmentedSource d₀) := P.movingSchurEmbedding b s₀ hs (P.augmentedMark x)
  let rep (x : P.schurAugmentedSource d₀) : C₀.ker →ₗ[ℝ] W₀ := J.symm (χ x).2.1
  let T (x : P.schurAugmentedSource d₀) := (embed x).comp (rep x)
  let A (x : P.schurAugmentedSource d₀) : Cov →L[ℝ] (Cov →L[ℝ] Y) :=
    schurFrameReader (X := Cov) (K := ↥C₀.ker) (T x)
  have read (x : P.schurAugmentedSource d₀) (u v : Cov) : A x u v=enc (((T x).flip u).flip v) :=
    frameDirectionReader_apply (X := Cov) (K := C₀.ker) (T x) u v
  have smχ := (P.augmentedSchurReadout_regular b x₀ h₀ imm).1
  have smooth : schurOperatorSmooth (Z := P.schurAugmentedSource d₀) (X := Cov)
      (Y := Y) A (P.augmentedDomain d₀) := by
    refine smoothSchurFrameReader (Z := P.schurAugmentedSource d₀) (X := Cov)
      (K := ↥C₀.ker) (W := ↥W₀) embed (fun w => (χ w).2.1) (P.augmentedDomain d₀) ?_
    intro x hx
    have hc := smχ.contDiffAt ((P.augmentedDomain_open d₀).mem_nhds hx)
    have arg : ContDiffAt ℝ ∞ (P.augmentedMark (G := d₀)) x := hc.fst
    refine ⟨?_,hc.snd.fst⟩
    exact (P.movingSchurEmbedding_smooth b s₀ hs hf hflag hsite (P.augmentedMark x)
      (P.within_support (materialRawDecode (n := n) x.1.1,x.2.1) hx.1)).comp x arg
  have baseRep : rep x₀ = C₀.ker.subtype := by
    have h : (χ x₀).2.1 = J C₀.ker.subtype :=
      congrArg Prod.fst (congrArg Prod.snd (P.augmentedSchurReadout_center b x₀ h₀ imm))
    exact (congrArg J.symm h).trans (J.symm_apply_apply _)
  have baseT : T x₀ = W₀.subtype.comp C₀.ker.subtype :=
    congrArg₂ (fun (L : W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ Cov) (R : C₀.ker →ₗ[ℝ] W₀) => L.comp R)
      (P.movingSchurEmbedding_center b s₀ hs) baseRep
  have center : A x₀ = originalDirectionOperator W₀ C₀ := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h : enc (((T x₀).flip u).flip v) = enc (pencilAt W₀ C₀ u v) :=
      congrArg (fun L : C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov => enc ((L.flip u).flip v)) baseT
    exact (read x₀ u v).trans (h.trans (originalDirectionOperator_apply W₀ C₀ u v).symm)
  refine ⟨A,smooth,center,?_⟩
  intro x hx s C' e e₀' u
  have col : (Forms b P s).subtype.comp ((P.augmentedGaugeFrame b x hx).comp e₀.symm.toLinearMap)=T x :=
    P.augmentedSchurReadout_column b x₀ h₀ imm x hx
  have evaluates (Q : C₀.ker) (v : Cov) :
      enc.symm (A x u v) Q=pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
    have h : enc.symm (A x u v) = ((T x).flip u).flip v :=
      (congrArg enc.symm (read x u v)).trans (enc.symm_apply_apply _)
    exact (DFunLike.congr_fun h Q).trans
      (congrArg (fun L : C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov => L Q u v) col.symm)
  refine ⟨?_,fun v Q => evaluates Q v⟩
  exact kernelInDualCoordinates (X := Cov) (A := ↥C₀.ker) (B := ↥C'.ker) (E := Y) enc (fun Q => e (e₀.symm Q))
    (e.surjective.comp e₀.symm.surjective) (A x u)
    (pencilAt (Forms b P s) C' u) (fun v Q => evaluates Q v)

private def MaterialKernelPatch.fixedRotationMark (q : Parameter) (v : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(v,0))

private theorem MaterialKernelPatch.fixedRotationMark_in (q : Parameter) (v : ChartSpace) (h : (q,v)∈P.rawSource) :
    P.fixedRotationMark q v∈P.augmentedDomain 0 :=
  ⟨h,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
/-- Preserve the elected raw rotation while the material mark moves.
The velocity at each new material point is read from that same raw
rotation. Every continued right direction is a member of the true
compressed right kernel there. -/
theorem MaterialKernelPatch.continue_regular_groups_on_material
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s (x : ChartSpace) := (x,(P.rawRead (q,x)).2)
    let C₀ := P.cubicCompression b q (s a) (P.within_support (materialRawDecode (n := n) q,a) ha) imm
    let W₀ := Forms b P (s a)
    finrank ℝ C₀.ker=finrank ℝ Cov →
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov)
      (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (s a)) pivot (P.cubicBeta (s a)) (P.cubicMask (s a)) n)
      (guard : Fin (n/(17*96)) → Set (ChartSpace × Cov)),
      (∀ j,IsOpen (guard j)) → (∀ j,(a,(F.mark j).u)∈guard j) →
      ∃ (V : Set ChartSpace) (u : Fin (n/(17*96)) → ChartSpace → Cov)
        (right : Fin (n/(17*96)) → ChartSpace → Fin 2 → Cov),
        IsOpen V ∧ a∈V ∧ (∀ x∈V,(q,x)∈P.rawSource) ∧
        ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
          ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
          ∀ (x : ChartSpace) (hx : x∈V), (x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
            ∃ h : (q,x)∈P.rawSource,
              let C' := P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm
              finrank ℝ (rightAt (Forms b P (s x)) C' (u j x))=96 ∧
                ∀ i,right j x i∈rightAt (Forms b P (s x)) C' (u j x) := by
  intro s C₀ W₀ square onto τ sign plane pivot F guard op center
  let inc := P.fixedRotationMark q
  have here := P.fixedRotationMark_in q a ha
  refine Exists.elim (P.augmented_direction_family b (d₀ := 0) (inc a) here imm hf hflag hsite) ?_
  intro A cert
  let U := {v : ChartSpace | (q,v)∈P.rawSource}
  have openU : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have sm : ContDiff ℝ ∞ inc :=
    schurContinueInsert_smooth (Q := Parameter) (B := ChartSpace) (K := ↥(ContinueMarkKernel)) (V := Cov) q
  have maps : MapsTo inc U (P.augmentedDomain 0) := fun v hv => P.fixedRotationMark_in q v hv
  have sA := schurOperatorPullback (Z := P.schurAugmentedSource 0) (B := ChartSpace)
    (X := Cov) (Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker))
    A inc (P.augmentedDomain 0) U cert.1 sm maps
  exact continueInActualKernels (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Z := ChartSpace)
    W₀ C₀ F square (A ∘ inc) a U openU ha sA cert.2.1 guard op center
    (fun x h u => rightAt (Forms b P (s x))
      (P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm) u)
    (fun x h u => (cert.2.2 (inc x) (P.fixedRotationMark_in q x h) u).1)

end MaterialPatchProofs

#print axioms schurOperatorPullback
#print axioms smoothSchurFrameReader
#print axioms MaterialKernelPatch.augmented_direction_family
#print axioms MaterialKernelPatch.continue_regular_groups_on_material

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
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
end
/-! All signed groups vary on a single neighborhood of the material
mark and the tested stress. The sign is checked against that varying
stress in its fixed coefficient coordinates. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Pairing

variable (K : Type*) [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

def coefficientPair :
    CubicKernelCoordinates (Module.Dual ℝ K) →L[ℝ] (CubicKernelCoordinates K →L[ℝ] ℝ) :=
  let e := cubicKernelCoordinatesEquiv K
  let d := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  (((e.arrowCongr (LinearEquiv.refl ℝ ℝ)).trans LinearMap.toContinuousLinearMap).toLinearMap.comp
    d.symm.toLinearMap).toContinuousLinearMap

theorem coefficientPair_apply (x : CubicKernelCoordinates (Module.Dual ℝ K)) (v : CubicKernelCoordinates K) :
    coefficientPair K x v=(cubicKernelCoordinatesEquiv _).symm x ((cubicKernelCoordinatesEquiv K).symm v) := rfl

end Pairing

section PositiveReadings

variable {Z X Target T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Positivity is open when the operator and the tested vector vary
on the same open base. The directions are independent variables. -/
private theorem isOpen_positiveCoefficientReading
    (pairing : Target →L[ℝ] (T →L[ℝ] ℝ)) (sign : ℝ)
    (A : Z → X →L[ℝ] (X →L[ℝ] Target)) (stress : Z → T)
    (U : Set Z) (op : IsOpen U) (sm : ContDiffOn ℝ ∞ A U)
    (ss : ContDiffOn ℝ ∞ stress U) :
    IsOpen ((U ×ˢ (univ : Set X)) ∩
      (fun p : Z × X => sign * pairing (A p.1 p.2 p.2) (stress p.1)) ⁻¹' Ioi 0) := by
  let S : Set (Z × X) := U ×ˢ univ
  have opS : IsOpen S := op.prod isOpen_univ
  have a : ContDiffOn ℝ ∞ (fun p : Z × X => A p.1) S :=
    sm.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have t : ContDiffOn ℝ ∞ (fun p : Z × X => stress p.1) S :=
    ss.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have d : ContDiffOn ℝ ∞ (fun p : Z × X => A p.1 p.2 p.2) S :=
    (a.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn
  have value : ContDiffOn ℝ ∞
      (fun p : Z × X => sign * pairing (A p.1 p.2 p.2) (stress p.1)) S :=
    contDiffOn_const.mul ((pairing.contDiff.comp_contDiffOn d).clm_apply t)
  exact value.continuousOn.isOpen_inter_preimage opS isOpen_Ioi

end PositiveReadings

section Marks

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance neighborhoodFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
variable {hC : Surjective C} {τ : C.ker} {sign : ℝ} {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
  {β : J → X} {mask : J → ℝ} {n : ℕ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "KCoord" => CubicKernelCoordinates C.ker
local notation "Kenc" => cubicKernelCoordinatesEquiv C.ker
local notation "DualEnc" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "G" => Fin (n/(17*96))
local notation "Op" => originalDirectionOperator W C

/-- One elected exact-corank group already identifies the two ambient
dimensions. Its left basis and its right corank have the same size. -/
theorem RegularSignedGroupFamily.square_at_group
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) (j : G) : finrank ℝ C.ker=finrank ℝ X := by
  let L := (kernelForm W C).flip (F.mark j).u
  have left : finrank ℝ L.ker=96 := by
    exact (Module.finrank_eq_card_basis (F.mark j).leftBasis).trans (Fintype.card_fin 96)
  have right : finrank ℝ L.flip.ker=96 :=
    (RegularSignedGroupFamily.at_mark (W := W) (C := C) F j).1
  have same : finrank ℝ L.flip.range=finrank ℝ L.range := by
    change finrank ℝ (L.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range=_
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),LinearMap.finrank_range_dualMap_eq_finrank_range]
  have dl := L.finrank_range_add_finrank_ker
  have dr := L.flip.finrank_range_add_finrank_ker
  rw [left] at dl
  rw [right,same] at dr
  exact dl.symm.trans dr

private theorem positiveCoefficient_at_mark
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) (j : G) :
    0 < sign * coefficientPair C.ker (Op (F.mark j).u (F.mark j).u) (Kenc τ) := by
  rw [coefficientPair_apply,originalDirectionOperator_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact (F.mark j).signed

/-- On an arbitrary base the stress may vary independently of the
operator. First continue the right pairs in the open positive locus,
then restrict all groups to a common domain for their left bases. -/
private theorem signedNeighborhoodOver
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (stress : Z → KCoord) (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (sm : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op)
    (ss : ContDiffOn ℝ ∞ stress U) (stressCenter : stress z=Kenc τ) :
    ∃ (V : Set Z) (u : G → Z → X) (r : G → Z → Fin 2 → X)
      (l : G → Z → Fin 96 → KCoord),IsOpen V ∧ z∈V ∧ V⊆U ∧
      (∀ j,u j z=(F.mark j).u ∧ (∀ i,r j z i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j z i=Kenc ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,LinearIndependent ℝ (fun i : G×Fin 96 => l i.1 w i.2) ∧
        ∀ j,u j w∈«D» ∧ pivot.read (u j w)=1 ∧
          0<sign*((DualEnc).symm (A w (u j w) (u j w))) ((Kenc).symm (stress w)) ∧
          finrank ℝ (A w (u j w)).ker=96 ∧ (∀ i,r j w i∈(A w (u j w)).ker) ∧
          ∃ b : Basis (Fin 96) ℝ (signedLeftReading (A w (u j w))).ker,
            ∀ i,(b i : C.ker)=(Kenc).symm (l j w i) := by
  let live : Set (Z × X) := (U ×ˢ univ) ∩
    (fun p : Z × X => sign * coefficientPair C.ker (A p.1 p.2 p.2) (stress p.1)) ⁻¹' Ioi 0
  have openLive : IsOpen live :=
    isOpen_positiveCoefficientReading (Z := Z) (X := X) (Target := Y) (T := KCoord)
      (coefficientPair C.ker) sign A stress U op sm ss
  have current (j : G) : (z,(F.mark j).u)∈live := by
    refine ⟨⟨hz,mem_univ _⟩,?_⟩
    change 0<sign*coefficientPair C.ker (A z (F.mark j).u (F.mark j).u) (stress z)
    rw [atCenter,stressCenter]
    exact positiveCoefficient_at_mark (W := W) (C := C) F j
  refine Exists.elim (RegularSignedGroupFamily.continue_all (X := X) (E := E) (J := J) (Z := Z) (W := W) (C := C)
    F square A z U op hz sm atCenter (fun _ => live) (fun _ => openLive) current) ?_
  intro V hv
  refine Exists.elim hv ?_
  intro u hu
  refine Exists.elim hu ?_
  intro r right
  have sub := right.2.2.1
  have rows := right.2.2.2
  let T (j : G) (w : Z) := A w (u j w)
  have smooth (j : G) : ContDiffOn ℝ ∞ (T j) V := (sm.mono sub).clm_apply (rows j).2.2.1
  have center (j : G) : T j z=Op (F.mark j).u :=
    congrArg₂ (fun (L : X →L[ℝ] (X →L[ℝ] Y)) (v : X) => L v) atCenter (rows j).1
  have rank (j : G) (w : Z) (hw : w∈V) : finrank ℝ (T j w).ker=96 :=
    ((rows j).2.2.2.2 w hw).2.2.2.1
  refine Exists.elim (RegularSignedGroupFamily.continue_left_frames (X := X) (E := E) (J := J) (Z := Z) (W := W) (C := C)
    F square T z V right.1 right.2.1 smooth center rank) ?_
  intro V' hv'
  refine Exists.elim hv' ?_
  intro l frame
  have sub' := frame.2.2.1
  have left := frame.2.2.2.1
  have sleft := frame.2.2.2.2.1
  have continued := frame.2.2.2.2.2
  refine ⟨V',u,r,l,frame.1,frame.2.1,sub'.trans sub,?_,?_,?_⟩
  · exact fun j => ⟨(rows j).1,(rows j).2.1,left j⟩
  · exact fun j => ⟨((rows j).2.2.1).mono sub',fun i => ((rows j).2.2.2.1 i).mono sub',sleft j⟩
  · intro w hw
    have bases := continued w hw
    refine ⟨bases.1,?_⟩
    intro j
    have row := (rows j).2.2.2.2 w (sub' hw)
    have hp : 0 < sign * coefficientPair C.ker (A w (u j w) (u j w)) (stress w) := row.1.2
    have positive := (congrArg (fun t : ℝ => 0 < sign*t)
      (coefficientPair_apply C.ker (A w (u j w) (u j w)) (stress w))).mp hp
    exact ⟨row.2.1,row.2.2.1,positive,row.2.2.2.1,row.2.2.2.2,bases.2 j⟩

/-- In one neighborhood in the product of the material variables and
the actual stress coordinates, all chosen groups retain their signs,
full left bases and independent left vectors. Their two right
directions continue the elected pair without changing its center. -/
theorem RegularSignedGroupFamily.signed_neighborhood
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (sm : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op) :
    let c := (z,Kenc τ)
    ∃ (V : Set (Z×KCoord)) (u : G → Z×KCoord → X) (r : G → Z×KCoord → Fin 2 → X)
      (l : G → Z×KCoord → Fin 96 → KCoord),IsOpen V ∧ c∈V ∧ V⊆U×ˢuniv ∧
      (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j c i=Kenc ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,LinearIndependent ℝ (fun i : G×Fin 96 => l i.1 w i.2) ∧
        ∀ j,u j w∈«D» ∧ pivot.read (u j w)=1 ∧
          0<sign*((DualEnc).symm (A w.1 (u j w) (u j w))) ((Kenc).symm w.2) ∧
          finrank ℝ (A w.1 (u j w)).ker=96 ∧ (∀ i,r j w i∈(A w.1 (u j w)).ker) ∧
          ∃ b : Basis (Fin 96) ℝ (signedLeftReading (A w.1 (u j w))).ker,
            ∀ i,(b i : C.ker)=(Kenc).symm (l j w i) := by
  intro c
  have lifted : ContDiffOn ℝ ∞ (fun w : Z × KCoord => A w.1) (U ×ˢ univ) :=
    sm.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  exact signedNeighborhoodOver (W := W) (C := C) (Z := Z × KCoord)
    F square (fun w => A w.1) Prod.snd c (U ×ˢ univ) (op.prod isOpen_univ)
    ⟨hz,mem_univ _⟩ lifted atCenter contDiff_snd.contDiffOn rfl

end Marks

#print axioms coefficientPair
#print axioms coefficientPair_apply
#print axioms RegularSignedGroupFamily.square_at_group
#print axioms isOpen_positiveCoefficientReading
#print axioms positiveCoefficient_at_mark
#print axioms signedNeighborhoodOver
#print axioms RegularSignedGroupFamily.signed_neighborhood

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Tuples
private theorem graphFrameInjective {K H Y : Type*} (e : K × H → Y) (he : Injective e) (g : K → H) :
    Injective (fun x => e (x,g x)) :=
  fun _ _ h => congrArg Prod.fst (he h)

end Tuples
open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance mrf_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance mrf_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)


local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance mrf_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "BaseOp" P:arg => MaterialKernelPatch.compression P (MaterialKernelPatch.center P)
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P := P) s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

/-- The ordered frame here has the original unsheared graph slope.
Its range equals the kernel of the compression used by the signed
pencil at this same raw value, material mark and velocity. -/
def MaterialKernelPatch.registeredOrderedFrame (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) :
    ModelKer P →ₗ[ℝ] Forms b P s :=
  let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
  let j := (Split P).toLinearEquiv.trans (P.formEquiv b s hs)
  unshearedSchurFrame (Forms b P s) j (P.rawRead (q,s.1)).1

theorem MaterialKernelPatch.registeredOrderedFrame_image (q : Parameter) (s : Point P)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let T := P.registeredOrderedFrame b q s hq
    Injective T ∧ T.range=C₀.ker := by
  intro hs C₀ T
  constructor
  · let j := (Split P).toLinearEquiv.trans (P.formEquiv b s hs)
    exact graphFrameInjective j j.injective (P.rawRead (q,s.1)).1
  · let T₀ := supportedKernelParametrization (P.compression P.center) P.center_onto
      (P.compression (materialRawDecode (n := n) q,s.1))
    refine (LinearMap.range_comp T₀.toLinearMap (P.formEquiv b s hs).toLinearMap).trans ?_
    exact (P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2).trans
      (P.cubicCompression_ker b q s hs imm).symm

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

/-! Original tensor representatives of the unsheared P03 pencil. The
same material, angle and pulse occur in the transferred terminal
frame, the residual compression and the chart pencil. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

private theorem restrict_kernel_map {X Y Z : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (G : X →ₗ[ℝ] Y) (R : X →ₗ[ℝ] Z) :
    (R.domRestrict G.ker).ker.map G.ker.subtype = G.ker ⊓ R.ker := by
  ext Q
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.property,ht⟩
  · rintro ⟨hg,hr⟩
    exact ⟨⟨Q,hg⟩,hr,rfl⟩

private local instance mpk_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem restrictedKernelImage {X Y Z : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (G : X →ₗ[ℝ] Y) (R : X →ₗ[ℝ] Z) (H : G.ker →ₗ[ℝ] Z)
    (eq : R.domRestrict G.ker = H) :
    G.ker ⊓ R.ker = H.ker.map G.ker.subtype := by
  subst H
  exact (restrict_kernel_map G R).symm

/-- Register a frame by its image in the ambient space.  Both readings
are evaluated on the very same vector of the original held kernel. -/
private theorem registeredKernelReadings {A W V Z U : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (G : Submodule ℝ V) (H : G →ₗ[ℝ] Z) (read : W ≃ₗ[ℝ] G)
    (T : A →ₗ[ℝ] W) (mono : Injective T) (image : ∀ w, w ∈ T.range ↔ H (read w) = 0)
    (row : W → U → U → ℝ) (pairing : V → U → U → ℝ) (square : V → U → ℝ)
    (mixed : ∀ t u v, row (T t) u v = pairing (read (T t)).val u v)
    (diag : ∀ w u, pairing w u u = square w u) :
    ∃ e : A ≃ₗ[ℝ] H.ker.map G.subtype,
      (∀ t u v, row (T t) u v = pairing (e t).val u v) ∧
      ∀ t u, row (T t) u u = square (e t).val u := by
  let output := G.subtype.comp (read.toLinearMap.comp T)
  have rangeO : output.range = H.ker.map G.subtype := by
    apply Submodule.ext
    intro v
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨read (T t),(image (T t)).mp ⟨t,rfl⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have hm : read.symm w ∈ T.range :=
        (image (read.symm w)).mpr ((congrArg H (read.apply_symm_apply w)).trans hw)
      obtain ⟨t,ht⟩ := hm
      exact ⟨t,congrArg G.subtype ((congrArg read ht).trans (read.apply_symm_apply w))⟩
  have inj : Injective output := Subtype.val_injective.comp (read.injective.comp mono)
  let e := (LinearEquiv.ofInjective output inj).trans (LinearEquiv.ofEq _ _ rangeO)
  exact ⟨e,mixed,fun t u => (mixed t u u).trans (diag (read (T t)).val u)⟩

-- Express all three comparisons before transporting the material carrier.
private abbrev transportedKernelReadings {X Z V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] Z)
    (K : Submodule ℝ V) (pairing : V → X → X → ℝ) (square : V → X → ℝ) : Prop :=
  ∃ e : C.ker ≃ₗ[ℝ] K,
    (∀ Q u v, pencilAt W C u v Q = pairing (e Q).val u v) ∧
    (∀ u v, v ∈ (pencilAt W C u).ker ↔ ∀ t : K, pairing t.val u v = 0) ∧
    ∀ (t : K) (u : X) (sign : ℝ), 0 < sign * kernelForm W C (e.symm t) u u ↔
      0 < sign * square t.val u

private theorem compressionPencilReadings {A X Z K : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] [AddCommGroup K] [Module ℝ K]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] Z)
    (T : A →ₗ[ℝ] W) (image : Injective T ∧ T.range = C.ker)
    (pairing : K → X → X → ℝ) (square : K → X → ℝ)
    (readings : ∃ frame : A ≃ₗ[ℝ] K,
      (∀ t u v, (T t).val u v = pairing (frame t) u v) ∧
      ∀ t u, (T t).val u u = square (frame t) u) :
    ∃ e : C.ker ≃ₗ[ℝ] K,
      (∀ Q u v, pencilAt W C u v Q = pairing (e Q) u v) ∧
      (∀ u v, v ∈ (pencilAt W C u).ker ↔ ∀ t : K, pairing t u v = 0) ∧
      ∀ (t : K) (u : X) (sign : ℝ), 0 < sign * kernelForm W C (e.symm t) u u ↔
        0 < sign * square t u := by
  let chart : A ≃ₗ[ℝ] C.ker :=
    (LinearEquiv.ofInjective T image.1).trans (LinearEquiv.ofEq _ _ image.2)
  obtain ⟨frame,mixed,diag⟩ := readings
  let e := chart.symm.trans frame
  have rep (Q : C.ker) : T (chart.symm Q) = Q.val :=
    congrArg Subtype.val (chart.apply_symm_apply Q)
  have pair (Q : C.ker) (u v : X) : pencilAt W C u v Q = pairing (e Q) u v := by
    exact (congrArg (fun w : W => w.val u v) (rep Q).symm).trans (mixed (chart.symm Q) u v)
  refine ⟨e,pair,?_,?_⟩
  · intro u v
    constructor
    · intro hv t
      have zero : pencilAt W C u v = 0 := hv
      exact (congrArg (fun r => pairing r u v) (e.apply_symm_apply t).symm).trans
        ((pair (e.symm t) u v).symm.trans (DFunLike.congr_fun zero (e.symm t)))
    · intro h
      change pencilAt W C u v = 0
      exact LinearMap.ext fun Q => (pair Q u v).trans (h (e Q))
  · intro t u sign
    let Q := e.symm t
    have h : Q.val.val u u = square t u :=
      (congrArg (fun w : W => w.val u u) (rep Q).symm).trans
        ((diag (chart.symm Q) u).trans (congrArg (fun r => square r u) (e.apply_symm_apply t)))
    exact (congrArg (fun y : ℝ => 0 < sign * y) h).to_iff

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeElectedKernelPencilCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

private abbrev kernelModelNorm : NormedAddCommGroup (SymmetricSquare Model) :=
  squareNorm (V := Model)
private abbrev kernelModelSpace : NormedSpace ℝ (SymmetricSquare Model) := inferInstance
private abbrev kernelModelFinite : FiniteDimensional ℝ (SymmetricSquare Model) := inferInstance
end StressFiberNorms
attribute [local instance] kernelModelNorm kernelModelSpace kernelModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

open Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Angles" => Torus (n/20)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Angles)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

private theorem kernelDiagonal (x : M) (Q : Old x) (u : TangentSpace IM x →L[ℝ] ℝ) :
    HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q u u =
      NativeStress.originalSquare (I := IM) x u Q := by
  rw [NativeStress.originalSquare_apply]
  exact (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M x) Q u).trans
    ((Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) x).2 Q u)

variable {lo hi : ℝ} (radius : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))

/-- The residual kernel included into the original physical tensor fiber. -/
def materialAmbientKernel (q : Raw) (k : PaidMark n M lo hi) : Submodule ℝ (Old k.1) :=
  (MC radius B q k).ker.map (Hold k).ker.subtype
section Registered
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {«D» raw z m ρ sf θ d ds ε δ C code radius B}
variable {ord : lo≤hi} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "Vel" => (Fin (4*n) → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "ModelKer" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))
local notation "Forms" s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)
local notation "AmbientKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- Every tensor in the actual material kernel has a unique coordinate
in the elected ordered frame. Polarized and diagonal readings use
the physical tangent chart of this exact patch. -/
theorem MaterialKernelPatch.registered_original_kernel (q : Parameter) (s : ChartSpace × Vel)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let k := sprayMark ord (μ s.1)
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let cot := P.cotangentReindex s hs
    let T := P.registeredOrderedFrame b q s hq
    ∃ e : ModelKer ≃ₗ[ℝ] AmbientKer radius B (materialRawDecode (n := n) q) k,
      (∀ t u v,(T t).val u v=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e t).val (cot u) (cot v)) ∧
      ∀ t u,(T t).val u u=originalSquare (I := IM) k.1 (cot u) (e t).val := by
  intro k hs cot T
  have image := P.registeredOrderedFrame_image b q s hq imm
  let read : Forms s ≃ₗ[ℝ] (Hold k).ker := (P.formEquiv b s hs).symm.trans (P.heldCoord s.1 hs)
  let H := (MC radius B (materialRawDecode (n := n) q) k).toLinearMap
  have rangeForm : T.range = (P.formCompression b (materialRawDecode (n := n) q) s hs).ker :=
    image.2.trans (P.cubicCompression_ker b q s hs imm)
  have rangeRead (w : Forms s) : w ∈ T.range ↔ H (read w) = 0 :=
    (congrArg (fun R : Submodule ℝ (Forms s) => w ∈ R) rangeForm).to_iff
  exact registeredKernelReadings (A := ↥(ModelKer)) (W := ↥(Forms s)) (V := Old k.1) (U := Cov)
    (Hold k).ker H read T image.1 rangeRead
    (fun Q u v => Q.val u v)
    (fun Q u v => HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
      Q (cot u) (cot v))
    (fun Q u => originalSquare (I := IM) k.1 (cot u) Q)
    (fun t u v => P.toOriginalForm_apply b s hs (T t) u v)
    (fun Q u => kernelDiagonal k.1 Q (cot u))

/-- The two right slots of the P03 operator and the signed diagonal
are evaluations on all and only the original material-kernel tensors. -/
theorem MaterialKernelPatch.compression_pencil_reads (q : Parameter) (s : ChartSpace × Vel)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let k := sprayMark ord (μ s.1)
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let W := Forms s
    let K := AmbientKer radius B (materialRawDecode (n := n) q) k
    let cot := P.cotangentReindex s hs
    ∃ e : C₀.ker ≃ₗ[ℝ] K,
      (∀ Q u v,pencilAt W C₀ u v Q=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e Q).val (cot u) (cot v)) ∧
      (∀ u v,v∈(pencilAt W C₀ u).ker ↔ ∀ t : K,HeldPencil.bilinear
        (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val (cot u) (cot v)=0) ∧
      ∀ (t : K) (u : Cov) (sign : ℝ),0<sign*kernelForm W C₀ (e.symm t) u u ↔
        0<sign*originalSquare (I := IM) k.1 (cot u) t.val := by
  intro k hs C₀ W K cot
  exact compressionPencilReadings (A := ↥(ModelKer)) (X := Cov) (K := ↥K)
    W C₀ (P.registeredOrderedFrame b q s hq)
    (P.registeredOrderedFrame_image b q s hq imm)
    (fun (t : K) u v => HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
      t.val (cot u) (cot v))
    (fun (t : K) u => originalSquare (I := IM) k.1 (cot u) t.val)
    (P.registered_original_kernel b q s hq imm)

end Registered
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Bundle
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance electedDefAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := IM) f
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance electedDefTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ElectedDefinitions
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" patchArg:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center patchArg))))))
local notation "Point" patchArg:arg => (ChartSpace × Velocities patchArg)
local notation "Forms" basisArg:arg patchArg:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchArg) s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

private local instance electedDefFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Keep the original sheet parameter and both Schur differentials of every group. -/
def MaterialKernelPatch.regularSignedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C₀ sur τ sign A (Reg s) (originalMaterialPivot (X := Cov) j)
        (P.cubicBeta s) (P.cubicMask s) n)

end ElectedDefinitions

/-- The same marked covering condition, with the exact coordinates of
all finite groups on their common regular signed sheet. -/
def OriginalRegularSignedGroupRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → Patch ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).regularSignedGroupFiber b imm q (x,((chart j i).rawRead (q,x)).2) h

#print axioms MaterialKernelPatch.regularSignedGroupFiber
#print axioms OriginalRegularSignedGroupRotation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
/-! Continuity of the complete elected left bases and of both signs
in the physical mark and the tested stress. All compressed operators
are those of the fixed rotation in the elected material chart. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section BasisTransfer

variable {A B «ι» : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem basis_of_left_equivalence (e : A ≃ₗ[ℝ] B) (L : Submodule ℝ A) (R : Submodule ℝ B)
    (b : Basis «ι» ℝ L) (members : ∀ x,x∈L ↔ e x∈R) :
    ∃ c : Basis «ι» ℝ R,∀ i,(c i:B)=e (b i:A) := by
  have hit : L.map e.toLinearMap=R := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y = x := e.injective eq
      exact (members x).mp (same ▸ hy)
    · intro h
      exact ⟨x,(members x).mpr h,rfl⟩
  let F := (L.equivMapOfInjective e.toLinearMap e.injective).trans (LinearEquiv.ofEq _ _ hit)
  refine ⟨b.map F,?_⟩
  intro i
  rw [Module.Basis.map_apply] <;> rfl

end BasisTransfer

private theorem neighborhoodOperatorPullback {Z B X Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (i : B → Z) (S : Set Z) (U : Set B)
    (hA : ContDiffOn ℝ ∞ A S) (hi : ContDiff ℝ ∞ i) (hm : MapsTo i U S) :
    ContDiffOn ℝ ∞ (A ∘ i) U :=
  hA.comp hi.contDiffOn hm

section NeighborhoodSources
variable {Q B V K : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev neighborhoodSourceModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

private theorem neighborhoodInsert_smooth (q : Q) :
    ContDiff ℝ ∞ (fun x : B => ((q,ContinuousLinearMap.id ℝ K),(x,(0 : Fin 0 → V)))) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private abbrev neighborhoodSubspaceNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (U : Submodule ℝ Y) : NormedSpace ℝ U := inferInstance

private abbrev neighborhoodSubspaceFinite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (U : Submodule ℝ Y) :
    FiniteDimensional ℝ U := inferInstance

end NeighborhoodSources

/-- A left equation on the new kernel is the evaluation of the old
dual coordinates after the change of basis.  Transport the entire
basis and the sign together with the right kernel. -/
private theorem materialNeighborhoodTransfer {X K L T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup L] [Module ℝ L] [AddCommMonoid T] [Module ℝ T]
    (A : X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ K))
    (left : L →ₗ[ℝ] Module.Dual ℝ X) (R : Submodule ℝ X)
    (e : K ≃ₗ[ℝ] L) (nativeMap : L ≃ₗ[ℝ] T)
    (u : X) (v : CubicKernelCoordinates K) (sign : ℝ) (test : T → ℝ)
    (r : Fin 2 → X) (l : Fin 96 → CubicKernelCoordinates K)
    (same : A.ker = R)
    (pair : ∀ x Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A x) Q = left (e Q) x)
    (reads : ∀ t, 0 < sign * left (nativeMap.symm t) u ↔ 0 < sign * test t)
    (positive : 0 < sign * (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A u)
      ((cubicKernelCoordinatesEquiv K).symm v))
    (rank : finrank ℝ A.ker = 96) (right : ∀ i, r i ∈ A.ker)
    (basis : Basis (Fin 96) ℝ (signedLeftReading (K := K) A).ker)
    (repr : ∀ i, (basis i : K) = (cubicKernelCoordinatesEquiv K).symm (l i)) :
    0 < sign * test (nativeMap (e ((cubicKernelCoordinatesEquiv K).symm v))) ∧
      finrank ℝ R = 96 ∧ (∀ i, r i ∈ R) ∧
      ∃ out : Basis (Fin 96) ℝ left.ker, ∀ i, (out i : L) =
        e ((cubicKernelCoordinatesEquiv K).symm (l i)) := by
  let Q := (cubicKernelCoordinatesEquiv K).symm v
  have value : 0 < sign * left (e Q) u :=
    positive.trans_eq (congrArg (fun z : ℝ => sign * z) (pair u Q))
  have rel (t : K) :
      t ∈ (signedLeftReading (K := K) A).ker ↔ e t ∈ left.ker := by
    change signedLeftReading (K := K) A t = 0 ↔ left (e t) = 0
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      exact (pair x t).symm.trans (DFunLike.congr_fun h x)
    · intro h
      apply LinearMap.ext
      intro x
      exact (pair x t).trans (DFunLike.congr_fun h x)
  obtain ⟨out,rows⟩ := basis_of_left_equivalence e (signedLeftReading (K := K) A).ker
    left.ker basis rel
  refine ⟨(reads (nativeMap (e Q))).mp ?_,?_,?_,out,fun i => (rows i).trans (congrArg e (repr i))⟩
  · rw [nativeMap.symm_apply_apply]
    exact value
  · rw [← same]
    exact rank
  · rw [← same]
    exact right

private local instance neighborhoodScalarFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance neighborhoodScalarFormFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance materialNeighborhood_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
open Endpoint SignedPencils.P04

private local instance materialNeighborhood_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance materialNeighborhood_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "Arr" => FourColumnFamily n Amb
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Torus (n/20))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

section MaterialPatchProofs
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance neighborhoodBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance neighborhoodBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance neighborhoodOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance neighborhoodOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "MarkKernel" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))

private local instance neighborhoodKernelSpace : NormedSpace ℝ ↥(MarkKernel) :=
  neighborhoodSubspaceNorm (Y := ↥P.domain) MarkKernel

private local instance neighborhoodKernelFinite : FiniteDimensional ℝ ↥(MarkKernel) :=
  neighborhoodSubspaceFinite (Y := ↥P.domain) MarkKernel

private local instance neighborhoodAugmentedModule (g : ℕ) : Module ℝ (P.schurAugmentedSource g) :=
  neighborhoodSourceModule (Q := Parameter) (K := ↥(MarkKernel)) (B := ChartSpace) (V := Cov) g

local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

local notation "MarkAt" param:arg mark:arg =>
  (mark,Prod.snd (MaterialKernelPatch.rawRead P (param,mark)))
local notation "AtCompression" param:arg mark:arg source:arg immersion:arg =>
  MaterialKernelPatch.cubicCompression (b := b) (P := P) param (MarkAt param mark)
    (MaterialKernelPatch.within_support P (materialRawDecode (n := n) param,mark) source) immersion
local notation "GroupIndex" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

def MaterialKernelPatch.signedMarkInput (q : Parameter) (x : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(x,0))

theorem MaterialKernelPatch.signedMarkInput_in (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    P.signedMarkInput q x∈P.augmentedDomain 0 := ⟨hx,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

/-- The coefficient chart uses the very same ordered stress basis at
both material points. The actual compressed kernel at the new mark is
its entire codomain. -/
def MaterialKernelPatch.stress_between_marks (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q a ha imm).ker ≃ₗ[ℝ] (AtCompression q x hx imm).ker :=
  (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).symm.trans
    (P.augmentedKernelEquiv b (P.signedMarkInput q x) (P.signedMarkInput_in q x hx) imm)

theorem MaterialKernelPatch.stress_between_marks_refl (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (Q : (AtCompression q a ha imm).ker) :
    P.stress_between_marks b q a ha a ha imm Q=Q :=
  (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).apply_symm_apply Q

/-- Fix the original stress identification as a function of the
material mark. In particular the center of a stress neighborhood and
its reading at that center use exactly the same identification. -/
def MaterialKernelPatch.nativeStressAtMark (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q x hx imm).ker ≃ₗ[ℝ] NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ x)) :=
  (P.compression_pencil_reads b q (MarkAt q x) hx imm).choose

def MaterialKernelPatch.electedFamilyNeighborhood
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) : Prop :=
      let C₀ := AtCompression q a ha imm
      let encode := cubicKernelCoordinatesEquiv C₀.ker
      let Z := ChartSpace × CubicKernelCoordinates C₀.ker
      let center := (a,encode τ)
      ∃ (V : Set Z) (u : GroupIndex → Z → Cov) (r : GroupIndex → Z → Fin 2 → Cov) (l : GroupIndex → Z → Fin 96 → CubicKernelCoordinates C₀.ker),
        IsOpen V ∧ center∈V ∧
        (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
          ∀ i,l j center i=encode ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
        ∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
          let s := MarkAt q w.1
          let k := sprayMark ord (μ w.1)
          let C' := AtCompression q w.1 hx imm
          let W' := Forms b P s
          let e := P.stress_between_marks b q a ha w.1 hx imm
          let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) q,w.1) hx)
          let nativeMap := P.nativeStressAtMark b q w.1 hx imm
          LinearIndependent ℝ (fun i : GroupIndex×Fin 96 => nativeMap (e (encode.symm (l i.1 w i.2)))) ∧
          (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
            (Stress.referenceNormalSprayStressQuadratic IM M k.1) (nativeMap Q).val (cot v₁) (cot v₂)) ∧
          ∀ j,u j w∈plane ∧ pivot.read (u j w)=1 ∧
            0<sign*originalSquare (I := IM) k.1 (cot (u j w)) (nativeMap (e (encode.symm w.2))).val ∧
            finrank ℝ (rightAt W' C' (u j w))=96 ∧ (∀ i,r j w i∈rightAt W' C' (u j w)) ∧
            ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j w)),∀ i,(basis i:C'.ker)=e (encode.symm (l j w i))

set_option maxHeartbeats 2600000 in
/-- The parameter neighborhood varies both the real material mark and
the stress being tested. On that neighborhood the actual material
quadratic reading has the prescribed sign, and every left tensor in
every continued basis belongs to the true compressed kernel. -/
theorem MaterialKernelPatch.signed_material_neighborhood
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      P.electedFamilyNeighborhood b q a ha imm F := by
  intro C₀ encode W₀ onto τ sign plane pivot F
  let first : GroupIndex := ⟨0,Nat.div_pos room (by decide)⟩
  have square := RegularSignedGroupFamily.square_at_group (X := Cov) (E := Fin (n-1) → ℝ)
    (J := Label) (W := W₀) (C := C₀) F first
  let inc := P.signedMarkInput q
  have source := P.signedMarkInput_in q a ha
  refine Exists.elim (P.augmented_direction_family b (d₀ := 0) (inc a) source imm hf hflag hsite) ?_
  intro A cert
  let U := {x : ChartSpace | (q,x)∈P.rawSource}
  have op : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have sm : ContDiff ℝ ∞ inc :=
    neighborhoodInsert_smooth (Q := Parameter) (B := ChartSpace) (K := ↥(MarkKernel)) (V := Cov) q
  have maps : MapsTo inc U (P.augmentedDomain 0) := fun x hx => P.signedMarkInput_in q x hx
  have readSmooth := neighborhoodOperatorPullback (Z := P.schurAugmentedSource 0) (B := ChartSpace)
    (X := Cov) (Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker))
    A inc (P.augmentedDomain 0) U cert.1 sm maps
  have allGroups := RegularSignedGroupFamily.signed_neighborhood (X := Cov) (E := Fin (n-1) → ℝ)
      (J := Label) (Z := ChartSpace) (W := W₀) (C := C₀)
      F square (A ∘ inc) a U op ha readSmooth cert.2.1
  refine Exists.elim allGroups ?_
  intro V hV
  refine Exists.elim hV ?_
  intro u hu
  refine Exists.elim hu ?_
  intro r hr
  refine Exists.elim hr ?_
  intro l certV
  refine ⟨V,u,r,l,certV.1,certV.2.1,certV.2.2.2.1,certV.2.2.2.2.1,?_⟩
  intro w hw
  have hx : (q,w.1)∈P.rawSource := (certV.2.2.1 hw).1
  refine ⟨hx,?_⟩
  intro s k C' W' e cot nativeMap
  have readings := (P.compression_pencil_reads b q s hx imm).choose_spec
  have here := certV.2.2.2.2.2 w hw
  let fwd := encode.symm.trans (e.trans nativeMap)
  have indNative := here.1.map' fwd.toLinearMap (LinearMap.ker_eq_bot.mpr fwd.injective)
  refine ⟨indNative,readings.1,?_⟩
  intro j
  obtain ⟨inPlane,unit,positive,corank,right,basis,repr⟩ := here.2 j
  have actual := cert.2.2 (inc w.1) (P.signedMarkInput_in q w.1 hx) (u j w)
  refine ⟨inPlane,unit,?_⟩
  exact materialNeighborhoodTransfer (X := Cov) (K := ↥C₀.ker) (L := ↥C'.ker)
    (T := ↥(NativeKer radius B (materialRawDecode (n := n) q) k))
    (A (inc w.1) (u j w)) ((kernelForm W' C').flip (u j w))
    (rightAt W' C' (u j w)) e nativeMap (u j w) w.2 sign
    (fun t => originalSquare (I := IM) k.1 (cot (u j w)) t.val) (r j w) (l j w)
    actual.1 actual.2 (fun t => readings.2.2 t (u j w) sign)
    positive corank right basis repr

/-- At the named original fiber, each nonzero material stress and
either sign are tested before choosing the plane and all its groups. -/
def MaterialKernelPatch.signedNeighborhoodAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let s := MarkAt q a
  let C₀ := AtCompression q a ha imm
  let nativeMap := P.nativeStressAtMark b q a ha imm
  ∀ σ : NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ a)),σ≠0 →
    ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (onto : Surjective C₀) (plane : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ family : RegularSignedGroupFamily (Forms b P s) C₀ onto (nativeMap.symm σ) sign plane
          (Reg s) (originalMaterialPivot (X := Cov) j) (P.cubicBeta s) (P.cubicMask s) n,
          P.electedFamilyNeighborhood b q a ha imm family

theorem MaterialKernelPatch.signedNeighborhoodAt_of_fiber
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.regularSignedGroupFiber b imm q (MarkAt q a) ha) :
    P.signedNeighborhoodAt b q a ha imm := by
  intro s C₀ nativeMap σ hσ sign hs
  have ht : nativeMap.symm σ≠0 := fun h => hσ (nativeMap.symm.injective (h.trans (map_zero nativeMap.symm).symm))
  refine Exists.elim fiber ?_
  intro onto all
  obtain ⟨plane,j,dim,⟨family⟩⟩ := all (nativeMap.symm σ) ht sign hs
  exact ⟨onto,plane,j,dim,family,
    P.signed_material_neighborhood b room q a ha imm hf hflag hsite onto (nativeMap.symm σ)
      sign plane (originalMaterialPivot (X := Cov) j) family⟩

end MaterialPatchProofs

/-- At every original material mark one of the elected charts carries
these neighborhoods for all nonzero physical stresses. The base
point, radius, rotation, and velocity are those of the elected fiber. -/
theorem OriginalRegularSignedGroupRotation.material_neighborhood_at
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
    (k : PaidMark n M lo hi) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      sprayMark ord (μ a)=k ∧ P.signedNeighborhoodAt b q a ha imm := by
  obtain ⟨centers,U,μ,L,count,chart,_,cover,fibers⟩ := elected
  obtain ⟨j,a,_,i,hit,ha⟩ := cover k
  exact ⟨μ j,chart j i,a,ha,hit,(chart j i).signedNeighborhoodAt_of_fiber b room q a ha imm hf hflag hsite
    (fibers j i a ha)⟩

#print axioms basis_of_left_equivalence
#print axioms neighborhoodOperatorPullback
#print axioms neighborhoodInsert_smooth
#print axioms materialNeighborhoodTransfer
#print axioms MaterialKernelPatch.signedMarkInput
#print axioms MaterialKernelPatch.signedMarkInput_in
#print axioms MaterialKernelPatch.stress_between_marks
#print axioms MaterialKernelPatch.stress_between_marks_refl
#print axioms MaterialKernelPatch.nativeStressAtMark
#print axioms MaterialKernelPatch.electedFamilyNeighborhood
#print axioms MaterialKernelPatch.signed_material_neighborhood
#print axioms MaterialKernelPatch.signedNeighborhoodAt
#print axioms MaterialKernelPatch.signedNeighborhoodAt_of_fiber
#print axioms OriginalRegularSignedGroupRotation.material_neighborhood_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
