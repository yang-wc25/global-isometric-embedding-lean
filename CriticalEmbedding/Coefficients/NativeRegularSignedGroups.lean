import CriticalEmbedding.Coefficients.NativeCubicHighNode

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

#print axioms regularOnExactSheet

variable (W C)

/-- Apply the two original incidence estimates to the same signed
plane and perform the entire finite group election inside the image
of the sheet. -/
theorem original_regular_groups_of_two_incidence_covers {n a : ℕ} (tail : 1000000000000≤n)
    (topology : signedHighNodeThreshold96≤n)
    (hn : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (dimE : finrank ℝ E=n-1)
    (square : finrank ℝ C.ker=n) (hC : Surjective C) (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ)
    (symm : ∀ Q : W,∀ v w : X,Q.val v w=Q.val w v)
    (double : ∀ v w : X,LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w)≤13603*(Nat.sqrt n+1))
    (minrank : ∀ Q : C.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C Q).range)
    (τ : C.ker) (sign : ℝ) (definite : n/9≤signedInertiaIndex (kernelForm W C τ).toQuadraticMap sign)
    (high : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (highRegisteredSchurFailure W C P (originalMaterialPivot i) 96) a)
    (cost : a+(pencilTestDim 96 n+1)≤n)
    (cubic : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (regularCubicFailures W C P (originalMaterialPivot i) 96 β mask) (n-1-96*96)) :
    ∃ («D» : Submodule ℝ X) (i : Fin (finrank ℝ X)),finrank ℝ «D»=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C hC τ sign «D» P (originalMaterialPivot i) β mask n) := by
  obtain ⟨«D»,j,dk,Q,qd,an,proj,reg,ChartIdx,c,⟨Z⟩⟩ := original_signed_sheet_of_two_incidence_covers (n := n) (a := a) W C
    topology hn dimW dimE square hC P β mask τ sign definite high cost cubic
  exact ⟨«D»,j,dk,regularOnExactSheet (W := W) (C := C) (n := n) hC P β mask τ sign
    (originalMaterialPivot (X := X) j) «D» Q qd an proj reg ChartIdx c Z
    tail hn dimW square symm double minrank⟩

#print axioms RegularSignedGroupFamily
#print axioms RegularSignedGroupFamily.to_signed
#print axioms RegularSignedGroupFamily.at_mark
#print axioms original_regular_groups_of_two_incidence_covers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
