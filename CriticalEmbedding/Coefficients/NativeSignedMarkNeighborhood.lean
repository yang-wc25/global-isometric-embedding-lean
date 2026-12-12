import CriticalEmbedding.Coefficients.NativeDiscriminantSlice
import CriticalEmbedding.Coefficients.NativeRegularCubicPencil
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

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


#print axioms basis_of_left_equivalence
#print axioms materialNeighborhoodTransfer
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
