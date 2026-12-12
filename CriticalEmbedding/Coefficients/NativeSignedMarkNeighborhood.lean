import CriticalEmbedding.Coefficients.NativeLeftGroupContinuation
import CriticalEmbedding.Coefficients.NativeSchurGroupContinuation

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
