import CriticalEmbedding.Coefficients.NativeLeftGroupContinuation
import CriticalEmbedding.Coefficients.NativeSchurGroupContinuation

/-! All signed groups vary on a single neighborhood of the material
mark and the tested stress. The sign is checked against that varying
stress in its fixed coefficient coordinates. -/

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
  let H := Z×KCoord
  let O : Set H := U×ˢuniv
  let ext (w : H) := A w.1
  have oO : IsOpen O := op.prod isOpen_univ
  have hb : c∈O := ⟨hz,mem_univ _⟩
  have se : ContDiffOn ℝ ∞ ext O := sm.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  let S : Set (H×X) := O×ˢuniv
  let value (p : H×X) := sign*coefficientPair C.ker (ext p.1 p.2 p.2) p.1.2
  have sv : ContDiffOn ℝ ∞ value S := by
    have ss : ContDiffOn ℝ ∞ (fun p : H×X => ext p.1) S :=
      se.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
    exact contDiffOn_const.mul (((coefficientPair C.ker).contDiff.comp_contDiffOn
      ((ss.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn)).clm_apply (contDiff_fst.snd.contDiffOn))
  let live := S∩value ⁻¹' Ioi 0
  have openLive : IsOpen live := sv.continuousOn.isOpen_inter_preimage (oO.prod isOpen_univ) isOpen_Ioi
  have current (j : G) : (c,(F.mark j).u)∈live := by
    refine ⟨⟨hb,mem_univ _⟩,?_⟩
    change 0<sign*coefficientPair C.ker (A z (F.mark j).u (F.mark j).u) (Kenc τ)
    rw [atCenter,coefficientPair_apply,originalDirectionOperator_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    exact (F.mark j).signed
  obtain ⟨V,u,r,ov,zv,sub,rows⟩ := RegularSignedGroupFamily.continue_all (W := W) (C := C) F square ext c O oO hb se atCenter (fun _ => live)
    (fun _ => openLive) current
  let T (j : G) (w : H) := A w.1 (u j w)
  have smooth (j : G) : ContDiffOn ℝ ∞ (T j) V := (se.mono sub).clm_apply (rows j).2.2.1
  have center (j : G) : T j c=Op (F.mark j).u := by
    change A z (u j c)=_
    rw [atCenter,(rows j).1]
  have rank (j : G) (w : H) (hw : w∈V) : finrank ℝ (T j w).ker=96 :=
    ((rows j).2.2.2.2 w hw).2.2.2.1
  obtain ⟨V',l,ov',zv',sub',left,sleft,continued⟩ :=
    RegularSignedGroupFamily.continue_left_frames (W := W) (C := C) F square T c V ov zv smooth center rank
  refine ⟨V',u,r,l,ov',zv',sub'.trans sub,?_,?_,?_⟩
  · exact fun j => ⟨(rows j).1,(rows j).2.1,left j⟩
  · exact fun j => ⟨((rows j).2.2.1).mono sub',fun i => ((rows j).2.2.2.1 i).mono sub',sleft j⟩
  · intro w hw
    obtain ⟨ind,bases⟩ := continued w hw
    refine ⟨ind,?_⟩
    intro j
    obtain ⟨hg,plane,normalized,dim,mem⟩ := (rows j).2.2.2.2 w (sub' hw)
    exact ⟨plane,normalized,hg.2,dim,mem,bases j⟩

end Marks

#print axioms RegularSignedGroupFamily.signed_neighborhood

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
