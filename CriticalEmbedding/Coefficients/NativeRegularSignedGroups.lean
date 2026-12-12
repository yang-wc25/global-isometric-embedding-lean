import CriticalEmbedding.Coefficients.NativeCubicPlaneSlices
import CriticalEmbedding.SignedPencils.P03.SchurPlaneTransversality
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Descent

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance descentHeldGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

local notation "op" => originalDirectionOperator W C
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ (LinearMap.ker C))

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
private theorem radial_plane_lift {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (A : X →L[ℝ] F) (N : F →L[ℝ] T) (P : Submodule ℝ X) (u : X) (piv : CubicWitnessPivot X ℝ) (hu : piv.read u = 1) (inside : u ∈ P)
    (radial : N (A u) = 0) (onP : Surjective (N.comp (A.comp P.subtypeL))) :
    Surjective (N.comp (A.comp (P ⊓ piv.read.ker).subtypeL)) := by
  intro y
  obtain ⟨v,hv⟩ := onP y
  refine ⟨⟨(v:X) - piv.read (v:X) • u, P.sub_mem v.property (P.smul_mem _ inside), ?_⟩, ?_⟩
  · change piv.read ((v:X) - piv.read (v:X) • u) = 0
    simp [hu]
  · change N (A ((v:X) - piv.read (v:X) • u)) = y
    rw [map_sub, map_smul, map_sub, map_smul, radial, smul_zero, sub_zero]
    exact hv

set_option maxHeartbeats 1400000 in
private theorem pencil_normal_lift {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (V : X →L[ℝ] (X →L[ℝ] T)) (P : Submodule ℝ X) (u : X) (piv : CubicWitnessPivot X ℝ)
    (hu : piv.read u=1) (inside : u ∈ P) (onP : Surjective ((rankQNormalBlock (V u)).comp (V.comp P.subtypeL))) :
    Surjective ((rankQNormalBlock (V u)).comp (V.comp (P ⊓ piv.read.ker).subtypeL)) := by
  let B := V u
  exact radial_plane_lift (X := X) (F := X →L[ℝ] T) (T := B.ker →L[ℝ] B.rangeᗮ)
    V (rankQNormalBlock B) P u piv hu inside (rankQBlockD_self B) onP


/-- Removing the radial variation keeps every actual normal reading.
Here the difference remains in the original allowed plane. -/
theorem original_plane_tangent_onto («D» : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (u : X) (inside : u∈«D») (normed : pivot.read u=1)
    (schur : Surjective ((rankQNormalBlock (op u)).comp ((originalDirectionOperator W C).comp «D».subtypeL))) :
    Surjective ((rankQNormalBlock (op u)).comp ((originalDirectionOperator W C).comp («D» ⊓ pivot.read.ker).subtypeL)) := by
  exact pencil_normal_lift (X := X) (T := Y) (op) «D» u pivot normed inside schur

private theorem square_operator (square : finrank ℝ C.ker=finrank ℝ X) :
    finrank ℝ X=finrank ℝ Y :=
  square.symm.trans (Subspace.dual_finrank_eq.symm.trans
    (cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)).finrank_eq)

private theorem eval_same_stress (τ : C.ker) (sign : ℝ) :
    Continuous (fun x : X => sign*kernelForm W C τ x x) := by
  let B : X →L[ℝ] (X →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x => ((kernelForm W C τ) x).toContinuousLinearMap
      map_add' := fun x y => by ext v; exact DFunLike.congr_fun (map_add (kernelForm W C τ) x y) v
      map_smul' := fun a x => by ext v; exact DFunLike.congr_fun (map_smul (kernelForm W C τ) a x) v }
  exact continuous_const.mul (B.continuous.clm_apply continuous_id)

/-- An analytic arc through the actual signed high node, in a
specified neighborhood of that node. Its points have exactly the
requested smaller nullity, with both transverse normals still onto. -/
theorem original_signed_descent_in_plane (square : finrank ℝ C.ker=finrank ℝ X)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) (inside : u∈«D»)
    (normed : pivot.read u=1) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    {k r : ℕ} (fee : r≤k) (rank : finrank ℝ (rightAt W C u)=k)
    (onD : Surjective (intrinsicTerminalSchur W «D» C u)) (onP : Surjective (intrinsicTerminalSchur W P C u))
    (G : Set X) (hG : G∈𝓝 u) :
    let H := «D» ⊓ pivot.read.ker
    ∃ γ : ℝ → H,γ 0=0 ∧ AnalyticAt ℝ γ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),
      let v := u+(γ t:X)
      v∈G ∧ v∈«D» ∧ pivot.read v=1 ∧ 0<sign*kernelForm W C τ v v ∧
      finrank ℝ (rightAt W C v)=r ∧ Surjective (intrinsicTerminalSchur W H C v) ∧
      Surjective (intrinsicTerminalSchur W P C v) := by
  intro H
  let B := op u
  let shift (h : H) := u+(h:X)
  let planeDir := (originalDirectionOperator W C).comp H.subtypeL
  let P₀ := (originalDirectionOperator W C).comp P.subtypeL
  let value (x : X) := sign*kernelForm W C τ x x
  have hs : Continuous shift := continuous_const.add H.subtypeL.continuous
  have hs0 : shift 0=u := by simp [shift]
  let guard := {h : H | shift h∈G ∧ 0<value (shift h) ∧ Surjective ((rankQNormalBlock (op (shift h))).comp P₀)}
  have hnormal := (original_schur_normal_onto_iff W C square P u).mpr onP
  have first : ∀ᶠ h : H in 𝓝 0,shift h∈G :=
    hs.continuousAt.preimage_mem_nhds (hs0.symm ▸ hG)
  have signnear : ∀ᶠ h : H in 𝓝 0,0<value (shift h) :=
    ((isOpen_Ioi.preimage ((eval_same_stress W C τ sign).comp hs)).mem_nhds
      (by change 0<value (shift 0); rw [hs0]; exact positive))
  have normnear : ∀ᶠ h : H in 𝓝 0,Surjective ((rankQNormalBlock (op (shift h))).comp P₀) :=
    ((isOpen_surjective_angular_normal P₀).preimage ((originalDirectionOperator W C).continuous.comp hs)).mem_nhds
      ((congrArg (fun x : X => Surjective ((rankQNormalBlock (op x)).comp P₀)) hs0).mpr hnormal)
  have hr : finrank ℝ B.ker=k := by rw [show B.ker=rightAt W C u from originalDirectionOperator_ker W C u,rank]
  have ht : Surjective ((rankQNormalBlock B).comp planeDir) := original_plane_tangent_onto W C «D» pivot u inside normed
    ((original_schur_normal_onto_iff W C square «D» u).mpr onD)
  obtain ⟨γ,start,analytic,«near»⟩ := guarded_transverse_exact_corank_arc fee B (square_operator W C square) hr
    planeDir ht guard (first.and (signnear.and normnear))
  refine ⟨γ,start,analytic,«near».mono ?_⟩
  rintro t ⟨rank',⟨hG',positive',hP⟩,hD⟩
  have he : op (shift (γ t))=B+planeDir (γ t) := map_add op u ((γ t):X)
  have actualRank : finrank ℝ (rightAt W C (shift (γ t))) = r :=
    (congrArg (fun L : Submodule ℝ X => finrank ℝ L) (originalDirectionOperator_ker W C (shift (γ t)))).symm.trans
      ((congrArg (fun L : X →L[ℝ] Y => finrank ℝ L.ker) he).trans rank')
  have actualNormal := (congrArg (fun L : X →L[ℝ] Y => Surjective ((rankQNormalBlock L).comp planeDir)) he).mpr hD
  have normalized : pivot.read (shift (γ t))=1 := by
    simp only [shift,map_add,normed,show pivot.read (γ t:X)=0 from (γ t).property.2,add_zero]
  exact ⟨hG',«D».add_mem inside (γ t).property.1,normalized,positive',actualRank,
    (original_schur_normal_onto_iff W C square H _).mp actualNormal,(original_schur_normal_onto_iff W C square P _).mp hP⟩

/-- Once an exact node has been opened, an affine neighborhood inside
the same plane yields all the nearby points of that nullity. The
dimension lost to normalization is precisely one. -/
theorem original_signed_exact_plane_sheet (square : finrank ℝ C.ker=finrank ℝ X)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) (inside : u∈«D»)
    (normed : pivot.read u=1) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    {r : ℕ} (rank : finrank ℝ (rightAt W C u)=r)
    (onH : Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C u))
    (onP : Surjective (intrinsicTerminalSchur W P C u)) :
    let H := «D»⊓pivot.read.ker
    ∃ d : ℕ,d+1+r*r=finrank ℝ «D» ∧ ∃ (ψ : (Fin d → ℝ) → H) (read : H →L[ℝ] (Fin d → ℝ))
      (U : Set (Fin d → ℝ)) (O : Set H),
      IsOpen U ∧ 0∈U ∧ IsOpen O ∧ 0∈O ∧ ψ 0=0 ∧ AnalyticOnNhd ℝ ψ U ∧
      BijOn ψ U (O∩{h | finrank ℝ (rightAt W C (u+(h:X)))=r}) ∧ (∀ y∈U,read (ψ y)=y) ∧
      ∀ h∈O,let v := u+(h:X)
        v∈«D» ∧ pivot.read v=1 ∧ 0<sign*kernelForm W C τ v v ∧
        Surjective (intrinsicTerminalSchur W H C v) ∧ Surjective (intrinsicTerminalSchur W P C v) := by
  intro H
  let B := op u
  let F := (originalDirectionOperator W C).comp H.subtypeL
  let T := (originalDirectionOperator W C).comp P.subtypeL
  let shift (h : H) := u+(h:X)
  let value (x : X) := sign*kernelForm W C τ x x
  let guard := {h : H | 0<value (shift h) ∧ Surjective ((rankQNormalBlock (op (shift h))).comp F) ∧
    Surjective ((rankQNormalBlock (op (shift h))).comp T)}
  have hs : Continuous shift := continuous_const.add H.subtypeL.continuous
  have openG : IsOpen guard := (isOpen_Ioi.preimage ((eval_same_stress W C τ sign).comp hs)).inter
    (((isOpen_surjective_angular_normal F).preimage ((originalDirectionOperator W C).continuous.comp hs)).inter
      ((isOpen_surjective_angular_normal T).preimage ((originalDirectionOperator W C).continuous.comp hs)))
  have hs0 : shift 0=u := by simp [shift]
  have full := (original_schur_normal_onto_iff W C square H u).mpr onH
  have zero : (0:H)∈guard :=
    ⟨(congrArg (fun x : X => 0<value x) hs0).mpr positive,
      (congrArg (fun x : X => Surjective ((rankQNormalBlock (op x)).comp F)) hs0).mpr full,
      (congrArg (fun x : X => Surjective ((rankQNormalBlock (op x)).comp T)) hs0).mpr
        ((original_schur_normal_onto_iff W C square P u).mpr onP)⟩
  have center : finrank ℝ B.ker=r := by rw [show B.ker=rightAt W C u from originalDirectionOperator_ker W C u,rank]
  obtain ⟨d,dim,ψ,read,U,O,openU,zu,openO,zo,good,start,analytic,bij,inv,_⟩ :=
    exists_exact_corank_sheet_coordinates B (square_operator W C square) center F full guard (openG.mem_nhds zero)
  let L := pivot.read.comp «D».subtype
  let e : L.ker ≃ₗ[ℝ] H :=
    { toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
      invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Surjective L := fun a => ⟨a • (⟨u,inside⟩ : «D»),by change pivot.read (a • u)=a; simp [normed]⟩
  have dimL := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL,finrank_top,Module.finrank_self,e.finrank_eq] at dimL
  have levels : {h : H | finrank ℝ (B+F h).ker=r}={h | finrank ℝ (rightAt W C (shift h))=r} := by
    ext h
    have he : op (shift h)=B+F h := map_add op u (h:X)
    change finrank ℝ (B+F h).ker=r ↔ finrank ℝ (rightAt W C (shift h))=r
    have eq : finrank ℝ (rightAt W C (shift h))=finrank ℝ (B+F h).ker :=
      (congrArg (fun L : Submodule ℝ X => finrank ℝ L) (originalDirectionOperator_ker W C (shift h))).symm.trans
        (congrArg (fun L : X →L[ℝ] Y => finrank ℝ L.ker) he)
    exact ⟨fun h => eq.trans h,fun h => eq.symm.trans h⟩
  rw [levels] at bij
  refine ⟨d,by omega,ψ,read,U,O,openU,zu,openO,zo,start,analytic,bij,inv,?_⟩
  intro h hh
  obtain ⟨positive',full',given⟩ := good hh
  have normalized : pivot.read (shift h)=1 := by simp only [shift,map_add,normed,show pivot.read (h:X)=0 from h.property.2,add_zero]
  exact ⟨«D».add_mem inside h.property.1,normalized,positive',
    (original_schur_normal_onto_iff W C square H _).mp full',(original_schur_normal_onto_iff W C square P _).mp given⟩

/-- The actual projective sheet object consumed by the signed group
election. Its coordinates lie in the prescribed plane, meet the chosen
neighborhood, and keep both normals onto. The affine inverse is extended
linearly from the normalized tangent plane to the ambient directions. -/
theorem original_plane_signed_projective_sheet (square : finrank ℝ C.ker=finrank ℝ X)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) (inside : u∈«D»)
    (normed : pivot.read u=1) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    {k r : ℕ} (fee : r≤k) (rank : finrank ℝ (rightAt W C u)=k)
    (onD : Surjective (intrinsicTerminalSchur W «D» C u)) (onP : Surjective (intrinsicTerminalSchur W P C u))
    (G : Set X) (openG : IsOpen G) (base : u∈G) :
    let sheet := G∩(«D»:Set X)∩{v | pivot.read v=1}
    ∃ Q : ExactSignedProjectiveSheet W C τ sign sheet r,
      Q.d+1+r*r=finrank ℝ «D» ∧ AnalyticOnNhd ℝ Q.φ Q.U ∧
      (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (Q.φ y))) ∧
      ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W P C (Q.φ y)) := by
  intro sheet
  let H := «D»⊓pivot.read.ker
  obtain ⟨γ,_,_,«near»⟩ :=
    original_signed_descent_in_plane W C square «D» P pivot u inside normed τ sign positive fee rank onD onP G (openG.mem_nhds base)
  obtain ⟨t,hg,hd,hn,hpos,hr,hH,hP⟩ := «near».exists
  let v := u+(γ t:X)
  obtain ⟨d,dim,ψ,read,U,O,openU,zu,_,_,ψ0,an,bij,inv,guard⟩ :=
    original_signed_exact_plane_sheet W C square «D» P pivot v hd hn τ sign hpos hr hH hP
  let φ (y : Fin d → ℝ) := v+(ψ y:X)
  have analytic : AnalyticOnNhd ℝ φ U := fun y hy => analyticAt_const.add ((H.subtypeL.analyticAt _).comp (an y hy))
  let V := U∩interior (φ ⁻¹' G)
  have openV : IsOpen V := openU.inter isOpen_interior
  have zv : (0 : Fin d → ℝ)∈V := by
    refine ⟨zu,mem_interior_iff_mem_nhds.mpr ((analytic 0 zu).continuousAt.preimage_mem_nhds (openG.mem_nhds ?_))⟩
    simpa only [φ,ψ0,Submodule.coe_zero,add_zero] using hg
  obtain ⟨π,left⟩ := H.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  let readX := read.comp π.toContinuousLinearMap
  have undo (h : H) : π (h:X)=h := DFunLike.congr_fun left h
  have readback (y) (hy : y∈V) : readX (φ y) + (-readX v)=y := by
    change readX (v+(ψ y:X))+(-readX v)=y
    rw [map_add,add_right_comm,add_neg_cancel,zero_add]
    change read (π (ψ y:X))=y
    rw [undo,inv y hy.1]
  let Q : ExactSignedProjectiveSheet W C τ sign sheet r :=
    { d := d
      φ := φ
      read := readX
      offset := -readX v
      ell := pivot.read
      U := V
      openU := openV
      nonemptyU := ⟨0,zv⟩
      smooth := fun y hy => (analytic y hy.1).contDiffAt.contDiffWithinAt
      read_eq := readback
      normalized := fun y hy => (guard _ (bij.mapsTo hy.1).1).2.1
      onSheet := fun y hy => ⟨⟨(show y ∈ φ ⁻¹' G from interior_subset hy.2),(guard _ (bij.mapsTo hy.1).1).1⟩,(guard _ (bij.mapsTo hy.1).1).2.1⟩
      signed := fun y hy => (guard _ (bij.mapsTo hy.1).1).2.2.1
      rightDimension := fun y hy => (bij.mapsTo hy.1).2 }
  exact ⟨Q,dim,fun y hy => analytic y hy.1,fun y hy => (guard _ (bij.mapsTo hy.1).1).2.2.2.1,
    fun y hy => (guard _ (bij.mapsTo hy.1).1).2.2.2.2⟩

end Descent
#print axioms original_plane_tangent_onto
#print axioms original_signed_descent_in_plane
#print axioms original_signed_exact_plane_sheet
#print axioms original_plane_signed_projective_sheet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Frame

variable {k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private abbrev FrameDomain (k : ℕ) := Fin k → ℝ
private abbrev axisRead (j : Fin k) : FrameDomain k →L[ℝ] ℝ := ContinuousLinearMap.proj j

private def axisDrop (j : Fin k) : FrameDomain k →L[ℝ] (axisRead j).ker :=
  ((ContinuousLinearMap.id ℝ (FrameDomain k))-(axisRead j).smulRight (Pi.single j 1)).codRestrict
    (axisRead j).ker fun v => by
    change (v j)-(axisRead j v) • (Pi.single j (1:ℝ) : FrameDomain k) j=0
    simp [axisRead]

private def solveFrame (j : Fin k) (y : FrameDomain k) (R : (axisRead j).ker →L[ℝ] X) (x : X) :
    FrameDomain k →L[ℝ] X :=
  R.comp (axisDrop j)+(axisRead j).smulRight ((y j)⁻¹ • (x-R (axisDrop j y)))

private theorem recoverFrame (j : Fin k) (T : FrameDomain k →L[ℝ] X) (y : FrameDomain k) (hy : y j≠0) :
    solveFrame j y (T.comp (axisRead j).ker.subtypeL) (T y)=T := by
  let e : FrameDomain k := Pi.single j 1
  have delta (v : FrameDomain k) : T ((axisDrop j v : (axisRead j).ker) : FrameDomain k)=T v-v j • T e := by
    change T (v-v j • e)=_
    rw [map_sub,map_smul]
  have col : (y j)⁻¹ • (T y-T ((axisDrop j y : (axisRead j).ker) : FrameDomain k))=T e := by
    rw [delta,sub_sub_cancel,smul_smul,inv_mul_cancel₀ hy,one_smul]
  apply ContinuousLinearMap.ext
  intro v
  change T ((axisDrop j v : (axisRead j).ker) : FrameDomain k)+v j •
    ((y j)⁻¹ • (T y-T ((axisDrop j y : (axisRead j).ker) : FrameDomain k)))=T v
  rw [col,delta,sub_add_cancel]

private theorem planeFrameDimension (j : Fin k) :
    finrank ℝ (FrameDomain k →L[ℝ] X)=k*finrank ℝ X ∧
      finrank ℝ ((axisRead j).ker →L[ℝ] X)=(k-1)*finrank ℝ X := by
  have hf : Surjective (axisRead j) := fun a => ⟨Pi.single j a,by simp [axisRead]⟩
  have rank := (axisRead j).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_self] at rank
  have full : finrank ℝ (FrameDomain k)=k := by simp [FrameDomain]
  change 1+finrank ℝ (axisRead j).ker=finrank ℝ (FrameDomain k) at rank
  have small : finrank ℝ (axisRead j).ker=k-1 := by omega
  let d : (FrameDomain k →ₗ[ℝ] X) ≃ₗ[ℝ] (FrameDomain k →L[ℝ] X) := LinearMap.toContinuousLinearMap
  let t : ((axisRead j).ker →ₗ[ℝ] X) ≃ₗ[ℝ] ((axisRead j).ker →L[ℝ] X) := LinearMap.toContinuousLinearMap
  exact ⟨d.symm.finrank_eq.trans (by rw [Module.finrank_linearMap,full]),
    t.symm.finrank_eq.trans (by rw [Module.finrank_linearMap,small])⟩

private theorem solveFrame_differentiable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : Fin k) {O : Set Z} (y : Z → FrameDomain k) (R : Z → (axisRead j).ker →L[ℝ] X) (x : Z → X)
    (dy : DifferentiableOn ℝ y O) (dR : DifferentiableOn ℝ R O) (dx : DifferentiableOn ℝ x O)
    (nz : ∀ z∈O,y z j≠0) : DifferentiableOn ℝ (fun z => solveFrame j (y z) (R z) (x z)) O := by
  let B := fun z => (R z).comp (axisDrop j)
  have dB : DifferentiableOn ℝ B O := dR.clm_comp (differentiableOn_const (axisDrop j))
  have a : DifferentiableOn ℝ (fun z => ((y z) j)⁻¹) O :=
    ((axisRead j).differentiable.comp_differentiableOn dy).inv nz
  have col : DifferentiableOn ℝ (fun z => ((y z) j)⁻¹ • (x z-R z (axisDrop j (y z)))) O :=
    a.smul (dx.sub (dR.clm_apply ((axisDrop j).differentiable.comp_differentiableOn dy)))
  let push := (ContinuousLinearMap.smulRightL ℝ (FrameDomain k) X) (axisRead j)
  exact dB.add (push.differentiable.comp_differentiableOn col)

private theorem frameBudget {m d n h : ℕ} (j : Fin k) (small : m<d) (fee : d+k≤n+h) :
    m+k+(k-1)*n<k*n+h := by
  have kpos := j.isLt
  have sum : (k-1)*n+n=k*n := by
    conv_rhs => rw [show k=(k-1)+1 by omega,add_mul,one_mul]
  rw [←sum]
  omega

private abbrev FrameParamSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (j : Fin k) :=
  (RealChartSpace m × FrameDomain k) × ((axisRead j).ker →L[ℝ] X)

private def frameHostCoordinates (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : RealChartSpace (finrank ℝ V) ≃L[ℝ] V :=
  (realRowCoordinates V).toContinuousLinearEquiv.symm

private theorem frameCoordinateParts {A B C Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Z ≃L[ℝ] ((A × B) × C)) (U : Set Z) :
    DifferentiableOn ℝ (fun z => (e z).1.1) U ∧
    DifferentiableOn ℝ (fun z => (e z).1.2) U ∧
    DifferentiableOn ℝ (fun z => (e z).2) U := by
  have he : Differentiable ℝ (fun z => e z) := e.differentiable
  exact ⟨he.fst.fst.differentiableOn, he.fst.snd.differentiableOn, he.snd.differentiableOn⟩

private theorem frameInversePost {Z A B : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃L[ℝ] B) (u : Z → B) {U : Set Z} (hu : DifferentiableOn ℝ u U) :
    DifferentiableOn ℝ (fun z => e.symm (u z)) U :=
  e.symm.differentiable.comp_differentiableOn hu

private theorem frameProductDimension (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (m k : ℕ) :
    finrank ℝ ((RealChartSpace m × FrameDomain k) × V) = m+k+finrank ℝ V := by
  rw [Module.finrank_prod, Module.finrank_prod]
  simp [RealChartSpace,FrameDomain]

private theorem frameChartBudget {m d h : ℕ} (j : Fin k) (small : m < d)
    (fee : d + k ≤ finrank ℝ X + h) :
    finrank ℝ (FrameParamSpace X m j) <
      finrank ℝ (FrameDomain k →L[ℝ] X) + finrank ℝ (RealChartSpace h) := by
  obtain ⟨total,off⟩ := planeFrameDimension (X := X) j
  have vdim : finrank ℝ (FrameParamSpace X m j) = m+k+(k-1)*finrank ℝ X :=
    (frameProductDimension ((axisRead j).ker →L[ℝ] X) m k).trans
      (congrArg (fun a => m+k+a) off)
  have hd : finrank ℝ (RealChartSpace h) = h := by simp [RealChartSpace]
  rw [vdim, total, hd]
  exact frameBudget j small fee

private theorem frameChartDifferentiability {m p n : ℕ} (j : Fin k)
    (O : Set (RealChartSpace m)) (f : RealChartSpace m → X)
    (hf : DifferentiableOn ℝ f O)
    (host : RealChartSpace n ≃L[ℝ] FrameParamSpace X m j)
    (param : RealChartSpace p ≃L[ℝ] (FrameDomain k →L[ℝ] X)) :
    let domain := {v : RealChartSpace n | (host v).1.1 ∈ O ∧ (host v).1.2 j ≠ 0}
    let read := fun v => f (host v).1.1
    DifferentiableOn ℝ (fun v => param.symm
      (solveFrame j (host v).1.2 (host v).2 (read v))) domain ∧ DifferentiableOn ℝ read domain := by
  intro domain read
  have parts := frameCoordinateParts (Z := RealChartSpace n) (A := RealChartSpace m)
    (B := FrameDomain k) (C := (axisRead j).ker →L[ℝ] X) host domain
  have dr : DifferentiableOn ℝ read domain :=
    hf.comp parts.1 (fun _ hx => hx.1)
  have ds := solveFrame_differentiable (X := X) (Z := RealChartSpace n)
    j (O := domain) (fun v => (host v).1.2) (fun v => (host v).2) read
    parts.2.1 parts.2.2 dr (fun _ hx => hx.2)
  exact ⟨frameInversePost (Z := RealChartSpace n) (A := RealChartSpace p)
    (B := FrameDomain k →L[ℝ] X) param
    (fun v => solveFrame j (host v).1.2 (host v).2 (read v)) ds,dr⟩

private theorem frameChartHit {m p n : ℕ} (j : Fin k)
    (O : Set (RealChartSpace m)) (f : RealChartSpace m → X)
    (host : RealChartSpace n ≃L[ℝ] FrameParamSpace X m j)
    (param : RealChartSpace p ≃L[ℝ] (FrameDomain k →L[ℝ] X))
    (θ : RealChartSpace p) (v : RealChartSpace m) (hv : v ∈ O)
    (b : FrameDomain k) (hj : b j ≠ 0) (same : param θ b = f v) :
    ∃ w : RealChartSpace n, ((host w).1.1 ∈ O ∧ (host w).1.2 j ≠ 0) ∧
      param.symm (solveFrame j (host w).1.2 (host w).2 (f (host w).1.1)) = θ ∧
      f (host w).1.1 = f v := by
  let T := param θ
  let W : FrameParamSpace X m j := ((v,b),T.comp (axisRead j).ker.subtypeL)
  obtain ⟨w,hw⟩ := host.surjective W
  refine ⟨w,?_⟩
  let property := fun q : FrameParamSpace X m j =>
    (q.1.1 ∈ O ∧ q.1.2 j ≠ 0) ∧
    param.symm (solveFrame j q.1.2 q.2 (f q.1.1)) = θ ∧ f q.1.1 = f v
  refine (congrArg property hw).mpr ?_
  have h : solveFrame j b (T.comp (axisRead j).ker.subtypeL) (f v) = T :=
    (congrArg (solveFrame j b (T.comp (axisRead j).ker.subtypeL)) same.symm).trans
      (recoverFrame j T b hj)
  exact ⟨⟨hv,hj⟩,(congrArg param.symm h).trans (param.symm_apply_apply θ),rfl⟩

private theorem frameChartWithCoordinates {m n p : ℕ} (j : Fin k)
    (O : Set (RealChartSpace m)) (f : RealChartSpace m → X)
    (diff : DifferentiableOn ℝ f O)
    (host : RealChartSpace n ≃L[ℝ] FrameParamSpace X m j)
    (param : RealChartSpace p ≃L[ℝ] (FrameDomain k →L[ℝ] X)) :
    ∃ (dom : Set (RealChartSpace n)) (frame : RealChartSpace n → RealChartSpace p)
      (dir : RealChartSpace n → X),
      DifferentiableOn ℝ frame dom ∧ DifferentiableOn ℝ dir dom ∧
      ∀ (θ : RealChartSpace p) (b : FrameDomain k) (v : RealChartSpace m),
        v ∈ O → b j ≠ 0 → param θ b = f v →
        ∃ w ∈ dom, frame w = θ ∧ dir w = f v := by
  let dom := {w : RealChartSpace n | (host w).1.1 ∈ O ∧ (host w).1.2 j ≠ 0}
  let dir (w : RealChartSpace n) := f (host w).1.1
  let frame (w : RealChartSpace n) :=
    param.symm (solveFrame j (host w).1.2 (host w).2 (dir w))
  have both := frameChartDifferentiability (X := X) (m := m) (n := n) (p := p)
    j O f diff host param
  refine ⟨dom,frame,dir,both.1,both.2,?_⟩
  intro θ b v hv hj same
  exact frameChartHit (X := X) (m := m) (n := n) (p := p) j O f host param θ v hv b hj same

private theorem frameChartAtAxis {m d h : ℕ} (j : Fin k)
    (O : Set (RealChartSpace m)) (f : RealChartSpace m → X)
    (small : m < d) (fee : d + k ≤ finrank ℝ X + h) (diff : DifferentiableOn ℝ f O) :
    ∃ (dim : ℕ) (dom : Set (RealChartSpace dim))
      (frame : RealChartSpace dim → RealChartSpace (finrank ℝ (FrameDomain k →L[ℝ] X)))
      (dir : RealChartSpace dim → X),
      dim < finrank ℝ (FrameDomain k →L[ℝ] X) + finrank ℝ (RealChartSpace h) ∧
      DifferentiableOn ℝ frame dom ∧ DifferentiableOn ℝ dir dom ∧
      ∀ (θ : RealChartSpace (finrank ℝ (FrameDomain k →L[ℝ] X)))
        (b : FrameDomain k) (v : RealChartSpace m),
        v ∈ O → b j ≠ 0 → linearFrameCoordinates (FrameDomain k) X θ b = f v →
        ∃ w ∈ dom, frame w = θ ∧ dir w = f v := by
  obtain ⟨dom,frame,dir,df,ddir,hit⟩ :=
    frameChartWithCoordinates (X := X) (m := m)
      (n := finrank ℝ (FrameParamSpace X m j)) (p := finrank ℝ (FrameDomain k →L[ℝ] X))
      j O f diff (frameHostCoordinates (FrameParamSpace X m j))
      (linearFrameCoordinates (FrameDomain k) X)
  exact ⟨finrank ℝ (FrameParamSpace X m j),dom,frame,dir,
    frameChartBudget (X := X) j small fee,df,ddir,hit⟩

/-- Almost every original frame admits no immersed h-dimensional
patch of exceptional nonzero directions in its range. The parameter
is the complete frame, including all changes of basis and scale. -/
theorem ae_full_frame_misses_cubic_images {d h : ℕ} (S : Set X) (cover : differentiableImageCover S d)
    (fee : d+k≤finrank ℝ X+h) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ (FrameDomain k →L[ℝ] X)),
      let T := linearFrameCoordinates (FrameDomain k) X θ
      ∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X) (z : RealChartSpace h),IsOpen U → z∈U →
        ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) → (∀ y∈U,φ y≠0 ∧ φ y∈T.range) →
        ∃ y∈U,φ y∉S := by
  obtain ⟨I,c,m,O,f,small,diff,hit⟩ := cover
  letI : Countable I := c
  choose dim dom frame dir budget df ddir recover using
    (fun a : I × Fin k => frameChartAtAxis (X := X) (m := m a.1) (d := d) (h := h)
      a.2 (O a.1) (f a.1) (small a.1) fee (diff a.1))
  filter_upwards [ae_joint_fibers_avoid_immersed_patches (T := RealChartSpace h)
    (p := finrank ℝ (FrameDomain k →L[ℝ] X)) dim dom frame dir budget df ddir] with θ outside
  intro T U φ z openU hin smooth injective inRange
  obtain ⟨y,hy,miss⟩ := outside U φ z openU hin smooth injective
  refine ⟨y,hy,fun fail => ?_⟩
  obtain ⟨i,v,hv,repr⟩ := hit _ fail
  obtain ⟨ne,b,same⟩ := inRange y hy
  have active : ∃ j,b j≠0 := by
    by_contra! allZero
    have zero : b=0 := funext allZero
    exact ne (same.symm.trans (by rw [zero,map_zero]))
  obtain ⟨j,hj⟩ := active
  obtain ⟨w,hw,src,dest⟩ := recover (i,j) θ b v hv hj (same.trans repr.symm)
  exact miss (i,j) w hw src (dest.trans repr)

#print axioms solveFrame_differentiable
#print axioms frameBudget
#print axioms FrameParamSpace
#print axioms frameHostCoordinates
#print axioms frameCoordinateParts
#print axioms frameInversePost
#print axioms frameProductDimension
#print axioms frameChartBudget
#print axioms frameChartWithCoordinates
#print axioms frameChartAtAxis

#print axioms frameChartHit
#print axioms frameChartDifferentiability

end Frame

section RegularFrames

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J] [Countable F]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance frameFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) {k d h r : ℕ}

private theorem frame_normal_onto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : X →L[ℝ] (X →L[ℝ] V)) (T : (Fin k → ℝ) →L[ℝ] X)
    (y : Fin k → ℝ) (S : Submodule ℝ X)
    (step : Surjective ((rankQNormalBlock (A (T y))).comp A) →
      Surjective ((rankQNormalBlock (A (T y))).comp (A.comp T)))
    (onS : Surjective ((rankQNormalBlock (A (T y))).comp (A.comp S.subtypeL))) :
    Surjective ((rankQNormalBlock (A (T y))).comp (A.comp T.range.subtypeL)) := by
  have ambient : Surjective ((rankQNormalBlock (A (T y))).comp A) := by
    intro w
    obtain ⟨v,hv⟩ := onS w
    exact ⟨v.val,hv⟩
  intro w
  obtain ⟨v,hv⟩ := step ambient w
  exact ⟨⟨T v,⟨v,rfl⟩⟩,hv⟩

set_option maxHeartbeats 700000 in
private theorem frame_transverse_at_registered (square : finrank ℝ C.ker=finrank ℝ X) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),
      let T := linearFrameCoordinates (Fin k → ℝ) X θ
      ∀ x∈T.range,x≠0 → Surjective (intrinsicTerminalSchur W P C x) →
        Surjective (intrinsicTerminalSchur W T.range C x) := by
  let B := originalDirectionOperator W C
  filter_upwards [ae_linearFrame_transverse_actual_pencil (k := k) B] with θ trans
  intro T x inside hx onto
  obtain ⟨y,rfl⟩ := inside
  have hy : y≠0 := fun h => hx (by rw [h,map_zero])
  have hP := (original_schur_normal_onto_iff W C square P (T y)).mpr onto
  exact (original_schur_normal_onto_iff W C square T.range (T y)).mp
    (frame_normal_onto (V := CubicKernelCoordinates (Module.Dual ℝ C.ker)) B T y P (trans y hy) hP)

/-- One full-rank frame parameter pays all nominated projective
normalizations and also retains the transverse Schur differential
on the range of this very frame. -/
theorem ae_frame_slice_and_schur (square : finrank ℝ C.ker=finrank ℝ X)
    (piv : F → CubicWitnessPivot X ℝ) (β : J → X) (mask : J → ℝ)
    (fee : d+k≤finrank ℝ X+h)
    (cover : ∀ j,differentiableImageCover (regularCubicFailures W C P (piv j) r β mask) d) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),
      let T := linearFrameCoordinates (Fin k → ℝ) X θ
      (∀ x∈T.range,x≠0 → Surjective (intrinsicTerminalSchur W P C x) →
        Surjective (intrinsicTerminalSchur W T.range C x)) ∧
      ∀ j (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),
        IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
        (∀ y∈U,φ y∈regularCubicDirections W C P (piv j) r) → (∀ y∈U,φ y∈T.range) →
          ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I) := by
  have all := ae_all_iff.mpr (fun j : F => ae_full_frame_misses_cubic_images
    (k := k) (d := d) (h := h) (regularCubicFailures W C P (piv j) r β mask) (cover j) fee)
  filter_upwards [all,frame_transverse_at_registered (k := k) W C P square] with θ misses transverse
  intro T
  refine ⟨transverse,?_⟩
  intro j U φ openU analytic immersed regular inPlane
  apply actual_bad_charts_of_dense_good W C β mask square U openU φ analytic (fun y hy => (regular y hy).2.1)
  intro V openV ne sub
  obtain ⟨z,hz⟩ := ne
  have rangeWitness (v) (hv : v∈V) : φ v≠0 ∧ φ v∈T.range := by
    refine ⟨?_,inPlane v (sub hv)⟩
    intro zero
    have normed := (regular v (sub hv)).1
    rw [zero,map_zero] at normed
    exact zero_ne_one normed
  obtain ⟨y,hy,good⟩ := misses j V φ z openV hz (analytic z (sub hz)).contDiffAt (immersed z (sub hz)) rangeWitness
  exact ⟨y,hy,fun fail => good ⟨regular y (sub hy),fail⟩⟩

end RegularFrames

#print axioms ae_full_frame_misses_cubic_images
#print axioms ae_frame_slice_and_schur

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

/-- The linear readout and the affine offset in the elected record
imply immersion of its actual parametrization. -/
theorem signed_projective_sheet_immersed {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) (analytic : AnalyticOnNhd ℝ Q.φ Q.U) :
    ∀ y∈Q.U,Injective (fderiv ℝ Q.φ y) := by
  intro y hy
  have hψ := (analytic y hy).differentiableAt.hasFDerivAt
  have idEq : (fun z => Q.read (Q.φ z)+Q.offset)=ᶠ[𝓝 y] id := by
    filter_upwards [Q.openU.mem_nhds hy] with z hz
    exact Q.read_eq z hz
  have readDiff := (Q.read.hasFDerivAt.comp y hψ).add_const Q.offset
  have readId : HasFDerivAt id (Q.read.comp (fderiv ℝ Q.φ y)) y :=
    readDiff.congr_of_eventuallyEq idEq.symm
  have chain := readId.unique (hasFDerivAt_id y)
  intro a b he
  have z := congrArg Q.read he
  change (Q.read.comp (fderiv ℝ Q.φ y)) a=(Q.read.comp (fderiv ℝ Q.φ y)) b at z
  rwa [chain] at z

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
#print axioms signed_material_group_fees
#print axioms signed_projective_sheet_immersed
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Node

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def originalMaterialPivot (i : Fin (finrank ℝ X)) : CubicWitnessPivot X ℝ :=
  { read := (Module.finBasis ℝ X).coord i
    center := Module.finBasis ℝ X i
    normalized := by simp }

theorem originalMaterialPivot_nonzero (x : X) (hx : x≠0) :
    ∃ i : Fin (finrank ℝ X),(originalMaterialPivot i).read x≠0 := by
  by_contra! h
  apply hx
  apply (Module.finBasis ℝ X).equivFun.injective
  funext i
  have zero : (Module.finBasis ℝ X).coord i x=0 := h i
  simpa using zero

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance nodeFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

theorem original_right_at_scale (x : X) (t : ℝ) (ht : t≠0) :
    rightAt W C (t • x)=rightAt W C x := by
  rw [←originalDirectionOperator_ker W C,←originalDirectionOperator_ker W C,map_smul]
  ext y
  change t • originalDirectionOperator W C x y=0 ↔ originalDirectionOperator W C x y=0
  simp [ht]

def highRegisteredSchurFailure (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (r : ℕ) : Set X :=
  {x | pivot.read x=1 ∧ r≤finrank ℝ (rightAt W C x) ∧ ¬Surjective (intrinsicTerminalSchur W P C x)}

/-- The zero-dimensional patch test gives literal avoidance of every
nonzero point of the exceptional image on the small test frame. -/
theorem ae_frame_avoids_high_images {t a : ℕ} (A : Set X) (charts : differentiableImageCover A a)
    (bill : a+t≤finrank ℝ X) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin t → ℝ) →L[ℝ] X)),∀ x∈(linearFrameCoordinates (Fin t → ℝ) X θ).range,
      x≠0 → x∉A := by
  have h := ae_full_frame_misses_cubic_images (k := t) (h := 0) A charts (by simpa using bill)
  filter_upwards [h] with θ avoid
  intro x inside ne
  have injective : Injective (fderiv ℝ (fun _ : RealChartSpace 0 => x) 0) :=
    fun y z _ => Subsingleton.elim y z
  obtain ⟨_,_,out⟩ := avoid univ (fun _ => x) 0 isOpen_univ (mem_univ _) contDiffAt_const injective
    (fun _ _ => ⟨ne,inside⟩)
  exact out

/-- A definite frame is selected in the same coordinate measure as the
cubic fiber and transverse Schur tests. Inside it, the small test frame
removes precisely the exceptional normalized high directions. -/
theorem original_high_node_on_common_frame {n k t a : ℕ}
    (hn : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (dimE : finrank ℝ E=n-1)
    (hC : Surjective C) (n96 : 96≤n) (sized : pencilTestDim 96 n+1≤t) (room : t≤k)
    (P : Submodule ℝ X) (τ : C.ker) (sign : ℝ)
    (definite : k≤signedInertiaIndex (kernelForm W C τ).toQuadraticMap sign)
    (charts : ∀ i : Fin (finrank ℝ X),
      differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot i) 96) a)
    (cost : a+t≤finrank ℝ X)
    (extra : ((Fin k → ℝ) →L[ℝ] X) → Prop)
    (elected : ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),
      extra (linearFrameCoordinates (Fin k → ℝ) X θ)) :
    ∃ (T : (Fin k → ℝ) →L[ℝ] X) (S : Submodule ℝ X) (i : Fin (finrank ℝ X)) (u : X),
      extra T ∧ Injective T ∧ finrank ℝ T.range=k ∧ S≤T.range ∧ finrank ℝ S=t ∧
      u∈S ∧ (originalMaterialPivot i).read u=1 ∧ 0<sign*kernelForm W C τ u u ∧
      96≤finrank ℝ (rightAt W C u) ∧ Surjective (intrinsicTerminalSchur W P C u) := by
  let Q := (kernelForm W C τ).toQuadraticMap
  let V := Fin k → ℝ
  let V₀ := Fin t → ℝ
  have dims : finrank ℝ V₀≤finrank ℝ V := by simpa [V₀,V] using room
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp dims
  let inc : V₀ →L[ℝ] V := f.toContinuousLinearMap
  let bad (i : Fin (finrank ℝ X)) := highRegisteredSchurFailure W C P (originalMaterialPivot i) 96
  let small (L : V₀ →L[ℝ] X) := ∀ i x,x∈L.range → x≠0 → x∉bad i
  have smallAE : ∀ᵐ θ : RealChartSpace (finrank ℝ (V₀ →L[ℝ] X)),small (linearFrameCoordinates V₀ X θ) :=
    ae_all_iff.mpr (fun i => ae_frame_avoids_high_images (bad i) (charts i) cost)
  have nested := ae_nested_frame_restriction (X := X) (t := t) (k := k) inc hf small smallAE
  obtain ⟨«D»,dimD,signedD⟩ := exists_definite_testPlane_of_index Q sign definite
  have sameD : finrank ℝ «D»=finrank ℝ V := by simpa [V] using dimD
  obtain ⟨O,openO,nonempty,guard⟩ := exists_open_frames_from_definite_plane (Y := V) Q sign
    ∅ isClosed_empty (by simp) «D» sameD signedD (fun _ _ _ => notMem_empty _)
  let read := linearFrameCoordinates V X
  have pos := (openO.preimage read.continuous).measure_pos volume (nonempty.preimage read.surjective)
  obtain ⟨θ,inO,hT,hS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae (elected.and nested))
  let T := read θ
  let L := T.comp inc
  let S := L.range
  obtain ⟨hTinj,hTdim,strict,_⟩ := guard T inO
  have zinj : Injective L := hTinj.comp hf
  have hs : finrank ℝ S=t := (LinearEquiv.ofInjective L.toLinearMap zinj).symm.finrank_eq.trans (by simp [V₀])
  have sub : S≤T.range := by rintro _ ⟨v,rfl⟩; exact ⟨inc v,rfl⟩
  obtain ⟨x,ne,rank,_⟩ := P02.heldStressPencil_corank96 W C hn dimW dimE hC n96 S (by omega)
  have nonzero : (x:X)≠0 := fun h => ne (Subtype.ext h)
  obtain ⟨j,live⟩ := originalMaterialPivot_nonzero (x:X) nonzero
  let pivot : CubicWitnessPivot X ℝ := originalMaterialPivot j
  let u := pivot.normalize (x:X)
  have hu : pivot.read u=1 := pivot.normalize_read _ live
  have une : u≠0 := pivot.normalize_ne_zero _ live
  have us : u∈S := S.smul_mem _ x.property
  have good : u∉bad j := hS j u us une
  have scaled : finrank ℝ (rightAt W C u)=finrank ℝ (rightAt W C (x:X)) :=
    congrArg (fun J : Submodule ℝ X => finrank ℝ J) (original_right_at_scale W C (x:X) _ (inv_ne_zero live))
  have high : 96≤finrank ℝ (rightAt W C u) := le_trans rank (le_of_eq scaled.symm)
  exact ⟨T,S,j,u,hT,hTinj,hTdim.trans (by simp [V]),sub,hs,us,hu,strict _ (sub us) une,high,
    Classical.byContradiction (fun h => good ⟨hu,high,h⟩)⟩

end Node

section GroupAssembly

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance assemblyFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

private theorem charts_at_sheet_dimension {τ : C.ker} {sign : ℝ} {S : Set X} {r h : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) (hd : Q.d=h) (an : AnalyticOnNhd ℝ Q.φ Q.U)
    (regular : Set X) (mem : ∀ y∈Q.U,Q.φ y∈regular) (β : J → X) (mask : J → ℝ)
    (charts : ∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),IsOpen U → AnalyticOnNhd ℝ φ U →
      (∀ y∈U,Injective (fderiv ℝ φ y)) → (∀ y∈U,φ y∈regular) →
        ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I)) :
    ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask Q.φ Q.U I) := by
  subst h
  exact charts Q.U Q.φ Q.openU an (signed_projective_sheet_immersed W C Q an) mem

/-- A single high-node election supplies the normalized analytic sheet,
both genuine Schur submersions at every parameter, and the covering
charts for all cubic failures on this sheet. -/
theorem original_signed_sheet_of_two_incidence_covers {n a : ℕ}
    (topology : signedHighNodeThreshold96≤n)
    (hn : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (dimE : finrank ℝ E=n-1)
    (square : finrank ℝ C.ker=n) (hC : Surjective C) (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ)
    (τ : C.ker) (sign : ℝ) (definite : n/9≤signedInertiaIndex (kernelForm W C τ).toQuadraticMap sign)
    (high : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (highRegisteredSchurFailure W C P (originalMaterialPivot i) 96) a)
    (cost : a+(pencilTestDim 96 n+1)≤n)
    (cubic : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (regularCubicFailures W C P (originalMaterialPivot i) 96 β mask) (n-1-96*96)) :
    ∃ («D» : Submodule ℝ X) (i : Fin (finrank ℝ X)),finrank ℝ «D»=n/9 ∧
    ∃ Q : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{x | (originalMaterialPivot i).read x=1}) 96,
      Q.d=n/9-1-96*96 ∧ AnalyticOnNhd ℝ Q.φ Q.U ∧
      (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W («D»⊓(originalMaterialPivot i).read.ker) C (Q.φ y))) ∧
      (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W P C (Q.φ y))) ∧
      ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask Q.φ Q.U I) := by
  let k := n/9
  let h := k-1-96*96
  let piv := fun i : Fin (finrank ℝ X) => originalMaterialPivot (X := X) i
  let ready (T : (Fin k → ℝ) →L[ℝ] X) := (∀ x∈T.range,x≠0 → Surjective (intrinsicTerminalSchur W P C x) →
      Surjective (intrinsicTerminalSchur W T.range C x)) ∧
    ∀ i (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),IsOpen U → AnalyticOnNhd ℝ φ U →
      (∀ y∈U,Injective (fderiv ℝ φ y)) → (∀ y∈U,φ y∈regularCubicDirections W C P (piv i) 96) →
      (∀ y∈U,φ y∈T.range) → ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I)
  have aeReady : ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),ready (linearFrameCoordinates (Fin k → ℝ) X θ) :=
    ae_frame_slice_and_schur (k := k) (h := h) (d := n-1-96*96) (r := 96)
      W C P (square.trans hn.symm) piv β mask (by dsimp only [h,k]; omega) cubic
  obtain ⟨n96,room⟩ := signedHighNodeThreshold96_spec topology
  obtain ⟨T,S,j,u,both,_,dk,inD,_,us,normed,positive,rank,onP⟩ :=
    original_high_node_on_common_frame (k := k) (t := pencilTestDim 96 n+1)
      W C hn dimW dimE hC n96 le_rfl room P τ sign definite high
      (le_trans cost (le_of_eq hn.symm)) ready aeReady
  have une : u≠0 := fun eq => by rw [eq,map_zero] at normed; exact zero_ne_one normed
  have full := both.1 u (inD us) une onP
  obtain ⟨Q,dim,an,projective,registered⟩ := original_plane_signed_projective_sheet W C (square.trans hn.symm)
    T.range P (piv j) u (inD us) normed τ sign positive rank rfl full onP univ isOpen_univ (mem_univ _)
  have qd : Q.d=h := by
    have dimPlane : Q.d+1+96*96=k := dim.trans dk
    change Q.d=k-1-96*96
    omega
  let good := regularCubicDirections W C P (piv j) 96∩(T.range:Set X)
  have sheetMem (y) (hy : y∈Q.U) : Q.φ y∈good :=
    ⟨⟨(Q.onSheet y hy).2,Q.rightDimension y hy,registered y hy⟩,(Q.onSheet y hy).1.2⟩
  obtain ⟨I,c,⟨A⟩⟩ := charts_at_sheet_dimension W C Q qd an good sheetMem β mask
    (fun U φ openU analytic immersed localMem => both.2 j U φ openU analytic immersed
      (fun y hy => (localMem y hy).1) (fun y hy => (localMem y hy).2))
  exact ⟨T.range,j,dk,Q,qd,an,projective,registered,I,c,⟨A⟩⟩
end GroupAssembly
#print axioms original_right_at_scale
#print axioms ae_frame_avoids_high_images
#print axioms original_high_node_on_common_frame
#print axioms original_signed_sheet_of_two_incidence_covers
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
