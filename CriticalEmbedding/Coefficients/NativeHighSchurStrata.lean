import CriticalEmbedding.Coefficients.NativeMaterialDirectionRanks
import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates
import CriticalEmbedding.SignedPencils.P03.FourPointFiberRecovery
import CriticalEmbedding.SignedPencils.P03.AnalyticCubicFailureCharts
import CriticalEmbedding.SignedPencils.P03.WeakRadicalStratification
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

/-! Isolated verification of the operator and Schur chart proofs before the physical atlas is available. -/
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

section Slices

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def differentiableImageCover (S : Set X) (d : ℕ) : Prop :=
  ∃ (I : Type u) (_ : Countable I) (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (f : ∀ i,RealChartSpace (m i) → X),(∀ i,m i<d) ∧
    (∀ i,DifferentiableOn ℝ (f i) (O i)) ∧ ∀ x∈S,∃ i,x∈f i '' O i
end Slices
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
variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance nodeFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
def highRegisteredSchurFailure (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (r : ℕ) : Set X :=
  {x | pivot.read x=1 ∧ r≤finrank ℝ (rightAt W C x) ∧ ¬Surjective (intrinsicTerminalSchur W P C x)}
end Node
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! # Real analytic strata of the original registered Schur failure

Changing either basis of a rectangular matrix adds a tangent vector of the
form LA + AR. Together these vectors exhaust the kernel of its Schur normal.
Adding the permitted angular variations therefore tests the original Schur
surjectivity in fixed vector spaces, including at a jump of the nullity.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Orbit

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

private theorem normal_zero_on_kernel (A H : X →L[ℝ] Y) :
    rankQNormalBlock A H=0 ↔ ∀ x∈A.ker,H x∈A.range := by
  have read (x : A.ker) : rankQNormalBlock A H x=0 ↔ H x∈A.range := by
    change A.rangeᗮ.orthogonalProjectionOnto (H x)=0 ↔ _
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    simp
  constructor
  · intro eq x hx
    exact (read ⟨x,hx⟩).mp (DFunLike.congr_fun eq ⟨x,hx⟩)
  · intro h
    exact ContinuousLinearMap.ext (fun x => (read x).mpr (h x x.property))

/-- Both infinitesimal changes of frame together realize every tangent
operator, even at a matrix whose range or kernel is zero. -/
theorem original_normal_zero_iff_frame_variation (A H : X →L[ℝ] Y) :
    rankQNormalBlock A H=0 ↔
      ∃ (L : Y →L[ℝ] Y) (R : X →L[ℝ] X),H=L.comp A+A.comp R := by
  rw [normal_zero_on_kernel]
  constructor
  · intro tangent
    let a := A.toLinearMap.rangeRestrict
    have onto : Surjective a := by
      rintro ⟨z,x,hx⟩
      exact ⟨x,Subtype.ext hx⟩
    obtain ⟨s,rs⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    let G := s.comp A.range.orthogonalProjectionOnto.toLinearMap
    have inverse (y : Y) (hy : y∈A.range) : A (G y)=y := by
      let v : A.range := ⟨y,hy⟩
      have h : a (s v)=v := LinearMap.congr_fun rs v
      change A (s (A.range.orthogonalProjectionOnto y))=y
      rw [show A.range.orthogonalProjectionOnto y=v from A.range.orthogonalProjectionOnto_mem_subspace_eq_self v]
      exact congrArg Subtype.val h
    let R := G.comp H.toLinearMap
    let F := H.toLinearMap-A.toLinearMap.comp R
    have kills (x : X) (hx : x∈A.ker) : F x=0 :=
      sub_eq_zero.mpr (inverse (H x) (tangent x hx)).symm
    have hf (x : X) : F x=F (G (A x)) := by
      apply sub_eq_zero.mp
      rw [←map_sub]
      apply kills
      change A (x-G (A x))=0
      rw [map_sub,inverse (A x) ⟨x,rfl⟩,sub_self]
    refine ⟨(F.comp G).toContinuousLinearMap,R.toContinuousLinearMap,?_⟩
    ext x
    change H x=F (G (A x))+A (R x)
    rw [←hf]
    exact (sub_add_cancel (H x) (A (R x))).symm
  · rintro ⟨L,R,rfl⟩ x hx
    change L (A x)+A (R x)∈A.range
    rw [show A x=0 from hx,map_zero,zero_add]
    exact ⟨R x,rfl⟩

private theorem original_normal_surjective (A : X →L[ℝ] Y) : Surjective (rankQNormalBlock A) := by
  obtain ⟨p,left⟩ := A.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.ker.subtype_injective)
  intro T
  refine ⟨A.rangeᗮ.subtypeL.comp (T.comp p.toContinuousLinearMap),?_⟩
  apply ContinuousLinearMap.ext
  intro k
  have eq : p k.val=k := LinearMap.congr_fun left k
  change A.rangeᗮ.orthogonalProjectionOnto ((T (p k.val) : A.rangeᗮ) : Y)=T k
  rw [eq,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

abbrev OriginalOrbitParameters (Z X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Z × ((Y →L[ℝ] Y) × (X →L[ℝ] X))

/-- Matrix of the tangent to the two frame actions, in fixed spaces. -/
def originalFrameOrbit : (X →L[ℝ] Y) →L[ℝ] (OriginalOrbitParameters Z X Y →L[ℝ] (X →L[ℝ] Y)) :=
  let back := ContinuousLinearMap.snd ℝ Z ((Y →L[ℝ] Y) × (X →L[ℝ] X))
  let left := (ContinuousLinearMap.fst ℝ (Y →L[ℝ] Y) (X →L[ℝ] X)).comp back
  let right := (ContinuousLinearMap.snd ℝ (Y →L[ℝ] Y) (X →L[ℝ] X)).comp back
  ((ContinuousLinearMap.compL ℝ X Y Y).comp left).flip +
    ((ContinuousLinearMap.compL ℝ X X Y).flip.comp right).flip

def originalRegisteredPresentation (V : Z →L[ℝ] (X →L[ℝ] Y)) (A : X →L[ℝ] Y) :
    OriginalOrbitParameters Z X Y →L[ℝ] (X →L[ℝ] Y) :=
  V.comp (ContinuousLinearMap.fst ℝ Z _) + originalFrameOrbit A

theorem originalRegisteredPresentation_apply (V : Z →L[ℝ] (X →L[ℝ] Y)) (A : X →L[ℝ] Y)
    (v : Z) (L : Y →L[ℝ] Y) (R : X →L[ℝ] X) :
    originalRegisteredPresentation V A (v,L,R)=V v+(L.comp A+A.comp R) := rfl

theorem originalRegisteredPresentation_onto (V : Z →L[ℝ] (X →L[ℝ] Y)) (A : X →L[ℝ] Y) :
    Surjective (originalRegisteredPresentation V A) ↔ Surjective ((rankQNormalBlock A).comp V) := by
  constructor
  · intro all target
    obtain ⟨H,rfl⟩ := original_normal_surjective A target
    obtain ⟨⟨v,L,R⟩,eq⟩ := all H
    have hz := (original_normal_zero_iff_frame_variation A (L.comp A+A.comp R)).mpr ⟨L,R,rfl⟩
    refine ⟨v,?_⟩
    rw [←eq,originalRegisteredPresentation_apply,map_add,hz,add_zero]
    rfl
  · intro all H
    obtain ⟨v,hv⟩ := all (rankQNormalBlock A H)
    have zero : rankQNormalBlock A (H-V v)=0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hv.symm
    obtain ⟨L,R,eq⟩ := (original_normal_zero_iff_frame_variation A _).mp zero
    exact ⟨(v,L,R),by rw [originalRegisteredPresentation_apply,←eq]; abel⟩

end Orbit

section PairedStrata

variable {X Y V T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

private theorem zero_iff_equal_nullity (A B : X →L[ℝ] Y) (h : (rankQBlockA A B).IsInvertible) :
    rankQSchur A B=0 ↔ finrank ℝ B.ker=finrank ℝ A.ker := by
  constructor
  · intro zero
    have dim := (rankQSchurKernelEquiv A B h).finrank_eq
    have hk0 : (0 : A.ker →L[ℝ] A.rangeᗮ).ker = ⊤ := by
      ext v
      exact iff_of_true rfl trivial
    rw [zero,hk0,finrank_top] at dim
    exact dim.symm
  · exact schur_zero_of_same_kernel_finrank A B h

private theorem paired_nullity_branches {N : ℕ} (j : Fin N)
    (A : RealChartSpace N → X →L[ℝ] Y) (H : RealChartSpace N → V →L[ℝ] T)
    (a : ContDiff ℝ ω A) (h : ContDiff ℝ ω H) (k l : ℕ) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch N),
      {z | z j=1 ∧ finrank ℝ (A z).ker=k ∧ finrank ℝ (H z).ker=l}=⋃ i,(b i).image := by
  let S := {z : RealChartSpace N | z j=1 ∧ finrank ℝ (A z).ker=k ∧ finrank ℝ (H z).ker=l}
  let U (s : S) := {z | (rankQBlockA (A s.val) (A z)).IsInvertible ∧ (rankQBlockA (H s.val) (H z)).IsInvertible}
  have op (s : S) : IsOpen (U s) := (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff (A s.val)).continuous.comp a.continuous)).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff (H s.val)).continuous.comp h.continuous))
  have here (s : S) : s.val∈U s := by
    change (rankQBlockA (A s.val) (A s.val)).IsInvertible ∧ (rankQBlockA (H s.val) (H s.val)).IsInvertible
    rw [rankQBlockA_self,rankQBlockA_self]
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩
  obtain ⟨J,cJ,cover⟩ := TopologicalSpace.isOpen_iUnion_countable U op
  letI : Countable J := cJ.to_subtype
  let equations (s : S) (z : RealChartSpace N) := (z j-1,rankQSchur (A s.val) (A z),rankQSchur (H s.val) (H z))
  have ana (s : S) : AnalyticOnNhd ℝ (equations s) (U s) := by
    intro z hz
    have first := (analyticAt_rankQSchur (A s.val) (A z) hz.1).comp (show AnalyticAt ℝ A z from a.contDiffAt.analyticAt)
    have second := (analyticAt_rankQSchur (H s.val) (H z) hz.2).comp (show AnalyticAt ℝ H z from h.contDiffAt.analyticAt)
    exact (((ContinuousLinearMap.proj j : RealChartSpace N →L[ℝ] ℝ).analyticAt z).sub analyticAt_const).prod
      (first.prod second)
  have eq_zero (s : S) (z) (hz : z∈U s) : equations s z=0 ↔ z∈S := by
    constructor
    · intro zero
      exact ⟨sub_eq_zero.mp (congrArg Prod.fst zero),
        ((zero_iff_equal_nullity _ _ hz.1).mp (congrArg (fun p => p.2.1) zero)).trans s.property.2.1,
        ((zero_iff_equal_nullity _ _ hz.2).mp (congrArg (fun p => p.2.2) zero)).trans s.property.2.2⟩
    · intro mem
      exact Prod.ext (sub_eq_zero.mpr mem.1) (Prod.ext
        ((zero_iff_equal_nullity _ _ hz.1).mpr (mem.2.1.trans s.property.2.1.symm))
        ((zero_iff_equal_nullity _ _ hz.2).mpr (mem.2.2.trans s.property.2.2.symm)))
  choose K ck b eq using fun j : J => analytic_vector_zero_branches (U j.val) (op j.val) (equations j.val) (ana j.val)
  letI (j : J) : Countable (K j) := ck j
  refine ⟨(j : J) × K j,inferInstance,(fun i => b i.1 i.2),?_⟩
  ext z
  constructor
  · intro hz
    have inAll : z∈⋃ i∈J,U i := by
      rw [cover]
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,here ⟨z,hz⟩⟩
    obtain ⟨s,hs⟩ := mem_iUnion.mp inAll
    obtain ⟨hj,hu⟩ := mem_iUnion.mp hs
    let i : J := ⟨s,hj⟩
    have zeros : z∈U s ∩ (equations s) ⁻¹' {0} := ⟨hu,(eq_zero s z hu).mpr hz⟩
    obtain ⟨t,ht⟩ := mem_iUnion.mp ((eq i) ▸ zeros)
    exact mem_iUnion.mpr ⟨⟨i,t⟩,ht⟩
  · intro hz
    obtain ⟨⟨i,t⟩,ht⟩ := mem_iUnion.mp hz
    have zeros : z∈U i.val ∩ (equations i.val) ⁻¹' {0} := (eq i).symm ▸ (mem_iUnion.mpr ⟨t,ht⟩)
    exact (eq_zero i.val z zeros.1).mp zeros.2

end PairedStrata

section Original

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance originalStrataFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

private theorem failure_by_nullity {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (L : A →L[ℝ] B) : ¬Surjective L ↔ finrank ℝ A<finrank ℝ B+finrank ℝ L.ker := by
  have d := L.toLinearMap.finrank_range_add_finrank_ker
  have small := L.range.finrank_le
  constructor
  · intro fail
    by_contra! bound
    have eq : finrank ℝ L.range=finrank ℝ B := by omega
    exact fail (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq))
  · intro h epi
    rw [LinearMap.range_eq_top.mpr epi,finrank_top] at d
    omega

private theorem linearImageAnalytic {Src Mid Dest : Type*}
    [NormedAddCommGroup Src] [NormedSpace ℝ Src]
    [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [NormedAddCommGroup Dest] [NormedSpace ℝ Dest]
    (T : Mid →L[ℝ] Dest) (f : Src → Mid) (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω (fun x => T (f x)) :=
  T.contDiff.comp hf

private theorem ontoAfterEquiv {A B Out : Type*} (f : A → B) (e : B → Out) (he : Bijective e) :
    Surjective (fun a => e (f a)) ↔ Surjective f := by
  constructor
  · intro h b
    obtain ⟨a,ha⟩ := h (e b)
    exact ⟨a,he.1 ha⟩
  · exact fun h => he.2.comp h

private theorem pricedNullityUnion {N : ℕ} (j : Fin N) (k l : RealChartSpace N → ℕ)
    (r d c : ℕ) (U : Set (RealChartSpace N))
    (mem : ∀ x, x ∈ U ↔ x j = 1 ∧ r ≤ k x ∧ d < c + l x)
    (charts : ∀ m n : ℕ, ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch N),
      {x | x j=1 ∧ k x=m ∧ l x=n}=⋃ i,(b i).image) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch N), U=⋃ i,(b i).image := by
  let S := {p : ℕ × ℕ // r ≤ p.1 ∧ d < c + p.2}
  choose J cJ b images using fun s : S => charts s.val.1 s.val.2
  letI (s : S) : Countable (J s) := cJ s
  refine ⟨(s : S) × J s,inferInstance,fun i => b i.1 i.2,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hx',high,fee⟩ := (mem x).mp hx
    let s : S := ⟨(k x,l x),high,fee⟩
    have h : x ∈ ⋃ i,(b s i).image := by
      rw [← images s]
      exact ⟨hx',rfl,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨s,i⟩,hi⟩
  · intro hx
    obtain ⟨⟨s,i⟩,hi⟩ := mem_iUnion.mp hx
    have h : x ∈ ⋃ i,(b s i).image := mem_iUnion.mpr ⟨i,hi⟩
    rw [← images s] at h
    obtain ⟨one,hk,hl⟩ := h
    exact (mem x).mpr ⟨one,s.property.1.trans hk.ge,
      lt_of_lt_of_eq s.property.2 (congrArg (fun a => c+a) hl.symm)⟩

/-- All and only the actual high directions where the registered reading
fails, covered by countably many immersed analytic branches. No upper
bound on the branch dimensions is required at this stage. -/
theorem original_high_schur_analytic_branches (square : finrank ℝ C.ker=finrank ℝ X)
    (P : Submodule ℝ X) (j : Fin (finrank ℝ X)) (r : ℕ) :
    let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch (finrank ℝ X)),
      e.symm ⁻¹' highRegisteredSchurFailure W C P (originalMaterialPivot j) r=⋃ i,(b i).image := by
  intro e
  let Y := CubicKernelCoordinates (Module.Dual ℝ C.ker)
  let Hom := X →L[ℝ] Y
  let Z := OriginalOrbitParameters P X Y
  let op := originalDirectionOperator W C
  let ang := op.comp P.subtypeL
  let enc := (cubicKernelCoordinatesEquiv Hom).toContinuousLinearEquiv
  let A (x : RealChartSpace (finrank ℝ X)) := op (e.symm x)
  let L (x : RealChartSpace (finrank ℝ X)) := originalRegisteredPresentation ang (A x)
  let H (x : RealChartSpace (finrank ℝ X)) := enc.toContinuousLinearMap.comp (L x)
  have a : ContDiff ℝ ω A := op.contDiff.comp e.symm.contDiff
  have orbitSm : ContDiff ℝ ω (fun x => originalFrameOrbit (Z := P) (X := X) (Y := Y) (A x)) :=
    linearImageAnalytic (Src := RealChartSpace (finrank ℝ X)) (Mid := Hom) (Dest := Z →L[ℝ] Hom)
      (originalFrameOrbit (Z := P) (X := X) (Y := Y)) A a
  have hl : ContDiff ℝ ω L := contDiff_const.add orbitSm
  have h : ContDiff ℝ ω H := contDiff_const.clm_comp hl
  have normed (x : RealChartSpace (finrank ℝ X)) : (originalMaterialPivot j).read (e.symm x)=x j :=
    congrFun (e.apply_symm_apply x) j
  have same (x : RealChartSpace (finrank ℝ X)) :
      Surjective (H x) ↔ Surjective (intrinsicTerminalSchur W P C (e.symm x)) := by
    have cancel : Surjective (H x) ↔ Surjective (L x) :=
      ontoAfterEquiv (A := Z) (B := Hom) (Out := CubicKernelCoordinates Hom) (L x) enc enc.bijective
    exact cancel.trans ((originalRegisteredPresentation_onto ang (A x)).trans
      (original_schur_normal_onto_iff W C square P (e.symm x)))
  refine pricedNullityUnion j (fun x => finrank ℝ (A x).ker) (fun x => finrank ℝ (H x).ker)
    r (finrank ℝ Z) (finrank ℝ (CubicKernelCoordinates Hom))
    (e.symm ⁻¹' highRegisteredSchurFailure W C P (originalMaterialPivot j) r) ?_
    (paired_nullity_branches j A H a h)
  intro x
  have kd : finrank ℝ (A x).ker = finrank ℝ (rightAt W C (e.symm x)) :=
    congrArg (fun R : Submodule ℝ X => finrank ℝ R) (originalDirectionOperator_ker W C (e.symm x))
  have bill := failure_by_nullity (H x)
  constructor
  · rintro ⟨hx,high,bad⟩
    exact ⟨(normed x).symm.trans hx,high.trans kd.ge,bill.mp (fun ep => bad ((same x).mp ep))⟩
  · rintro ⟨hx,high,fee⟩
    exact ⟨(normed x).trans hx,high.trans kd.le,fun sur => bill.mpr fee ((same x).mpr sur)⟩

/-- A forbidden immersed patch of a given dimension cuts out every
analytic branch of that dimension or larger. A larger branch is sliced
through a point of its actual open domain. -/
private theorem high_branch_fee {N a : ℕ} (e : RealChartSpace N ≃L[ℝ] X)
    (S : Set X) (b : RealAnalyticBranch N) (live : b.domain.Nonempty)
    (within : ∀ z∈b.domain,e (b.map z)∈S)
    (escape : ∀ (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X) (z : RealChartSpace a), z∈V →
      IsOpen V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) → ∃ t∈V,φ t∉S) : b.dim<a := by
  by_contra! h
  obtain ⟨x,hx⟩ := live
  have dim : finrank ℝ (RealChartSpace a)≤finrank ℝ (RealChartSpace b.dim) := by
    simpa [RealChartSpace] using h
  obtain ⟨i,inj⟩ := finrank_le_iff_exists_linearMap.mp dim
  let inc := i.toContinuousLinearMap
  let t (y : RealChartSpace a) := x+inc y
  let V := t ⁻¹' b.domain
  have openV : IsOpen V := b.isOpen_domain.preimage (continuous_const.add inc.continuous)
  have inside : (0 : RealChartSpace a)∈V := by simpa only [V,t,mem_preimage,map_zero,add_zero] using hx
  have dt : HasFDerivAt t inc 0 := inc.hasFDerivAt.const_add x
  have smooth : ContDiffAt ℝ ∞ b.map (t 0) := (b.analytic _ (show t 0∈b.domain from inside)).contDiffAt (n := ∞)
  have db := (smooth.differentiableAt (by simp)).hasFDerivAt
  let φ := e ∘ b.map ∘ t
  have deriv : fderiv ℝ φ 0=e.toContinuousLinearMap.comp ((fderiv ℝ b.map (t 0)).comp inc) :=
    (e.toContinuousLinearMap.hasFDerivAt.comp 0 (db.comp 0 dt)).fderiv
  have smφ : ContDiffAt ℝ ∞ φ 0 := e.contDiff.contDiffAt.comp 0
    (smooth.comp 0 (contDiffAt_const.add inc.contDiff.contDiffAt))
  have mono : Injective (fderiv ℝ φ 0) := by
    rw [deriv]
    exact e.injective.comp ((b.immersive _ inside).comp inj)
  obtain ⟨y,hy,miss⟩ := escape V φ 0 inside openV smφ mono
  exact miss (within (t y) hy)

/-- It is enough to exclude an immersed all-bad patch of dimension a
on each elected material fiber. The output has the form consumed by
the small signed test plane, with the same normalized coordinate. -/
theorem original_high_schur_cover_of_patch_escape (square : finrank ℝ C.ker=finrank ℝ X)
    (P : Submodule ℝ X) (j : Fin (finrank ℝ X)) (r a : ℕ)
    (escape : ∀ (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X) (z : RealChartSpace a), z∈V →
      IsOpen V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ t∈V,φ t∉highRegisteredSchurFailure W C P (originalMaterialPivot j) r) :
    differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot j) r) a := by
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let S := highRegisteredSchurFailure W C P (originalMaterialPivot j) r
  obtain ⟨I,cI,b,eq⟩ := original_high_schur_analytic_branches W C square P j r
  letI : Countable I := cI
  let J := ULift.{u} {i : I // (b i).domain.Nonempty}
  have inS (i : I) (w) (hw : w∈(b i).domain) : e.symm ((b i).map w)∈S := by
    change (b i).map w∈e.symm ⁻¹' S
    rw [eq]
    exact mem_iUnion.mpr ⟨i,w,hw,rfl⟩
  refine ⟨J,inferInstance,fun j => (b j.down.val).dim,fun j => (b j.down.val).domain,
    fun j => e.symm ∘ (b j.down.val).map,
    fun j => high_branch_fee e.symm S (b j.down.val) j.down.property (inS _) escape,?_,?_⟩
  · intro j
    apply e.symm.differentiable.comp_differentiableOn
    exact fun y hy => ((b j.down.val).analytic y hy).differentiableAt.differentiableWithinAt
  · intro x hx
    have z : e x∈e.symm ⁻¹' S := by simpa only [Set.mem_preimage,e.symm_apply_apply] using hx
    obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp (eq ▸ z)
    refine ⟨ULift.up ⟨i,w,hw⟩,w,hw,?_⟩
    exact (congrArg e.symm he).trans (e.symm_apply_apply x)

end Original

#print axioms original_normal_zero_iff_frame_variation
#print axioms OriginalOrbitParameters
#print axioms originalFrameOrbit
#print axioms originalRegisteredPresentation
#print axioms originalRegisteredPresentation_apply
#print axioms originalRegisteredPresentation_onto
#print axioms original_high_schur_analytic_branches
#print axioms original_high_schur_cover_of_patch_escape

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
