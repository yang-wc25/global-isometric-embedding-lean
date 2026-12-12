import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates
import CriticalEmbedding.SignedPencils.P03.FourPointFiberRecovery
import CriticalEmbedding.SignedPencils.P03.AnalyticCubicFailureCharts
import CriticalEmbedding.SignedPencils.P03.WeakRadicalStratification
import CriticalEmbedding.SignedPencils.P03.DirectionReadingStrata
import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection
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

private theorem operatorDualDim (A B : Type*) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] :
    finrank ℝ B * finrank ℝ A = finrank ℝ (A →ₗ[ℝ] Module.Dual ℝ B) := by
  have hom (T : Type*) [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T] :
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

private theorem ontoAfterEquiv {A B D : Type*} (f : A → B) (e : B → D) (he : Bijective e) :
    Surjective (fun a => e (f a)) ↔ Surjective f := by
  constructor
  · intro h b
    obtain ⟨a,ha⟩ := h (e b)
    exact ⟨a,he.1 ha⟩
  · exact fun h => he.2.comp h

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
  have hl : ContDiff ℝ ω L := contDiff_const.add ((originalFrameOrbit (Z := P)).contDiff.comp a)
  have h : ContDiff ℝ ω H := contDiff_const.clm_comp hl
  have normed (x : RealChartSpace (finrank ℝ X)) : (originalMaterialPivot j).read (e.symm x)=x j :=
    congrFun (e.apply_symm_apply x) j
  have same (x : RealChartSpace (finrank ℝ X)) :
      Surjective (H x) ↔ Surjective (intrinsicTerminalSchur W P C (e.symm x)) := by
    have cancel : Surjective (H x) ↔ Surjective (L x) :=
      ontoAfterEquiv (A := Z) (B := Hom) (D := CubicKernelCoordinates Hom) (L x) enc enc.bijective
    exact cancel.trans ((originalRegisteredPresentation_onto ang (A x)).trans
      (original_schur_normal_onto_iff W C square P (e.symm x)))
  let S := {kl : ℕ × ℕ // r≤kl.1 ∧ finrank ℝ Z<finrank ℝ (CubicKernelCoordinates Hom)+kl.2}
  choose J cJ b images using fun s : S => paired_nullity_branches j A H a h s.val.1 s.val.2
  letI (s : S) : Countable (J s) := cJ s
  refine ⟨(s : S) × J s,inferInstance,fun i => b i.1 i.2,?_⟩
  ext x
  constructor
  · rintro ⟨hx,high,bad⟩
    have ker := originalDirectionOperator_ker W C (e.symm x)
    have fee := (failure_by_nullity (H x)).mp (fun ep => bad ((same x).mp ep))
    let s : S := ⟨(finrank ℝ (A x).ker,finrank ℝ (H x).ker),
      (by simpa only [A,op,ker] using high),fee⟩
    have member : x∈{z | z j=1 ∧ finrank ℝ (A z).ker=s.val.1 ∧ finrank ℝ (H z).ker=s.val.2} :=
      ⟨(normed x).symm.trans hx,rfl,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((images s) ▸ member)
    exact mem_iUnion.mpr ⟨⟨s,i⟩,hi⟩
  · intro hx
    obtain ⟨⟨s,i⟩,hi⟩ := mem_iUnion.mp hx
    have member : x∈{z | z j=1 ∧ finrank ℝ (A z).ker=s.val.1 ∧ finrank ℝ (H z).ker=s.val.2} :=
      (images s).symm ▸ (mem_iUnion.mpr ⟨i,hi⟩)
    have high : r≤finrank ℝ (A x).ker := member.2.1.symm ▸ s.property.1
    have fee : finrank ℝ Z<finrank ℝ (CubicKernelCoordinates Hom)+finrank ℝ (H x).ker :=
      member.2.2.symm ▸ s.property.2
    exact ⟨(normed x).trans member.1,
      (show (A x).ker=rightAt W C (e.symm x) from originalDirectionOperator_ker W C _) ▸ high,
      fun sur => (failure_by_nullity (H x)).mpr fee ((same x).mpr sur)⟩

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
#print axioms originalRegisteredPresentation_onto
#print axioms original_high_schur_analytic_branches
#print axioms original_high_schur_cover_of_patch_escape

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end


/-! # Direction ranks on the actual moving Grassmann chart

At an individual point the full held evaluation can have a proper image.
Project onto that fixed image before taking the Schur residual. The
projection costs no extra parameter. Variations of the original graph
slope produce all normal variations of its evaluated matrix.
-/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Graph

variable {K H Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Evaluation of the original frame graph, before a change of its basis. -/
def materialGraphEvaluation (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) : K →L[ℝ] Y :=
  F.comp ((ContinuousLinearMap.id ℝ K).prod g)

def materialGraphVertical (F : (K × H) →L[ℝ] Y) : (K →L[ℝ] H) →L[ℝ] (K →L[ℝ] Y) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V => F.comp ((0 : K →L[ℝ] K).prod V)
      map_add' := fun V W => by
        ext x
        change F (0,V x+W x)=F (0,V x)+F (0,W x)
        rw [←map_add]
        simp
      map_smul' := fun c V => by
        ext x
        change F (0,c • V x)=c • F (0,V x)
        have pair : ((0 : K), c • V x) = c • ((0 : K), V x) := by
          apply Prod.ext
          · change (0 : K) = c • (0 : K)
            exact (smul_zero c).symm
          · rfl
        exact (congrArg F pair).trans (map_smul F c ((0 : K), V x)) }

private theorem materialGraphEvaluation_affine (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) :
    materialGraphEvaluation F g=materialGraphEvaluation F 0+materialGraphVertical F g := by
  ext x
  change F (x,g x)=F (x,0)+F (0,g x)
  rw [←map_add]
  simp

/-- For any target matrix, a lift through the full held evaluation
splits into a vertical graph variation and a change of the source frame.
The latter contributes zero to the actual Schur normal. -/
theorem graph_evaluation_normal_surjective (F : (K × H) →L[ℝ] Y) (sur : Surjective F) (g : K →L[ℝ] H) :
    Surjective ((rankQNormalBlock (materialGraphEvaluation F g)).comp (materialGraphVertical F)) := by
  apply (originalRegisteredPresentation_onto (materialGraphVertical F) (materialGraphEvaluation F g)).mp
  obtain ⟨s,rs⟩ := F.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  intro «D»
  let R := ((ContinuousLinearMap.fst ℝ K H).comp s.toContinuousLinearMap).comp «D»
  let V := ((ContinuousLinearMap.snd ℝ K H).comp s.toContinuousLinearMap).comp «D»-g.comp R
  refine ⟨(V,0,R),?_⟩
  rw [originalRegisteredPresentation_apply]
  ext x
  have split : (0,V x)+(R x,g (R x))=s («D» x) := by
    apply Prod.ext
    · change 0+(s («D» x)).1=(s («D» x)).1
      simp
    · change ((s («D» x)).2-g (R x))+g (R x)=(s («D» x)).2
      abel
  change F (0,V x)+(0+F (R x,g (R x)))=«D» x
  rw [zero_add,←map_add,split]
  exact LinearMap.congr_fun rs («D» x)

end Graph

section Moving

variable {p : ℕ} {K H Y Z : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "Par" => RealChartSpace p
local notation "Src" => Par × Z

variable (U : Set (RealChartSpace p × Z)) (F : Z → (K × H) →L[ℝ] Y)
    (g : (RealChartSpace p × Z) → K →L[ℝ] H)
local notation "Mrd" z:arg => materialGraphEvaluation (F (Prod.snd z)) (g z)

private theorem anchored_graph_rank_null (oU : IsOpen U)
    (sf : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1)) (r : ℕ) :
    volume (Prod.fst '' {z∈U | finrank ℝ (Mrd z).range=r ∧
      finrank ℝ Z<(finrank ℝ (F z.2).range-r)*(finrank ℝ K-r)})=0 := by
  let bad := {z∈U | finrank ℝ (Mrd z).range=r ∧
    finrank ℝ Z<(finrank ℝ (F z.2).range-r)*(finrank ℝ K-r)}
  apply avoidance_image_null_of_locally_null volume bad Prod.fst
  rintro z ⟨hz,hr,fee⟩
  -- The full image is frozen at z. Nearby graphs can have larger images.
  let T := (F z.2).range
  let π := T.orthogonalProjectionOnto
  let C (t : Src) := materialGraphEvaluation (π.comp (F t.2)) (g t)
  let B := C z
  have full : Surjective (π.comp (F z.2)) := by
    intro y
    obtain ⟨x,eq⟩ := y.property
    have hx : F z.2 x = (y : Y) := eq
    exact ⟨x,(congrArg π hx).trans (T.orthogonalProjectionOnto_mem_subspace_eq_self y)⟩
  have recover (k : K) : ((B k : T) : Y)=(Mrd z) k := by
    let t : T := ⟨(Mrd z) k,⟨(k,g z k),rfl⟩⟩
    change ((π (t:Y):T):Y)=(t:Y)
    exact congrArg Subtype.val (T.orthogonalProjectionOnto_mem_subspace_eq_self t)
  have kerB : B.ker=(Mrd z).ker := by
    ext x
    change B x=0 ↔ (Mrd z) x=0
    rw [←recover]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have kdim : finrank ℝ (Mrd z).range + finrank ℝ (Mrd z).ker = finrank ℝ K :=
    (Mrd z).toLinearMap.finrank_range_add_finrank_ker
  have bdim : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ K :=
    B.toLinearMap.finrank_range_add_finrank_ker
  rw [hr] at kdim
  have kd : finrank ℝ B.ker = finrank ℝ K - r := by rw [kerB]; omega
  have br : finrank ℝ B.range = r := by rw [kerB] at bdim; omega
  let i₁ := ContinuousLinearMap.inl ℝ K H
  let i₂ := ContinuousLinearMap.inr ℝ K H
  have graph (t : Src) : (ContinuousLinearMap.id ℝ K).prod (g t)=i₁+i₂.comp (g t) := by
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have diff : ContDiffOn ℝ ∞ C U := by
    change ContDiffOn ℝ ∞ (fun t => (π.comp (F t.2)).comp ((ContinuousLinearMap.id ℝ K).prod (g t))) U
    simp_rw [graph]
    exact (contDiffOn_const.clm_comp sf).clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp sg))
  let O := {t | (rankQBlockA B (C t)).IsInvertible}
  let N := U∩O
  have op : IsOpen N := ((rankQBlockA_contDiff B).comp_contDiffOn diff).continuousOn.isOpen_inter_preimage
    oU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hPivot : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hn : z∈N := ⟨hz,hPivot⟩
  let normal (t : Src) := rankQSchur B (C t)
  have sm : ContDiffOn ℝ ∞ normal N := by
    intro t ht
    have smoothC := diff.contDiffAt (oU.mem_nhds ht.1)
    have smoothSchur : ContDiffAt ℝ ∞ (rankQSchur B) (C t) :=
      (analyticAt_rankQSchur B (C t) ht.2).contDiffAt
    exact (smoothSchur.comp t smoothC).contDiffWithinAt
  have nzero : normal z=0 := schur_zero_of_same_kernel_finrank B B hPivot rfl
  let L : Par →L[ℝ] Src := (ContinuousLinearMap.id ℝ Par).prod 0
  let inc (u : Par) : Src := (u,z.2)
  have di : HasFDerivAt inc L z.1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have dg := ((sg.contDiffAt (oU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1 di
  let sl := fun u : Par => g (u,z.2)
  have slD : HasFDerivAt sl (fderiv ℝ sl z.1) z.1 := dg.differentiableAt.hasFDerivAt
  let V := materialGraphVertical (π.comp (F z.2))
  have dc : HasFDerivAt (fun u : Par => C (u,z.2)) (V.comp (fderiv ℝ sl z.1)) z.1 := by
    change HasFDerivAt (fun u => materialGraphEvaluation (π.comp (F z.2)) (sl u)) _ _
    have affine :
        (fun u : Par => materialGraphEvaluation (π.comp (F z.2)) (sl u)) =
        (fun u : Par => materialGraphEvaluation (π.comp (F z.2)) 0 + V (sl u)) :=
      funext fun u => materialGraphEvaluation_affine (π.comp (F z.2)) (sl u)
    rw [affine]
    have dVertical := V.hasFDerivAt.comp z.1 slD
    exact dVertical.const_add (materialGraphEvaluation (π.comp (F z.2)) 0)
  have dN := ((sm.contDiffAt (op.mem_nhds hn)).differentiableAt (by simp)).hasFDerivAt
  have dSlice := dN.comp z.1 di
  have dSchur := (rankQSchur_hasFDerivAt_self B).comp z.1 dc
  change HasFDerivAt (fun u : Par => normal (u,z.2)) ((fderiv ℝ normal z).comp L) z.1 at dSlice
  change HasFDerivAt (fun u : Par => normal (u,z.2))
    ((rankQNormalBlock B).comp (V.comp (fderiv ℝ sl z.1))) z.1 at dSchur
  have identity : (fderiv ℝ normal z).comp L=(rankQNormalBlock B).comp (V.comp (fderiv ℝ sl z.1)) :=
    dSlice.unique dSchur
  have sur : Surjective (fderiv ℝ normal z) := by
    have s₀ := (graph_evaluation_normal_surjective (π.comp (F z.2)) full (g z)).comp (epi z hz)
    intro w
    obtain ⟨u,hu⟩ := s₀ w
    exact ⟨L u,(DFunLike.congr_fun identity u).trans hu⟩
  have cod : finrank ℝ B.rangeᗮ=finrank ℝ T-r := by
    have h := B.range.finrank_add_finrank_orthogonal
    omega
  let homEq : (B.ker →ₗ[ℝ] B.rangeᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.rangeᗮ) := LinearMap.toContinuousLinearMap
  have nd : finrank ℝ (B.ker →L[ℝ] B.rangeᗮ)=(finrank ℝ K-r)*(finrank ℝ T-r) := by
    rw [←homEq.finrank_eq,Module.finrank_linearMap,kd,cod]
  have price : finrank ℝ Src<p+finrank ℝ (fderiv ℝ normal z).range := by
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,nd,Module.finrank_prod]
    have hp : finrank ℝ Par=p := by simp [RealChartSpace]
    rw [hp,Nat.mul_comm]
    exact Nat.add_lt_add_left fee _
  have fstSm : ContDiffOn ℝ ∞ (Prod.fst : Src → Par) N := contDiff_fst.contDiffOn
  obtain ⟨V₀,hV,hzV,_,null⟩ := avoidance_euclidean_local_projection_null op sm fstSm hn nzero price
  refine ⟨V₀∩N,hV.inter op,⟨hzV,hn⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨ht,hN⟩,rfl⟩
  have dimt : finrank ℝ (Mrd t).range + finrank ℝ (Mrd t).ker = finrank ℝ K :=
    (Mrd t).toLinearMap.finrank_range_add_finrank_ker
  have incl : (Mrd t).ker≤(C t).ker := by
    intro x hx
    change π ((Mrd t) x)=0
    rw [show (Mrd t) x=0 from hx,map_zero]
  have rank_t : finrank ℝ (Mrd t).range = r := ht.2.1
  rw [rank_t] at dimt
  have piv : (rankQBlockA B (C t)).IsInvertible := hN.2.2
  -- Projection can only enlarge the kernel. The invertible pivot gives the reverse bound.
  have nullity : finrank ℝ (C t).ker = finrank ℝ B.ker := by
    apply le_antisymm
    · rw [← (rankQSchurKernelEquiv B (C t) piv).finrank_eq]
      exact (rankQSchur B (C t)).ker.finrank_le
    · have lower := Submodule.finrank_mono incl
      omega
  exact ⟨t,⟨hN.1,schur_zero_of_same_kernel_finrank B (C t) piv nullity⟩,rfl⟩

/-- The raw value is common to every marked evaluation, even when its
full held image and the kernel of its graph change rank. -/
theorem ae_material_graph_direction_bill (oU : IsOpen U)
    (sf : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1)) :
    ∀ᵐ q : Par,∀ s,(q,s)∈U →
      let r := finrank ℝ (materialGraphEvaluation (F s) (g (q,s))).range
      (finrank ℝ (F s).range-r)*(finrank ℝ K-r)≤finrank ℝ Z := by
  have each (r : ℕ) := measure_eq_zero_iff_ae_notMem.mp (anchored_graph_rank_null U F g oU sf sg epi r)
  filter_upwards [ae_all_iff.mpr each] with q all
  intro s hs r
  by_contra! fail
  exact all r ⟨(q,s),⟨hs,rfl,fail⟩,rfl⟩

end Moving

private theorem three_directions_after_charge {n : ℕ} (hn : 1000000000000≤n) :
    13603*(Nat.sqrt n+1)+3≤n := by
  have floor : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have linear : 1000000*Nat.sqrt n≤n := by
    apply (Nat.mul_le_mul_right (Nat.sqrt n) floor).trans
    simpa only [pow_two] using Nat.le_sqrt'.mp (le_refl (Nat.sqrt n))
  omega

private theorem direction_rank_nonzero {n d k r c : ℕ}
    (tail : 1000000000000 ≤ n) (total : d+k=2*n-1)
    (single : k≤n-1+13603*(Nat.sqrt n+1)) (dims : r+c=n) (high : c=n)
    (price : (d-r)*(n-r)≤n+1+n/20+n) : False := by
  have budget := three_directions_after_charge tail
  have three : 3≤d := by omega
  have zero : r=0 := by omega
  rw [zero,Nat.sub_zero,Nat.sub_zero] at price
  have impossible := (Nat.mul_le_mul_right n three).trans price
  omega

private theorem direction_corank_bound {n r c S : ℕ}
    (tail : 1000000000000≤n) (dims : r+c=n) (bill : (n-r)*(n-r)≤n+1+n/20+n)
    (hS : n≤S*S) : c<2*S := by
  by_contra! high
  have size : 2*S≤n-r := by omega
  have cost := (Nat.mul_le_mul size size).trans bill
  have count : (2*S)*(2*S)=4*(S*S) := by ring
  rw [count] at cost
  omega

private theorem read_rank_represented {A B V T : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup T] [Module ℝ T]
    (F : A →ₗ[ℝ] T) (L : B →ₗ[ℝ] V) (i : A →ₗ[ℝ] B) (onto : Surjective i)
    (c : V ≃ₗ[ℝ] T) (same : ∀ x,F x=c (L (i x))) :
    finrank ℝ F.range=finrank ℝ L.range := by
  have rangeEq : F.range = L.range.map c.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨L (i x), ⟨i x,rfl⟩, (same x).symm⟩
    · rintro ⟨z, ⟨v,rfl⟩, rfl⟩
      obtain ⟨x,rfl⟩ := onto v
      exact ⟨x,same x⟩
  rw [rangeEq]
  exact c.finrank_map_eq _

private theorem readRankOnKernel {A B V T : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup T] [Module ℝ T]
    {S : Submodule ℝ B} (F : A →ₗ[ℝ] T) (L : S →ₗ[ℝ] V)
    (i : A →ₗ[ℝ] B) (image : i.range = S) (c : V ≃ₗ[ℝ] T)
    (same : ∀ x, ∀ hx : i x ∈ S, F x = c (L ⟨i x,hx⟩)) :
    finrank ℝ F.range = finrank ℝ L.range := by
  have inside (x : A) : i x ∈ S := by
    rw [← image]
    exact ⟨x,rfl⟩
  let e := i.codRestrict S inside
  have onto : Surjective e := by
    rintro ⟨y,hy⟩
    have member : y ∈ i.range := by rw [image]; exact hy
    obtain ⟨x,hx⟩ := member
    exact ⟨x,Subtype.ext hx⟩
  exact read_rank_represented F L e onto c (fun x => same x (inside x))

private theorem directionBillTransfer {d r k m d' r' n m' : ℕ}
    (all : d = d') (graph : r = r') (ker : k = n) (host : m = m')
    (bill : (d-r)*(k-r) ≤ m) : (d'-r')*(n-r') ≤ m' := by
  rwa [all,graph,ker,host] at bill

private theorem directionFirstDerivative {A B C E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : A × B → C × E) (q : A) (z : B) (sm : ContDiffAt ℝ ∞ F (q,z))
    (onto : Surjective (fderiv ℝ (fun u => F (u,z)) q)) :
    Surjective (fderiv ℝ (fun u => (F (u,z)).1) q) := by
  let read := fun u : A => F (u,z)
  have hd : DifferentiableAt ℝ read q := (sm.differentiableAt (by simp)).comp q
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q z).differentiableAt
  let fst := ContinuousLinearMap.fst ℝ C E
  change Surjective (fderiv ℝ (fst ∘ read) q)
  rw [(fst.hasFDerivAt.comp q hd.hasFDerivAt).fderiv]
  exact (show Surjective fst from fun x => ⟨(x,0),rfl⟩).comp onto

section DirectionEstimate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance directionFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem excludeLargeDirectionCorank (C₀ : W →ₗ[ℝ] E) {n : ℕ}
    (tail : 1000000000000 ≤ n) (dimCov : finrank ℝ X = n) (dimW : finrank ℝ W = 2*n-1)
    (square : finrank ℝ C₀.ker = n)
    (single : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ n-1+13603*(Nat.sqrt n+1))
    (price : ∀ u : X,
      let r := finrank ℝ ((kernelForm W C₀).flip u).range
      (finrank ℝ (W.subtype.flip u).range-r)*(n-r) ≤ n+1+n/20+n) :
    Injective (originalDirectionOperator W C₀) ∧ ∀ u : X, Surjective (W.subtype.flip u) →
      ∀ S : ℕ, n ≤ S*S → finrank ℝ (rightAt W C₀ u) < 2*S := by
  have dims (u : X) :
      finrank ℝ ((kernelForm W C₀).flip u).range+finrank ℝ (rightAt W C₀ u)=n := by
    have hh := ((kernelForm W C₀).flip u).finrank_range_add_finrank_ker
    change _+finrank ℝ (leftAt W C₀ u)=_ at hh
    rw [leftAt_finrank_eq_rightAt_of_square W C₀ (square.trans dimCov.symm)] at hh
    exact hh.trans square
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    by_contra ne
    have hz : originalDirectionOperator W C₀ (x-y) = 0 := by
      rw [map_sub,hxy,sub_self]
    have eq : rightAt W C₀ (x-y) = ⊤ := by
      rw [← originalDirectionOperator_ker,hz]
      simp
    have dimr : finrank ℝ (rightAt W C₀ (x-y)) = n := by rw [eq,finrank_top,dimCov]
    exact direction_rank_nonzero tail
      ((W.subtype.flip (x-y)).finrank_range_add_finrank_ker.trans dimW)
      (single (x-y) ne) (dims (x-y)) dimr (price (x-y))
  · intro u onto S hS
    have full : finrank ℝ (W.subtype.flip u).range=n := by
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,Subspace.dual_finrank_eq,dimCov]
    let r := finrank ℝ ((kernelForm W C₀).flip u).range
    have bill : (n-r)*(n-r)≤n+1+n/20+n := by simpa only [full] using price u
    exact direction_corank_bound tail (dims u) bill hS

end DirectionEstimate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! # Two independent radial readings on one moving material kernel

The two projective directions vary together with their material point.
The original rotations vary only the kernel graph when differentiating the
two diagonal evaluations. At a zero, its full derivative onto two rows on
the original kernel supplies exactly twice the kernel dimension.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section TwoDirections
open Submodule

variable {K H Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- At a zero the two frame actions vanish, so the graph-slope derivative
alone fills the whole space of prescribed linear readings on the kernel. -/
theorem materialGraphVertical_surjective_at_zero (F : (K×H) →L[ℝ] Y) (g : K →L[ℝ] H)
    (full : Surjective F) (zero : materialGraphEvaluation F g=0) :
    Surjective (materialGraphVertical F) := by
  have all := (originalRegisteredPresentation_onto (materialGraphVertical F) (materialGraphEvaluation F g)).mpr
    (graph_evaluation_normal_surjective F full g)
  intro A
  obtain ⟨⟨v,L,R⟩,eq⟩ := all A
  rw [originalRegisteredPresentation_apply,zero] at eq
  exact ⟨v,by simpa only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,add_zero] using eq⟩

private theorem radialGraphSmooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set A) (F : A → (K × H) →L[ℝ] Y) (g : A → K →L[ℝ] H)
    (sF : ContDiffOn ℝ ∞ F U) (sg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun t => materialGraphEvaluation (F t) (g t)) U := by
  let i₁ := ContinuousLinearMap.inl ℝ K H
  let i₂ := ContinuousLinearMap.inr ℝ K H
  have graph : (fun t => (ContinuousLinearMap.id ℝ K).prod (g t)) =
      (fun t => i₁ + i₂.comp (g t)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have smooth : ContDiffOn ℝ ∞ (fun t => (ContinuousLinearMap.id ℝ K).prod (g t)) U := by
    rw [graph]
    exact contDiffOn_const.add (contDiffOn_const.clm_comp sg)
  exact sF.clm_comp smooth

/-- Restrict the differential to the raw variables. All material data
then remain fixed, so the derivative factors through the vertical map. -/
private theorem radialGraphDerivativeOnto {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : B → (K × H) →L[ℝ] Y) (g : A × B → K →L[ℝ] H) (z : A × B)
    (sg : DifferentiableAt ℝ g z)
    (smooth : DifferentiableAt ℝ (fun t => materialGraphEvaluation (F t.2) (g t)) z)
    (epi : Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (full : Surjective (F z.2)) (zero : materialGraphEvaluation (F z.2) (g z) = 0) :
    Surjective (fderiv ℝ (fun t => materialGraphEvaluation (F t.2) (g t)) z) := by
  let read (t : A × B) := materialGraphEvaluation (F t.2) (g t)
  let embed : A → A × B := fun q => (q,z.2)
  let insert : A →L[ℝ] (A × B) := (ContinuousLinearMap.id ℝ A).prod 0
  let slope := g ∘ embed
  let L := fderiv ℝ slope z.1
  let V := materialGraphVertical (F z.2)
  have di : HasFDerivAt embed insert z.1 :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have dg : HasFDerivAt g (fderiv ℝ g z) (embed z.1) := sg.hasFDerivAt
  have dSlope : HasFDerivAt (g ∘ embed) ((fderiv ℝ g z).comp insert) z.1 :=
    dg.comp z.1 di
  have ds : HasFDerivAt slope L z.1 := dSlope.differentiableAt.hasFDerivAt
  have dv : HasFDerivAt (V ∘ slope) (V.comp L) z.1 := V.hasFDerivAt.comp z.1 ds
  have affine : read ∘ embed =
      (fun q => materialGraphEvaluation (F z.2) 0 + V (slope q)) := by
    funext q
    apply ContinuousLinearMap.ext
    intro k
    change F z.2 (k,slope q k) = F z.2 (k,0) + F z.2 (0,slope q k)
    rw [← map_add]
    simp
  have dr : HasFDerivAt (read ∘ embed) (V.comp L) z.1 := by
    rw [affine]
    exact dv.const_add (materialGraphEvaluation (F z.2) 0)
  have dRead : HasFDerivAt read (fderiv ℝ read z) (embed z.1) := smooth.hasFDerivAt
  have restricted : HasFDerivAt (read ∘ embed) ((fderiv ℝ read z).comp insert) z.1 :=
    dRead.comp z.1 di
  have eq : (fderiv ℝ read z).comp insert = V.comp L :=
    restricted.fderiv.symm.trans dr.fderiv
  have onto : Surjective (V.comp L) :=
    (materialGraphVertical_surjective_at_zero (F z.2) (g z) full zero).comp epi
  intro T
  obtain ⟨q,hq⟩ := onto T
  exact ⟨insert q,(DFunLike.congr_fun eq q).trans hq⟩

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {p d : ℕ}

local notation "Q" => RealChartSpace p
local notation "Dirs" => (Fin 2 → X)
local notation "Src" => Q × (Z × Dirs)

theorem ae_radial_pair_fiber (U : Set Src) (oU : IsOpen U)
    (F : Z × Dirs → (K×H) →L[ℝ] Y) (sF : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U)
    (g : Src → K →L[ℝ] H) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (fee : finrank ℝ Z+2*finrank ℝ X<finrank ℝ K*finrank ℝ Y+2*d) :
    ∀ᵐ q : Q,∀ (V : Set (Fin 2 → RealChartSpace d)) (φ : (Fin 2 → RealChartSpace d) → Dirs)
      (z : Fin 2 → RealChartSpace d),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ s : Z,(q,s,φ w)∈U → Surjective (F (s,φ w)) →
        materialGraphEvaluation (F (s,φ w)) (g (q,s,φ w))≠0 := by
  let read (z : Src) := materialGraphEvaluation (F z.2) (g z)
  let bad := {z∈U | read z=0 ∧ Surjective (F z.2)}
  let project (z : Src) := (z.1,z.2.2)
  have smoothProject : ContDiff ℝ ∞ project := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have smooth : ContDiffOn ℝ ∞ read U := radialGraphSmooth U (fun z : Src => F z.2) g sF sg
  have rank (z : Src) (hz : z∈bad) :
      finrank ℝ (K →L[ℝ] Y) ≤ finrank ℝ (fderiv ℝ read z).range := by
    have sur : Surjective (fderiv ℝ read z) :=
      radialGraphDerivativeOnto F g z
        ((sg.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp))
        ((smooth.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp))
        (epi z hz.1) hz.2.2 hz.2.1
    rw [LinearMap.range_eq_top.mpr sur,finrank_top]
  obtain ⟨I,m,O,γ,cI,charts,cover⟩ := projected_zero_set_rank_countable_charts U oU read smooth bad
    (fun _ hz => ⟨hz.1,hz.2.1⟩) (finrank ℝ (K →L[ℝ] Y)) rank project smoothProject.contDiffOn
  letI : Countable I := cI.to_subtype
  have dimRows : finrank ℝ (K →L[ℝ] Y)=finrank ℝ K*finrank ℝ Y := by
    let e : (K →ₗ[ℝ] Y) ≃ₗ[ℝ] (K →L[ℝ] Y) := LinearMap.toContinuousLinearMap
    rw [←e.finrank_eq,Module.finrank_linearMap]
  have dimSrc : finrank ℝ Src=p+(finrank ℝ Z+2*finrank ℝ X) := by
    simp [RealChartSpace,Module.finrank_prod,Module.finrank_pi_fintype,two_mul]
  have dimPair : finrank ℝ (Fin 2 → RealChartSpace d) = 2*d := by
    simp [RealChartSpace,Module.finrank_pi_fintype,two_mul]
  have price (i : I) : m i < p + finrank ℝ (Fin 2 → RealChartSpace d) := by
    have budget : m i + finrank ℝ (K →L[ℝ] Y) ≤ finrank ℝ Src := (charts i).2.2
    rw [dimRows,dimSrc] at budget
    rw [dimPair]
    omega
  have election := ae_joint_fibers_avoid_immersed_patches (p := p) (T := Fin 2 → RealChartSpace d) m O
    (fun i t => (γ i t).1) (fun i t => (γ i t).2) price
    (fun i => (charts i).2.1.fst.differentiableOn (by simp)) (fun i => (charts i).2.1.snd.differentiableOn (by simp))
  filter_upwards [election] with q keep
  intro V φ z hV hz ana imm
  obtain ⟨w,hw,out⟩ := keep V φ z hV hz ana imm
  refine ⟨w,hw,?_⟩
  intro s hu on zero
  have inside : project (q,s,φ w)∈project '' bad := ⟨(q,s,φ w),⟨hu,zero,on⟩,rfl⟩
  obtain ⟨i,t,ht,eq⟩ := mem_iUnion.mp (cover inside)
  exact out i t ht (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end TwoDirections

private theorem radialFirstDerivative {A B C E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : A × B → C × E) (q : A) (z : B) (sm : ContDiffAt ℝ ∞ F (q,z))
    (onto : Surjective (fderiv ℝ (fun u => F (u,z)) q)) :
    Surjective (fderiv ℝ (fun u => (F (u,z)).1) q) := by
  let read := fun u : A => F (u,z)
  have hd : DifferentiableAt ℝ read q := (sm.differentiableAt (by simp)).comp q
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q z).differentiableAt
  let fst := ContinuousLinearMap.fst ℝ C E
  change Surjective (fderiv ℝ (fst ∘ read) q)
  rw [(fst.hasFDerivAt.comp q hd.hasFDerivAt).fderiv]
  exact (show Surjective fst from fun x => ⟨(x,0),rfl⟩).comp onto

private def packRadialValues {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] :
    (Fin 2 → T →L[ℝ] ℝ) →L[ℝ] (T →L[ℝ] (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.pi
      map_add' := fun x y => by ext t i; rfl
      map_smul' := fun a x => by ext t i; rfl }

/-- Assemble the two diagonal evaluations using a fixed splitting of
the source. Only the frame and the two directions move. -/
private theorem radialFrameSmooth {A T W X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set A) (frame : A → W →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) (dir : A → Fin 2 → X)
    (split : T →L[ℝ] W) (pack : (Fin 2 → ℝ) →L[ℝ] Y)
    (hf : ContDiffOn ℝ ∞ frame U) (hd : ContDiffOn ℝ ∞ dir U) :
    ContDiffOn ℝ ∞ (fun z => pack.comp (ContinuousLinearMap.pi (fun i : Fin 2 =>
      (ContinuousLinearMap.apply ℝ ℝ (dir z i)).comp
        ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (dir z i)).comp
          ((frame z).comp split))))) U := by
  let eval₁ : X →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ)
  let eval₂ : X →L[ℝ] (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let rows (z : A) (i : Fin 2) := (eval₂ (dir z i)).comp
    ((eval₁ (dir z i)).comp ((frame z).comp split))
  have hs : ContDiffOn ℝ ∞ (fun _ : A => split) U := contDiffOn_const
  have hp : ContDiffOn ℝ ∞ (fun _ : A => pack) U := contDiffOn_const
  have sm : ContDiffOn ℝ ∞ rows U := by
    apply contDiffOn_pi.mpr
    intro i
    have d := (ContinuousLinearMap.proj i : (Fin 2 → X) →L[ℝ] X).contDiff.comp_contDiffOn hd
    exact (eval₂.contDiff.comp_contDiffOn d).clm_comp
      ((eval₁.contDiff.comp_contDiffOn d).clm_comp (hf.clm_comp hs))
  exact hp.clm_comp ((packRadialValues (T := T)).contDiff.comp_contDiffOn sm)

private theorem independent_radial_values {T : Type*} [AddCommGroup T] [Module ℝ T]
    (α : Fin 2 → Module.Dual ℝ T) (hi : LinearIndependent ℝ α) (y : Fin 2 → ℝ) :
    ∃ w : T,∀ i,α i w=y i := by
  have hf : LinearIndependent ℝ (fun i t => α i t) :=
    hi.map' (LinearMap.ltoFun ℝ T ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf
  change Submodule.span ℝ ((LinearMap.pi α).range : Set (Fin 2 → ℝ)) = ⊤ at h
  have onto : Surjective (LinearMap.pi α) :=
    LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using h)
  obtain ⟨w,hw⟩ := onto y
  exact ⟨w,fun i => congrFun hw i⟩

private theorem radialValuesOnGraph {K H Y T : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup T] [Module ℝ T]
    (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) (e : (Fin 2 → ℝ) ≃L[ℝ] Y)
    (v : K × H → T) (onto : Surjective v) (α : Fin 2 → Module.Dual ℝ T)
    (hi : LinearIndependent ℝ α) (rows : ∀ x i, e.symm (F x) i = α i (v x))
    (zero : ∀ k i, α i (v (k,g k)) = 0) :
    Surjective F ∧ materialGraphEvaluation F g = 0 := by
  constructor
  · intro y
    obtain ⟨t,ht⟩ := independent_radial_values α hi (e.symm y)
    obtain ⟨x,hx⟩ := onto t
    refine ⟨x,e.symm.injective (funext fun i => ?_)⟩
    exact (rows x i).trans ((congrArg (α i) hx).trans (ht i))
  · apply ContinuousLinearMap.ext
    intro k
    apply e.symm.injective
    funext i
    exact (rows (k,g k) i).trans ((zero k i).trans (congrFun e.symm.map_zero i).symm)

private theorem radialDimensionPrice {n d m k r l : ℕ}
    (fee : n+1+n/20 < 2*d) (cov : m = n) (ker : k = n) (mark : r = n+1+n/20) (out : l = 2) :
    r+2*m < k*l+2*d := by
  rw [cov,ker,mark,out]
  omega

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! # The radial and full-evaluation exceptional directions

The ambient reading estimate applies before the compression is chosen.
On any sufficiently large normalized radial branch it gives two
independent diagonal readings in the original held space. Their
independence persists on a product neighborhood of the two directions.
-/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Normalization

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem normalize_projective_cover (S : Set X) (pivot : CubicWitnessPivot X ℝ) {a : ℕ}
    (I : Type) [Countable I] (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (γ : ∀ i,RealChartSpace (m i) → X) (paid : ∀ i,IsOpen (O i) ∧ ContDiffOn ℝ ∞ (γ i) (O i) ∧ m i<a)
    (hit : ∀ x∈S,pivot.read x=1 → ∃ i z,z∈O i ∧ ∃ t : ℝ,t≠0 ∧ t • x=γ i z) :
    differentiableImageCover {x∈S | pivot.read x=1} a := by
  let ell := pivot.read.toContinuousLinearMap
  let V (i) := {z∈O i | ell (γ i z)≠0}
  let φ (i) (z) := (ell (γ i z))⁻¹ • γ i z
  have sm (i) : DifferentiableOn ℝ (φ i) (V i) := by
    have raw := (paid i).2.1.differentiableOn (by simp)
    have val := ell.differentiable.comp_differentiableOn raw
    exact ((val.mono (show V i⊆O i from fun _ h => h.1)).inv (fun _ h => h.2)).smul
      (raw.mono (fun _ h => h.1))
  refine ⟨ULift.{u} I,inferInstance,fun i => m i.down,fun i => V i.down,fun i => φ i.down,
    fun i => (paid i.down).2.2,fun i => sm i.down,?_⟩
  rintro x ⟨hs,hn⟩
  obtain ⟨i,z,hz,t,ht,eq⟩ := hit x hs hn
  have scale : ell (γ i z)=t := by
    rw [←eq,map_smul,show ell x=1 from hn,smul_eq_mul,mul_one]
  refine ⟨ULift.up i,z,⟨hz,scale.symm ▸ ht⟩,?_⟩
  change (ell (γ i z))⁻¹ • γ i z=x
  rw [scale,←eq,inv_smul_smul₀ ht]

theorem cover_misses_immersed_patch {a : ℕ} (S : Set X) (chart : differentiableImageCover S a)
    (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X) (z : RealChartSpace a)
    (op : IsOpen V) (hz : z∈V) (sm : ContDiffAt ℝ ∞ φ z) (imm : Injective (fderiv ℝ φ z)) :
    ∃ y∈V,φ y∉S := by
  obtain ⟨I,ci,m,O,γ,small,diff,hit⟩ := chart
  letI : Countable I := ci
  have fee (i) : m i<0+finrank ℝ (RealChartSpace a) := by simpa [RealChartSpace] using small i
  have h := ae_joint_fibers_avoid_immersed_patches (T := RealChartSpace a) m O
    (fun _ _ => (0 : RealChartSpace 0)) γ fee (fun _ => differentiableOn_const (0 : RealChartSpace 0)) diff
  obtain ⟨q,out⟩ := h.exists
  obtain ⟨y,hy,away⟩ := out V φ z op hz sm imm
  refine ⟨y,hy,?_⟩
  intro hs
  obtain ⟨i,t,ht,eq⟩ := hit _ hs
  exact away i t ht (Subsingleton.elim _ _) eq

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance radialSetFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (pivot : CubicWitnessPivot X ℝ)

private theorem normalized_ne_zero {x : X} (h : pivot.read x=1) : x≠0 := by
  rintro rfl
  exact zero_ne_one (pivot.read.map_zero.symm.trans h)

/-- All non-surjective ambient evaluations on the named projective
chart have an actual image cover of dimensions at most the original
two-direction charge. -/
theorem original_ambient_failure_image_cover {J a : ℕ} (fee : J<a)
    (dimW : finrank ℝ W=2*finrank ℝ X-1)
    (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J) :
    differentiableImageCover {u : X | ¬Surjective (W.subtype.flip u) ∧ pivot.read u=1} a := by
  obtain ⟨I,ci,m,O,γ,paid,hit⟩ := fullStressEvaluation_failure_projective_cover W dimW sym J single double
  letI : Countable I := ci
  exact normalize_projective_cover {u : X | ¬Surjective (W.subtype.flip u)} pivot I m O γ
    (fun i => ⟨(paid i).1,(paid i).2.1,lt_of_le_of_lt (paid i).2.2 fee⟩)
    (fun u hu hn => hit u (normalized_ne_zero pivot hn) hu)

private theorem diagonal_image_cover {J a : ℕ} (L : Submodule ℝ (Module.Dual ℝ W))
    (fee : finrank ℝ L+J<a) (dimW : finrank ℝ W=2*finrank ℝ X-1)
    (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J) :
    differentiableImageCover {u : X | materialDirectionReading W u u∈L ∧ pivot.read u=1} a := by
  obtain ⟨I,ci,m,O,γ,paid,hit⟩ := directionReading_projective_cover W dimW sym L J single double
  letI : Countable I := ci
  exact normalize_projective_cover {u : X | materialDirectionReading W u u∈L} pivot I m O γ
    (fun i => ⟨(paid i).1,(paid i).2.1,lt_of_le_of_lt (paid i).2.2 fee⟩)
    (fun u hu hn => hit u (normalized_ne_zero pivot hn) ⟨u,normalized_ne_zero pivot hn,hu⟩)

private theorem diagonal_coord_smooth (u : X) :
    let e := (finBasis ℝ (Module.Dual ℝ W)).equivFun
    ContDiffAt ℝ ∞ (fun z => e (materialDirectionReading W z z)) u := by
  intro e
  apply contDiffAt_pi.mpr
  intro i
  let coef := (LinearMap.proj i).comp e.toLinearMap
  let Q := (Module.evalEquiv ℝ W).symm coef
  have val (z : X) : e (materialDirectionReading W z z) i=Q.val z z :=
    (DFunLike.congr_fun ((Module.evalEquiv ℝ W).apply_symm_apply coef) (materialDirectionReading W z z)).symm
  let dual : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let op := (dual.toLinearMap.comp Q.val).toContinuousLinearMap
  simp_rw [val]
  exact op.contDiff.contDiffAt.clm_apply contDiffAt_id

/-- Independent diagonal readings on a product neighborhood of two
points of the same smooth immersed normalized patch. -/
theorem original_independent_diagonal_pair {J a : ℕ} (room : J+1<a)
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X) (op : IsOpen V) (live : V.Nonempty)
    (sm : ContDiffOn ℝ ∞ φ V) (imm : ∀ z∈V,Injective (fderiv ℝ φ z))
    (norm : ∀ z∈V,pivot.read (φ z)=1) :
    let Φ (z : Fin 2 → RealChartSpace a) := fun i => φ (z i)
    ∃ (O : Set (Fin 2 → RealChartSpace a)) (z : Fin 2 → RealChartSpace a),IsOpen O ∧ z∈O ∧
      ContDiffAt ℝ ∞ Φ z ∧ Injective (fderiv ℝ Φ z) ∧
      ∀ t∈O,(∀ i,t i∈V) ∧ LinearIndependent ℝ (fun i => materialDirectionReading W (Φ t i) (Φ t i)) := by
  intro Φ
  let row (y) := materialDirectionReading W (φ y) (φ y)
  obtain ⟨z,hz⟩ := live
  have choose (L : Submodule ℝ (Module.Dual ℝ W)) (small : finrank ℝ L≤1) : ∃ w∈V,row w∉L := by
    have chart := diagonal_image_cover W pivot L (show finrank ℝ L+J<a by omega) dimW sym single double
    obtain ⟨w,hw,miss⟩ := cover_misses_immersed_patch _ chart V φ z op hz (sm.contDiffAt (op.mem_nhds hz)) (imm z hz)
    exact ⟨w,hw,fun h => miss ⟨h,norm w hw⟩⟩
  obtain ⟨u,hu,non⟩ := choose ⊥ (by simp)
  have ne : row u≠0 := by simpa only [Submodule.mem_bot] using non
  let L := Submodule.span ℝ {row u}
  have size : finrank ℝ L≤1 := by rw [finrank_span_singleton ne]
  obtain ⟨v,hv,out⟩ := choose L size
  let z₀ : Fin 2 → RealChartSpace a := ![u,v]
  have indep : LinearIndependent ℝ (fun i => row (z₀ i)) := by
    have eq : (fun i => row (z₀ i))=![row u,row v] := by funext i; fin_cases i <;> rfl
    rw [eq,LinearIndependent.pair_iff' ne]
    intro r h
    exact out (h ▸ L.smul_mem r (Submodule.subset_span (Set.mem_singleton _)))
  let e := (finBasis ℝ (Module.Dual ℝ W)).equivFun
  let coord (t : Fin 2 → RealChartSpace a) := fun i => e (row (t i))
  let T := Set.pi univ (fun _ : Fin 2 => V)
  have openT : IsOpen T := isOpen_set_pi finite_univ (fun _ _ => op)
  have inz : z₀∈T := by intro i _; fin_cases i <;> first | exact hu | exact hv
  have smAt (t : Fin 2 → RealChartSpace a) (ht : t∈T) (i : Fin 2) :
      ContDiffAt ℝ ∞ (fun x : Fin 2 → RealChartSpace a => φ (x i)) t :=
    (sm.contDiffAt (op.mem_nhds (ht i (mem_univ _)))).comp t
      (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace a) →L[ℝ] RealChartSpace a).contDiff.contDiffAt
  have cont : ContinuousOn coord T := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have d : ContDiffAt ℝ ∞ (fun y => e (materialDirectionReading W y y)) (φ (t i)) :=
      diagonal_coord_smooth W (φ (t i))
    exact (d.comp t (smAt t ht i)).continuousAt
  let O := T∩coord ⁻¹' {v | LinearIndependent ℝ v}
  have ho : IsOpen O := cont.isOpen_inter_preimage openT isOpen_setOfPred_linearIndependent
  have zO : z₀∈O := ⟨inz,indep.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)⟩
  have dΦ : HasFDerivAt Φ
      (ContinuousLinearMap.pi fun i : Fin 2 => (fderiv ℝ φ (z₀ i)).comp
        (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace a) →L[ℝ] RealChartSpace a)) z₀ :=
    hasFDerivAt_pi.mpr fun i => (((sm.contDiffAt (op.mem_nhds (inz i (mem_univ _)))).differentiableAt
      (by simp)).hasFDerivAt).comp z₀
        (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace a) →L[ℝ] RealChartSpace a).hasFDerivAt
  refine ⟨O,z₀,ho,zO,contDiffAt_pi.mpr (smAt z₀ inz),?_,?_⟩
  · rw [dΦ.fderiv]
    intro x y eq
    exact funext fun i => (imm _ (inz i (mem_univ _))) (congrFun eq i)
  · intro t ht
    exact ⟨fun i => ht.1 i (mem_univ _),LinearIndependent.of_comp e.toLinearMap ht.2⟩

end Normalization

section RadialStrata

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
private local instance radialImageFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (pivot : CubicWitnessPivot X ℝ)

def originalRadialDirections : Set X := {u | pivot.read u=1 ∧ u∈rightAt W C u}

private theorem radial_analytic_branches :
    let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch (finrank ℝ X)),
      e.symm ⁻¹' originalRadialDirections W C pivot=⋃ i,(b i).image := by
  intro e
  let op := originalDirectionOperator W C
  let F (t : RealChartSpace (finrank ℝ X)) := (pivot.read (e.symm t)-1,op (e.symm t) (e.symm t))
  have smooth : ContDiff ℝ ω F :=
    ((pivot.read.toContinuousLinearMap.contDiff.comp e.symm.contDiff).sub contDiff_const).prodMk
      ((op.contDiff.comp e.symm.contDiff).clm_apply e.symm.contDiff)
  obtain ⟨I,c,b,eq⟩ := analytic_vector_zero_branches univ isOpen_univ F (fun _ _ => smooth.contDiffAt.analyticAt)
  refine ⟨I,c,b,?_⟩
  rw [←eq,univ_inter]
  ext t
  change (pivot.read (e.symm t)=1 ∧ e.symm t∈rightAt W C (e.symm t)) ↔ F t=0
  rw [←originalDirectionOperator_ker]
  exact ⟨fun h => Prod.ext (sub_eq_zero.mpr h.1) h.2,fun h => ⟨sub_eq_zero.mp (congrArg Prod.fst h),congrArg Prod.snd h⟩⟩

/-- An analytic branch of large dimension supplies a smooth immersed
test patch of exactly the requested dimension through any one of its
points. All points of that patch stay on the branch. -/
theorem slice_radial_branch {N a : ℕ} (e : RealChartSpace N ≃L[ℝ] X)
    (b : RealAnalyticBranch N) (h : a≤b.dim) (live : b.domain.Nonempty) :
    ∃ (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X),
      IsOpen V ∧ V.Nonempty ∧ ContDiffOn ℝ ∞ φ V ∧
      (∀ t∈V,Injective (fderiv ℝ φ t)) ∧ ∀ t∈V,φ t∈e '' b.image := by
  obtain ⟨z,hz⟩ := live
  obtain ⟨i,inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank ℝ (RealChartSpace a)≤finrank ℝ (RealChartSpace b.dim) by simpa [RealChartSpace] using h)
  let j := i.toContinuousLinearMap
  let t (y : RealChartSpace a) := z+j y
  let V := t ⁻¹' b.domain
  have smooth : ContDiff ℝ ∞ t := contDiff_const.add j.contDiff
  have non : (0 : RealChartSpace a)∈V := by simpa only [V,mem_preimage,t,map_zero,add_zero] using hz
  let φ := e ∘ b.map ∘ t
  refine ⟨V,φ,b.isOpen_domain.preimage smooth.continuous,⟨0,non⟩,?_,?_,?_⟩
  · have sm : ContDiffOn ℝ ∞ b.map b.domain :=
      fun y hy => ((b.analytic y hy).contDiffAt (n := ∞)).contDiffWithinAt
    exact e.contDiff.comp_contDiffOn (sm.comp (smooth.contDiffOn (s := V)) (fun _ hy => hy))
  · intro x hx
    have dt : HasFDerivAt t j x := j.hasFDerivAt.const_add z
    have hm := (b.analytic (t x) hx).differentiableAt.hasFDerivAt
    rw [show fderiv ℝ φ x=e.toContinuousLinearMap.comp ((fderiv ℝ b.map (t x)).comp j) from
      (e.toContinuousLinearMap.hasFDerivAt.comp x (hm.comp x dt)).fderiv]
    exact e.injective.comp ((b.immersive _ hx).comp inj)
  · intro x hx
    exact ⟨b.map (t x),⟨t x,hx,rfl⟩,rfl⟩

theorem original_radial_image_cover {J a : ℕ} (room : J+1<a)
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (pairs : ∀ (V : Set (Fin 2 → RealChartSpace a)) (φ : (Fin 2 → RealChartSpace a) → Fin 2 → X)
      (z : Fin 2 → RealChartSpace a),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ t∈V,LinearIndependent ℝ (fun i => materialDirectionReading W (φ t i) (φ t i)) →
        ¬∀ i,φ t i∈rightAt W C (φ t i)) :
    differentiableImageCover (originalRadialDirections W C pivot) a := by
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  obtain ⟨I,c,b,cover⟩ := radial_analytic_branches W C pivot
  letI : Countable I := c
  let T := ULift.{u} {i : I // (b i).domain.Nonempty}
  have within (i : I) (x : X) (hx : x∈e.symm '' (b i).image) : x∈originalRadialDirections W C pivot := by
    obtain ⟨v,hv,rfl⟩ := hx
    change v∈e.symm ⁻¹' originalRadialDirections W C pivot
    rw [cover]
    exact mem_iUnion.mpr ⟨i,hv⟩
  have small (i : T) : (b i.down.val).dim<a := by
    by_contra! large
    obtain ⟨V,φ,ho,non,sm,imm,«on»⟩ := slice_radial_branch e.symm _ large i.down.property
    have radial (x) (hx : x∈V) := within i.down.val _ («on» x hx)
    obtain ⟨O,z,openO,hz,dΦ,inj,eligible⟩ := original_independent_diagonal_pair W pivot room dimW sym single double
      V φ ho non sm imm (fun t ht => (radial t ht).1)
    obtain ⟨w,hw,avoid⟩ := pairs O (fun t i => φ (t i)) z openO hz dΦ inj
    obtain ⟨inside,read⟩ := eligible w hw
    exact avoid read (fun i => (radial (w i) (inside i)).2)
  refine ⟨T,inferInstance,fun i => (b i.down.val).dim,fun i => (b i.down.val).domain,
    fun i => e.symm ∘ (b i.down.val).map,small,?_,?_⟩
  · intro i
    exact e.symm.differentiable.comp_differentiableOn fun y hy =>
      ((b i.down.val).analytic y hy).differentiableAt.differentiableWithinAt
  · intro x hx
    have mem : e x∈e.symm ⁻¹' originalRadialDirections W C pivot := by
      simpa only [mem_preimage,e.symm_apply_apply] using hx
    obtain ⟨i,z,hz,eq⟩ := mem_iUnion.mp (cover ▸ mem)
    exact ⟨ULift.up ⟨i,z,hz⟩,z,hz,(congrArg e.symm eq).trans (e.symm_apply_apply x)⟩

private theorem lower_image_union (A B S : Set X) (d : ℕ)
    (ca : differentiableImageCover A d) (cb : differentiableImageCover B d) (incl : S⊆A∪B) :
    differentiableImageCover S d := by
  obtain ⟨Ia,a,ma,Oa,fa,sa,da,ha⟩ := ca
  obtain ⟨Ib,b,mb,Ob,fb,sb,db,hb⟩ := cb
  letI : Countable Ia := a
  letI : Countable Ib := b
  refine ⟨Ia⊕Ib,inferInstance,Sum.elim ma mb,Sum.rec Oa Ob,Sum.rec fa fb,
    (fun i => by cases i with | inl j => exact sa j | inr j => exact sb j),
    (fun i => by cases i with | inl j => exact da j | inr j => exact db j),?_⟩
  intro x hx
  rcases incl hx with h | h
  · obtain ⟨i,hit⟩ := ha x h
    exact ⟨.inl i,hit⟩
  · obtain ⟨i,hit⟩ := hb x h
    exact ⟨.inr i,hit⟩

private theorem directionCoverAtRank {n J d S : ℕ} (room : J+1<d)
    (dimX : finrank ℝ X = n) (dimW : finrank ℝ W = 2*n-1)
    (sym : ∀ q : W, ∀ u v : X, q.val u v = q.val v u)
    (single : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ n-1+J)
    (double : ∀ u v : X, LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v) ≤ J)
    (low : ∀ u : X, Surjective (W.subtype.flip u) → finrank ℝ (rightAt W C u) < 2*S)
    (pairs : ∀ (V : Set (Fin 2 → RealChartSpace d)) (φ : (Fin 2 → RealChartSpace d) → Fin 2 → X)
      (z : Fin 2 → RealChartSpace d), IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ t ∈ V, LinearIndependent ℝ (fun i => materialDirectionReading W (φ t i) (φ t i)) →
        ¬∀ i, φ t i ∈ rightAt W C (φ t i)) :
    differentiableImageCover {u : X | pivot.read u = 1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u ∈ rightAt W C u ∨ 2*S ≤ finrank ℝ (rightAt W C u))} d := by
  have wdim : finrank ℝ W = 2*finrank ℝ X-1 := by rwa [dimX]
  have one (u : X) (hu : u ≠ 0) : finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J := by
    rw [dimX]
    exact single u hu
  let A := {u : X | ¬Surjective (W.subtype.flip u) ∧ pivot.read u = 1}
  have ca : differentiableImageCover A d :=
    original_ambient_failure_image_cover W pivot ((Nat.lt_succ_self J).trans room) wdim sym one double
  have cb := original_radial_image_cover W C pivot room wdim sym one double pairs
  apply lower_image_union A (originalRadialDirections W C pivot) _ d ca cb
  rintro u ⟨hn,h⟩
  rcases h with h | h | h
  · exact Or.inl ⟨h,hn⟩
  · exact Or.inr ⟨hn,h⟩
  · exact Or.inl ⟨fun epi => (low u epi).not_ge h,hn⟩

end RadialStrata

private theorem radialDimensionBounds {n k : ℕ} (tail : 1000000000000 ≤ n) (small : k+1 ≤ n/9) :
    n+1+n/20 < 2*(n-(k+1)) ∧ 13603*(Nat.sqrt n+1)+1 < n-(k+1) := by
  have root : 1000000 ≤ Nat.sqrt n := Nat.le_sqrt.mpr tail
  have size : 1000000*Nat.sqrt n ≤ n :=
    (Nat.mul_le_mul_right (Nat.sqrt n) root).trans (Nat.sqrt_le n)
  omega

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! # Ordered restricted-Schur failures on the original compression

A normalized high branch first gives an immersed patch at the signed
test dimension. Minimizing the actual right nullity on it gives an
open constant-nullity patch. The radial image bound removes the radial
direction on a further open set. Both radical bases for all sixty-four
directions can then be chosen jointly, in the original kernel.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Tuples

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance registeredTupleGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

private theorem patch_minimum_nullity {d : ℕ} (U : Set (RealChartSpace d)) (op : IsOpen U)
    (non : U.Nonempty) (φ : RealChartSpace d → X) (sφ : ContinuousOn φ U) :
    ∃ (V : Set (RealChartSpace d)) (r : ℕ), V⊆U ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ t∈V,finrank ℝ (rightAt W C (φ t))=r := by
  let A := fun t => originalDirectionOperator W C (φ t)
  let hits := fun k : ℕ => ∃ t∈U,finrank ℝ (A t).ker=k
  have has : ∃ k,hits k := by
    obtain ⟨t,ht⟩ := non
    exact ⟨_,t,ht,rfl⟩
  let r := Nat.find has
  obtain ⟨t₀,h₀,rank₀⟩ := Nat.find_spec has
  let V := {t∈U | (rankQBlockA (A t₀) (A t)).IsInvertible}
  have cA : ContinuousOn A U := (originalDirectionOperator W C).continuous.comp_continuousOn sφ
  have openPivot := ((rankQBlockA_contDiff (A t₀)).continuous.comp_continuousOn cA).isOpen_inter_preimage
    op ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hV : IsOpen V := openPivot
  refine ⟨V,r,fun _ h => h.1,hV,⟨t₀,h₀,?_⟩,?_⟩
  · rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  · intro t ht
    have bound₁ := (rankQSchurKernelEquiv (A t₀) (A t) ht.2).finrank_eq
    have bound₂ := (rankQSchur (A t₀) (A t)).ker.finrank_le
    have low : r≤finrank ℝ (A t).ker := Nat.find_min' has ⟨t,ht.1,rfl⟩
    rw [←originalDirectionOperator_ker]
    change finrank ℝ (A t).ker=r
    change finrank ℝ (A t₀).ker=r at rank₀
    omega

private theorem nonradial_open {d : ℕ} (U : Set (RealChartSpace d)) (op : IsOpen U)
    (φ : RealChartSpace d → X) (sm : ContDiffOn ℝ ∞ φ U) :
    IsOpen {t∈U | φ t∉rightAt W C (φ t)} := by
  let A := fun t => originalDirectionOperator W C (φ t) (φ t)
  have cA : ContinuousOn A U :=
    ((originalDirectionOperator W C).continuous.comp_continuousOn sm.continuousOn).clm_apply sm.continuousOn
  have eq : {t∈U | φ t∉rightAt W C (φ t)}=U∩A ⁻¹' ({0} : Set _)ᶜ := by
    ext t
    change (t∈U ∧ φ t∉rightAt W C (φ t)) ↔ _
    rw [←originalDirectionOperator_ker W C (φ t)] <;> rfl
  rw [eq]
  exact cA.isOpen_inter_preimage op isClosed_singleton.isOpen_compl

private theorem registered_ordered_tuple {G r : ℕ} (P : Submodule ℝ X) (u : Fin G → X)
    (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (left : LinearIndependent ℝ (fun k : Fin G × Fin r => (L k.1 k.2 : C.ker)))
    (right : LinearIndependent ℝ (fun k : Fin G × Fin r => materialDirectionReading W (u k.1) (R k.1 k.2)))
    (away : ∀ i,u i∉rightAt W C (u i)) (bad : ∀ i,¬Surjective (intrinsicTerminalSchur W P C (u i))) :
    orderedSchurFailureTuple W P r C.ker.subtype u := by
  refine ⟨Subtype.val_injective,L,R,left,right,away,?_⟩
  intro i epi
  apply bad i
  have eq : framedSchurNormal W P C.ker.subtype (u i)=intrinsicTerminalSchur W P C (u i) := by
    ext p x y
    rfl
  exact eq ▸ epi

/-- The ordered test on a frame depends only on the actual kernel that
it parametrizes. No new choice of compression is needed. -/
theorem ordered_registered_of_kernel_range {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (T : K →ₗ[ℝ] W) (mono : Injective T) (same : T.range=C.ker)
    (P : Submodule ℝ X) {r G : ℕ} (u : Fin G → X)
    (bad : orderedSchurFailureTuple W P r C.ker.subtype u) :
    orderedSchurFailureTuple W P r T u := by
  let e : K ≃ₗ[ℝ] C.ker := (LinearEquiv.ofInjective T mono).trans (LinearEquiv.ofEq _ _ same)
  have F : C.ker.subtype.comp e.toLinearMap=T := by ext x; rfl
  simpa only [LinearEquiv.symm_symm,F] using orderedSchurFailureTuple_reindex W P C.ker.subtype u e.symm bad

/-- A branch of eligible high failures yields an open product patch of
joint failures in the actual ordered kernel frame. Both independence
conditions hold everywhere on that open product patch. -/
theorem original_ordered_high_patch {d J rank G low cap : ℕ}
    (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (square : finrank ℝ C.ker=finrank ℝ X)
    (sym : ∀ Q : W,∀ u v : X,Q.val u v=Q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (floor : ∀ Q : C.ker,Q≠0 → rank≤finrank ℝ (kernelForm W C Q).range)
    (fees : ∀ r,low≤r → r<cap → r*G+finrank ℝ X<d+rank ∧ r*G+J<d)
    (thin : differentiableImageCover {u : X | pivot.read u=1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u∈rightAt W C u ∨ cap≤finrank ℝ (rightAt W C u))} d)
    (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X)
    (op : IsOpen U) (non : U.Nonempty) (smooth : ContDiffOn ℝ ∞ φ U)
    (imm : ∀ t∈U,Injective (fderiv ℝ φ t)) (within : ∀ t∈U,φ t∈highRegisteredSchurFailure W C P pivot low) :
    ∃ (r : ℕ) (O : Set (Fin G → RealChartSpace d)), low≤r ∧ r<cap ∧ IsOpen O ∧ O.Nonempty ∧
      ∀ z∈O,ContDiffAt ℝ ∞ (fun t : Fin G → RealChartSpace d => fun i => φ (t i)) z ∧
        Injective (fderiv ℝ (fun t : Fin G → RealChartSpace d => fun i => φ (t i)) z) ∧
        orderedSchurFailureTuple W P r C.ker.subtype (fun i => φ (z i)) := by
  obtain ⟨V,r,sub,vop,⟨z,hz⟩,level⟩ := patch_minimum_nullity W C U op non φ smooth.continuousOn
  obtain ⟨y,hy,good⟩ := cover_misses_immersed_patch _ thin V φ z vop hz
    (smooth.contDiffAt (op.mem_nhds (sub hz))) (imm z (sub hz))
  have high := within y (sub hy)
  have lo : low≤r := (level y hy) ▸ high.2.1
  have hi : r<cap := by
    by_contra! he
    exact good ⟨high.1,Or.inr (Or.inr ((level y hy).symm ▸ he))⟩
  have radial : φ y∉rightAt W C (φ y) := fun h => good ⟨high.1,Or.inr (Or.inl h)⟩
  let M := {t∈V | φ t∉rightAt W C (φ t)}
  have subM : M⊆U := fun _ h => sub h.1
  have hM : IsOpen M := nonradial_open W C V vop φ (smooth.mono sub)
  obtain ⟨O,hO,live,_,mates⟩ := exists_open_independent_projective_direction_tuples W C dimW square sym J rank
    single double floor M hM ⟨y,hy,radial⟩ φ (smooth.mono subM) (fun t ht => imm t (subM ht))
    pivot.read.toContinuousLinearMap (fun t ht => (within t (subM ht)).1) (fun t ht => level t ht.1)
    G (fees r lo hi).1 (fees r lo hi).2
  refine ⟨r,O,lo,hi,hO,live,?_⟩
  intro z hz
  obtain ⟨inM,mono,L,R,hL,hR⟩ := mates z hz
  refine ⟨contDiffAt_pi.mpr (fun i => (smooth.contDiffAt (op.mem_nhds (subM (inM i)))).comp z
    (ContinuousLinearMap.proj i : (Fin G → RealChartSpace d) →L[ℝ] RealChartSpace d).contDiff.contDiffAt),
    mono,registered_ordered_tuple W C P _ L R hL hR (fun i => (inM i).2)
      (fun i => (within _ (subM (inM i))).2.2)⟩

/-- A simultaneous escape from ordered failures controls the full
normalized high locus on one material fiber. The designated frame may
be any injective presentation of the actual compression kernel. -/
theorem original_high_cover_of_ordered_escape {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (T : K →ₗ[ℝ] W) (mono : Injective T) (same : T.range=C.ker)
    {d J rank G low cap : ℕ} (P : Submodule ℝ X) (j : Fin (finrank ℝ X))
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (square : finrank ℝ C.ker=finrank ℝ X)
    (sym : ∀ Q : W,∀ u v : X,Q.val u v=Q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (floor : ∀ Q : C.ker,Q≠0 → rank≤finrank ℝ (kernelForm W C Q).range)
    (fees : ∀ r,low≤r → r<cap → r*G+finrank ℝ X<d+rank ∧ r*G+J<d)
    (thin : differentiableImageCover {u : X | (originalMaterialPivot j).read u=1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u∈rightAt W C u ∨ cap≤finrank ℝ (rightAt W C u))} d)
    (escape : ∀ (r : ℕ),low≤r → r<cap →
      ∀ (O : Set (Fin G → RealChartSpace d)) (φ : (Fin G → RealChartSpace d) → Fin G → X)
        (z : Fin G → RealChartSpace d),IsOpen O → z∈O → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
          ∃ y∈O,¬orderedSchurFailureTuple W P r T (φ y)) :
    differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot j) low) d := by
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let S := highRegisteredSchurFailure W C P (originalMaterialPivot j) low
  obtain ⟨I,cI,b,eq⟩ := original_high_schur_analytic_branches W C square P j low
  letI : Countable I := cI
  let A := ULift.{u} {i : I // (b i).domain.Nonempty}
  have within (i : I) (x : X) (hx : x∈e.symm '' (b i).image) : x∈S := by
    obtain ⟨y,hy,rfl⟩ := hx
    change y∈e.symm ⁻¹' S
    rw [eq]
    exact mem_iUnion.mpr ⟨i,hy⟩
  have dim (i : A) : (b i.down.val).dim<d := by
    by_contra! large
    obtain ⟨U,φ,op,live,sm,immersed,«on»⟩ := slice_radial_branch e.symm _ large i.down.property
    obtain ⟨r,O,lr,rc,ho,⟨z,hz⟩,bad⟩ := original_ordered_high_patch W C P (originalMaterialPivot j)
      dimW square sym single double floor fees thin U φ op live sm immersed (fun t ht => within _ _ («on» t ht))
    obtain ⟨y,hy,notBad⟩ := escape r lr rc O (fun v i => φ (v i)) z ho hz (bad z hz).1 (bad z hz).2.1
    exact notBad (ordered_registered_of_kernel_range W C T mono same P _ (bad y hy).2.2)
  refine ⟨A,inferInstance,fun i => (b i.down.val).dim,fun i => (b i.down.val).domain,
    fun i => e.symm ∘ (b i.down.val).map,dim,?_,?_⟩
  · intro i
    exact e.symm.differentiable.comp_differentiableOn fun y hy =>
      ((b i.down.val).analytic y hy).differentiableAt.differentiableWithinAt
  · intro x hx
    have mem : e x∈e.symm ⁻¹' S := by simpa only [mem_preimage,e.symm_apply_apply] using hx
    obtain ⟨i,z,hz,hx⟩ := mem_iUnion.mp (eq ▸ mem)
    exact ⟨ULift.up ⟨i,z,hz⟩,z,hz,(congrArg e.symm hx).trans (e.symm_apply_apply x)⟩

theorem original_64_ordered_fees {n : ℕ} (tail : 1000000000000≤n)
    (topology : signedHighNodeThreshold96≤n) (r : ℕ) (cap : r<2*(Nat.sqrt n+1)) :
    r*64+n<n-(pencilTestDim 96 n+1)+97*n/100 ∧
      r*64+13603*(Nat.sqrt n+1)<n-(pencilTestDim 96 n+1) := by
  have size := (signedHighNodeThreshold96_spec topology).2
  have root : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have bound : 1000000*Nat.sqrt n≤n := (Nat.mul_le_mul_right (Nat.sqrt n) root).trans
    (by simpa only [pow_two] using Nat.sqrt_le' n)
  omega

private theorem registeredHighAtRank {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (T : K →ₗ[ℝ] W) (mono : Injective T) (same : T.range = C.ker)
    {n : ℕ} (tail : 1000000000000 ≤ n) (topology : signedHighNodeThreshold96 ≤ n)
    (P : Submodule ℝ X) (j : Fin (finrank ℝ X))
    (dimX : finrank ℝ X = n) (dimW : finrank ℝ W = 2*n-1) (square : finrank ℝ C.ker = n)
    (sym : ∀ Q : W, ∀ u v : X, Q.val u v = Q.val v u)
    (single : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ n-1+13603*(Nat.sqrt n+1))
    (double : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W u v) ≤ 13603*(Nat.sqrt n+1))
    (floor : ∀ Q : C.ker, Q ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W C Q).range)
    (thin : differentiableImageCover {u : X | (originalMaterialPivot j).read u = 1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u ∈ rightAt W C u ∨ 2*(Nat.sqrt n+1) ≤ finrank ℝ (rightAt W C u))}
      (n-(pencilTestDim 96 n+1)))
    (escape : ∀ r, 96 ≤ r → r < 2*(Nat.sqrt n+1) →
      ∀ (O : Set (Fin 64 → RealChartSpace (n-(pencilTestDim 96 n+1))))
        (F : (Fin 64 → RealChartSpace (n-(pencilTestDim 96 n+1))) → Fin 64 → X)
        (z : Fin 64 → RealChartSpace (n-(pencilTestDim 96 n+1))), IsOpen O → z ∈ O →
          ContDiffAt ℝ ∞ F z → Injective (fderiv ℝ F z) → ∃ y ∈ O, ¬orderedSchurFailureTuple W P r T (F y)) :
    differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot j) 96)
      (n-(pencilTestDim 96 n+1)) := by
  refine original_high_cover_of_ordered_escape W C T mono same
    (d := n-(pencilTestDim 96 n+1)) (J := 13603*(Nat.sqrt n+1)) (rank := 97*n/100)
    (G := 64) (low := 96) (cap := 2*(Nat.sqrt n+1)) P j
    ?_ (square.trans dimX.symm) sym ?_ double floor ?_ thin escape
  · rwa [dimX]
  · simpa only [dimX] using single
  · intro r _ cap
    simpa only [dimX] using original_64_ordered_fees tail topology r cap

private theorem graphFrameInjective {K H Y : Type*} (e : K × H → Y) (he : Injective e) (g : K → H) :
    Injective (fun x => e (x,g x)) :=
  fun _ _ h => congrArg Prod.fst (he h)

end Tuples
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
