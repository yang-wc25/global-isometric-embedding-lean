import CriticalEmbedding.Coefficients.NativeOriginalCubicElection
import CriticalEmbedding.SignedPencils.P03.CompactSchurWitnessCover
import CriticalEmbedding.SignedPencils.P03.SchurMarkedDimension

/-! # Restricted Schur equations with a varying material register

The register basis at the center is continued using linear combinations
of the same funded labels. Its continuation stays in the new register
at every other mark, including marks of larger register dimension.
The ordered frame takes values in the full space of bilinear forms, so
the held subspace itself may vary away from the center.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Register

variable {X B «ι» : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [Fintype «ι»]
  (β : B → «ι» → X) (s₀ : B)
set_option quotPrecheck false
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (β s))

private theorem center_register_weights (h : Fin (finrank ℝ (Reg s₀))) :
    ∃ w : «ι» → ℝ,∑ i,w i • β s₀ i=(finBasis ℝ (Reg s₀) h : X) := by
  have member : (finBasis ℝ (Reg s₀) h : X) ∈ (Fintype.linearCombination ℝ (β s₀)).range := by
    rw [Fintype.range_linearCombination]
    exact (finBasis ℝ (Reg s₀) h).property
  obtain ⟨w,hw⟩ := member
  exact ⟨w,by simpa only [Fintype.linearCombination_apply] using hw⟩

/-- Each axis has fixed coefficients in the original finite label list. -/
def materialSchurAxes (s : B) (h : Fin (finrank ℝ (Reg s₀))) : X :=
  ∑ i,(center_register_weights β s₀ h).choose i • β s i

theorem materialSchurAxes_center (h : Fin (finrank ℝ (Reg s₀))) :
    materialSchurAxes β s₀ s₀ h=(finBasis ℝ (Reg s₀) h : X) :=
  (center_register_weights β s₀ h).choose_spec

theorem materialSchurAxes_mem (s : B) (h : Fin (finrank ℝ (Reg s₀))) :
    materialSchurAxes β s₀ s h∈Reg s :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem materialSchurAxes_smooth {U : Set B} (sm : ∀ i,ContDiffOn ℝ ∞ (fun s => β s i) U)
    (h : Fin (finrank ℝ (Reg s₀))) : ContDiffOn ℝ ∞ (fun s => materialSchurAxes β s₀ s h) U :=
  ContDiffOn.sum fun i _ => contDiffOn_const.smul (sm i)

end Register

section Equations

variable {K X : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {G r p : ℕ}

abbrev MaterialSchurReading (K X : Type*) [AddCommGroup K] [Module ℝ K]
    [AddCommGroup X] [Module ℝ X] := K →ₗ[ℝ] X →ₗ[ℝ] ℝ

/-- The center pencils stay fixed in the denominators. The evaluated
direction and the register readings both use the current held space. -/
def materialJointSchurEquations (Q : Fin G → MaterialSchurReading K X)
    (L : (i : Fin G) → Basis (Fin r) ℝ (Q i).ker)
    (R : (i : Fin G) → Basis (Fin r) ℝ (Q i).flip.ker)
    (F : Fin G → MaterialSchurReading K X) (A : Fin p → MaterialSchurReading K X)
    (Λ : SchurNormalArray G r) : SchurNormalArray G r × (Fin G → Fin p → ℝ) :=
  (fun i a t => continuedSchurFrameReading (Q i) (F i) (F i) (L i a) (R i t),
    fun i h => ∑ a,∑ t,Λ i a t * continuedSchurFrameReading (Q i) (F i) (A h) (L i a) (R i t))

open scoped Matrix.Norms.Elementwise
theorem materialJointSchurEquations_smoothAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : Fin G → MaterialSchurReading K X)
    (L : (i : Fin G) → Basis (Fin r) ℝ (Q i).ker)
    (R : (i : Fin G) → Basis (Fin r) ℝ (Q i).flip.ker)
    (F : Z → Fin G → MaterialSchurReading K X) (A : Z → Fin p → MaterialSchurReading K X)
    (Λ : Z → SchurNormalArray G r) (z : Z)
    (sF : ∀ i,ContDiffAt ℝ ∞ (fun x => cubicKernelCoordinatesEquiv _ (F x i)) z)
    (sA : ∀ h,ContDiffAt ℝ ∞ (fun x => cubicKernelCoordinatesEquiv _ (A x h)) z)
    (sΛ : ∀ i a t,ContDiffAt ℝ ∞ (fun x => Λ x i a t) z)
    (pivot : ∀ i,schurFramePivot (Q i) (F z i)) :
    ContDiffAt ℝ ∞ (fun x => materialJointSchurEquations Q L R (F x) (A x) (Λ x)) z := by
  have one (i : Fin G) (a t : Fin r) (H : Z → MaterialSchurReading K X)
      (sm : ContDiffAt ℝ ∞ (fun x => cubicKernelCoordinatesEquiv _ (H x)) z) :=
    continuedSchurFrameReading_contDiffAt_pivot z (Q i) (fun x => F x i) H (sF i) sm (pivot i) (L i a) (R i t)
  apply ContDiffAt.prodMk
  · letI : ∀ _ : Fin G, NormedSpace ℝ (Matrix (Fin r) (Fin r) ℝ) :=
      fun _ => Matrix.normedSpace
    exact (contDiffAt_pi (F' := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)).mpr fun i =>
      (contDiffAt_pi (F' := fun _ : Fin r => Fin r → ℝ)).mpr fun a =>
        (contDiffAt_pi (F' := fun _ : Fin r => ℝ)).mpr fun t =>
          one i a t _ (sF i)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun h => ContDiffAt.sum fun a _ =>
      ContDiffAt.sum fun t _ => (sΛ i a t).mul (one i a t _ (sA h))

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance movingReadFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- A genuine failure of the current register on every direction has
a common unit witness satisfying the smoothly continued equations.
The center pencils may come from an entirely different held space. -/
theorem original_moving_schur_witness (P : Submodule ℝ X) (T : K →ₗ[ℝ] W)
    (v : Fin G → X) (axis : Fin p → X) (inside : ∀ j,axis j∈P)
    (Q : Fin G → MaterialSchurReading K X)
    (L : (i : Fin G) → Basis (Fin r) ℝ (Q i).ker)
    (R : (i : Fin G) → Basis (Fin r) ℝ (Q i).flip.ker)
    (pivot : ∀ i,schurFramePivot (Q i) (framedSchurForm W T (v i)))
    (left : ∀ i,finrank ℝ (framedSchurForm W T (v i)).ker=finrank ℝ (Q i).ker)
    (right : ∀ i,finrank ℝ (framedSchurForm W T (v i)).flip.ker=finrank ℝ (Q i).flip.ker)
    (sym : ∀ S : W,∀ x y : X,S.val x y=S.val y x)
    (fail : ∀ i,¬Surjective (framedSchurNormal W P T (v i))) :
    ∃ Λ∈normalizedSchurWitnesses G r,materialJointSchurEquations Q L R
      (fun i => framedSchurForm W T (v i)) (fun h => framedSchurForm W T (axis h)) Λ=0 := by
  let F := fun i => framedSchurForm W T (v i)
  let eL := fun i => algebraicSchurKernelEquiv (Q i) (F i) (pivot i) (left i)
  let eR := fun i => algebraicSchurKernelEquiv (Q i).flip (F i).flip
    ⟨(pivot i).2,(pivot i).1⟩ (right i)
  let L' := fun i => (L i).map (eL i)
  let R' := fun i => (R i).map (eR i)
  choose Λ ne zero using fun i => framedSchurFailure_equation W P T (v i) (L' i) (R' i) sym (fail i)
  let Λ' := fun i => ‖Λ i‖⁻¹ • Λ i
  refine ⟨Λ',normalizeSchurWitnesses_mem Λ ne,?_⟩
  have read (i : Fin G) (a t : Fin r) (H : MaterialSchurReading K X) :
      continuedSchurFrameReading (Q i) (F i) H (L i a) (R i t)=H (L' i a) (R' i t) :=
    continuedSchurFrameReading_at_equal_rank _ _ _ (pivot i) (left i) (right i) _ _
  apply Prod.ext
  · ext i a t
    change continuedSchurFrameReading (Q i) (F i) (F i) (L i a) (R i t)=0
    rw [read]
    exact DFunLike.congr_fun (L' i a).property (R' i t : X)
  · ext i h
    let z : P := ⟨axis h,inside h⟩
    change (∑ a,∑ t,Λ' i a t * continuedSchurFrameReading (Q i) (F i)
      (framedSchurForm W T (axis h)) (L i a) (R i t))=0
    calc
      _ = ∑ a,∑ t,‖Λ i‖⁻¹ * (Λ i a t * (T (L' i a) : LinearMap.BilinForm ℝ X) z (R' i t)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro t _
        rw [read]
        exact mul_assoc _ _ _
      _ = 0 := by simp only [←Finset.mul_sum,zero i z,mul_zero]

end Equations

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

private local instance movingFrozenBilinGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))
private local instance movingFrozenBilinFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private theorem rankAlongMap {U V Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : V → Y) (f : U → V) (z : U)
    (outer : DifferentiableAt ℝ F (f z)) (inner : DifferentiableAt ℝ f z) :
    finrank ℝ (fderiv ℝ (F ∘ f) z).range ≤ finrank ℝ (fderiv ℝ F (f z)).range := by
  have chain := fderiv_comp z outer inner
  exact (congrArg (fun L : U →L[ℝ] Y => finrank ℝ L.range) chain).le.trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

private theorem schurEvaluateAt {Z A X : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Z → A →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) {z : Z} (d : ContDiffAt ℝ ∞ F z)
    (a : A) (x y : X) : ContDiffAt ℝ ∞ (fun t => F t a x y) z :=
  ((d.clm_apply (contDiffAt_const (c := a))).clm_apply
    (contDiffAt_const (c := x))).clm_apply (contDiffAt_const (c := y))

section Frozen
open scoped Matrix.Norms.Elementwise

variable {X B E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [AddCommGroup E] [Module ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance movingFrozenFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) {G r : ℕ}
  (u : Fin G → X) (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))
  (embed : B → W →ₗ[ℝ] LinearMap.BilinForm ℝ X) (axis : B → Fin (finrank ℝ P) → X)

private abbrev Shape := C.ker →ₗ[ℝ] W
private abbrev Source := B × JointSource (G := G) (r := r) W C

def markedFrameSchurReading (s : B) (T : Shape W C) (v : X) : MaterialSchurReading C.ker X :=
  ((embed s).flip v).comp T

/-- The right sides are the moving bilinear evaluations themselves.
At the reference mark the equations coincide on the entire ordered
frame space with the original Jacobian model. -/
def markedFrameSchurEquations (z : Source (B := B) (G := G) (r := r) W C) :=
  let T := (cubicKernelCoordinatesEquiv (Shape W C)).symm z.2.1
  let v := fun i => (cubicKernelCoordinatesEquiv X).symm (z.2.2.1 i)
  materialJointSchurEquations (fun i => (kernelForm W C).flip (u i)) L R
    (fun i => markedFrameSchurReading W C embed z.1 T (v i))
    (fun h => markedFrameSchurReading W C embed z.1 T (axis z.1 h)) z.2.2.2

theorem markedFrameSchurReading_smoothAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Z → B) (T : Z → Shape W C) (v : Z → X) (z : Z)
    (se : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (embed (s y))) z)
    (st : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (T y)) z)
    (sv : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (v y)) z) :
    ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _
      (markedFrameSchurReading W C embed (s y) (T y) (v y))) z := by
  apply coord_map_of_basis
  intro i
  let a := finBasis ℝ C.ker i
  let b := fun y => T y a
  have sb := coord_map_apply T (fun _ => a) z st contDiffAt_const
  have sf := coord_map_apply (A := ↥W) (B := X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (fun y => embed (s y)) b z se sb
  exact coord_map_apply (A := X) (B := X →ₗ[ℝ] ℝ)
    (fun y => embed (s y) (b y)) v z sf sv

theorem markedFrameSchurEquations_smoothAt (z : Source (B := B) (G := G) (r := r) W C)
    (se : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (embed y)) z.1)
    (sa : ∀ h,ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (axis y h)) z.1)
    (pivot : ∀ i,schurFramePivot ((kernelForm W C).flip (u i))
      (markedFrameSchurReading W C embed z.1 ((cubicKernelCoordinatesEquiv _).symm z.2.1)
        ((cubicKernelCoordinatesEquiv _).symm (z.2.2.1 i)))) :
    ContDiffAt ℝ ∞ (markedFrameSchurEquations W C P u L R embed axis) z := by
  let S := Source (B := B) (G := G) (r := r) W C
  let T := fun w : S => (cubicKernelCoordinatesEquiv (Shape W C)).symm w.2.1
  let v := fun (w : S) (i : Fin G) => (cubicKernelCoordinatesEquiv X).symm (w.2.2.1 i)
  have st : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (T w)) z := by
    simp only [T,LinearEquiv.apply_symm_apply]
    exact contDiffAt_fst.comp z contDiffAt_snd
  have sv (i) : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (v w i)) z := by
    simp only [v,LinearEquiv.apply_symm_apply]
    fun_prop
  apply materialJointSchurEquations_smoothAt
  · exact fun i => markedFrameSchurReading_smoothAt W C embed Prod.fst T (fun w => v w i) z
      (se.comp z contDiffAt_fst) st (sv i)
  · exact fun h => markedFrameSchurReading_smoothAt W C embed Prod.fst T (fun w => axis w.1 h) z
      (se.comp z contDiffAt_fst) st ((sa h).comp z contDiffAt_fst)
  · intro i a t
    fun_prop
  · exact pivot

theorem markedFrameSchurEquations_fixed (s : B) (he : embed s=W.subtype)
    (ha : ∀ h,axis s h=(finBasis ℝ P h : X)) (z : JointSource (G := G) (r := r) W C) :
    markedFrameSchurEquations W C P u L R embed axis (s,z)=movingJointSchurEquations W C P u L R z := by
  unfold markedFrameSchurEquations materialJointSchurEquations markedFrameSchurReading
  simp only [he,ha]
  rfl

/-- The derivative rank is estimated on the moving ambient space by
embedding the full original joint frame, direction and witness space
at a single fixed mark. The derivative in mark directions is free. -/
theorem markedFrameSchurEquations_rank (s : B) (he : embed s=W.subtype) (ha : ∀ h,axis s h=(finBasis ℝ P h : X))
    (se : ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (embed y)) s)
    (sa : ∀ h,ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (axis y h)) s)
    (Λ : SchurNormalArray G r) (sym : ∀ Q : W,∀ x y : X,Q.val x y=Q.val y x)
    (indL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (indR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (pos : 1≤finrank ℝ X)
    (radial : ∀ i,u i∉rightAt W C (u i)) (ne : ∀ i,Λ i≠0) (J : ℕ)
    (double : ∀ x y : X,LinearIndependent ℝ ![x,y] → finrank ℝ (schurDoubleStressKernel W x y)≤J) :
    G*r*r+G*(finrank ℝ P-(J+G*r+1))≤finrank ℝ (fderiv ℝ
      (markedFrameSchurEquations W C P u L R embed axis) (s,jointOrigin W C u Λ)).range := by
  let z := jointOrigin W C u Λ
  let F := markedFrameSchurEquations W C P u L R embed axis
  let f := fun x : JointSource (G := G) (r := r) W C => (s,x)
  have sm : ContDiffAt ℝ ∞ F (s,z) := by
    apply markedFrameSchurEquations_smoothAt W C P u L R embed axis (s,z) se sa
    intro i
    change schurFramePivot ((kernelForm W C).flip (u i)) (markedFrameSchurReading W C embed s
      ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ C.ker.subtype))
      ((cubicKernelCoordinatesEquiv X).symm (cubicKernelCoordinatesEquiv X (u i))))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    change schurFramePivot _ (((embed s).flip (u i)).comp C.ker.subtype)
    rw [he]
    exact schurFramePivot_self _
  have eq : movingJointSchurEquations W C P u L R=F ∘ f :=
    funext fun t => (markedFrameSchurEquations_fixed W C P u L R embed axis s he ha t).symm
  have ds : DifferentiableAt ℝ f z := (differentiableAt_const s).prodMk differentiableAt_id
  have bound := movingJointSchur_rank W C P u L R Λ sym indL indR dimW pos radial ne J double
  have outer : DifferentiableAt ℝ F (f z) := sm.differentiableAt (by simp)
  rw [eq] at bound
  change G*r*r+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (fderiv ℝ (F ∘ f) z).range at bound
  exact bound.trans (rankAlongMap F f z outer ds)

end Frozen

private theorem schur_embedding_smooth_of_entries
    {Z A X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (F : Z → A →ₗ[ℝ] LinearMap.BilinForm ℝ X) (z : Z)
    (rows : ∀ a x y,ContDiffAt ℝ ∞ (fun t => F t a x y) z) :
    ContDiffAt ℝ ∞ (fun t => cubicKernelCoordinatesEquiv _ (F t)) z := by
  apply coord_map_of_basis
  intro i
  apply coord_map_of_basis
  intro j
  apply coord_map_of_basis
  intro k
  exact (cubicKernelCoordinatesEquiv ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (rows (finBasis ℝ A i) (finBasis ℝ X j) (finBasis ℝ X k))

private theorem schur_register_span
    {X «ι» : Type*} [AddCommGroup X] [Module ℝ X] [Fintype «ι»]
    {n : ℕ} (hn : 1 ≤ n) (U : Submodule ℝ X) (β : «ι» → X)
    (u : «ι» → U) (hu : ∀ i,(u i : X)=β i) (mask : «ι» → ℝ)
    (proper : ∀ S : Submodule ℝ U,S≠⊤ →
      (31*n+9)/10≤(Finset.univ.filter (fun i => mask i≠0 ∧ u i∉S)).card) :
    Submodule.span ℝ (Set.range β)=U := by
  have full : Submodule.span ℝ (Set.range u)=⊤ := by
    by_contra ne
    have count := (show 0 < (31*n+9)/10 from by omega).trans_le (proper _ ne)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp count
    exact (Finset.mem_filter.mp hi).2.2 (Submodule.subset_span ⟨i,rfl⟩)
  have h : U.subtype ∘ u=β := funext hu
  rw [←h,Set.range_comp,← Submodule.map_span,full,Submodule.map_top,Submodule.range_subtype]

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

/-- Read a held form from the center at every material mark using its
same physical primitive. The image is precisely the new held form
space, also when the mark and the registered subspace move together. -/
def MaterialKernelPatch.movingSchurEmbedding (s₀ : Point P) (h₀ : s₀.1∈P.support) (s : Point P) :
    Forms b P s₀ →ₗ[ℝ] LinearMap.BilinForm ℝ Cov :=
  (P.materialForm b s).comp (P.formEquiv b s₀ h₀).symm.toLinearMap

theorem MaterialKernelPatch.movingSchurEmbedding_center (s₀ : Point P) (h₀ : s₀.1∈P.support) :
    P.movingSchurEmbedding b s₀ h₀ s₀=(Forms b P s₀).subtype := by
  ext1 Q
  exact congrArg Subtype.val ((P.formEquiv b s₀ h₀).apply_symm_apply Q)

theorem MaterialKernelPatch.movingSchurEmbedding_range (s₀ : Point P) (h₀ : s₀.1∈P.support) (s : Point P) :
    (P.movingSchurEmbedding b s₀ h₀ s).range=Forms b P s := by
  change ((P.materialForm b s).comp (P.formEquiv b s₀ h₀).symm.toLinearMap).range=(P.materialForm b s).range
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

private local instance schurMapGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) :
    AddCommGroup (W →ₗ[ℝ] LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (W →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance schurMapFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) :
    FiniteDimensional ℝ (W →ₗ[ℝ] LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (W →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance schurSpanFree {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : Submodule ℝ X) : Module.Free ℝ U :=
  Module.Free.of_divisionRing ℝ U

set_option maxHeartbeats 900000 in
theorem MaterialKernelPatch.movingSchurEmbedding_smooth (s₀ : Point P) (h₀ : s₀.1∈P.support)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (s : Point P) (hs : s.1∈P.support) :
    ContDiffAt ℝ ∞ (fun x => cubicKernelCoordinatesEquiv _ (P.movingSchurEmbedding b s₀ h₀ x)) s := by
  obtain ⟨op,sm,_,_,_⟩ := P.cubic_inputs b hf hflag hsite
  have d := sm.contDiffAt (op.mem_nhds (show s∈P.support ×ˢ (univ : Set (Velocities P)) from ⟨hs,mem_univ _⟩))
  refine schur_embedding_smooth_of_entries (P.movingSchurEmbedding b s₀ h₀) s ?_
  intro a x y
  exact schurEvaluateAt (X := Cov) (A := ↥P.domain) (P.cubicOperator b) d
    ((P.formEquiv b s₀ h₀).symm a) x y

/-- The actual span used by the Schur reading has the register size
from the funded count. This identifies that subspace even when a
particular nominated subfamily would lie in a smaller subspace. -/
theorem MaterialKernelPatch.schurRegister_dimension (s : Point P) (reg : P.registerData b s) (hn : 1≤n) :
    finrank ℝ (Reg s)=n/20 ∨ finrank ℝ (Reg s)=n/20-1 := by
  obtain ⟨U,u,hu,size,_,_,_,proper⟩ := reg
  rw [schur_register_span hn U (P.cubicBeta s) u hu (P.cubicMask s) (fun S ne => (proper S ne).1)]
  exact size

include b in
/-- Smooth register test readings at every mark. Fees use the rank at
the reference point; all axes still test real funded directions at a
point where the rank changes. -/
theorem MaterialKernelPatch.registered_schur_axes (s₀ : Point P)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let v := materialSchurAxes P.cubicBeta s₀
    (∀ h,v s₀ h=(finBasis ℝ (Reg s₀) h : Cov)) ∧
      (∀ s h,v s h∈Reg s) ∧ ∀ h,ContDiffOn ℝ ∞ (fun s => v s h) (P.support ×ˢ (univ : Set (Velocities P))) := by
  intro v
  obtain ⟨_,_,sm,_,_⟩ := P.cubic_inputs b hf hflag hsite
  exact ⟨materialSchurAxes_center _ _,materialSchurAxes_mem _ _,materialSchurAxes_smooth _ _ sm⟩

end MaterialPatchProofs

#print axioms original_moving_schur_witness
#print axioms markedFrameSchurEquations_rank
#print axioms MaterialKernelPatch.movingSchurEmbedding_smooth
#print axioms MaterialKernelPatch.schurRegister_dimension
#print axioms MaterialKernelPatch.registered_schur_axes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
