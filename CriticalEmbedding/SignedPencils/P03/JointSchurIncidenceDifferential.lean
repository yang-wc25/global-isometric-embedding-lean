import CriticalEmbedding.SignedPencils.P03.SchurKernelFrameDifferential
import Mathlib.Analysis.Matrix.Normed

/-! # The Jacobian of the joint normal and witness equations

All directions of each material frame are coordinates of a single
linear map. The numerical rank counts the differential of a single
system. Its second component is expressed in the fixed dual of the
tested plane after taking derivatives in finite real coordinates.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology SignedPencilScratch
open scoped ContDiff BigOperators Matrix.Norms.Elementwise

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] {G r : ℕ}
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (P : Submodule ℝ X)
  (u : Fin G → X) (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))
  (Λ : Fin G → Matrix (Fin r) (Fin r) ℝ)

private local instance jointSchurIncidenceWAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private abbrev Shape := C.ker →ₗ[ℝ] W
private abbrev Bil := C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ

private def shapeReading (v : X) : Shape W C →ₗ[ℝ] Bil W C where
  toFun T := (W.subtype.flip v).comp T
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def oldReading (v : X) : Bil W C := (kernelForm W C).flip v

private theorem shapeReading_smooth (v : X) :
    ContDiff ℝ ∞ (fun x : CubicKernelCoordinates (Shape W C) =>
      cubicKernelCoordinatesEquiv (Bil W C) (shapeReading W C v
        ((cubicKernelCoordinatesEquiv (Shape W C)).symm x))) :=
  (((cubicKernelCoordinatesEquiv (Bil W C)).toLinearMap.comp (shapeReading W C v)).comp
    (cubicKernelCoordinatesEquiv (Shape W C)).symm.toLinearMap).toContinuousLinearMap.contDiff

/-- The original directions and matrix witnesses are used also away
from the center, with each nominated left and right basis continued
via its own true Schur graph. -/
def movingSchurFrameEquations (T : Shape W C) (v : Fin G → X) :
    SchurNormalArray G r × (Fin G → Fin (finrank ℝ P) → ℝ) :=
  let Q := fun i => oldReading W C (u i)
  let F := fun i => shapeReading W C (v i) T
  (fun i a t => continuedSchurFrameReading (Q i) (F i) (F i) (L i a) (R i t),
   fun i h => ∑ a, ∑ t, Λ i a t *
     continuedSchurFrameReading (Q i) (F i) (shapeReading W C (finBasis ℝ P h : X) T) (L i a) (R i t))

def jointSchurFrameEquations (T : Shape W C) :=
  movingSchurFrameEquations W C P u L R Λ T u

private def jointCoordinates :
    (SchurNormalArray G r × (Fin G → Module.Dual ℝ P)) ≃ₗ[ℝ]
      (SchurNormalArray G r × (Fin G → Fin (finrank ℝ P) → ℝ)) :=
  (LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.piCongrRight fun _ => ((finBasis ℝ P).constr ℝ).symm)

private def rawSchurEquations (x : CubicKernelCoordinates (Shape W C)) :=
  jointSchurFrameEquations W C P u L R Λ ((cubicKernelCoordinatesEquiv _).symm x)

private def frameCenter : CubicKernelCoordinates (Shape W C) := cubicKernelCoordinatesEquiv _ C.ker.subtype

theorem rawSchurEquations_smoothAt :
    ContDiffAt ℝ ∞ (rawSchurEquations W C P u L R Λ) (frameCenter W C) := by
  let c := frameCenter W C
  let e := cubicKernelCoordinatesEquiv (Shape W C)
  let F (v : X) (x : CubicKernelCoordinates (Shape W C)) := shapeReading W C v (e.symm x)
  have h₀ (v : X) : F v c = oldReading W C v := by
    change shapeReading W C v (e.symm (e C.ker.subtype)) = _
    rw [e.symm_apply_apply]
    rfl
  have h (i : Fin G) (a t : Fin r) (v : X) : ContDiffAt ℝ ∞ (fun x =>
      continuedSchurFrameReading (oldReading W C (u i)) (F (u i) x) (F v x) (L i a) (R i t)) c :=
    continuedSchurFrameReading_contDiffAt c _ _ _ (shapeReading_smooth W C (u i)).contDiffAt
      (shapeReading_smooth W C v).contDiffAt (h₀ (u i)) _ _
  apply ContDiffAt.prodMk
  · letI : ∀ _ : Fin G, NormedSpace ℝ (Matrix (Fin r) (Fin r) ℝ) :=
      fun _ => Matrix.normedSpace
    exact (contDiffAt_pi (F' := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)).mpr fun i =>
      (contDiffAt_pi (F' := fun _ : Fin r => Fin r → ℝ)).mpr fun a =>
        (contDiffAt_pi (F' := fun _ : Fin r => ℝ)).mpr fun t => h i a t (u i)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ContDiffAt.sum fun a _ => ContDiffAt.sum fun t _ => contDiffAt_const.mul (h i a t (finBasis ℝ P j : X))

/-- The actual joint derivative, with its output dual readings restored
to the intrinsic tested plane. -/
def jointSchurFrameJacobian : CubicKernelCoordinates (Shape W C) →ₗ[ℝ]
    (SchurNormalArray G r × (Fin G → Module.Dual ℝ P)) :=
  (jointCoordinates (G := G) (r := r) P).symm.toLinearMap.comp
    (fderiv ℝ (rawSchurEquations W C P u L R Λ) (frameCenter W C)).toLinearMap

private def shapeLine (δ : Shape W C) (t : ℝ) : CubicKernelCoordinates (Shape W C) :=
  frameCenter W C + t • cubicKernelCoordinatesEquiv _ δ

private theorem shapeLine_deriv (δ : Shape W C) :
    HasDerivAt (shapeLine W C δ) (cubicKernelCoordinatesEquiv _ δ) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (frameCenter W C)).add
    ((hasDerivAt_id (0 : ℝ)).smul_const (cubicKernelCoordinatesEquiv _ δ))
  change HasDerivAt (shapeLine W C δ) (0 + (1 : ℝ) • cubicKernelCoordinatesEquiv _ δ) 0 at h
  simpa only [one_smul,zero_add] using h

private theorem shapeLine_eval (δ : Shape W C) (v : X) (t : ℝ) :
    shapeReading W C v ((cubicKernelCoordinatesEquiv _).symm (shapeLine W C δ t)) =
      oldReading W C v + t • shapeReading W C v δ := by
  simp only [shapeLine,frameCenter,map_add,map_smul,LinearEquiv.symm_apply_apply]
  rfl

private theorem jacobian_along (δ : Shape W C) :
    HasDerivAt (fun t : ℝ => rawSchurEquations W C P u L R Λ (shapeLine W C δ t))
      (jointCoordinates P (jointSchurFrameJacobian W C P u L R Λ (cubicKernelCoordinatesEquiv _ δ))) 0 := by
  let f := rawSchurEquations W C P u L R Λ
  have h : DifferentiableAt ℝ f (frameCenter W C) :=
    (rawSchurEquations_smoothAt W C P u L R Λ).differentiableAt (by simp)
  have hc : shapeLine W C δ 0 = frameCenter W C := by simp [shapeLine]
  have hf : HasFDerivAt f (fderiv ℝ f (frameCenter W C)) (shapeLine W C δ 0) := by
    rw [hc]
    exact h.hasFDerivAt
  have hd := hf.comp_hasDerivAt (0 : ℝ) (shapeLine_deriv W C δ)
  let e := jointCoordinates (G := G) (r := r) P
  change HasDerivAt (f ∘ shapeLine W C δ)
    (e (e.symm (fderiv ℝ f (frameCenter W C) (cubicKernelCoordinatesEquiv _ δ)))) 0
  rw [e.apply_symm_apply]
  exact hd

theorem jointSchurFrameJacobian_first (δ : Shape W C) :
    (jointSchurFrameJacobian W C P u L R Λ (cubicKernelCoordinatesEquiv _ δ)).1 =
      normalRowDisplacement W C u L R δ := by
  ext i a t
  let pr : (SchurNormalArray G r × (Fin G → Fin (finrank ℝ P) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj t).comp ((ContinuousLinearMap.proj a).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (SchurNormalArray G r)
      (Fin G → Fin (finrank ℝ P) → ℝ))))
  have hd := pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (jacobian_along W C P u L R Λ δ)
  let Q := oldReading W C (u i)
  let D := shapeReading W C (u i) δ
  have hn := continuedSchurNormal_hasDerivAt Q D (L i a) (R i t)
  have he : (fun s => pr (rawSchurEquations W C P u L R Λ (shapeLine W C δ s))) =
      (fun s => continuedSchurFrameReading Q (Q+s • D) (Q+s • D) (L i a) (R i t)) := by
    funext s
    change continuedSchurFrameReading _ (shapeReading W C (u i) _) (shapeReading W C (u i) _)
      (L i a) (R i t) = _
    rw [shapeLine_eval]
    rfl
  change HasDerivAt (fun s => pr (rawSchurEquations W C P u L R Λ (shapeLine W C δ s))) _ 0 at hd
  rw [he] at hd
  exact hd.unique hn

theorem jointSchurFrameJacobian_witness (δ : Shape W C)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : ∀ q, jointSchurReadings W C u R (δ q) = 0)
    (hl : ∀ i a, (W.subtype.flip (u i)) (δ (schurMarkedLeft W C u L (i,a))) = 0) :
    (jointSchurFrameJacobian W C P u L R Λ (cubicKernelCoordinatesEquiv _ δ)).2 =
      witnessRowDisplacement W C P u L R Λ δ := by
  funext i
  apply (finBasis ℝ P).ext
  intro h
  let v := (finBasis ℝ P h : X)
  let Q := oldReading W C (u i)
  let D := shapeReading W C (u i) δ
  let V := oldReading W C v
  let N := shapeReading W C v δ
  have hD (t : Fin r) : D.flip (R i t) = 0 := by
    ext q
    exact congrFun (hr q) (i,t)
  have heach (a t : Fin r) := continuedSchurWitness_hasDerivAt Q D V N (L i a) (R i t)
    (hl i a) (hD t)
  let f := fun s : ℝ => ∑ a, ∑ t, Λ i a t *
    continuedSchurFrameReading Q (Q+s • D) (V+s • N) (L i a) (R i t)
  have hf : HasDerivAt f (∑ a, ∑ t, Λ i a t * N (L i a) (R i t)) 0 :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun t _ => (heach a t).const_mul _
  let pr : (SchurNormalArray G r × (Fin G → Fin (finrank ℝ P) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj h).comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (SchurNormalArray G r) (Fin G → Fin (finrank ℝ P) → ℝ)))
  have hd := pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (jacobian_along W C P u L R Λ δ)
  have he : (fun s => pr (rawSchurEquations W C P u L R Λ (shapeLine W C δ s))) = f := by
    funext s
    change (∑ a, ∑ t, Λ i a t * continuedSchurFrameReading (oldReading W C (u i))
      (shapeReading W C (u i) ((cubicKernelCoordinatesEquiv _).symm (shapeLine W C δ s)))
      (shapeReading W C v ((cubicKernelCoordinatesEquiv _).symm (shapeLine W C δ s)))
      (L i a) (R i t)) = ∑ a, ∑ t, Λ i a t *
        continuedSchurFrameReading Q (Q+s • D) (V+s • N) (L i a) (R i t)
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    change Λ i a t * continuedSchurFrameReading _ (shapeReading W C (u i) _) (shapeReading W C v _)
      (L i a) (R i t) = _
    rw [shapeLine_eval,shapeLine_eval]
    rfl
  change HasDerivAt (fun s => pr (rawSchurEquations W C P u L R Λ (shapeLine W C δ s))) _ 0 at hd
  rw [he] at hd
  refine (hd.unique hf).trans ?_
  exact (schurWitnessEquation_apply W P (fun a => δ (schurMarkedLeft W C u L (i,a)))
    (rightAt W C (u i)) (R i) (Λ i) (fun a => hsym _) (finBasis ℝ P h)).symm

/-- No rank estimate is required of the physical incidence differential. -/
theorem jointSchurFrameJacobian_budget
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W C (u i)) (hne : ∀ i, Λ i ≠ 0) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J) :
    G*r*r + G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (jointSchurFrameJacobian W C P u L R Λ).range :=
  jointSchurJacobian_dimension_budget W C P u L R Λ (jointSchurFrameJacobian W C P u L R Λ)
    (cubicKernelCoordinatesEquiv _) (jointSchurFrameJacobian_first W C P u L R Λ)
    (fun δ => jointSchurFrameJacobian_witness W C P u L R Λ δ hsym)
    hL hR hW hn hur hne J hdouble

private def rowShapePair : X →ₗ[ℝ] Shape W C →ₗ[ℝ] Bil W C where
  toFun := shapeReading W C
  map_add' x y := by
    ext T q v
    change (T q : LinearMap.BilinForm ℝ X) (x+y) v =
      (T q : LinearMap.BilinForm ℝ X) x v + (T q : LinearMap.BilinForm ℝ X) y v
    exact congrArg (fun f : X →ₗ[ℝ] ℝ => f v) ((T q : LinearMap.BilinForm ℝ X).map_add x y)
  map_smul' c x := by
    ext T q v
    change (T q : LinearMap.BilinForm ℝ X) (c • x) v =
      c • (T q : LinearMap.BilinForm ℝ X) x v
    exact congrArg (fun f : X →ₗ[ℝ] ℝ => f v) ((T q : LinearMap.BilinForm ℝ X).map_smul c x)

abbrev JointSource :=
  CubicKernelCoordinates (Shape W C) × ((Fin G → CubicKernelCoordinates X) × SchurNormalArray G r)

def jointOrigin : JointSource (G := G) (r := r) W C :=
  (frameCenter W C,fun i => cubicKernelCoordinatesEquiv X (u i),Λ)

private def movingPencilAt (z : JointSource (G := G) (r := r) W C) (i : Fin G) : Bil W C :=
  shapeReading W C ((cubicKernelCoordinatesEquiv X).symm (z.2.1 i))
    ((cubicKernelCoordinatesEquiv (Shape W C)).symm z.1)

private theorem movingPencilAt_smooth (i : Fin G) :
    ContDiff ℝ ∞ (fun z : JointSource (G := G) (r := r) W C => cubicKernelCoordinatesEquiv _ (movingPencilAt W C z i)) := by
  let eX := cubicKernelCoordinatesEquiv X
  let eS := cubicKernelCoordinatesEquiv (Shape W C)
  let eB := cubicKernelCoordinatesEquiv (Bil W C)
  let eL : (Shape W C →ₗ[ℝ] Bil W C) ≃ₗ[ℝ]
      (CubicKernelCoordinates (Shape W C) →L[ℝ] CubicKernelCoordinates (Bil W C)) :=
    (eS.arrowCongr eB).trans LinearMap.toContinuousLinearMap
  let T : CubicKernelCoordinates X →L[ℝ]
      (CubicKernelCoordinates (Shape W C) →L[ℝ] CubicKernelCoordinates (Bil W C)) :=
    ((eL.toLinearMap.comp (rowShapePair W C)).comp eX.symm.toLinearMap).toContinuousLinearMap
  have hx : ContDiff ℝ ∞ (fun z : JointSource (G := G) (r := r) W C => z.2.1 i) := by
    fun_prop
  have hT : ContDiff ℝ ∞ (fun z : JointSource (G := G) (r := r) W C => T (z.2.1 i)) :=
    T.contDiff.comp hx
  exact hT.clm_apply
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : JointSource (G := G) (r := r) W C → _))

def movingJointSchurEquations (z : JointSource (G := G) (r := r) W C) :=
  movingSchurFrameEquations W C P u L R z.2.2
    ((cubicKernelCoordinatesEquiv _).symm z.1) (fun i => (cubicKernelCoordinatesEquiv _).symm (z.2.1 i))

def movingJointDomain : Set (JointSource (G := G) (r := r) W C) :=
  ⋂ i, {z | schurFramePivot (oldReading W C (u i)) (movingPencilAt W C z i)}

theorem movingJointDomain_open : IsOpen (movingJointDomain (r := r) W C u) := by
  apply isOpen_iInter_of_finite
  intro i
  have h := (schurFramePivot_isOpen (oldReading W C (u i))).preimage
    (movingPencilAt_smooth (r := r) W C i).continuous
  change IsOpen {z : JointSource (G := G) (r := r) W C |
    schurFramePivot (oldReading W C (u i))
      ((cubicKernelCoordinatesEquiv (Bil W C)).symm
        (cubicKernelCoordinatesEquiv (Bil W C) (movingPencilAt W C z i)))} at h
  simpa only [Set.preimage_setOf_eq,LinearEquiv.symm_apply_apply] using h

theorem movingJointDomain_origin : jointOrigin W C u Λ ∈ movingJointDomain W C u := by
  apply mem_iInter.mpr
  intro i
  change schurFramePivot (oldReading W C (u i)) (shapeReading W C
    ((cubicKernelCoordinatesEquiv X).symm (cubicKernelCoordinatesEquiv X (u i)))
    ((cubicKernelCoordinatesEquiv (Shape W C)).symm (cubicKernelCoordinatesEquiv _ C.ker.subtype)))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact schurFramePivot_self _

theorem movingJointEquations_smooth :
    ContDiffOn ℝ ∞ (movingJointSchurEquations W C P u L R) (movingJointDomain (r := r) W C u) := by
  intro z hz
  have hp (i : Fin G) := mem_iInter.mp hz i
  have h (i : Fin G) (a t : Fin r) (T : JointSource W C → Bil W C)
      (hT : ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (T s)) z) :=
    continuedSchurFrameReading_contDiffAt_pivot z (oldReading W C (u i))
      (fun s => movingPencilAt W C s i) T (movingPencilAt_smooth W C i).contDiffAt hT (hp i) (L i a) (R i t)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.prodMk
  · letI : ∀ _ : Fin G, NormedSpace ℝ (Matrix (Fin r) (Fin r) ℝ) :=
      fun _ => Matrix.normedSpace
    exact (contDiffAt_pi (F' := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)).mpr fun i =>
      (contDiffAt_pi (F' := fun _ : Fin r => Fin r → ℝ)).mpr fun a =>
        (contDiffAt_pi (F' := fun _ : Fin r => ℝ)).mpr fun t =>
          h i a t _ (movingPencilAt_smooth W C i).contDiffAt
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    apply ContDiffAt.sum
    intro a _
    apply ContDiffAt.sum
    intro t _
    have hw : ContDiffAt ℝ ∞ (fun z : JointSource (G := G) (r := r) W C => z.2.2 i a t) z := by
      fun_prop
    exact hw.mul (h i a t _ ((shapeReading_smooth W C (finBasis ℝ P k : X)).comp contDiff_fst).contDiffAt)

private def holdSchurAxes (x : CubicKernelCoordinates (Shape W C)) : JointSource (G := G) (r := r) W C :=
  (x,fun i => cubicKernelCoordinatesEquiv X (u i),Λ)

theorem movingJointSchur_rank
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W C (u i)) (hne : ∀ i, Λ i ≠ 0) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J) :
    G*r*r + G*(finrank ℝ P-(J+G*r+1)) ≤
      finrank ℝ (fderiv ℝ (movingJointSchurEquations W C P u L R) (jointOrigin W C u Λ)).range := by
  let f := movingJointSchurEquations W C P u L R
  let g := holdSchurAxes W C u Λ
  have hc : ContDiffAt ℝ ∞ f (jointOrigin W C u Λ) :=
    (movingJointEquations_smooth W C P u L R).contDiffAt
    ((movingJointDomain_open (r := r) W C u).mem_nhds (movingJointDomain_origin W C u Λ))
  have hg : DifferentiableAt ℝ g (frameCenter W C) :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have he : f ∘ g = rawSchurEquations W C P u L R Λ := by
    funext x
    change movingSchurFrameEquations W C P u L R Λ _ (fun i =>
      (cubicKernelCoordinatesEquiv X).symm (cubicKernelCoordinatesEquiv X (u i))) = _
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  have hr := jointSchurFrameJacobian_budget W C P u L R Λ hsym hL hR hW hn hur hne J hdouble
  change _ ≤ finrank ℝ (((jointCoordinates (G := G) (r := r) P).symm.toLinearMap.comp
    (fderiv ℝ (rawSchurEquations W C P u L R Λ) (frameCenter W C)).toLinearMap).range) at hr
  rw [LinearMap.range_comp,LinearEquiv.finrank_map_eq,← he] at hr
  have hfc : DifferentiableAt ℝ f (g (frameCenter W C)) := hc.differentiableAt (by simp)
  erw [fderiv_comp (frameCenter W C) hfc hg] at hr
  exact hr.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

/-- Read each witness equation in the chosen basis of the tested plane
at the undeformed frame, using the actual material rows. -/
theorem movingJointSchur_center_witness
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (i : Fin G) (k : Fin (finrank ℝ P)) :
    (movingJointSchurEquations W C P u L R (jointOrigin W C u Λ)).2 i k =
      schurWitnessEquation W P (fun a => ((L i a : C.ker) : W)) (rightAt W C (u i)) (R i)
        (Λ i) (finBasis ℝ P k) := by
  rw [schurWitnessEquation_apply W P _ _ _ _ (fun a => hsym _) _]
  change (∑ a, ∑ t, Λ i a t * continuedSchurFrameReading (oldReading W C (u i))
      (movingPencilAt W C (jointOrigin W C u Λ) i)
      (shapeReading W C (finBasis ℝ P k : X) ((cubicKernelCoordinatesEquiv _).symm (frameCenter W C)))
      (L i a) (R i t)) = _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun c : ℝ => Λ i a t * c)
  let Q := oldReading W C (u i)
  let z := jointOrigin W C u Λ
  have hv : movingPencilAt W C z i = Q := by
    simp only [z,jointOrigin,frameCenter,movingPencilAt,LinearEquiv.symm_apply_apply] <;> rfl
  change continuedSchurFrameReading Q (movingPencilAt W C z i)
    (shapeReading W C (finBasis ℝ P k : X) ((cubicKernelCoordinatesEquiv _).symm (frameCenter W C)))
    (L i a) (R i t) = _
  rw [hv]
  refine (continuedSchurFrameReading_fixed Q Q _ (L i a) (R i t)
    (L i a).property (R i t).property).trans ?_
  simp only [frameCenter,LinearEquiv.symm_apply_apply] <;> rfl

/-- One chart covers all nearby zeros in the jointly varying kernel frame,
all G directions and every witness coefficient. Its source cost is
computed from the actual partial differential in the frame coordinate;
the raw direction and witness coordinates include both scale freedoms. -/
theorem movingJointSchur_incidence_chart
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W C (u i)) (hne : ∀ i, Λ i ≠ 0) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J)
    (hbad : ∀ i, schurWitnessEquation W P (fun a => ((L i a : C.ker) : W)) (rightAt W C (u i)) (R i) (Λ i) = 0) :
    ∃ (O : Set (JointSource (G := G) (r := r) W C)) (m : ℕ) (U : Set (Fin m → ℝ))
      (γ : (Fin m → ℝ) → JointSource (G := G) (r := r) W C),
      IsOpen O ∧ jointOrigin W C u Λ ∈ O ∧ IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧
      m+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (Shape W C) + G*finrank ℝ X ∧
      O ∩ (movingJointSchurEquations W C P u L R) ⁻¹' {0} ⊆ γ '' U := by
  let f := movingJointSchurEquations W C P u L R
  let c := jointOrigin W C u Λ
  have hz : f c = 0 := by
    have hv (i) : movingPencilAt W C c i = oldReading W C (u i) := by
      simp only [c,jointOrigin,frameCenter,movingPencilAt,LinearEquiv.symm_apply_apply] <;> rfl
    apply Prod.ext
    · ext i a t
      change continuedSchurFrameReading (oldReading W C (u i))
        (movingPencilAt W C c i) (movingPencilAt W C c i) (L i a) (R i t) = 0
      rw [hv]
      exact (continuedSchurFrameReading_fixed (oldReading W C (u i))
        (oldReading W C (u i)) (oldReading W C (u i)) (L i a) (R i t)
        (L i a).property (R i t).property).trans
        (DFunLike.congr_fun (L i a).property (R i t : X))
    · ext i k
      change (movingJointSchurEquations W C P u L R (jointOrigin W C u Λ)).2 i k = 0
      rw [movingJointSchur_center_witness W C P u L R Λ hsym i k,hbad]
      rfl
  obtain ⟨O,m,U,γ,hO,hc,_,hU,hγ,hm,hcover,_⟩ := exists_actual_rank_zero_chart
    (movingJointDomain (r := r) W C u) (movingJointDomain_open W C u) f
    (movingJointEquations_smooth W C P u L R) c (movingJointDomain_origin W C u Λ) hz
  have hd := movingJointSchur_rank W C P u L R Λ hsym hL hR hW hn hur hne J hdouble
  change G*r*r + G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (fderiv ℝ f c).range at hd
  have hdim : finrank ℝ (JointSource (G := G) (r := r) W C) =
      finrank ℝ (Shape W C) + (G*finrank ℝ X + G*r*r) := by
    have hshape : finrank ℝ (CubicKernelCoordinates (Shape W C)) = finrank ℝ (Shape W C) :=
      (cubicKernelCoordinatesEquiv (Shape W C)).symm.finrank_eq
    have hcoords : finrank ℝ (CubicKernelCoordinates X) = finrank ℝ X :=
      (cubicKernelCoordinatesEquiv X).symm.finrank_eq
    have hm : finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r*r := by
      simpa only [Fintype.card_fin,Module.finrank_self,Nat.mul_one] using
        (Module.finrank_matrix (R := ℝ) (M := ℝ) (Fin r) (Fin r))
    have hnrm : finrank ℝ (SchurNormalArray G r) = G*r*r := by
      calc
        _ = ∑ _ : Fin G, finrank ℝ (Matrix (Fin r) (Fin r) ℝ) :=
          Module.finrank_pi_fintype ℝ (M := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)
        _ = _ := by simp [hm,Nat.mul_assoc]
    have hdirs : finrank ℝ (Fin G → CubicKernelCoordinates X) = G*finrank ℝ X := by
      calc
        _ = ∑ _ : Fin G, finrank ℝ (CubicKernelCoordinates X) :=
          Module.finrank_pi_fintype ℝ (M := fun _ : Fin G => CubicKernelCoordinates X)
        _ = _ := by simp [hcoords]
    change finrank ℝ (CubicKernelCoordinates (Shape W C) ×
      ((Fin G → CubicKernelCoordinates X) × SchurNormalArray G r)) = _
    with_unfolding_all
      rw [Module.finrank_prod,Module.finrank_prod,hshape,hdirs,hnrm]
  rw [hdim] at hm
  have cost : m+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (Shape W C) + G*finrank ℝ X := by
    let rank := finrank ℝ (fderiv ℝ f c).range
    have lower : G*r*r + G*(finrank ℝ P-(J+G*r+1)) ≤ rank := hd
    have total : m+rank = finrank ℝ (Shape W C) + (G*finrank ℝ X+G*r*r) := hm
    omega
  exact ⟨O,m,U,γ,hO,hc,hU,hγ,cost,hcover⟩

end CriticalEmbedding.SignedPencils.P03

