import CriticalEmbedding.SignedPencils.P02.TautologicalGapMultiplicity
import CriticalEmbedding.SignedPencils.P02.ProjectorTensor

/-!
# The tensor square of the complexified real sign line

On the covering sphere the real tautological generator changes sign. On
two tensor factors the signs cancel. The evaluation and insertion maps
below descend as actual ambient operators and yield a trivialization
with a continuous inverse on any pullback of the projective line.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Metric FiniteProjectorBundle
open scoped TensorProduct RealInnerProductSpace

universe v

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def scalarCoordinate : ComplexCoordinates ℝ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [ComplexCoordinates])

private theorem complexify_neg {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) :
    complexifyMap (-f) = -complexifyMap f := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := (complexCoordinatesEquiv E).surjective x
  simp [complexifyMap_apply]

/-- The moving complex frame of the chosen real sign line model. -/
def signLineInsert (u : V) : ℂ →L[ℂ] ComplexCoordinates (V →L[ℝ] ℝ) :=
  (complexifyMap (tautologicalEmbed (E := ℝ) u).toLinearMap).comp scalarCoordinate.symm.toContinuousLinearMap

def signLineEvaluate (u : V) : ComplexCoordinates (V →L[ℝ] ℝ) →L[ℂ] ℂ :=
  scalarCoordinate.toContinuousLinearMap.comp
    (complexifyMap (ContinuousLinearMap.apply ℝ ℝ u).toLinearMap)

theorem continuous_signLineInsert : Continuous (signLineInsert (V := V)) :=
  (continuous_complexifyMap.comp
    (InnerProductSpace.rankOne ℝ (E := ℝ) (F := V)).flip.continuous).clm_comp continuous_const

theorem continuous_signLineEvaluate : Continuous (signLineEvaluate (V := V)) :=
  continuous_const.clm_comp (continuous_complexifyMap.comp (ContinuousLinearMap.apply ℝ ℝ).continuous)

theorem signLineInsert_neg (u : V) : signLineInsert (-u) = -signLineInsert u := by
  have h : (tautologicalEmbed (E := ℝ) (-u)).toLinearMap = -(tautologicalEmbed u).toLinearMap := by
    ext t v
    simp [tautologicalEmbed_apply]
  unfold signLineInsert
  rw [h, complexify_neg] <;> rfl

theorem signLineEvaluate_neg (u : V) : signLineEvaluate (-u) = -signLineEvaluate u := by
  have h : (ContinuousLinearMap.apply ℝ ℝ (-u)).toLinearMap =
      -(ContinuousLinearMap.apply ℝ ℝ u).toLinearMap := by
    ext f
    exact f.map_neg u
  unfold signLineEvaluate
  rw [h, complexify_neg]
  ext x
  exact map_neg scalarCoordinate _

private theorem conjugate_split_identity {D N H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (e : D ≃L[ℂ] N)
    (f : D →L[ℂ] H) (g : H →L[ℂ] D) (h : g.comp f=1) :
    (e.toContinuousLinearMap.comp g).comp (f.comp e.symm.toContinuousLinearMap)=1 := by
  ext x
  change e (g (f (e.symm x)))=x
  have hx : g (f (e.symm x))=e.symm x := DFunLike.congr_fun h (e.symm x)
  rw [hx,e.apply_symm_apply]

private theorem cancel_middle_equiv {D N H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (e : D ≃L[ℂ] N)
    (f : D →L[ℂ] H) (g : H →L[ℂ] D) :
    (f.comp e.symm.toContinuousLinearMap).comp (e.toContinuousLinearMap.comp g)=f.comp g := by
  ext x
  change f (e.symm (e (g x)))=f (g x)
  rw [e.symm_apply_apply]

theorem signLineEvaluate_insert (u : sphere (0 : V) 1) :
    (signLineEvaluate u.val).comp (signLineInsert u.val) = 1 := by
  let I := (tautologicalEmbed (E := ℝ) u.val).toLinearMap
  let F := (ContinuousLinearMap.apply ℝ ℝ u.val).toLinearMap
  have h : F.comp I = LinearMap.id := LinearMap.ext (fun t => tautologicalEmbed_unit u t)
  have hmaps : (complexifyMap F).comp (complexifyMap I) = 1 :=
    (complexifyMap_comp F I).symm.trans ((congrArg complexifyMap h).trans complexifyMap_id)
  exact conjugate_split_identity scalarCoordinate (complexifyMap I) (complexifyMap F) hmaps

theorem signLineInsert_evaluate (u : sphere (0 : V) 1) :
    (signLineInsert u.val).comp (signLineEvaluate u.val) =
      complexifyMap (tensorLineProjector u.val (1 : ℝ →L[ℝ] ℝ)).toLinearMap := by
  let I := (tautologicalEmbed (E := ℝ) u.val).toLinearMap
  let F := (ContinuousLinearMap.apply ℝ ℝ u.val).toLinearMap
  have h : I.comp F = (tensorLineProjector u.val (1 : ℝ →L[ℝ] ℝ)).toLinearMap := rfl
  have hh := (complexifyMap_comp I F).symm.trans (congrArg complexifyMap h)
  exact (cancel_middle_equiv scalarCoordinate (complexifyMap I) (complexifyMap F)).trans hh

private def descent {H : Type*} (F : sphere (0 : V) 1 → H)
    (hn : ∀ u, F (-u) = F u) : ProjectiveTestPlane V → H :=
  Quotient.lift F (by
    rintro u v (rfl | rfl)
    · rfl
    · exact hn v)

private theorem continuous_descent {H : Type*} [TopologicalSpace H] (F : sphere (0 : V) 1 → H)
    (hn : ∀ u, F (-u) = F u) (h : Continuous F) : Continuous (descent F hn) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr h

private def multiplyScalars : TensorCoordinates ℂ ℂ ≃L[ℂ] ℂ :=
  ((tensorModelEquiv ℂ ℂ).symm.trans (TensorProduct.lid ℂ ℂ)).toContinuousLinearEquiv

private theorem tensorOperator_neg_neg {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (S : E →L[ℂ] F) : tensorOperator (-S) (-S) = tensorOperator S S := by
  apply tensorModel_ext
  intro x y
  simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

private def signPairForward (u : sphere (0 : V) 1) :=
  multiplyScalars.toContinuousLinearMap.comp (tensorOperator (signLineEvaluate u.val) (signLineEvaluate u.val))

private def signPairBackward (u : sphere (0 : V) 1) :=
  (tensorOperator (signLineInsert u.val) (signLineInsert u.val)).comp multiplyScalars.symm.toContinuousLinearMap

private theorem signPairForward_even (u : sphere (0 : V) 1) : signPairForward (-u) = signPairForward u := by
  simp [signPairForward, signLineEvaluate_neg, tensorOperator_neg_neg]

private theorem signPairBackward_even (u : sphere (0 : V) 1) : signPairBackward (-u) = signPairBackward u := by
  simp [signPairBackward, signLineInsert_neg, tensorOperator_neg_neg]

private theorem signPair_right (u : sphere (0 : V) 1) :
    (signPairForward u).comp (signPairBackward u) = 1 := by
  let d := signLineEvaluate u.val
  let j := signLineInsert u.val
  have h : (tensorOperator d d).comp (tensorOperator j j) = 1 := by
    rw [tensorOperator_comp,signLineEvaluate_insert,tensorOperator_id]
  exact conjugate_split_identity multiplyScalars (tensorOperator j j) (tensorOperator d d) h

private theorem signPair_left (u : sphere (0 : V) 1) :
    (signPairBackward u).comp (signPairForward u) =
      tensorOperator (complexifyMap (tensorLineProjector u.val (1 : ℝ →L[ℝ] ℝ)).toLinearMap)
        (complexifyMap (tensorLineProjector u.val (1 : ℝ →L[ℝ] ℝ)).toLinearMap) := by
  let j := signLineInsert u.val
  let d := signLineEvaluate u.val
  let P := complexifyMap (tensorLineProjector u.val (1 : ℝ →L[ℝ] ℝ)).toLinearMap
  have h : (tensorOperator j j).comp (tensorOperator d d) = tensorOperator P P := by
    rw [tensorOperator_comp,signLineInsert_evaluate]
  exact (cancel_middle_equiv multiplyScalars (tensorOperator j j) (tensorOperator d d)).trans h

/-- The two signs cancel to give an actual complex trivialization over
an arbitrary continuous projective parameter map. -/
def signLineSquareIso {B : Type*} [TopologicalSpace B] (t : B → ProjectiveTestPlane V)
    (ht : Continuous t) : Iso ((complexSignLineOver t ht).tensor (complexSignLineOver t ht)) (trivial ℂ) := by
  let L := complexSignLineOver t ht
  let X := L.tensor L
  let d := descent (V := V) signPairForward signPairForward_even
  let j := descent (V := V) signPairBackward signPairBackward_even
  have hd : Continuous d := continuous_descent _ _ (continuous_const.clm_comp
    (continuous_tensorOperator (continuous_signLineEvaluate.comp continuous_subtype_val)
      (continuous_signLineEvaluate.comp continuous_subtype_val)))
  have hj : Continuous j := continuous_descent _ _ ((continuous_tensorOperator
    (continuous_signLineInsert.comp continuous_subtype_val)
    (continuous_signLineInsert.comp continuous_subtype_val)).clm_comp continuous_const)
  have hl (b : B) : (j (t b)).comp (d (t b)) = X.projection b := by
    change (j (t b)).comp (d (t b)) = tensorOperator
      (complexifyMap (projectiveTensorProjector (1 : ℝ →L[ℝ] ℝ) (t b)).toLinearMap)
      (complexifyMap (projectiveTensorProjector (1 : ℝ →L[ℝ] ℝ) (t b)).toLinearMap)
    generalize t b = x
    induction x using Quotient.inductionOn with | _ u => exact signPair_left u
  have hr (x : ProjectiveTestPlane V) : (d x).comp (j x) = 1 := by
    induction x using Quotient.inductionOn with | _ u => exact signPair_right u
  refine
    { forward := fun b => d (t b)
      backward := fun b => j (t b)
      continuous_forward := hd.comp ht
      continuous_backward := hj.comp ht
      left_inv := hl
      right_inv := fun b => hr (t b)
      target_support := fun _ => rfl
      source_support := fun b => ?_ }
  apply ContinuousLinearMap.ext
  intro x
  have hx := DFunLike.congr_fun (hl b) x
  exact (congrArg (d (t b)) hx.symm).trans (DFunLike.congr_fun (hr (t b)) (d (t b) x))

theorem signLineOver_rank {B : Type*} [TopologicalSpace B] (t : B → ProjectiveTestPlane V)
    (ht : Continuous t) (b : B) : finrank ℂ ((complexSignLineOver t ht).projection b).range = 1 := by
  change finrank ℂ (complexifyMap (projectiveTensorProjector (1 : ℝ →L[ℝ] ℝ) (t b)).toLinearMap).range = 1
  rw [complexifyMap_rank]
  generalize t b = x
  induction x using Quotient.inductionOn with | _ u =>
  change finrank ℝ (tensorLineProjector u.val (1 : ℝ →L[ℝ] ℝ)).toLinearMap.range = 1
  rw [← (tensorLineRangeEquiv u (1 : ℝ →L[ℝ] ℝ)).finrank_eq]
  change finrank ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ).range = 1
  rw [LinearMap.range_eq_top.mpr Function.surjective_id,finrank_top,Module.finrank_self]

#print axioms signLineSquareIso
#print axioms signLineOver_rank

end CriticalEmbedding.SignedPencils.P02
