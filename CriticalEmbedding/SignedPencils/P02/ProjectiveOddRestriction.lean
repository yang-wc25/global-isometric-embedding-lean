import CriticalEmbedding.SignedPencils.P02.ActualPencilGapAnnihilators
import CriticalEmbedding.SignedPencils.P02.StableSignSymbol
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Restriction of the test-plane sign line to the odd projective subspace

An injective real linear map from complex m-space to the real test plane
gives an odd map of spheres by normalization. On the quotient, the
pullback of the line-supported operator bundle is the complex span of
the sphere representative. This compares the gap calculation to the
actual sign line used for the equivariant operator symbol.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Metric FiniteProjectorBundle InnerProductSpace

variable {H : Type} {V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def oddDescend {Z : Type*} (f : sphere (0 : H) 1 → Z)
    (he : ∀ u, f (-u) = f u) : ProjectiveTestPlane H → Z :=
  Quotient.lift f (by
    rintro u v (rfl|rfl)
    · rfl
    · exact he v)

private theorem continuous_oddDescend {Z : Type*} [TopologicalSpace Z] (f : sphere (0 : H) 1 → Z)
    (he : ∀ u, f (-u) = f u) (hf : Continuous f) : Continuous (oddDescend f he) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr hf

def oddProjectiveRestriction (s : sphere (0 : H) 1 → sphere (0 : V) 1)
    (hs : ∀ z, s (-z) = -s z) : ProjectiveTestPlane H → ProjectiveTestPlane V :=
  Quotient.map s (by
    rintro u v (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (hs v))

theorem continuous_oddProjectiveRestriction (s : sphere (0 : H) 1 → sphere (0 : V) 1)
    (hs : ∀ z, s (-z) = -s z) (hc : Continuous s) :
    Continuous (oddProjectiveRestriction s hs) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp hc)

section SphereFrame

variable (s : sphere (0 : H) 1 → sphere (0 : V) 1)
  (hs : ∀ z, s (-z) = -s z) (hc : Continuous s)

private def signComparisonForward (z : sphere (0 : H) 1) :
    ComplexCoordinates (V →L[ℝ] ℝ) →L[ℂ] H :=
  (ContinuousLinearMap.toSpanSingleton ℂ z.val).comp (signLineEvaluate (s z).val)

private def signComparisonBackward (z : sphere (0 : H) 1) :
    H →L[ℂ] ComplexCoordinates (V →L[ℝ] ℝ) :=
  (signLineInsert (s z).val).comp (innerSL ℂ z.val)

include hs in
private theorem signComparisonForward_even (z : sphere (0 : H) 1) :
    signComparisonForward s (-z) = signComparisonForward s z := by
  apply ContinuousLinearMap.ext
  intro w
  change signLineEvaluate (s (-z)).val w • (-z.val) = signLineEvaluate (s z).val w • z.val
  rw [hs]
  simp [signLineEvaluate_neg]

include hs in
private theorem signComparisonBackward_even (z : sphere (0 : H) 1) :
    signComparisonBackward s (-z) = signComparisonBackward s z := by
  apply ContinuousLinearMap.ext
  intro w
  change signLineInsert (s (-z)).val (inner ℂ (-z.val) w) = signLineInsert (s z).val (inner ℂ z.val w)
  rw [hs]
  simp [signLineInsert_neg]

private theorem signComparisonForward_apply (z : sphere (0 : H) 1)
    (w : ComplexCoordinates (V →L[ℝ] ℝ)) :
    signComparisonForward s z w=signLineEvaluate (s z).val w • z.val := by
  rw [signComparisonForward,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]

private theorem signComparisonBackward_apply (z : sphere (0 : H) 1) (w : H) :
    signComparisonBackward s z w=signLineInsert (s z).val (inner ℂ z.val w) := by
  rw [signComparisonBackward,ContinuousLinearMap.comp_apply,innerSL_apply_apply]

private theorem eval_insert_scalar (u : sphere (0 : V) 1) (t : ℂ) :
    signLineEvaluate u.val (signLineInsert u.val t)=t :=
  DFunLike.congr_fun (signLineEvaluate_insert u) t

private theorem inner_self_frame (z : sphere (0 : H) 1) (a : ℂ) :
    inner ℂ z.val (a • z.val)=a := by simp [inner_smul_right]

private theorem signComparison_square (z : sphere (0 : H) 1) :
    (signComparisonBackward s z).comp (signComparisonForward s z) =
      complexifyMap (tensorLineProjector (s z).val (1 : ℝ →L[ℝ] ℝ)).toLinearMap ∧
    (signComparisonForward s z).comp (signComparisonBackward s z) = rankOne ℂ z.val z.val := by
  constructor
  · apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply,signComparisonBackward_apply,signComparisonForward_apply,inner_self_frame]
    exact DFunLike.congr_fun (signLineInsert_evaluate (s z)) w
  · apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply,signComparisonForward_apply,signComparisonBackward_apply,
      eval_insert_scalar,rankOne_apply]

private theorem signComparison_support (z : sphere (0 : H) 1) :
    (signComparisonForward s z).comp
      (complexifyMap (tensorLineProjector (s z).val (1 : ℝ →L[ℝ] ℝ)).toLinearMap)=signComparisonForward s z ∧
    (signComparisonBackward s z).comp (rankOne ℂ z.val z.val)=signComparisonBackward s z := by
  constructor
  · apply ContinuousLinearMap.ext
    intro w
    simp only [← signLineInsert_evaluate (s z),ContinuousLinearMap.comp_apply,
      signComparisonForward_apply,eval_insert_scalar]
  · apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply,signComparisonBackward_apply,rankOne_apply,inner_self_frame]

include hc in
private theorem continuous_signComparisonForward : Continuous (signComparisonForward s) := by
  apply continuous_clm_apply.mpr
  intro w
  simp only [signComparisonForward_apply]
  have hline : Continuous (fun z : sphere (0 : H) 1 => signLineEvaluate (s z).val) :=
    (continuous_signLineEvaluate (V := V)).comp (continuous_subtype_val.comp hc)
  exact (hline.clm_apply (continuous_const (y := w))).smul continuous_subtype_val

include hc in
private theorem continuous_signComparisonBackward : Continuous (signComparisonBackward s) := by
  have hline : Continuous (fun z : sphere (0 : H) 1 => signLineInsert (s z).val) :=
    (continuous_signLineInsert (V := V)).comp (continuous_subtype_val.comp hc)
  have hinner : Continuous (fun z : sphere (0 : H) 1 => innerSL ℂ z.val) :=
    (innerSL ℂ (E := H)).continuous.comp continuous_subtype_val
  exact hline.clm_comp hinner

/-- A continuous odd identification of representatives compares both
coordinate models of the sign line, with the correct two-sided support. -/
def oddRestrictionSignIso : Iso
    (complexSignLineOver (oddProjectiveRestriction s hs) (continuous_oddProjectiveRestriction s hs hc))
    (complexTautologicalLine H) := by
  let f : ProjectiveTestPlane H → ComplexCoordinates (V →L[ℝ] ℝ) →L[ℂ] H :=
    oddDescend (signComparisonForward s) (signComparisonForward_even s hs)
  let g : ProjectiveTestPlane H → H →L[ℂ] ComplexCoordinates (V →L[ℝ] ℝ) :=
    oddDescend (signComparisonBackward s) (signComparisonBackward_even s hs)
  have hf : Continuous f := continuous_oddDescend _ _ (continuous_signComparisonForward s hc)
  have hg : Continuous g := continuous_oddDescend _ _ (continuous_signComparisonBackward s hc)
  refine
    { forward := f
      backward := g
      continuous_forward := hf
      continuous_backward := hg
      left_inv := ?_
      right_inv := ?_
      source_support := ?_
      target_support := ?_ }
  · intro x
    induction x using Quotient.inductionOn with | _ z => exact (signComparison_square s z).1
  · intro x
    induction x using Quotient.inductionOn with | _ z => exact (signComparison_square s z).2
  · intro x
    induction x using Quotient.inductionOn with | _ z => exact (signComparison_support s z).1
  · intro x
    induction x using Quotient.inductionOn with | _ z => exact (signComparison_support s z).2

end SphereFrame

private theorem linearImage_ne_zero (f : H →ₗ[ℝ] V) (hf : Function.Injective f)
    (z : sphere (0 : H) 1) : f z.val ≠ 0 :=
  fun hz => ne_zero_of_mem_unit_sphere z (hf (hz.trans f.map_zero.symm))

def normalizedSphereInjection (f : H →ₗ[ℝ] V) (hf : Function.Injective f)
    (z : sphere (0 : H) 1) : sphere (0 : V) 1 :=
  ⟨‖f z.val‖⁻¹ • f z.val, by simp [norm_smul, linearImage_ne_zero f hf z]⟩

theorem normalizedSphereInjection_odd (f : H →ₗ[ℝ] V) (hf : Function.Injective f)
    (z : sphere (0 : H) 1) : normalizedSphereInjection f hf (-z) = -normalizedSphereInjection f hf z := by
  apply Subtype.ext
  simp [normalizedSphereInjection]

theorem continuous_normalizedSphereInjection (f : H →ₗ[ℝ] V) (hf : Function.Injective f) :
    Continuous (normalizedSphereInjection f hf) := by
  have h : Continuous (fun z : sphere (0 : H) 1 => f z.val) :=
    f.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact ((h.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (linearImage_ne_zero f hf z))).smul h).subtype_mk _

/-- Restrict an actual annihilator of the real test-plane sign line to
the complex-sphere projective model. The only room used is the inequality
between the two real vector dimensions. -/
theorem restrict_projective_annihilator {N : ℕ} (hr : finrank ℝ H ≤ finrank ℝ V)
    (hann : N • (kClass (complexSignLineOver
      (id : ProjectiveTestPlane V → ProjectiveTestPlane V) continuous_id) - 1) = 0) :
    N • (kClass (complexTautologicalLine H) - kClass (trivial (B := ProjectiveTestPlane H) ℂ)) = 0 := by
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hr
  let s := normalizedSphereInjection f hf
  let hs := normalizedSphereInjection_odd f hf
  let hc := continuous_normalizedSphereInjection f hf
  let t := oddProjectiveRestriction s hs
  let ht := continuous_oddProjectiveRestriction s hs hc
  let L := complexSignLineOver (id : ProjectiveTestPlane V → ProjectiveTestPlane V) continuous_id
  let I := trivial (B := ProjectiveTestPlane V) ℂ
  have h : N • kClass L = N • kClass I := by
    change N • kClass L = N • kClass (trivial (B := ProjectiveTestPlane V) ℂ)
    rw [kClass_trivial_complex]
    exact sub_eq_zero.mp (by simpa only [smul_sub, L] using hann)
  have hr' := pullback_nsmul_kClass_eq L I t ht N h
  change N • kClass (complexSignLineOver t ht) = N • kClass (trivial (B := ProjectiveTestPlane H) ℂ) at hr'
  rw [smul_sub]
  apply sub_eq_zero.mpr
  exact (congrArg (fun x => N • x) (kClass_iso (oddRestrictionSignIso s hs hc)).symm).trans hr'

/-- For the plane dimension in the pencil theorem, choose exactly the
sphere of real dimension 2m−1 in the manuscript. -/
theorem pencil_annihilator_on_odd_sphere {d N : ℕ}
    (hann : N • (kClass (complexSignLineOver
      (id : ProjectiveTestPlane (PencilCoordinates (d+1)) → _) continuous_id) - 1) = 0) :
    let H := EuclideanSpace ℂ (Fin ((d+1)/2))
    N • (kClass (complexTautologicalLine H) -
      kClass (trivial (B := ProjectiveTestPlane H) ℂ)) = 0 := by
  apply restrict_projective_annihilator (V := PencilCoordinates (d+1)) _ hann
  rw [finrank_real_of_complex (EuclideanSpace ℂ (Fin ((d+1)/2))),finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  omega

#print axioms oddRestrictionSignIso
#print axioms pencil_annihilator_on_odd_sphere

end CriticalEmbedding.SignedPencils.P02
