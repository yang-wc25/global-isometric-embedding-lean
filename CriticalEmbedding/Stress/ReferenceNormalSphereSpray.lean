import CriticalEmbedding.Stress.LocalSphereVariations
import CriticalEmbedding.Stress.ReferenceNormalVariations
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # A finite-parameter sphere variation in the actual reference normal spaces

Project one ambient four-column parameter onto the normal space of the same
reference immersion at the current slow point. Remove its Frobenius radial
component along the prescribed coefficient, multiply by a cutoff, and
normalize the resulting affine path. No normal-frame choices enter the formula. -/

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff

private abbrev NSAmbient (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev NSCols (m : ℕ) := NSAmbient 4 →L[ℝ] NSAmbient m

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {N : ℕ} (f : M → NSAmbient N) (π : Y → M) (R χ : Y → ℝ) (A : Y → NSCols N)

/-- A tangent field obtained from a single ambient parameter. -/
def referenceNormalSphereTangent (a : NSCols N) (y : Y) :=
  supportedCoefficientTangent R χ (fun z ↦ (A z).toLinearMap)
    (referenceNormalFourColumns (I := I) f (π y) a).toLinearMap y

/-- The same fixed parameter and time determine all marked readings. -/
def referenceNormalSphereSpray (a : NSCols N) (t : ℝ) (y : Y) :=
  coefficientSpherePath (R y) (A y).toLinearMap
    (referenceNormalSphereTangent (I := I) f π R χ A a y) t

theorem referenceNormalSphereSpray_initial (a : NSCols N) (y : Y) (hr : 0 < R y) :
    referenceNormalSphereSpray (I := I) f π R χ A a 0 y = (A y).toLinearMap :=
  coefficientSpherePath_zero hr _ _

theorem referenceNormalSphereSpray_at_zero_cutoff (a : NSCols N) (t : ℝ) (y : Y)
    (hr : 0 < R y) (hc : χ y = 0) :
    referenceNormalSphereSpray (I := I) f π R χ A a t y = (A y).toLinearMap :=
  supportedCoefficientPath_eq_of_cutoff_zero R χ (fun z ↦ (A z).toLinearMap)
    (referenceNormalFourColumns (I := I) f (π y) a).toLinearMap y hr hc t

theorem referenceNormalSphereSpray_energy (a : NSCols N) (t : ℝ) (y : Y) (hr : 0 < R y)
    (hA : (∑ i : Fin 4, ‖A y (EuclideanSpace.single i 1)‖^2) = (R y)^2) :
    (∑ i : Fin 4,
      ‖referenceNormalSphereSpray (I := I) f π R χ A a t y (EuclideanSpace.single i 1)‖^2)
        = (R y)^2 :=
  supportedCoefficientPath_energy R χ (fun z ↦ (A z).toLinearMap)
    (referenceNormalFourColumns (I := I) f (π y) a).toLinearMap y hr hA t

/-- Every time slice takes values in the actual normal space when the
initial four-column coefficient does. -/
theorem referenceNormalSphereSpray_normal (a : NSCols N) (t : ℝ) (y : Y)
    (hA : ∀ v, A y v ∈ normalSpace (I := I) f (π y)) (u : NSAmbient 4) :
    referenceNormalSphereSpray (I := I) f π R χ A a t y u ∈ normalSpace (I := I) f (π y) := by
  let S := normalSpace (I := I) f (π y)
  have hT : referenceNormalSphereTangent (I := I) f π R χ A a y u ∈ S := by
    exact S.smul_mem _ (S.sub_mem (referenceNormalFourColumns_mem (I := I) f (π y) a u)
      (S.smul_mem _ (hA u)))
  exact S.smul_mem _ (S.add_mem (hA u) (S.smul_mem _ hT))

/-- On the cutoff plateau a prescribed normal-valued Frobenius tangent is the
time derivative, with one fixed ambient parameter valid for every input. -/
theorem referenceNormalSphereSpray_realizes (y : Y) (hr : 0 < R y) (hc : χ y = 1)
    (K : NSAmbient 4 →L[ℝ] normalSpace (I := I) f (π y))
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A y).toLinearMap
      (((normalSpace (I := I) f (π y)).subtypeL.comp K).toLinearMap) = 0) :
    ∃ a : NSCols N, ∀ u, HasDerivAt
      (fun t ↦ referenceNormalSphereSpray (I := I) f π R χ A a t y u) (K u : NSAmbient N) 0 := by
  let a := (normalSpace (I := I) f (π y)).subtypeL.comp K
  have hp : referenceNormalFourColumns (I := I) f (π y) a = a :=
    referenceNormalFourColumns_fixes (I := I) f (π y) K
  have ht : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A y).toLinearMap a.toLinearMap = 0 := hK
  have he : referenceNormalSphereTangent (I := I) f π R χ A a y = a.toLinearMap := by
    unfold referenceNormalSphereTangent
    rw [hp]
    simp only [supportedCoefficientTangent, hc, ht, zero_div, zero_smul, sub_zero, one_smul]
  refine ⟨a, fun u ↦ ?_⟩
  change HasDerivAt (fun t ↦ coefficientSpherePath (R y) (A y).toLinearMap
    (referenceNormalSphereTangent (I := I) f π R χ A a y) t u) (a u) 0
  rw [he]
  exact coefficientSpherePath_hasDerivAt hr (A y).toLinearMap a.toLinearMap u

section Smooth

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

private theorem referenceInner_smooth {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {v w : Y → Z} (hv : ContMDiff IY 𝓘(ℝ, Z) ∞ v) (hw : ContMDiff IY 𝓘(ℝ, Z) ∞ w) :
    ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ ⟪v y, w y⟫_ℝ) :=
  (contDiff_fst.inner ℝ contDiff_snd).comp_contMDiff (hv.prodMk_space hw)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Smoothness with arbitrary smooth time, parameter and slow data on a common
manifold. Taking that manifold to be time × parameter × slow base yields
joint smoothness for the variation. -/
theorem referenceNormalSphereSpray_pullback (hf : ContMDiff I 𝓘(ℝ, NSAmbient N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, NSAmbient N) f x))
    (hπ : ContMDiff IY I ∞ π) (hR : ∀ y, 0 < R y)
    (hRs : ContMDiff IY 𝓘(ℝ) ∞ R) (hχ : ContMDiff IY 𝓘(ℝ) ∞ χ)
    (hAs : ContMDiff IY 𝓘(ℝ, NSCols N) ∞ A)
    (a : Y → NSCols N) (ha : ContMDiff IY 𝓘(ℝ, NSCols N) ∞ a)
    (t : Y → ℝ) (ht : ContMDiff IY 𝓘(ℝ) ∞ t) (u : NSAmbient 4) :
    ContMDiff IY 𝓘(ℝ, NSAmbient N) ∞
      (fun y ↦ referenceNormalSphereSpray (I := I) f π R χ A (a y) (t y) y u) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let P := fun y ↦ referenceNormalFourColumns (I := I) f (π y) (a y)
  let T := fun y ↦ referenceNormalSphereTangent (I := I) f π R χ A (a y) y
  have hP : ContMDiff IY 𝓘(ℝ, NSCols N) ∞ P :=
    referenceNormalFourColumns_pullback f hf hinj π hπ a ha
  have hg : ContMDiff IY 𝓘(ℝ) ∞
      (fun y ↦ coefficientRadial e (A y).toLinearMap (P y).toLinearMap) := by
    change ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ ∑ i, ⟪A y (e i), P y (e i)⟫_ℝ)
    exact ContMDiff.sum fun i _ ↦ referenceInner_smooth
      (hAs.clm_apply (contMDiff_const (c := e i))) (hP.clm_apply contMDiff_const)
  have hT (v : NSAmbient 4) : ContMDiff IY 𝓘(ℝ, NSAmbient N) ∞ (fun y ↦ T y v) := by
    have hd := hg.div₀ (hRs.pow 2) fun y ↦ pow_ne_zero 2 (hR y).ne'
    exact hχ.smul ((hP.clm_apply (contMDiff_const (c := v))).sub
      (hd.smul (hAs.clm_apply contMDiff_const)))
  let q := fun y ↦ columnEnergy (fun i : Fin 4 ↦ T y (EuclideanSpace.single i 1))
  have hq : ContMDiff IY 𝓘(ℝ) ∞ q := by
    change ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ ∑ i : Fin 4, ‖T y (EuclideanSpace.single i 1)‖^2)
    simp only [← real_inner_self_eq_norm_sq]
    exact ContMDiff.sum fun i _ ↦ referenceInner_smooth (hT _) (hT _)
  let d := fun y ↦ (R y)^2 + (t y)^2 * q y
  have hd : ContMDiff IY 𝓘(ℝ) ∞ d := (hRs.pow 2).add ((ht.pow 2).mul hq)
  have hp (y : Y) : 0 < d y := add_pos_of_pos_of_nonneg (sq_pos_of_pos (hR y))
    (mul_nonneg (sq_nonneg _) (columnEnergy_nonneg _))
  have hs : ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (d y)) :=
    fun y ↦ (Real.contDiffAt_sqrt (hp y).ne').comp_contMDiffAt (hd y)
  exact (hRs.div₀ hs (fun y ↦ (Real.sqrt_pos.2 (hp y)).ne')).smul
    ((hAs.clm_apply (contMDiff_const (c := u))).add (ht.smul (hT u)))

/-- Joint smoothness on the actual product of time, the finite ambient four-column
parameter space and the entire slow manifold. -/
theorem referenceNormalSphereSpray_joint (hf : ContMDiff I 𝓘(ℝ, NSAmbient N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, NSAmbient N) f x))
    (hπ : ContMDiff IY I ∞ π) (hR : ∀ y, 0 < R y)
    (hRs : ContMDiff IY 𝓘(ℝ) ∞ R) (hχ : ContMDiff IY 𝓘(ℝ) ∞ χ)
    (hAs : ContMDiff IY 𝓘(ℝ, NSCols N) ∞ A) (u : NSAmbient 4) :
    ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, NSCols N)).prod IY) 𝓘(ℝ, NSAmbient N) ∞
      (fun z : (ℝ × NSCols N) × Y ↦
        referenceNormalSphereSpray (I := I) f π R χ A z.1.2 z.1.1 z.2 u) := by
  let J := (𝓘(ℝ).prod 𝓘(ℝ, NSCols N)).prod IY
  have hy : ContMDiff J IY ∞ (Prod.snd : (ℝ × NSCols N) × Y → Y) := contMDiff_snd
  have hp : ContMDiff J (𝓘(ℝ).prod 𝓘(ℝ, NSCols N)) ∞
      (Prod.fst : (ℝ × NSCols N) × Y → ℝ × NSCols N) := contMDiff_fst
  exact referenceNormalSphereSpray_pullback f (π ∘ Prod.snd) (R ∘ Prod.snd) (χ ∘ Prod.snd)
    (A ∘ Prod.snd) hf hinj (hπ.comp hy) (fun z ↦ hR z.2) (hRs.comp hy) (hχ.comp hy)
    (hAs.comp hy) (fun z ↦ z.1.2) (contMDiff_snd.comp hp)
    (fun z ↦ z.1.1) (contMDiff_fst.comp hp) u

end Smooth

#print axioms referenceNormalSphereSpray_initial
#print axioms referenceNormalSphereSpray_at_zero_cutoff
#print axioms referenceNormalSphereSpray_energy
#print axioms referenceNormalSphereSpray_normal
#print axioms referenceNormalSphereSpray_realizes
#print axioms referenceNormalSphereSpray_pullback
#print axioms referenceNormalSphereSpray_joint

end CriticalEmbedding.Stress
