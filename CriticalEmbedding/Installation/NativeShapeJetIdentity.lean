import CriticalEmbedding.Installation.NativeCircleTiltJets
import CriticalEmbedding.Installation.NativePolarDifferenceJets

/-! Exact tensor identity for the whole ordinary native shape update. -/
noncomputable section
open Filter GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.NativeTangentialLeakageJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeRadialTensorJets CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativeCircleLeakage CriticalEmbedding.Installation.NativeCircleShapeStep
open CriticalEmbedding.Installation.NativePolarDifferenceJets CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativeShapeJetIdentity

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V

private local instance hessGroup : NormedAddCommGroup Hess := inferInstance
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance

def radialPurchase (a θ : D → ℝ) (e p : D → V) (x : D) : Hess :=
  let k := fderiv ℝ θ x
  k.smulRight (k.smulRight (a x • primitiveCircle (θ x) (e x) (p x)))

theorem unit_hessian (a θ : D → ℝ) (e p : D → V) (x : D) :
    fderiv ℝ (fderiv ℝ (circlePosition a θ e p 1)) x = radialPurchase a θ e p x + radialError a θ e p 1 x := by
  simp only [radialPurchase,radialError,one_mul]
  abel

/-- The old comparison refers to the previous normalized fitted row,
expressed at the same physical point as the original Hessian. -/
def oldRowError (F : D → V) (c : D) (s : {t : ℝ // 0<t}) (L : ℝ) (M : D → Hess) (x : D) : Hess :=
  let z := c+(s:ℝ) • x
  L⁻¹ • postTensor (firstJetNormal (fderiv ℝ F z)).starProjection (fderiv ℝ (fderiv ℝ F) z) - M x

/-- The new row uses the new graph's normal space and its actual Hessian.
The old modeled row plus the simultaneous radial purchase undergoes one
and the same normal polar transport. -/
def shapeError (F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (L : ℝ)
    (model : D → Hess) (x : D) : Hess :=
  let μ := L*(s:ℝ)
  let Q := nativePosition F c s + μ • Z
  let P := (firstJetNormal (fderiv ℝ (nativePosition F c s) x)).starProjection
  let N := (firstJetNormal (fderiv ℝ Q x)).starProjection
  μ⁻¹ • postTensor N (fderiv ℝ (fderiv ℝ Q) x) - postTensor (actualPolarOperator N P) (model x)

private theorem algebra (P : Submodule ℝ V) (N W : V →L[ℝ] V) (H B E M : V) (s L : ℝ)
    (hs : 0<s) (hL : 0<L) :
    (L*s)⁻¹ • N (s • H + (L*s) • (B+E)) - W (M+B) =
    L⁻¹ • N (P.starProjection H) + N (L⁻¹ • Pᗮ.starProjection H-M) + N E + (N-W) (M+B) := by
  rw [Submodule.starProjection_orthogonal_val]
  simp only [map_add,map_smul,map_sub,sub_apply,smul_add,smul_sub,smul_smul]
  rw [show (L*s)⁻¹*s=L⁻¹ by field_simp,inv_mul_cancel₀ (mul_ne_zero hL.ne' hs.ne'),one_smul,one_smul]
  abel

private theorem hessian_sum (P Z : D → V) (μ : ℝ) (O : Set D) (hO : IsOpen O)
    (hP : ContDiffOn ℝ 2 P O) (hZ : ContDiffOn ℝ 2 Z O) (x : D) (hx : x ∈ O) :
    fderiv ℝ (fderiv ℝ (P+μ • Z)) x = fderiv ℝ (fderiv ℝ P) x + μ • fderiv ℝ (fderiv ℝ Z) x := by
  have hnear : fderiv ℝ (P+μ • Z) =ᶠ[𝓝 x] fderiv ℝ P + μ • fderiv ℝ Z := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have hp := (hP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
    have hz := (hZ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
    rw [fderiv_add hp (hz.const_smul μ),fderiv_const_smul hz]
    rfl
  have d (G : D → V) (hG : ContDiffOn ℝ 2 G O) : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hG.fderiv_of_isOpen hO (m:=1) (by norm_num)).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
  rw [hnear.fderiv_eq,fderiv_add (d P hP) ((d Z hZ).const_smul μ),fderiv_const_smul (d Z hZ)]

/-- Four measured contributions exhaust the true shape change on each
pair of independent slots, as an equality of vector-valued bilinear
maps. No covector is inverted, and the old physical tangential Hessian
remains in the leakage term. -/
theorem shapeError_eq (F : D → V) (a θ : D → ℝ) (e p : D → V) (M : D → Hess) (c : D)
    (s : {t : ℝ // 0<t}) (L : ℝ) (hL : 0<L) (O Ω : Set D) (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hw : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (ha : ContDiffOn ℝ 2 a O) (hθ : ContDiffOn ℝ 2 θ O) (he : ContDiffOn ℝ 2 e O) (hp : ContDiffOn ℝ 2 p O)
    (x : D) (hx : x ∈ O) :
    let Z := circlePosition a θ e p 1
    let μ := L*(s:ℝ)
    let A := fderiv ℝ F (c+(s:ℝ) • x)
    let W := fderiv ℝ Z x
    let N := (firstJetNormal (A+μ • W)).starProjection
    let model := M + radialPurchase a θ e p
    shapeError F Z c s L model x = leakage F Z c s L x +
      postTensor N (oldRowError F c s L M x) + postTensor N (radialError a θ e p 1 x) +
      postTensor (projectionPolarDifference (A,μ • W)) (model x) := by
  intro Z μ A W N model
  let point := fun y : D => c+(s:ℝ) • y
  let P := nativePosition F c s
  have hpt : ContDiff ℝ 2 point := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hP : ContDiffOn ℝ 2 P O :=
    ((hF.comp hpt.contDiffOn hw).sub (contDiffOn_const (c:=F c))).const_smul ((s:ℝ)⁻¹)
  have hZ : ContDiffOn ℝ 2 Z O := (ha.const_smul (-1:ℝ)).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have hdx : fderiv ℝ P x = A := nativePosition_fderiv F c s x
    ((hF.contDiffAt (hΩ.mem_nhds (hw x hx))).differentiableAt (by norm_num))
  have hp' := (hP.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have hz' := (hZ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have hq : fderiv ℝ (P+μ • Z) x = A+μ • W := by rw [fderiv_add hp' (hz'.const_smul μ),fderiv_const_smul hz',hdx]
  have hdd := hessian_sum P Z μ O hO hP hZ x hx
  have hh (v w : D) := (nativePosition_tangential F c s Ω hΩ hF x v w (hw x hx)).1
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let T := LinearMap.range A.toLinearMap
  let H := hessian F (point x) v w
  let U := actualPolarOperator N Tᗮ.starProjection
  let B := radialPurchase a θ e p x v w
  let E := radialError a θ e p 1 x v w
  have hz : hessian Z x v w = B+E := congrArg (fun C : Hess => C v w) (unit_hessian a θ e p x)
  rw [projectionPolarDifference_eq]
  change μ⁻¹ • (firstJetNormal (fderiv ℝ (P+μ • Z) x)).starProjection (hessian (P+μ • Z) x v w) -
    actualPolarOperator (firstJetNormal (fderiv ℝ (P+μ • Z) x)).starProjection (firstJetNormal (fderiv ℝ P x)).starProjection (M x v w+B) =
    L⁻¹ • (firstJetNormal (fderiv ℝ (P+μ • Z) x)).starProjection (T.starProjection H) +
    N (L⁻¹ • Tᗮ.starProjection H-M x v w) + N E + (N-U) (M x v w+B)
  rw [hq,hdx,show hessian (P+μ • Z) x v w = hessian P x v w+μ • hessian Z x v w from congrArg (fun C : Hess => C v w) hdd,
    hh v w,hz]
  exact algebra T N U H B E (M x v w) (s:ℝ) L s.property hL

end CriticalEmbedding.Installation.NativeShapeJetIdentity
