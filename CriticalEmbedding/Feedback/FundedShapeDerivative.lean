import CriticalEmbedding.Feedback.FundedShapeProjection

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

section FundedShapeDerivative
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

variable {n J : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Hess" => (X →L[ℝ] X →L[ℝ] Y)
local notation "Op" => (Y →L[ℝ] Y)
variable {U Z : Set X} {f g : X → Y} {μ β P H α L : ℝ} {x : X}

theorem fundedShapeProjection_smooth (op : IsOpen U) (sf : ContDiffOn ℝ ∞ f U)
    (imm : ∀ y ∈ U, Injective (fderiv ℝ f y)) :
    ContDiffOn ℝ ∞ (fundedShapeProjection f) U := by
  let A := fderiv ℝ f
  let R := fun z ↦ freeGramRightInverse (A z)
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  have sa : ContDiffOn ℝ ∞ A U := sf.fderiv_of_isOpen op (m:=∞) (by simp)
  have sr : ContDiffOn ℝ ∞ R U := (freeGramRightInverse_contMDiffOn A sa.contMDiffOn imm).contDiffOn
  have sadj : ContDiffOn ℝ ∞ (fun z ↦ (A z).adjoint) U := adj.contDiff.comp_contDiffOn sa
  have smooth : ContDiffOn ℝ ∞ (fun z ↦ ContinuousLinearMap.id ℝ Y - (R z).comp (A z).adjoint) U :=
    contDiffOn_const.sub (sr.clm_comp sadj)
  apply smooth.congr
  intro z hz
  apply ContinuousLinearMap.ext
  intro b
  let t := R z ((A z).adjoint b)
  have mem : t ∈ LinearMap.range (A z).toLinearMap := ⟨_,rfl⟩
  have perp : b-t ∈ (LinearMap.range (A z).toLinearMap)ᗮ :=
    primaryNormal_orthogonal f (fun _ ↦ b) z (imm z hz)
  have fixed : fundedShapeProjection f z (b-t) = b-t := Submodule.starProjection_eq_self_iff.mpr perp
  have killed : fundedShapeProjection f z t = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero mem
  rw [map_sub,killed,sub_zero] at fixed
  exact fixed

private theorem funded_raw_smooth (op : IsOpen U) (sf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (ShapeResponse.rawHessian f) U :=
  (sf.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp)

/-- Separate the projector derivative from the third derivative of the
map. Only the normal component of the third derivative is needed. -/
private theorem funded_shape_product (op : IsOpen U) (sf : ContDiffOn ℝ ∞ f U)
    (imm : ∀ y ∈ U, Injective (fderiv ℝ f y)) (hx : x ∈ U) (μ : ℝ) (h u v : X) :
    fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray f y) x h u v =
      fundedShapeProjection f x (μ⁻¹ • fderiv ℝ (ShapeResponse.rawHessian f) x h u v) +
      (μ⁻¹ • fderiv ℝ (fundedShapeProjection f) x) h (ShapeResponse.rawHessian f x u v) := by
  let B : Op →L[ℝ] Hess →L[ℝ] Hess :=
    (ContinuousLinearMap.compL ℝ X (X →L[ℝ] Y) (X →L[ℝ] Y)).comp
      (ContinuousLinearMap.compL ℝ X Y Y)
  let A := fundedShapeProjection f
  let R := ShapeResponse.rawHessian f
  have same : (fun y ↦ μ⁻¹ • nativeSecondFormArray f y) =
      μ⁻¹ • (fun y ↦ B (A y) (R y)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rfl
  have da : DifferentiableAt ℝ A x :=
    ((fundedShapeProjection_smooth op sf imm).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have db : HasFDerivAt (fun y ↦ B (A y)) (B.comp (fderiv ℝ A x)) x :=
    B.hasFDerivAt.comp x da.hasFDerivAt
  have dr : DifferentiableAt ℝ R x :=
    ((funded_raw_smooth op sf).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  rw [same,fderiv_const_smul_field,fderiv_clm_apply db.differentiableAt dr,db.fderiv]
  change μ⁻¹ • (A x (fderiv ℝ R x h u v) + fderiv ℝ A x h (R x u v)) =
    A x (μ⁻¹ • fderiv ℝ R x h u v) + μ⁻¹ • fderiv ℝ A x h (R x u v)
  rw [smul_add,map_smul]

private theorem funded_third_change (op : IsOpen U) (hx : x ∈ U)
    (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U) (μ : ℝ) (h u v : X) :
    μ⁻¹ • fderiv ℝ (ShapeResponse.rawHessian g) x h u v =
      μ⁻¹ • fderiv ℝ (ShapeResponse.rawHessian f) x h u v +
        fderiv ℝ (ShapeResponse.rawHessian (μ⁻¹ • (g-f))) x h u v := by
  have df := sf.fderiv_of_isOpen op (m:=∞) (by simp)
  have dg := sg.fderiv_of_isOpen op (m:=∞) (by simp)
  have sub : fderiv ℝ (g-f) =ᶠ[𝓝 x] fderiv ℝ g - fderiv ℝ f := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact fderiv_sub ((sg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
      ((sf.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
  have second : ShapeResponse.rawHessian (g-f) =ᶠ[𝓝 x]
      ShapeResponse.rawHessian g - ShapeResponse.rawHessian f := by
    filter_upwards [sub.fderiv (𝕜:=ℝ),op.mem_nhds hx] with y eq hy
    unfold ShapeResponse.rawHessian
    rw [eq]
    exact fderiv_sub ((dg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
      ((df.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
  have third : fderiv ℝ (ShapeResponse.rawHessian (g-f)) x =
      fderiv ℝ (ShapeResponse.rawHessian g) x - fderiv ℝ (ShapeResponse.rawHessian f) x := by
    rw [second.fderiv_eq]
    exact fderiv_sub (((funded_raw_smooth op sg).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
      (((funded_raw_smooth op sf).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  have scaled : fderiv ℝ (ShapeResponse.rawHessian (μ⁻¹ • (g-f))) x =
      μ⁻¹ • fderiv ℝ (ShapeResponse.rawHessian (g-f)) x := by
    unfold ShapeResponse.rawHessian
    rw [fderiv_const_smul_field,fderiv_const_smul_field,fderiv_const_smul_field]
  rw [scaled,third]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_sub]
  abel

/-- Remove the tangent component of an arbitrary ambient input before
dividing it by the slope. In particular this applies to the old third
derivative without differentiating a choice of tangent coordinates. -/
theorem FundedShapeLow.remove_tangent (low : FundedShapeLow U Z μ f g)
    (op : IsOpen U) (hx : x ∈ U) (hz : x ∈ Z) (w : Y) :
    ∃ e : Y, 48 * ‖e‖ ≤ ‖w‖ ∧
      fundedShapeProjection g x (μ⁻¹ • w) =
        fundedShapeProjection g x (fundedShapeProjection f x (μ⁻¹ • w) - e) := by
  let T := LinearMap.range (fderiv ℝ f x).toLinearMap
  obtain ⟨t,ht⟩ := (show T.starProjection w ∈ T from Submodule.starProjection_apply_mem T w)
  change fderiv ℝ f x t = T.starProjection w at ht
  let inc := μ⁻¹ • (g-f)
  refine ⟨fderiv ℝ inc x t,?_,?_⟩
  · calc
      _ ≤ 48 * (‖fderiv ℝ inc x‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ inc x).le_opNorm t) (by norm_num)
      _ ≤ ‖fderiv ℝ f x t‖ := low.velocity x hz t
      _ ≤ ‖w‖ := by rw [ht]; exact T.norm_starProjection_apply_le w
  · have old : fundedShapeProjection f x w = w - fderiv ℝ f x t := by
      change Tᗮ.starProjection w = _
      rw [ht,Submodule.starProjection_orthogonal_val]
    have ds : fderiv ℝ inc x t = μ⁻¹ • (fderiv ℝ g x t - fderiv ℝ f x t) := by
      unfold inc
      rw [fderiv_const_smul_field,fderiv_sub
        ((low.comparison.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
        ((low.original.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))]
      rfl
    have kill : fundedShapeProjection g x (fderiv ℝ g x t) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero
        (show fderiv ℝ g x t ∈ LinearMap.range (fderiv ℝ g x).toLinearMap from ⟨t,rfl⟩)
    have reduce : fundedShapeProjection f x (μ⁻¹ • w) - fderiv ℝ inc x t =
        μ⁻¹ • (w - fderiv ℝ g x t) := by
      rw [map_smul,old,ds,← smul_sub]
      congr 1
      abel
    rw [reduce,smul_sub,map_sub,(fundedShapeProjection g x).map_smul μ⁻¹ (fderiv ℝ g x t),
      kill,smul_zero,sub_zero]

private theorem funded_shape_first_split
    (low : FundedShapeLow U Z μ f g) (op : IsOpen U)
    (fi : ∀ y ∈ U, Injective (fderiv ℝ f y))
    (gi : ∀ y ∈ U, Injective (fderiv ℝ g y))
    (hx : x ∈ U) (hz : x ∈ Z) (h u v : X) :
    let A := fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray f y) x
    let B := fderiv ℝ (ShapeResponse.rawHessian (μ⁻¹ • (g-f))) x
    let Df := μ⁻¹ • fderiv ℝ (fundedShapeProjection f) x
    let Dg := μ⁻¹ • fderiv ℝ (fundedShapeProjection g) x
    ∃ e : Y, ‖e‖ ≤ (1/96:ℝ)*‖h‖*‖u‖*‖v‖ ∧
      fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x h u v =
        fundedShapeProjection g x
          (A h u v - Df h (ShapeResponse.rawHessian f x u v) - e + B h u v) +
        Dg h (ShapeResponse.rawHessian g x u v) := by
  intro A B Df Dg
  let W := fderiv ℝ (ShapeResponse.rawHessian f) x
  obtain ⟨e,small,erase⟩ := low.remove_tangent op hx hz (W h u v)
  refine ⟨e,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 48)
    calc
      _ ≤ ‖W h u v‖ := small
      _ ≤ ‖W‖ * ‖h‖ * ‖u‖ * ‖v‖ := ((W h u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (W.le_opNorm₂ h u) (norm_nonneg v))
      _ ≤ (1/2:ℝ) * ‖h‖ * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (low.third x hz)
          (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · have old : A h u v - Df h (ShapeResponse.rawHessian f x u v) =
        fundedShapeProjection f x (μ⁻¹ • W h u v) :=
      sub_eq_iff_eq_add.mpr (funded_shape_product op low.original fi hx μ h u v)
    rw [funded_shape_product op low.comparison gi hx μ h u v,
      funded_third_change op hx low.original low.comparison μ h u v,old]
    rw [map_add,erase,map_add]

def fundedShapeDerivativePrice (α L P H : ℝ) : ℝ :=
  P+H + (2/α)*P*(1/2) + 1/96 + (2/α)*(P+H+1/96)*L

/-- First derivative of the updated normalized second fundamental form.
The old third derivative is projected before division. Its remaining
tangent term costs at most 1/96. Both projection derivatives use the
curvature price of their own map. -/
theorem FundedShapeComparison.derivative
    (paid : FundedShapeComparison J U μ β f g P H)
    (low : FundedShapeLow U Z μ f g) (op : IsOpen U)
    (fi : ∀ y ∈ U, Injective (fderiv ℝ f y))
    (gi : ∀ y ∈ U, Injective (fderiv ℝ g y))
    (hx : x ∈ U) (hz : x ∈ Z) (ha : 0 < α) (one : 1 ≤ J)
    (old : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (new : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ g x v‖)
    (top : ‖ShapeResponse.rawHessian g x‖ ≤ L) :
    ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ ≤
      fundedShapeDerivativePrice α L P H := by
  let A := fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray f y) x
  let B := fderiv ℝ (ShapeResponse.rawHessian (μ⁻¹ • (g-f))) x
  let Df := μ⁻¹ • fderiv ℝ (fundedShapeProjection f) x
  let Dg := μ⁻¹ • fderiv ℝ (fundedShapeProjection g) x
  let Kf := (2/α)*P
  let Kg := (2/α)*(P+H+1/96)
  have total : ‖A‖ + ‖B‖ ≤ P+H := by
    simpa only [A,B,Nat.sub_self,pow_zero,one_mul,norm_iteratedFDeriv_one] using paid.principal hx one
  obtain ⟨df,dg⟩ := paid.projection low op fi gi hx hz ha old new
  have kf : 0 ≤ Kf := (norm_nonneg Df).trans df
  have kg : 0 ≤ Kg := (norm_nonneg Dg).trans dg
  have ph : 0 ≤ P+H := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans total
  have nl := (norm_nonneg _).trans top
  have nn : 0 ≤ fundedShapeDerivativePrice α L P H := by
    change 0 ≤ P+H + Kf*(1/2) + 1/96 + Kg*L
    exact add_nonneg (add_nonneg (add_nonneg ph (mul_nonneg kf (by norm_num))) (by norm_num))
      (mul_nonneg kg nl)
  apply ContinuousLinearMap.opNorm_le_bound _ nn
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg nn (norm_nonneg h))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg nn (norm_nonneg h)) (norm_nonneg u))
  intro v
  let s := ‖h‖ * ‖u‖ * ‖v‖
  have ns : 0 ≤ s := by unfold s; positivity
  have line (F : X →L[ℝ] Hess) : ‖F h u v‖ ≤ ‖F‖*s :=
    (((F h u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (F.le_opNorm₂ h u)
      (norm_nonneg v))).trans_eq (by unfold s; ring)
  have prod (D : X →L[ℝ] Op) (F : Hess) {K R : ℝ} (kd : ‖D‖ ≤ K) (kr : ‖F‖ ≤ R) :
      ‖D h (F u v)‖ ≤ K*R*s := by
    calc
      _ ≤ ‖D‖ * ‖h‖ * ‖F u v‖ := D.le_opNorm₂ h (F u v)
      _ ≤ (K*‖h‖)*(R*‖u‖*‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right kd (norm_nonneg _))
          ((F.le_opNorm₂ u v).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right kr (norm_nonneg _)) (norm_nonneg _)))
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans kd) (norm_nonneg _))
      _ = _ := by unfold s; ring
  obtain ⟨e,he,eq⟩ := funded_shape_first_split low op fi gi hx hz h u v
  have ep : ‖e‖ ≤ (1/96:ℝ) * s := he.trans_eq (by unfold s; ring)
  let c := Df h (ShapeResponse.rawHessian f x u v)
  have pc : ‖c‖ ≤ Kf*(1/2)*s := prod Df (ShapeResponse.rawHessian f x) df (low.second x hz)
  have pd : ‖Dg h (ShapeResponse.rawHessian g x u v)‖ ≤ Kg*L*s :=
    prod Dg (ShapeResponse.rawHessian g x) dg top
  let offset := A h u v - c - e + B h u v
  have inside : ‖fundedShapeProjection g x offset‖ ≤
      ‖A‖*s + Kf*(1/2)*s + (1/96)*s + ‖B‖*s := by
    refine ((firstJetNormal (fderiv ℝ g x)).norm_starProjection_apply_le offset).trans ?_
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (line A) pc)) ep)) (line B))
  rw [eq]
  refine ((norm_add_le _ _).trans (add_le_add inside pd)).trans ?_
  calc
    _ = (‖A‖+‖B‖)*s + (Kf*(1/2)+1/96+Kg*L)*s := by ring
    _ ≤ (P+H)*s + (Kf*(1/2)+1/96+Kg*L)*s :=
      add_le_add (mul_le_mul_of_nonneg_right total ns) le_rfl
    _ = _ := by unfold fundedShapeDerivativePrice s Kf Kg; ring

#print axioms fundedShapeProjection_smooth
#print axioms FundedShapeLow.remove_tangent
#print axioms FundedShapeComparison.derivative
end FundedShapeDerivative
end CriticalEmbedding.Convergence
end
