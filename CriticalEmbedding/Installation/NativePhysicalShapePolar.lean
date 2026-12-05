import CriticalEmbedding.Installation.NativePhysicalShapeJets

/-! Identification of the finite-jet tensor with the ordinary shape
read in the actual old-to-new normal-space isometry. -/

noncomputable section
open GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.NativeShapeJetIdentity CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleAcceleration CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativePhysicalShapePolar
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V

/-- A radial purchase from actual old normals lies in the same old normal
subspace at every pair of tangent directions. -/
theorem purchase_mem (a θ : D → ℝ) (e p : D → V) (x v w : D) (H : Submodule ℝ V)
    (he : e x ∈ H) (hp : p x ∈ H) : radialPurchase a θ e p x v w ∈ H := by
  change (fderiv ℝ θ x v) • ((fderiv ℝ θ x w) • (a x • (Real.cos (θ x) • e x + Real.sin (θ x) • p x))) ∈ H
  exact H.smul_mem _ (H.smul_mem _ (H.smul_mem _ (H.add_mem (H.smul_mem _ he) (H.smul_mem _ hp))))

/-- The ambient polar extension in the differentiable tensor acts on
this actual old normal vector by the actual isometry. The new graph is
written using the original circle displacement at its original amplitude. -/
theorem shapeError_polar_apply (F : D → V) (a θ : D → ℝ) (e p : D → V) (M : D → Hess) (c : D)
    (s : {t : ℝ // 0<t}) (L b : ℝ) (hL : 0<L) (hb : 0<b) (x v w : D) :
    let μ := L*(s:ℝ)
    let P := nativePosition F c s
    let Z := circlePosition a θ e p 1
    let Q := P+circlePosition a θ e p μ
    let K := firstJetNormal (fderiv ℝ P x)
    let N := firstJetNormal (fderiv ℝ Q x)
    let row := M+radialPurchase a θ e p
    DifferentiableAt ℝ P x → DifferentiableAt ℝ Z x →
    (∀ y, b*‖y‖≤‖fderiv ℝ P x y‖) → μ*‖fderiv ℝ Z x‖≤b/6 →
    M x v w ∈ K → e x ∈ K → p x ∈ K →
    ∃ (hg : ‖N.starProjection-K.starProjection‖ < 1) (hm : row x v w ∈ K),
      shapeError F Z c s L row x v w =
        μ⁻¹ • N.starProjection (hessian Q x v w) - (actualNormalPolarEquiv N K hg ⟨row x v w,hm⟩ : V) := by
  intro μ P Z Q K N row hP hZ hl hsm hm he hp
  have hμ : 0≤μ := mul_nonneg hL.le s.property.le
  have hz : μ • Z = circlePosition a θ e p μ := by
    funext y
    simp only [Z,Pi.smul_apply,circlePosition,smul_smul]
    congr 1
    ring
  have hq : P+μ • Z = Q := congrArg (fun H => P+H) hz
  have hB : fderiv ℝ Q x = fderiv ℝ P x+μ • fderiv ℝ Z x := by
    rw [←hq,fderiv_add hP (hZ.const_smul μ),fderiv_const_smul hZ]
  have gap := normal_projection_gap (fderiv ℝ P x) (fderiv ℝ Z x) b μ hb hμ hl (by linarith)
  have sm : μ*‖fderiv ℝ Z x‖*(3/b) ≤ (1/2:ℝ) := by
    calc
      _ ≤ (b/6)*(3/b) := mul_le_mul_of_nonneg_right hsm (by positivity)
      _ = _ := by field_simp; ring
  have hg : ‖N.starProjection-K.starProjection‖ < 1 := by
    change ‖(firstJetNormal (fderiv ℝ Q x)).starProjection-K.starProjection‖ < 1
    rw [hB]
    exact (gap.trans sm).trans_lt (by norm_num)
  have hmem : row x v w ∈ K := K.add_mem hm (purchase_mem a θ e p x v w K he hp)
  refine ⟨hg,hmem,?_⟩
  have hu : actualPolarOperator N.starProjection K.starProjection (row x v w) =
      (actualNormalPolarEquiv N K hg ⟨row x v w,hmem⟩ : V) := by
    rw [←actualNormalPolarEquiv_operator N K hg]
    change (actualNormalPolarEquiv N K hg (K.orthogonalProjectionOnto (row x v w)) : V) = _
    congr 2
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  change μ⁻¹ • (firstJetNormal (fderiv ℝ (P+μ • Z) x)).starProjection (hessian (P+μ • Z) x v w) -
    actualPolarOperator (firstJetNormal (fderiv ℝ (P+μ • Z) x)).starProjection K.starProjection (row x v w) = _
  rw [hq]
  exact congrArg (fun z => μ⁻¹ • N.starProjection (hessian Q x v w)-z) hu

end CriticalEmbedding.Installation.NativePhysicalShapePolar
