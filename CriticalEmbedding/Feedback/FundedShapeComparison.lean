import CriticalEmbedding.Feedback.FundedInverseFailure

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

section FundedShapeComparison
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {n q : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Remove the old tangent term before dividing the changed second form.
The only coefficient multiplying the old tangent coordinates is the first
derivative of the same normalized displacement. -/
theorem funded_update_normal_identity (f g : X → Y) (μ : ℝ)
    {U : Set X} (op : IsOpen U) {x : X} (hx : x ∈ U)
    (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U)
    (u v : X) :
    let P := (firstJetNormal (fderiv ℝ g x)).starProjection
    let inc := μ⁻¹ • (g-f)
    ∃ t : X, ‖fderiv ℝ f x t‖ ≤ ‖ShapeResponse.rawHessian f x u v‖ ∧
      μ⁻¹ • nativeSecondFormArray g x u v =
        P (μ⁻¹ • nativeSecondFormArray f x u v +
          ShapeResponse.rawHessian inc x u v - fderiv ℝ inc x t) := by
  intro P inc
  let T := LinearMap.range (fderiv ℝ f x).toLinearMap
  let w := ShapeResponse.rawHessian f x u v
  obtain ⟨t,ht⟩ := (show T.starProjection w ∈ T from Submodule.starProjection_apply_mem T w)
  change fderiv ℝ f x t = T.starProjection w at ht
  refine ⟨t,?_,?_⟩
  · rw [ht]
    exact T.norm_starProjection_apply_le w
  have kill : P (fderiv ℝ g x t) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (show fderiv ℝ g x t ∈ LinearMap.range (fderiv ℝ g x).toLinearMap from ⟨t,rfl⟩)
  have old : nativeSecondFormArray f x u v = w - fderiv ℝ f x t := by
    change Tᗮ.starProjection w = _
    rw [ht,Submodule.starProjection_orthogonal_val]
  have fh := sf.contDiffAt (op.mem_nhds hx)
  have gh := sg.contDiffAt (op.mem_nhds hx)
  have ds : fderiv ℝ (g-f) =ᶠ[𝓝 x] fderiv ℝ g - fderiv ℝ f := by
    filter_upwards [op.mem_nhds hx] with z hz
    exact fderiv_sub ((sg.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
      ((sf.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
  have second : ShapeResponse.rawHessian (g-f) x =
      ShapeResponse.rawHessian g x - ShapeResponse.rawHessian f x := by
    unfold ShapeResponse.rawHessian
    rw [ds.fderiv_eq]
    exact fderiv_sub ((gh.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
      ((fh.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
  have one : fderiv ℝ inc x t = μ⁻¹ • (fderiv ℝ g x t - fderiv ℝ f x t) := by
    unfold inc
    rw [fderiv_const_smul_field,ds.eq_of_nhds]
    rfl
  have two : ShapeResponse.rawHessian inc x u v =
      μ⁻¹ • (ShapeResponse.rawHessian g x u v - w) := by
    change fderiv ℝ (fderiv ℝ (μ⁻¹ • (g-f))) x u v = _
    rw [fderiv_const_smul_field,fderiv_const_smul_field]
    change μ⁻¹ • ShapeResponse.rawHessian (g-f) x u v = _
    rw [second]
    rfl
  have combine : (w - fderiv ℝ f x t) + (ShapeResponse.rawHessian g x u v - w) -
      (fderiv ℝ g x t - fderiv ℝ f x t) = ShapeResponse.rawHessian g x u v - fderiv ℝ g x t := by
    abel
  rw [old,one,two,← smul_add,← smul_sub,combine,map_smul,map_sub,kill,sub_zero]
  rfl

#print axioms funded_update_normal_identity

/-- Prices of the two principal tensors in the same native coordinates.
The order-zero and order-one prices use no negative power of the buffer. -/
def FundedShapeComparison (J : ℕ) (U : Set X) (μ β : ℝ)
    (f g : X → Y) (P H : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧
  Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet J U μ f P ∧
  ∀ x ∈ U, ∀ d ≤ J,
    β^(d-1) * ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (g-f))) x‖ ≤ H

theorem FundedShapeComparison.principal {J : ℕ} {U : Set X} {μ β P H : ℝ}
    {f g : X → Y} (paid : FundedShapeComparison J U μ β f g P H)
    {x : X} (hx : x ∈ U) {d : ℕ} (hd : d ≤ J) :
    β^(d-1) * (‖iteratedFDeriv ℝ d (fun y ↦ μ⁻¹ • nativeSecondFormArray f y) x‖ +
      ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (g-f))) x‖) ≤ P + H := by
  obtain ⟨pos,unit,base,correction⟩ := paid
  rw [mul_add]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ pos.le unit)).trans ?_) (correction x hx d hd)
  simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using base.2.2 d hd x hx

/-- Charge the actual updated second form, retaining the one uncompensated
tangent-coordinate term. Its multiplier has no negative power of the slope. -/
theorem FundedShapeComparison.updated {J : ℕ} {U : Set X} {μ β P H : ℝ}
    {f g : X → Y} (paid : FundedShapeComparison J U μ β f g P H)
    (op : IsOpen U) (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U)
    {x : X} (hx : x ∈ U) (u v : X) :
    let inc := μ⁻¹ • (g-f)
    ∃ t : X, ‖fderiv ℝ f x t‖ ≤ ‖ShapeResponse.rawHessian f x u v‖ ∧
      ‖μ⁻¹ • nativeSecondFormArray g x u v‖ ≤
        (P+H) * ‖u‖ * ‖v‖ + ‖fderiv ℝ inc x‖ * ‖t‖ := by
  intro inc
  obtain ⟨t,normT,value⟩ := funded_update_normal_identity f g μ op hx sf sg u v
  refine ⟨t,normT,?_⟩
  let D₁ := μ⁻¹ • nativeSecondFormArray f x
  let D₂ := ShapeResponse.rawHessian inc x
  have total : ‖D₁‖ + ‖D₂‖ ≤ P + H := by
    simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      paid.principal hx (Nat.zero_le J)
  have test (B : X →L[ℝ] X →L[ℝ] Y) : ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
    ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg _))
  rw [value]
  refine ((firstJetNormal (fderiv ℝ g x)).norm_starProjection_apply_le _).trans ?_
  change ‖D₁ u v + D₂ u v - fderiv ℝ inc x t‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
    ((fderiv ℝ inc x).le_opNorm t))
  apply (add_le_add (test D₁) (test D₂)).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right total (norm_nonneg _)) (norm_nonneg _)

#print axioms FundedShapeComparison.principal
#print axioms FundedShapeComparison.updated


/-- An actual-room estimate with no inverse power of the installation
slope in the price. The two bounds are those of the same installation. -/
theorem FundedShapeComparison.divided {J : ℕ} {U Z : Set X} {μ β P H : ℝ}
    {f g : X → Y} (paid : FundedShapeComparison J U μ β f g P H)
    (low : FundedShapeLow U Z μ f g) (op : IsOpen U)
    {x : X} (hx : x ∈ U) (hz : x ∈ Z) :
    ‖μ⁻¹ • nativeSecondFormArray g x‖ ≤ P + H + 1/96 := by
  have nn : 0 ≤ P + H := by
    have bound := paid.principal hx (Nat.zero_le J)
    exact le_trans (mul_nonneg (pow_nonneg paid.1.le _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) bound
  have pos : 0 ≤ P + H + 1/96 := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ pos
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg pos (norm_nonneg u))
  intro v
  obtain ⟨t,coord,bound⟩ := paid.updated op low.original low.comparison hx u v
  change ‖μ⁻¹ • nativeSecondFormArray g x u v‖ ≤ _
  exact bound.trans ((add_le_add le_rfl (low.tangent hz u v t coord)).trans_eq (by ring))

#print axioms FundedShapeComparison.divided

end FundedShapeComparison
end CriticalEmbedding.Convergence
end
