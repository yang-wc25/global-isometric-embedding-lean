import CriticalEmbedding.Installation.NativeCircleProfilePrice

/-! Summation of the four actual shape charges on one open native
window. The initial fitted-row residual stays separate from the tilt
and from each use of the previous width. -/
noncomputable section
open Filter GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeRadialTensorJets CriticalEmbedding.Installation.NativeTangentialLeakageJets
open CriticalEmbedding.Installation.NativePolarDifferenceJets CriticalEmbedding.Installation.NativeShapeJetIdentity

namespace CriticalEmbedding.Installation.NativeShapeJetAssembly
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V
private local instance hessGroup : NormedAddCommGroup Hess := inferInstance
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance

theorem truncate_budget {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j J : ℕ} (hj : j≤J) {r : {t : ℝ // 0<t}} {O : Set X} {f : X → G} {K : ℝ}
    (h : WeightedJetBound J r O f K) : WeightedJetBound j r O f K :=
  ⟨h.1,fun i hi => h.2 i (hi.trans hj)⟩

/-- Exactly the actual unit correction's Hessian minus its previously
proved slow radial remainder. -/
theorem purchase_jets (J : ℕ) (O : Set D) (hO : IsOpen O) (a θ : D → ℝ) (e p : D → V) (U E : ℝ)
    (hZ : ContDiffOn ℝ ∞ (circlePosition a θ e p 1) O)
    (bz : WeightedJetBound (J+2) nativeScale O (circlePosition a θ e p 1) U)
    (be : JetBudget J nativeScale O O (radialError a θ e p 1) E) :
    JetBudget J nativeScale O O (radialPurchase a θ e p) (U+E) := by
  let Z := circlePosition a θ e p 1
  let H := fderiv ℝ (fderiv ℝ Z)
  have hd := hZ.fderiv_of_isOpen hO (m:=∞) (by simp)
  have hs := hd.fderiv_of_isOpen hO (m:=∞) (by simp)
  have bH : JetBudget J nativeScale O O H U := by
    refine ⟨hs.of_le (by simp),bz.1,?_⟩
    intro j hj x hx
    simpa only [H,Z,norm_iteratedFDeriv_fderiv,one_pow,one_mul] using bz.2 (j+2) (by omega) x hx
  have eq : radialPurchase a θ e p = H + (-1:ℝ) • radialError a θ e p 1 := by
    funext x
    have h := unit_hessian a θ e p x
    change H x = radialPurchase a θ e p x + radialError a θ e p 1 x at h
    simp only [Pi.add_apply,neg_one_smul,Pi.neg_apply,h]
    abel
  rw [eq]
  simpa only [abs_neg,abs_one,one_mul] using JetBudget.add hO Set.Subset.rfl bH
    (JetBudget.const_smul hO Set.Subset.rfl (-1:ℝ) be)

/-- The native old error, physical tangential leakage, radial acceleration
and projection-versus-polar discrepancy all refer to the same actual
correction. This assembly lemma keeps their individual prices visible. -/
theorem combine_shape_costs (J : ℕ) (F : D → V) (a θ : D → ℝ) (e p : D → V) (M : D → Hess) (c : D)
    (s : {t : ℝ // 0<t}) (L : ℝ) (hL : 0<L) (O Ω : Set D) (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hw : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (ha : ContDiffOn ℝ 2 a O) (hθ : ContDiffOn ℝ 2 θ O) (he : ContDiffOn ℝ 2 e O) (hp : ContDiffOn ℝ 2 p O)
    (kLeak kN kOld kRad kPolar kModel : ℝ) :
    let Z := circlePosition a θ e p 1
    let μ := L*(s:ℝ)
    let A := fun y => fderiv ℝ F (c+(s:ℝ) • y)
    let W := fderiv ℝ Z
    let N := fun y => (firstJetNormal (A y+μ • W y)).starProjection
    let P := fun y => projectionPolarDifference (A y,μ • W y)
    let model := M + radialPurchase a θ e p
    JetBudget J nativeScale O O (leakage F Z c s L) kLeak →
    JetBudget J nativeScale O O N kN → JetBudget J nativeScale O O (oldRowError F c s L M) kOld →
    JetBudget J nativeScale O O (radialError a θ e p 1) kRad →
    JetBudget J nativeScale O O P kPolar → JetBudget J nativeScale O O model kModel →
    JetBudget J nativeScale O O (shapeError F Z c s L model) (kLeak + 2^J*kN*kOld + 2^J*kN*kRad + 2^J*kPolar*kModel) := by
  intro Z μ A W N P model bl bn bo br bp bm
  have h₁ := JetBudget.bilinear hO Set.Subset.rfl postTensor norm_postTensor_le bn bo
  have h₂ := JetBudget.bilinear hO Set.Subset.rfl postTensor norm_postTensor_le bn br
  have h₃ := JetBudget.bilinear hO Set.Subset.rfl postTensor norm_postTensor_le bp bm
  have b := JetBudget.add hO Set.Subset.rfl (JetBudget.add hO Set.Subset.rfl (JetBudget.add hO Set.Subset.rfl bl h₁) h₂) h₃
  let R := leakage F Z c s L + (fun y => postTensor (N y) (oldRowError F c s L M y)) +
    (fun y => postTensor (N y) (radialError a θ e p 1 y)) + (fun y => postTensor (P y) (model y))
  have eq : Set.EqOn (shapeError F Z c s L model) R O := fun x hx =>
    shapeError_eq F a θ e p M c s L hL O Ω hO hΩ hw hF ha hθ he hp x hx
  refine ⟨b.1.congr eq,b.2.1,?_⟩
  intro j hj x hx
  rw [((eq.eventuallyEq_of_mem (hO.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
  exact b.2.2 j hj x hx

end CriticalEmbedding.Installation.NativeShapeJetAssembly
