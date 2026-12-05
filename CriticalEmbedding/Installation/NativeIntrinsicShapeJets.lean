import CriticalEmbedding.Installation.NativePhysicalShapePolar

/-! One radius for the whole finite-grade shape bound and its intrinsic
interpretation in the actual newly fitted graph. -/
noncomputable section
open Set GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeShapeJetIdentity CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativePhysicalShapePolar CriticalEmbedding.Installation.NativePhysicalShapeJets
open CriticalEmbedding.Installation.NativeCircleProfilePrice CriticalEmbedding.Installation.NativeShapeJetAssembly
open CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativeIntrinsicShapeJets
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V
private local instance hessGroup : NormedAddCommGroup Hess := inferInstance
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance

/-- The same actual tensor has the stated finite-grade bound and agrees
at each evaluation with the actual normal polar isometry on the fitted
row. The gap is deduced from the unit circle's physical input jets. -/
theorem exists_intrinsic_shape_jets (J : ℕ) (φ : D → ℝ) {S Ω : Set D} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsΩ : S ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (b R : ℝ) (hb : 0<b) (hR : 0≤R) :
    ∃ K > 0, ∃ δ > 0, ∀ (L : ℝ), 0<L → ∀ (c : D) (s r : {t : ℝ // 0<t}), (s:ℝ)≤1 → (s:ℝ)≤r →
    L*(s:ℝ)≤δ → ∀ (O : Set D), IsOpen O → ∀ (F : D → V) (a : D → ℝ) (e p : D → V) (M : D → Hess) (eOld : ℝ),
    let point := fun y : D => c+(s:ℝ) • y
    (∀ y ∈ O, point y ∈ S) → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ a Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
    (∀ y ∈ O, ∀ v, b*‖v‖ ≤ ‖fderiv ℝ F (point y) v‖) →
    (∀ j ≤ J+2, ∀ y ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (point y)‖ ≤ R) →
    WeightedJetBound (J+2) r (point '' O) a R → WeightedJetBound (J+2) r (point '' O) e R →
    WeightedJetBound (J+2) r (point '' O) p R →
    (∀ j ≤ J+1, ∀ y ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) φ (point y)‖ ≤ R) →
    (∀ y ∈ O, ∀ v w, M y v w ∈ firstJetNormal (fderiv ℝ F (point y))) →
    (∀ y ∈ O, e (point y) ∈ firstJetNormal (fderiv ℝ F (point y)) ∧ p (point y) ∈ firstJetNormal (fderiv ℝ F (point y))) →
    JetBudget J nativeScale O O M R → JetBudget J nativeScale O O (oldRowError F c s L M) eOld →
    let θ := nativePhase φ c s
    let Z := circlePosition (a ∘ point) θ (e ∘ point) (p ∘ point) 1
    let purchase := radialPurchase (a ∘ point) θ (e ∘ point) (p ∘ point)
    JetBudget J nativeScale O O (shapeError F Z c s L (M+purchase)) (K*(eOld+(s:ℝ)/r+L*(s:ℝ))) ∧
    let P := nativePosition F c s
    let μ := L*(s:ℝ)
    let Q := P+circlePosition (a ∘ point) θ (e ∘ point) (p ∘ point) μ
    ∀ x ∈ O, ∀ v w : D,
      let old := firstJetNormal (fderiv ℝ P x)
      let new := firstJetNormal (fderiv ℝ Q x)
      let row := (M+purchase) x v w
      ∃ (gap : ‖new.starProjection-old.starProjection‖ < 1) (mem : row ∈ old),
        shapeError F Z c s L (M+purchase) x v w =
          μ⁻¹ • new.starProjection (hessian Q x v w) - (actualNormalPolarEquiv new old gap ⟨row,mem⟩ : V) := by
  obtain ⟨C,hC,d,hd,shape⟩ := exists_physical_shape_jets (N:=N) J φ hS hΩ hsΩ hφ b R hb hR
  obtain ⟨U,hU,unit⟩ := exists_unit_circle_jets (N:=N) 1 φ hS hΩ hsΩ hφ R hR
  let δ := min d ((b/6)/(U+1))
  have hδ : 0<δ := lt_min hd (by positivity)
  refine ⟨C,hC,δ,hδ,?_⟩
  intro L hL c s r hs hsr hscale O hO F a e p M eOld point hw hF ha he hp hl bf ba be bp bφ hm hn bm bold θ Z purchase
  have hd' := le_min_iff.mp hscale
  have z := shape L hL c s r hs hsr hd'.1 O hO F a e p M eOld hw hF ha he hp hl bf ba be bp bφ bm bold
  refine ⟨z,?_⟩
  intro P μ Q x hx v w old new row
  obtain ⟨hZ,bZ⟩ := unit c s r hs hsr O hO a e p hw ha he hp (truncate_budget (by omega) ba)
    (truncate_budget (by omega) be) (truncate_budget (by omega) bp)
  have hwΩ : MapsTo point O Ω := fun y hy => hsΩ (hw _ hy)
  have hpt : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hP : ContDiffOn ℝ ∞ P O :=
    ((hF.comp hpt.contDiffOn hwΩ).sub (contDiffOn_const (c:=F c))).const_smul ((s:ℝ)⁻¹)
  have hdf := (hF.contDiffAt (hΩ.mem_nhds (hwΩ hx))).differentiableAt (by simp)
  have hA : fderiv ℝ (nativePosition F c s) x = fderiv ℝ F (point x) := nativePosition_fderiv F c s x hdf
  have hu : ‖fderiv ℝ Z x‖ ≤ U := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using bZ.2 1 le_rfl x hx
  have hμ : 0≤μ := mul_nonneg hL.le s.property.le
  have hsm := (le_div_iff₀ (show 0<U+1 by linarith)).mp hd'.2
  change μ*(U+1)≤b/6 at hsm
  have small : μ*‖fderiv ℝ Z x‖ ≤ b/6 := (mul_le_mul_of_nonneg_left hu hμ).trans (by linarith)
  exact shapeError_polar_apply F (a ∘ point) θ (e ∘ point) (p ∘ point) M c s L b hL hb x v w
    ((hP.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    ((hZ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    (by simpa only [hA] using hl x hx) small (by simpa only [hA] using hm x hx v w)
    (by simpa only [hA,Function.comp_apply] using (hn x hx).1)
    (by simpa only [hA,Function.comp_apply] using (hn x hx).2)

end CriticalEmbedding.Installation.NativeIntrinsicShapeJets
