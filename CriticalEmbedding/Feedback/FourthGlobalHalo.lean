import CriticalEmbedding.Feedback.FreshCenterOverlap
import CriticalEmbedding.Endpoint.MeanKernelCompatibility
import CriticalEmbedding.Endpoint.GaussianMaterialCoefficients
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! A positive-width Gaussian room as a genuine global symmetric tensor.
The mathematical localization is at the observer (12w), not the emitting
mask (4w). The tails not absorbed by this localization are charged separately. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Phase1
open Installation Installation.NativeAccelerationJets Continuation Endpoint Correction.Phase1
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {v : ℝ // 0 < v}
local notation "IM" => 𝓘(ℝ,X)
local notation "Answer" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "B₀" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Assemble the actual owner slots in the same orthonormal basis.
The order of both slots is kept. -/
def haloForm (v : Fin n → Fin n → ℝ) : ChartForm (CriticalEmbedding.E n) :=
  ∑ a : Fin n, ∑ l : Fin n, v a l •
    (((B₀).coord a).toContinuousLinearMap.smulRight ((B₀).coord l).toContinuousLinearMap)

theorem haloForm_slot (v : Fin n → Fin n → ℝ) (a l : Fin n) :
    haloForm v (B₀ a) (B₀ l) = v a l := by
  simp [haloForm, ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply]

theorem haloForm_symmetric (v : Fin n → Fin n → ℝ) (same : ∀ a l, v a l = v l a)
    (u t : X) : haloForm v u t = haloForm v t u := by
  unfold haloForm
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro l _
  rw [same l a]
  ring

private theorem halo_scalar_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set X} {a : X → ℝ} {f : X → V}
    (ha : ContDiffOn ℝ ∞ a s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x ↦ a x • f x) s := ha.smul hf

private theorem halo_scalar_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : X} {a : X → ℝ} {f : X → V}
    (ha : ContDiffAt ℝ ∞ a z) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun x ↦ a x • f x) z := ha.smul hf

/-- No regularity of the angular slots outside the closed 12w buffer is used.
In particular the analytic extension is not a new choice of intensity. -/
theorem actual_halo_tensor (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (c : X) (w : Pos) (Ω : Set X)
    (opened : IsOpen Ω) (inside : Ω ⊆ e.target)
    (paid : Metric.closedBall c (12*(w:ℝ)) ⊆ Ω)
    (V : Fin n → Fin n → X → ℝ)
    (regular : ∀ a l, ContDiffOn ℝ ∞ (V a l) Ω)
    (symm : ∀ z ∈ Ω, ∀ a l, V a l z = V l a z) :
    let χ := materialPhysicalBump e c (freshObserverWidth w)
    let cut := materialChartPart e χ
    let B := fun z : X ↦ haloForm (fun a l ↦ V a l z)
    ∃ H : Answer,
      (∀ p : M, p ∉ tsupport χ → H.val p = 0) ∧
      (∀ z ∈ e.target, ∀ a l, chartTensorField e H.val z (B₀ a) (B₀ l) =
        cut z * V a l z) ∧
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob H.val) ob.target ∧
        ∀ y ∈ ob.target, ob.symm y ∈ e.source →
          let back := (e : M → X) ∘ (ob.symm : X → M)
          chartTensorField ob H.val y =
            χ (ob.symm y) • (B (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y)) := by
  intro χ cut B
  have small : Metric.closedBall c (4*(freshObserverWidth w:ℝ)) ⊆ Ω := by
    refine (Metric.closedBall_subset_closedBall ?_).trans paid
    change 4*(3*(w:ℝ)) ≤ 12*(w:ℝ)
    linarith only [w.property]
  have hold (x : M) (hx : x ∈ tsupport χ) : x ∈ e.source ∧ e x ∈ Ω := by
    have h := materialPhysicalBump_support_read e c _ (small.trans inside) hx
    exact ⟨h.1,small (Metric.mem_closedBall.mpr h.2)⟩
  let H : Answer :=
    ⟨fun p ↦ χ p • (maximalTensorReconstruct e B p).toLinearMap₁₂,by
      intro p
      constructor
      intro u v
      simp only [LinearMap.smul_apply,smul_eq_mul]
      by_cases active : χ p = 0
      · simp [active]
      have ok := (hold p (subset_tsupport _ active)).2
      exact congrArg (χ p * ·) (haloForm_symmetric _ (symm _ ok)
        (forwardChartFrame e p u) (forwardChartFrame e p v))⟩
  have gone (p : M) (hp : p ∉ tsupport χ) : H.val p = 0 := by
    change χ p • _ = _
    rw [image_eq_zero_of_notMem_tsupport hp,zero_smul]
  have view (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M)
      (y : X) (hy : y ∈ ob.target) (src : ob.symm y ∈ e.source) :
      let back := (e : M → X) ∘ (ob.symm : X → M)
      chartTensorField ob H.val y =
        χ (ob.symm y) • (B (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y) := by
    intro back
    have rebuild := maximalTensorCoordinates_reconstruct he ho hy src B
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun T : ChartForm X ↦ χ (ob.symm y) * T u v) rebuild
  refine ⟨H,gone,?_,?_⟩
  · intro z hz a l
    have eq := view e he z hz (e.map_target hz)
    have germ : (e : M → X) ∘ (e.symm : X → M) =ᶠ[𝓝 z] id :=
      eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun y hy ↦ e.right_inv hy)
    dsimp only at eq
    rw [eq,germ.fderiv_eq (𝕜:=ℝ),fderiv_id]
    dsimp only [B,cut,Function.comp_apply]
    rw [materialChartPart_on_target e χ hz,e.right_inv hz]
    exact congrArg (χ (e.symm z) * ·) (haloForm_slot (fun i j ↦ V i j z) a l)
  intro ob ho
  refine ⟨?_,view ob ho⟩
  have smooth : ContDiffOn ℝ ∞ B Ω := by
    unfold B haloForm
    apply ContDiffOn.sum (s:=Finset.univ)
    intro a _
    apply ContDiffOn.sum (s:=Finset.univ)
    intro l _
    exact halo_scalar_on (V:=ChartForm X) (regular a l) contDiffOn_const
  intro y hy
  by_cases hit : ob.symm y ∈ tsupport χ
  · let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
    let back := (e : M → X) ∘ (ob.symm : X → M)
    have op : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have seen : y ∈ U := ⟨hy,(hold _ hit).1⟩
    have backSmooth : ContDiffOn ℝ ∞ back U := maximalTransition_contDiffOn he ho
    have insideB : back y ∈ Ω := (hold _ hit).2
    have mask : ContDiffAt ℝ ∞ (χ ∘ (ob.symm : X → M)) y :=
      (((materialPhysicalBump_contMDiff e he c (freshObserverWidth w) (small.trans inside)).contMDiffAt.comp y
        (contMDiffAt_symm_of_mem_maximalAtlas ho hy))).contDiffAt
    have pair := backSmooth.fderiv_of_isOpen op (m:=∞) (by simp)
    have pull : ContDiffAt ℝ ∞ (fun z ↦ (B (back z)).bilinearComp
        (fderiv ℝ back z) (fderiv ℝ back z)) y := by
      let W := U ∩ back ⁻¹' Ω
      have ow : IsOpen W := backSmooth.continuousOn.isOpen_inter_preimage op opened
      have bs : ContDiffOn ℝ ∞ (B ∘ back) W :=
        smooth.comp (backSmooth.mono inter_subset_left) (fun _ h ↦ h.2)
      exact (chartForm_pullback_contDiffOn bs (pair.mono inter_subset_left)).contDiffAt
        (ow.mem_nhds ⟨seen,insideB⟩)
    refine ((halo_scalar_at (V:=ChartForm X) mask pull).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [op.mem_nhds seen] with z hz
    exact view ob ho z hz.1 hz.2
  · have off : ∀ᶠ z in 𝓝 y, ob.symm z ∉ tsupport χ :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hy)).preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hit)
    have zero : chartTensorField ob H.val =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [off] with z hz
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      change H.val (ob.symm z) (inverseChartTangent ob z u) (inverseChartTangent ob z v) = 0
      rw [gone _ hz] <;> rfl
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

/-- The 16w_b buffered room is distinct from the quoted jet scale.
Only the *fixed* ratio 24 is available to this conversion. -/
theorem halo_observer_price (J : ℕ) :
    ∃ B > (0:ℝ), ∀ (e : OpenPartialHomeomorph M X) (c : X) (w_b w : Pos),
      Metric.closedBall c (16*(w_b:ℝ)) ⊆ e.target →
      (w:ℝ) ≤ 24*(w_b:ℝ) →
      WeightedJetBound J w univ
        (materialChartPart e (materialPhysicalBump e c (freshObserverWidth w_b))) (24^J * B) := by
  obtain ⟨B,pos,quote⟩ := fresh_observer_charge (n:=n) (M:=M) J
  refine ⟨B,pos,?_⟩
  intro e c w_b w outer less
  refine ⟨by positivity,?_⟩
  intro r hr z hz
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le less r) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 24) hr)
    ((quote e c w_b outer).2 r hr z hz) (by exact mul_nonneg (pow_nonneg w_b.property.le _) (norm_nonneg _))
    (by positivity)

/-- Both the zero- and positive-width integrals have exactly the same
observer cut. The only deleted term is visible with coefficient 1−χ,
and vanishes as a germ on the full reach of the original emission. -/
theorem halo_pair_balance (e : OpenPartialHomeomorph M X)
    (c : X) (w_b : Pos)
    (outer : Metric.closedBall c (16*(w_b:ℝ)) ⊆ e.target)
    (V₀ V : Fin n → Fin n → X → ℝ) (H₀ H : Answer) (gain : ℝ) (a l : Fin n) :
    let χ := materialChartPart e (materialPhysicalBump e c (freshObserverWidth w_b))
    let read := fun R : Answer ↦ fun y ↦ chartTensorField e R.val y (B₀ a) (B₀ l)
    (∀ y ∈ e.target, read H₀ y = χ y * V₀ a l y) →
    (∀ y ∈ e.target, read H y = χ y * V a l y) →
    (∀ y ∈ e.target,
      gain*(read H y-read H₀ y) = gain*χ y*(V a l y-V₀ a l y) ∧
      gain*(V a l y-read H y) = gain*(1-χ y)*V a l y) ∧
    ∀ x z : X, dist z c ≤ 4*(w_b:ℝ) → dist x z ≤ (w_b:ℝ) →
      read H =ᶠ[𝓝 x] V a l ∧ read H₀ =ᶠ[𝓝 x] V₀ a l := by
  intro χ read h₀ h
  constructor
  · intro y hy
    rw [h₀ y hy,h y hy]
    constructor <;> ring
  intro x z live flight
  obtain ⟨inside,one⟩ := fresh_observer_plateau e c z x w_b outer live flight
  constructor
  · filter_upwards [e.open_target.mem_nhds inside,one] with y hy hy₁
    unfold χ at h
    rw [h y hy,materialChartPart_on_target e _ hy]
    exact (congrArg (fun u : ℝ ↦ u*V a l y) hy₁).trans (one_mul _)
  · filter_upwards [e.open_target.mem_nhds inside,one] with y hy hy₁
    unfold χ at h₀
    rw [h₀ y hy,materialChartPart_on_target e _ hy]
    exact (congrArg (fun u : ℝ ↦ u*V₀ a l y) hy₁).trans (one_mul _)

section Angular
open MeasureTheory
variable {S : Type} {Θ : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace Θ] {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ} {k : ℕ}
  (N : NormalMeanChart S k F e σ)
  (A : (z : N.domain) → PhysicalMeanCover N z.1 z.2 Θ)

/-- Per-sheet Haar readings already contain the true squared strength of the frame.
This is the original full zero operator, before removing any normal component. -/
theorem halo_zero_read (tab : MaterialPrimaryTable A) (H : N.domain → StrongDual ℝ S)
    (z : N.domain) (b : ℝ) (s : S) :
    let selected := fitMeanField A 0 b H
    tab.operator 0 selected z s =
      ∑ l, ∑ a, selected z l a *
        (∫ θ, N.primaryIntegrand z.val (((A z).menu l).mark a θ) s ∂(((A z).menu l).law a)) := by
  intro selected
  rw [tab.operator_zero]
  simp only [leadingMeanField,PhysicalMeanCover.leading,PhysicalMeanMenu.fullMean,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro a _
  rw [PhysicalMeanMenu.column,NormalMeanChart.primaryColumn,
    ContinuousLinearMap.integral_apply (((A z).menu l).integrable a)]

/-- At the actual 0-width Gaussian coefficient, use precisely the same
ground slots that are used in the localized difference. -/
theorem halo_zero_operator (tab : MaterialPrimaryTable A) (H : N.domain → StrongDual ℝ S)
    (z : N.domain) (b : ℝ) :
    tab.operator 0 (fitMeanField A 0 b H) z =
      ∑ l, ∑ a, (fitMeanField A 0 b H z l a) •
        (∫ θ, N.primaryIntegrand z.val (((A z).menu l).mark a θ) ∂(((A z).menu l).law a)) := by
  rw [tab.operator_zero] <;> rfl


/-- Reindex the *whole* zero-mode tensor from the original sheets, not
a separate choice of weights for each observed slot. The scalar factor
is outside the weighted Haar law and used only once. -/
theorem halo_common_sheets (tab : MaterialPrimaryTable A) (T : N.domain → StrongDual ℝ S)
    (b : ℝ) (z : N.domain) {J : Type*} [Fintype J]
    (labels : J ≃ ((i : Fin (A z).count) × Fin ((A z).menu i).count))
    (density : J → ℝ) (same : ∀ j, density j = fitMeanField A 0 b T z (labels j).1 (labels j).2)
    (s : S) :
    tab.operator 0 (fitMeanField A 0 b T) z s =
      ∑ j, density j *
        (∫ θ, N.primaryIntegrand z.val (((A z).menu (labels j).1).mark (labels j).2 θ) s
          ∂(((A z).menu (labels j).1).law (labels j).2)) := by
  let term := fun u : (i : Fin (A z).count) × Fin ((A z).menu i).count ↦
    fitMeanField A 0 b T z u.1 u.2 *
      (∫ θ, N.primaryIntegrand z.val (((A z).menu u.1).mark u.2 θ) s
        ∂(((A z).menu u.1).law u.2))
  rw [halo_zero_read N A tab T z b s]
  refine (Fintype.sum_sigma term).symm.trans ((labels.sum_comp term).symm.trans ?_)
  apply Finset.sum_congr rfl
  intro j _
  rw [same j] <;> rfl

/-- Actual zero-width response on all owner slots, with one common gain.
The observer gate disappears here only because the *source* is supported
in the closed inner 4w room. This identity is on the full stress space. -/
theorem halo_ground_slots (tab : MaterialPrimaryTable A) (T : N.domain → StrongDual ℝ S)
    (b gain : ℝ) (z : N.domain) (c : X) (w : Pos)
    (outer : Metric.closedBall c (16*(w:ℝ)) ⊆ e.target)
    (α : ℝ) (live : α ≠ 0 → dist z.val c ≤ 4*(w:ℝ))
    (H₀ : Answer) (V₀ : Fin n → Fin n → ℝ)
    (read : ∀ a l, chartTensorField e H₀.val z.val (B₀ a) (B₀ l) =
      materialChartPart e (materialPhysicalBump e c (freshObserverWidth w)) z.val * V₀ a l)
    (origin : ∀ a l, gain * V₀ a l = α^2 *
      (∑ i, ∑ r, fitMeanField A 0 b T z i r *
        (∫ θ, N.primaryIntegrand z.val (((A z).menu i).mark r θ)
          (N.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l)))
          ∂(((A z).menu i).law r)))) :
    gain • integerFeedbackStressRead N.stress (chartTensorField e H₀.val z.val) =
      α^2 • tab.operator 0 (fitMeanField A 0 b T) z := by
  let cut := materialChartPart e (materialPhysicalBump e c (freshObserverWidth w))
  have mask : cut z.val * α^2 = α^2 := by
    by_cases zero : α = 0
    · simp [zero]
    have h := fresh_observer_plateau e c z.val z.val w outer (live zero)
      (by rw [dist_self]; exact w.property.le)
    unfold cut
    rw [materialChartPart_on_target e _ h.1]
    exact (congrArg (fun r : ℝ ↦ r * α^2) h.2.self_of_nhds).trans (one_mul _)
  let Q := tab.operator 0 (fitMeanField A 0 b T) z
  have slot (a l : Fin n) :
      gain * chartTensorField e H₀.val z.val (B₀ a) (B₀ l) =
        α^2 * Q (N.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l))) := by
    have step : gain * V₀ a l = α^2 *
        Q (N.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l))) := by
      unfold Q
      rw [halo_zero_read N A tab T z b]
      exact origin a l
    rw [read a l]
    change gain * (cut z.val * V₀ a l) = _
    rw [mul_left_comm,step,← mul_assoc,mask]
  apply N.nativeSlotMap_injective
  funext p
  rcases p with ⟨a,l⟩
  change gain * integerFeedbackStressRead N.stress (chartTensorField e H₀.val z.val)
      (N.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l))) =
    α^2 * Q (N.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l)))
  rw [integerFeedbackStressRead_product,← mul_div_assoc,mul_add,slot a l,slot l a,
    symmetricSquareProduct_comm X (B₀ l) (B₀ a)]
  ring

end Angular

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
