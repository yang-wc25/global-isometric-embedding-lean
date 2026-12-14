import CriticalEmbedding.Feedback.PhysicalSheetAtoms
import CriticalEmbedding.Feedback.PhysicalOriginalAngles

/-! The coordinates in the joint rule are product coordinates. Pull back
an arbitrary multilinear reading on one original sheet along the actual
linear projection. This preserves its degree and identifies the integral
with respect to the unnormalised sheet measure. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Topology Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {p : ℕ} {Y : Fin p → Type*} [∀ j, NormedAddCommGroup (Y j)]
  [∀ j, NormedSpace ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

theorem projected_sheet_moments (compact : ∀ j, IsCompact (K j))
    (mass : ∀ j, 0 < compactMaterialHaar (K j) (μ j) univ) (j : Fin p)
    {q L : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] :
    let V := ∀ i, Y i
    let body := univ.pi K
    let full := compactMaterialHaar body (Measure.pi μ)
    let single := compactMaterialHaar (K j) (μ j)
    ∀ R : PositiveMomentRule (samplingProbability full)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes V) q) (coords body)) L,
    ∀ k ≤ q, ∀ T : Y j [×k]→L[ℝ] B,
      (∑ i, (single.real univ * R.weight i) • T (fun _ => (R.node i).val j)) =
        ∫ θ : K j, T (fun _ => θ.val) ∂single := by
  intro V body full single R k hk T
  have cmp : IsCompact body := isCompact_univ_pi compact
  letI : CompactSpace ↥body := isCompact_iff_compactSpace.mp cmp
  letI : CompactSpace ↥(K j) := isCompact_iff_compactSpace.mp (compact j)
  letI : IsFiniteMeasure full := (compactMaterialHaar_spec _ _ cmp).1
  letI : IsFiniteMeasure single := (compactMaterialHaar_spec _ _ (compact j)).1
  let density := ((complementMass μ K j)⁻¹).toNNReal
  obtain ⟨_,positive,price,_⟩ := projected_sheet_atoms μ K compact mass j
  have factor : full.real univ * (density:ℝ) = single.real univ := price
  have pos : full univ ≠ 0 := by
    intro hz
    have zero : full.real univ = 0 := by rw [measureReal_def,hz,ENNReal.toReal_zero]
    rw [zero,zero_mul] at factor
    exact positive.ne factor
  letI : IsProbabilityMeasure (samplingProbability full) := samplingProbability_univ full pos
  let e := euclidean V
  let read : EuclideanSpace ℝ (Axes V) →L[ℝ] Y j :=
    (ContinuousLinearMap.proj j).comp e.symm.toContinuousLinearMap
  let F := fun θ : body => T (fun _ => θ.val j)
  have diag (θ : body) :
      (T.compContinuousLinearMap (fun _ => read)) (fun _ => angularVector (coords body) θ) = F θ := by
    change T (fun _ => (e.symm (e θ.val)) j) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have cont : Continuous (coords body) :=
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.continuous.comp continuous_subtype_val
  have exactProd := R.angular_multilinear_exact cont hk (T.compContinuousLinearMap (fun _ => read))
  simp_rw [diag] at exactProd
  let g := fun θ : K j => T (fun _ => θ.val)
  have paid : Integrable g single := compact_source_integrable single g
    (T.cont.comp (continuous_pi (fun _ => continuous_subtype_val)))
  have projected := (material_integral_projection μ K compact mass j g paid).2
  unfold materialAngleLaw at projected
  rw [withDensity_const,integral_smul_measure,ENNReal.coe_toReal] at projected
  change (density:ℝ) • (∫ θ, F θ ∂full) = ∫ θ, g θ ∂single at projected
  change (∑ i, (single.real univ * R.weight i) • F (R.node i)) = ∫ θ, g θ ∂single
  rw [← projected,← samplingProbability_integral full F,← exactProd,← factor]
  simp only [Finset.smul_sum,mul_smul]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

#print axioms projected_sheet_moments
end CriticalEmbedding.Endpoint.PhysicalAngles
