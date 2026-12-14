import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-! Angular data used by the actual positive moment rule. The law is
the original compact restriction throughout. The same coordinates give
an open box, a norm bound and the individual readings of all sheets. -/

noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped BigOperators Topology Classical Matrix.Norms.Elementwise ENNReal
namespace CriticalEmbedding.Endpoint
open SignedPencils.P04
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000

namespace PhysicalAngles
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

abbrev Axes (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Fin (Module.finrank ℝ V)

def coords (K : Set V) (θ : K) : Axes V → ℝ :=
  (Module.finBasis ℝ V).equivFun θ.val

def euclidean (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    V ≃L[ℝ] EuclideanSpace ℝ (Axes V) :=
  (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ ℝ).symm

theorem original_coordinate_box (K : Set V) (interiorZero : (0:V) ∈ interior K) :
    Continuous (coords K) ∧
    ∃ ε > (0:ℝ), Set.pi univ (fun _ => Ioo (-ε) ε) ⊆ Set.range (coords K) := by
  let L := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  refine ⟨L.continuous.comp continuous_subtype_val,?_⟩
  have nb : L.symm ⁻¹' K ∈ 𝓝 0 := by
    have inside := mem_interior_iff_mem_nhds.mp interiorZero
    exact L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using inside)
  obtain ⟨r,pos,fit⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨r/2,half_pos pos,?_⟩
  intro x hx
  have bound : ‖x‖ ≤ r/2 := (pi_norm_le_iff_of_nonneg (half_pos pos).le).mpr fun i => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(hx i (mem_univ _)).1.le,(hx i (mem_univ _)).2.le⟩
  have inBody : L.symm x ∈ K := fit (Metric.mem_ball.mpr (by
    simpa only [dist_zero_right] using bound.trans_lt (half_lt_self pos)))
  exact ⟨⟨L.symm x,inBody⟩,L.apply_symm_apply x⟩

#print axioms original_coordinate_box

theorem original_law [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (K : Set V) (compact : IsCompact K) (convex : Convex ℝ K)
    (interiorZero : (0:V) ∈ interior K) :
    let law := compactMaterialHaar K μ
    0 < law.real univ ∧ IsProbabilityMeasure (samplingProbability law) ∧
      (samplingProbability law).IsOpenPosMeasure := by
  intro law
  have dense : closure (interior K) = K :=
    (convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,interiorZero⟩).trans
      compact.isClosed.closure_eq
  letI : IsFiniteMeasure law := (compactMaterialHaar_spec K μ compact).1
  letI : law.IsOpenPosMeasure := by
    constructor
    intro U opened occupied
    obtain ⟨W,op,rfl⟩ := isOpen_induced_iff.mp opened
    obtain ⟨x,hx⟩ := occupied
    have limit : x.val ∈ closure (interior K) := dense.symm ▸ x.property
    have meets := (_root_.mem_closure_iff.mp limit) W op hx
    have mass := (op.inter isOpen_interior).measure_pos μ meets
    have push := congrArg (fun ν : Measure V => ν W) (compactMaterialHaar_spec K μ compact).2
    rw [Measure.map_apply measurable_subtype_coe op.measurableSet,Measure.restrict_apply op.measurableSet] at push
    change compactMaterialHaar K μ _ ≠ 0
    rw [push]
    have fits : W ∩ interior K ⊆ W ∩ K := fun _ h => ⟨h.1,interior_subset h.2⟩
    exact (mass.trans_le (measure_mono fits)).ne'
  have live : (univ : Set K).Nonempty := ⟨⟨0,interior_subset interiorZero⟩,mem_univ _⟩
  have nonzero := isOpen_univ.measure_ne_zero law live
  exact ⟨ENNReal.toReal_pos nonzero (measure_ne_top law _),
    samplingProbability_univ law nonzero,samplingProbability_openPos law⟩

#print axioms original_law

abbrev Sources {s : ℕ} (arity : Fin s → ℕ) :=
  (j : Fin s) → NativeMarkSource 96 (arity j)

def projection {s : ℕ} (arity : Fin s → ℕ) (j : Fin s) :
    EuclideanSpace ℝ (Axes (Sources arity)) →L[ℝ] NativeMarkSource 96 (arity j) :=
  (ContinuousLinearMap.proj j).comp (euclidean (Sources arity)).symm.toContinuousLinearMap

/-- At each angular label, the chart used for Taylor differentiation
reads precisely the corresponding component of the original mark. -/
theorem projection_read {s : ℕ} (arity : Fin s → ℕ) (j : Fin s)
    (K : Set (Sources arity)) (θ : K) :
    projection arity j (angularVector (coords K) θ) = θ.val j := by
  change ((euclidean (Sources arity)).symm (euclidean (Sources arity) θ.val)) j = θ.val j
  rw [ContinuousLinearEquiv.symm_apply_apply]

#print axioms projection_read

/-- No choice of material room or sampling radius occurs before this
bound. The finite layouts include all enlarged radial arities by taking
their upper bound one larger. -/
theorem finite_projection_price (count maxArity : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ s ≤ count, ∀ arity : Fin s → ℕ, (∀ j, arity j ≤ maxArity) →
      (∀ j, ‖projection arity j‖ ≤ B) ∧
      ∀ K : Set (Sources arity), ∀ θ : K, ‖θ.val‖ ≤ 1 → ‖angularVector (coords K) θ‖ ≤ B := by
  let Layout := Σ s : Fin (count+1), Fin s.val → Fin (maxArity+1)
  let rate := fun l : Layout =>
    let e := euclidean (Sources (fun j : Fin l.1.val => (l.2 j).val))
    max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖
  have nn (l : Layout) : 0 ≤ rate l := (norm_nonneg _).trans (le_max_left _ _)
  let B := 1+∑ l : Layout, rate l
  have one : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => nn l)
  refine ⟨B,one,?_⟩
  intro s hs arity ha
  let l : Layout := ⟨⟨s,Nat.lt_succ_of_le hs⟩,fun j => ⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  have term : rate l ≤ ∑ u : Layout, rate u :=
    Finset.single_le_sum (fun u _ => nn u) (Finset.mem_univ l)
  have total : rate l ≤ B := term.trans (le_add_of_nonneg_left zero_le_one)
  let e := euclidean (Sources arity)
  have forward : ‖e.toContinuousLinearMap‖ ≤ B := (le_max_left _ _).trans total
  have backward : ‖e.symm.toContinuousLinearMap‖ ≤ B := (le_max_right _ _).trans total
  constructor
  · intro j
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans one)
    intro x
    exact (norm_le_pi_norm (e.symm x) j).trans ((e.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right backward (norm_nonneg _)))
  · intro K θ hθ
    exact (e.toContinuousLinearMap.le_opNorm θ.val).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hθ).trans forward)

#print axioms finite_projection_price
end PhysicalAngles
end CriticalEmbedding.Endpoint
