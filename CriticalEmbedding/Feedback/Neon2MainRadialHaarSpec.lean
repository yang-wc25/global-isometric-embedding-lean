import CriticalEmbedding.Feedback.RadialSamplingPrice
import CriticalEmbedding.Feedback.Neon2SubBallQuadrature

/-!
# Radial Moment Body, Haar Spec & Probability-Integral Helpers (`Neon2MainRadialHaarSpec`)

Lightweight zero-`NativeMaterialNominalShell` base module split from `Neon2MainCbkAggregate`:
1. `Neon2MainTransportSubBall.{castMarkSource, castMarkSource_heq, norm_nativeRadialSourceSplit_fst_le,
   nativeRadialBody_unitBall_geometry}`
2. `Neon2MainCbkAggregate.{prob_integral_sub_norm_le, radialMomentBody_and_haar_spec,
   nativeRadialHaar_sheet_spec, radialMomentCoordEquiv, radialMomentCoordEquiv_angularVector,
   radialMomentCoordinate_continuous}`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBall

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section GeometryAndAggregation

/-- Isometric cast between `NativeMarkSource 96 l` and `NativeMarkSource 96 k` along `l = k`. -/
def castMarkSource {l k : ℕ} (h : l = k) :
    NativeMarkSource 96 l ≃ₗᵢ[ℝ] NativeMarkSource 96 k := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

theorem castMarkSource_heq {l k : ℕ} (h : l = k) (x : NativeMarkSource 96 l) :
    HEq x (castMarkSource h x) := by
  cases h; rfl

theorem norm_nativeRadialSourceSplit_fst_le (d : ℕ) (p : NativeMarkSource 96 (d + 1)) :
    ‖(nativeRadialSourceSplit d p).1‖ ≤ ‖p‖ := by
  change max ‖p.1‖ ‖(fun i : Fin d => p.2 i.succ)‖ ≤ max ‖p.1‖ ‖p.2‖
  refine max_le_max_left ‖p.1‖ ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg p.2)]
  intro i
  exact norm_le_pi_norm p.2 i.succ

/-- Compactness, convexity, `0 ∈ interior`, and unit-ball norm bound `‖u‖ ≤ 1` for
`nativeRadialBody (nativeSamplingUnitBall d)`. -/
theorem nativeRadialBody_unitBall_geometry (d : ℕ) :
    let K := nativeRadialBody (nativeSamplingUnitBall d)
    IsCompact K ∧ Convex ℝ K ∧ (0 : NativeMarkSource 96 (d + 1)) ∈ interior K ∧
      ∀ u ∈ K, ‖u‖ ≤ 1 := by
  intro K
  have hComp : IsCompact K := nativeRadialBody_compact (nativeSamplingUnitBall_compact d)
  have hConv : Convex ℝ K :=
    ((convex_closedBall (0 : NativeMarkSource 96 d) 1).prod
      (convex_Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))).linear_preimage (nativeRadialSourceSplit d).toLinearMap
  have hZero : (0 : NativeMarkSource 96 (d + 1)) ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    have op := (Metric.isOpen_ball (x := (0 : NativeMarkSource 96 d)) (ε := 1)).prod
      (isOpen_Ioo (a := (-(1 / 2 : ℝ))) (b := (1 / 2 : ℝ)))
    have h0 : nativeRadialSourceSplit d 0 ∈
        Metric.ball (0 : NativeMarkSource 96 d) 1 ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      simp only [map_zero, mem_prod, Metric.mem_ball, dist_self, zero_lt_one, true_and, mem_Ioo]
      constructor <;> norm_num
    filter_upwards [(nativeRadialSourceSplit d).continuous.continuousAt.eventually (op.mem_nhds h0)] with t ht
    exact ⟨Metric.ball_subset_closedBall ht.1, ht.2.1.le, ht.2.2.le⟩
  refine ⟨hComp, hConv, hZero, fun u hu => ?_⟩
  have h1 : ‖(nativeRadialSourceSplit d u).1‖ ≤ 1 := by
    simpa only [nativeSamplingUnitBall, Metric.mem_closedBall, dist_zero_right] using hu.1
  have h2 : |(nativeRadialSourceSplit d u).2| ≤ 1 / 2 := abs_le.mpr hu.2
  have hu1 : ‖u.1‖ ≤ 1 := (le_max_left _ _).trans h1
  have husucc : ‖(fun i : Fin d => u.2 i.succ)‖ ≤ 1 := (le_max_right _ _).trans h1
  have hu2 : ‖u.2‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖(nativeRadialSourceSplit d u).2‖ ≤ 1
      rw [Real.norm_eq_abs]; linarith
    · exact (norm_le_pi_norm (fun j : Fin d => u.2 j.succ) j).trans husucc
  exact max_le hu1 hu2

end GeometryAndAggregation

end CriticalEmbedding.Feedback.Neon2MainTransportSubBall

namespace CriticalEmbedding.Feedback.Neon2MainCbkAggregate

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

section MeasureAndCoordHelpers

/-- Any two probability-measure integrals of functions differing everywhere by at most `δ`
differ in norm by at most `δ`. -/
theorem prob_integral_sub_norm_le {X₁ X₂ Y : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ν₁ : Measure X₁) (ν₂ : Measure X₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f₁ : X₁ → Y} {f₂ : X₂ → Y} (hf1 : Integrable f₁ ν₁) (hf2 : Integrable f₂ ν₂)
    {δ : ℝ} (hBd : ∀ x₁ x₂, ‖f₁ x₁ - f₂ x₂‖ ≤ δ) :
    ‖(∫ x₁, f₁ x₁ ∂ν₁) - (∫ x₂, f₂ x₂ ∂ν₂)‖ ≤ δ := by
  by_cases hY : CompleteSpace Y
  swap
  · obtain ⟨x₁⟩ := nonempty_of_isProbabilityMeasure ν₁
    obtain ⟨x₂⟩ := nonempty_of_isProbabilityMeasure ν₂
    rw [integral_of_not_completeSpace hY, integral_of_not_completeSpace hY, sub_zero, norm_zero]
    exact (norm_nonneg _).trans (hBd x₁ x₂)
  letI : CompleteSpace Y := hY
  have hEq1 : (∫ x₁, f₁ x₁ ∂ν₁) - (∫ x₂, f₂ x₂ ∂ν₂) =
      ∫ x₁, (f₁ x₁ - ∫ x₂, f₂ x₂ ∂ν₂) ∂ν₁ := by
    rw [integral_sub hf1 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hEq1]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hPt (x₁ : X₁) : ‖f₁ x₁ - ∫ x₂, f₂ x₂ ∂ν₂‖ ≤ δ := by
    have hEq2 : f₁ x₁ - ∫ x₂, f₂ x₂ ∂ν₂ = ∫ x₂, (f₁ x₁ - f₂ x₂) ∂ν₂ := by
      rw [integral_sub (integrable_const _) hf2, integral_const, probReal_univ, one_smul]
    rw [hEq2]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const δ)
        (ae_of_all _ fun x₂ => hBd x₁ x₂)).trans_eq
          (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const δ)
    (ae_of_all _ hPt)).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

/-- Compactness, convexity, interior origin, finite positive Haar measure, and probability
measure instance on `radialMomentBody arity`. -/
theorem radialMomentBody_and_haar_spec {k : ℕ} (arity : Fin k → ℕ) :
    IsCompact (radialMomentBody arity) ∧
    Convex ℝ (radialMomentBody arity) ∧
    (0 : radialMomentAmbient arity) ∈ interior (radialMomentBody arity) ∧
    IsFiniteMeasure (radialMomentHaar arity) ∧
    radialMomentHaar arity Set.univ ≠ 0 ∧
    0 < (radialMomentHaar arity).real Set.univ := by
  let K := radialMomentBody arity
  let laws := fun j : Fin k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (j : Fin k) := nativeMark_volume_haar (arity j)
  letI (j : Fin k) : (laws j).IsAddHaarMeasure := nativeRadialLaw_haar (k := arity j)
    (volume : Measure (NativeMarkSource 96 (arity j)))
  obtain ⟨hComp, hConv, hZero⟩ := radial_moment_body_geometry arity
  letI : Nonempty K := ⟨⟨0, interior_subset hZero⟩⟩
  have hFin : IsFiniteMeasure (radialMomentHaar arity) :=
    (compactMaterialHaar_spec K (Measure.pi laws) hComp).1
  letI : IsFiniteMeasure (radialMomentHaar arity) := hFin
  letI : (radialMomentHaar arity).IsOpenPosMeasure := radial_moment_open_pos arity
  have hPos : radialMomentHaar arity Set.univ ≠ 0 :=
    isOpen_univ.measure_ne_zero (radialMomentHaar arity) univ_nonempty
  have hRealPos : 0 < (radialMomentHaar arity).real Set.univ :=
    ENNReal.toReal_pos hPos (measure_ne_top _ _)
  exact ⟨hComp, hConv, hZero, hFin, hPos, hRealPos⟩

/-- Single-sheet radial Haar measure is finite and strictly positive. -/
theorem nativeRadialHaar_sheet_spec (d : ℕ) :
    let K := nativeRadialBody (nativeSamplingUnitBall d)
    let μ := compactMaterialHaar K (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)))
    IsCompact K ∧ IsFiniteMeasure μ ∧ μ Set.univ ≠ 0 ∧ 0 < μ.real Set.univ := by
  intro K μ
  letI : (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d))).IsAddHaarMeasure :=
    nativeRadialLaw_haar (volume : Measure (NativeMarkSource 96 d))
  have hG := nativeRadialBody_unitBall_geometry d
  have hSpec := compactMaterialHaar_spec K (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d))) hG.1
  letI : IsFiniteMeasure μ := hSpec.1
  have hPos : μ Set.univ ≠ 0 := by
    have hPush := congrArg (fun ν => ν (interior K)) hSpec.2
    rw [Measure.map_apply measurable_subtype_coe isOpen_interior.measurableSet,
      Measure.restrict_apply isOpen_interior.measurableSet, inter_eq_left.mpr interior_subset] at hPush
    have hIntPos : 0 < nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)) (interior K) :=
      isOpen_interior.measure_pos _ ⟨0, hG.2.2.1⟩
    exact (hIntPos.trans_le (hPush ▸ measure_mono (subset_univ _))).ne'
  exact ⟨hG.1, hSpec.1, hPos, ENNReal.toReal_pos hPos (measure_ne_top _ _)⟩

/-- Coordinate equivalence `EuclideanSpace ℝ (Fin (finrank ℝ (radialMomentAmbient arity))) ≃L[ℝ] radialMomentAmbient arity`
matching `radialMomentCoordinate arity` literally. -/
def radialMomentCoordEquiv {k : ℕ} (arity : Fin k → ℕ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) ≃L[ℝ] radialMomentAmbient arity :=
  (EuclideanSpace.equiv (Fin (Module.finrank ℝ (radialMomentAmbient arity))) ℝ).trans
    (Module.finBasis ℝ (radialMomentAmbient arity)).equivFun.symm.toContinuousLinearEquiv

theorem radialMomentCoordEquiv_angularVector {k : ℕ} (arity : Fin k → ℕ)
    (θ : radialMomentBody arity) :
    radialMomentCoordEquiv arity (angularVector (radialMomentCoordinate arity) θ) = θ.val := by
  change (Module.finBasis ℝ (radialMomentAmbient arity)).equivFun.symm
      (radialMomentCoordinate arity θ) = θ.val
  exact (Module.finBasis ℝ (radialMomentAmbient arity)).equivFun.symm_apply_apply θ.val

theorem radialMomentCoordinate_continuous {k : ℕ} (arity : Fin k → ℕ) :
    Continuous (radialMomentCoordinate arity) :=
  (Module.finBasis ℝ (radialMomentAmbient arity)).equivFun.toContinuousLinearEquiv.continuous.comp
    continuous_subtype_val

end MeasureAndCoordHelpers

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
