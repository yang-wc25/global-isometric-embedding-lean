import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainDrivenStages
import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Feedback.RadialSamplingPrice
import CriticalEmbedding.Feedback.Neon2MainCokernelFloor
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets
import CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

/-!
# Finite `cbk` & `(count, arity)` Profile Aggregation for Room Transport (`Neon2MainCbkAggregate`)

Aggregates ALL remaining compact-tube cell bounds and finite `(count, arity)` profile prices
required by `Neon2MainRoomTransportPack` and `Neon2MainSingleBandSolver`:

1. **`prob_integral_sub_norm_le`**:
   6-line Bochner perturbation bound between ANY two probability integrals when pointwise
   oscillation is bounded by `δ` (drives sub-ball vs full-ball cone margin `γ / 2 → γ / 4`!).
2. **`radialMomentHaar_spec` & `radialMomentCoordEquiv`**:
   Finite-positive Haar measure, `IsProbabilityMeasure (samplingProbability (radialMomentHaar arity))`,
   and the exact coordinate equiv identifying `angularVector (radialMomentCoordinate arity) θ` with `θ.val`.
3. **`cbk_halfRadius_cokernel_and_box_bounds`**:
   Aggregates `Neon2MainCokernelFloor.cell_halfRadius_cokernel_and_box_bounds` across `cbk`.
4. **`cbk_halfRadius_pullback_slow_jets`**:
   Aggregates `Neon2MainCellSlowJets.cell_halfRadius_pullback_slow_jets` across `cbk` and all
   `dim ≤ dimMax` (`Ang = EuclideanSpace ℝ (Fin dim)`).
5. **`cbk_halfRadius_groundStress_lip_and_jets`**:
   Aggregates `Neon2MainCellSlowJets.cell_halfRadius_groundStress_lip_and_jets` across `cbk`.
6. **`exists_uniform_subBall_quadrature_and_angNorm_prices`**:
   Aggregates `‖radialMomentCoordEquiv‖`, single-sheet Haar mass bounds `[m_mass, M_mass]`, and
   `Neon2MainRoomTransportSolver.room_hermitian_quadrature_error` across all `(count, arity)`
   profiles (`count ≤ sheetsCap`, `arity j ≤ arityCap`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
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
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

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
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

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

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Probability-Integral Perturbation & Radial Moment Coordinate Equiv -/

section MeasureAndCoordHelpers

/-- Any two probability-measure integrals of functions differing everywhere by at most `δ`
differ in norm by at most `δ`. -/
theorem prob_integral_sub_norm_le {X₁ X₂ Y : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ν₁ : Measure X₁) (ν₂ : Measure X₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f₁ : X₁ → Y} {f₂ : X₂ → Y} (hf1 : Integrable f₁ ν₁) (hf2 : Integrable f₂ ν₂)
    {δ : ℝ} (hBd : ∀ x₁ x₂, ‖f₁ x₁ - f₂ x₂‖ ≤ δ) :
    ‖(∫ x₁, f₁ x₁ ∂ν₁) - (∫ x₂, f₂ x₂ ∂ν₂)‖ ≤ δ := by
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

/-! ## Section 2: Finite `cbk` Half-Radius Tube Aggregations -/

section CbkAggregations

universe uM uL

/-- Finite `cbk` aggregation of `Neon2MainCokernelFloor.cell_halfRadius_cokernel_and_box_bounds`. -/
theorem cbk_halfRadius_cokernel_and_box_bounds
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} (hDimS : Module.finrank ℝ (StressCoordinateModel n) = qFrame + n)
    {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i))) :
    let Out := E qFrame
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ c_pd M_ξ M_br M_ll : ℝ,
      0 < c_pd ∧ 0 < M_ξ ∧ 0 < M_br ∧ 0 < M_ll ∧
      (∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := α • src.chart (1, cell.angle pt)
              let H := α • cell.hessian pt
              (∀ v : EuclideanSpace ℂ (Fin n),
                c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
              ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖cell.right pt a‖ ≤ M_br) ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ M_ll) ∧
              Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
              NativePhysicalSampleAt j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ c_intr : ℝ, 0 < c_intr ∧
          ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
            let T := cbk.template i side room
            let cell := T.cell k
            let src := T.source k.val
            let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
              (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
                   outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
              ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
                (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, cell.sectionPoint w + scale • t)
                  let ξ := α • src.chart (1, cell.angle pt)
                  ∀ q : StressCoordinateModel n, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (cell.left pt) q := by
  classical
  intro Out met eb
  let Idx := Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  let P_pred : Idx → ℝ → ℝ → ℝ → ℝ → Prop := fun idx cp mx mbr mll =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := cbk.template i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := α • src.chart (1, cell.angle pt)
          let H := α • cell.hessian pt
          (∀ v : EuclideanSpace ℂ (Fin n),
            cp * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
          ‖ξ‖ ≤ mx ∧ (∀ a : Fin 2, ‖cell.right pt a‖ ≤ mbr) ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ mll) ∧
          Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
          NativePhysicalSampleAt j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H
  let Q_pred : Idx → ℝ → ℝ → Prop := fun idx I_row ci =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := cbk.template i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := α • src.chart (1, cell.angle pt)
          ∀ q : StressCoordinateModel n, ci * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (cell.left pt) q
  have hPmono : ∀ idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂, c₂ ≤ c₁ → m₁ ≤ m₂ → b₁ ≤ b₂ → l₁ ≤ l₂ →
      P_pred idx c₁ m₁ b₁ l₁ → P_pred idx c₂ m₂ b₂ l₂ := by
    intro idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂ hc hm hb hl hP z_anc hz w hw sc hsc t ht α hα
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP z_anc hz w hw sc hsc t ht α hα
    exact ⟨fun v => (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖)).trans (h1 v),
      h2.trans hm, fun a => (h3 a).trans hb, fun a => (h4 a).trans hl, h5, h6⟩
  have hQmono : ∀ idx I c₁ c₂, c₂ ≤ c₁ → Q_pred idx I c₁ → Q_pred idx I c₂ := by
    intro idx I c₁ c₂ hc hQ z_anc hz w hw hinv sc hsc t ht α hα q
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖q‖)).trans (hQ z_anc hz w hw hinv sc hsc t ht α hα q)
  have hEach : ∀ idx : Idx, ∃ c m b l : ℝ, 0 < c ∧ 0 < m ∧ 0 < b ∧ 0 < l ∧ P_pred idx c m b l ∧
      ∀ I : ℝ, 0 ≤ I → ∃ ci : ℝ, 0 < ci ∧ Q_pred idx I ci := by
    rintro ⟨i, side, room, k⟩
    exact cell_halfRadius_cokernel_and_box_bounds hDimS (cbk.template i side room)
      (hsmoothShape i) (hsmoothJet i) (fun _ d => nativeSamplingUnitBall_compact d) k
  obtain ⟨c_pd, M_ξ, M_br, M_ll, hc, hm, hb, hl, hPall, hQall⟩ :=
    finite_halfRadius_cokernel_and_box_bounds P_pred Q_pred hPmono hQmono hEach
  refine ⟨c_pd, M_ξ, M_br, M_ll, hc, hm, hb, hl, fun i side room k => hPall ⟨i, side, room, k⟩, fun I hI => ?_⟩
  obtain ⟨ci, hci, hQi⟩ := hQall I hI
  exact ⟨ci, hci, fun i side room k => hQi ⟨i, side, room, k⟩⟩

/-- Finite `cbk × Fin (dimMax + 1)` aggregation of `Neon2MainCellSlowJets.cell_halfRadius_pullback_slow_jets`. -/
theorem cbk_halfRadius_pullback_slow_jets
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (Q_quad dimMax : ℕ) (R_row₂ C_ratio : ℝ) (hR : 0 ≤ R_row₂) (hC : 0 ≤ C_ratio) :
    let Out := E qFrame
    let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
    let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
    ∃ L_hx L_slow : ℝ, 1 ≤ L_hx ∧ 0 ≤ L_slow ∧
      ∀ (dim : ℕ), dim ≤ dimMax →
      ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let K_shift : Set (NativeMarkSource 96 cell.d) :=
          (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
        let nominal : Stem → Raw := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ (stem : Stem) (O_big : Set (E n)) (opObig : IsOpen O_big)
          (b w_big : Pos) (hbw : (b : ℝ) ≤ (w_big : ℝ))
          (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
          (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
          (row : E n → (StressCoordinateModel n →L[ℝ] Out)) (hRowSm : ContDiffOn ℝ ∞ row O_big)
          (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
          (hRowDerivJet : WeightedJetBound Q_quad w_big O_big (fderiv ℝ row) R_row₂)
          (hInTube : ∀ x ∈ O_big, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
          (c₀ : E n) (Ω_u : Set (E n × EuclideanSpace ℝ (Fin dim))) (opΩu : IsOpen Ω_u)
          (hMaps : MapsTo (fun q : E n × EuclideanSpace ℝ (Fin dim) => c₀ + (b : ℝ) • q.1) Ω_u O_big)
          (s₀ : NativeMarkSource 96 cell.d) (L_s : EuclideanSpace ℝ (Fin dim) →L[ℝ] NativeMarkSource 96 cell.d)
          (α₀ : ℝ) (L_α : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
          (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap)
          (hShiftMem : ∀ q ∈ Ω_u, s₀ + L_s q.2 ∈ K_shift)
          (hαMem : ∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)),
          let pt (q : E n × EuclideanSpace ℝ (Fin dim)) :=
            let wq : Raw := (stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1)))
            (wq, cell.sectionPoint wq + (s₀ + L_s q.2))
          let H_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • cell.hessian (pt q)
          let ξ_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
          let hx_q (q : E n × EuclideanSpace ℝ (Fin dim)) : HessVec n × StrongDual ℝ (E n) :=
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
          (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap) := by
  classical
  intro Out Stem Raw
  let Idx := Fin (dimMax + 1) × Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  choose lh ls hlh1 hls0 hSpec using fun idx : Idx =>
    cell_halfRadius_pullback_slow_jets (cbk.template idx.2.1 idx.2.2.1 idx.2.2.2.1)
      (hsmoothShape idx.2.1) (hsmoothJet idx.2.1) (fun _ d => nativeSamplingUnitBall_compact d)
      idx.2.2.2.2 Q_quad R_row₂ C_ratio hR hC (EuclideanSpace ℝ (Fin idx.1.val))
  let L_hx : ℝ := max 1 (∑ idx : Idx, lh idx)
  let L_slow : ℝ := ∑ idx : Idx, ls idx
  have hLhGe (idx : Idx) : lh idx ≤ L_hx :=
    (Finset.single_le_sum (fun u _ => zero_le_one.trans (hlh1 u)) (Finset.mem_univ idx)).trans (le_max_right 1 _)
  have hLsGe (idx : Idx) : ls idx ≤ L_slow :=
    Finset.single_le_sum (fun u _ => hls0 u) (Finset.mem_univ idx)
  refine ⟨L_hx, L_slow, le_max_left 1 _, Finset.sum_nonneg fun u _ => hls0 u, ?_⟩
  intro dim hdim i side room k T cell src K_shift nominal z_anc hz stem O_big opObig b w_big hbw
    gap hgap hgap1 hRatioGap row hRowSm hRowJet hRowDerivJet hInTube c₀ Ω_u opΩu hMaps
    s₀ L_s α₀ L_α hLsNorm hLαNorm hShiftMem hαMem pt H_q ξ_q hx_q
  let idx : Idx := ⟨⟨dim, Nat.lt_succ_of_le hdim⟩, ⟨i, side, room, k⟩⟩
  obtain ⟨⟨h1, h2, h3⟩, hBr, hLl⟩ := hSpec idx z_anc hz stem O_big opObig b w_big hbw gap hgap hgap1
    hRatioGap row hRowSm hRowJet hRowDerivJet hInTube c₀ Ω_u opΩu hMaps s₀ L_s α₀ L_α hLsNorm hLαNorm
    hShiftMem hαMem
  refine ⟨⟨h1, jetBudget_increase h2 (hLhGe idx), fun r' hr1 hrQ q hq =>
      (h3 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (hLsGe idx) hgap.le)⟩,
    fun a => ⟨(hBr a).1, jetBudget_increase (hBr a).2.1 (hLhGe idx), fun r' hr1 hrQ q hq =>
      ((hBr a).2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (hLsGe idx) hgap.le)⟩,
    fun a => ⟨(hLl a).1, jetBudget_increase (hLl a).2.1 (hLhGe idx), fun r' hr1 hrQ q hq =>
      ((hLl a).2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (hLsGe idx) hgap.le)⟩⟩

/-- Finite `cbk` aggregation of `Neon2MainCellSlowJets.cell_halfRadius_groundStress_lip_and_jets`. -/
theorem cbk_halfRadius_groundStress_lip_and_jets
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (I_row R_row₂ : ℝ) (hI : 0 ≤ I_row) (hR : 0 ≤ R_row₂) (N_ord : ℕ) :
    let Out := E qFrame
    let met := registeredStressCoordinateMetric n
    let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
    let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
    ∃ C_osc B_raw_col : ℝ, 0 ≤ C_osc ∧ 0 ≤ B_raw_col ∧
      ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let K_shift : Set (NativeMarkSource 96 cell.d) :=
          (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
        let nominal : Stem → Raw := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w : Raw, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
            ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
              let p₁ := (w, cell.sectionPoint w + sh₁)
              let p₂ := (w, cell.sectionPoint w + sh₂)
              ‖rawGroundColumn j₀ met F_fr w.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
               rawGroundColumn j₀ met F_fr w.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
                C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ (stem : Stem) (O : Set (E n)) (opO : IsOpen O) (w_big : Pos)
            (row : E n → (StressCoordinateModel n →L[ℝ] Out)) (frame : E n → (Out →L[ℝ] E (criticalDim n)))
            (hRowSm : ContDiffOn ℝ ∞ row O) (hFrSm : ContDiffOn ℝ ∞ frame O)
            (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
            (hRowDerivJet : WeightedJetBound N_ord w_big O (fderiv ℝ row) R_row₂)
            (hFrJet : WeightedJetBound N_ord w_big O frame 2)
            (hInTube : ∀ x ∈ O, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
            (hInv : ∀ x ∈ O, ∃ R_inv : Out →L[ℝ] StressCoordinateModel n, (row x).comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row),
            let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
              let wx : Raw := (stem, (row x, fderiv ℝ row x))
              let px := (wx, cell.sectionPoint wx + sh)
              rawGroundColumn j₀ met (frame x) (row x) (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
            (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
              IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
              ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
            ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_ord w_big O (colAt sh α) B_raw_col) := by
  classical
  intro Out met Stem Raw
  let Idx := Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  choose co br hco0 hbr0 hSpec using fun idx : Idx =>
    cell_halfRadius_groundStress_lip_and_jets (registeredStressCoordinateMetric_positive n)
      (cbk.template idx.1 idx.2.1 idx.2.2.1) (hsmoothShape idx.1) (hsmoothJet idx.1)
      (fun _ d => nativeSamplingUnitBall_compact d) idx.2.2.2 I_row R_row₂ hI hR N_ord
  let C_osc : ℝ := ∑ idx : Idx, co idx
  let B_raw_col : ℝ := ∑ idx : Idx, br idx
  have hCoGe (idx : Idx) : co idx ≤ C_osc := Finset.single_le_sum (fun u _ => hco0 u) (Finset.mem_univ idx)
  have hBrGe (idx : Idx) : br idx ≤ B_raw_col := Finset.single_le_sum (fun u _ => hbr0 u) (Finset.mem_univ idx)
  refine ⟨C_osc, B_raw_col, Finset.sum_nonneg fun u _ => hco0 u, Finset.sum_nonneg fun u _ => hbr0 u, ?_⟩
  intro i side room k T cell src K_shift nominal
  let idx : Idx := ⟨i, side, room, k⟩
  refine ⟨fun z_anc hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂ =>
      ((hSpec idx).1 z_anc hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂).trans
        (mul_le_mul_of_nonneg_right (hCoGe idx) (add_nonneg dist_nonneg (abs_nonneg _))),
    fun z_anc hz stem O opO w_big row frame hRowSm hFrSm hRowJet hRowDerivJet hFrJet hInTube hInv => ?_⟩
  obtain ⟨hWj, hPt⟩ := (hSpec idx).2 z_anc hz stem O opO w_big row frame hRowSm hFrSm
    hRowJet hRowDerivJet hFrJet hInTube hInv
  refine ⟨hWj, fun sh hsh α hα => ?_⟩
  obtain ⟨hSm, hJb⟩ := hPt sh hsh α hα
  exact ⟨hSm, Finset.sum_nonneg fun u _ => hbr0 u, fun j hj x hx => (hJb.2 j hj x hx).trans (hBrGe idx)⟩

end CbkAggregations

/-! ## Section 3: Uniform `(count, arity)` Profile Quadrature, Angular Norm & Mass Prices -/

section ProfileAggregation

/-- Aggregates `‖radialMomentCoordEquiv‖`, single-sheet Haar mass bounds `[m_mass, M_mass]`, and
`room_hermitian_quadrature_error` across ALL finitely many `(count, arity)` profiles with
`count ≤ sheetsCap` and `∀ j, arity j ≤ arityCap`! -/
theorem exists_uniform_subBall_quadrature_and_angNorm_prices
    {n : ℕ} {J M «ι» : Type*} [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → E n →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (R_cut : ℝ) (hRcut : 0 ≤ R_cut) (c_gauss : ℝ) (hc : 0 < c_gauss)
    (P N J_out sheetsCap arityCap : ℕ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    ∃ (M_ang m_mass M_mass A_quad E_quad : ℝ),
      1 ≤ M_ang ∧ 0 < m_mass ∧ 1 ≤ M_mass ∧ 0 ≤ A_quad ∧ 0 ≤ E_quad ∧
      (∀ d : ℕ, d ≤ arityCap →
        let m_d := (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d))
          (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)))).real Set.univ
        m_mass ≤ m_d ∧ m_d ≤ M_mass) ∧
      ∀ (count : ℕ), count ≤ sheetsCap →
      ∀ (arity : Fin count → ℕ), (∀ a, arity a ≤ arityCap) →
        ‖(radialMomentCoordEquiv arity).toContinuousLinearMap‖ ≤ M_ang ∧
        let hSpec := radialMomentBody_and_haar_spec arity
        letI : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hSpec.1
        letI : IsFiniteMeasure (radialMomentHaar arity) := hSpec.2.2.2.1
        letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar arity)) :=
          samplingProbability_univ _ hSpec.2.2.2.2.1
        let μ := samplingProbability (radialMomentHaar arity)
        let coords := radialMomentCoordinate arity
        ∀ (site : MixedPhysicalSite Reg «ι» n M) (s : «ι»)
          (a_ang : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))))
          (ρ : ℝ), 0 ≤ ρ →
          ∀ (O : Set (E n)) (opO : IsOpen O) (c : E n) (w d r_step ρ_cut : Pos),
          (r_step : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (w : ℝ) →
          ∀ (guard : E n → ℝ) (hgSm : ContDiff ℝ ∞ guard)
            (hgSuppO : tsupport guard ⊆ O) (hgSuppBall : tsupport guard ⊆ closedBall c (R_cut * (w : ℝ)))
            (σ_tot amp : Fin count → E n → ℝ),
          (∀ a, ContDiffOn ℝ ∞ (σ_tot a) O) →
          (∀ a, ∀ x ∈ O, (1 / 2 : ℝ) ≤ σ_tot a x) →
          (∀ a, ∀ x ∈ O, amp a x ^ 2 = guard x ^ 2 * σ_tot a x) →
          (∀ a x, guard x = 0 → amp a x = 0) →
          ∀ (q_ang : Fin count → EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) → E n → MarkParam J n),
          (∀ a, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) × E n =>
            q_ang a p.1 p.2)) →
          (∀ a p z, (markParamToPolynomialMark (q_ang a p z)).width = (d : ℝ) ∧
            (markParamToPolynomialMark (q_ang a p z)).weight = 1) →
          let F_sheet : Fin count → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) × E n) × E n) →
              ChartForm (E n) := fun a trip =>
            cutSlotChartForm (U.mark (q_ang a trip.1.1 trip.1.2)) χ coord powers (ρ_cut : ℝ) trip.2
          ∀ (M_room : ℝ), 0 ≤ M_room →
          (∀ a, ∀ p ∈ contractedAngularBody coords a_ang ρ, ∀ u : E n,
            let m₀ : Fin n → ℤ := fun i => ⌊-(c i / (r_step : ℝ))⌋
            let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
            c₀ + (w : ℝ) • u ∈ tsupport guard →
            ∀ y : E n, ∀ q ≤ max (P + 1 + J_out) (J_out + N + n + 1),
            let F_unit : ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) × E n) × E n) →
                ChartForm (E n) := fun trip =>
              guardedSqExt O guard (σ_tot a) (c₀ + (w : ℝ) • trip.1.2) •
                F_sheet a ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-c_gauss * ‖y‖ ^ 2)) →
          let hgComp : HasCompactSupport guard :=
            (isCompact_closedBall c (R_cut * (w : ℝ))).of_isClosed_subset (isClosed_tsupport guard) hgSuppBall
          let sites := physicalLatticeSites (tsupport guard) hgComp r_step
          ∀ (L_at : ℕ)
            (R : ∀ (_a : Fin count) (_m : ↥sites), PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient arity))) P) coords) L_at)
            (R_def : PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient arity))) P) coords) L_at)
            (fit : ∀ (a : Fin count) (m : ↥sites) (l : Fin L_at),
              primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
                (site.chart s).target)
            (win : ∀ (a : Fin count) (m : ↥sites) (l : Fin L_at),
              (site.chart s).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y))
                (physicalLatticeSite (r_step : ℝ) m.val) d ⊆ site.window s),
          let key := fun θ => a_ang + ρ • angularVector coords θ
          let B_mat := fun (a : Fin count) (m : ↥sites) (l : Fin L_at) =>
            U.material site s (q_ang a (key ((R a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
              (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
          let mag := fun (a : Fin count) (m : ↥sites) (l : Fin L_at) =>
            Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (R a m).weight l) *
              amp a (physicalLatticeSite (r_step : ℝ) m.val)
          let H_room : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
            ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)
          let Φ_cut_room : E n → ChartForm (E n) := fun x =>
            ∑ a : Fin count, angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) x
          (closure {x : M | H_room x ≠ 0} ⊆ site.window s) ∧
          (ContDiffOn ℝ ∞ (chartTensorField (site.chart s) H_room) (site.chart s).target) ∧
          (∀ x ∈ (site.chart s).target,
            chartTensorField (site.chart s) H_room x =
              ∑ a : Fin count, angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key
                (guardedSqExt O guard (σ_tot a)) (F_sheet a) x) ∧
          WeightedJetBound J_out d (site.chart s).target
            (fun x => Φ_cut_room x - chartTensorField (site.chart s) H_room x)
            ((count : ℝ) * (A_quad * M_room * ρ ^ (P + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N)) := by
  classical
  intro U
  let Profile := Σ (k : Fin (sheetsCap + 1)), Fin k.val → Fin (arityCap + 1)
  let arOf (pr : Profile) : Fin pr.1.val → ℕ := fun j => (pr.2 j).val
  -- Mass bounds across `d : Fin (arityCap + 1)`
  let massOf (d : Fin (arityCap + 1)) : ℝ :=
    (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d.val))
      (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d.val)))).real Set.univ
  have hneD : (Finset.univ : Finset (Fin (arityCap + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let m_mass : ℝ := Finset.univ.inf' hneD massOf
  let M_mass : ℝ := max 1 (Finset.univ.sup' hneD massOf)
  have hmPos : 0 < m_mass := (Finset.lt_inf'_iff hneD).mpr fun d _ => (nativeRadialHaar_sheet_spec d.val).2.2.2
  have hM1 : 1 ≤ M_mass := le_max_left 1 _
  -- Quadrature & `radialMomentCoordEquiv` bounds across all `pr : Profile`
  have hQuadPr (pr : Profile) :
      let hSpec := radialMomentBody_and_haar_spec (arOf pr)
      letI : CompactSpace (radialMomentBody (arOf pr)) := isCompact_iff_compactSpace.mp hSpec.1
      letI : IsFiniteMeasure (radialMomentHaar (arOf pr)) := hSpec.2.2.2.1
      letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arOf pr))) :=
        samplingProbability_univ _ hSpec.2.2.2.2.1
      ∃ A ≥ (0 : ℝ), ∃ E_q ≥ (0 : ℝ),
        ∀ (site : MixedPhysicalSite Reg «ι» n M) (s : «ι»)
          (a_ang : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr))))) (ρ : ℝ), 0 ≤ ρ →
          ∀ (O : Set (E n)) (opO : IsOpen O) (c : E n) (w d r_step ρ_cut : Pos),
          (r_step : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (w : ℝ) →
          ∀ (guard : E n → ℝ) (hgSm : ContDiff ℝ ∞ guard)
            (hgSuppO : tsupport guard ⊆ O) (hgSuppBall : tsupport guard ⊆ closedBall c (R_cut * (w : ℝ)))
            (σ_tot amp : Fin pr.1.val → E n → ℝ),
          (∀ a, ContDiffOn ℝ ∞ (σ_tot a) O) →
          (∀ a, ∀ x ∈ O, (1 / 2 : ℝ) ≤ σ_tot a x) →
          (∀ a, ∀ x ∈ O, amp a x ^ 2 = guard x ^ 2 * σ_tot a x) →
          (∀ a x, guard x = 0 → amp a x = 0) →
          ∀ (q_ang : Fin pr.1.val → EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr)))) → E n → MarkParam J n),
          (∀ a, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr)))) × E n =>
            q_ang a p.1 p.2)) →
          (∀ a p z, (markParamToPolynomialMark (q_ang a p z)).width = (d : ℝ) ∧
            (markParamToPolynomialMark (q_ang a p z)).weight = 1) →
          let F_sheet : Fin pr.1.val → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr)))) × E n) × E n) →
              ChartForm (E n) := fun a trip =>
            cutSlotChartForm (U.mark (q_ang a trip.1.1 trip.1.2)) χ coord powers (ρ_cut : ℝ) trip.2
          ∀ (M_room : ℝ), 0 ≤ M_room →
          (∀ a, ∀ p ∈ contractedAngularBody (radialMomentCoordinate (arOf pr)) a_ang ρ, ∀ u : E n,
            let m₀ : Fin n → ℤ := fun i => ⌊-(c i / (r_step : ℝ))⌋
            let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
            c₀ + (w : ℝ) • u ∈ tsupport guard →
            ∀ y : E n, ∀ q ≤ max (P + 1 + J_out) (J_out + N + n + 1),
            let F_unit : ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr)))) × E n) × E n) →
                ChartForm (E n) := fun trip =>
              guardedSqExt O guard (σ_tot a) (c₀ + (w : ℝ) • trip.1.2) •
                F_sheet a ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-c_gauss * ‖y‖ ^ 2)) →
          let hgComp : HasCompactSupport guard :=
            (isCompact_closedBall c (R_cut * (w : ℝ))).of_isClosed_subset (isClosed_tsupport guard) hgSuppBall
          let sites := physicalLatticeSites (tsupport guard) hgComp r_step
          ∀ (L_at : ℕ)
            (R : ∀ (_a : Fin pr.1.val) (_m : ↥sites), PositiveMomentRule (samplingProbability (radialMomentHaar (arOf pr)))
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr)))) P)
                (radialMomentCoordinate (arOf pr))) L_at)
            (R_def : PositiveMomentRule (samplingProbability (radialMomentHaar (arOf pr)))
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arOf pr)))) P)
                (radialMomentCoordinate (arOf pr))) L_at)
            (fit : ∀ (a : Fin pr.1.val) (m : ↥sites) (l : Fin L_at),
              primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
                (site.chart s).target)
            (win : ∀ (a : Fin pr.1.val) (m : ↥sites) (l : Fin L_at),
              (site.chart s).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y))
                (physicalLatticeSite (r_step : ℝ) m.val) d ⊆ site.window s),
          let key := fun θ => a_ang + ρ • angularVector (radialMomentCoordinate (arOf pr)) θ
          let B_mat := fun (a : Fin pr.1.val) (m : ↥sites) (l : Fin L_at) =>
            U.material site s (q_ang a (key ((R a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
              (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
          let mag := fun (a : Fin pr.1.val) (m : ↥sites) (l : Fin L_at) =>
            Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (R a m).weight l) *
              amp a (physicalLatticeSite (r_step : ℝ) m.val)
          let H_room : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
            ∑ a : Fin pr.1.val, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)
          let Φ_cut_room : E n → ChartForm (E n) := fun x =>
            ∑ a : Fin pr.1.val, angularSiteContinuum (samplingProbability (radialMomentHaar (arOf pr))) key
              (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) x
          (closure {x : M | H_room x ≠ 0} ⊆ site.window s) ∧
          (ContDiffOn ℝ ∞ (chartTensorField (site.chart s) H_room) (site.chart s).target) ∧
          (∀ x ∈ (site.chart s).target,
            chartTensorField (site.chart s) H_room x =
              ∑ a : Fin pr.1.val, angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key
                (guardedSqExt O guard (σ_tot a)) (F_sheet a) x) ∧
          WeightedJetBound J_out d (site.chart s).target
            (fun x => Φ_cut_room x - chartTensorField (site.chart s) H_room x)
            ((pr.1.val : ℝ) * (A * M_room * ρ ^ (P + 1) + E_q * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N)) := by
    let hSpec := radialMomentBody_and_haar_spec (arOf pr)
    letI : CompactSpace (radialMomentBody (arOf pr)) := isCompact_iff_compactSpace.mp hSpec.1
    letI : IsFiniteMeasure (radialMomentHaar (arOf pr)) := hSpec.2.2.2.1
    letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arOf pr))) :=
      samplingProbability_univ _ hSpec.2.2.2.2.1
    obtain ⟨A, hA0, E_q, hEq0, hRun⟩ :=
      room_hermitian_quadrature_error (n := n) (J := J) (M := M) («ι» := «ι»)
        χ compactχ smoothχ coord powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
        (samplingProbability (radialMomentHaar (arOf pr)))
        (radialMomentCoordinate (arOf pr)) (radialMomentCoordinate_continuous (arOf pr))
        R_cut hRcut c_gauss hc P N J_out
    exact ⟨A, hA0, E_q, hEq0, fun site s a_ang ρ hρ O opO c w d r_step ρ_cut hrd hdw =>
      hRun site s a_ang ρ hρ pr.1.val O opO c w d r_step ρ_cut hrd hdw⟩
  choose Apr hApr0 Epr hEpr0 hRunPr using hQuadPr
  let M_ang : ℝ := max 1 (∑ pr : Profile, ‖(radialMomentCoordEquiv (arOf pr)).toContinuousLinearMap‖)
  let A_quad : ℝ := ∑ pr : Profile, Apr pr
  let E_quad : ℝ := ∑ pr : Profile, Epr pr
  refine ⟨M_ang, m_mass, M_mass, A_quad, E_quad, le_max_left 1 _, hmPos, hM1,
    Finset.sum_nonneg fun pr _ => hApr0 pr, Finset.sum_nonneg fun pr _ => hEpr0 pr, ?_, ?_⟩
  · intro d hd
    let dF : Fin (arityCap + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
    exact ⟨Finset.inf'_le massOf (Finset.mem_univ dF),
      (Finset.le_sup' massOf (Finset.mem_univ dF)).trans (le_max_right 1 _)⟩
  · intro count hcount arity harity
    let pr : Profile := ⟨⟨count, Nat.lt_succ_of_le hcount⟩, fun j => ⟨arity j, Nat.lt_succ_of_le (harity j)⟩⟩
    have harEq : arOf pr = arity := rfl
    refine ⟨(Finset.single_le_sum (f := fun u : Profile => ‖(radialMomentCoordEquiv (arOf u)).toContinuousLinearMap‖)
      (fun u _ => norm_nonneg _) (Finset.mem_univ pr)).trans (le_max_right 1 _), ?_⟩
    dsimp only
    intro site s a_ang ρ hρ O opO c w d r_step ρ_cut hrd hdw guard hgSm hgSuppO hgSuppBall
      σ_tot amp hσSm hσPos hAmpSq hAmpZero q_ang hqSm hqWW M_room hMroom hFjet L_at R R_def fit win
    obtain ⟨h1, h2, h3, h4⟩ := hRunPr pr site s a_ang ρ hρ O opO c w d r_step ρ_cut hrd hdw
      guard hgSm hgSuppO hgSuppBall σ_tot amp hσSm hσPos hAmpSq hAmpZero q_ang hqSm hqWW M_room hMroom hFjet
      L_at R R_def fit win
    have hAle : Apr pr ≤ A_quad := Finset.single_le_sum (fun u _ => hApr0 u) (Finset.mem_univ pr)
    have hEle : Epr pr ≤ E_quad := Finset.single_le_sum (fun u _ => hEpr0 u) (Finset.mem_univ pr)
    have hAqNN : 0 ≤ A_quad := Finset.sum_nonneg fun u _ => hApr0 u
    have hEqNN : 0 ≤ E_quad := Finset.sum_nonneg fun u _ => hEpr0 u
    refine ⟨h1, h2, h3,
      mul_nonneg (Nat.cast_nonneg count)
        (add_nonneg (mul_nonneg (mul_nonneg hAqNN hMroom) (pow_nonneg hρ _))
          (mul_nonneg (mul_nonneg hEqNN hMroom) (pow_nonneg (div_nonneg r_step.property.le d.property.le) _))),
      fun j hj x hx => (h4.2 j hj x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAle hMroom) (pow_nonneg hρ _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEle hMroom) (pow_nonneg (div_nonneg r_step.property.le d.property.le) _)))
      (Nat.cast_nonneg count)

end ProfileAggregation

#print axioms prob_integral_sub_norm_le
#print axioms radialMomentBody_and_haar_spec
#print axioms nativeRadialHaar_sheet_spec
#print axioms radialMomentCoordEquiv_angularVector
#print axioms cbk_halfRadius_cokernel_and_box_bounds
#print axioms cbk_halfRadius_pullback_slow_jets
#print axioms cbk_halfRadius_groundStress_lip_and_jets
#print axioms exists_uniform_subBall_quadrature_and_angNorm_prices

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
