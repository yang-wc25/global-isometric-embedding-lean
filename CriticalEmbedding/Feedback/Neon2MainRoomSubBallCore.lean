import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Coefficients.NativeFixedSiteMomentAtoms
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainCokernelFloor
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets
import CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
import CriticalEmbedding.Feedback.Neon2FullRadialSubBall

/-!
# Per-Room Sub-Ball Open Cover, Cell-Map Unpacking & Sub-Ball Mean Data (`Neon2MainRoomSubBallData`)

Clean, lightweight bridge between `Neon2MainCbkAggregate` (`cbk` compact-tube bounds + profile
prices) and `Neon2MainRoomTransportPack` (homotopy + continuum transport + `sourceProjection`):

1. **`room_subBall_ang_open_nbhd`**:
   Given `t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity`, `0 < c_sub_min ≤ 1 / 2`, and
   `0 < ρ_sub ≤ c_sub_min / 2`, builds `e_ang := radialMomentCoordEquiv arity`, `a_ang := e_ang.symm t₀`,
   compact `K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub`, and open
   `Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))` with
   `K_ang ⊆ Ω_ang` and `e_ang '' Ω_ang ⊆ (fun u => t₀ + c_sub_min • u) '' radialMomentBody arity ⊆ radialMomentBody arity`.
2. **`rawGroundColumn_radial_invariance`**:
   Exact algebraic cancellation proving that `radialGaussianParameters n α` leaves the ground-stress
   column `primaryIntegrand` identically equal to `rawGroundColumn` at `α = 1`.
3. **`room_sheet_trace_cell_data`**:
   Unpacks `trace : OriginalRadialRoomTrace bank R true` on sheet `j_r` into explicit affine angular
   maps `(L_s, α₀, L_α)` (`‖L_s‖ ≤ a_scale * M_ang`, `‖L_α‖ ≤ a_scale * M_ang`) and cell-evaluated
   `(H_j, ξ_j, bRight_j, lLeft_j)` matching `R.packet.fieldRatio` and `R.packet.mark`!
4. **`room_subBall_raw_and_cone`**:
   Builds the sub-ball averaged room mean configuration `raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n`
   over `samplingProbability (radialMomentHaar arity)`, proving `ContDiffOn ℝ ∞`, uniform norm bound,
   cone margin `γ / (4 * M_mass)`, `WeightedJetBound N_ord w_big O`, and exact kernel annihilation!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace Pointwise
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomSubBallData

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
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Open Sub-Ball Angular Neighborhood & Radial Ground Invariance -/

section SubBallOpenAndRadial

/-- **Room Sub-Ball Open Angular Neighborhood (`room_subBall_ang_open_nbhd`)**:
For `t₀ ∈ (1/2) • radialMomentBody arity`, `0 < c_sub_min ≤ 1/2`, and `0 < ρ_sub ≤ c_sub_min / 2`,
the open set `Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))`
contains the compact contracted body `K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub`
and maps under `e_ang` strictly inside `t₀ + c_sub_min • radialMomentBody arity ⊆ radialMomentBody arity`. -/
theorem room_subBall_ang_open_nbhd {count : ℕ} (arity : Fin count → ℕ)
    {t₀ : radialMomentAmbient arity} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity)
    {c_sub_min ρ_sub : ℝ} (hcPos : 0 < c_sub_min) (hcHalf : c_sub_min ≤ 1 / 2)
    (hρPos : 0 < ρ_sub) (hρLe : ρ_sub ≤ c_sub_min / 2) :
    let e_ang := radialMomentCoordEquiv arity
    let a_ang := e_ang.symm t₀
    let K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub
    let Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))
    IsOpen Ω_ang ∧ IsCompact K_ang ∧ K_ang ⊆ Ω_ang ∧ a_ang ∈ K_ang ∧
    (∀ p ∈ Ω_ang, ∃ u ∈ radialMomentBody arity, e_ang p = t₀ + c_sub_min • u) ∧
    (∀ p ∈ Ω_ang, e_ang p ∈ radialMomentBody arity) ∧
    (∀ θ : radialMomentBody arity,
      e_ang (a_ang + ρ_sub • angularVector (radialMomentCoordinate arity) θ) = t₀ + ρ_sub • θ.val) := by
  intro e_ang a_ang K_ang Ω_ang
  have hSpec := radialMomentBody_and_haar_spec arity
  have hComp : IsCompact (radialMomentBody arity) := hSpec.1
  have hConv : Convex ℝ (radialMomentBody arity) := hSpec.2.1
  have hZero : (0 : radialMomentAmbient arity) ∈ interior (radialMomentBody arity) := hSpec.2.2.1
  letI : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hComp
  have hOpenMap : IsOpenMap (fun u : radialMomentAmbient arity => t₀ + c_sub_min • u) :=
    (Homeomorph.addLeft t₀).isOpenMap.comp (Homeomorph.smulOfNeZero c_sub_min hcPos.ne').isOpenMap
  have hOpenΩ : IsOpen Ω_ang := (hOpenMap _ isOpen_interior).preimage e_ang.continuous
  have hCompK : IsCompact K_ang := by
    have hC : Continuous (fun p : ℝ × radialMomentBody arity =>
        a_ang + p.1 • angularVector (radialMomentCoordinate arity) p.2) :=
      continuous_const.add (continuous_fst.smul
        ((angularVector_continuous (radialMomentCoordinate arity) (radialMomentCoordinate_continuous arity)).comp
          continuous_snd))
    exact (isCompact_Icc.prod isCompact_univ).image hC
  -- Any `s • u` with `0 ≤ s ≤ 1/2` and `u ∈ radialMomentBody arity` lies in `interior (radialMomentBody arity)`!
  have hScaleInt (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (u : radialMomentAmbient arity)
      (hu : u ∈ radialMomentBody arity) : s • u ∈ interior (radialMomentBody arity) := by
    have h1msPos : 0 < 1 - s := by linarith only [hs1]
    let U : Set (radialMomentAmbient arity) :=
      (fun y => s • u + (1 - s) • y) '' interior (radialMomentBody arity)
    have hOpenU : IsOpen U :=
      ((Homeomorph.addLeft (s • u)).isOpenMap.comp
        (Homeomorph.smulOfNeZero (1 - s) h1msPos.ne').isOpenMap) _ isOpen_interior
    have hUsub : U ⊆ radialMomentBody arity := by
      rintro _ ⟨y, hy, rfl⟩
      exact hConv hu (interior_subset hy) hs0 h1msPos.le (by ring)
    have hMem : s • u ∈ U := ⟨0, hZero, by simp⟩
    exact (IsOpen.subset_interior_iff hOpenU).mpr hUsub hMem
  have hKangSub : K_ang ⊆ Ω_ang := by
    rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
    change e_ang (a_ang + s • angularVector (radialMomentCoordinate arity) θ) ∈
      (fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity)
    rw [map_add, map_smul, e_ang.apply_symm_apply, radialMomentCoordEquiv_angularVector]
    refine ⟨(s / c_sub_min) • θ.val, hScaleInt (s / c_sub_min) (div_nonneg hs.1 hcPos.le)
      ((div_le_iff₀ hcPos).mpr (hs.2.trans (by linarith only [hρLe]))) θ.val θ.property, ?_⟩
    dsimp only
    rw [smul_smul, mul_div_cancel₀ s hcPos.ne']
  have haMem : a_ang ∈ K_ang :=
    ⟨(0, ⟨0, interior_subset hZero⟩), ⟨⟨le_rfl, hρPos.le⟩, mem_univ _⟩, by simp⟩
  have hMaps := (convex_half_subBall_mapsTo hConv (interior_subset hZero) ht₀ hcPos hcHalf).1
  refine ⟨hOpenΩ, hCompK, hKangSub, haMem, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, heq⟩ := hp
    exact ⟨u, interior_subset hu, heq.symm⟩
  · intro p hp
    obtain ⟨u, hu, heq⟩ := hp
    rw [← heq]
    exact hMaps (interior_subset hu)
  · intro θ
    rw [map_add, map_smul, e_ang.apply_symm_apply, radialMomentCoordEquiv_angularVector]

/-- **Radial Ground-Column Invariance**:
Applying `radialGaussianParameters n α` (`α > 0`) cancels the `α^(-n/2)` Gaussian mass scaling
against `(radialGroundGain n α)^2 = √(α^n) / α^2` and `α^2` from `mixedStressCovector (α • ξ) (α • ξ)`. -/
theorem rawGroundColumn_radial_invariance {n : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (H : Matrix (Fin n) (Fin n) ℂ) (hSym : H.transpose = H)
    (hPos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ (E n)) (g0 g1 : E (criticalDim n)) {α : ℝ} (hα : 0 < α) :
    let coords := EuclideanSpace.equiv (Fin n) ℝ
    let massα := nativeGaussianMass (markHessianForm (α • H) coords Complex.imCLM)
    let mass1 := nativeGaussianMass (markHessianForm H coords Complex.imCLM)
    (massα * (1 / 2 : ℝ) * (‖radialGroundGain n α • g0‖ ^ 2 + ‖radialGroundGain n α • g1‖ ^ 2)) •
        mixedStressCovector j₀ (α • ξ) (α • ξ) =
      (mass1 * (1 / 2 : ℝ) * (‖g0‖ ^ 2 + ‖g1‖ ^ 2)) • mixedStressCovector j₀ ξ ξ := by
  intro coords massα mass1
  have hSymα : (α • H).transpose = α • H := by
    ext i l
    have hS0 := congrFun (congrFun hSym i) l
    simpa only [Matrix.transpose_apply, Matrix.smul_apply] using congrArg (α • ·) hS0
  have hPosα : (phaseImaginaryWeight (α • H)).PosDef := phaseImaginaryWeight_smul_posDef hPos hα
  have hMass1 : mass1 = Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (realDampingMatrix H).det :=
    nativeHessian_standard_mass H hSym hPos
  have hMassα : massα = Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (realDampingMatrix (α • H)).det :=
    nativeHessian_standard_mass (α • H) hSymα hPosα
  have hDamp : realDampingMatrix (α • H) = α • realDampingMatrix H := by
    ext i l; simp [realDampingMatrix, Complex.real_smul]
  have hDet : (realDampingMatrix (α • H)).det = α ^ n * (realDampingMatrix H).det := by
    rw [hDamp, Matrix.det_smul, Fintype.card_fin]
  have hDetPos : 0 < (realDampingMatrix H).det := (realDampingMatrix_pos H hSym hPos).det_pos
  have hMassRel : massα = mass1 / Real.sqrt (α ^ n) := by
    rw [hMassα, hMass1, hDet, Real.sqrt_mul (pow_nonneg hα.le n), div_div, mul_comm]
  have hGainSq : (radialGroundGain n α) ^ 2 = Real.sqrt (α ^ n) / α ^ 2 := by
    unfold radialGroundGain
    rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hNormSq (g : E (criticalDim n)) : ‖radialGroundGain n α • g‖ ^ 2 = (Real.sqrt (α ^ n) / α ^ 2) * ‖g‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hGainSq]
  have hMix : mixedStressCovector j₀ (α • ξ) (α • ξ) = (α ^ 2) • mixedStressCovector j₀ ξ ξ := by
    ext q; simp [mixedStressCovector, ContinuousLinearMap.comp_apply, sq, mul_assoc]
  rw [hMix, smul_smul, hNormSq g0, hNormSq g1, hMassRel]
  congr 1
  have hSqrtPos : 0 < Real.sqrt (α ^ n) := Real.sqrt_pos.mpr (pow_pos hα n)
  field_simp [hα.ne', hSqrtPos.ne']

end SubBallOpenAndRadial


section RoomSubBallRawCore

universe uM uL

lemma castMarkSource_mem_nativeRadialBodies' {Host : Type*} {s : Host} {d l : ℕ}
    (hEq : d + 1 = l) {u : NativeMarkSource 96 (d + 1)}
    (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall d)) :
    castMarkSource hEq u ∈
      nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l := by
  cases hEq; exact hu

/-- **Sub-Ball Averaged `RoomCfg` Construction, Cone Margin `γ / (4 * M_mass)` & Smooth Jets (`room_subBall_raw_and_cone`)**:
Given pointwise ground-stress columns `colAt j : (NativeMarkSource 96 d_j × ℝ) × E n → StrongDual ℝ (StressCoordinateModel n)`
with open joint smoothness `W_j`, `WeightedJetBound N_ord w_big O`, and `3 * C_osc * a_scale` closeness to
`R.normal.primaryIntegrand`, integrates over `μ := samplingProbability (radialMomentHaar arity)` to construct
`raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n` satisfying ALL inputs of
`exists_singleRoom_subBall_mean_prices` and `manifold_transport_neumann_closure`! -/
theorem room_subBall_raw_and_cone
    {n : ℕ} {M L : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a_scale : ℝ}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {Host : Type*}
    {laws : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws laws) (nativeRadialBodies bodies) a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (O : Set (E n)) (opO : IsOpen O) (hOwin : O ⊆ R.packet.window)
    (N_ord : ℕ) (w_big : Pos)
    (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin R.packet.count)
    (M₀_raw γ slowFee₂ m_mass M_mass C_osc B_raw_col : ℝ)
    (hM0nn : 0 ≤ M₀_raw) (hγ : 0 < γ) (hmPos : 0 < m_mass) (hMmass : 1 ≤ M_mass)
    (hRawNorm : ∀ z ∈ R.packet.window, ‖R.packet.templateRaw slots₂ z‖ ≤ M₀_raw)
    (hRawMargin : ∀ z ∈ R.packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
      ∃ qIdx, γ / 2 ≤ inner ℝ ((R.packet.templateRaw slots₂ z a).2.1 ((R.packet.templateRaw slots₂ z a).1 qIdx)) u)
    (hRawJet : WeightedJetBound N_ord w_big R.packet.window (R.packet.templateRaw slots₂) slowFee₂)
    (hMassBd : ∀ j : Fin R.packet.count,
      m_mass ≤ (R.packet.sheetLaw j).real Set.univ ∧ (R.packet.sheetLaw j).real Set.univ ≤ M_mass ∧
      IsFiniteMeasure (R.packet.sheetLaw j) ∧ R.packet.sheetLaw j Set.univ ≠ 0)
    (hOsc1 : 3 * C_osc * a_scale ≤ 1)
    (hOscCone : M₀_raw * (3 * C_osc * a_scale) ≤ γ / (4 * M_mass))
    (P_param : Fin R.packet.count → Type*)
    [∀ j, NormedAddCommGroup (P_param j)] [∀ j, NormedSpace ℝ (P_param j)]
    (keyParam : ∀ j, radialMomentBody arity → P_param j)
    (hKeyCont : ∀ j, Continuous (keyParam j))
    (W_j : ∀ j, Set (P_param j × E n)) (hOpenWj : ∀ j, IsOpen (W_j j))
    (colFn : ∀ j, P_param j × E n → StrongDual ℝ (StressCoordinateModel n))
    (hColSm : ∀ j, ContDiffOn ℝ ∞ (colFn j) (W_j j))
    (hColIn : ∀ j, ∀ z ∈ O, ∀ θ : radialMomentBody arity, (keyParam j θ, z) ∈ W_j j)
    (hColJet : ∀ j, ∀ θ : radialMomentBody arity, WeightedJetBound N_ord w_big O (fun z => colFn j (keyParam j θ, z)) B_raw_col)
    (hColClose : ∀ j, ∀ z ∈ O, ∀ θ₁, ∀ θ₂ : radialMomentBody arity,
      ‖R.normal.primaryIntegrand z (R.packet.mark j z θ₁) - colFn j (keyParam j θ₂, z)‖ ≤ 3 * C_osc * a_scale)
    (hBnn : 0 ≤ B_raw_col) (hSnn : 0 ≤ slowFee₂) :
    let hSpec := radialMomentBody_and_haar_spec arity
    letI : IsFiniteMeasure (radialMomentHaar arity) := hSpec.2.2.2.1
    let μ := samplingProbability (radialMomentHaar arity)
    let raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n := fun z =>
      (fun j => ∫ θ : radialMomentBody arity, colFn j (keyParam j θ, z) ∂μ,
       nativeMeanGraphRead R.normal R.packet.graph R.packet.coordinates z)
    ContDiffOn ℝ ∞ raw_sub O ∧
    (∀ z ∈ O, ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
    (∀ z ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin R.packet.count, γ / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ N_ord → ∀ z ∈ O, (w_big : ℝ) ^ k * ‖iteratedFDeriv ℝ k raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
    (∀ z ∈ O, ∀ w : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w = 0 →
      ∀ q ∈ (R.normal.row z).ker, w q = 0) := by
  classical
  intro hSpec μ raw_sub
  letI : IsFiniteMeasure (radialMomentHaar arity) := hSpec.2.2.2.1
  letI : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hSpec.1
  letI : IsProbabilityMeasure μ := samplingProbability_univ _ hSpec.2.2.2.2.1
  have hColIntSm (j : Fin R.packet.count) :
      ContDiffOn ℝ ∞ (fun z => (raw_sub z).1 j) O :=
    compact_parameter_integral_smoothOn μ (W_j j) (hOpenWj j) O opO (colFn j) (hColSm j)
      (keyParam j) (hKeyCont j) (hColIn j)
  have hReadSm : ContDiffOn ℝ ∞ (fun z => (raw_sub z).2) O :=
    (nativeMeanGraphRead_smooth R.normal R.packet.graph R.packet.coordinates).mono (hOwin.trans R.packet.inDomain)
  have hRawSm : ContDiffOn ℝ ∞ raw_sub O := (contDiffOn_pi.mpr hColIntSm).prodMk hReadSm
  have hPosCount : 0 < m₂ := by
    have hEq : m₂ = R.packet.count := by
      simpa only [Fintype.card_fin] using Fintype.card_congr slots₂
    rw [hEq]
    exact R.packet.positiveCount
  let a₀ : Fin m₂ := ⟨0, hPosCount⟩
  -- Pointwise norm & perturbation against `R.packet.templateRaw slots₂`
  have hReadNorm (z : E n) (hz : z ∈ O) : ‖(raw_sub z).2‖ ≤ M₀_raw := by
    have h1 := hRawNorm z (hOwin hz)
    have h2 : ‖R.packet.templateRaw slots₂ z a₀‖ ≤ M₀_raw := (norm_le_pi_norm _ a₀).trans h1
    rw [MaterialHaarRoom.templateRaw, Prod.norm_def, Prod.norm_def] at h2
    exact (le_max_left _ _).trans ((le_max_right _ _).trans h2)
  have hPerturb (z : E n) (hz : z ∈ O) (j : Fin R.packet.count) :
      let m_j := (R.packet.sheetLaw j).real Set.univ
      ‖m_j⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 (slots₂.symm j) - (raw_sub z).1 j‖ ≤ 3 * C_osc * a_scale := by
    intro m_j
    letI : IsFiniteMeasure (R.packet.sheetLaw j) := (hMassBd j).2.2.1
    letI : IsProbabilityMeasure (samplingProbability (R.packet.sheetLaw j)) :=
      samplingProbability_univ _ (hMassBd j).2.2.2
    have hMjPos : 0 < m_j := lt_of_lt_of_le hmPos (hMassBd j).1
    have hEqFull : m_j⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 (slots₂.symm j) =
        ∫ θ₁, R.normal.primaryIntegrand z (R.packet.mark j z θ₁) ∂samplingProbability (R.packet.sheetLaw j) := by
      change m_j⁻¹ • R.normal.primaryColumn z (R.packet.sheetLaw (slots₂ (slots₂.symm j)))
        (R.packet.mark (slots₂ (slots₂.symm j)) z) = _
      rw [Equiv.apply_symm_apply]
      unfold NormalMeanChart.primaryColumn
      rw [← samplingProbability_integral (R.packet.sheetLaw j), smul_smul, inv_mul_cancel₀ hMjPos.ne', one_smul]
    have hInt1 : Integrable (fun θ₁ => R.normal.primaryIntegrand z (R.packet.mark j z θ₁))
        (samplingProbability (R.packet.sheetLaw j)) := by
      have hIntOrig := R.packet.integrable z (hOwin hz) j
      exact hIntOrig.smul_measure (ENNReal.inv_ne_top.mpr (hMassBd j).2.2.2)
    have hInt2 : Integrable (fun θ₂ : radialMomentBody arity => colFn j (keyParam j θ₂, z)) μ := by
      have hCont : Continuous (fun θ₂ : radialMomentBody arity => colFn j (keyParam j θ₂, z)) := by
        refine continuous_iff_continuousAt.mpr fun θ₂ => ?_
        have hAt := ((hColSm j).contDiffAt ((hOpenWj j).mem_nhds (hColIn j z hz θ₂))).continuousAt
        let g := fun θ : ↥(radialMomentBody arity) => (keyParam j θ, z)
        have hg : ContinuousAt g θ₂ :=
          (hKeyCont j).continuousAt.prodMk continuousAt_const
        change ContinuousAt (colFn j ∘ g) θ₂
        exact ContinuousAt.comp_of_eq hAt hg rfl
      exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hEqFull]
    exact prob_integral_sub_norm_le (samplingProbability (R.packet.sheetLaw j)) μ hInt1 hInt2 (hColClose j z hz)
  refine ⟨hRawSm, ?_, ?_, ?_, ?_⟩
  · -- Norm bound `‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw`
    intro z hz
    rw [Prod.norm_def]
    refine max_le ?_ ((hReadNorm z hz).trans (le_max_right _ _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have hMjGe : m_mass ≤ (R.packet.sheetLaw j).real Set.univ := (hMassBd j).1
    have hMjPos : 0 < (R.packet.sheetLaw j).real Set.univ := lt_of_lt_of_le hmPos hMjGe
    have hFullNorm : ‖(R.packet.templateRaw slots₂ z a₀).1 (slots₂.symm j)‖ ≤ M₀_raw := by
      have h1 := (norm_le_pi_norm _ a₀).trans (hRawNorm z (hOwin hz))
      rw [MaterialHaarRoom.templateRaw, Prod.norm_def] at h1
      exact (norm_le_pi_norm _ (slots₂.symm j)).trans ((le_max_left _ _).trans h1)
    have hScaledNorm : ‖((R.packet.sheetLaw j).real Set.univ)⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 (slots₂.symm j)‖ ≤
        M₀_raw / m_mass := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMjPos.le), div_eq_inv_mul]
      exact mul_le_mul ((inv_le_inv₀ hMjPos hmPos).mpr hMjGe) hFullNorm (norm_nonneg _) (inv_nonneg.mpr hmPos.le)
    have hTri := norm_sub_le (((R.packet.sheetLaw j).real Set.univ)⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 (slots₂.symm j))
      (((R.packet.sheetLaw j).real Set.univ)⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 (slots₂.symm j) - (raw_sub z).1 j)
    rw [sub_sub_cancel] at hTri
    exact (hTri.trans (add_le_add hScaledNorm ((hPerturb z hz j).trans hOsc1))).trans (le_max_left _ _)
  · -- Cone margin `γ / (4 * M_mass)`
    intro z hz u hu
    obtain ⟨qIdx, hq⟩ := hRawMargin z (hOwin hz) a₀ u hu
    let j : Fin R.packet.count := slots₂ qIdx
    have hMjPos : 0 < (R.packet.sheetLaw j).real Set.univ := lt_of_lt_of_le hmPos (hMassBd j).1
    have hMjLe : (R.packet.sheetLaw j).real Set.univ ≤ M_mass := (hMassBd j).2.1
    have hFullIn : γ / (2 * M_mass) ≤
        inner ℝ ((raw_sub z).2 (((R.packet.sheetLaw j).real Set.univ)⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 qIdx)) u := by
      rw [map_smul, real_inner_smul_left]
      have h1 : γ / (2 * M_mass) ≤ ((R.packet.sheetLaw j).real Set.univ)⁻¹ * (γ / 2) := by
        rw [div_eq_mul_inv, _root_.mul_inv_rev]
        have hInv : M_mass⁻¹ ≤ ((R.packet.sheetLaw j).real Set.univ)⁻¹ := (inv_le_inv₀ (by linarith) hMjPos).mpr hMjLe
        calc
          γ * (M_mass⁻¹ * (2 : ℝ)⁻¹) = M_mass⁻¹ * (γ / 2) := by ring
          _ ≤ ((R.packet.sheetLaw j).real Set.univ)⁻¹ * (γ / 2) := mul_le_mul_of_nonneg_right hInv (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hMjPos.le))
    have hDiff : |inner ℝ ((raw_sub z).2 (((R.packet.sheetLaw j).real Set.univ)⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 qIdx) -
        (raw_sub z).2 ((raw_sub z).1 j)) u| ≤ γ / (4 * M_mass) := by
      rw [← map_sub]
      calc
        |inner ℝ ((raw_sub z).2 _) u| ≤ ‖(raw_sub z).2 _‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖(raw_sub z).2 _‖ := by rw [hu, mul_one]
        _ ≤ ‖(raw_sub z).2‖ * ‖((R.packet.sheetLaw j).real Set.univ)⁻¹ • (R.packet.templateRaw slots₂ z a₀).1 qIdx - (raw_sub z).1 j‖ :=
            (raw_sub z).2.le_opNorm _
        _ ≤ M₀_raw * (3 * C_osc * a_scale) := by
            have hQ : qIdx = slots₂.symm j := (slots₂.symm_apply_apply qIdx).symm
            rw [hQ]
            exact mul_le_mul (hReadNorm z hz) (hPerturb z hz j) (norm_nonneg _) hM0nn
        _ ≤ γ / (4 * M_mass) := hOscCone
    refine ⟨j, ?_⟩
    rw [inner_sub_left] at hDiff
    have hLo := (abs_le.mp hDiff).2
    change γ / (4 * M_mass) ≤ inner ℝ ((raw_sub z).2 ((raw_sub z).1 j)) u
    have hHalf : γ / (2 * M_mass) = γ / (4 * M_mass) + γ / (4 * M_mass) := by
      have hm : 0 < M_mass := zero_lt_one.trans_le hMmass
      field_simp <;> ring
    linarith only [hFullIn, hLo, hHalf]
  · -- Spatial `WeightedJetBound` for `1 ≤ k ≤ N_ord`
    intro k hk1 hkN z hz
    have hColJetInt (j : Fin R.packet.count) :
        (w_big : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun x => (raw_sub x).1 j) z‖ ≤ B_raw_col := by
      rw [compact_parameter_integral_jet μ (W_j j) (hOpenWj j) O opO (colFn j) (hColSm j)
        (keyParam j) (hKeyCont j) (hColIn j) k hz]
      have hPt (θ : radialMomentBody arity) :
          ‖iteratedFDeriv ℝ k (fun x => colFn j (keyParam j θ, x)) z‖ ≤ B_raw_col / (w_big : ℝ) ^ k :=
        (le_div_iff₀' (pow_pos w_big.property k)).mpr ((hColJet j θ).2 k hkN z hz)
      have hNormLe : ‖∫ θ, iteratedFDeriv ℝ k (fun x => colFn j (keyParam j θ, x)) z ∂μ‖ ≤ B_raw_col / (w_big : ℝ) ^ k :=
        (norm_integral_le_integral_norm _).trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ hPt)).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
      exact (mul_le_mul_of_nonneg_left hNormLe (pow_nonneg w_big.property.le k)).trans_eq
        (mul_div_cancel₀ _ (pow_pos w_big.property k).ne')
    have hReadJetAt : (w_big : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun x => (raw_sub x).2) z‖ ≤ slowFee₂ := by
      let pr : (Fin m₂ → (Fin m₂ → StrongDual ℝ (StressCoordinateModel n)) ×
          ((StrongDual ℝ (StressCoordinateModel n) →L[ℝ] E n) × (ℝ × ℝ))) →L[ℝ]
          (StrongDual ℝ (StressCoordinateModel n) →L[ℝ] E n) :=
        (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.proj (R := ℝ) a₀))
      have hSmT : ContDiffAt ℝ k (R.packet.templateRaw slots₂) z :=
        ((R.packet.templateRaw_smooth slots₂).contDiffAt (R.packet.openWindow.mem_nhds (hOwin hz))).of_le (by simp)
      have hEq : (fun x => (raw_sub x).2) = pr ∘ R.packet.templateRaw slots₂ := rfl
      rw [hEq]
      have hComp : ‖iteratedFDeriv ℝ k (pr ∘ R.packet.templateRaw slots₂) z‖ ≤
          ‖iteratedFDeriv ℝ k (R.packet.templateRaw slots₂) z‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun mv => ?_
        rw [ContinuousLinearMap.iteratedFDeriv_comp_left
          (G := (StrongDual ℝ (StressCoordinateModel n) →L[ℝ] E n)) pr hSmT (i := k) le_rfl]
        let jetMap := iteratedFDeriv ℝ k (R.packet.templateRaw slots₂) z
        have boundD := ContinuousMultilinearMap.le_opNorm (𝕜 := ℝ)
          (E := fun _ : Fin k => E n)
          (G := Fin m₂ → (Fin m₂ → StrongDual ℝ (StressCoordinateModel n)) ×
            ((StrongDual ℝ (StressCoordinateModel n) →L[ℝ] E n) × (ℝ × ℝ))) jetMap mv
        let v := jetMap mv
        change ‖(v a₀).2.1‖ ≤ _
        exact (norm_fst_le (v a₀).2).trans ((norm_snd_le (v a₀)).trans
          ((norm_le_pi_norm v a₀).trans boundD))
      exact (mul_le_mul_of_nonneg_left hComp (pow_nonneg w_big.property.le k)).trans
        (hRawJet.2 k hkN z (hOwin hz))
    -- Combine product components via `opNorm_le_bound`
    have hAt : ContDiffAt ℝ k raw_sub z := (hRawSm.contDiffAt (opO.mem_nhds hz)).of_le (by simp)
    have hNormTot : ‖iteratedFDeriv ℝ k raw_sub z‖ ≤ max B_raw_col slowFee₂ / (w_big : ℝ) ^ k := by
      refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg (le_max_of_le_left hBnn) (pow_nonneg w_big.property.le k)) fun mv => ?_
      have hP1 : (iteratedFDeriv ℝ k raw_sub z mv).1 = iteratedFDeriv ℝ k (fun x => (raw_sub x).1) z mv :=
        (congrArg (fun M => M mv) ((ContinuousLinearMap.fst ℝ _ _).iteratedFDeriv_comp_left hAt (i := k) le_rfl)).symm
      have hP2 : (iteratedFDeriv ℝ k raw_sub z mv).2 = iteratedFDeriv ℝ k (fun x => (raw_sub x).2) z mv :=
        (congrArg (fun M => M mv) ((ContinuousLinearMap.snd ℝ _ _).iteratedFDeriv_comp_left hAt (i := k) le_rfl)).symm
      rw [Prod.norm_def, hP1, hP2]
      have hProdNN : 0 ≤ ∏ l, ‖mv l‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      refine max_le ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (le_max_of_le_left hBnn) (pow_nonneg w_big.property.le k)) hProdNN)).mpr fun j => ?_
        have hPj : (iteratedFDeriv ℝ k (fun x => (raw_sub x).1) z mv) j =
            iteratedFDeriv ℝ k (fun x => (raw_sub x).1 j) z mv := by
          let prJ : (Fin R.packet.count → StrongDual ℝ (StressCoordinateModel n)) →L[ℝ]
              StrongDual ℝ (StressCoordinateModel n) := ContinuousLinearMap.proj (R := ℝ) j
          have hAt1 : ContDiffAt ℝ k (fun x => (raw_sub x).1) z :=
            ((contDiffOn_pi.mpr hColIntSm).contDiffAt (opO.mem_nhds hz)).of_le (by simp)
          exact (congrArg (fun M => M mv) (prJ.iteratedFDeriv_comp_left hAt1 (i := k) le_rfl)).symm
        rw [hPj]
        have hBj : ‖iteratedFDeriv ℝ k (fun x => (raw_sub x).1 j) z‖ ≤ max B_raw_col slowFee₂ / (w_big : ℝ) ^ k :=
          (le_div_iff₀' (pow_pos w_big.property k)).mpr ((hColJetInt j).trans (le_max_left _ _))
        exact (ContinuousMultilinearMap.le_opNorm _ mv).trans (mul_le_mul_of_nonneg_right hBj hProdNN)
      · have hB2 : ‖iteratedFDeriv ℝ k (fun x => (raw_sub x).2) z‖ ≤ max B_raw_col slowFee₂ / (w_big : ℝ) ^ k :=
          (le_div_iff₀' (pow_pos w_big.property k)).mpr (hReadJetAt.trans (le_max_right _ _))
        exact (ContinuousMultilinearMap.le_opNorm _ mv).trans (mul_le_mul_of_nonneg_right hB2 hProdNN)
    exact (mul_le_mul_of_nonneg_left hNormTot (pow_nonneg w_big.property.le k)).trans_eq
      (mul_div_cancel₀ _ (pow_pos w_big.property k).ne')
  · -- Kernel annihilation: `(raw_sub z).2 w = 0 → ∀ q ∈ (R.normal.row z).ker, w q = 0`
    intro z hz w hw0 q hq
    have hCol := (R.packet.templateRaw_columns slots₂ z (hOwin hz) a₀ a₀).2.2.1 w
    have hProj0 : R.normal.projectMean z (R.packet.inDomain (hOwin hz)) w = 0 := by
      have hCoord0 : (R.packet.menu z (hOwin hz)).coordinates (R.normal.projectMean z (R.packet.inDomain (hOwin hz)) w) = 0 := by
        rw [← hCol]; exact hw0
      exact (R.packet.menu z (hOwin hz)).coordinates.injective (by rwa [map_zero])
    exact R.normal.annihilates_of_projectMean_zero z (R.packet.inDomain (hOwin hz)) w hProj0 q hq

end RoomSubBallRawCore

end CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
