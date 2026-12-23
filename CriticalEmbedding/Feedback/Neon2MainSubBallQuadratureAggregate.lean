import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

/-!
# Uniform `(count, arity)` Profile Quadrature, Angular Norm & Mass Prices (`Neon2MainSubBallQuadratureAggregate`)

Lightweight zero-`NativeMaterialNominalShell` slice split from `Neon2MainCbkAggregate`:
aggregates `‖radialMomentCoordEquiv‖`, single-sheet Haar mass bounds `[m_mass, M_mass]`, and
`Neon2MainRoomTransportSolver.room_hermitian_quadrature_error` across all finite `(count, arity)`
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
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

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
    intro _hSpec _ _ _ _μ _coords site s a_ang ρ hρ O opO c w d r_step ρ_cut hrd hdw
      guard hgSm hgSuppO hgSuppBall σ_tot amp hσSm hσPos hAmpSq hAmpZero q_ang hqSm hqWW
      _F_sheet M_room hMroom hFjet _hgComp _sites L_at R R_def fit win
      _key _B_mat _mag _H_room _Φ_cut_room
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

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
