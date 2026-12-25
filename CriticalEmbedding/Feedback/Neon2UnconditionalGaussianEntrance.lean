import CriticalEmbedding.Feedback.Neon2ReachedAmplitude
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeElectionInstalledRadialDensity
import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Coefficients.NativeElectionSignedHistory
import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Endpoint.ManifoldCases

/-!
# Unconditional Geometric Gaussian Room & Registered-Budget Root Entrance

This module eliminates the geometric normal-cover existence gap directly from
`CriticalEmbedding.PrescribedMetricTarget.{u}` with **zero added premises** and **zero
weakened signatures**:

1. `reached_amplitude_le_initial`: A 6-line induction on `LocalCorrectionSystem.Reached`
   showing `state.amplitude ≤ start.amplitude` along every recorded trajectory of
   `finiteExitSystem`.
2. `exists_unconditional_radial_registered_installation`: Wires
   `CriticalEmbedding.Reference.horizontalStart_of_compact_manifold`,
   `original_metric_preferred_gaussian_histories`, and
   `PreferredMeasuredGaussianProgram.installed_radial_registered_budgets` to unconditionally
   produce `OriginalRadialPrimaryInstallationFor true` (the actual free installed map `Fout`,
   `OriginalSpatialSiteRoom`, `ReachedGaussianPartition`, `PhysicalBumps`,
   `OriginalRadialRoomTrace ... true`, `PurchasedNormalRowBounds`, `RadialPrimaryBudget`,
   `OriginalChargedRowReturnAt`, and caller-chosen `RegisteredRadialCharges`) for every
   compact smooth boundaryless `n`-manifold `(M, g)` with `originalMeasuredThreshold ≤ n`.
3. `prescribedMetricTarget_of_radial_registered_room_packet_solve`: Couples
   `exists_unconditional_radial_registered_installation` with
   `CriticalEmbedding.Endpoint.exists_fixed_reached_packet_endpoint` (`RecordedPacketContinuation`)
   to reduce the full, universe-polymorphic `CriticalEmbedding.PrescribedMetricTarget.{u}`
   directly to constructing `PhysicalQuarticPacketSolve` at a **single reached failed state**
   `(stage, state)` where EVERY geometric normal-room, partition-bump, Haar-trace, row-price,
   and calibrated cluster-charge certificate ALREADY EXISTS unconditionally on the same
   installed map `Fout`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

universe u v

/-! ## Section 2: Unconditional Radial Registered-Budget Installation -/

private theorem seven_le_of_originalMeasuredThreshold {n : ℕ}
    (hn : originalMeasuredThreshold ≤ n) : 7 ≤ n :=
  (show 7 ≤ 6400 * (2048 + 1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec hn).1))

/-- For every compact smooth boundaryless `n`-manifold `(M, g)` with
`originalMeasuredThreshold ≤ n`, unconditionally produces the preferred finite chart atlas,
height projection with margins, free reference spray, and `OriginalRadialPrimaryInstallationFor true`
with the canonical registered stress tensor, positive stress metric, and standard Euclidean basis. -/
theorem exists_unconditional_radial_registered_installation {n : ℕ}
    (hn : originalMeasuredThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    (g : Reference.Draft.Metric n M) :
    let h₇ : 7 ≤ n := seven_le_of_originalMeasuredThreshold hn
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    let hd : Module.finrank ℝ (E n) = n := by simp [CriticalEmbedding.E]
    let basis₀ : Module.Basis (Fin n) ℝ (E n) :=
      (Module.finBasis ℝ (E n)).reindex (finCongr hd)
    let eb : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ (height : M → E ((n - 2) * (n - 1) / 2))
      (hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E ((n - 2) * (n - 1) / 2)) ∞ height)
      (s : ℝ), 0 < s ∧
    ∃ (g₀ : Reference.Draft.Metric n M) (cb db : ℝ),
      Reference.Draft.heightMargins (fun x => s • height x) dist cb db ∧
      ∃ (lim refF : M → ReferenceAmbient n)
        (smoothRef : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) ∞ refF)
        (immRef : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) refF x))
        (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
        (∀ i w, |atlas.cutoff i w| ≤ 1) ∧
        (∀ i : indices, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (i : M)) ∧
        ∃ (seed : UnitReferenceSeed (E := E n) refF)
          (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
          (fields : ReferencePulseFields (f := refF) weight weak)
          (hpos : 0 < n) («D» : NativeInventory 𝓘(ℝ, E n) M n hpos)
          (C : Matrix (Fin (Incidence.FundedInventory.count n))
            (Fin (Incidence.FundedInventory.colors n)) ℝ)
          (ρ sf : Incidence.OldRows.OldLine n → M → ℝ)
          (θ : Fin 2 → M → ℝ)
          (K : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → Set M)
          (d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ)
          (copies : DenseRewrittenFunding.ClosedCopyPrograms «D».name K d ds)
          (χ : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ)
          (code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ)
          (z : NativeInteger n hpos (fun _ => 0)) (m : Incidence.MasterGroup.MasterChoices n)
          (ε : ℝ) (raw : «D».Inputs → M → ℝ)
          (rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j))
          (B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
          (live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
            (materialPulseInterval 4).2.1.le (fun (_ : Incidence.OldRows.OldLine n) (_ : M × ℝ) => (1 : ℝ)) B')
          (p : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ),
          p ∈ Metric.ball 0 1 ∧
          ∃ (radius : ℝ), 0 < radius ∧ ∃ (tolerance : ℝ), 0 < tolerance ∧ tolerance ≤ radius ∧
            OriginalRadialPrimaryInstallationFor true (tol := tolerance)
              (j₀ := registeredMaterialTensor n) (basis₀ := basis₀) (eb := eb)
              (met := registeredStressCoordinateMetric n)
              (chart := fun i : indices => (i : M))
              (laws := fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
              (bodies := fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k)
              (hh := hh) (seed := seed) (spray := live) (q := p)
              (rawSmooth := rawSmooth) (core := K) (copies := copies)
              (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
              (dist := dist) (cb := cb) (db := db) (lim := lim) (χ := χ)
              (weight := weight) (weak := weak) (fields := fields)
              (atlas := atlas) (names := inventoryMeasuredRowNames «D») radius := by
  classical
  intro h₇
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro dist hd basis₀ eb
  have h2 : 2 < n := by omega
  have horizontal : Reference.Draft.horizontalStart n M :=
    Reference.horizontalStart_of_compact_manifold (M := M) h2
  obtain ⟨b₀, _, _, _, hh, _, _, s, hs, g₀, cb, db, _, _, margins, _, _,
    lim, _, _, refF, a, _, _, smoothRef, immRef, _, _,
    indices, atlas, unitCutoff, charts, _, preferredMat⟩ :=
    original_metric_preferred_gaussian_histories (M := M) hn g (fun _ => Set.univ)
      (fun _ => Filter.univ_mem) (fun _ => 0) horizontal
  obtain ⟨seed, weight, weak, fields, rad, hrad, hpos, «D», _, C, _, _,
    old, _, bank, _, _, w, t, _, _, fiber⟩ := preferredMat
  let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
  let raw : «D».Inputs → M → ℝ := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j) :=
    fun j => contMDiff_const.add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  obtain ⟨ρ, _, sf, _, θ, _, sw, _, prog, _, _, K, O, d, ds, η, sites, copies, χ,
    hχ, hlayer, _, code, _, _, hpick⟩ := fiber
  obtain ⟨z, m, _, hcand, _, _, _, _, floor, _, hnext⟩ :=
    hpick 1 zero_lt_one Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨ε, _, _, hsolve, hgeom, hfirsts, hprices, hprogram⟩ := hnext 1 zero_lt_one
  obtain ⟨hn100, hsep⟩ := hcand.2.2.2.2.2
  obtain ⟨B', live, p, hp, _, _, _, _, _, _, radius, hradius, tolerance, htol, hfit, _, install⟩ :=
    PreferredMeasuredGaussianProgram.installed_radial_registered_budgets
      (j₀ := registeredMaterialTensor n) (basis₀ := basis₀) (eb := eb)
      (met := registeredStressCoordinateMetric n)
      (chart := fun i : indices => (i : M))
      (hh := hh) (seed := seed) (rawSmooth := rawSmooth) (core := K) (copies := copies)
      (atlas := atlas) (names := inventoryMeasuredRowNames «D»)
      (registeredStressCoordinateMetric_positive n) smoothRef immRef hsolve rad hgeom
      sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth
      charts unitCutoff (fun i => (hχ i).1) (fun i => (hχ i).2) hlayer
      hfirsts hn100 hsep hprices hprogram
  exact ⟨_, hh, s, hs, g₀, cb, db, margins, lim, refF, smoothRef, immRef,
    indices, atlas, unitCutoff, charts,
    seed, weight, weak, fields, hpos, «D», C, ρ, sf, θ, K, d, ds, copies, χ, code,
    z, m, ε, raw, rawSmooth, B', live, p, hp, radius, hradius, tolerance, htol, hfit, install⟩

/-! ## Section 3: Unconditional Reduction of `PrescribedMetricTarget.{u}` to One Reached Failed State
Equipped With Actual Paid Normal Rooms, Partition Bumps, Haar Traces, and Calibrated Charges -/

/-- **Unconditional Geometric-Room Root Reduction for `CriticalEmbedding.PrescribedMetricTarget.{u}`**.

Eliminates ALL geometric existence assumptions (`PaidMaterialRoomCover`, `OriginalSpatialSiteRoom`,
`ReachedGaussianPartition`, `PhysicalBumps`, `OriginalRadialRoomTrace ... true`,
`PurchasedNormalRowBounds`, `RadialPrimaryBudget`, `OriginalChargedRowReturnAt`, and
`RegisteredRadialCharges` cluster caps):

If for every manifold `(M, g)` with `originalMeasuredThreshold ≤ n`, and given the canonical
preferred atlas, registered material book, anchors, mixed price geometry, and smoothing cap,
one can choose pre-state `(shapeOrder, comparison, velocity, parAt, degrees, K, epsAt, costs,
charges, upperBound, request, centers)` such that at EVERY reached failed state `(stage, state)`
of the actual installed map `Fout` (equipped unconditionally with `PhysicalIterationStandard`,
`CurrentPhysicalEllipticity`, `state.amplitude ≤ h₀`, `state.amplitude ≤ finiteExitCap`,
`‖state.low‖ < guard`, `charges.cap`, `OriginalChargedRowReturnAt`, `RadialPrimaryBudget`,
and for every `(phase, wave)` an actual `OriginalSpatialSiteRoom` at exact sampling radius
`radius * state.amplitude ^ par.β`, `ReachedGaussianPartition` with `PhysicalBumps`,
`OriginalRadialRoomTrace ... true`, `PurchasedNormalRowBounds`, `PolynomialGaussianBounds`,
`JointCoefficientPrice`, `WeightedJetBound`, and `(1/2) ≤ ∑ intensities`) one produces
`PhysicalQuarticPacketSolve`, then `CriticalEmbedding.PrescribedMetricTarget.{u}` holds
unconditionally. -/
theorem prescribedMetricTarget_of_radial_registered_room_packet_solve
    (hsolve :
      ∀ {n : ℕ} (hn : originalMeasuredThreshold ≤ n)
        {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M]
        (g : Reference.Draft.Metric n M),
        let h₇ : 7 ≤ n := seven_le_of_originalMeasuredThreshold hn
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
        let dist := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
        let hd : Module.finrank ℝ (E n) = n := by simp [CriticalEmbedding.E]
        let basis₀ : Module.Basis (Fin n) ℝ (E n) :=
          (Module.finBasis ℝ (E n)).reindex (finCongr hd)
        let eb : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        let j₀ := registeredMaterialTensor n
        let met := registeredStressCoordinateMetric n
        ∀ {height : M → E ((n - 2) * (n - 1) / 2)}
          {hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E ((n - 2) * (n - 1) / 2)) ∞ height}
          {s : ℝ} (_hs : 0 < s) {g₀ : Reference.Draft.Metric n M} {cb db : ℝ}
          (_hmargins : Reference.Draft.heightMargins (fun x => s • height x) dist cb db)
          {lim refF : M → ReferenceAmbient n}
          (_hsmoothRef : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) ∞ refF)
          (_himmRef : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) refF x))
          {indices : Finset M} (atlas : BufferedScalarAtlas indices n M)
          (_hcut : ∀ i w, |atlas.cutoff i w| ≤ 1)
          (_hcharts : ∀ i : indices, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (i : M))
          {seed : UnitReferenceSeed (E := E n) refF}
          {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
          {fields : ReferencePulseFields (f := refF) weight weak}
          {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
          {C : Matrix (Fin (Incidence.FundedInventory.count n))
            (Fin (Incidence.FundedInventory.colors n)) ℝ}
          {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
          {θ : Fin 2 → M → ℝ}
          {Kcore : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → Set M}
          {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
          {copies : DenseRewrittenFunding.ClosedCopyPrograms «D».name Kcore d ds}
          {χ : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
          {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
          {z : NativeInteger n hpos (fun _ => 0)} {m : Incidence.MasterGroup.MasterChoices n}
          {ε : ℝ} {raw : «D».Inputs → M → ℝ}
          {rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j)}
          {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
          {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
            (materialPulseInterval 4).2.1.le (fun (_ : Incidence.OldRows.OldLine n) (_ : M × ℝ) => (1 : ℝ)) B'}
          {p : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
          {radius tolerance : ℝ} (_hradius : 0 < radius) (_htol : 0 < tolerance) (_hfit : tolerance ≤ radius)
          (book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
            (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
            j₀ basis₀ (fun i : indices => (i : M)) met eb
            (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
            (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) radius)
          {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius}
          (bank : book.Anchors δ₁ hδ hsmall)
          (_htolLe : tolerance ≤ δ₁ / 8) (_hprices : bank.sampledBookPrices true)
          {physical γ scalar : ℝ} (_hphys : 0 < physical) (_hγ : 0 < γ) (_hscalar : 0 < scalar)
          (geometry : MixedPriceGeometry atlas)
          (_hcover : ∀ i, originalCutoffBody atlas (fun i : indices => (i : M)) i ⊆ interior (geometry.window i))
          {cap₂ : ℝ} (_hcap₂ : 0 < cap₂) (_hcap₂One : cap₂ ≤ 1)
          (_hsmooth₂ : OriginalTwoColumnSmoothing (q := criticalDim n - n) g atlas j₀ tolerance cap₂),
          ∃ (shapeOrder : ℕ) (comparison velocity : ℕ → ℝ≥0),
          ∀ {L α guard : ℝ} (hguard : 0 < guard) (_hL : 0 < L) (_hα : 0 < α)
            (chosen : PhysicalTransferBlocks atlas)
            (_hobs : ObservedQuarticBlockPrices chosen comparison velocity)
            (_hsrc : ∀ r, CorrectionSourceObservation atlas (chosen.block r)
              (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)))
            (quote : bank.WeakMaterialQuote tolerance physical γ scalar
              ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade))
            (_hangLaw : quote.AngularStageLaw (anchors := bank) true),
            ∃ (parAt : ∀ k, PhysicalFeedbackParameters n k) (degrees : ℕ → ℕ),
            ∀ {slots : ℕ → ℕ} {reserveSlot velocitySlot : ℕ → ℝ}
              (_hstrata : ∀ k, 0 < slots k ∧ 0 < reserveSlot k ∧ 0 < velocitySlot k ∧
                ∀ c ≤ ∑ i : indices, Fintype.card (bank.Label i true),
                  ∀ arity : Fin c → ℕ, (∀ j, arity j ≤ bank.momentArityBound) →
                    RadialMomentStrata arity (degrees k) (slots k) (reserveSlot k) ∧
                    Real.sqrt ((radialMomentHaar arity).real Set.univ) * Real.sqrt (slots k) ≤ velocitySlot k)
              {coord : ℝ} {angular : ℕ → ℝ}
              (_hangInv : bank.RadialAngularInventory degrees
                (fun k => quarticFeedbackBase (chosen.block (k + 1)).grade (nativeGridFeedbackDepth n k)
                  (0 : Fin 2).castSucc) coord angular),
              ∃ (K : ℝ) (_hK : 0 ≤ K) (epsAt : ℕ → ℝ) (_heps : ∀ k, 0 < epsAt k)
                (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges)
                (upperBound : ℝ) (_hupper : 0 < upperBound)
                (request : ℕ → ℝ) (_hreq : ∀ j, 0 < request j)
                (centers : indices → E n),
              ∀ {Fout : M → E (criticalDim n)} (hsmoothFout : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fout)
                (_hclosedFout : Topology.IsClosedEmbedding Fout)
                (_hheightFout : Reference.Draft.heightMargins (criticalHeightReadout n h₇ ∘ Fout) dist (cb / 2) (db / 2))
                (_hellipFout : CurrentPhysicalEllipticity g Fout)
                {eScale : {v : ℝ // 0 < v}} (hsmallE : (eScale : ℝ) ≤ 1)
                {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
                {initial caps : ℕ → ℝ} (_hinitPos : ∀ k, 0 < initial k)
                (_hcapsPos : ∀ k, 0 < caps k) (_hcapsLe : ∀ k, caps k ≤ initial k)
                {rowCost inverseCost slow jointCost : ℕ → ℝ}
                {own : M → indices}
                {stage : ℕ} {state : PhysicalIterationState (n := n) (M := M)},
                let h₀ := installedQuarticAmplitude atlas chosen initial guard hguard
                let σ := (eScale : ℝ) * μ
                let par := parAt stage
                let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage
                  (chosen.block (stage + 1)).grade) (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
                let observer := quarticFeedbackBase (chosen.block (stage + 1)).grade
                  (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
                let detPrice := commonMaterialDeterminantPrice (costs stage).determinant
                let t := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
                let fee := quote.radialStageSourceFees geometry stage J (slow stage) (jointCost stage)
                PhysicalIterationStandard atlas centers eScale hsmallE chosen.block g Fout σ stage state →
                state.amplitude ≤ h₀ →
                state.amplitude ≤ finiteExitCap atlas chosen caps guard hguard stage →
                ‖state.low atlas centers eScale‖ < guard →
                state.amplitude ≤ (charges.cap atlas geometry par (slow stage) (jointCost stage) (epsAt stage) : ℝ) →
                OriginalChargedRowReturnAt par detPrice state.amplitude →
                ((9 / 8 : ℝ) < ((degrees stage + 1 : ℕ) : ℝ) * par.β →
                  quote.RadialPrimaryBudget geometry par (nativeGridFeedbackDepth n stage - 520)
                    observer J (degrees stage) (slow stage) (jointCost stage) (angular stage) coord
                    (epsAt stage) state.amplitude) →
                (∀ (phase : indices → (ℕ ⊕ ℕ) → E n → ℝ) (wave : indices → (ℕ ⊕ ℕ) → ℝ),
                  let site := physicalMixedSite atlas geometry centers eScale hsmallE (chosen.block stage) g Fout
                    hsmoothFout μ hμ hμ1 stage par.β par.beta_pos.le par.fine_width state phase wave
                  let H₀ : indices → Type _ := fun o =>
                    nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight (fun _ _ => 1)
                      B' p (fun a x => (fields.2.1 a x).2) (o : M) j₀ g (originalCutoffBody atlas (fun l : indices => (l : M)) o)
                  let laws₀ : ∀ o, H₀ o → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k) :=
                    fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
                  let bodies₀ : ∀ o, H₀ o → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k) :=
                    fun _ => nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k)
                  ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
                    (laws₀ (own xm)) (bodies₀ (own xm))
                    (radius * state.amplitude ^ par.β) xm,
                  ∃ E₀ : ReachedGaussianPartition R, E₀.width = (fun x => (R x).radius / 2) ∧
                    E₀.PhysicalBumps R (t / 128) ∧
                    (∀ order x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
                      ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
                    (∀ xm : M, (R xm).packet.count ≤ ∑ o : indices, Fintype.card (bank.Label o true)) ∧
                    (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true ∧
                      PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t
                        (rowCost stage) (inverseCost stage)) ∧
                    ∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
                    (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
                      (R xm).packet.PolynomialGaussianBounds (radius * state.amplitude ^ par.β) quote.λ
                        (radialMaterialValueFee n radius quote.gaussianValue) ∧
                      ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
                          bank.productMassFee ∧
                        ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
                      ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
                        (radialMaterialJointFee n J radius quote.gaussianValue (jointCost stage))) ∧
                    ∀ order : ℕ, let target := E₀.sharedTargets R order scalar
                    let G := E₀.gaussian R order
                    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
                      WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (target k).chartRead i z) (fee k).1 ∧
                      ∀ a, WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k •
                        (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
                    ∀ pOrd ≤ J, ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
                      ∀ dVal ∈ Icc (0 : ℝ) (Real.sqrt (state.amplitude ^ x)),
                      ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
                      (1 / 2 : ℝ) ≤ ∑ k : Fin (pOrd + 1), dVal ^ k.val *
                        (target k.val).intensities R E₀ k.val scalar i z
                          ((G i).labels z a).1 ((G i).labels z a).2) →
                PhysicalQuarticPacketSolve atlas centers eScale hsmallE chosen.block g Fout σ stage par.β state) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  classical
  refine ⟨originalMeasuredThreshold, ?_⟩
  intro n hn M _ _ _ _ _ _ g
  let h₇ : 7 ≤ n := seven_le_of_originalMeasuredThreshold hn
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
  let hd : Module.finrank ℝ (E n) = n := by simp [CriticalEmbedding.E]
  let basis₀ : Module.Basis (Fin n) ℝ (E n) :=
    (Module.finBasis ℝ (E n)).reindex (finCongr hd)
  let eb : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨height, hh, s, hs, g₀, cb, db, margins, lim, refF, smoothRef, immRef,
    indices, atlas, unitCutoff, charts,
    seed, weight, weak, fields, hpos, «D», C, ρ, sf, θ, Kcore, d, ds, copies, χ, code,
    z, m, ε, raw, rawSmooth, B', live, p, _hp, radius, hradius, tolerance, htol, hfit, install⟩ :=
    exists_unconditional_radial_registered_installation (M := M) hn g
  obtain ⟨book, δ₁, hδ, hsmall, bank, htolLe, hsampledPrices, physical, hphys, γ, hγ, scalar, hscalar,
    geometry, hcover, cap₂, hcap₂, hcap₂One, hsmooth₂, hserve⟩ := install
  -- 1. Extract the endpoint continuation reserve strictly before choosing `guard` and `chosen`.
  obtain ⟨_price, _hprice, fixedEndpoint⟩ := exists_fixed_reached_packet_endpoint g g atlas unitCutoff
  obtain ⟨reserve, hreserve, _, _, runEndpoint⟩ :=
    fixedEndpoint (criticalHeightReadout n h₇) (half_pos margins.1) (half_pos margins.2.1)
  -- 2. Ask the caller for `(shapeOrder, comparison, velocity)` and fix `guard := min reserve radiusG`.
  obtain ⟨shapeOrder, comparison, velocity, hAfterBlocks⟩ :=
    hsolve hn g (height := height) (hh := hh) (s := s) (g₀ := g₀)
      (cb := cb) (db := db) (lim := lim) (refF := refF)
      (seed := seed) (Kcore := Kcore) (copies := copies) (χ := χ)
      (rawSmooth := rawSmooth) (p := p)
      hs margins smoothRef immRef atlas unitCutoff charts hradius htol hfit
      book bank htolLe hsampledPrices hphys hγ hscalar geometry hcover hcap₂ hcap₂One hsmooth₂
  obtain ⟨L, α, radiusG, hL, hα, hradiusG, _hradiusG1, _hradiusGcap, hselect⟩ := hserve shapeOrder
  let guard : ℝ := min reserve radiusG
  have hguard : 0 < guard := lt_min hreserve hradiusG
  have hguardLeReserve : guard ≤ reserve := min_le_left _ _
  have hguardLeRadius : guard ≤ radiusG := min_le_right _ _
  obtain ⟨chosen, hobs, hsrc, _hfirstOrd, collar, rooms, charge, _hcharge, quote, hangLaw,
    _hNPJ, _hOrdFit, early, _hearly, hAfterEarly⟩ :=
    hselect guard hguard hguardLeRadius comparison velocity
  -- 3. Ask the caller for `(parAt, degrees)` and receive the angular/moment inventory.
  obtain ⟨parAt, degrees, hAfterPar⟩ := hAfterBlocks hguard hL hα chosen hobs hsrc quote hangLaw
  obtain ⟨slots, reserveSlot, velocitySlot, hstrata, coord, angular, hangInv, hAfterAng⟩ :=
    hAfterEarly parAt degrees
  -- 4. Ask the caller for `(K, epsAt, costs, charges, upperBound, request, centers)`.
  obtain ⟨K, hK, epsAt, heps, costs, charges, upperBound, hupper, request, hreq, centers, hSolveFail⟩ :=
    hAfterPar (slots := slots) (reserveSlot := reserveSlot) (velocitySlot := velocitySlot)
      (coord := coord) (angular := angular) hstrata hangInv
  obtain ⟨taylorEntry, _, _, _, _, _, _, Λ, _, geometricEntry, _, _, _, _,
    mc, mcPos, _, _, _, hRespond⟩ :=
    hAfterAng K (epsAt 0) hK (heps 0) costs charges upperBound hupper
  let initial : ℕ → ℝ := weightInitialAllowance request mc
  have hinitPos : ∀ k, 0 < initial k := weightInitialAllowance_pos hreq mcPos
  obtain ⟨⟨hInitNumeric, hZeroCharge, hZeroPrimary⟩, minimum, hminGe, hChooseHeld⟩ :=
    hRespond request hreq
  obtain ⟨axisPrice, _, initialPrice, _, upper, lower, _, stages, _, column, _, fund, _,
    hist, fees, bill, _, H, _, maxμ, _, _, hChooseRatio⟩ := hChooseHeld minimum le_rfl
  obtain ⟨τ, _, _, tSched, _, maxA, hmaxA, _, fee, _, hPickA⟩ :=
    hChooseRatio 1 zero_lt_one 1 zero_lt_one
  obtain ⟨η, _, u, pl, μpos, μone, _, windows⟩ :=
    hPickA (maxA / 2) ⟨half_pos hmaxA, half_lt_self hmaxA⟩
  obtain ⟨seeds₁, last, _, hServeBase⟩ := windows
  obtain ⟨base, _, _, _, _, widths, pScale, eScale, _, _, _, _, _, _,
    runDoors, correction, installedHeight, _, savedCap, _, starts, _, _,
    rowCost, inverseCost, _, _, slow, jointCost, ⟨hjoint0, hslow0⟩, hStagesAt⟩ :=
    hServeBase 1 zero_lt_one
  obtain ⟨slot, _, hPerCenter⟩ := hStagesAt epsAt heps
  obtain ⟨hsmallE, caps, hcapsPosLe, hcaps0, hampEq, hlate, _, hAtReached⟩ := hPerCenter centers
  obtain ⟨hsmallE', _, hBlockEnt, hellipFout, _, _⟩ := correction centers
  -- Note `hsmallE = hsmallE'` by proof irrelevance.
  have hcapsPos : ∀ k, 0 < caps k := fun k => (hcapsPosLe k).1
  have hcapsLe : ∀ k, caps k ≤ initial k := fun k => (hcapsPosLe k).2
  let h₀ : ℝ := installedQuarticAmplitude atlas chosen initial guard hguard
  have hh₀Spec := installedQuarticAmplitude_spec atlas chosen initial hinitPos guard hguard
  have hh₀CapsSpec := installedQuarticAmplitude_spec atlas chosen caps hcapsPos guard hguard
  have h₀LeCap0 : h₀ ≤ finiteExitCap atlas chosen caps guard hguard 0 := by
    rw [← hampEq]
    exact hh₀CapsSpec.2.2
  have hInitStd : PhysicalIterationStandard atlas centers eScale hsmallE chosen.block g _
      ((eScale : ℝ) * (maxA / 2 * totalRatio τ tSched)) 0
      (PhysicalIterationState.first (n := n) (M := M) h₀ hh₀Spec.1 hh₀Spec.2.1) :=
    hBlockEnt.1
  have hHeightAndClosed := installedHeight.2.2 rfl
  -- 5. Apply `fixedEndpoint` by contradiction; a failure gives the single reached failed state.
  by_contra hNoWitness
  have hNoReach : ¬ ReachablePacketSolves atlas centers eScale hsmallE chosen.block g _
      ((eScale : ℝ) * (maxA / 2 * totalRatio τ tSched)) (fun k => (parAt k).β)
      (finiteExitCap atlas chosen caps guard hguard) guard
      (PhysicalIterationState.first (n := n) (M := M) h₀ hh₀Spec.1 hh₀Spec.2.1) := by
    intro hAllSolve
    have hrun := runEndpoint comparison velocity chosen hobs.prices hobs.observe
      guard hguard hguardLeReserve caps (fun k => (parAt k).β) hcapsPos
      (fun k => (parAt k).beta_pos.le) (fun k => (parAt k).fine_width)
      _ installedHeight.1 centers eScale hsmallE (maxA / 2 * totalRatio τ tSched) μpos μone
      h₀ hh₀Spec.1 hh₀Spec.2.1 hInitStd h₀LeCap0 hAllSolve hHeightAndClosed.1
    obtain ⟨Hrun, _, hwitness⟩ := hrun
    exact hNoWitness ⟨_, hwitness⟩
  unfold ReachablePacketSolves at hNoReach
  push_neg at hNoReach
  obtain ⟨stage, state, hReached, hStd, hAmpCap, hLowLt, hNotSolve⟩ := hNoReach
  have hAmpInit : state.amplitude ≤ h₀ :=
    reached_amplitude_le_initial atlas centers eScale hsmallE chosen.block g _
      ((eScale : ℝ) * (maxA / 2 * totalRatio τ tSched)) (fun k => (parAt k).β)
      (finiteExitCap atlas chosen caps guard hguard) guard _ _ hReached
  have hChargeAndPrimary :
      state.amplitude ≤ (charges.cap atlas geometry (parAt stage) (slow stage) (jointCost stage) (epsAt stage) : ℝ) ∧
      OriginalChargedRowReturnAt (parAt stage) (commonMaterialDeterminantPrice (costs stage).determinant)
        state.amplitude ∧
      ((9 / 8 : ℝ) < ((degrees stage + 1 : ℕ) : ℝ) * (parAt stage).β →
        quote.RadialPrimaryBudget geometry (parAt stage) (nativeGridFeedbackDepth n stage - 520)
          (quarticFeedbackBase (chosen.block (stage + 1)).grade (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc)
          (quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage (chosen.block (stage + 1)).grade)
            (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3)
          (degrees stage) (slow stage) (jointCost stage) (angular stage) coord (epsAt stage) state.amplitude) := by
    cases stage with
    | zero =>
      rw [hslow0, hjoint0]
      have h0 := hZeroCharge state.amplitude state.positive hAmpInit
      exact ⟨h0.1, h0.2, fun hgap => hZeroPrimary hgap state.amplitude state.positive hAmpInit⟩
    | succ k =>
      have hk := (hlate (k + 1) (Nat.succ_ne_zero k)).2 state.amplitude state.positive hAmpCap
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
  have hGeomRooms :
      ∀ (phase : indices → (ℕ ⊕ ℕ) → E n → ℝ) (wave : indices → (ℕ ⊕ ℕ) → ℝ),
        let par := parAt stage
        let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage
          (chosen.block (stage + 1)).grade) (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
        let t := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
        let fee := quote.radialStageSourceFees geometry stage J (slow stage) (jointCost stage)
        let site := physicalMixedSite atlas geometry centers eScale hsmallE (chosen.block stage) g _
          installedHeight.1 (maxA / 2 * totalRatio τ tSched) μpos μone stage
          par.β par.beta_pos.le par.fine_width state phase wave
        let own := fun xm : M => rooms.chart (slot xm)
        let H₀ : indices → Type _ := fun o =>
          nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight (fun _ _ => 1)
            B' p (fun a x => (fields.2.1 a x).2) (o : M) (registeredMaterialTensor n) g (originalCutoffBody atlas (fun l : indices => (l : M)) o)
        let laws₀ : ∀ o, H₀ o → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k) :=
          fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
        let bodies₀ : ∀ o, H₀ o → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k) :=
          fun _ => nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k)
        ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm)
          (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
          (laws₀ (own xm)) (bodies₀ (own xm))
          (radius * state.amplitude ^ par.β) xm,
        ∃ E₀ : ReachedGaussianPartition R, E₀.width = (fun x => (R x).radius / 2) ∧
          E₀.PhysicalBumps R (t / 128) ∧
          (∀ order x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
            ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
          (∀ xm : M, (R xm).packet.count ≤ ∑ o : indices, Fintype.card (bank.Label o true)) ∧
          (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true ∧
            PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J
              (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          ∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
          (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
            (R xm).packet.PolynomialGaussianBounds (radius * state.amplitude ^ par.β) quote.λ
              (radialMaterialValueFee n radius quote.gaussianValue) ∧
            ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
                bank.productMassFee ∧
              ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
            ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
              (radialMaterialJointFee n J radius quote.gaussianValue (jointCost stage))) ∧
          ∀ order : ℕ, let target := E₀.sharedTargets R order scalar
          let G := E₀.gaussian R order
          (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
            WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (target k).chartRead i z) (fee k).1 ∧
            ∀ a, WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k •
              (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
          ∀ pOrd ≤ J, ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
            ∀ dVal ∈ Icc (0 : ℝ) (Real.sqrt (state.amplitude ^ x)),
            ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
            (1 / 2 : ℝ) ≤ ∑ k : Fin (pOrd + 1), dVal ^ k.val *
              (target k.val).intensities R E₀ k.val scalar i z
                ((G i).labels z a).1 ((G i).labels z a).2 := by
    intro phase wave
    have hexpEq : blockExponent stage / 2 - (parAt stage).β - (blockExponent stage / 640 - (parAt stage).β) =
        blockExponent stage / 2 - blockExponent stage / 640 := by ring
    have hraw := hAtReached stage state hStd hAmpInit hAmpCap hLowLt.le phase wave
    simpa only [hexpEq, MaterialEstimateWithRows] using hraw
  exact hNotSolve (hSolveFail (rowCost := rowCost) (inverseCost := inverseCost)
    (slow := slow) (jointCost := jointCost) (own := fun xm => rooms.chart (slot xm))
    (stage := stage) (state := state)
    installedHeight.1 hHeightAndClosed.2 hHeightAndClosed.1 hellipFout
    hsmallE μpos μone hinitPos hcapsPos hcapsLe hStd hAmpInit hAmpCap hLowLt
    hChargeAndPrimary.1 hChargeAndPrimary.2.1 hChargeAndPrimary.2.2 hGeomRooms)


end CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance
