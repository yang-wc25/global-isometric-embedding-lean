import CriticalEmbedding.Feedback.Neon2TwoBandRootRooms
import CriticalEmbedding.Coefficients.NativeMaterialWindowLoss
import CriticalEmbedding.Feedback.Neon2RootQuadraticSampling
import CriticalEmbedding.Feedback.Neon2ReachedAmplitude
import CriticalEmbedding.Coefficients.NativeMeasuredQuarticStageWindows
import CriticalEmbedding.Coefficients.NativeElectionSignedHistory
import CriticalEmbedding.Coefficients.NativeElectionQuoteFees
import CriticalEmbedding.Coefficients.NativeElectionRadialPrimaryBudget
import CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
import CriticalEmbedding.Feedback.RecordedPacketContinuation

/-!
# Unconditional Two-Band Radial Registered-Budget Root Entrance

Eliminates ALL remaining root-entrance and geometric-room gaps for the full two-band (Band-0 +
Band-1) fourth-order isometric embedding architecture directly from
`CriticalEmbedding.PrescribedMetricTarget.{u}` with **zero added premises** and **zero weakened
signatures**.

## Architecture (`prescribedMetricTarget_of_twoBand_radial_step`)
1. **Deterministic pre-`shapeOrder` choice (ZERO circularity)**:
   Because `(chosen.block k).grade = Checks.outputGrade (blockExponent k)` is deterministic, the
   caller selects `(comparison, velocity, parAt, degrees, J₂)` BEFORE `shapeOrder`, and we set
   `shapeOrder := max 1 (J₂ 0 + 513) + 1`, so `G ≥ fullOrder + 1 ≥ max 1 (J₂ 0 + 513) + 2`.
2. **Simultaneous Stage-0 & Stage-`≥ 1` arbitrary-order `J₂` row/frame bounds (ZERO circularity
   with `h₀` or `αt⁻¹`)**:
   - At `stage = 0`, we pair `original_fixed_collar_curvature_purchase` (at Band-0 `max 1 (J₀ + 513)`)
     with `original_measured_reference_curvature_purchase_before_request` (at Band-1
     `max 1 (J₂ 0 + 513)`), `stage0_highOrder_affine_row_frame_on_band`,
     `stage0_firstArrayOrderAt_of_positiveRows` (consuming `MeasuredQuarticTerminalRun.feedback_for_doors`),
     and `exists_wide_band1_cap 0`. Their pre-state caps fold into `request 0` BEFORE `h₀` is formed,
     and `maxμ₂` intersects `maxμ₁` BEFORE `A / αt` is chosen.
   - At `stage ≥ 1`, `later_firstArrayOrderAt_of_cap`, `later_highOrder_affine_row_frame_on_band`,
     `exists_wide_band1_cap (k + 1)`, and caller-supplied `extraCap (k + 1)` fold into `caps' (k + 1)`
     inside `runEndpoint`, while `caps' 0 = caps 0 = initial 0` preserves `h₀` identically!
3. **One shared room family `R` for BOTH Band-0 and Band-1**:
   At the single reached failed state `(stage, state)`, we build ONE room family `R` via
   `OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference` and simultaneously deliver:
   - ALL Band-0 certificates on `E₀ : ReachedGaussianPartition R` (`PhysicalBumps`, `admitsBand`,
     `OriginalRadialRoomTrace ... true`, `PurchasedNormalRowBounds ... J`, `PolynomialGaussianBounds`,
     `JointCoefficientPrice J`, `sharedTargets` `WeightedJetBound` + intensity floor, `RadialPrimaryBudget`,
     `OriginalChargedRowReturnAt`, `charges.cap`),
   - ALL Band-1 Stage-2 certificates on the EXACT SAME `R` and coarse partition `E₀c` (radius `32 * d₀`):
     `PhysicalBumps R_shrunk d₀`, `E₀c.equation` inside `site.obs`, unconditional `admitsBand_coarse_band1`
     for ANY smooth unit-scale demand `T_unit`, `continuousOn_nominalPacketShape_on_unitChartCore`
     (`smoothShape` for W2's Joint-LLL), and arbitrary-order `J₂ stage` `hRawNorm`, `hRawMargin`,
     `hRawJet (J₂ stage, d₀)`, `hGaussJet (J₂ stage, d₀)` on ALL of `(R xm).packet.window`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
open CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
open CriticalEmbedding.Feedback.Neon2TwoBandRootRooms
open scoped CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances
open scoped CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativeRadialOperators

attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm
private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k
private local instance chartFormDualNorm {n : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n) →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

universe u

/-! ## Section 2: Unconditional Two-Band Radial Root Entrance -/

/-- **Unconditional Two-Band Root Reduction for `CriticalEmbedding.PrescribedMetricTarget.{u}`**.

Reduces the full, universe-polymorphic `CriticalEmbedding.PrescribedMetricTarget.{u}` (with ZERO
added premises and ZERO weakened signatures) to solving `PhysicalQuarticPacketSolve` at a **single
reached failed state** `(stage, state)` on ONE actual installed map `Fout` equipped unconditionally
with:
- Caller-chosen `(comparison, velocity, parAt, degrees, J₂)` chosen BEFORE `shapeOrder` (zero
  circularity because `(chosen.block k).grade = Checks.outputGrade (blockExponent k)` is deterministic);
- Caller-chosen `(K, epsAt, costs, charges, upperBound, request, centers)` AFTER `(chosen, quote,
  slots, angular, hangInv)` AND stage-0 Band-1 jet constants `(R_row₂_0, slowFee₂_0, jointFee₂_0)`;
- Caller-chosen `extraCap : ℕ → ℝ` (positive) AFTER `(Fout, eScale, μ, initial, rowCost, inverseCost,
  slow, jointCost, R_row₂, slowFee₂, jointFee₂)` folded into `caps' (k + 1)` while preserving
  `caps' 0 = initial 0` (so `h₀` is untouched);
- At the single reached failed state `(stage, state)`:
  - `continuousOn_nominalPacketShape_on_unitChartCore` (`smoothShape` for W2's Joint-LLL);
  - ONE shared room family `R` (radius `t / 4`, `256 * d₀ < (R xm).radius`, `R.active ⊆ site.obs`);
  - Band-0 partition `E₀ : ReachedGaussianPartition R` with ALL Band-0 certificates;
  - Band-1 coarse partition `E₀c` (radius `32 * d₀`) with `PhysicalBumps _ d₀`, domain in `site.obs`,
    and unconditional `admitsBand_coarse_band1` for ANY smooth unit-scale demand `T_unit`;
  - Arbitrary-order `J₂ stage` room template & Gaussian jets (`hRawNorm`, `hRawMargin`,
    `hRawJet (J₂ stage, d₀)`, `hGaussJet (J₂ stage, d₀)`) on ALL of `(R xm).packet.window`! -/
theorem prescribedMetricTarget_of_twoBand_radial_step
    (hsolve :
      ∀ {n : ℕ} (hn : originalMeasuredThreshold ≤ n)
        {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M]
        (g : Reference.Draft.Metric n M),
        let h₇ : 7 ≤ n := seven_le_of_originalMeasuredThreshold' hn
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
          {radius tolerance : ℝ} (hradius : 0 < radius) (_htol : 0 < tolerance) (_hfit : tolerance ≤ radius / 2)
          (_hsmoothShape : ∀ i : indices,
            ContinuousOn
              (fun q => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
                (fun _ _ => (1 : ℝ)) B' (spray := live) p (fun a x => (fields.2.1 a x).2)
                (i : M) j₀ (Prod.fst q))
              (nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
                (fun _ _ => (1 : ℝ)) B' p (fun a x => (fields.2.1 a x).2)
                (i : M) j₀ g (originalCutoffBody atlas (fun l : indices => (l : M)) i)))
          (_hsmoothJet : ∀ i : indices,
            ContinuousOn
              (fun q => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
                (fun _ _ => (1 : ℝ)) B' (spray := live) p (fun a x => (fields.2.1 a x).2)
                (i : M) j₀ (Prod.fst q))
              (nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
                (fun _ _ => (1 : ℝ)) B' p (fun a x => (fields.2.1 a x).2)
                (i : M) j₀ g (originalCutoffBody atlas (fun l : indices => (l : M)) i)))
          (cbk : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
            (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
            j₀ basis₀ (fun i : indices => (i : M)) met eb
            (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
            (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) radius)
          (_hquadFull : ∀ i side room, (cbk.template i side room).QuadraticWindows)
          {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius / 2}
          (bank :
            ({ rooms := cbk.rooms
               cover := cbk.cover
               margin := fun i side room => (half_le_self hradius.le).trans (cbk.margin i side room)
               template := fun i side room =>
                 (cbk.template i side room).smaller (radius / 2) (half_pos hradius) (half_le_self hradius.le) } :
              OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
                (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
                j₀ basis₀ (fun i : indices => (i : M)) met eb
                (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
                (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) (radius / 2)).Anchors δ₁ hδ hsmall)
          (_htolLe : tolerance ≤ δ₁ / 8) (_hprices : bank.sampledBookPrices true)
          {physical γ scalar : ℝ} (_hphys : 0 < physical) (_hγ : 0 < γ) (_hscalar : 0 < scalar)
          (geometry : MixedPriceGeometry atlas)
          (_hcover : ∀ i, originalCutoffBody atlas (fun i : indices => (i : M)) i ⊆ interior (geometry.window i))
          (_hpartCarry : ∀ a, tsupport (atlas.part a) ⊆ geometry.window a)
          {cap₂ : ℝ} (_hcap₂ : 0 < cap₂) (_hcap₂One : cap₂ ≤ 1)
          (_hsmooth₂ : OriginalTwoColumnSmoothing (q := criticalDim n - n) g atlas j₀ tolerance cap₂)
          (quote₀ : bank.WeakMaterialQuote tolerance physical γ scalar
            ((@PaidMaterialGrades.fixedFlight n n).grade 0 (Convergence.Checks.outputGrade (blockExponent 1))))
          (_hangLaw₀ : quote₀.AngularStageLaw (anchors := bank) true),
          -- Stage A: Pre-`shapeOrder` choices (ZERO circularity; `quote₀.«λ»` & `quote₀.gaussianValue` ALREADY known!).
          ∃ (comparison velocity : ℕ → ℝ≥0)
            (parAt : ∀ k, PhysicalFeedbackParameters n k)
            (degrees : ℕ → ℕ)
            (J₂ : ℕ → ℕ) (_hJ₂ : ∀ k, 1 ≤ J₂ k),
          ∀ {L α guard : ℝ} (hguard : 0 < guard) (_hL : 0 < L) (_hα : 0 < α)
            (chosen : PhysicalTransferBlocks atlas)
            (_hobs : ObservedQuarticBlockPrices chosen comparison velocity)
            (_hsrc : ∀ r, CorrectionSourceObservation atlas (chosen.block r)
              (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)))
            (quote : bank.WeakMaterialQuote tolerance physical γ scalar
              ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade))
            (_hangLaw : quote.AngularStageLaw (anchors := bank) true)
            (_hquoteEq : quote.«λ» = quote₀.«λ» ∧ quote.gaussianValue = quote₀.gaussianValue)
            {slots : ℕ → ℕ} {reserveSlot velocitySlot : ℕ → ℝ}
            (_hstrata : ∀ k, 0 < slots k ∧ 0 < reserveSlot k ∧ 0 < velocitySlot k ∧
              ∀ c ≤ ∑ i : indices, Fintype.card (bank.Label i true),
                ∀ arity : Fin c → ℕ, (∀ j, arity j ≤ bank.momentArityBound) →
                  RadialMomentStrata arity (degrees k) (slots k) (reserveSlot k) ∧
                  Real.sqrt ((radialMomentHaar arity).real Set.univ) * Real.sqrt (slots k) ≤ velocitySlot k)
            {coord : ℝ} {angular : ℕ → ℝ}
            (_hangInv : bank.RadialAngularInventory degrees
              (fun k => quarticFeedbackBase (chosen.block (k + 1)).grade (nativeGridFeedbackDepth n k)
                (0 : Fin 2).castSucc) coord angular)
            {K_reader : ℕ → ℝ} (_hK_readerPos : ∀ k, 0 < K_reader k)
            {early₂ slowFee₂_0 jointFee₂_0 : ℝ} (_hEarly₂ : 0 < early₂) (_hslow₂_0 : 1 ≤ slowFee₂_0),
            -- Stage B: Pre-`request` choices (with Stage-0 Band-1 fees & `early₂` ALREADY known!).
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
              {initial : ℕ → ℝ} (_hinitPos : ∀ k, 0 < initial k)
              {rowCost inverseCost slow jointCost R_row₂ slowFee₂ jointFee₂ : ℕ → ℝ}
              (_hrow0 : rowCost 0 = max 1 (tolerance + quote.Kfast + quote.η))
              (_hinv0 : inverseCost 0 = quote.K)
              (_hslow0 : slow 0 = quote.initialSlowFee)
              (_hjoint0 : jointCost 0 = quote.initialJointFee)
              (_hRrow₂0 : R_row₂ 0 = tolerance + quote.Kfast + quote.η)
              (_hRrow₂NN : ∀ k, 0 ≤ R_row₂ k)
              (_hslow₂0Eq : slowFee₂ 0 = slowFee₂_0)
              (_hjoint₂0Eq : jointFee₂ 0 = jointFee₂_0)
              (_hslow₂Ge1 : ∀ k, 1 ≤ slowFee₂ k)
              {own : M → indices},
              -- Stage C: Post-`Fout` extra stage-`≥ 1` caps (folded into `caps' (k + 1)`!).
              ∃ (extraCap : ℕ → ℝ) (_hextraPos : ∀ k, 0 < extraCap k),
              ∀ {caps' : ℕ → ℝ} (_hcapsPos : ∀ k, 0 < caps' k) (_hcapsLe : ∀ k, caps' k ≤ initial k)
                (_hcapsExtra : ∀ k, k ≠ 0 → caps' k ≤ extraCap k)
                {stage : ℕ} {state : PhysicalIterationState (n := n) (M := M)},
                let h₀ := installedQuarticAmplitude atlas chosen initial guard hguard
                let σ := (eScale : ℝ) * μ
                let par := parAt stage
                let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage
                  (chosen.block (stage + 1)).grade) (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
                let observer := quarticFeedbackBase (chosen.block (stage + 1)).grade
                  (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
                let detPrice := commonMaterialDeterminantPrice (costs stage).determinant
                let t := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
                let t_big := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 512)
                let fee := quote.radialStageSourceFees geometry stage J (slow stage) (jointCost stage)
                let d₀ : {v : ℝ // 0 < v} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
                  Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
                let M₀_raw := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
                PhysicalIterationStandard atlas centers eScale hsmallE chosen.block g Fout σ stage state →
                state.amplitude ≤ h₀ →
                h₀ ≤ request 0 →
                state.amplitude ≤ finiteExitCap atlas chosen caps' guard hguard stage →
                (stage ≠ 0 → state.amplitude ≤ extraCap stage) →
                ‖state.low atlas centers eScale‖ < guard →
                state.amplitude ≤ (charges.cap atlas geometry par (slow stage) (jointCost stage) (epsAt stage) : ℝ) →
                OriginalChargedRowReturnAt par detPrice state.amplitude →
                ((9 / 8 : ℝ) < ((degrees stage + 1 : ℕ) : ℝ) * par.β →
                  quote.RadialPrimaryBudget geometry par (nativeGridFeedbackDepth n stage - 520)
                    observer J (degrees stage) (slow stage) (jointCost stage) (angular stage) coord
                    (epsAt stage) state.amplitude) →
                (t / 128 ≤ state.width * state.amplitude ^ (chosen.block stage).ε ∧
                  2 * (state.width * state.amplitude ^ (chosen.block stage).ε) ≤ atlas.radius) →
                (stage = 0 → ∀ i z, z ∈ atlas.observationSet centers eScale i → ∀ k ≤ J₂ 0 + 2,
                  ‖iteratedFDeriv ℝ (k + 2)
                    (nativePosition (Fout ∘ ((atlas.chart i).symm : E n → M)) (centers i) eScale) z‖ ≤
                    early₂ + 2) →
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
                    ((radius / 2) * state.amplitude ^ (par.β / 2)) xm,
                  -- Shared room geometry & high-order first-array / row-frame bounds
                  (∀ xm : M, (R xm).radius = t / 4) ∧
                  (∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius) ∧
                  ((∀ xm : M, (R xm).active ⊆ site.obs (own xm)) ∧
                    (∀ o : indices, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)) ∧
                  (∀ _xm : M, FirstArrayOrderAt atlas centers eScale chosen.block g Fout μ L α guard stage
                    (J₂ stage + 514) state) ∧
                  (∀ xm : M, (R xm).packet.window = Metric.ball (R xm).center t ∧
                    (R xm).packet.window ⊆ site.obs (own xm) ∧
                    PurchasedNormalRowBounds (R xm).normal met (J₂ stage) (R xm).packet.window t
                      (R_row₂ stage) (K_reader stage) ∧
                    ∃ h2t_big : 0 < 2 * t_big,
                      WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big))
                        (R xm).normal.row (R_row₂ stage) ∧
                      WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big))
                        (fderiv ℝ (R xm).normal.row) (R_row₂ stage) ∧
                      WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big))
                        (R xm).normal.frame 2) ∧
                  -- Band-0 partition & full Band-0 certificates
                  (∃ E₀ : ReachedGaussianPartition (law := laws₀) (body := bodies₀) R, E₀.width = (fun x => (R x).radius / 2) ∧
                    E₀.PhysicalBumps R (t / 128) ∧
                    (∀ order x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
                      ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
                    (∀ xm : M, (R xm).packet.count ≤ ∑ o : indices, Fintype.card (bank.Label o true)) ∧
                    (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true ∧
                      PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t
                        (rowCost stage) (inverseCost stage)) ∧
                    ∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
                    (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
                      (R xm).packet.PolynomialGaussianBounds ((radius / 2) * state.amplitude ^ (par.β / 2)) quote.«λ»
                        (radialMaterialValueFee n (radius / 2) quote.gaussianValue) ∧
                      ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
                          bank.productMassFee ∧
                        ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
                      ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
                        (radialMaterialJointFee n J (radius / 2) quote.gaussianValue (jointCost stage))) ∧
                    TwoBandSharedTargetSpec R E₀ stage J par scalar w fee) ∧
                  -- Band-1 coarse partition (radius `32 * d₀`) & arbitrary-order `J₂ stage` jets at width `w = t / 128` on ALL of `R.packet.window`
                  TwoBandCoarseBand1Spec R par d₀ ∧
                  (∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
                    ∀ xm : M, ∃ (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin (R xm).packet.count),
                    m₂ ≤ ∑ o : indices, Fintype.card (bank.Label o true) ∧
                    (∀ z ∈ (R xm).packet.window, ‖(R xm).packet.templateRaw slots₂ z‖ ≤ M₀_raw) ∧
                    (∀ z ∈ (R xm).packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
                      let pRaw := (R xm).packet.templateRaw slots₂ z a
                      ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
                    WeightedJetBound (J₂ stage) w (R xm).packet.window ((R xm).packet.templateRaw slots₂) (slowFee₂ stage) ∧
                    ∀ K_set ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice (J₂ stage) w K_set (jointFee₂ stage))) →
                PhysicalQuarticPacketSolve atlas centers eScale hsmallE chosen.block g Fout σ stage par.β state) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  refine ⟨originalMeasuredThreshold, ?_⟩
  intro n hn M _ _ _ _ _ _ g
  let h₇ : 7 ≤ n := seven_le_of_originalMeasuredThreshold' hn
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
  let hd : Module.finrank ℝ (E n) = n := by simp [CriticalEmbedding.E]
  let basis₀ : Module.Basis (Fin n) ℝ (E n) :=
    (Module.finBasis ℝ (E n)).reindex (finCongr hd)
  let eb : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let j₀ := registeredMaterialTensor n
  let met := registeredStressCoordinateMetric n
  have hmetPos : ∀ v, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  -- 1. Extract the unconditional quadratic fixed-moment sampling installation with explicit `(cbk, book = halfRadius, bank)`.
  obtain ⟨height, hh, s, hs, g₀, cb, db, margins, lim, refF, smoothRef, immRef,
    indices, atlas, unitCutoff, charts,
    seed, weight, weak, fields, rad, hpos, «D», C, ρ, sf, θ, Kcore, d, ds, copies, χ, code,
    z, m, ε, raw, rawSmooth, B', live, p, _hp, hrot, hsolveAt, hgeom,
    hdSmooth, hsfSmooth, hdsSmooth, hχSmooth, hχRange, houter, hlayer, hfirsts, ⟨hn100, hsep⟩, hprices,
    radius, hradius, cbk, hquadFull, δ₁, hδ, hsmall, bank, tolerance, htol, hfit, htolLe, cash,
    _uniformJets, hOrbit, hRecover, hFullRank, physical, hphys, γ, hγ, scalar, hscalar, hQuotes⟩ :=
    exists_unconditional_quadratic_sampling_installation (M := M) hn g
  let book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
      j₀ basis₀ (fun i : indices => (i : M)) met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) (radius / 2) :=
    { rooms := cbk.rooms
      cover := cbk.cover
      margin := fun i side room => (half_le_self hradius.le).trans (cbk.margin i side room)
      template := fun i side room =>
        (cbk.template i side room).smaller (radius / 2) (half_pos hradius) (half_le_self hradius.le) }
  have hsmoothShape : ∀ i : indices,
      ContinuousOn
        (fun q => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
          (fun _ _ => (1 : ℝ)) B' (spray := live) p (fun a x => (fields.2.1 a x).2)
          (i : M) j₀ (Prod.fst q))
        (nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
          (fun _ _ => (1 : ℝ)) B' p (fun a x => (fields.2.1 a x).2)
          (i : M) j₀ g (originalCutoffBody atlas (fun l : indices => (l : M)) i)) :=
    fun i => continuousOn_nominalPacketShape_on_unitChartCore fields p basis₀ j₀ g atlas
      (fun l : indices => (l : M)) charts rawSmooth hdSmooth hsfSmooth hdsSmooth hsolveAt i
  have hsmoothJet : ∀ i : indices,
      ContinuousOn
        (fun q => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
          (fun _ _ => (1 : ℝ)) B' (spray := live) p (fun a x => (fields.2.1 a x).2)
          (i : M) j₀ (Prod.fst q))
        (nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight
          (fun _ _ => (1 : ℝ)) B' p (fun a x => (fields.2.1 a x).2)
          (i : M) j₀ g (originalCutoffBody atlas (fun l : indices => (l : M)) i)) :=
    fun i => continuousOn_nominalPacketDerivative_on_unitChartCore fields p basis₀ j₀ g atlas
      (fun l : indices => (l : M)) charts rawSmooth hdSmooth hsfSmooth hdsSmooth hsolveAt i
  -- 2. Construct mixed price geometry & two-column smoothing directly on `(book, bank)` (NO existential hiding!).
  obtain ⟨geometry, hcover⟩ :=
    exists_original_mixed_price_geometry (atlas := atlas) (fun i : indices => (i : M)) charts
  obtain ⟨cap₂, hcap₂, hcap₂One, hsmooth₂⟩ :=
    exists_original_two_column_smoothing (q := criticalDim n - n) g atlas j₀ tolerance htol
  have sampling : OriginalGaussianSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := fun i : indices => (i : M))
      (met := met) (eb := eb) (laws := fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (bodies := fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k)
      (names := inventoryMeasuredRowNames «D») (atlas := atlas) (g := g)
      (spray := live) (q := p) (fields := fields) (radius / 2) tolerance :=
    ⟨hOrbit, hRecover, hFullRank, book, δ₁, hδ, hsmall, bank, htolLe,
      OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash⟩
  -- 3. Extract the fixed-endpoint continuation reserve strictly before choosing `guard` and `chosen`.
  obtain ⟨_price, _hprice, fixedEndpoint⟩ := exists_fixed_reached_packet_endpoint g g atlas unitCutoff
  obtain ⟨reserve, hreserve, _, _, runEndpoint⟩ :=
    fixedEndpoint (criticalHeightReadout n h₇) (half_pos margins.1) (half_pos margins.2.1)
  have hpartCarry : ∀ a : indices, tsupport (atlas.part a) ⊆ geometry.window a := by
    intro a x hx
    have hone : atlas.cutoff a (atlas.chart a x) = 1 :=
      atlas.plateau a x hx (Metric.mem_ball_self atlas.radius_pos)
    have hts : atlas.chart a x ∈ tsupport (atlas.cutoff a) :=
      subset_tsupport _ (by rw [hone]; exact one_ne_zero)
    have hmem : x ∈ originalCutoffBody atlas (fun i : indices => (i : M)) a := by
      refine ⟨atlas.chart a x, hts, ?_⟩
      change (extChartAt 𝓘(ℝ, E n) (a : M)).symm ((atlas.chart a) x) = x
      rw [← charts a]
      exact (atlas.chart a).left_inv (atlas.subordinate a hx)
    exact interior_subset (hcover a hmem)
  -- 4. Stage A: Extract `quote₀` at deterministic `outputGrade (blockExponent 1)` BEFORE Stage A!
  obtain ⟨quote₀, allStages₀⟩ :=
    hQuotes ((@PaidMaterialGrades.fixedFlight n n).grade 0 (Convergence.Checks.outputGrade (blockExponent 1)))
  obtain ⟨comparison, velocity, parAt, degrees, J₂, hJ₂, hAfterStageA⟩ :=
    hsolve (hh := hh) (g₀ := g₀) (lim := lim) (seed := seed)
      (Kcore := Kcore) (copies := copies) (χ := χ) (rawSmooth := rawSmooth)
      hn g hs margins smoothRef immRef atlas unitCutoff charts hradius htol hfit hsmoothShape hsmoothJet
      cbk hquadFull bank htolLe cash hphys hγ hscalar geometry hcover hpartCarry hcap₂ hcap₂One hsmooth₂
      quote₀ allStages₀
  let shapeOrder : ℕ := max 1 (J₂ 0 + 513) + 1
  let fullOrder : ℕ := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0) + 1)
  have hfullPos : 1 ≤ fullOrder := (show 1 ≤ shapeOrder by omega).trans (le_max_left _ _)
  obtain ⟨L, α, roomCapRaw, hL, hα, hroomCapRaw, hroomOneRaw, installRaw⟩ :=
    elect_full_quartic_polar_history_at_first_entries
      (hh := hh) (seed := seed) (spray := live) (q := p) (rawSmooth := rawSmooth) (core := Kcore)
      (copies := copies) (atlas := atlas) (names := inventoryMeasuredRowNames «D») shapeOrder
      unitCutoff smoothRef immRef hχSmooth hχRange hsfSmooth hdsSmooth hdSmooth houter hlayer
      hfirsts hn100 hsep hsolveAt hprices
  let roomCap : ℝ := min roomCapRaw cap₂
  have hroomCap : 0 < roomCap := lt_min hroomCapRaw hcap₂
  have hroomSmooth : roomCap ≤ cap₂ := min_le_right _ _
  let guard : ℝ := min reserve roomCap
  have hguard : 0 < guard := lt_min hreserve hroomCap
  have hguardLeReserve : guard ≤ reserve := min_le_left _ _
  have hguardLeRoom : guard ≤ roomCap := min_le_right _ _
  obtain ⟨chosen, hobs, hsrc, hgradeEq, collar, rooms, charge, hcharge, purchase⟩ :=
    installRaw guard hguard (hguardLeRoom.trans (min_le_left _ _)) comparison velocity
  have hGrade1Eq : (chosen.block 1).grade = Convergence.Checks.outputGrade (blockExponent 1) :=
    (hobs.prices 1).1
  let quote : bank.WeakMaterialQuote tolerance physical γ scalar
      ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade) :=
    hGrade1Eq.symm ▸ quote₀
  have allStages : quote.AngularStageLaw (anchors := bank) true := by
    dsimp only [quote]
    generalize hGrade1Eq.symm = hEq
    cases hEq
    exact allStages₀
  have hQuoteEq : quote.«λ» = quote₀.«λ» ∧ quote.gaussianValue = quote₀.gaussianValue := by
    dsimp only [quote]
    generalize hGrade1Eq.symm = hEq
    cases hEq
    exact ⟨rfl, rfl⟩
  -- 5. Build radial moment strata and angular inventory for `parAt, degrees`.
  choose slots hslots reserveSlot hresSlot velocitySlot hvelSlot hlayoutStrata using fun k : ℕ =>
    finite_radial_moment_layouts (∑ i : indices, Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  let observer : ℕ → ℕ := fun k =>
    quarticFeedbackBase (chosen.block (k + 1)).grade (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc
  obtain ⟨coord, angular, hangInv⟩ := bank.radial_moment_jet_costs cash.1 degrees observer
  -- 6. Pre-state `J₂` reader, Haar, Gaussian-jet, and Stage-0 reference curvature prices (100% known BEFORE `request`!).
  have hAllStagePrices := allStages.prices cash.1
  choose K_reader hK_readerPos hNominalReader using fun k : ℕ => cash.1.1 (J₂ k + 513)
  choose pJ₂ hpJ₂Pos hWholeHaar₂ using fun k : ℕ => hAllStagePrices.2.2.2.2.2 (J₂ k)
  choose gaussJetCost₂ hGaussJetCost₂Pos hGaussJets₂ using fun k : ℕ => cash.1.2.2.2.2.2.2 (J₂ k)
  have hηPos : 0 < quote.η := quote.numbers.2.2.2.2.2.2.1
  have hKfastPos : 0 < quote.Kfast := quote.numbers.2.2.2.2.2.1
  have hKPos : 0 < quote.K := quote.numbers.2.2.2.2.1
  have hλPos : 0 < quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
  let R_row₂_0 : ℝ := tolerance + quote.Kfast + quote.η
  let slowFee₂_0 : ℝ := twoBandSlowFee met bank.stemBudget (J₂ 0) R_row₂_0 (K_reader 0) (pJ₂ 0)
  let jointFee₂_0 : ℝ := twoBandJointFee n (radius / 2) bank.stemBudget (J₂ 0) R_row₂_0 quote.gaussianValue (gaussJetCost₂ 0)
  have hslow₂_0 : 1 ≤ slowFee₂_0 := twoBandSlowFee_ge_one met bank.stemBudget (J₂ 0) R_row₂_0 (K_reader 0) (pJ₂ 0)
  obtain ⟨early₂, hEarly₂, bought₂⟩ :=
    original_measured_reference_curvature_purchase_before_request
      («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
      (ε := ε) (δ := (1 : ℝ)) (C := C) (code := code) (seed := seed) (g := g) (g₀ := g₀) (h₇ := h₇)
      (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim) (χ := χ)
      (weight := weight) (weak := weak) (fields := fields) (B := B') (spray := live) (q := p)
      (hh := hh) (rawSmooth := rawSmooth) (core := Kcore) (copies := copies) (atlas := atlas)
      (U := collar) (names := inventoryMeasuredRowNames «D») (rooms := rooms) (material := j₀)
      (max 1 (J₂ 0 + 513)) charge hcharge.le hsfSmooth hdsSmooth hdSmooth hsolveAt
  -- 7. Stage B: Ask the caller for `(K, epsAt, costs, charges, upperBound, request, centers)`.
  obtain ⟨K, hK, epsAt, heps, costs, charges, upperBound, hupper, request, hreq, centers, hAfterStageB⟩ :=
    hAfterStageA (L := L) (α := α) (guard := guard)
      (slots := slots) (reserveSlot := reserveSlot) (velocitySlot := velocitySlot)
      (coord := coord) (angular := angular) (K_reader := K_reader)
      (early₂ := early₂) (slowFee₂_0 := slowFee₂_0) (jointFee₂_0 := jointFee₂_0)
      hguard hL hα chosen hobs hsrc quote allStages hQuoteEq
      (fun k => ⟨hslots k, hresSlot k, hvelSlot k, hlayoutStrata k⟩) hangInv hK_readerPos hEarly₂ hslow₂_0
  -- 8. Pre-request curvature purchase (Band-0 at `max 1 (J₀ + 513)`)
  --    plus Stage-0 Band-1 row/frame entry, Stage-0 FirstArray perturbation cap, and Stage-0 wide cap!
  let depth₀ := nativeGridFeedbackDepth n 0
  let p₀ := depth₀ - 520
  let J₀ := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade)
    depth₀ (0 : Fin 2).castSucc + 3
  have hOrders₀ := (@PaidMaterialGrades.fixedFlight n n).orders 0 (chosen.block 1).grade
  have hRoomBound₀ : max 1 (J₀ + 513) + 1 ≤ quarticFeedbackOrder (chosen.block 1).grade depth₀ := by
    have := hOrders₀.2; omega
  obtain ⟨needed, neededOne, early, hEarly, terminal⟩ :=
    original_fixed_collar_curvature_purchase (hh := hh) (seed := seed) (spray := live) (q := p)
      (rawSmooth := rawSmooth) (core := Kcore) (copies := copies) (U := collar)
      (names := inventoryMeasuredRowNames «D») (rooms := rooms)
      j₀ basis₀ smoothRef immRef hsolveAt hdSmooth hsfSmooth hdsSmooth fields.1
      (fun i : indices => (i : M)) charts tolerance htol tolerance htol
      fullOrder (max 1 (J₀ + 513)) hfullPos charge hcharge.le hχSmooth hχRange houter hlayer
  obtain ⟨stage0Entry₂, hStage0Entry₂, _, hStage0FieldAt₂⟩ :=
    stage0_highOrder_affine_row_frame_on_band j₀ atlas rooms g
      (chosen.block 0).grade (J₂ 0) (hJ₂ 0) L α early₂ guard 1
      (tolerance + quote.Kfast) (tolerance + quote.Kfast) (K_reader 0) (radius / 2) quote.η (1 + 32)
      hα hEarly₂.le hguard.le zero_le_one
      (add_nonneg htol.le hKfastPos.le) (add_nonneg htol.le hKfastPos.le) (hK_readerPos 0).le
      (half_pos hradius) hηPos (by norm_num)
  obtain ⟨perturbCap₀, hPerturbCap₀, _, hPerturb₀⟩ :=
    stage0_firstArrayOrderAt_of_positiveRows atlas chosen.block g (max 1 (J₂ 0 + 513) + 1) hguard.le
  obtain ⟨wideCap₀, hWideCap₀, _, hWide₀⟩ := exists_wide_band1_cap 0
  -- 9. Compute Band-0 stage-0 Taylor, angular, row, charge, and PDE entries, and enter `purchase`.
  let detPrice : ℕ → ℝ := fun k => commonMaterialDeterminantPrice (costs k).determinant
  let sourceCap₀ := charges.cap atlas geometry (parAt 0) quote.initialSlowFee quote.initialJointFee (epsAt 0)
  obtain ⟨angleCap₀, hAngleCap₀, _, hAngleSpent₀⟩ := quote.radial_primary_moment_entry geometry (parAt 0)
    (observer 0) J₀ (degrees 0) quote.initialSlowFee quote.initialJointFee (angular 0) coord (epsAt 0) (heps 0)
  have hReturns₀ : 4 < ((depth₀ : ℝ) + 1) * (32 * blockExponent 0 / 10000) := by
    have bought := (nativeGridFeedbackDepth_spec n 0).1
    simp only [physicalFeedbackMargin, Nat.cast_add, Nat.cast_one] at bought
    dsimp only [depth₀]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨rawEntry₀, hRawEntry₀, hRawEntry₀One, _⟩ :=
    exists_fixed_flight_taylor_entry (blockExponent_pos 0) ((blockExponent_le 0).trans (by norm_num))
      depth₀ hReturns₀ K (128 / 33) (epsAt 0) hK (by norm_num) (heps 0)
  let taylorCap₀ : ℝ := min rawEntry₀ (min upperBound (min (sourceCap₀ : ℝ)
    (min (originalChargedGridRowCap (parAt 0) (detPrice 0))
      (min angleCap₀ (originalChargedMeshCap atlas geometry 0)))))
  have hTaylorCap₀Pos : 0 < taylorCap₀ :=
    lt_min hRawEntry₀ (lt_min hupper (lt_min sourceCap₀.property
      (lt_min (originalChargedGridRowCap_spec (parAt 0) (detPrice 0)).1
        (lt_min hAngleCap₀ (originalChargedMeshCap_spec atlas geometry 0).1))))
  let ceiling₀ : ℝ := min taylorCap₀ (quote.initialRadialDensityEntry geometry (parAt 0))
  have hCeiling₀Pos : 0 < ceiling₀ :=
    lt_min hTaylorCap₀Pos (quote.initialRadialDensityEntry_pos geometry (parAt 0))
  obtain ⟨Λ, hΛ, geoEntry, hGeoEntry, geoOne, bufferAt, fieldAt₁⟩ :=
    quote.initial_entries (U := collar) (rooms := rooms) (anchors := bank) (chosen.block 0).grade L α early guard 32
      hα hEarly.le hguard.le htol (by norm_num)
  let pdeEntry₀ : ℝ := min (physicalSharedDensityEntry (parAt 0) 32 atlas.radius (quote.solvedSourceFees geometry) J₀) ceiling₀
  have hDensity₀ := physicalSharedDensityEntry_spec (parAt 0) 32 atlas.radius (quote.solvedSourceFees geometry) J₀
    (by norm_num) atlas.radius_pos
  obtain ⟨mc, hmc, mcGeo, mcPDE, _metricAllow, respond⟩ :=
    purchase geoEntry pdeEntry₀ hGeoEntry (lt_min hDensity₀.1 hCeiling₀Pos)
  -- Fold Band-1 stage-0 caps (`stage0Entry₂`, `perturbCap₀`, `wideCap₀`) into `request' 0`!
  let request' : ℕ → ℝ := fun k =>
    if k = 0 then min (request 0) (min stage0Entry₂ (min perturbCap₀ wideCap₀)) else request k
  have hreq' : ∀ j, 0 < request' j := by
    intro j
    by_cases hj : j = 0
    · simp only [request', if_pos hj]
      exact lt_min (hreq 0) (lt_min hStage0Entry₂ (lt_min hPerturbCap₀ hWideCap₀))
    · simp only [request', if_neg hj]
      exact hreq j
  let initial : ℕ → ℝ := weightInitialAllowance request' mc
  have hinitPos : ∀ k, 0 < initial k := weightInitialAllowance_pos hreq' hmc
  let G : ℕ := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  let h₀ : ℝ := installedQuarticAmplitude atlas chosen initial guard hguard
  obtain ⟨hNum, minimum, hminOne, historyAt⟩ := respond request' hreq'
  have hh₀LeReq0 : h₀ ≤ request 0 := by
    have h1 : h₀ ≤ request' 0 := hNum.2.1
    simpa only [request', if_pos rfl] using h1.trans (min_le_left _ _)
  have hh₀LeStage0Entry₂ : h₀ ≤ stage0Entry₂ :=
    hNum.2.1.trans (by simpa only [request', if_pos rfl] using (min_le_right _ _).trans (min_le_left _ _))
  have hh₀LePerturb₀ : h₀ ≤ perturbCap₀ :=
    hNum.2.1.trans (by simpa only [request', if_pos rfl] using
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh₀LeWide₀ : h₀ ≤ wideCap₀ :=
    hNum.2.1.trans (by simpa only [request', if_pos rfl] using
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh₀LeCeiling₀ : h₀ ≤ ceiling₀ := hNum.2.2.2.1.trans (min_le_right _ _)
  have hh₀LeTaylor₀ : h₀ ≤ taylorCap₀ := hh₀LeCeiling₀.trans (min_le_left _ _)
  have hh₀LeInitDens : h₀ ≤ quote.initialRadialDensityEntry geometry (parAt 0) :=
    hh₀LeCeiling₀.trans (min_le_right _ _)
  -- 10. Pick `held := max minimum needed` and obtain BOTH `H₁` (Band-0) AND `H₂` (Band-1) curvature!
  let held : ℝ := max minimum needed
  have hOldMin : minimum ≤ held := le_max_left _ _
  have hNewMin : needed ≤ held := le_max_right _ _
  have hHeldGe1 : 1 ≤ held := hminOne.trans hOldMin
  obtain ⟨axis, haxis, initialPrice, hi, upper, lower, hl, stages, hst, column, hcol, fund, hfund,
    hist, fees, bill, hb, buy⟩ := historyAt held hOldMin
  have hGradePaid₀ : max 1 (J₀ + 513) + 1 ≤ G := by
    have actual : quarticFeedbackOrder (chosen.block 1).grade depth₀ ≤ fullOrder := by
      apply le_trans _ (le_max_right _ _)
      rw [(hobs.prices 1).1]
      exact Nat.le_succ _
    exact (hRoomBound₀.trans actual).trans ((Nat.le_succ _).trans (le_max_left _ _))
  have hGradePaid₂ : max 1 (J₂ 0 + 513) + 1 ≤ G := by
    have h1 : shapeOrder ≤ fullOrder := le_max_left _ _
    have h2 : fullOrder + 1 ≤ G := le_max_left _ _
    dsimp only [shapeOrder] at h1
    omega
  obtain ⟨H₁, hH₁, priced₁⟩ := terminal chosen initial hinitPos guard hguard G (le_max_left _ _)
    hGradePaid₀ held hNewMin L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨H₂, hH₂, rmax₂, hrmax₂, amax₂, hamax₂, consume₂⟩ :=
    bought₂ chosen initial hinitPos guard hguard held upper lower initialPrice stages
      hl (by linarith only [hi]) hst.le hist
  obtain ⟨maxμ₁, hmaxμ₁, firstBand₁⟩ := fieldAt₁ H₁ hH₁.le
  obtain ⟨maxμ₂, hmaxμ₂, stage0Band₂⟩ := hStage0FieldAt₂ H₂ hH₂.le
  -- Intersect ratio and amplitude ceilings so ONE single `(τ, tSched, A, fee, η, u, pl)` serves BOTH bands!
  obtain ⟨τ, hτ, hτCap, tSched, htSched, maxA, hmaxA, hAmax, fee, hfee, pick⟩ :=
    priced₁ (min 1 rmax₂) (lt_min zero_lt_one hrmax₂)
      (min 1 (min maxμ₁ (min maxμ₂ (min amax₂ (1 / H₂)))))
      (lt_min zero_lt_one (lt_min hmaxμ₁ (lt_min hmaxμ₂ (lt_min hamax₂ (one_div_pos.mpr hH₂)))))
  obtain ⟨η, hη, u, pl, receipt₁⟩ := pick (maxA / 2) ⟨half_pos hmaxA, half_lt_self hmaxA⟩
  have hRatioPos : 0 < totalRatio τ tSched := mul_pos hτ.1 (Finset.prod_pos (fun i _ => (htSched i).1))
  have hRatioOne : totalRatio τ tSched ≤ 1 :=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _ => (htSched j).1.le) (fun j _ => (htSched j).2))).trans hτ.2
  have hAmpHalfPos : 0 < maxA / 2 := half_pos hmaxA
  have hAmpHalfLe : maxA / 2 ≤ min 1 (min maxμ₁ (min maxμ₂ (min amax₂ (1 / H₂)))) :=
    (half_lt_self hmaxA).le.trans hAmax
  let μ : ℝ := (maxA / 2) * totalRatio τ tSched
  have μpos : 0 < μ := mul_pos hAmpHalfPos hRatioPos
  have hμLeAmp : μ ≤ maxA / 2 := mul_le_of_le_one_right hAmpHalfPos.le hRatioOne
  have μone : μ ≤ 1 := hμLeAmp.trans (hAmpHalfLe.trans (min_le_left _ _))
  have μmax₁ : μ ≤ maxμ₁ := hμLeAmp.trans (hAmpHalfLe.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have μmax₂ : μ ≤ maxμ₂ :=
    hμLeAmp.trans (hAmpHalfLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have μamax₂ : μ ≤ amax₂ :=
    hμLeAmp.trans (hAmpHalfLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have μinvH₂ : μ ≤ 1 / H₂ :=
    hμLeAmp.trans (hAmpHalfLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have hμH₂ : μ * H₂ ≤ 1 := (le_div_iff₀ hH₂).mp μinvH₂
  obtain ⟨bmax₂, hbmax₂, atBase₂⟩ := consume₂ τ tSched hτ (hτCap.trans (min_le_right _ _)) htSched
    (maxA / 2) fee η ⟨hAmpHalfPos, hAmpHalfLe.trans (min_le_left _ _)⟩ μamax₂ u pl
  -- 11. Run `quote.windows_of_priced_history_with_row_prices` on `receipt₁` and choose `base ≤ min 1 bmax₂`!
  have hWindows := quote.windows_of_priced_history_with_row_prices (keepRows := true) (sampleAll := true)
    (grades := @PaidMaterialGrades.fixedFlight n n) (interpolation := true) (anchors := bank)
    (hh := hh) (seed := seed) (spray := live) (q := p) (rawSmooth := rawSmooth) (core := Kcore)
    (copies := copies) (blocks := chosen) (U := collar) (names := inventoryMeasuredRowNames «D»)
    (rooms := rooms) (schedule := tSched) (pl := pl) (strength := held) (τ := τ) (A := maxA / 2)
    (price := fee) (η := η) (u := u) (charge := charge) (fund := fund)
    charts smoothRef hsolveAt hHeldGe1 hχRange (fun i => (hlayer i).1) immRef rad hgeom hrot
    hdSmooth hsfSmooth hdsSmooth fields.1 L α hα hmetPos (fun _ _ k => nativeMark_volume_haar k)
    (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall_compact k)
    (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall_pos k volume)
    (OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash) tolerance htol htolLe
    initial hinitPos guard hguard axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity hobs allStages 32 early Λ geoEntry H₁ maxμ₁ geoOne bufferAt firstBand₁
    μpos μone μmax₁ hNum.2.2.1 sampling cap₂ (hguardLeRoom.trans hroomSmooth) hsmooth₂ hgradeEq receipt₁
  obtain ⟨seeds₁, last, _hLast, hServeBase⟩ := hWindows
  obtain ⟨base, hBaseLe, hBaseOne, _, _, widths, pScale, eScale, _, _, _, _, _,
    measuredRun, runDoors, correction, installedHeight, _, savedCap, _, starts, _, validAndCols,
    applyStages⟩ := hServeBase (min 1 bmax₂) (lt_min zero_lt_one hbmax₂)
  -- Extract Band-1 Stage-0 curvature `InstalledReferenceCurvatureAt ... (max 1 (J₂ 0 + 513)) early₂ H₂`
  -- AND `OriginalInstalledPositiveRows ... G` on the EXACT SAME `(seeds₁, base, widths, pScale, eScale, runDoors)`!
  have hCurv₂ := atBase₂ seeds₁ base widths pScale eScale (hBaseLe.trans (min_le_right _ _)) hBaseOne
    tolerance L α axis fullOrder G fund column bill fees hGradePaid₂ measuredRun runDoors
  have hPosRows := (measuredRun.feedback_for_doors tolerance L α axis initialPrice fullOrder G
    charge fund upper lower stages column bill hist fees held τ tSched (maxA / 2) fee η u pl
    seeds₁ base widths pScale eScale runDoors).1
  obtain ⟨rowCost, inverseCost, hRow0Eq, hInv0Eq, stagesWithRows⟩ :=
    applyStages (fun _ => 32) (fun _ => by norm_num) rfl
  let angularAt : ℕ → ℝ → ℝ := fun k h => (radius / 2) * h ^ ((parAt k).β / 2)
  have hAmpOne : h₀ < 1 := (installedQuarticAmplitude_spec atlas chosen initial hinitPos guard hguard).2.1
  have hAllowedAng (k : ℕ) (h : ℝ) (hp : 0 < h) (hle : h ≤ h₀) : angularAt k h ∈ Ioc 0 (radius / 2) :=
    ⟨mul_pos (half_pos hradius) (Real.rpow_pos_of_pos hp _),
      mul_le_of_le_one_right (half_pos hradius).le (Real.rpow_le_one hp.le (hle.trans hAmpOne.le) (half_pos (parAt k).beta_pos).le)⟩
  have selected := quote.row_prices_at_angular_radius
    (rowCost := rowCost) (inverseCost := inverseCost)
    (grades := @PaidMaterialGrades.fixedFlight n n) (interpolation := true) (anchors := bank)
    (width := widths) (pulseWidth := pScale) (terminalWidth := eScale)
    (names := inventoryMeasuredRowNames «D») (rooms := rooms) (hh := hh) (place := pl) (seed := seed)
    (doors := runDoors) (spray := live) (q := p) (seeds := seeds₁) (rawSmooth := rawSmooth)
    (core := Kcore) (copies := copies) (U := collar) (fund := fund) (cap := savedCap) (τ := τ)
    (blocks := chosen) installedHeight.1 initial guard hguard starts L α (fun _ => 32)
    stagesWithRows angularAt hAllowedAng
  obtain ⟨slow, jointCost, unit, hSlow0Eq, hJoint0Eq, _, hSlowOne, slot, hSlots, states⟩ := selected
  obtain ⟨hsmallE, oldCaps, oldPaid, oldZero, _, _, points⟩ := states centers
  obtain ⟨hsmallE', _, hBlockEnt, hellipFout, _, _⟩ := correction centers
  have hHeightAndClosed := installedHeight.2.2 rfl
  -- 12. Later-stage (`stage ≥ 1`) Band-1 arbitrary-order `J₂` row/frame bounds & `FirstArrayOrderAt` caps!
  obtain ⟨Kfast₂, hKfast₂Pos, hLaterHighOrder⟩ :=
    later_highOrder_affine_row_frame_on_band
      (tensor := j₀) (hpos := hpos) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
      (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := (1 : ℝ)) (C := C) (code := code) (f := refF)
      (seed := seed) (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (hh := hh) (s := s)
      (dist := dist) (cb := cb) (db := db) (lim := lim) (χ := χ) (weight := weight) (weak := weak)
      (fields := fields) (B := B') (spray := live) (q := p)
      (ratios := fun i : Fin «D».beforePulse => prefixRatio tSched i.castSucc)
      (rp := prefixRatio tSched (Fin.last «D».beforePulse)) (rt := totalRatio τ tSched)
      (strength := held) (A := maxA / 2) (fee := fee) (ηp := η) (u := u) (place := pl)
      (width := widths) (pulseWidth := pScale) (terminalWidth := eScale) (doors := runDoors)
      (rawSmooth := rawSmooth) (core := Kcore) (copies := copies) (atlas := atlas) (U := collar)
      (names := inventoryMeasuredRowNames «D») (rooms := rooms) (seeds := seeds₁)
      (fund := fund) (cap := savedCap) (τ := τ) (blocks := chosen)
      basis₀ (fun i : indices => (i : M)) charts hsolveAt hHeldGe1 hχRange (fun i => (hlayer i).1)
      immRef rad hgeom hrot hdSmooth hsfSmooth hdsSmooth fields.1 L α hα
  choose laterEntry₂ hLaterEntry₂Pos hLaterBand₂ using fun k : ℕ =>
    hLaterHighOrder (J₂ k) (hJ₂ k) k (K_reader k) tolerance quote.η (2 * (1 + 32)) hηPos (by norm_num)
  choose laterPerturb hLaterPerturbPos _ hLaterFA using fun k : ℕ =>
    later_firstArrayOrderAt_of_cap atlas centers eScale hsmallE chosen.block g _ installedHeight.1
      k (J₂ k + 514) hguard.le
  choose wideCap hWideCapPos _ hWide using fun k : ℕ => exists_wide_band1_cap k
  -- Assemble pre-state Band-1 fees `R_row₂`, `slowFee₂`, `jointFee₂` (matching `slowFee₂_0`, `jointFee₂_0` at 0!).
  let R_row₂ : ℕ → ℝ := fun k =>
    if k = 0 then tolerance + quote.Kfast + quote.η else tolerance + Kfast₂ + quote.η
  let slowFee₂ : ℕ → ℝ := fun k =>
    twoBandSlowFee met bank.stemBudget (J₂ k) (R_row₂ k) (K_reader k) (pJ₂ k)
  let jointFee₂ : ℕ → ℝ := fun k =>
    twoBandJointFee n (radius / 2) bank.stemBudget (J₂ k) (R_row₂ k) quote.gaussianValue (gaussJetCost₂ k)
  have hRrow₂0Eq : R_row₂ 0 = tolerance + quote.Kfast + quote.η := rfl
  have hRrow₂NN : ∀ k, 0 ≤ R_row₂ k := fun k => by
    by_cases hk : k = 0
    · simp only [R_row₂, if_pos hk]; linarith only [htol, hKfastPos, hηPos]
    · simp only [R_row₂, if_neg hk]; linarith only [htol, hKfast₂Pos, hηPos]
  have hSlow₂0Eq : slowFee₂ 0 = slowFee₂_0 := rfl
  have hJoint₂0Eq : jointFee₂ 0 = jointFee₂_0 := rfl
  have hSlow₂Ge1 : ∀ k, 1 ≤ slowFee₂ k := fun k =>
    twoBandSlowFee_ge_one met bank.stemBudget (J₂ k) (R_row₂ k) (K_reader k) (pJ₂ k)
  let own : M → indices := fun xm => rooms.chart (slot xm)
  -- 13. Stage C: Receive caller's post-`Fout` `extraCap` for `stage ≥ 1`.
  obtain ⟨extraCap, hExtraPos, hSolveFail⟩ :=
    hAfterStageB (eScale := eScale) (μ := μ) (initial := initial)
      (rowCost := rowCost) (inverseCost := inverseCost) (slow := slow) (jointCost := jointCost)
      (R_row₂ := R_row₂) (slowFee₂ := slowFee₂) (jointFee₂ := jointFee₂) (own := own)
      installedHeight.1 hHeightAndClosed.2 hHeightAndClosed.1 hellipFout
      hsmallE μpos μone hinitPos hRow0Eq hInv0Eq hSlow0Eq hJoint0Eq hRrow₂0Eq hRrow₂NN hSlow₂0Eq hJoint₂0Eq hSlow₂Ge1
  -- Build Band-0 later-stage caps (`pdeEntry`, `angleCap`, `rowCap`, `chargeCap`) and fold everything into `caps' (k + 1)`!
  let ordersBand0 : ℕ → ℕ := fun k =>
    quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade k (chosen.block (k + 1)).grade)
      (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc + 3
  let feesBand0 : ℕ → ℕ → ℝ × ℝ := fun k =>
    quote.radialStageSourceFees geometry k (ordersBand0 k) (slow k) (jointCost k)
  let pdeEntry : ℕ → ℝ := fun k =>
    physicalSharedDensityEntry (parAt k) 32 atlas.radius (feesBand0 k) (ordersBand0 k)
  have hPdePos (k : ℕ) : 0 < pdeEntry k :=
    (physicalSharedDensityEntry_spec (parAt k) 32 atlas.radius (feesBand0 k) (ordersBand0 k)
      (by norm_num) atlas.radius_pos).1
  choose angleCap hAngleCapPos _ hAngleBound using fun k : ℕ =>
    quote.radial_primary_moment_entry geometry (parAt k) (observer k) (ordersBand0 k) (degrees k)
      (slow k) (jointCost k) (angular k) coord (epsAt k) (heps k)
  let stageLateCap : ℕ → ℝ := fun k =>
    min (pdeEntry k) (min (angleCap k) (min (originalChargedGridRowCap (parAt k) (detPrice k))
      (min (charges.cap atlas geometry (parAt k) (slow k) (jointCost k) (epsAt k) : ℝ)
        (min (wideCap k) (min (laterPerturb k) (min (laterEntry₂ k) (extraCap k)))))))
  have hStageLatePos (k : ℕ) : 0 < stageLateCap k :=
    lt_min (hPdePos k) (lt_min (hAngleCapPos k)
      (lt_min (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
        (lt_min (charges.cap atlas geometry (parAt k) (slow k) (jointCost k) (epsAt k)).property
          (lt_min (hWideCapPos k) (lt_min (hLaterPerturbPos k) (lt_min (hLaterEntry₂Pos k) (hExtraPos k)))))))
  let caps' : ℕ → ℝ := fun k => if k = 0 then oldCaps 0 else min (oldCaps k) (stageLateCap k)
  have hCaps'LeOld (k : ℕ) : caps' k ≤ oldCaps k := by
    by_cases hk : k = 0
    · simp only [caps', if_pos hk]; exact le_rfl
    · simp only [caps', if_neg hk]; exact min_le_left _ _
  have hCaps'Pos (k : ℕ) : 0 < caps' k := by
    by_cases hk : k = 0
    · simp only [caps', if_pos hk]; exact (oldPaid 0).1
    · simp only [caps', if_neg hk]; exact lt_min (oldPaid k).1 (hStageLatePos k)
  have hCaps'LeInit (k : ℕ) : caps' k ≤ initial k := (hCaps'LeOld k).trans (oldPaid k).2
  have hCaps'Zero : caps' 0 = initial 0 := by simp only [caps', if_pos rfl]; exact oldZero
  have hCaps'LeLate (k : ℕ) (hk : k ≠ 0) : caps' k ≤ stageLateCap k := by
    simp only [caps', if_neg hk]; exact min_le_right _ _
  have hCaps'LeExtra (k : ℕ) (hk : k ≠ 0) : caps' k ≤ extraCap k :=
    (hCaps'LeLate k hk).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))))
  have hh₀Spec := installedQuarticAmplitude_spec atlas chosen initial hinitPos guard hguard
  have hh₀CapsSpec := installedQuarticAmplitude_spec atlas chosen caps' hCaps'Pos guard hguard
  have hAmpEq' : installedQuarticAmplitude atlas chosen caps' guard hguard = h₀ :=
    installedQuarticAmplitude_initial_congr atlas chosen caps' initial guard hguard hCaps'Zero
  have h₀LeCap0 : h₀ ≤ finiteExitCap atlas chosen caps' guard hguard 0 := by
    rw [← hAmpEq']; exact hh₀CapsSpec.2.2
  have hInitStd : PhysicalIterationStandard atlas centers eScale hsmallE chosen.block g _
      ((eScale : ℝ) * μ) 0
      (PhysicalIterationState.first (n := n) (M := M) h₀ hh₀Spec.1 hh₀Spec.2.1) := hBlockEnt.1
  -- 14. Apply `runEndpoint` by contradiction to obtain the single reached failed state `(stage, state)`.
  by_contra hNoWitness
  have hNoReach : ¬ ReachablePacketSolves atlas centers eScale hsmallE chosen.block g _
      ((eScale : ℝ) * μ) (fun k => (parAt k).β)
      (finiteExitCap atlas chosen caps' guard hguard) guard
      (PhysicalIterationState.first (n := n) (M := M) h₀ hh₀Spec.1 hh₀Spec.2.1) := by
    intro hAllSolve
    obtain ⟨Hrun, _, hwitness⟩ := runEndpoint comparison velocity chosen hobs.prices hobs.observe
      guard hguard hguardLeReserve caps' (fun k => (parAt k).β) hCaps'Pos
      (fun k => (parAt k).beta_pos.le) (fun k => (parAt k).fine_width)
      _ installedHeight.1 centers eScale hsmallE μ μpos μone
      h₀ hh₀Spec.1 hh₀Spec.2.1 hInitStd h₀LeCap0 hAllSolve hHeightAndClosed.1
    exact hNoWitness ⟨_, hwitness⟩
  unfold ReachablePacketSolves at hNoReach
  push_neg at hNoReach
  obtain ⟨stage, state, hReached, hStd, hAmpCap, hLowLt, hNotSolve⟩ := hNoReach
  have hAmpInit : state.amplitude ≤ h₀ :=
    reached_amplitude_le_initial atlas centers eScale hsmallE chosen.block g _
      ((eScale : ℝ) * μ) (fun k => (parAt k).β)
      (finiteExitCap atlas chosen caps' guard hguard) guard _ _ hReached
  have hAmpOldCap : state.amplitude ≤ finiteExitCap atlas chosen oldCaps guard hguard stage :=
    hAmpCap.trans (finiteExitCap_mono atlas chosen caps' oldCaps guard hguard hCaps'LeOld stage)
  have hAmpLate (hne : stage ≠ 0) : state.amplitude ≤ stageLateCap stage :=
    hAmpCap.trans ((finiteExitCap_le_uniform atlas chosen caps' guard hguard stage).trans
      ((min_le_left _ _).trans (hCaps'LeLate stage hne)))
  have hAmpExtra (hne : stage ≠ 0) : state.amplitude ≤ extraCap stage :=
    (hAmpLate hne).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))))
  -- Verify PDE entry, charge cap, row return, primary budget, and wide cap at `(stage, state)`.
  have hPdeAt : state.amplitude ≤ pdeEntry stage := by
    cases stage with
    | zero =>
      have hZeroPde : pdeEntry 0 = quote.initialRadialDensityEntry geometry (parAt 0) := by
        dsimp only [pdeEntry, feesBand0, ordersBand0]
        rw [hSlow0Eq, hJoint0Eq]; rfl
      rw [hZeroPde]
      exact hAmpInit.trans hh₀LeInitDens
    | succ k => exact (hAmpLate (Nat.succ_ne_zero k)).trans (min_le_left _ _)
  have hChargeCapAt : state.amplitude ≤
      (charges.cap atlas geometry (parAt stage) (slow stage) (jointCost stage) (epsAt stage) : ℝ) := by
    cases stage with
    | zero =>
      rw [hSlow0Eq, hJoint0Eq]
      exact hAmpInit.trans (hh₀LeTaylor₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    | succ k =>
      exact (hAmpLate (Nat.succ_ne_zero k)).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hRowReturnAt : OriginalChargedRowReturnAt (parAt stage) (detPrice stage) state.amplitude := by
    cases stage with
    | zero =>
      exact originalChargedRowReturnAt_of_cap (parAt 0) (detPrice 0) state.positive
        (hAmpInit.trans (hh₀LeTaylor₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))
    | succ k =>
      exact originalChargedRowReturnAt_of_cap (parAt (k + 1)) (detPrice (k + 1)) state.positive
        ((hAmpLate (Nat.succ_ne_zero k)).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hPrimaryAt : (9 / 8 : ℝ) < ((degrees stage + 1 : ℕ) : ℝ) * (parAt stage).β →
      quote.RadialPrimaryBudget geometry (parAt stage) (nativeGridFeedbackDepth n stage - 520)
        (observer stage) (ordersBand0 stage) (degrees stage) (slow stage) (jointCost stage)
        (angular stage) coord (epsAt stage) state.amplitude := by
    intro hgap
    cases stage with
    | zero =>
      rw [hSlow0Eq, hJoint0Eq]
      exact hAngleSpent₀ hgap state.amplitude state.positive
        (hAmpInit.trans (hh₀LeTaylor₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    | succ k =>
      exact hAngleBound (k + 1) hgap state.amplitude state.positive
        ((hAmpLate (Nat.succ_ne_zero k)).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hWideBound : 256 * Real.sqrt (state.amplitude ^ blockExponent stage) <
      ((1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 4 := by
    cases stage with
    | zero => exact hWide₀ state.amplitude state.positive (hAmpInit.trans hh₀LeWide₀)
    | succ k =>
      exact hWide (k + 1) state.amplitude state.positive
        ((hAmpLate (Nat.succ_ne_zero k)).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))))
  -- Width arm & Stage-0 divided curvature bounds at `(stage, state)`.
  have hGradeStOuter : (chosen.block stage).grade = Checks.outputGrade (blockExponent stage) :=
    (hobs.prices stage).1
  have hExpStOuter : (chosen.block stage).ε = blockExponent stage / 2048 := (hobs.prices stage).2.1
  have hWidthArmsOuter := (physicalObserverEntry_spec (parAt stage) 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (hPdeAt.trans (min_le_left _ _))
    state.incomingExponent (chosen.block stage).ε hExpStOuter state.width_le_one (hStd.feedback_margin hExpStOuter)
  have hActualWidthOuter :
      ((1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128 ≤
        state.width * state.amplitude ^ (chosen.block stage).ε := by
    let par := parAt stage
    let lossSt : ℝ := blockExponent stage / 640 - par.β
    have hSampledLoss : materialWindowLoss true par (blockExponent stage) lossSt :=
      (physical_fixed_flight_loss par).2.1
    have hEnrolled : sampledFeedbackBand true par (blockExponent stage - 2 * par.β - 2 * lossSt) :=
      materialWindowLoss.band par (Or.inl rfl) hSampledLoss
    have hHexEq : blockExponent stage / 2 - par.β - lossSt =
        blockExponent stage / 2 - blockExponent stage / 640 := by dsimp only [lossSt]; ring
    obtain ⟨_, _, _, uSmall, _, sourceSmall, _⟩ :=
      native_flight_interpolation_window hStd hExpStOuter par (blockExponent stage - 2 * par.β - 2 * lossSt)
        hEnrolled.floor
    change Real.sqrt (state.amplitude ^ (blockExponent stage - 2 * par.β - 2 * lossSt)) ≤ _ at sourceSmall
    rw [gaussian_flight_wavelength state.positive, hHexEq] at sourceSmall
    have comp := sourceSmall.trans uSmall
    linarith only [comp, Real.rpow_nonneg state.positive.le (blockExponent stage / 2 - blockExponent stage / 640)]
  have hStage0CurvBound : stage = 0 → ∀ i z, z ∈ atlas.observationSet centers eScale i → ∀ k ≤ J₂ 0 + 2,
      ‖iteratedFDeriv ℝ (k + 2)
        (nativePosition (_ ∘ ((atlas.chart i).symm : E n → M)) (centers i) eScale) z‖ ≤
        early₂ + 2 := by
    intro _ i z hz k hk
    have hraw := hCurv₂ i (centers i) z hz k (by omega : k ≤ max 1 (J₂ 0 + 513))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr μpos)] at hraw
    have hmul := mul_le_mul_of_nonneg_left hraw μpos.le
    rw [← mul_assoc, mul_inv_cancel₀ μpos.ne', one_mul] at hmul
    refine hmul.trans ?_
    by_cases hk0 : k = 0
    · simp only [if_pos hk0]
      have h1 : μ * (early₂ + 1) ≤ early₂ + 1 := by nlinarith only [μone, hEarly₂]
      linarith only [h1, hμH₂]
    · simp only [if_neg hk0]
      nlinarith only [μone, hEarly₂]
  -- 15. Construct ONE shared room family `R` + Band-0 `E₀` + Band-1 `E₀c` + arbitrary-order `J₂ stage` room jets
  --     by delegating directly to `Neon2TwoBandRootRooms.twoBand_root_single_room_at_point` & `twoBand_root_assemble_partitions`!
  have hFAStage : FirstArrayOrderAt atlas centers eScale chosen.block g _ μ L α guard stage
      (J₂ stage + 514) state := by
    cases stage with
    | zero =>
      have hFA₀ : FirstArrayOrderAt atlas centers eScale chosen.block g _ μ L α guard 0
          (max 1 (J₂ 0 + 513) + 1) state :=
        hPerturb₀ centers eScale hsmallE _ installedHeight.1 μ L α μpos.le μone
          (fun j z hz ord h1 hle => hPosRows centers j z hz ord h1 (hle.trans hGradePaid₂))
          state hStd (hAmpInit.trans hh₀LePerturb₀) hLowLt.le
      have hordEq : max 1 (J₂ 0 + 513) + 1 = J₂ 0 + 514 := by have := hJ₂ 0; omega
      rwa [← hordEq]
    | succ k =>
      exact hLaterFA (k + 1) μ L α μpos.le μone state hStd
        ((hAmpLate (Nat.succ_ne_zero k)).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
        hLowLt.le
  have hRoomsTwoBand :
      ∀ (phase : indices → (ℕ ⊕ ℕ) → E n → ℝ) (wave : indices → (ℕ ⊕ ℕ) → ℝ),
        let par := parAt stage
        let J := ordersBand0 stage
        let t := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
        let t_big := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 512)
        let fee := feesBand0 stage
        let d₀ : {v : ℝ // 0 < v} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
        let M₀_raw := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
        let site := physicalMixedSite atlas geometry centers eScale hsmallE (chosen.block stage) g _
          installedHeight.1 μ μpos μone stage par.β par.beta_pos.le par.fine_width state phase wave
        let H₀ : indices → Type _ := fun o =>
          nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code weight (fun _ _ => 1)
            B' p (fun a x => (fields.2.1 a x).2) (o : M) j₀ g (originalCutoffBody atlas (fun l : indices => (l : M)) o)
        let laws₀ : ∀ o, H₀ o → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k) :=
          fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
        let bodies₀ : ∀ o, H₀ o → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k) :=
          fun _ => nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k)
        ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
          (laws₀ (own xm)) (bodies₀ (own xm))
          ((radius / 2) * state.amplitude ^ (par.β / 2)) xm,
        (∀ xm : M, (R xm).radius = t / 4) ∧
        (∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius) ∧
        ((∀ xm : M, (R xm).active ⊆ site.obs (own xm)) ∧
          (∀ o : indices, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)) ∧
        (∀ _xm : M, FirstArrayOrderAt atlas centers eScale chosen.block g _ μ L α guard stage
          (J₂ stage + 514) state) ∧
        (∀ xm : M, (R xm).packet.window = Metric.ball (R xm).center t ∧
          (R xm).packet.window ⊆ site.obs (own xm) ∧
          PurchasedNormalRowBounds (R xm).normal met (J₂ stage) (R xm).packet.window t
            (R_row₂ stage) (K_reader stage) ∧
          ∃ h2t_big : 0 < 2 * t_big,
            WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big))
              (R xm).normal.row (R_row₂ stage) ∧
            WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big))
              (fderiv ℝ (R xm).normal.row) (R_row₂ stage) ∧
            WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big))
              (R xm).normal.frame 2) ∧
        (∃ E₀ : ReachedGaussianPartition (law := laws₀) (body := bodies₀) R, E₀.width = (fun x => (R x).radius / 2) ∧
          E₀.PhysicalBumps R (t / 128) ∧
          (∀ order x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
            ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
          (∀ xm : M, (R xm).packet.count ≤ ∑ o : indices, Fintype.card (bank.Label o true)) ∧
          (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true ∧
            PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t
              (rowCost stage) (inverseCost stage)) ∧
          ∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
          (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
            (R xm).packet.PolynomialGaussianBounds ((radius / 2) * state.amplitude ^ (par.β / 2)) quote.«λ»
              (radialMaterialValueFee n (radius / 2) quote.gaussianValue) ∧
            ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
                bank.productMassFee ∧
              ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
            ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
              (radialMaterialJointFee n J (radius / 2) quote.gaussianValue (jointCost stage))) ∧
          TwoBandSharedTargetSpec R E₀ stage J par scalar w fee) ∧
        TwoBandCoarseBand1Spec R par d₀ ∧
        (∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
          ∀ xm : M, ∃ (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin (R xm).packet.count),
          m₂ ≤ ∑ o : indices, Fintype.card (bank.Label o true) ∧
          (∀ z ∈ (R xm).packet.window, ‖(R xm).packet.templateRaw slots₂ z‖ ≤ M₀_raw) ∧
          (∀ z ∈ (R xm).packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
            let pRaw := (R xm).packet.templateRaw slots₂ z a
            ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
          WeightedJetBound (J₂ stage) w (R xm).packet.window ((R xm).packet.templateRaw slots₂) (slowFee₂ stage) ∧
          ∀ K_set ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice (J₂ stage) w K_set (jointFee₂ stage)) := by
    intro phase wave par J t t_big fee d₀ M₀_raw site H₀ laws₀ bodies₀
    have hGradeSt : (chosen.block stage).grade = Checks.outputGrade (blockExponent stage) := hGradeStOuter
    have hExpSt : (chosen.block stage).ε = blockExponent stage / 2048 := hExpStOuter
    let lossSt : ℝ := blockExponent stage / 640 - par.β
    have hWideLoss : par.η ≤ lossSt := (physical_fixed_flight_loss par).1
    have hSampledLoss : materialWindowLoss true par (blockExponent stage) lossSt :=
      (physical_fixed_flight_loss par).2.1
    let z_big : ℝ := blockExponent stage - blockExponent stage / 256
    have hEnrolledBig : sampledFeedbackBand true par z_big := by
      simp only [sampledFeedbackBand, ↓reduceIte, z_big]
      exact le_rfl
    have htPos : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
    have htBigPos : 0 < t_big := mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
    have hSizeBigEq : (1 + 32 : ℝ) * Real.sqrt (state.amplitude ^ z_big) = t_big := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul state.positive.le]
      change (1 + 32 : ℝ) * state.amplitude ^ (z_big * (1 / 2)) =
        (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 512)
      congr 2
      dsimp only [z_big]
      ring
    have htLeBig : t ≤ t_big := by
      have hpow := Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage / 2 - blockExponent stage / 512 ≤
          blockExponent stage / 2 - blockExponent stage / 640 by
          have hb := blockExponent_pos stage; linarith only [hb])
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    let w : {s : ℝ // 0 < s} := ⟨t / 128, by positivity⟩
    have hWidthArms := hWidthArmsOuter
    have hHexEq : blockExponent stage / 2 - par.β - lossSt =
        blockExponent stage / 2 - blockExponent stage / 640 := by dsimp only [lossSt]; ring
    have hActualWidth : (w : ℝ) ≤ state.width * state.amplitude ^ (chosen.block stage).ε := hActualWidthOuter
    have hwOne : (w : ℝ) ≤ 1 := hActualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
      (Real.rpow_le_one state.positive.le state.small.le (chosen.block stage).ε_pos.le)).trans state.width_le_one)
    have hShort : (w : ℝ) ≤ 2 * t := by change t / 128 ≤ 2 * t; linarith only [htPos]
    have hWholeHaarAt : book.WholeHaarPrice δ₁ 3 (J₂ stage) (pJ₂ stage) ((radius / 2) * state.amplitude ^ (par.β / 2)) :=
      hWholeHaar₂ stage ((radius / 2) * state.amplitude ^ (par.β / 2))
        (hAllowedAng stage state.amplitude state.positive hAmpInit)
    have hObsInWin : ∀ o : indices, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o := fun o z hz =>
      (interior_subset (observed_inside_physical_source site (fun l : indices => (l : M)) charts hcover o hz)).2
    have hSource := (exists_physicalMixedSite_demand_forcingJet_bound (κ := ℕ ⊕ ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers eScale hsmallE (chosen.block stage) hGradeSt g _ installedHeight.1
      μ μpos μone stage par.β par.beta_pos.le par.fine_width state phase wave hStd.1
      hWidthArms.2 w hActualWidth
    choose y coord hx reached using points
    have individual (xm : M) := by
      let a := slot xm
      let i := own xm
      have member : a ∈ rooms.centers := (hSlots xm).1
      have innerY : centers i + (eScale : ℝ) • y xm ∈ Metric.ball (atlas.chart i a) (rooms.radius a / 8) := by
        rw [coord xm]; exact (hSlots xm).2
      have hChartEq : (atlas.chart i) xm = (extChartAt 𝓘(ℝ, E n) (i : M)) xm :=
        congrArg (fun e : PartialEquiv M (E n) => e xm) (charts i)
      have target : centers i + (eScale : ℝ) • y xm ∈ (extChartAt 𝓘(ℝ, E n) (i : M)).target := by
        rw [coord xm]
        change (atlas.chart i) xm ∈ (extChartAt 𝓘(ℝ, E n) (i : M)).target
        rw [hChartEq]
        exact (extChartAt 𝓘(ℝ, E n) (i : M)).map_source (hx xm)
      have back : (extChartAt 𝓘(ℝ, E n) (i : M)).symm (centers i + (eScale : ℝ) • y xm) = xm := by
        rw [coord xm]
        change (extChartAt 𝓘(ℝ, E n) (i : M)).symm ((atlas.chart i) xm) = xm
        rw [hChartEq]
        exact (extChartAt 𝓘(ℝ, E n) (i : M)).left_inv (hx xm)
      have info := reached xm stage state hStd hAmpInit hAmpOldCap hLowLt.le
      have roomEx := info.2.2.2 par (blockExponent stage) lossSt (Or.inl rfl)
        (par.eta_pos.le.trans hWideLoss) hSampledLoss
      have ht0 := roomEx.choose
      let N := roomEx.choose_spec.choose
      have hN := roomEx.choose_spec.choose_spec
      have aff := hN.1
      have stress := hN.2.1
      have metN := hN.2.2.1
      have val := hN.2.2.2.1
      have der := hN.2.2.2.2.1
      let P := hN.2.2.2.2.2.choose
      have hP := hN.2.2.2.2.2.choose_spec
      have window0 := hP.1
      have forcing := hP.2.1
      let menu := hP.2.2.2.choose
      have hMenu := hP.2.2.2.choose_spec
      have receipt := hMenu.1
      let W := hMenu.2.choose
      have hW := hMenu.2.choose_spec
      have observed0 := hW.1
      have equals := hW.2.1
      have signed := hW.2.2.1
      have rawPrices0 := hW.2.2.2.1
      have damping := hW.2.2.2.2.1
      have jointPrice0 := hW.2.2.2.2.2.1
      have responses := hW.2.2.2.2.2.2.1
      have plan := hW.2.2.2.2.2.2.2
      have hSizeEq : (1 + 32 : ℝ) * Real.sqrt (state.amplitude ^ (blockExponent stage - 2 * par.β - 2 * lossSt)) = t := by
        rw [gaussian_flight_wavelength state.positive, hHexEq]
      have ht : 0 < t := hSizeEq ▸ ht0
      have window : P.window = Metric.ball (y xm) t := hSizeEq ▸ window0
      have observed : Metric.closedBall (y xm) (2 * t) ⊆ atlas.observationSet centers eScale i ∩ N.domain :=
        hSizeEq ▸ observed0
      have chartBack : (site.chart i).symm (y xm) = xm := by
        change (atlas.chart i).symm (centers i + (eScale : ℝ) • y xm) = xm
        exact (congrArg (fun e : PartialEquiv M (E n) => e.symm (centers i + (eScale : ℝ) • y xm)) (charts i)).trans back
      have physicalBall : Metric.closedBall (y xm) (t / 2) ⊆ CenteredGaussianMenu.sourceInterior site i :=
        observed_flight_ball_source site (fun l : indices => (l : M)) charts hcover i ht observed
      have hCommon := menu.reached_common_pair
        (width := widths) (pulseWidth := pScale) (names := inventoryMeasuredRowNames «D»)
        (rooms := rooms) (U := collar) (hh := hh) (place := pl) (seed := seed) (doors := runDoors)
        (spray := live) (q := p) (seeds := seeds₁) (rawSmooth := rawSmooth) (terminalWidth := eScale)
        bank (hx xm) a charts (centers i) target back hsolveAt hHeldGe1 hχRange
        (fun l => (hlayer l).1) immRef rad hgeom hrot hdSmooth hsfSmooth hdsSmooth fields.1
      have hCenterReader := original_mean_reader_at_reached_row
        (width := widths) (pulseWidth := pScale) (names := inventoryMeasuredRowNames «D»)
        (rooms := rooms) (U := collar) (hh := hh) (place := pl) (seed := seed) (doors := runDoors)
        (spray := live) (q := p) (seeds := seeds₁) (rawSmooth := rawSmooth) (tensor := j₀)
        basis₀ (fun l : indices => (l : M)) charts hsolveAt hHeldGe1 hχRange (fun l => (hlayer l).1)
        immRef rad hgeom hrot hdSmooth hsfSmooth hdsSmooth fields.1 met (J₂ stage + 513) δ₁ (K_reader stage)
        (hNominalReader stage δ₁ le_rfl) eScale a (centers i) (y xm) innerY
      have hRowDerivFrameBigEx :
          ∃ h2t_big : 0 < 2 * t_big,
            WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (y xm) (2 * t_big)) N.row (R_row₂ stage) ∧
            WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (y xm) (2 * t_big)) (fderiv ℝ N.row) (R_row₂ stage) ∧
            WeightedJetBound (J₂ stage) ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (y xm) (2 * t_big)) N.frame 2 := by
        have hAtFieldReader := hCenterReader _ (by
          rw [← dist_eq_norm]
          have h1 := (le_max_left _ _).trans info.2.2.1.le
          exact h1.trans (htolLe.trans (by linarith only [hδ])))
        cases stage with
        | zero =>
          have hFA₀ : FirstArrayOrderAt atlas centers eScale chosen.block g _ μ L α guard 0
              (max 1 (J₂ 0 + 513) + 1) state :=
            hPerturb₀ centers eScale hsmallE _ installedHeight.1 μ L α μpos.le μone
              (fun j z hz ord h1 hle => hPosRows centers j z hz ord h1 (hle.trans hGradePaid₂))
              state hStd (hAmpInit.trans hh₀LePerturb₀) hLowLt.le
          have hPhys0 := hFA₀.1.native_tables hsmallE
          have hYDom : y xm ∈ N.domain := (observed (Metric.mem_closedBall_self (by positivity))).2
          obtain ⟨frameEq, frameUpper, _⟩ := reached_polar_normal_frame_two_sided
            (width := widths) (pulseWidth := pScale) (names := inventoryMeasuredRowNames «D»)
            (rooms := rooms) (U := collar) (hh := hh) (place := pl) (seed := seed) (spray := live)
            (q := p) (seeds := seeds₁) (doors := runDoors) (rawSmooth := rawSmooth) (core := Kcore)
            (copies := copies) (fund := fund) (cap := savedCap) (τ := τ) (terminalWidth := eScale)
            (tensor := j₀) a centers (starts i (centers i)) _ hPhys0.1 hPhys0.2.1 hsmallE (y xm)
            (validAndCols a member (centers i)).1 innerY ((eScale : ℝ) * μ) N hYDom aff
          have hComplete := original_complete_first_pair_price_at
            (width := widths) (pulseWidth := pScale) (names := inventoryMeasuredRowNames «D»)
            (rooms := rooms) (hh := hh) (place := pl) (seed := seed) (spray := live) (q := p)
            (seeds := seeds₁) (doors := runDoors) (rawSmooth := rawSmooth) (U := collar) (tensor := j₀)
            basis₀ (fun l : indices => (l : M)) charts hsolveAt hHeldGe1 hχRange (fun l => (hlayer l).1)
            immRef rad hgeom hrot hdSmooth hsfSmooth hdsSmooth fields.1 quote.Kfast quote.fast
            eScale a (centers i) (y xm) innerY
          have hClose0 : _root_.dist (N.row (y xm)) _ < tolerance := by
            rw [val]; exact (le_max_left _ _).trans_lt info.2.2.1
          have hCloseD0 : _root_.dist (fderiv ℝ N.row (y xm)) _ < tolerance := by
            rw [der]; exact (le_max_right _ _).trans_lt info.2.2.1
          have hVBound : ‖N.row (y xm)‖ ≤ tolerance + quote.Kfast := by
            have htri := norm_le_norm_sub_add (N.row (y xm))
              (originalPolarTerminalModel (width := widths) (pulseWidth := pScale)
                (names := inventoryMeasuredRowNames «D») (rooms := rooms) (U := collar) (seed := seed)
                (hh := hh) (place := pl) (doors := runDoors) (spray := live) (q := p) (seeds := seeds₁)
                (terminalWidth := eScale) j₀ i a (centers i) (y xm))
            rw [← dist_eq_norm] at htri
            linarith only [htri, hClose0, hComplete.1]
          have hDBound : ‖fderiv ℝ N.row (y xm)‖ ≤ tolerance + quote.Kfast := by
            have htri := norm_le_norm_sub_add (fderiv ℝ N.row (y xm))
              (originalPolarFastOperator (width := widths) (pulseWidth := pScale)
                (names := inventoryMeasuredRowNames «D») (rooms := rooms) (U := collar) (seed := seed)
                (hh := hh) (place := pl) (doors := runDoors) (spray := live) (q := p) (seeds := seeds₁)
                (terminalWidth := eScale) j₀ basis₀ (i : M) a (centers i) (y xm))
            rw [← dist_eq_norm] at htri
            linarith only [htri, hCloseD0, hComplete.2]
          have hAtOne : FullMetricRowJetPrice met 1 (K_reader 0) (N.row (y xm)) := by
            rw [val]
            exact ⟨hAtFieldReader.1.1, hAtFieldReader.1.2.1, hAtFieldReader.1.2.2.1,
              fun k hk => hAtFieldReader.1.2.2.2 k (by omega)⟩
          obtain ⟨h2t, hR0, hD0, hF0⟩ := stage0Band₂ chosen (max 1 (J₂ 0 + 513) + 1) rfl le_rfl
            centers eScale hsmallE μ μpos μmax₂ _ installedHeight.1 state guard hFA₀ hLowLt.le
            hStd hExpSt (hAmpInit.trans hh₀LeStage0Entry₂) a member (y xm) innerY
            (fun z hz k hk => hCurv₂ i (centers i) z hz k hk) _ N
            (frameEq ▸ frameUpper) frameUpper aff met hAtOne hVBound hDBound par
            z_big hEnrolledBig
          have hScaleEq0 : 2 * ((1 + 32 : ℝ) * Real.sqrt (state.amplitude ^ z_big)) = 2 * t_big := by
            rw [hSizeBigEq]
          have hMotLe : min quote.η (min (radius / 2) ((1 / 8) / (1 + |K_reader 0|))) ≤ quote.η := min_le_left _ _
          have hFrLe : 1 + min 1 quote.η ≤ (2 : ℝ) := by linarith only [min_le_left (1 : ℝ) quote.η]
          have hR0' := weightedJetBound_mono_bound (by dsimp only [R_row₂]; rw [if_pos rfl]; linarith only [hMotLe]) hR0
          have hD0' := weightedJetBound_mono_bound (by dsimp only [R_row₂]; rw [if_pos rfl]; linarith only [hMotLe]) hD0
          have hF0' := weightedJetBound_mono_bound hFrLe hF0
          refine ⟨by positivity, ?_⟩
          simpa only [hScaleEq0] using And.intro hR0' (And.intro hD0' hF0')
        | succ k =>
          have hAmpEntryK : state.amplitude ≤ laterEntry₂ (k + 1) :=
            (hAmpLate (Nat.succ_ne_zero k)).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans (min_le_left _ _)))))))
          have hYDom : y xm ∈ N.domain := (observed (Metric.mem_closedBall_self (by positivity))).2
          obtain ⟨_, hRk, hDk, hFk⟩ := hLaterBand₂ (k + 1) a member centers (starts i (centers i)) hsmallE
            state guard (J₂ (k + 1) + 514) hStd hFAStage hExpSt le_rfl hAmpEntryK
            (validAndCols a member (centers i)).2 (validAndCols a member (centers i)).1
            (y xm) innerY N hYDom aff val der met hAtFieldReader.1 info.2.2.1 par
            z_big hEnrolledBig
          have hScaleEqK : 2 * (1 + 32 : ℝ) * Real.sqrt (state.amplitude ^ z_big) = 2 * t_big := by
            rw [mul_assoc, hSizeBigEq]
          refine ⟨by positivity, ?_⟩
          simpa only [R_row₂, if_neg (Nat.succ_ne_zero k), hScaleEqK] using And.intro hRk (And.intro hDk hFk)
      exact twoBand_root_single_room_at_point hmetPos book bank (hx xm) chartBack stress metN
        ht htLeBig window forcing physicalBall menu receipt W hCommon observed equals signed
        hShort hwOne hλPos (hK_readerPos stage).le (hpJ₂Pos stage).le (hGaussJetCost₂Pos stage).le
        ⟨fun bslow hbs => rawPrices0.1 bslow (by rw [hSizeEq]; exact hbs),
          ⟨hSizeEq ▸ rawPrices0.2.1, rawPrices0.2.2⟩⟩
        damping (fun bslow hbs => jointPrice0 bslow (by rw [hSizeEq]; exact hbs)) responses
        (plan geometry μpos μone par.β par.beta_pos.le par.fine_width phase wave)
        (fun L hL => hCenterReader L (by rwa [dist_eq_norm]))
        hWholeHaarAt (hGaussJets₂ stage) hRowDerivFrameBigEx
    have hAss :=
      twoBand_root_assemble_partitions book bank par rfl own hObsInWin hλPos hγ (hSlowOne stage)
        hWideLoss hWideBound hwOne hSource hPdeAt individual
    exact ⟨hAss.choose, hAss.choose_spec.1, hAss.choose_spec.2.1, hAss.choose_spec.2.2.1,
      fun _ => hFAStage, hAss.choose_spec.2.2.2.1, hAss.choose_spec.2.2.2.2.1,
      hAss.choose_spec.2.2.2.2.2.1, hAss.choose_spec.2.2.2.2.2.2⟩
  exact hNotSolve (hSolveFail (caps' := caps') (stage := stage) (state := state)
    hCaps'Pos hCaps'LeInit hCaps'LeExtra hStd hAmpInit hh₀LeReq0 hAmpCap
    hAmpExtra hLowLt hChargeCapAt hRowReturnAt hPrimaryAt ⟨hActualWidthOuter, hWidthArmsOuter.1⟩
    hStage0CurvBound hRoomsTwoBand)


end CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance
