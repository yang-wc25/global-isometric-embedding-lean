import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredMomentBounds
import CriticalEmbedding.Coefficients.NativeElectionQuoteFees
import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativeComparisonPrices
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Coefficients.NativeFlightCoreRows

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation SliceCoordinates
open scoped AtlasParameterInstances NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance chartFormDualNorm {d : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (_root_.CriticalEmbedding.Convergence.Smoothing.ChartForm (CriticalEmbedding.E d) →L[ℝ] StrongDual ℝ S) :=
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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress Metric
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers SignedPencils.P04
open GaussianPrimary

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "αt" => (A * rt)
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit ε ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Fout" =>
  terminalInstalledMap
    (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => terminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
          width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
      (paidHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength

section FirstReachedDensity

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg}
  {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M} {r : ℝ}
  {laws : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Set (NativeMarkSource 96 k)}
  {book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r}
  {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
  (anchors : book.Anchors δ₁ δpos δsmall)
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ : ℝ)

local notation "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)
local notation "stateᶠ" => PhysicalIterationState (n := n) (M := M)

include hh rawSmooth in
/-- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_flight (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1 ≤ strength) (rangeχ : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x = 1})
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d h)) (hsf : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf h))
    (hds : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds h)) (hw : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (weight h))
    (L α₀ : ℝ) (hα : 0 < α₀) (smoothFout : ContMDiff IM 𝓘(ℝ, Target) ∞ Fout)
    (positive : ∀ Q : Vg, Q ≠ 0 → 0 < met Q Q)
    (isHaar : ∀ i l k, (laws i l k).IsAddHaarMeasure)
    (compact : ∀ i l k, IsCompact (bodies i l k)) (mass : ∀ i l k, 0 < laws i l k (bodies i l k))
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (par : PhysicalFeedbackParameters n 0) (loss : ℝ) (wide : par.η ≤ loss)
    (sampled : sampledFeedbackBand true par (blockExponent 0 - 2 * par.β - 2 * loss))
    (actualOrder : ℕ) (orderPaid : max 1
      (quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3 + 513) + 1 ≤ actualOrder)
    (bill guard Λ entry H maxμ : ℝ) (hg : 0 < guard)
    (entryOne : entry ≤ 1) (bufferAt : ∀ a w : ℝ, 0 < a → a ≤ entry → 0 < w → w ≤ 1 →
      2 * (w * a ^ (blockExponent 0 / 2048)) ≤ atlas.radius)
    (slopePos : 0 < αt) (slopeOne : αt ≤ 1) (slopeBought : αt ≤ maxμ)
    (grade : (blocks.block 0).grade = Checks.outputGrade (blockExponent 0))
    (exp : (blocks.block 0).ε = blockExponent 0 / 2048) :
    let J := quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
    let fee := quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g := g) (j₀ := j₀) (qFrame := qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol + quote.Kfast) (tol + quote.Kfast) quote.K
      r quote.η (1 + 32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q)
      (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
      (rawSmooth := rawSmooth) (core := core) (copies := copies) (atlas := atlas) (max 1 (J + 513)) bill H →
    ∀ (starts : «ι» → Model → Local) (request : ℕ → ℝ),
    installedQuarticAmplitude atlas blocks request guard hg ≤ entry →
    installedQuarticAmplitude atlas blocks request guard hg ≤ physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a ∈ rooms.centers, ∀ center : Model, let i := rooms.chart a
        OriginalPolarInitialNormalsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
          (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U) (fund := fund)
          (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
        (seed := seed) (hh := hh) (place := place) (doors := doors) (spray := spray) (q := q)
        (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
        (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧ ∀ centers : «ι» → Model,
    ∃ small : (terminalWidth : ℝ) ≤ 1, ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ request k) ∧ caps 0 = request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg = installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ state : stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth : ℝ) * αt) 0 state →
      state.amplitude ≤ installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude ≤ finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        actualOrder state →
      ∀ (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wave : «ι» → (ℕ ⊕ ℕ) → ℝ),
      let site := physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent 0 / 2 - par.β - loss)
      let own := fun xm : M => rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀ : ReachedGaussianPartition R, E₀.width = (fun x => (R x).radius / 2) ∧
        E₀.PhysicalBumps R (t / 128) ∧
        (∀ order x, (x = blockExponent 0 ∨ x = blockExponent 0 + 2 * par.β) →
          ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
        (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.«λ» quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ ≤ anchors.productMassFee ∧
            ∀ a, ((R xm).packet.density a : ℝ) ≤ anchors.productMassFee) ∧
          let hostPrice := max 1 (tol + quote.Kfast + quote.η)
          let joint := (J.factorial : ℝ) * quote.jointFee * (1 + ((J : ℝ) + 1) *
            max (r * max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2)) ^ J
          ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z joint) ∧
        FirstQuotedSharedTargetSpec R E₀ 0 J par state.amplitude scalar w fee := by
  intro J fee field regular starts request geoCap sourceCap normals run
  let hostPrice := max 1 (tol + quote.Kfast + quote.η)
  let host := max (max anchors.stemBudget (max hostPrice hostPrice)) 2
  let slow := max ((J.factorial : ℝ) * quote.pJ * (1 + ((J : ℝ) + 1) * host) ^ J)
    (max (‖met.symm.toContinuousLinearMap‖ * ((J.factorial : ℝ) * quote.K * (1 + ((J : ℝ) + 1) * hostPrice) ^ J)) 1)
  let joint := (J.factorial : ℝ) * quote.jointFee * (1 + ((J : ℝ) + 1) *
    max (r * max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2)) ^ J
  let count := ∑ i : «ι», Fintype.card (anchors.Label i true)
  let bound := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
  have ratePos := quote.numbers.2.2.2.2.2.2.2.2.1
  have purchase := anchors.first_weak_material_at_sampled_exponent
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (U := U)
    (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (fund := fund) (cap := cap) (τ := τ)
    (terminalWidth := terminalWidth) (blocks := blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass quote (blocks.block 0).grade
    32 bill guard Λ entry H maxμ (by norm_num) entryOne bufferAt field regular slopePos slopeBought rfl
  let slot := run.choose
  have slots := run.choose_spec.1
  have states := run.choose_spec.2
  refine ⟨slot, fun x => (slots x).1, ?_⟩
  intro centers
  let hSC := states centers
  have small := hSC.choose
  let caps := hSC.choose_spec.choose
  have hSCs := hSC.choose_spec.choose_spec
  have cp := hSCs.1
  have cz := hSCs.2.1
  have first := hSCs.2.2.1
  have reference := hSCs.2.2.2.1
  have points := hSCs.2.2.2.2
  refine ⟨small, caps, cp, cz, first, reference, ?_⟩
  intro state standard initial exit low high phase wave site t own
  have geo := initial.trans geoCap
  have pde := initial.trans sourceCap
  have tpos : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w : {s : ℝ // 0 < s} := ⟨t / 128, by positivity⟩
  have widthArms := (physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block 0).ε exp state.width_le_one (standard.feedback_margin exp)
  have actualWidth : (w : ℝ) ≤ state.width * state.amplitude ^ (blocks.block 0).ε := by
    obtain ⟨_, _, _, uSmall, _, sourceSmall, _⟩ :=
      native_flight_interpolation_window standard exp par (blockExponent 0 - 2 * par.β - 2 * loss) sampled.floor
    change Real.sqrt (state.amplitude ^ (blockExponent 0 - 2 * par.β - 2 * loss)) ≤ _ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1 + 32 : ℝ) * state.amplitude ^ (blockExponent 0 / 2 - par.β - loss) / 128 ≤ _
    have comp := sourceSmall.trans uSmall
    linarith only [comp, Real.rpow_nonneg state.positive.le (blockExponent 0 / 2 - par.β - loss)]
  have baseWidth : (1 + 32 : ℝ) * state.amplitude ^ (blockExponent 0 / 2 - par.β - par.η) / 128 ≤ (w : ℝ) := by
    have powers := Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent 0 / 2 - par.β - loss ≤ blockExponent 0 / 2 - par.β - par.η by linarith only [wide])
    change (1 + 32 : ℝ) * state.amplitude ^ (blockExponent 0 / 2 - par.β - par.η) / 128 ≤
      (1 + 32 : ℝ) * state.amplitude ^ (blockExponent 0 / 2 - par.β - loss) / 128
    linarith only [powers]
  have wOne : (w : ℝ) ≤ 1 := actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block 0).ε_pos.le)).trans state.width_le_one)
  have short : (w : ℝ) ≤ 2 * t := by change t / 128 ≤ 2 * t; linarith only [tpos]
  let nativeWidth : {s : ℝ // 0 < s} := ⟨Real.sqrt (state.amplitude ^ blockExponent 0),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm : M) :
      Nonempty (NativeFirstFlightRoomVoucher (site := site) (owner := own) (tensor := j₀)
        (metric := met) (law := laws) (body := bodies) (r := r) (h := qFrame)
        xm t J w count quote.«λ» quote.gaussianValue anchors.productMassFee joint bound γ slow scalar
        nativeWidth (quote.unit : ℝ)) := by
    let a := slot xm
    let i := own xm
    have member : a ∈ rooms.centers := (slots xm).1
    have hChartEq : (atlas.chart i) xm = (extChartAt IM (chart i)) xm :=
      congrArg (fun e : PartialEquiv M Model => e xm) (charts i)
    have target : centers i + (terminalWidth : ℝ) • y xm ∈ (extChartAt IM (chart i)).target := by
      rw [coord xm]
      change (atlas.chart i) xm ∈ (extChartAt IM (chart i)).target
      rw [hChartEq]
      exact (extChartAt IM (chart i)).map_source (hx xm)
    have back : (extChartAt IM (chart i)).symm (centers i + (terminalWidth : ℝ) • y xm) = xm := by
      rw [coord xm]
      change (extChartAt IM (chart i)).symm ((atlas.chart i) xm) = xm
      rw [hChartEq]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner : centers i + (terminalWidth : ℝ) • y xm ∈ roomBaseᶠ a := by rw [coord xm]; exact (slots xm).2
    have info := reached xm 0 state standard initial exit low
    have hPurch := purchase a member centers (starts i (centers i)) small state guard _ standard high low orderPaid
      exp geo (normals a member (centers i)) (y xm) inner xm (hx xm) target back
      info.2.1.2 info.2.2 par (blockExponent 0 - 2 * par.β - 2 * loss) sampled
      (by linarith only [par.beta_pos, par.eta_pos, wide])
    have ht0 := hPurch.choose
    let N := hPurch.choose_spec.choose
    have hNs := hPurch.choose_spec.choose_spec
    have stress := hNs.2.1
    have metN := hNs.2.2.1
    let P := hNs.2.2.2.2.2.choose
    have hPs := hNs.2.2.2.2.2.choose_spec
    have window0 := hPs.1
    have forcing := hPs.2.1
    let menu := hPs.2.2.2.choose
    let W := hPs.2.2.2.choose_spec.2.choose
    have hWs := hPs.2.2.2.choose_spec.2.choose_spec
    have observed0 := hWs.1
    have equals := hWs.2.1
    have signed := hWs.2.2.1
    have rawJet := hWs.2.2.2.1
    have damping := hWs.2.2.2.2.1
    have jointPrice := hWs.2.2.2.2.2.1
    have plan := hWs.2.2.2.2.2.2
    have size : (1 + 32 : ℝ) * Real.sqrt (state.amplitude ^ (blockExponent 0 - 2 * par.β - 2 * loss)) = t := by
      rw [gaussian_flight_wavelength state.positive]
    have ht : 0 < t := size ▸ ht0
    have window : P.window = Metric.ball (y xm) t := size ▸ window0
    have observed : Metric.closedBall (y xm) (2 * t) ⊆ atlas.observationSet centers terminalWidth i ∩ N.domain :=
      size ▸ observed0
    have chartBack : (site.chart i).symm (y xm) = xm := by
      change (atlas.chart i).symm (centers i + (terminalWidth : ℝ) • y xm) = xm
      exact (congrArg (fun e : PartialEquiv M Model => e.symm (centers i + (terminalWidth : ℝ) • y xm)) (charts i)).trans back
    have physicalBall : Metric.closedBall (y xm) (t / 2) ⊆ CenteredGaussianMenu.sourceInterior site i :=
      observed_flight_ball_source site chart charts cover i ht observed
    let room := OriginalSpatialSiteRoom.ofFirstBall (site := site) (i := i) N P chartBack stress metN
      menu.radius forcing (fun j => isHaar i _ _) (fun j => compact i _ _) t ht window physicalBall
      (fun z hz => signed z (by rwa [equals]))
    have active : room.active ⊆ W.domain := by rw [equals]; exact room.subset
    have obs : room.active ⊆ site.obs i := by
      intro z hz
      have outer : z ∈ Metric.closedBall (y xm) (2 * t) :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht] : t / 4 ≤ 2 * t))) hz
      exact (observed outer).1
    let m := Fintype.card ↥menu.active
    let f : Fin m ≃ Fin P.count := menu.slots anchors (hx xm) _ _ _
    have eqn : m = P.count := flight_slot_card menu.index
    refine ⟨⟨room, rfl, ?_, rfl, obs, m, f, eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h => W.cost z (active h), fun z h => W.margin z (active h),
      rawJet w (by rw [size]; exact short) room.active active,
      (congrArg (fun rad => P.PolynomialGaussianBounds rad quote.«λ» quote.gaussianValue) menu.radius).mp damping,
      fun Z sub => jointPrice w (by rw [size]; exact short) wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave grade⟩⟩
    change Metric.closedBall (y xm) (2 * (t / 4)) ⊆ _
    rwa [show 2 * (t / 4) = t / 2 by ring]
  let row (xm : M) := Classical.choice (individual xm)
  let R := fun xm : M => (row xm).room
  have hPart := exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun xm => by rw [(row xm).radius_eq]; change t / 4 = 32 * (t / 128); ring)
  let E₀ := hPart.choose
  have kept := hPart.choose_spec.1
  have bumps := hPart.choose_spec.2
  refine ⟨R, E₀, kept, bumps, ?_, w.property, ?_⟩
  · intro order x band i a
    have ex : blockExponent 0 ≤ x := by
      rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have radius (j : ↥E₀.labels) : 8 * state.amplitude ^ (x / 2 - par.β) ≤ (R j.val).radius := by
      rw [(row j.val).radius_eq]
      exact quoted_flight_radius (β := par.β) state.positive state.small.le ex (par.eta_pos.le.trans wide)
    exact (E₀.admitsBand_of_flight_radius R order par ((blockExponent_pos 0).le.trans ex)
      state.positive state.small.le kept (fun j => (row j.val).collar) radius).2 i a
  · intro v
    refine ⟨fun xm => ⟨(row xm).cut, (row xm).damping, (row xm).massBounds, (row xm).jointPaid⟩, ?_⟩
    have source := (exists_physicalMixedSite_demand_forcingJet_bound (κ := ℕ ⊕ ℕ)
      atlas (Checks.outputGrade (blockExponent 0)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block 0) grade g Fout smoothFout αt slopePos slopeOne
      0 par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth

    exact NativeFirstFlightRoomVoucher.shared_targets (stage := 0) row E₀ par 32
      (by norm_num) bumps wOne small state.amplitude state.positive baseWidth
      ratePos anchors.productMassFee_one quote.margin_pos
      ((le_max_right _ _).trans (le_max_right _ _)) source pde

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
