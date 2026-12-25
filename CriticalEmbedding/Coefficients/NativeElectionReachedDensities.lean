import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuarticStages
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeElectionContinuousStages

/-! Modular slice `NativeElectionReachedDensities` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open CriticalEmbedding.Endpoint.InvoicePrimitives SliceCoordinates

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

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
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
local notation "Site" => RetainedSite n («D».beforePulse + 1)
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
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow
    (terminalFourierChartData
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
      ((atlas.chart i).symm : Model → M))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) ((atlas.chart i).symm : Model → M))
    (fun y => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors ((atlas.chart i).symm y)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase k) j ∘ ((atlas.chart i).symm : Model → M))
    (fun j => paidHistoryStrength «D» χ strength (fun x =>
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
        pulseWidth x).val) j ∘ ((atlas.chart i).symm : Model → M))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1) ∘ ((atlas.chart i).symm : Model → M))
    (withRegisteredNativeInvoice (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw ε ψ
      ((atlas.chart i).symm : Model → M) win fund rad))
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names


attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet

section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)

/- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/

include hh rawSmooth in
/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_at_angular_radius
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) (keepInitial:Bool:=false) (keepLayout:Bool:=true) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial keepLayout := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroCost:costs 0=quote.solvedSourceFees geometry:=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  have first : jointCost 0=quote.initialJointFee:=jointZero
  have firstSlow : slow 0=quote.initialSlowFee:=slowZero
  refine ⟨slow,jointCost,?_,?_⟩
  · cases keepInitial
    · exact zeroCost
    · exact ⟨zeroCost,first,firstSlow⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroCost]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        (∀j,R.packet.arity j≤anchors.momentArityBound) ∧
        OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) R := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawJet,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active⊆W.domain:=by rw [equals]; exact room.subset
    have obs:room.active⊆site.obs i:=by
      intro z hz
      have outer:z∈Metric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine ⟨room,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.«λ» quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave,
      menu.arity_le anchors (hx xm) _ _ _,responses⟩
    change Metric.closedBall (y xm) (2*(t/4))⊆_
    rwa [show 2*(t/4)=t/2 by ring]
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have arities (x:M):=(items x).2.2.2.2.2.2.2.2.1
  have responses (x:M):=(items x).2.2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,?_,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · cases keepLayout
    · exact counts
    · exact fun xm=>⟨counts xm,arities xm,responses xm⟩
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.«λ» quote.gaussianValue anchors.productMassFee (jointCost stage)
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

/-- At every installed stage, select the radial room before its partition and
Gaussian family, and spend the radial first-entry receipt on both physical bands. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesSelectingWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroEntry : physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)=
      quote.initialRadialDensityEntry geometry (parAt 0):=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  refine ⟨slow,jointCost,⟨jointZero,slowZero⟩,?_⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroEntry]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRows)
          (PurchasedNormalRowBounds R.normal met J R.packet.window t (rowCost stage) (inverseCost stage)) := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawPrices,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawPrices jointPrice
    have rawJet := radial_estimate_of_rows rawPrices
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    obtain ⟨room,labels,center,sameN,radius,active,cut,same,win,layout,rawEq,meanAt,fieldsAt⟩:=
      OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference (site:=site) (idx:=i) (keepWindow:=keepRows)
        N P chartBack stress metN menu.radius forcing (isHaar i) (compact i) t ht window physicalBall
        (fun z hz=>signed z (by rwa [equals]))
    have sub:room.active⊆P.window:=win ▸ room.subset
    have oldActive:room.active⊆W.domain:=by rw [equals]; exact sub
    have obs:room.active⊆site.obs i:=by
      intro z hz
      rw [active] at hz
      exact (observed ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz)).1
    have collar:Metric.closedBall room.center (2*room.radius)⊆CenteredGaussianMenu.sourceInterior site i:=by
      rwa [center,radius,show 2*(t/4)=t/2 by ring]
    let f:=menu.slots anchors (hx xm) _ _ _
    have raw:=rawEq _ f
    have card:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at card
    have sameRadius:room.packet.samplingRadius=P.samplingRadius:=room.sample_eq.trans menu.radius.symm
    have cap:P.samplingRadius≤r:=menu.radius.le.trans menu.scale_le
    have originalMass:=menu.product_mass_bounds anchors (hx xm) _ _ _ (fun j=>isHaar i _ _) (fun j=>compact i _ _)
    have massEq:=P.radial_product_masses (fun j=>isHaar i _ _) (fun j=>compact i _ _) room.packet labels layout
    refine ⟨room,radius,collar,cut,obs,_,f.trans labels,card.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      rw [raw (sub hz)]
      exact W.cost z (oldActive hz)
    · intro z hz a u hu
      rw [raw (sub hz)]
      exact W.margin z (oldActive hz) a u hu
    · have old:=rawJet w short room.active oldActive
      refine ⟨old.1,?_⟩
      intro k hk z hz
      rw [((raw.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
      exact old.2 k hk z hz
    · simpa only [menu.radius] using same.polynomial_bounds win P.radius_pos cap ratePos.le damping
    · intro Z fit
      have oldZ:Z⊆P.window:=win ▸ fit
      exact same.joint_price sameRadius J w wOne Z oldZ r quote.«λ» quote.gaussianValue (jointCost stage)
        _ cap damping (jointPrice w short wOne Z (by rwa [equals]))
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.1
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.2
    · refine ⟨massEq.1.le.trans originalMass.1,?_⟩
      intro j
      obtain ⟨a,rfl⟩:=labels.surjective j
      exact (massEq.2 a).le.trans (originalMass.2 a)
    · exact meanAt _ f _ _ _ _ true (plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave)
    · refine radial_estimate_keep_rows keepRows ?_ ?_
      · have convexWindow:Convex ℝ P.window:=by rw [window]; exact convex_ball _ _
        have registered : MaterialEstimateWithRows keepRows _
            (menu.RegisteredRawWindow anchors (hx xm) _ _ _ ∧ Convex ℝ P.window) :=
          radial_estimate_keep_rows keepRows receipt
            (fun kept=>⟨(radial_rows_at_purchase rawPrices kept).2,convexWindow⟩)
        refine ⟨y xm,N,P,hx xm,_,_,_,menu,registered,labels,center,sameN,same,win,layout,?_,fieldsAt⟩
        intro degree m₀ price coord pos paid coordOne cf cb insideBody
        exact same.frozen_angular_jets win sameRadius _ cap pos
          ((responses degree m₀ price coord paid coordOne cf cb insideBody).2)
          (radial_gaussian_joint_price_before_rooms n (degree+1+m₀) r price).choose_spec.2
      · intro kept
        rw [sameN,win,←equals]
        exact (radial_rows_at_purchase rawPrices kept).1
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have traces (x:M):=(items x).2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,counts,traces,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee
      (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  exact quote.all_reached_radial_densities_with_row_prices (keepRows:=false) (rowCost:=fun _=>0) (inverseCost:=fun _=>0)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    (grades:=grades) (interpolation:=interpolation) (angularAt:=angularAt) (tol:=tol) (physical:=physical)
    (γ:=γ) (scalar:=scalar) (charts:=charts) (compact:=compact) (isHaar:=isHaar) (smoothFout:=smoothFout)
    (geometry:=geometry) (cover:=cover) (L:=L) (α₀:=α₀) (guard:=guard) (hg:=hg) (request:=request)
    (starts:=starts) (slopePos:=slopePos) (slopeOne:=slopeOne) (parAt:=parAt) (lossAt:=lossAt)
    (wide:=wide) (sampled:=sampled) (comparison:=comparison) (velocity:=velocity) (ordinary:=ordinary)
    (run:=run)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_with_orders
    (grades:PaidMaterialGrades n) (interpolation:Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) (keepInitial:Bool:=false) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (if keepInitial then costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee
      else costs 0=quote.solvedSourceFees geometry) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤ installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition (law:=laws) (body:=bodies) R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.«λ» quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=fun _ _=>r) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run keepInitial false

/-- Use the original early angular moment layout on the packet first selected at
`r*h^σ`. The count and arities of every reached room satisfy that same layout. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_stages_on_sampled_angles
    (grades:PaidMaterialGrades n) (interpolation:Bool) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (requestPos:∀k,0<request k) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let angularAt:=fun stage (h:ℝ)=>r*h^(σangle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  have radiusPos:0<r:=lt_of_lt_of_le δpos δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request requestPos guard hg).2.1
  have allowed (stage:ℕ) (h:ℝ) (hp:0<h) (capH:h≤ installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt stage h∈Ioc 0 r:=by
    change 0<r*h^(σangle stage) ∧ r*h^(σangle stage)≤r
    exact ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (capH.trans amplitudeOne.le) (nonnegative stage))⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      quote smoothFout request guard hg starts L α₀ (fun _=>32) run angularAt allowed
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover L α₀ guard hg
    request starts slopePos slopeOne parAt lossAt wide sampled comparison velocity ordinary selected true true entry

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_density_stages
    (grades:PaidMaterialGrades n) (interpolation:Bool) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage) (degree:ℕ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (requestPos:∀k,0<request k) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let angularAt:=fun stage (h:ℝ)=>r*h^(σangle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slots:ℕ,0<slots ∧ ∃ amplitude>0,
      (∀ k:ℕ,k≤∑ i:«ι»,Fintype.card (anchors.Label i true) →
        ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
          NativeMomentStrata arity degree slots ∧
          Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude) ∧
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  obtain ⟨slots,slotsPos,amplitude,positive,layouts⟩:=anchors.initial_fixed_moment_layouts degree
  refine ⟨slots,slotsPos,amplitude,positive,layouts,?_⟩
  exact quote.density_stages_on_sampled_angles (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) σangle nonnegative
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request requestPos starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run entry

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤ installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition (law:=laws) (body:=bodies) R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.«λ» quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro orders initialEntry
  obtain ⟨slow,jointCost,zeroCost,pick⟩:=quote.all_reached_densities_with_orders (keepInitial:=false)
    (grades:=PaidMaterialGrades.blockGrades n) (interpolation:=false)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover
    L α₀ guard hg request starts slopePos slopeOne parAt (fun k=>(parAt k).η) (fun _=>le_rfl)
    (fun k=>by change (parAt k).η≤2*(parAt k).η; linarith only [(parAt k).eta_pos])
    comparison velocity ordinary run initialEntry
  obtain ⟨slot,slots,states⟩:=pick (fun _=>1) (fun _=>zero_lt_one)
  refine ⟨slow,jointCost,zeroCost,slot,slots,?_⟩
  intro centers
  obtain ⟨small,caps,paid,same,first,_,table,reached⟩:=states centers
  refine ⟨small,caps,paid,same,first,table,?_⟩
  intro stage state standard initial exit low phase wave par J fee site t own
  obtain ⟨R,E₀,width,bumps,bandAdmitted,_,rest⟩:=reached stage state standard initial exit low phase wave
  exact ⟨R,E₀,width,bumps,bandAdmitted,rest⟩

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
