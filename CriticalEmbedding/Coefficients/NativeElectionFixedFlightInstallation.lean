import CriticalEmbedding.Coefficients.NativeElectionInitialDensity
import CriticalEmbedding.Coefficients.NativeElectionDensityWindows

/-! Modular slice `NativeElectionFixedFlightInstallation` extracted from `NativeSmoothedShapeElection.lean`. -/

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
/-- A single labelled Gaussian family supplies all correction stages on the
funded metric history. Each state uses its own finite partition for both bands. -/
def OriginalTwoBandDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ parAt:(∀stage,PhysicalFeedbackParameters n stage),
      let par:=parAt 0
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalTwoBandDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,?_⟩
  intro parAt par entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=entries par
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices numeric.2.2.2.1 windows


include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_two_band_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalTwoBandDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices


/-- The shared physical Gaussian table with the full observation grade,
the preselected Taylor cutoff and the uniform exponent for both bands. -/
def OriginalFixedFlightDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade),
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ parAt:∀stage,PhysicalFeedbackParameters n stage,
      let par:=parAt 0
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>0,taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧
          quote.initialPositivePrimaryFee geometry par p N*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧
          Real.sqrt (h^x)≤w) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindowsWithOrders (keepInitial:=true) (grades:=@PaidMaterialGrades.fixedFlight n n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt (fun k=>blockExponent k/640-(parAt k).β) μpos μone initial hp room positive
                L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalFixedFlightDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt par K eps hK heps
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.initialPositivePrimaryFee geometry par p N
  obtain ⟨taylor,hTaylor,taylorOne,ratios,first⟩:=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one)
  refine ⟨taylor,hTaylor,taylorOne,?_,?_⟩
  · intro h hh used x band w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0≤(Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:ℝ)
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1≤calibrated:=le_max_left _ _
    have size:(Real.sqrt (h^x)/w)^(p+1)≤1:=calc
      _≤max K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _≤min eps 1*h^(9/8:ℝ):=spent
      _≤1:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w≤1:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows_with_orders (keepInitial:=true) (grades:=@PaidMaterialGrades.fixedFlight n n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _)) windows

include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_fixed_flight_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalFixedFlightDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices





/-- The initial angular cap is fixed by the quoted density table and Gaussian derivative
prices before choosing the held strength, correction request or installed map. -/
noncomputable def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) : ℝ :=
  let buy:=anchors.fixed_moment_jet_costs cash degree observer
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let hp:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  min (originalChargedMeshCap atlas geometry 0)
    (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0) (degree 0) count
    r quote.«λ» quote.gaussianValue anchors.productMassFee (buy.choose_spec.2.2.choose 0) buy.choose hp
    (δpos.le.trans δsmall) (quote.solvedSourceFees geometry) tolerance ht gap).choose

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_pos
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) :
    0<quote.initialMomentCap geometry par degree observer cash tolerance ht gap := by
  let pay:=anchors.fixed_moment_jet_costs cash degree observer
  let hp:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  refine lt_min (originalChargedMeshCap_spec atlas geometry 0).1 ?_
  exact (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0)
    (degree 0) (∑i:«ι»,Fintype.card (anchors.Label i true)) r quote.«λ» quote.gaussianValue anchors.productMassFee
    (pay.choose_spec.2.2.choose 0) pay.choose hp (δpos.le.trans δsmall) (quote.solvedSourceFees geometry)
    tolerance ht gap).choose_spec.1

/-- The very same first amplitude delivered by the initial angular purchase also
fits the atlas comparison collar and the inner half of the bought phase ball. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_mesh
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) :
    let cmp:=original_charged_chart_displacement atlas geometry
    let δ:=cmp.choose
    let A:=cmp.choose_spec.2.choose
    ∀h:ℝ,0<h→h≤quote.initialMomentCap geometry par degree observer cash tolerance ht gap→
      let b:=Real.sqrt (h^blockExponent 0)
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro cmp δ A h hp admitted
  exact (originalChargedMeshCap_spec atlas geometry 0).2.2.2 h hp (admitted.trans (min_le_left _ _))

/-- On the original correction history the initial angular cap pays the two physical
components at stage zero. Every successor uses its own upper bound before choosing
the material centers. Corrected angular packets may then vary independently by site. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_primary_stages
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((@PaidMaterialGrades.fixedFlight n n).grade 0 (blocks.block 1).grade))
    (cash:anchors.PrepaidGaussianBounds 3)
    (laws_eq:laws=fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (bodies_eq:bodies=fun _ _ k=>nativeSamplingUnitBall k)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (chartId:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀k,PhysicalFeedbackParameters n k) (degree slots:ℕ→ℕ)
    (gap:∀k,(9/8:ℝ)<((degree k+1:ℕ):ℝ)*(parAt k).β) (tolerance:ℕ→ℝ) (tolPos:∀k,0<tolerance k) :
  let observer:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let entry:=quote.initialMomentCap geometry (parAt 0) degree observer cash (tolerance 0) (tolPos 0) (gap 0)
  ∀request:ℕ→ℝ,∀guard:ℝ,∀ hg:0<guard,installedQuarticAmplitude atlas blocks request guard hg≤entry →
    quote.SpatialPrimaryStages (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
      (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (fun k v=>r*v^(parAt k).β) smoothFout geometry request guard hg slopePos slopeOne parAt tolerance →
    let grades:=@PaidMaterialGrades.fixedFlight n n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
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
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (fun _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ k=>nativeSamplingUnitBall k) (r*state.amplitude^(parAt stage).β) xm,
      ∃ E₀:ReachedGaussianPartition (law:=laws) (body:=bodies) R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^(parAt stage).β) quote.«λ» quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          let step:{v:ℝ//0<v}:=⟨d*state.amplitude^par.β,
            mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
              (Real.rpow_pos_of_pos state.positive _)⟩
          let prim:=fun i=>E₀.chargedGridPrimary R order p scalar par band i d step
          ∀ packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
              NativeFixedMomentPacket (R i.val).packet.arity (degree stage) (slots stage),
            let atoms:=fun i l=>E₀.fixedSiteMomentAtoms R order (degree stage) (slots stage) i (packets i l)
            ∀o:«ι»,let ob:=site.chart o
              let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
              ∀z∈site.obs o,∀k≤N,∀u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  subst laws
  subst bodies
  intro observer pAt count entry
  have positive:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let source:=anchors.fixed_moment_jet_costs cash degree observer
  let coord:=source.choose
  let cost:=source.choose_spec.2.2.choose
  have coordOne:=source.choose_spec.1
  have coords:=source.choose_spec.2.1
  have gaussian:=source.choose_spec.2.2.choose_spec
  let reserve:=fun (k:ℕ) (fees:ℕ→ℝ×ℝ)=>
    physicalMomentPairFee atlas geometry (pAt k) (observer k) (degree k) count (parAt k) quote.«λ»
      quote.gaussianValue anchors.productMassFee (cost k) coord positive fees
  have buy(k:ℕ)(fees:ℕ→ℝ×ℝ):=exists_fixed_moment_pair_entry atlas geometry (parAt k) (pAt k) (observer k)
    (degree k) count r quote.«λ» quote.gaussianValue anchors.productMassFee (cost k) coord positive
    (δpos.le.trans δsmall) fees (tolerance k) (tolPos k) (gap k)
  have payFirst:=(buy 0 (quote.solvedSourceFees geometry)).choose_spec.2.2
  intro request guard hg admittedFirst original grades lossAt orders
  obtain ⟨slow,jointCost,same,select⟩:=original
  let costs:=fun k=>quote.stageSourceFees geometry k (orders k) (slow k) (jointCost k)
  choose cap capPos capOne pay using fun k=>buy k (costs k)
  refine ⟨slow,jointCost,same,?_⟩
  intro ceiling hceil
  obtain ⟨slot,belongs,points⟩:=select (fun k=>min (cap k) (ceiling k)) (fun k=>lt_min (capPos k) (hceil k))
  refine ⟨slot,belongs,?_⟩
  intro centers
  obtain ⟨small,caps,hcaps,capsZero,unchanged,below,table,run⟩:=points centers
  refine ⟨small,caps,hcaps,capsZero,unchanged,fun k hk=>(below k hk).trans (min_le_right _ _),table,?_⟩
  intro stage state standard init exit low phase wave par J fee site t own
  obtain ⟨R,E₀,widths,bumps,admits,layout,hw,roomsAt,targets⟩:=run stage state standard init exit low phase wave
  refine ⟨R,E₀,widths,bumps,admits,fun xm=>⟨(layout xm).1,(layout xm).2.1⟩,hw,roomsAt,?_⟩
  intro order target G
  obtain ⟨jets,floors,bands⟩:=targets order
  refine ⟨jets,floors,?_⟩
  intro depth p N x band d step prim packets
  let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
  have shape:p≤J:=by
    change depth-520≤(blocks.block (stage+1)).grade+(depth-520)+3+2*(depth+1)+3
    omega
  have widthValue:(w:ℝ)=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128=_
    rw [show blockExponent stage/2-par.β-(blockExponent stage/640-par.β)=blockExponent stage/2-blockExponent stage/640 by ring]
  have wOne:(w:ℝ)≤1:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0≤blockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have paid:(r*state.amplitude^par.β)^(degree stage+1)*reserve stage fee≤tolerance stage*state.amplitude^(9/8:ℝ) ∧ d≤(w:ℝ):=by
    rw [widthValue]
    by_cases zero:stage=0
    · subst stage
      have firstFees:costs 0=quote.solvedSourceFees geometry:=same.1
      have current:=payFirst state.amplitude state.positive (init.trans (admittedFirst.trans (min_le_right _ _)))
      exact ⟨by simpa only [reserve,show fee=quote.solvedSourceFees geometry from firstFees] using current.1,current.2 x band⟩
    · have last:state.amplitude≤cap stage:=exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      have current:=pay stage state.amplitude state.positive last
      exact ⟨current.1,current.2 x band⟩
  have rulePrice(i:↥E₀.labels)(m:ℕ)(hm:m≤N):(R i.val).packet.FrozenMomentResponses (degree stage) m (cost stage) coord:=by
    have coordinate:=coords (R i.val).packet.count (layout i.val).1 (R i.val).packet.arity (layout i.val).2.1
    exact ((layout i.val).2.2 (degree stage) m (cost stage) coord ((gaussian stage).2 m hm) coordOne
      coordinate.1 coordinate.2 (fun _ _ hz=>hz)).1
  have fine:(step:ℝ)≤d:=by
    change d*state.amplitude^par.β≤d
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one state.positive.le state.small.le par.beta_pos.le)
  exact E₀.fixed_site_moment_primary_return R order p N J (degree stage) (slots stage) count shape scalar par band state.positive
    quote.«λ» quote.gaussianValue anchors.productMassFee (cost stage) coord positive
    (mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg state.positive.le _)) (fun i=>(layout i.val).1)
    (fun i=>(roomsAt i.val).1) (fun i=>(roomsAt i.val).2.1) (fun i=>(roomsAt i.val).2.2.1.1)
    (fun i=>(roomsAt i.val).2.2.1.2) rulePrice w bumps small step paid.2 wOne fine (admits order x band) fee
    (fun i a k hk=>(jets k (hk.trans shape) i).2 a)
    (fun i a z=>by
      rw [E₀.actualStrength_eq R order p scalar i a d z]
      exact floors p shape x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a z)
    (observed_inside_physical_source site chart chartId cover) _ _ _ paid.1 (bands x band).2 packets

/-- A fixed corrected moment layout is chosen for each *actual* stage exponent,
before the Gaussian history is requested.  The count includes the spatial lattice
as well as the angular primaries in each occupied sheet. -/
def OriginalTerminalTemplates.Anchors.SpatialMomentStageHistory
    (geometry:MixedPriceGeometry atlas) (order:ℕ→ℕ)
    (use:(∀k,PhysicalFeedbackParameters n k)→(ℕ→ℝ)→Prop)
    (atLayout:Option ((ℕ→ℕ)→(∀k,PhysicalFeedbackParameters n k)→Prop):=none) : Prop :=
  ∀ {Idx Norm:Type} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup Norm] [NormedSpace ℝ Norm]
    (βbasis:Module.Basis Idx ℝ (StrongDual ℝ Model)) (basis:Module.Basis Idx ℝ Norm)
    (rates:ℕ→Fin 3→MixedInverseRates) (raw:ℕ→NativeGridSeedCosts) (required:ℕ→ℝ),
    let par:=fun k=>pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ βbasis basis atlas geometry k (order k) (rates k)
      (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) 1 1 1 1 1 1)
    let sheets:=∑i:«ι»,Fintype.card (anchors.Label i true)
    let multiplicity:=physicalMaterialOverlap (n:=n) M «ι»*sheets
    ∃ degree slots:ℕ→ℕ,∃ amplitude rejection:ℕ→ℝ,
      (∀k,0<degree k ∧ required k<((degree k+1:ℕ):ℝ)*(par k).β ∧
        0<slots k ∧ 0<amplitude k ∧ 0<rejection k ∧
        (∀m≤sheets,∀arity:Fin m→ℕ,(∀j,arity j≤anchors.momentArityBound) →
          NativeMomentStrataAt arity (degree k) (slots k) (rejection k) ∧
            Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt (slots k)≤amplitude k) ∧
        (∀cost≥0,∀ tolerance>0,∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
          cost*(r*h^(par k).β)^(degree k+1)≤tolerance*h^(9/8:ℝ)) ∧
        ∀ mass intensity shape frequency:ℝ≥0,
          pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ βbasis basis atlas geometry k (order k) (rates k)
            (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) multiplicity (slots k)
              mass intensity shape frequency)=par k) ∧
      match atLayout with
      | none=>use par (fun k=>(par k).β)
      | some spend=>use par (fun k=>(par k).β) ∧ spend degree par

private theorem OriginalTerminalTemplates.Anchors.spatial_moment_stage_history
    (geometry:MixedPriceGeometry atlas) (order:ℕ→ℕ)
    (use:(∀k,PhysicalFeedbackParameters n k)→(ℕ→ℝ)→Prop)
    (buy:∀ par:∀k,PhysicalFeedbackParameters n k,∀ σ:ℕ→ℝ,(∀k,0≤σ k)→use par σ) :
    ∀spend:(ℕ→ℕ)→(∀k,PhysicalFeedbackParameters n k)→Prop,
      (∀deg par,(∀k,(9/8:ℝ)<((deg k+1:ℕ):ℝ)*(par k).β)→spend deg par) →
      anchors.SpatialMomentStageHistory geometry order use (some spend) := by
  classical
  intro spend extra Idx Norm fidx didx nrm space βbasis basis rates raw required par sheets multiplicity
  have degreeAt(k:ℕ):=original_spatial_moment_degree_before_count (Key₁:=ℕ⊕ℕ) (codim₁:=qFrame)
    j₀ βbasis basis atlas geometry k (order k) (rates k) (raw k) (max (required k) 2)
  choose degree positive enough agrees using degreeAt
  choose slots slotPos amplitude ampPos rejection rejectPos law using
    fun k:ℕ=>anchors.initial_fixed_moment_packets (degree k)
  have gap(k:ℕ):(9/8:ℝ)<((degree k+1:ℕ):ℝ)*(par k).β:=
    (show (9/8:ℝ)<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)
  refine ⟨degree,slots,amplitude,rejection,?_,buy par _ (fun k=>(par k).beta_pos.le),extra degree par gap⟩
  intro k
  exact ⟨positive k,(le_max_left _ _).trans_lt (enough k),slotPos k,ampPos k,rejectPos k,law k,
    fun cost hcost tolerance ht=>angular_moment_entry (degree k) (δpos.le.trans δsmall) hcost ht
      ((show (9/8:ℝ)<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)),
    fun mass intensity shape frequency=>
      agrees k multiplicity (slots k) mass intensity shape frequency⟩

/-- The first positive spatial return retains the same sampled room, amplitude and angular layout throughout the installed history. -/
def OriginalFixedAngularSpatialInstallation {tol:ℝ} (samplingRadius:ℝ) (allowCap:Bool:=false) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ degree:ℕ,∃ slots:ℕ,0<slots ∧ ∃ amplitudeBound>0,
      let layouts:=∀ k:ℕ,k≤∑i:«ι»,Fintype.card (bank.Label i true) →
        ∀ arity:Fin k→ℕ,(∀ j,arity j≤bank.momentArityBound) →
          NativeMomentStrata arity degree slots ∧ Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitudeBound
      (if allowCap then layouts ∧ ∃ rejection>0,∀ k≤∑i:«ι»,Fintype.card (bank.Label i true),
         ∀ arity:Fin k→ℕ,(∀ j,arity j≤bank.momentArityBound) →
           NativeMomentStrataAt arity degree slots rejection else layouts) ∧
      let purchase:=fun (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle tolerance:ℕ→ℝ) (K upperBound:ℝ)=>
         let par:=parAt 0
         ∃ taylorEntry>0,(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
           (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
             let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
             K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧
             quote.spatialSourcePrice geometry par p N quote.initialJointFee sheetFees*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧
             Real.sqrt (h^x)≤w) ∧
         let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
         ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
           (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
           (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
             (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
             quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
         ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
         ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
           let initial:=weightInitialAllowance request mc
           let hp:=weightInitialAllowance_pos req mcPos
           let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
           let h₀ := installedQuarticAmplitude atlas chosen initial room positive
           (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
             ∀ budget:ℕ→ℝ,budget 0=initial 0 →
               installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
               ∀ amplitude:ℝ,0<amplitude→amplitude≤ installedQuarticAmplitude atlas chosen budget room positive →
                 amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                 128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
             ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
             ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
             ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
               (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
               (1+32) Λ geometricEntry H maxμ ∧
             ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
             ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
             ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
               ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
               ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
               quote.SpatialPrimaryWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                 (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                 (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                 (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                 geometry parAt (fun k h=>samplingRadius*h^(σangle k)) tolerance μpos μone initial hp room positive
                   L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      let use:=fun (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) =>
       ∀ tolerance:ℕ→ℝ,(∀stage,0<tolerance stage) → ∀K:ℝ,0≤K→
       let accept:=purchase parAt σangle tolerance K
       if allowCap then ∀ upperBound>0,accept upperBound else accept 1
      let scheduled:=fun (deg:ℕ→ℕ) (parAt:∀k,PhysicalFeedbackParameters n k)=>
        ∀tolerance:ℕ→ℝ,∀tpos:∀k,0<tolerance k,∀K:ℝ,0≤K→∀funded:bank.PrepaidGaussianBounds 3,
          ∀gap:(9/8:ℝ)<((deg 0+1:ℕ):ℝ)*(parAt 0).β,
          let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
          let first:=quote.initialMomentCap geometry (parAt 0) deg observer funded (tolerance 0) (tpos 0) gap
          purchase parAt (fun k=>(parAt k).β) tolerance K first
      let general:=∀parAt:∀stage,PhysicalFeedbackParameters n stage,∀σangle:ℕ→ℝ,
        (∀stage,0≤σangle stage)→use parAt σangle
      if allowCap then general ∧ bank.SpatialMomentStageHistory geometry
        (fun k=>(chosen.block (k+1)).grade) use (some scheduled) else general

include hh rawSmooth in
theorem OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation
    {tol:ℝ} (sample:OriginalFixedMomentSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false)
    : OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro degree
  obtain ⟨slots,slotsPos,densityBound,hbound,layouts⟩:=bank.initial_fixed_moment_layouts degree
  refine ⟨slots,slotsPos,densityBound,hbound,?_⟩
  change _ ∧ _
  constructor
  · cases allowCap
    · exact layouts
    · obtain ⟨rejection,positive,all⟩:=finite_native_moment_rejection _ _ degree slots
        (fun k hk arity ha=>(layouts k hk arity ha).1)
      exact ⟨layouts,rejection,positive,all⟩
  intro purchase use scheduled general
  suffices spent:general by
    cases allowCap
    · exact spent
    · refine ⟨spent,bank.spatial_moment_stage_history geometry (fun k=>(chosen.block (k+1)).grade) use spent scheduled ?_⟩
      intro deg params _ tolerances tpos K hK funded gap observer first
      exact spent params (fun k=>(params k).β) (fun k=>(params k).beta_pos.le) tolerances tpos K hK first
        (quote.initialMomentCap_pos geometry (params 0) deg observer funded (tolerances 0) (tpos 0) gap)
  intro parAt σangle nonnegative tolerance positiveTolerance K hK accept
  suffices paid:∀ upperBound>0,accept upperBound by
    cases allowCap
    · exact paid 1 zero_lt_one
    · exact paid
  intro upperBound upperPos par
  let eps:=tolerance 0
  have heps:0<eps:=positiveTolerance 0
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
  obtain ⟨taylor,hTaylor,capBound,ratios,first⟩:=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one) upperBound upperPos
  have taylorOne:taylor≤1:=capBound.trans (min_le_left _ _)
  have limit:if allowCap then taylor≤min 1 upperBound else taylor≤1:=by
    cases allowCap
    · exact taylorOne
    · exact capBound
  have actual (h:ℝ) (hh:0<h) (used:h≤taylor) (x:ℝ)
      (band:x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) :
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      K*(Real.sqrt (h^x)/w)^(p+1)≤eps*h^(9/8:ℝ) ∧
      calibrated*(Real.sqrt (h^x)/w)^(p+1)≤eps*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w := by
    intro w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0≤(Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:ℝ)
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1≤calibrated:=quote.one_le_spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
    have size:(Real.sqrt (h^x)/w)^(p+1)≤1:=calc
      _≤max K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _≤min eps 1*h^(9/8:ℝ):=spent
      _≤1:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w≤1:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio⟩
  refine ⟨taylor,hTaylor,limit,actual,?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.fixed_spatial_primary_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt σangle nonnegative tolerance positiveTolerance
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _))
    (fun h hh bound x band=>(actual h hh (bound.trans (numeric.2.2.2.1.trans (min_le_right _ _))) x band).2) windows

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_angular_spatial_primary
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) (allowCap:Bool:=false) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_fixed_moment_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation (allowCap:=allowCap) (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
