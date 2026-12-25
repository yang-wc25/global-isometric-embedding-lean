import CriticalEmbedding.Coefficients.NativeElectionInitialQuarticHistory
import CriticalEmbedding.Coefficients.NativeMeasuredQuarticStageWindows
import CriticalEmbedding.Coefficients.NativeElectionAnchorPrices

/-! Modular slice `NativeElectionInitialDensity` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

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
open scoped AtlasParameterInstances NativeRadialOperators
open CriticalEmbedding.Endpoint.InvoicePrimitives SliceCoordinates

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
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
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




section InitialDensityPurchase

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {A₀:book.Anchors δ₁ δpos δsmall}


include hh rawSmooth in
/-- Use the pre-request curvature price on the already selected collar to
install a quartic trajectory with both first-stage caps and the original
Gaussian source at every later stage. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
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
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>(0:ℝ),∃ γ>(0:ℝ),∃ scalar>(0:ℝ),∃ geometry:MixedPriceGeometry atlas,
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
      ∃ early>(0:ℝ),∀ par:PhysicalFeedbackParameters n 0,
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥(0:ℝ),∃ geometricEntry>(0:ℝ),geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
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
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ fund>(0:ℝ),∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>(0:ℝ),∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>(0:ℝ),∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  have hIQH := OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
    regular ranged hsf hds hd outer layer firsts hn hz solved prices
  let book := hIQH.choose
  let δ₁ := hIQH.choose_spec.choose
  have hδ := hIQH.choose_spec.choose_spec.choose
  have small := hIQH.choose_spec.choose_spec.choose_spec.choose
  let bank := hIQH.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hB := hIQH.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have fit := hB.1
  have cash := hB.2.1
  let physical := hB.2.2.choose
  have hphys := hB.2.2.choose_spec.1
  let hG := hB.2.2.choose_spec.2
  let γ := hG.choose
  have hγ := hG.choose_spec.1
  let hS := hG.choose_spec.2
  let scalar := hS.choose
  have hs := hS.choose_spec.1
  let hGeo := hS.choose_spec.2
  let geometry := hGeo.choose
  have cover := hGeo.choose_spec.1
  let hCap := hGeo.choose_spec.2
  let cap₂ := hCap.choose
  have hcap₂ := hCap.choose_spec.1
  have capOne := hCap.choose_spec.2.1
  have smoothColumns := hCap.choose_spec.2.2.1
  have program := hCap.choose_spec.2.2.2
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  have hProg := program shapeOrder
  let L := hProg.choose
  let α := hProg.choose_spec.choose
  let roomCap := hProg.choose_spec.choose_spec.choose
  have hPs := hProg.choose_spec.choose_spec.choose_spec
  have hL := hPs.1
  have hα := hPs.2.1
  have hroom := hPs.2.2.1
  have roomOne := hPs.2.2.2.1
  have roomSmooth := hPs.2.2.2.2.1
  have install := hPs.2.2.2.2.2
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  have hInst := install guard hg fits comparison velocity
  let chosen := hInst.choose
  have hCh := hInst.choose_spec
  have ordinary := hCh.1
  have source := hCh.2.1
  have grade := hCh.2.2.1
  let collar := hCh.2.2.2.choose
  let rooms := hCh.2.2.2.choose_spec.choose
  let hC := hCh.2.2.2.choose_spec.choose_spec
  let charge := hC.choose
  have hcharge := hC.choose_spec.1
  let hQ := hC.choose_spec.2
  let quote := hQ.choose
  have allStages := hQ.choose_spec.1
  have enter := hQ.choose_spec.2
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  have hCurv := original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
    j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
    fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  let needed := hCurv.choose
  have neededOne := hCurv.choose_spec.1
  let early := hCurv.choose_spec.2.choose
  have hEarly := hCurv.choose_spec.2.choose_spec.1
  have terminal := hCurv.choose_spec.2.choose_spec.2
  refine ⟨early,hEarly,?_⟩
  intro par pdeEntry
  have hEnt := enter par early hEarly.le
  let Λ := hEnt.choose
  have hΛ := hEnt.choose_spec.1
  let hGE := hEnt.choose_spec.2
  let entry := hGE.choose
  have hEntry := hGE.choose_spec.1
  have entryOne := hGE.choose_spec.2.1
  have bufferAt := hGE.choose_spec.2.2.1
  have fieldAt := hGE.choose_spec.2.2.2.1
  let hMC := hGE.choose_spec.2.2.2.2
  let mc := hMC.choose
  have hmc := hMC.choose_spec.choose
  have hMCs := hMC.choose_spec.choose_spec
  have mcGeo := hMCs.1
  have mcPDE := hMCs.2.1
  have metric := hMCs.2.2.1
  have respond := hMCs.2.2.2
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  have hResp := respond request req
  have num := hResp.1
  let minimum := hResp.2.choose
  have hmin := hResp.2.choose_spec.1
  have historyAt := hResp.2.choose_spec.2
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  have hHist := historyAt held oldMin
  let axis := hHist.choose
  have haxis := hHist.choose_spec.1
  let hIP := hHist.choose_spec.2
  let initialPrice := hIP.choose
  have hi := hIP.choose_spec.1
  let upper := hIP.choose_spec.2.choose
  let hLo := hIP.choose_spec.2.choose_spec
  let lower := hLo.choose
  have hl := hLo.choose_spec.1
  let hSt := hLo.choose_spec.2
  let stages := hSt.choose
  have hst := hSt.choose_spec.1
  let hCol := hSt.choose_spec.2
  let column := hCol.choose
  have hcol := hCol.choose_spec.1
  let hFu := hCol.choose_spec.2
  let fund := hFu.choose
  have hfund := hFu.choose_spec.1
  let hist := hFu.choose_spec.2.choose
  let fees := hFu.choose_spec.2.choose_spec.choose
  let hBl := hFu.choose_spec.2.choose_spec.choose_spec
  let bill := hBl.choose
  have hb := hBl.choose_spec.1
  have buy := hBl.choose_spec.2
  have gradePaid:max 1 (J+513)+1≤G:=by
    have exactGrade:J+513+1≤G:=physical_first_curvature_grade (blocks:=chosen) ordinary shapeOrder
    omega
  have hTerm := terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  let H := hTerm.choose
  have hH := hTerm.choose_spec.1
  have priced := hTerm.choose_spec.2
  have hFAt := fieldAt H hH.le
  let maxμ := hFAt.choose
  have hμ := hFAt.choose_spec.1
  have firstBand := hFAt.choose_spec.2
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  have hPr := priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  let τ := hPr.choose
  have hτ := hPr.choose_spec.1
  have tauCap := hPr.choose_spec.2.1
  let t := hPr.choose_spec.2.2.choose
  have ht := hPr.choose_spec.2.2.choose_spec.1
  let hMA := hPr.choose_spec.2.2.choose_spec.2
  let maxA := hMA.choose
  have hA := hMA.choose_spec.1
  have amax := hMA.choose_spec.2.1
  let hFe := hMA.choose_spec.2.2
  let fee := hFe.choose
  have hfee := hFe.choose_spec.1
  have pick := hFe.choose_spec.2
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  have hPk := pick amplitude ha
  let η := hPk.choose
  have hη := hPk.choose_spec.1
  let u := hPk.choose_spec.2.choose
  let pl := hPk.choose_spec.2.choose_spec.choose
  have receipt := hPk.choose_spec.2.choose_spec.choose_spec
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass cash tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
/-- Buy the full spatial observation order, Taylor depth and Gaussian
reader jets on the first quote. The remainder constant and tolerance can
depend on this quote. The fixed Taylor ceiling is spent before choosing the
initial amplitude, terminal history, spatial partition or spatial width. -/
theorem OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows : Bool)
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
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
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false) (radialEntry:Bool:=false)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices quadratic ∧ ∃ physical>(0:ℝ),∃ γ>(0:ℝ),∃ scalar>(0:ℝ),∃ geometry:MixedPriceGeometry atlas,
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
      quote.AngularStageLaw (anchors:=bank) sampleAll ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>(0:ℝ),∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>(0:ℝ),(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry)
        ∃ Λ≥(0:ℝ),∃ geometricEntry>(0:ℝ),geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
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
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ fund>(0:ℝ),∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>(0:ℝ),∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>(0:ℝ),∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
              quote.QuarticWindowsWithRowPrices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=@PaidMaterialGrades.fixedFlight n n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      if allowCap then ∀ upperBound>(0:ℝ),accept upperBound else accept 1 := by
  have hIQH := OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
    regular ranged hsf hds hd outer layer firsts hn hz solved prices
  let book := hIQH.choose
  let δ₁ := hIQH.choose_spec.choose
  have hδ := hIQH.choose_spec.choose_spec.choose
  have small := hIQH.choose_spec.choose_spec.choose_spec.choose
  let bank := hIQH.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hB := hIQH.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have fit := hB.1
  have cash := hB.2.1
  let physical := hB.2.2.choose
  have hphys := hB.2.2.choose_spec.1
  let hG := hB.2.2.choose_spec.2
  let γ := hG.choose
  have hγ := hG.choose_spec.1
  let hS := hG.choose_spec.2
  let scalar := hS.choose
  have hs := hS.choose_spec.1
  let hGeo := hS.choose_spec.2
  let geometry := hGeo.choose
  have cover := hGeo.choose_spec.1
  let hCap := hGeo.choose_spec.2
  let cap₂ := hCap.choose
  have hcap₂ := hCap.choose_spec.1
  have capOne := hCap.choose_spec.2.1
  have smoothColumns := hCap.choose_spec.2.2.1
  have program := hCap.choose_spec.2.2.2
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,
      OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  have hProg := program shapeOrder
  let L := hProg.choose
  let α := hProg.choose_spec.choose
  let roomCap := hProg.choose_spec.choose_spec.choose
  have hPs := hProg.choose_spec.choose_spec.choose_spec
  have hL := hPs.1
  have hα := hPs.2.1
  have hroom := hPs.2.2.1
  have roomOne := hPs.2.2.2.1
  have roomSmooth := hPs.2.2.2.2.1
  have install := hPs.2.2.2.2.2
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  have hInst := install guard hg fits comparison velocity
  let chosen := hInst.choose
  have hCh := hInst.choose_spec
  have ordinary := hCh.1
  have source := hCh.2.1
  have grade := hCh.2.2.1
  let collar := hCh.2.2.2.choose
  let rooms := hCh.2.2.2.choose_spec.choose
  let hC := hCh.2.2.2.choose_spec.choose_spec
  let charge := hC.choose
  have hcharge := hC.choose_spec.1
  have selectQuote := hC.choose_spec.2
  have hSQ := selectQuote (nativeGridFeedbackDepth n 0-520+3)
  let quote := hSQ.choose
  have allStages := hSQ.choose_spec.1
  have enter := hSQ.choose_spec.2
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro depth p N J sheetFees
  have orders:=
    (@PaidMaterialGrades.fixedFlight n n).orders 0 (chosen.block 1).grade
  have firstBound:1≤J:=orders.1
  have rawBound:J+514≤quarticFeedbackOrder (chosen.block 1).grade depth:=orders.2
  have roomBound:max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth:=by omega
  refine ⟨?_,roomBound,?_⟩
  · change (chosen.block 1).grade+2*(depth+1)+p+5≤
      (chosen.block 1).grade+p+3+2*(depth+1)+3
    omega
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  have hCurv := original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
    j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
    fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  let needed := hCurv.choose
  have neededOne := hCurv.choose_spec.1
  let early := hCurv.choose_spec.2.choose
  have hEarly := hCurv.choose_spec.2.choose_spec.1
  have terminal := hCurv.choose_spec.2.choose_spec.2
  refine ⟨early,hEarly,?_⟩
  intro par K tolerance cost nonzero accept
  suffices paid:∀ upperBound>(0:ℝ),accept upperBound by
    cases allowCap
    · exact paid 1 zero_lt_one
    · exact paid
  intro upperBound upperPos
  have returns:4<((depth:ℝ)+1)*(32*blockExponent 0/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n 0).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  have hFT := exists_fixed_flight_taylor_entry (blockExponent_pos 0) ((blockExponent_le 0).trans (by norm_num)) depth returns
    K (128/33) tolerance cost (by norm_num) nonzero
  let rawEntry := hFT.choose
  have rawPos := hFT.choose_spec.1
  have rawOne := hFT.choose_spec.2.1
  have remainder := hFT.choose_spec.2.2
  let taylorEntry:=min rawEntry upperBound
  have taylorPos:0<taylorEntry:=lt_min rawPos upperPos
  have taylorOne:taylorEntry≤1:=(min_le_left _ _).trans rawOne
  have limit:if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1:=by
    cases allowCap
    · exact taylorOne
    · exact le_min taylorOne (min_le_right _ _)
  refine ⟨taylorEntry,taylorPos,limit,?_,?_⟩
  · intro h hh used x band w
    have lower:blockExponent 0≤x:=by
      rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have positiveWidth:0<w:=by dsimp only [w]; positivity
    have hz:Real.sqrt (h^x)=h^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh (used.trans taylorOne) lower).1
    rw [show (blockExponent 0-2*(blockExponent 0/640))/2=
      blockExponent 0/2-blockExponent 0/640 by ring] at ratio
    apply remainder h hh (used.trans (min_le_left _ _)) (Real.sqrt (h^x)/w) (div_nonneg (Real.sqrt_nonneg _) positiveWidth.le)
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent 0/2-blockExponent 0/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent 0/2-blockExponent 0/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  intro pdeEntry
  let ceiling:=if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry
  have ceilingPos:0<ceiling:=by
    cases radialEntry
    · exact taylorPos
    · exact lt_min taylorPos (quote.initialRadialDensityEntry_pos geometry par)
  have hEnt := enter par early hEarly.le ceiling ceilingPos
  let Λ := hEnt.choose
  have hΛ := hEnt.choose_spec.1
  let hGE := hEnt.choose_spec.2
  let entry := hGE.choose
  have hEntry := hGE.choose_spec.1
  have entryOne := hGE.choose_spec.2.1
  have bufferAt := hGE.choose_spec.2.2.1
  have fieldAt := hGE.choose_spec.2.2.2.1
  let hMC := hGE.choose_spec.2.2.2.2
  let mc := hMC.choose
  have hmc := hMC.choose_spec.choose
  have hMCs := hMC.choose_spec.choose_spec
  have mcGeo := hMCs.1
  have mcPDE := hMCs.2.1
  have metric := hMCs.2.2.1
  have respond := hMCs.2.2.2
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  have hResp := respond request req
  have num := hResp.1
  let minimum := hResp.2.choose
  have hmin := hResp.2.choose_spec.1
  have historyAt := hResp.2.choose_spec.2
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  have hHist := historyAt held oldMin
  let axis := hHist.choose
  have haxis := hHist.choose_spec.1
  let hIP := hHist.choose_spec.2
  let initialPrice := hIP.choose
  have hi := hIP.choose_spec.1
  let upper := hIP.choose_spec.2.choose
  let hLo := hIP.choose_spec.2.choose_spec
  let lower := hLo.choose
  have hl := hLo.choose_spec.1
  let hSt := hLo.choose_spec.2
  let stages := hSt.choose
  have hst := hSt.choose_spec.1
  let hCol := hSt.choose_spec.2
  let column := hCol.choose
  have hcol := hCol.choose_spec.1
  let hFu := hCol.choose_spec.2
  let fund := hFu.choose
  have hfund := hFu.choose_spec.1
  let hist := hFu.choose_spec.2.choose
  let fees := hFu.choose_spec.2.choose_spec.choose
  let hBl := hFu.choose_spec.2.choose_spec.choose_spec
  let bill := hBl.choose
  have hb := hBl.choose_spec.1
  have buy := hBl.choose_spec.2
  have gradePaid:max 1 (J+513)+1≤G:=by
    have actual:quarticFeedbackOrder (chosen.block 1).grade depth≤fullOrder:=by
      apply le_trans _ (le_max_right _ _)
      rw [(ordinary.prices 1).1]
      exact Nat.le_succ _
    exact (roomBound.trans actual).trans ((Nat.le_succ _).trans (le_max_left _ _))
  have hTerm := terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  let H := hTerm.choose
  have hH := hTerm.choose_spec.1
  have priced := hTerm.choose_spec.2
  have hFAt := fieldAt H hH.le
  let maxμ := hFAt.choose
  have hμ := hFAt.choose_spec.1
  have firstBand := hFAt.choose_spec.2
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  have hPr := priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  let τ := hPr.choose
  have hτ := hPr.choose_spec.1
  have tauCap := hPr.choose_spec.2.1
  let t := hPr.choose_spec.2.2.choose
  have ht := hPr.choose_spec.2.2.choose_spec.1
  let hMA := hPr.choose_spec.2.2.choose_spec.2
  let maxA := hMA.choose
  have hA := hMA.choose_spec.1
  have amax := hMA.choose_spec.2.1
  let hFe := hMA.choose_spec.2.2
  let fee := hFe.choose
  have hfee := hFe.choose_spec.1
  have pick := hFe.choose_spec.2
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  have hPk := pick amplitude ha
  let η := hPk.choose
  have hη := hPk.choose_spec.1
  let u := hPk.choose_spec.2.choose
  let pl := hPk.choose_spec.2.choose_spec.choose
  have receipt := hPk.choose_spec.2.choose_spec.choose_spec
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history_with_row_prices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=@PaidMaterialGrades.fixedFlight n n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass (OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash) tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
theorem OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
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
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false) (radialEntry:Bool:=false)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices quadratic ∧ ∃ physical>(0:ℝ),∃ γ>(0:ℝ),∃ scalar>(0:ℝ),∃ geometry:MixedPriceGeometry atlas,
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
      quote.AngularStageLaw (anchors:=bank) sampleAll ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>(0:ℝ),∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>(0:ℝ),(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry)
        ∃ Λ≥(0:ℝ),∃ geometricEntry>(0:ℝ),geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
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
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ fund>(0:ℝ),∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>(0:ℝ),∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>(0:ℝ),∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
              quote.QuarticWindowsWithOrders (sampleAll:=sampleAll) (grades:=@PaidMaterialGrades.fixedFlight n n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      if allowCap then ∀ upperBound>(0:ℝ),accept upperBound else accept 1 := by
  exact OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=false)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (sampleAll:=sampleAll) (quadratic:=quadratic) (tol:=tol) (sample:=sample) (tolPos:=tolPos)
    (charts:=charts) (compact:=compact) (metricPos:=metricPos) (isHaar:=isHaar) (mass:=mass)
    (unitCutoff:=unitCutoff) (refSmooth:=refSmooth) (refImm:=refImm) (rad:=rad) (geom:=geom) (rot:=rot)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd) (outer:=outer) (layer:=layer)
    (firsts:=firsts) (hn:=hn) (hz:=hz) (solved:=solved) (prices:=prices) (allowCap:=allowCap)
    (radialEntry:=radialEntry)

include hh rawSmooth in
/-- Buy the full spatial observation order, Taylor depth and Gaussian
reader jets on the first quote. The remainder constant and tolerance can
depend on this quote. The fixed Taylor ceiling is spent before choosing the
initial amplitude, terminal history, spatial partition or spatial width. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows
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
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>(0:ℝ),∃ γ>(0:ℝ),∃ scalar>(0:ℝ),∃ geometry:MixedPriceGeometry atlas,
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
      ∃ early>(0:ℝ),∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>(0:ℝ),taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥(0:ℝ),∃ geometricEntry>(0:ℝ),geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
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
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ fund>(0:ℝ),∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>(0:ℝ),∃ maxμ>(0:ℝ),rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>(0:ℝ),∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindowsWithOrders (grades:=@PaidMaterialGrades.fixedFlight n n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  exact OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
    unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices

end InitialDensityPurchase


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
