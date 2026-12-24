import CriticalEmbedding.Coefficients.NativeMeasuredFixedHaarColumns
import CriticalEmbedding.Coefficients.NativeElectionInitialDensity

/-! Modular slice `NativeElectionRegisteredPairs` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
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
      (fun i : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i)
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
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase k) j ∘ ((atlas.chart i).symm : Model → M))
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


section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)

include hh rawSmooth in
/-- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_flight (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (loss:ℝ) (wide:par.η≤loss)
    (sampled:sampledFeedbackBand true par (blockExponent 0-2*par.β-2*loss))
    (actualOrder:ℕ) (orderPaid:max 1
      (quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3+513)+1≤actualOrder)
    (bill guard Λ entry H maxμ:ℝ) (hg:0<guard)
    (entryOne:entry≤1) (bufferAt:∀a w:ℝ,0<a→a≤entry→0<w→w≤1→
      2*(w*a^(blockExponent 0/2048))≤atlas.radius)
    (slopePos:0<αt) (slopeOne:αt≤1) (slopeBought:αt≤maxμ)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).ε=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
    ∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ),
    installedQuarticAmplitude atlas blocks request guard hg≤entry →
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀state:stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state →
      state.amplitude≤ installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        actualOrder state →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
          let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro J fee field regular starts request geoCap sourceCap normals run
  let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max anchors.stemBudget (max hostPrice hostPrice)) 2
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*hostPrice)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  obtain ⟨_,_,_,_,_,_,_,_,ratePos,_⟩:=quote.numbers
  have purchase:=anchors.first_weak_material_at_sampled_exponent
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass quote (blocks.block 0).grade
    32 bill guard Λ entry H maxμ (by norm_num) entryOne bufferAt field regular slopePos slopeBought rfl
  obtain ⟨slot,slots,states⟩:=run
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,first,reference,points⟩:=states centers
  refine ⟨small,caps,cp,cz,first,reference,?_⟩
  intro state standard initial exit low high phase wave site t own
  have geo:=initial.trans geoCap
  have pde:=initial.trans sourceCap
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block 0).ε exp state.width_le_one (standard.feedback_margin exp)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block 0).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent 0-2*par.β-2*loss) sampled.floor
    change Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.β-loss)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent 0/2-par.β-loss≤blockExponent 0/2-par.β-par.η by linarith only [wide])
    change (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block 0).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent 0),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) slow ∧
        R.packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z joint) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (quote.unit:ℝ) true := by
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
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by rw [coord xm]; exact (slots xm).2
    have info:=reached xm 0 state standard initial exit low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
       equals,signed,rawJet,damping,jointPrice,plan⟩:=
      purchase a member centers (starts i (centers i)) small state guard _ standard high low orderPaid
        exp geo (normals a member (centers i)) (y xm) inner xm (hx xm) target back
        info.2.1.2 info.2.2 par (blockExponent 0-2*par.β-2*loss) sampled
        (by linarith only [par.beta_pos,par.eta_pos,wide])
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))=t:=by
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
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.λ quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave grade⟩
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
  have mean (x:M):=(items x).2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  refine ⟨R,E₀,kept,bumps,?_,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent 0≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos 0) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent 0/2-par.β-loss≤x/2-par.β by linarith only [ex,par.eta_pos,wide])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent 0/2-par.β-loss)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.β-loss)]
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
      atlas (Checks.outputGrade (blockExponent 0)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block 0) grade g Fout smoothFout αt slopePos slopeOne
      0 par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order 0 J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.λ quote.gaussianValue anchors.productMassFee joint
      bound γ slow scalar ratePos anchors.productMassFee_one quote.margin_pos
      ((le_max_right _ _).trans (le_max_right _ _)) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (quote.unit:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

include hh rawSmooth in
/-- Read the initial polynomial on the square partition of the reached state.
The same installed amplitude fits the two previously purchased entries, and
each angular label keeps the initial MTJ quote's strictly positive density. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_run (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (bill guard Λ entry H maxμ:ℝ) (hg:0<guard)
    (entryOne:entry≤1) (bufferAt:∀a w:ℝ,0<a→a≤entry→0<w→w≤1→
      2*(w*a^(blockExponent 0/2048))≤atlas.radius)
    (slopePos:0<αt) (slopeOne:αt≤1) (slopeBought:αt≤maxμ)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).ε=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
    ∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ),
    installedQuarticAmplitude atlas blocks request guard hg≤entry →
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀state:stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state →
      state.amplitude≤ installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        (quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0)) state →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
          let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  have orderPaid:max 1 (J+513)+1≤quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0):=by
    obtain ⟨a,b⟩:=native_quartic_moment_orders n 0 m₁
    change 1≤J at a
    change J+514≤_ at b
    omega
  exact anchors.first_quoted_density_on_flight (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed)
    (spray:=spray) (q:=q) (U:=U) (names:=names) (rooms:=rooms) (width:=width)
    (pulseWidth:=pulseWidth) (place:=place) (seeds:=seeds) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
    isHaar compact mass quote geometry cover par par.η le_rfl
    (gaussian_flight_exponent par (Or.inl rfl) (by linarith only [par.eta_pos]))
    (quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0)) orderPaid
    bill guard Λ entry H maxμ hg entryOne bufferAt slopePos slopeOne slopeBought grade exp

/-- The primitive budget for a positive block uses its own canonical grade,
the priced spatial derivatives on that block, and the same scalar as the first block. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) anchors.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

/-- Compute the price which must precede the initial or successor
amplitude. All derivative data in it belongs to the original quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N:ℕ) (joint:ℝ) (prices:ℕ→ℝ×ℝ) : ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let pos:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let mass:=anchors.productMassFee
  physicalPositivePrimaryPairFee atlas geometry p N count par mass joint quote.λ quote.gaussianValue
      pos (fun j=>(prices j).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      mass joint quote.λ quote.gaussianValue pos (fun j=>(prices j).2)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.one_le_spatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N:ℕ) (joint:ℝ) (prices:ℕ→ℝ×ℝ) : 1≤quote.spatialSourcePrice geometry par p N joint prices := by
  unfold OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
  dsimp only
  exact (le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))

/-- Purchase a common two-band positive-width remainder threshold at a
fixed stage. Both the price and the physical chart scale are explicit. -/
theorem exists_fixed_positive_primary_entry (n stage:ℕ) (par:PhysicalFeedbackParameters n stage)
    (K tolerance:ℝ) (one:1≤K) (ht:0<tolerance) :
    let p:=nativeGridFeedbackDepth n stage-520
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→∀x:ℝ,
      (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      let d:=Real.sqrt (h^x)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      K*(d/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧ d≤w := by
  intro p
  let depth:=nativeGridFeedbackDepth n stage
  have returns:4<((depth:ℝ)+1)*(32*blockExponent stage/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n stage).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨entry,hEntry,entryOne,price⟩:=exists_fixed_flight_taylor_entry (blockExponent_pos stage)
    (blockExponent_le stage) depth returns K (128/33) (min tolerance 1) (zero_le_one.trans one)
    (by norm_num) (lt_min ht zero_lt_one)
  refine ⟨entry,hEntry,entryOne,?_⟩
  intro h hh used x band d w
  have small:=used.trans entryOne
  have lower:blockExponent stage≤x:=by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have hw:0<w:=by dsimp only [w]; positivity
  have dn:0≤d:=Real.sqrt_nonneg _
  have base:d/w≤(128/33:ℝ)*h^(blockExponent stage/640):=by
    have hz:d=h^(x/2):=by
      rw [show d=Real.sqrt (h^x) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh small lower).1
    rw [show (blockExponent stage-2*(blockExponent stage/640))/2=
      blockExponent stage/2-blockExponent stage/640 by ring] at ratio
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent stage/2-blockExponent stage/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  have nn:=div_nonneg dn hw.le
  have spent:=price h hh used (d/w) nn base
  have short:(d/w)^(p+1)≤1:=calc
    _≤K*(d/w)^(p+1):=le_mul_of_one_le_left (pow_nonneg nn _) one
    _≤min tolerance 1*h^(9/8:ℝ):=spent
    _≤1:=by
      have low:=mul_le_mul_of_nonneg_right (min_le_right tolerance 1) (Real.rpow_nonneg hh.le (9/8:ℝ))
      rw [one_mul] at low
      exact low.trans (Real.rpow_le_one hh.le small (by norm_num))
  have ratio:d/w≤1:=by
    by_contra! larger
    exact (not_lt_of_ge short) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
  exact ⟨spent.trans (mul_le_mul_of_nonneg_right (min_le_left tolerance 1) (Real.rpow_nonneg hh.le _)),
    (div_le_one hw).1 ratio⟩

section RegisteredAddressPairs

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))
local notation "registeredValues" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
local notation "registeredDerivatives" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)

/-- The angular covector of the actual addressed native sheet, before
multiplication by its independently sampled radial coordinate. -/
def OriginalTerminalTemplates.Address.directionAt {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (radius:ℝ) (u:NativeMarkSource 96 (a.haarArity (registry:=book))) :
    StrongDual ℝ Model :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  (T.source a.center.val).chart (1,cell.angle (rawAt,cell.sectionPoint rawAt+radius • u))

/-- Reindex the actual radial sheet into the live cell that controls the
complete material row on the entire selected window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius)
    (registered:menu.RegisteredRawWindow anchors hx stamp kernel frames) (j:Fin P.count) :
    let l:anchors.Label i true:=(menu.index j).val
    let fz:=anchors.frozen l
    ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions RegisteredOutput,
      ∃ member:observer∈(anchors.family i true l.1).window l.2,
      let live:=anchors.matched l observer member
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃ read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐnativeRadialBody K,
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
          (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈P.window,let rawAt:=frozen_mean_jet N₁ (fz.mark,fz.action) z
          Surjective rawAt.2.1 ∧ _root_.Dist.dist rawAt ((live.mark,live.action),live.nominalJetPair book)<r ∧
          ∀t,let draw:=nativeRadialSourceSplit _ (read t).val
            draw.2=(nativeRadialSourceSplit _ t.val).2 ∧
            live.directionAt (book:=book) rawAt P.samplingRadius draw.1=
              fz.directionAt (book:=book) rawAt P.samplingRadius
                (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val) := by
  intro l fz
  obtain ⟨observer,member,close⟩:=registered j
  obtain ⟨read,law,split⟩:=menu.radial_source_angle anchors hx stamp kernel frames j
  refine ⟨observer,member,read,law,?_⟩
  intro z hz rawAt
  refine ⟨N₁.onto z (P.inDomain hz),close z hz,?_⟩
  intro t draw
  exact ⟨congrArg Prod.snd (split t),congrArg (fz.directionAt (book:=book) rawAt P.samplingRadius)
    (congrArg Prod.fst (split t))⟩


private theorem registered_address_membership {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r) :
    let T:=book.template i side a.room
    rawAt∈nativeRawCoverBody (outputOrbitShape (a.room.val.shape (registeredValues i)))
      (outputOrbitJet (a.room.val.jet (registeredDerivatives i))) (T.window a.center) r := by
  intro T
  let o:a.room.val.core ×ˢ orthogonalOutputActions RegisteredOutput:=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨stem,operators⟩:=max_lt_iff.mp close
  obtain ⟨row,deriv⟩:=max_lt_iff.mp operators
  exact ⟨o,a.selected,stem.le,by simpa only [dist_eq_norm] using row.le,
    by simpa only [dist_eq_norm] using deriv.le⟩

theorem registered_address_continuous {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (row:Surjective rawAt.2.1)
    (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (scale:radius∈Icc 0 r):
    ContinuousOn (a.directionAt (book:=book) rawAt radius)
      (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))) := by
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let take:=fun u:NativeMarkSource 96 (a.haarArity (registry:=book))=>
    (rawAt,cell.sectionPoint rawAt+radius • u)
  have cont:Continuous take:=continuous_const.prodMk (continuous_const.add (continuous_id.const_smul radius))
  obtain ⟨_,_,regular,_,fits⟩:=a.gaussian_guard_domain book
  have active:=fits rawAt ⟨row,close⟩ radius scale
  exact (T.source a.center.val).chart.continuous.comp_continuousOn
    (continuousOn_const.prodMk (regular.2.2.2.continuousOn.comp cont.continuousOn active))

/-- On two addressed cells the second quadratic test is pulled back
through its actual cotangent chart change. The Hessian floor is for the
same changed chart and the first cell's moving kernel basis. -/
theorem OriginalTerminalTemplates.addressed_radial_pair_price
    {i₁ i₂:«ι»} {s₁ s₂:Bool} (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
    (jet₁ jet₂:RegisteredJet) (sur₁:Surjective jet₁.2.1) (sur₂:Surjective jet₂.2.1)
    (close₁:_root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r)
    (close₂:_root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r)
    (β₀:Basis (Fin n) ℝ (StrongDual ℝ Model))
    (βrow:Basis (Fin n) ℝ ((book.template i₁ s₁ a.room).nominatedShape a.center).ker)
    (transport:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model)
    {κ coeffC smallTest:ℝ} {power:ℕ} (hκ:0<κ)
    (hessian:(book.template i₁ s₁ a.room).RegisteredHessianPrice a.center β₀ βrow
      (((book.template i₂ s₂ b.room).source b.center.val).chart.trans transport) κ)
    (quadratic:(book.template i₂ s₂ b.room).QuadraticCellPrice b.center coeffC smallTest power)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (dim:2≤n) (shift:StrongDual ℝ Model) (c₁ c₂:ℝ) {h₀ η ρ₀ radius gain:ℝ}
    (hp:0<h₀) (rp:0<ρ₀) (positive:0<radius) (small:radius≤r) (nn:0≤gain)
    (ha:ρ₀≤|c₁|) (hb:ρ₀≤|c₂|) (tested:h₀^(η/2)<smallTest) :
    let t₁:=book.template i₁ s₁ a.room
    let t₂:=book.template i₂ s₂ b.room
    let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let rows:=fun l=>rankQKernelGraph (t₁.nominatedShape a.center) jet₁.2.1 (βrow l)
    let detAt:=fun ξ=>(nativeRegisteredPencilMatrix j₀ β₀ rows ξ).det
    let α:=fun t:ℝ=>1+radius*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
    let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₂ |
      let x:=nativeRadialSourceSplit _ z.1.val
      let y:=nativeRadialSourceSplit _ z.2.val
      |detAt (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
        (α y.2*c₂) • transport (b.directionAt (book:=book) jet₂ radius y.1))|≤gain*ρ₀^n*h₀^η} ≤
      μ K*(ENNReal.ofReal ((radius^finrank ℝ (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*
        ENNReal.ofReal (coeffC*(h₀^(η/2))^((power:ℝ)⁻¹)))+
      (μ K*ν L₂)*ENNReal.ofReal (radius⁻¹^2*(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h₀^(η/(4*(n:ℝ)))) := by
  intro t₁ t₂ K L₂ μ ν rows detAt α law₁ law₂ rem
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have kc:IsCompact K:=compact _ _ _
  have lc:IsCompact L₂:=compact _ _ _
  let dir₁:=a.directionAt (book:=book) jet₁ radius
  let dir₂:=fun y=>transport (b.directionAt (book:=book) jet₂ radius y)
  have meas₁:Measurable (fun x:K=>dir₁ x.val):=(continuousOn_iff_continuous_restrict.mp
    (registered_address_continuous a jet₁ sur₁ close₁ radius ⟨positive.le,small⟩)).measurable
  have meas₂:Measurable (fun y:L₂=>dir₂ y.val):=transport.continuous.measurable.comp
    (continuousOn_iff_continuous_restrict.mp
      (registered_address_continuous b jet₂ sur₂ close₂ radius ⟨positive.le,small⟩)).measurable
  obtain ⟨u,hu,ru⟩:=(MeasurableEmbedding.subtype_coe kc.measurableSet).exists_measurable_extend
    meas₁ (fun _=>inferInstance)
  obtain ⟨v,hv,rv⟩:=(MeasurableEmbedding.subtype_coe lc.measurableSet).exists_measurable_extend
    meas₂ (fun _=>inferInstance)
  have one (x) (hx:x∈K):u x=dir₁ x:=congrFun ru ⟨x,hx⟩
  have two (x) (hx:x∈L₂):v x=dir₂ x:=congrFun rv ⟨x,hx⟩
  have input₁:=registered_address_membership a jet₁ close₁
  have input₂:=registered_address_membership b jet₂ close₂
  let chart₂:=((t₂.source b.center.val).chart.trans transport)
  have signed:=hessian jet₁ input₁
  have charge:=native_registered_mixed_sheet_price μ ν K L₂ kc lc j₀ β₀ rows
    (by simpa only [Fintype.card_fin] using dim) u v hu hv chart₂ shift c₁ c₂ hp rp positive
    small hκ nn ha hb tested
  have quadraticCharge (Q:QuadraticForm ℝ (StrongDual ℝ Model))
      (normed:homogeneousCoefficientNorm (Q.comp chart₂.toLinearMap)=1) (t:ℝ) (ht:0<t) (ht':t<smallTest) :
      ν {y∈L₂ | |Q (v y)|≤t}≤ENNReal.ofReal ((radius^finrank ℝ
        (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*ENNReal.ofReal (coeffC*t^((power:ℝ)⁻¹)) := by
    have actual:{y∈L₂ | |Q (v y)|≤t}={y∈L₂ | |(Q.comp transport.toLinearMap)
        (b.directionAt (book:=book) jet₂ radius y)|≤t} := by
      ext y
      constructor <;> rintro ⟨inside,h⟩ <;> refine ⟨inside,?_⟩
      · simpa only [two y inside] using h
      · simpa only [two y inside] using h
    rw [actual]
    exact quadratic jet₂ input₂ radius positive small (Q.comp transport.toLinearMap) normed t ht ht'
  have lower(x)(hx:x∈K):
      2*κ≤homogeneousCoefficientNorm ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ detAt) (u x)).toLinearMap₁₂).comp
        chart₂.toLinearMap):=by rw [one x hx];exact signed.2 radius positive.le small x hx
  have bound:=charge quadraticCharge lower
  simp only [Fintype.card_fin] at bound
  apply le_trans (le_of_eq _) bound
  congr 1
  ext z
  change |detAt _|≤_ ↔ |detAt _|≤_
  rw [one _ z.1.property.1,two _ z.2.property.1]

/-- The ordinary failure estimate is read from the very sheet used in
the positive moment rule. The new radial coordinate disappears under
the original angular marginal, while the other sheets keep their mass. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.registered_ordinary_price
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius) {demand:Model→StrongDual ℝ Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (haar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z₀:Model) (hz:z₀∈P.window) (atMetric:N₁.metric z₀=met)
    (j:Fin P.count) {k:ℕ} (arity:Fin k→ℕ) (l:Fin k)
    (read:nativeRadialBody (nativeSamplingUnitBall (arity l))→bodies i (P.sheet j) (P.arity j))
    (projected:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity l)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l))))) (P.sheetLaw j))
    (rate:radialMomentBody arity→ℝ)
    (same:∀θ,rate θ=P.fieldRatio j z₀ (read (radialMomentSheet arity l θ)))
    (ε₀:ℝ) (positive:0≤ε₀) (unit:ε₀≤1) :
    (radialMomentHaar arity).real (spectralFailure rate ε₀)≤
      (radialOtherSheetMass arity l).toReal*(anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure (P.sheetLaw j):=(compactMaterialHaar_spec _ _ (compact _ _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure anchors hx stamp kernel frames menu receipt haar compact
    z₀ hz j ε₀ positive unit
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z₀ atMetric] at original
  let B:=spectralFailure (P.fieldRatio j z₀) ε₀
  have source:(P.sheetLaw j).real B≤anchors.ordinaryRatioBudget*ε₀/P.samplingRadius:=by
    have price:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (zero_le_one.trans
      anchors.ordinaryRatioBudget_spec.1) positive) P.radius_pos.le)] at price
    exact price
  have pull:spectralFailure rate ε₀=(read ∘ radialMomentSheet arity l) ⁻¹' B:=by
    rw [funext same]
    rfl
  rw [pull]
  exact (radialMomentSheet_event_price arity l (P.sheetLaw j) read projected B).trans
    (mul_le_mul_of_nonneg_left source ENNReal.toReal_nonneg)





/-- All the determinants used by the two-sheet sublevel bound are
charged to the original finite book. The kernel basis is chosen once per
first cell, independently of the second cell, the frame and the amplitude. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>0,
      ∀(i₁ i₂:«ι») (s₁ s₂:Bool) (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
        (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀(jet₁ jet₂:RegisteredJet),Surjective jet₁.2.1→Surjective jet₂.2.1→
        _root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r →
        _root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r →
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let idx:Idx:=⟨i₁,s₁,a.room,a.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape a.center) jet₁.2.1 (rowBasis idx l)
        let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
        let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
        let radius:=r*h^par.β
        let α:=fun t:ℝ=>1+radius*(t+1/2)
        (law₁.prod law₂).real {z:nativeRadialBody K×nativeRadialBody L₂ |
          let x:=nativeRadialSourceSplit _ z.1.val
          let y:=nativeRadialSourceSplit _ z.2.val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
             (α y.2*c₂) • L (b.directionAt (book:=book) jet₂ radius y.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨C,ε₀,m,dᵥ,hC,hε,_,hm,hd,qbound⟩:=book.quadratic_sublevel_inventory haar windows
  obtain ⟨β,rowBasis,hessian⟩:=book.registered_hessian_transport_inventory windows
  have hn:0<n:=by omega
  refine ⟨ε₀,hε,m,dᵥ,hm,hd,?_⟩
  intro exponent
  refine ⟨lt_min (by positivity) (by positivity),β,rowBasis,?_⟩
  intro inverseBound gain hInv hGain
  obtain ⟨κ,hκ,pairs⟩:=hessian inverseBound hInv
  let dimension (u:Idx):ℕ:=finrank ℝ (NativeMarkSource 96 ((templ u).cell u.2.2.2).d)
  let mass (u:Idx):ℝ:=(laws u.1 ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩
    ((templ u).cell u.2.2.2).d).real (bodies u.1
      ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩ ((templ u).cell u.2.2.2).d)
  let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
  let factor:=(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)
  have remPos:0<rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN:0≤factor:=Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) hκ.le) _
  let cost (uv:Idx×Idx):ℝ:=(r^dimension uv.2)⁻¹*(mass uv.1*C)+r⁻¹^2*(mass uv.1*mass uv.2*factor)
  have costNN (uv:Idx×Idx):0≤cost uv:=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) (mul_nonneg ENNReal.toReal_nonneg hC.le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN))
  let fee:=1+∑uv:Idx×Idx,cost uv
  refine ⟨fee,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun uv _=>costNN uv)),?_⟩
  intro i₁ i₂ s₁ s₂ a b L hL jet₁ jet₂ sur₁ sur₂ close₁ close₂ stage par h hp one tested
    shift c₁ c₂ ρ₀ hρ ha hb idx rows K L₂ μ ν law₁ law₂ radius α
  let other:Idx:=⟨i₂,s₂,b.room,b.center⟩
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have mf:μ K≠∞:=(show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf:ν L₂≠∞:=(show IsCompact L₂ from compact _ _ _).measure_lt_top.ne
  have pos:0<radius:=mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small:radius≤r:=mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad:=qbound i₂ s₂ b.room b.center
  have dimBound:dimension other≤dᵥ:=by have hdim:=quad.1;change dimension other+1≤dᵥ at hdim;omega
  have raw:=book.addressed_radial_pair_price a b jet₁ jet₂ sur₁ sur₂ close₁ close₂
    (β idx) (rowBasis idx) L hκ (pairs idx other L hL) quad.2 haar compact spatial
    shift c₁ c₂ hp hρ pos small hGain ha hb tested
  have A:0≤mass idx*C:=mul_nonneg ENNReal.toReal_nonneg hC.le
  have B:0≤mass idx*mass other*factor:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN
  have analytic:=mixed_radial_sublevel_power hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    A B (min_le_left _ _) (min_le_right _ _)
  have finite₁:μ K*(ENNReal.ofReal ((radius^dimension other)⁻¹)*
      ENNReal.ofReal (C*(h^(par.η/2))^((m:ℝ)⁻¹)))≠∞:=ENNReal.mul_ne_top mf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have finite₂:μ K*ν L₂*ENNReal.ofReal (radius⁻¹^2*factor*h^(par.η/(4*(n:ℝ))))≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top mf nf) ENNReal.ofReal_ne_top
  have reduced:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite₁,finite₂⟩) raw
  rw [ENNReal.toReal_add finite₁ finite₂] at reduced
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg pos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) factorNN) (Real.rpow_nonneg hp.le _))] at reduced
  have major:cost (idx,other)≤fee:=by
    have bound:=Finset.single_le_sum (f:=cost) (fun x _=>costNN x) (Finset.mem_univ (idx,other))
    dsimp only [fee];linarith
  apply le_trans reduced
  apply le_trans _ (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg hp.le _))
  convert analytic using 1 <;> dsimp only [cost,mass,dimension,idx,other,factor,rem,radius,exponent] <;> ring


end RegisteredAddressPairs

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
