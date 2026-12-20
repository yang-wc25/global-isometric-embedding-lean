import CriticalEmbedding.Coefficients.NativeElectionFixedFlightInstallation

/-! Modular slice `NativeElectionInstalledRadialDensity` extracted from `NativeSmoothedShapeElection.lean`. -/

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
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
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

def OriginalRadialPrimaryInstallationFor (registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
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
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∀ costs:ℕ→NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      radialChargeRequest registered (fun charges=>
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:ℝ)
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          taylorEntry≤originalChargedGridRowCap par (detPrice 0) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤ installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧
            (∀h:ℝ,0<h→h≤h₀→registeredReturnAt registered
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) ∧
            ((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤h₀→
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 registeredReturnAt registered (entry k slow joint eps) h (OriginalChargedRowReturnAt parₖ (detPrice k) h) ∧
                 ((9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   quote.RadialPrimaryBudget geometry parₖ (depthₖ-520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound)

def OriginalRadialPrimaryInstallationWithRowPrices {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialPrimaryInstallationFor false (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
    (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r

def OriginalRadialDensityInstallationWithRowPrices {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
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
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          (r*h^par.β)^(degrees 0+1)*angularFee≤tolerance*h^(9/8:ℝ) ∧
          ∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
            Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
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
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 (9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   (r*h^parₖ.β)^(degrees k+1)*quote.radialStageMomentFee geometry parₖ
                     (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord
                   ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent k ∨ x=blockExponent k+2*parₖ.β) →
                     Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

def OriginalRadialDensityInstallation {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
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
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          (r*h^par.β)^(degrees 0+1)*angularFee≤tolerance*h^(9/8:ℝ) ∧
          ∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
            Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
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
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindows (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 (9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   (r*h^parₖ.β)^(degrees k+1)*quote.radialStageMomentFee geometry parₖ
                     (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord
                   ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent k ∨ x=blockExponent k+2*parₖ.β) →
                     Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps (registered:Bool)
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialPrimaryInstallationFor registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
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
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  have firstSmall:h₀≤taylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,minHeld,one,?_⟩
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
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨registeredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialPrimaryInstallationWithRowPrices (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps false (hh:=hh)
    (rawSmooth:=rawSmooth) sample tolPos charts compact metricPos isHaar mass unitCutoff refSmooth refImm
    rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialDensityInstallationWithRowPrices (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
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
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol angularFee accept cap capPos
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_stage_moment_entry geometry par p N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min cap (min angleCap (originalChargedMeshCap atlas geometry 0)))
    (lt_min capPos (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1))
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _))
    (below.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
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
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_stage_moment_entry geometry (parAt k)
    (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  exact ⟨entryₖ,hₖ,fun h hh used gap=>angularBound gap h hh used⟩

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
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
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol angularFee accept cap capPos
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_stage_moment_entry geometry par p N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min cap (min angleCap (originalChargedMeshCap atlas geometry 0)))
    (lt_min capPos (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1))
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _))
    (below.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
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
  have purchased:=quote.fixed_radial_density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_stage_moment_entry geometry (parAt k)
    (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  exact ⟨entryₖ,hₖ,fun h hh used gap=>angularBound gap h hh used⟩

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

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_primary_budgets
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
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialPrimaryInstallationWithRowPrices (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_registered_budgets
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
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialPrimaryInstallationFor true (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps true (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_density_with_row_prices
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
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialDensityInstallationWithRowPrices (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_density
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
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
