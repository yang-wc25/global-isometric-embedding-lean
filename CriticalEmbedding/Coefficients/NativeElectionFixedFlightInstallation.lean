import CriticalEmbedding.Coefficients.NativeElectionDensityWindows

/-! Modular slice `NativeElectionFixedFlightInstallation` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 鈩?V] [FiniteDimensional 鈩?V] :
    IsClosed (symmetricSquareRelations V : Set (V 鈯梉鈩漖 V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 鈩?V] [FiniteDimensional 鈩?V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := 鉄╩ul_pos (by norm_num) Real.pi_pos鉄?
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
private local instance sprayTorusChart (p : 鈩? : ChartedSpace (Fin p 鈫?EuclideanSpace 鈩?(Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace 鈩?(Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : 鈩晑 {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 饾摌(鈩? CriticalEmbedding.E n) 鈭?M] [BoundarylessManifold 饾摌(鈩? CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 饾摌(鈩? CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace 鈩?(VectorBundleCore.Fiber (stressBundleCore 饾摌(鈩? CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace 鈩?(SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional 鈩?(VectorBundleCore.Fiber (stressBundleCore 饾摌(鈩? CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional 鈩?(SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) 鈩?(CriticalEmbedding.E n)) (芦D禄 : NativeInventory 饾摌(鈩? CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 鈫?鈩晑 (raw : 芦D禄.Inputs 鈫?M 鈫?鈩? (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (蟻 sf : OldLine n 鈫?M 鈫?鈩? (胃 : Fin 2 鈫?M 鈫?鈩?
  (d ds : RetainedSite n (芦D禄.beforePulse + 1) 鈫?M 鈫?鈩? (蔚 未 : 鈩?
  (C : Matrix (Fin (count n)) (Fin (colors n)) 鈩? (code : Fin ((芦D禄.beforePulse + 1) * colors n) 鈫?鈩?
  {lo hi : 鈩潁 {f : M 鈫?ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 饾摌(鈩? CriticalEmbedding.E n) 鈭?(CriticalEmbedding.E n)
    (TangentSpace 饾摌(鈩? CriticalEmbedding.E n) : M 鈫?Type _))

variable (g鈧€ : Reference.Draft.Metric n M) (h鈧?: 7 鈮?n)
  (height : M 鈫?CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : 鈩? (dist : M 鈫?M 鈫?鈩? (cb db : 鈩?
  (lim : M 鈫?ReferenceAmbient n) (蠂 : RetainedSite n (芦D禄.beforePulse + 1) 鈫?M 鈫?鈩?
  (weight : Fin 4 鈫?M 鈫?鈩? (weak : Fin 4 鈫?M 鈫?ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 饾摌(鈩? CriticalEmbedding.E n) 饾摌(鈩? CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) 鈭?height)
  (ratios : Fin 芦D禄.beforePulse 鈫?鈩? (rp rt strength A price 畏 渭 : 鈩?
  (B : M 脳 鈩?鈫?FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M 脳 鈩? => (1 : 鈩?) B)
  (q : Fin (Module.finrank 鈩?(Fin (4 * n) 鈫?FourEnergy 鈫扡[鈩漖 ReferenceAmbient n)) 鈫?鈩?
  (u : M 鈫?ReferenceAmbient n)

variable {b 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields}
variable {hh ratios rp rt strength A price 畏 渭 B spray q u}
variable (place : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f
  ((electedInnerDebit 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code 蠂 weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price 畏 u)

variable (width : Fin 芦D禄.beforePulse 鈫?Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : 鈭€ j 鈮?芦D禄.beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight)
    (actualGraphColumns (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight) f u (inventoryHeight 芦D禄 height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight 芦D禄 height) s) width
    (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight)
    (actualGraphColumns (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight) f u (inventoryHeight 芦D禄 height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight 芦D禄 height) s) width
    (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : 鈭€ i, ContMDiff 饾摌(鈩? CriticalEmbedding.E n) 饾摌(鈩? 鈩? 鈭?(raw i))
  (core : RetainedSite n (芦D禄.beforePulse + 1) 鈫?Set M)
  (copies : ClosedCopyPrograms 芦D禄.name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {芦喂禄 : Type*} [Fintype 芦喂禄] (atlas : BufferedScalarAtlas 芦喂禄 n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : 鈩?鈫?鈩? (h伪 : 鈭€ j, 0 < analytic j)
  (guard : 鈩? (hg : 0 < guard)
variable {atlas}
variable (U : PrefixChartCollars atlas 芦D禄.beforePulse)
variable {qFrame : 鈩晑 (names : Fin qFrame 鈮?Fin 芦D禄.beforePulse 鈯?(Unit 鈯?Fin ((2 * n - 1) - n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace 鈩?Str] [FiniteDimensional 鈩?Str]
  (material : Str 鈮冣倵[鈩漖 SymmetricSquare (CriticalEmbedding.E n))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 饾摌(鈩? Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank 鈩?(Fin (4 * n) 鈫?FourEnergy 鈫扡[鈩漖 Amb)) 鈫?鈩?
local notation "lower鈧? => materialPulseLower 4
local notation "upper鈧? => materialPulseUpper 4
local notation "order鈧? => (materialPulseInterval 4).2.1.le
local notation "radius鈧? => (fun (_ : OldLine n) (_ : M 脳 鈩? => (1 : 鈩?)
local notation "PhysicalSlow" => (M 脳 Icc lower鈧?upper鈧?
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius鈧?B (materialRawDecode q) y i
local notation "Site" => RetainedSite n (芦D禄.beforePulse + 1)
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit 芦D禄 raw z m 蟻 sf 胃 d ds e 未 C code
  蠂 weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight
local notation "member鈧? => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight 芦D禄 height
local notation "伪t" => (A * rt)
local notation "bCount" => 芦D禄.beforePulse
local notation "蠄" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit 蔚 ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Fout" =>
  terminalInstalledMap
    (electedFourierTable 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed order鈧?radius鈧?B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
            place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit 蔚 ratios rp rt strength)
    (fun x => terminalWeakReader ((inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) 芦D禄 (Hdebit 蔚 ratios rp rt strength) z m raw rawSmooth 蔚 蠄
      (electedFourierTable 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed order鈧?radius鈧?B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
                place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
          place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
          width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i)
      (paidHistoryStrength 芦D禄 蠂 strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
            place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns 芦D禄 h鈧?
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?)
      (criticalGraphCoordinates n h鈧?鈭?referenceGraph u height s) width
      (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1))
    terminalWidth 伪t strength
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow
    (terminalFourierChartData
      (electedFourierTable 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed order鈧?radius鈧?B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
                place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      ((atlas.chart i).symm : Model 鈫?M))
    (terminalDebitChartData (Hdebit 蔚 ratios rp rt strength) ((atlas.chart i).symm : Model 鈫?M))
    (fun y => (inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors ((atlas.chart i).symm y)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase k) j 鈭?((atlas.chart i).symm : Model 鈫?M))
    (fun j => paidHistoryStrength 芦D禄 蠂 strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
          place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
            place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j 鈭?((atlas.chart i).symm : Model 鈫?M))
    (historyMap (n := n) innerData
      (criticalHistoryColumns 芦D禄 h鈧?
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?)
      (criticalGraphCoordinates n h鈧?鈭?referenceGraph u height s) width
      (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1) 鈭?((atlas.chart i).symm : Model 鈫?M))
    (withRegisteredNativeInvoice (N := criticalDim n) 芦D禄 (Hdebit 蔚 ratios rp rt strength) z m raw 蔚 蠄
      ((atlas.chart i).symm : Model 鈫?M) win fund rad))
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" 蟿:arg t:arg => totalRatio 蟿 t
local notation "debit" held:arg 蟿:arg t:arg => Hdebit 蔚 (ord t) (pulseR t) (termR 蟿 t) held
local notation "recipe" held:arg => innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member鈧?
local notation "criticalF" u:arg => (criticalGraphCoordinates n h鈧?鈭?referenceGraph u height s)
local notation "桅" => solvedScalarFamily (nativeMeasuring 芦D禄) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m 芦D禄.name 蟻 胃 raw i x) 蔚
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 held weight weak fields u height s h鈧?
    (pl).smooth hh (pl).immersive (pl).door rooms names


section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace 鈩?Vg] [FiniteDimensional 鈩?Vg]
  {j鈧€:Vg鈮冣倵[鈩漖SymmetricSquare (CriticalEmbedding.E n)} {basis鈧€:Basis (Fin n) 鈩?(CriticalEmbedding.E n)} {met:Vg鈮僉[鈩漖StrongDual 鈩?Vg}
  {eb:Basis (Fin n) 鈩?(CriticalEmbedding.E n)} {chart:芦喂禄鈫扢} {r:鈩潁
  {laws:(i:芦喂禄)鈫抧ominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g (originalCutoffBody atlas chart i)鈫掆垁k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:芦喂禄)鈫抧ominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g (originalCutoffBody atlas chart i)鈫掆垁k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r} {未鈧?鈩潁 {未pos:0<未鈧亇 {未small:未鈧佲墹r}
  (anchors:book.Anchors 未鈧?未pos 未small)
  (seeds:OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
    place.smooth hh place.immersive place.door rooms names) (fund cap 蟿:鈩?
local notation "roomBase岫? a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "state岫? => PhysicalIterationState (n:=n) (M:=M)

/- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/

include hh rawSmooth in
/-- A single labelled Gaussian family supplies all correction stages on the
funded metric history. Each state uses its own finite partition for both bands. -/
def OriginalTwoBandDensityInstallation {tol:鈩潁 (samplingRadius:鈩? : Prop :=
    鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies samplingRadius,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹samplingRadius,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.PrepaidGaussianBounds 3 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
      (鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i)) 鈭?
      鈭?cap鈧?(0:鈩?,cap鈧傗墹1 鈭?OriginalTwoColumnSmoothing (q:=qFrame) g atlas j鈧€ tol cap鈧?鈭?
      鈭€shapeOrder:鈩?let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      鈭?L 伪 radius : 鈩?0<L 鈭?0<伪 鈭?0<radius 鈭?radius鈮? 鈭?radius鈮ap鈧?鈭?
      鈭€ room : 鈩?鈭€ positive : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩?鈫?鈩濃墺0,
      鈭?chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity 鈭?
      (鈭€ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) 鈭?
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       鈭€ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) 鈭?
      鈭?collar : PrefixChartCollars atlas bCount,
      鈭?rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),鈭?charge>(0:鈩?,
      鈭?quote:bank.WeakMaterialQuote tol physical 纬 scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1) (纬/2) scalar 鈭?
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      鈭?early>0,鈭€ parAt:(鈭€stage,PhysicalFeedbackParameters n stage),
      let par:=parAt 0
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
        (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
        (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
          (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.畏 (1+32) 螞 geometricEntry H max渭) 鈭?
      鈭?mc:鈩?鈭?mcPos:0<mc,mc鈮eometricEntry 鈭?mc鈮deEntry 鈭?WeightMetricAllowance g atlas mc 鈭?
      鈭€ request:鈩曗啋鈩?鈭€ req:鈭€ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h鈧€ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h鈧€ 鈭?h鈧€鈮equest 0 鈭?h鈧€鈮eometricEntry 鈭?h鈧€鈮deEntry 鈭?
          鈭€ budget:鈩曗啋鈩?budget 0=initial 0 鈫?
            installedQuarticAmplitude atlas chosen budget room positive=h鈧€ 鈭?
            鈭€ amplitude:鈩?0<amplitude鈫抋mplitude鈮?installedQuarticAmplitude atlas chosen budget room positive 鈫?
              amplitude鈮eometricEntry 鈭?amplitude鈮deEntry 鈭?
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.尾+par.畏)鈮?/2) 鈭?鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
          鈭?axisPrice>(0:鈩?,鈭?initialPrice鈮?2:鈩?,鈭?upper : 鈩?鈭?lower>0,鈭?stages>0,鈭?column>0,鈭?fund>0,鈭?hist : 芦喂禄 鈫?HistoryPrices,
          鈭?fees : 芦喂禄 鈫?FundedShapeCaps,鈭?bill鈮?0:鈩?,
          鈭?H>0,鈭?max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
            (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.畏
            (1+32) 螞 geometricEntry H max渭 鈭?
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            鈭?渭pos:0<A*totalRatio 蟿 t,鈭?渭one:A*totalRatio 蟿 t鈮?,A*totalRatio 蟿 t鈮ax渭 鈭?
            quote.DensityWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt 渭pos 渭one initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
    {tol:鈩潁 (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (metricPos:鈭€Q:Vg,Q鈮?鈫?<met Q Q) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (mass:鈭€i l k,0<laws i l k (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (rad:鈩? (geom:ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot:OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B refImm q)
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : OriginalTwoBandDensityInstallation (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,serve鉄?=
    OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,limit,hL,h伪,hl,leOne,leSmooth,select鉄?=serve shapeOrder
  refine 鉄↙,伪,limit,hL,h伪,hl,leOne,leSmooth,?_鉄?
  intro guard hg roomFit comparison velocity
  obtain 鉄╟hosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,entries鉄?=
    select guard hg roomFit comparison velocity
  refine 鉄╟hosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,?_鉄?
  intro parAt par entry
  obtain 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=entries par
  refine 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_鉄?
  intro request hp initial paid G h鈧€
  obtain 鉄╪umeric,minHeld,one,chooseHeld鉄?=respond request hp
  refine 鉄╪umeric,minHeld,one,?_鉄?
  intro held large
  obtain 鉄╝xis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,max渭,hmax渭,firstBand,chooseRatio鉄?=chooseHeld held large
  refine 鉄╝xis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,max渭,hmax渭,firstBand,?_鉄?
  intro ratio hr amplitude ha
  obtain 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick鉄?=chooseRatio ratio hr amplitude ha
  refine 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_鉄?
  intro A鈧?hA鈧?
  obtain 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,windows鉄?=pick A鈧?hA鈧?
  refine 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,?_鉄?
  exact quote.density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=A鈧?
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt 渭pos 渭one initial paid guard hg L 伪 axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices numeric.2.2.2.1 windows


include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_two_band_density
    (positive : 鈭€ v:Vg,v鈮?鈫?<met v v)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:鈭€ i y,|atlas.cutoff i y|鈮?)
    (switch:鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged:鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (layer:鈭€ i,tsupport (d i)鈯唅nterior {x | 蠂 i x=1} 鈭?tsupport (蠂 i)鈯唅nterior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚
      (solvedScalarFamily (nativeMeasuring 芦D禄) ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m 芦D禄.name 蟻 胃 raw i x) 蔚))
    (hn:100鈮) (hz:z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (prices:GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis鈧€) (芦D禄:=芦D禄)
      (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃) (d:=d) (ds:=ds) (蔚:=蔚) (未:=未)
      (C:=C) (code:=code) (g:=g) (g鈧€:=g鈧€) (h鈧?=h鈧? (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (蠂:=蠂) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j鈧€ chart charts imm) :
    鈭?B' : M脳鈩濃啋Arr,
    鈭?live : NativePhysicalSprayAt 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f:=f) order鈧?radius鈧?B',
    鈭?p鈭圡etric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code order鈧?radius鈧?B' imm p 鈭?
      OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      (鈭€ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) 鈭?
      OriginalGaussianReads (芦D禄:=芦D禄) (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃)
        (d:=d) (ds:=ds) (蔚:=蔚) (未:=未) (C:=C) (code:=code) (seed:=seed) (蠂:=蠂)
        (weight:=weight) (weak:=weak) (fields:=fields) live p 鈭?
      MaterialPairRegular z (f:=f) order鈧?radius鈧?B' p 鈭?
      OriginalSignedComplexCharts basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      鈭?radius>0,鈭?tolerance:鈩?鈭?hTol:0<tolerance,tolerance鈮adius 鈭?
      OriginalAllStageQuotedGaussianSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalTwoBandDensityInstallation (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄˙',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_鉄?=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices


/-- The shared physical Gaussian table with the full observation grade,
the preselected Taylor cutoff and the uniform exponent for both bands. -/
def OriginalFixedFlightDensityInstallation {tol:鈩潁 (samplingRadius:鈩? : Prop :=
    鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies samplingRadius,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹samplingRadius,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.PrepaidGaussianBounds 3 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
      (鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i)) 鈭?
      鈭?cap鈧?(0:鈩?,cap鈧傗墹1 鈭?OriginalTwoColumnSmoothing (q:=qFrame) g atlas j鈧€ tol cap鈧?鈭?
      鈭€shapeOrder:鈩?let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      鈭?L 伪 radius : 鈩?0<L 鈭?0<伪 鈭?0<radius 鈭?radius鈮? 鈭?radius鈮ap鈧?鈭?
      鈭€ room : 鈩?鈭€ positive : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩?鈫?鈩濃墺0,
      鈭?chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity 鈭?
      (鈭€ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) 鈭?
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       鈭€ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) 鈭?
      鈭?collar : PrefixChartCollars atlas bCount,
      鈭?rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),鈭?charge>(0:鈩?,
      鈭?quote:bank.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      bank.AllStageMaterialLaw (max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1) (纬/2) scalar 鈭?
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5鈮 鈭?max 1 (J+513)+1鈮uarticFeedbackOrder (chosen.block 1).grade depth 鈭?
      鈭?early>0,鈭€ parAt:鈭€stage,PhysicalFeedbackParameters n stage,
      let par:=parAt 0
      鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      鈭?taylorEntry>0,taylorEntry鈮? 鈭?
        (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
          let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩? 鈭?
          quote.initialPositivePrimaryFee geometry par p N*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩? 鈭?
          Real.sqrt (h^x)鈮) 鈭?
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
        (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
        (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
          (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.畏 (1+32) 螞 geometricEntry H max渭) 鈭?
      鈭?mc:鈩?鈭?mcPos:0<mc,mc鈮eometricEntry 鈭?mc鈮deEntry 鈭?WeightMetricAllowance g atlas mc 鈭?
      鈭€ request:鈩曗啋鈩?鈭€ req:鈭€ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h鈧€ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h鈧€ 鈭?h鈧€鈮equest 0 鈭?h鈧€鈮eometricEntry 鈭?h鈧€鈮deEntry 鈭?
          鈭€ budget:鈩曗啋鈩?budget 0=initial 0 鈫?
            installedQuarticAmplitude atlas chosen budget room positive=h鈧€ 鈭?
            鈭€ amplitude:鈩?0<amplitude鈫抋mplitude鈮?installedQuarticAmplitude atlas chosen budget room positive 鈫?
              amplitude鈮eometricEntry 鈭?amplitude鈮deEntry 鈭?
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.尾+par.畏)鈮?/2) 鈭?鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
          鈭?axisPrice>(0:鈩?,鈭?initialPrice鈮?2:鈩?,鈭?upper : 鈩?鈭?lower>0,鈭?stages>0,鈭?column>0,鈭?fund>0,鈭?hist : 芦喂禄 鈫?HistoryPrices,
          鈭?fees : 芦喂禄 鈫?FundedShapeCaps,鈭?bill鈮?0:鈩?,
          鈭?H>0,鈭?max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
            (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.畏
            (1+32) 螞 geometricEntry H max渭 鈭?
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            鈭?渭pos:0<A*totalRatio 蟿 t,鈭?渭one:A*totalRatio 蟿 t鈮?,A*totalRatio 蟿 t鈮ax渭 鈭?
            quote.DensityWindowsWithOrders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt (fun k=>blockExponent k/640-(parAt k).尾) 渭pos 渭one initial hp room positive
                L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation
    {tol:鈩潁 (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (metricPos:鈭€Q:Vg,Q鈮?鈫?<met Q Q) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (mass:鈭€i l k,0<laws i l k (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (rad:鈩? (geom:ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot:OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B refImm q)
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : OriginalFixedFlightDensityInstallation (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,serve鉄?=
    OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,limit,hL,h伪,hl,leOne,leSmooth,select鉄?=serve shapeOrder
  refine 鉄↙,伪,limit,hL,h伪,hl,leOne,leSmooth,?_鉄?
  intro guard hg roomFit comparison velocity
  obtain 鉄╟hosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries鉄?=
    select guard hg roomFit comparison velocity
  refine 鉄╟hosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_鉄?
  intro parAt par K eps hK heps
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.initialPositivePrimaryFee geometry par p N
  obtain 鉄╰aylor,hTaylor,taylorOne,ratios,first鉄?=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one)
  refine 鉄╰aylor,hTaylor,taylorOne,?_,?_鉄?
  路 intro h hh used x band w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0鈮?Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:鈩?
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1鈮alibrated:=le_max_left _ _
    have size:(Real.sqrt (h^x)/w)^(p+1)鈮?:=calc
      _鈮ax K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _鈮in eps 1*h^(9/8:鈩?:=spent
      _鈮?:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w鈮?:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow鈧€ larger (Nat.succ_ne_zero p))
    exact 鉄?mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio鉄?
  intro entry
  obtain 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=first
  refine 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_鉄?
  intro request hp initial paid G h鈧€
  obtain 鉄╪umeric,minHeld,one,chooseHeld鉄?=respond request hp
  refine 鉄╪umeric,minHeld,one,?_鉄?
  intro held large
  obtain 鉄╝xis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,max渭,hmax渭,firstBand,chooseRatio鉄?=chooseHeld held large
  refine 鉄╝xis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,max渭,hmax渭,firstBand,?_鉄?
  intro ratio hr amplitude ha
  obtain 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick鉄?=chooseRatio ratio hr amplitude ha
  refine 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_鉄?
  intro A鈧?hA鈧?
  obtain 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,windows鉄?=pick A鈧?hA鈧?
  refine 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,?_鉄?
  exact quote.density_windows_with_orders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=A鈧?
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>blockExponent k/640-(parAt k).尾)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    渭pos 渭one initial paid guard hg L 伪 axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _)) windows

include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_fixed_flight_density
    (positive : 鈭€ v:Vg,v鈮?鈫?<met v v)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:鈭€ i y,|atlas.cutoff i y|鈮?)
    (switch:鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged:鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (layer:鈭€ i,tsupport (d i)鈯唅nterior {x | 蠂 i x=1} 鈭?tsupport (蠂 i)鈯唅nterior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚
      (solvedScalarFamily (nativeMeasuring 芦D禄) ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m 芦D禄.name 蟻 胃 raw i x) 蔚))
    (hn:100鈮) (hz:z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (prices:GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis鈧€) (芦D禄:=芦D禄)
      (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃) (d:=d) (ds:=ds) (蔚:=蔚) (未:=未)
      (C:=C) (code:=code) (g:=g) (g鈧€:=g鈧€) (h鈧?=h鈧? (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (蠂:=蠂) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j鈧€ chart charts imm) :
    鈭?B' : M脳鈩濃啋Arr,
    鈭?live : NativePhysicalSprayAt 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f:=f) order鈧?radius鈧?B',
    鈭?p鈭圡etric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code order鈧?radius鈧?B' imm p 鈭?
      OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      (鈭€ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) 鈭?
      OriginalGaussianReads (芦D禄:=芦D禄) (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃)
        (d:=d) (ds:=ds) (蔚:=蔚) (未:=未) (C:=C) (code:=code) (seed:=seed) (蠂:=蠂)
        (weight:=weight) (weak:=weak) (fields:=fields) live p 鈭?
      MaterialPairRegular z (f:=f) order鈧?radius鈧?B' p 鈭?
      OriginalSignedComplexCharts basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      鈭?radius>0,鈭?tolerance:鈩?鈭?hTol:0<tolerance,tolerance鈮adius 鈭?
      OriginalAllStageQuotedGaussianSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalFixedFlightDensityInstallation (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄˙',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_鉄?=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices


/-- The angular and material derivatives of the same Gaussian book share a price for all
spatial orders at or below the prescribed observer order. -/
theorem OriginalTerminalTemplates.Anchors.fixed_moment_jet_costs (cash:anchors.PrepaidGaussianBounds 3)
    (degree observer:鈩曗啋鈩? :
    鈭?coord:鈩?1鈮oord 鈭?
      (鈭€k鈮も垜i:芦喂禄,Fintype.card (anchors.Label i true),鈭€arity:Fin k鈫掆剷,(鈭€j,arity j鈮nchors.momentArityBound) 鈫?
        鈥?nativeMomentEuclidean arity).toContinuousLinearMap鈥栤墹coord 鈭?鈥?nativeMomentEuclidean arity).symm.toContinuousLinearMap鈥栤墹coord) 鈭?
    鈭?cost:鈩曗啋鈩?鈭€k,0<cost k 鈭?鈭€m鈮bserver k,book.GaussianJets 未鈧?3 (degree k+1+m) (cost k) := by
  classical
  obtain 鉄╞ound,one,coordinates鉄?=finite_native_moment_coordinate_price
    (鈭慽:芦喂禄,Fintype.card (anchors.Label i true)) anchors.momentArityBound
  obtain 鉄╛,_,_,_,_,_,_,_,_,_,_,jets鉄?=cash
  choose cost positive paid using fun k=>jets (degree k+1+observer k)
  refine 鉄╞ound,one,coordinates,cost,?_鉄?
  intro k
  refine 鉄╬ositive k,?_鉄?
  intro m hm i side address stem move row jet close frame hf angle ha 胃 inside j hj
  exact paid k i side address stem move row jet close frame hf angle ha 胃 inside j (hj.trans (Nat.add_le_add_left hm _))

theorem OriginalRadialRoomTrace.arity_le
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R) (j:Fin R.packet.count) :
    R.packet.arity j鈮nchors.momentArityBound+1 := by
  obtain 鉄▂,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,_鉄?=trace
  obtain 鉄╧,rfl鉄?=labels.surjective j
  rw [(layout k).1]
  exact Nat.succ_le_succ (menu.arity_le anchors hx stamp ker frame k)

def OriginalTerminalTemplates.Anchors.RadialAngularInventory
    (degree observer:鈩曗啋鈩? (coord:鈩? (cost:鈩曗啋鈩? : Prop :=
    1鈮oord 鈭?
      (鈭€c鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true),鈭€v:Fin c鈫掆剷,
        (鈭€j,v j鈮nchors.momentArityBound+1)鈫掆€?nativeMomentEuclidean v).toContinuousLinearMap鈥栤墹coord 鈭?
        鈥?nativeMomentEuclidean v).symm.toContinuousLinearMap鈥栤墹coord) 鈭?
      (鈭€k,1鈮ost k) 鈭?鈭€k (i:芦喂禄) (site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M) (xm:M) (a:鈩?
        (R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
          (nativeRadialBodies (bodies i)) a xm),
        OriginalRadialRoomTrace (未鈧?=未鈧? anchors R 鈫?
        (鈭€l s,nativeSamplingUnitBall s鈯哹odies i l s) 鈫?
        鈭€m鈮bserver k,R.packet.FrozenAngularJets (degree k+1+m) (cost k)

/-- The angular derivatives of the radial field are priced before choosing a room.
The coordinate comparison includes the additional radial variable in every sheet. -/
theorem OriginalTerminalTemplates.Anchors.radial_moment_jet_costs
    (cash:anchors.PrepaidGaussianBounds 3) (degree observer:鈩曗啋鈩? :
    鈭僣oord:鈩?鈭僣ost:鈩曗啋鈩?anchors.RadialAngularInventory degree observer coord cost := by
  classical
  obtain 鉄╟oord,one,coordinates鉄?=finite_native_moment_coordinate_price
    (鈭憃:芦喂禄,Fintype.card (anchors.Label o true)) (anchors.momentArityBound+1)
  obtain 鉄╛,_,_,base,baseline鉄?=anchors.fixed_moment_jet_costs cash degree observer
  let orders:=fun k=>degree k+1+observer k
  let cost:=fun k=>max 1 (radialMaterialJointFee n (orders k) r (base k) (base k))
  refine 鉄╟oord,cost,one,coordinates,fun k=>le_max_left _ _,?_鉄?
  intro k i site xm a R trace body m hm
  obtain 鉄▂,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,original,_鉄?=trace
  have count:P.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true):=menu.count_uniform anchors hx stamp ker frame
  have co:=coordinates P.count count P.arity (fun j=>
    (menu.arity_le anchors hx stamp ker frame j).trans (Nat.le_succ _))
  have charged:=original (degree k) (observer k) (base k) coord (baseline k).1.le
    ((baseline k).2 (observer k) le_rfl) one co.1 co.2 (fun j=>body (P.sheet j) (P.arity j))
  intro label center atCenter
  obtain 鉄║,oU,sm,atAngle鉄?=charged label center atCenter
  refine 鉄║,oU,sm,?_鉄?
  intro 胃 s hs
  obtain 鉄╥nside,fees鉄?=atAngle 胃 s hs
  exact 鉄╥nside,fun j hj=>(fees j (hj.trans (Nat.add_le_add_left hm _))).trans (le_max_right _ _)鉄?

theorem exists_fixed_moment_pair_entry {L鈧€:Type*} [Fintype L鈧€] (base:BufferedScalarAtlas L鈧€ n M)
    (geometry:MixedPriceGeometry base) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N degree count:鈩? (radius rate value mass cost coord:鈩? (positive:0<rate) (rr:0鈮adius)
    (fees:鈩曗啋鈩澝椻劃) (tolerance:鈩? (ht:0<tolerance) (gap:(9/8:鈩?<((degree+1:鈩?:鈩?*par.尾) :
    鈭?cap>0,cap鈮? 鈭?鈭€h:鈩?0<h鈫抙鈮ap鈫?
      (radius*h^par.尾)^(degree+1)*physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
        鈮olerance*h^(9/8:鈩? 鈭?
      鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
        Real.sqrt (h^x)鈮?1+32:鈩?*h^(blockExponent stage/2-blockExponent stage/640)/128 := by
  let price:=physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
  have nn:0鈮rice:=zero_le_one.trans (le_max_left _ _)
  obtain 鉄╝,ap,ao,angular鉄?=angular_moment_entry degree rr nn ht gap
  obtain 鉄╞,bp,_,width鉄?=exists_fixed_positive_primary_entry n stage par 1 1 le_rfl zero_lt_one
  refine 鉄╩in a b,lt_min ap bp,(min_le_left _ _).trans ao,?_鉄?
  intro h hp small
  exact 鉄?mul_comm _ _).le.trans (angular h hp (small.trans (min_le_left _ _))),
    fun x band=>(width h hp (small.trans (min_le_right _ _)) x band).2鉄?

section CanonicalRadialMomentPrices

local notation "originalMomentMarks" i:arg =>
  nominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g (originalCutoffBody atlas chart i)

variable {canonicalBook:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g)
    (spray:=spray) (fields:=fields) j鈧€ basis鈧€ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ _ k=>nativeSamplingUnitBall k) r}
  {bank:canonicalBook.Anchors 未鈧?未pos 未small}

theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.observer_estimate
    {degree observer:鈩曗啋鈩晑 {coord:鈩潁 {angleCost:鈩曗啋鈩潁
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {own:M鈫捖孤粆 {stage:鈩晑
    (par:PhysicalFeedbackParameters n stage) {h:鈩潁 (hp:0<h)
    {R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j鈧€ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.尾) xm}
    (E鈧€:ReachedGaussianPartition R) (order p J slots:鈩? (fit:p鈮) (scalar:鈩?
    (rate value mass:鈩? (positive:0<rate) (蔚obs:鈩? (fees:鈩曗啋鈩澝椻劃)
    (counted:鈭€xm:M,(R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (bank.Label o true))
    (trace:鈭€xm:M,OriginalRadialRoomTrace (未鈧?=未鈧? bank (R xm))
    (values:鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
      (R xm).packet.PolynomialGaussianBounds (r*h^par.尾) rate value 鈭?
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮ass 鈭?
      鈭€a,((R xm).packet.density a:鈩?鈮ass)
    (w:{s:鈩?/0<s}) (bumps:E鈧€.PhysicalBumps R w) (siteSmall:(site.scale:鈩?鈮?) (one:(w:鈩?鈮?)
    (sources:鈭€k鈮,鈭€i:鈫鈧€.labels,鈭€a,WeightedJetBound (J-k) w (E鈧€.equation R i).domain
      (fun z=>(w:鈩?^k 鈥?(E鈧€.sharedTargets R order scalar k).densityRead R E鈧€ order k scalar i a z) (fees k).2)
    (x:鈩? (band:x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾)
    (admitted:鈭€i a,E鈧€.admitsBand R order par x h i a)
    (floor:鈭€i:鈫鈧€.labels,鈭€a,鈭€z:(E鈧€.equation R i).domain,
      let G:=E鈧€.gaussian R order i
      (1/2:鈩?鈮も垜k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E鈧€.sharedTargets R order scalar k.val).intensities R E鈧€ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)鈮?w:鈩?) (step:{s:鈩?/0<s}) (fine:(step:鈩?鈮eal.sqrt (h^x))
    (arity:鈭€i:鈫鈧€.labels,Fin (R i.val).packet.count鈫掆剷)
    (layout:鈭€i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:鈭€i:鈫鈧€.labels,Fin (Fintype.card (E鈧€.chargedGridIndex R i step))鈫?
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.尾)^(degree stage+1)*physicalMomentPairFee site.atlas
      鉄╯ite.window,site.closed,site.inside鉄?p (observer stage) (degree stage)
      (鈭憃:芦喂禄,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      鈮の祇bs*h^(9/8:鈩?) :
    let wd:=Real.sqrt (h^x)
    let 未obs:{t:鈩?/0<t}:=鉄╤^x,Real.rpow_pos_of_pos hp _鉄?
    let prim:=fun i:鈫鈧€.labels=>E鈧€.chargedGridPrimary R order p scalar par band i wd step
    let atoms:=fun i l=>E鈧€.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    鈭€o:芦喂禄,let ob:=site.chart o
      let sample:=fun z=>鈭慽:鈫鈧€.labels,鈭憀,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>鈭慽:鈫鈧€.labels,E鈧€.chargedGridObserverMean R order p scalar par band i wd step ob z
      WeightedJetBound (observer stage) 未obs (CenteredGaussianMenu.sourceInterior site o)
        (sample-grid) (蔚obs*h^(9/8:鈩?) := by
  classical
  let count:=鈭憃:芦喂禄,Fintype.card (bank.Label o true)
  have coords (i:鈫鈧€.labels) :=
    inventory.2.1 _ (counted i.val) (fun j=>arity i j+1)
      (fun j=>(congrFun (layout i).symm j).le.trans (OriginalRadialRoomTrace.arity_le (anchors:=bank) (trace i.val) j))
  have charged (i:鈫鈧€.labels) (k:鈩? (hk:k鈮bserver stage) :=
    inventory.2.2.2 stage (own i.val) site i.val (r*h^par.尾) (R i.val) (trace i.val)
      (fun _ _=>Subset.rfl) k hk
  have rad:0鈮*h^par.尾:=mul_nonneg (未pos.le.trans 未small) (Real.rpow_nonneg hp.le _)
  have output:=E鈧€.radial_site_moment_observer_error R order p (observer stage) J (degree stage) slots count fit scalar par band hp
    rate value mass (angleCost stage) coord positive rad (fun i=>counted i.val)
    (fun i=>(values i.val).1) (fun i=>(values i.val).2.1)
    (fun i=>(values i.val).2.2.1) (fun i a=>(values i.val).2.2.2 a)
    arity layout charged inventory.1 (fun i=>(coords i).1) (fun i=>(coords i).2)
    w bumps siteSmall step within one fine admitted fees (fun i a k hk=>sources k (hk.trans fit) i a)
    (fun i a z=>by rw [E鈧€.actualStrength_eq R order p scalar i a _ z]; exact floor i a z) packets
  dsimp only
  intro o
  have bound:=output o
  refine 鉄╞ound.1,?_鉄?
  intro k hk z hz
  apply (bound.2 k hk z hz).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rad _)
  change physicalMomentObserverFee site.atlas 鉄╯ite.window,site.closed,site.inside鉄?p
    (observer stage) (degree stage) count rate value (2*par.尾/x) mass (angleCost stage) coord
    positive (physical_band_radius par band).1 fees鈮
  unfold physicalMomentPairFee
  rcases band with eq|eq <;> subst x
  路 exact (le_max_left _ _).trans (le_max_right _ _)
  路 exact (le_max_right _ _).trans (le_max_right _ _)

/-- The full physical and placed-strain errors for the actual registered nodal diagonal. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.primary_return_on_registered_atoms
    {degree observer:鈩曗啋鈩晑 {coord:鈩潁 {angleCost:鈩曗啋鈩潁
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {own:M鈫捖孤粆 {stage:鈩晑
    (par:PhysicalFeedbackParameters n stage) {h:鈩潁 (hp:0<h)
    {R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j鈧€ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.尾) xm}
    (E鈧€:ReachedGaussianPartition R) (order p J slots:鈩? (shape:observer stage+p+5鈮) (scalar:鈩?
    (rate value mass:鈩? (positive:0<rate) (蔚obs:鈩? (fees:鈩曗啋鈩澝椻劃)
    (counted:鈭€xm:M,(R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (bank.Label o true))
    (trace:鈭€xm:M,OriginalRadialRoomTrace (未鈧?=未鈧? bank (R xm))
    (values:鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
      (R xm).packet.PolynomialGaussianBounds (r*h^par.尾) rate value 鈭?
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮ass 鈭?
      鈭€a,((R xm).packet.density a:鈩?鈮ass)
    (w:{s:鈩?/0<s}) (bumps:E鈧€.PhysicalBumps R w) (siteSmall:(site.scale:鈩?鈮?) (one:(w:鈩?鈮?)
    (sources:鈭€k鈮,鈭€i:鈫鈧€.labels,鈭€a,WeightedJetBound (J-k) w (E鈧€.equation R i).domain
      (fun z=>(w:鈩?^k 鈥?(E鈧€.sharedTargets R order scalar k).densityRead R E鈧€ order k scalar i a z) (fees k).2)
    (x:鈩? (band:x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾)
    (admitted:鈭€i a,E鈧€.admitsBand R order par x h i a)
    (floor:鈭€i:鈫鈧€.labels,鈭€a,鈭€z:(E鈧€.equation R i).domain,
      let G:=E鈧€.gaussian R order i
      (1/2:鈩?鈮も垜k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E鈧€.sharedTargets R order scalar k.val).intensities R E鈧€ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)鈮?w:鈩?) (step:{s:鈩?/0<s}) (mesh:(step:鈩?=Real.sqrt (h^x)*h^par.尾)
    (arity:鈭€i:鈫鈧€.labels,Fin (R i.val).packet.count鈫掆剷)
    (layout:鈭€i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:鈭€i:鈫鈧€.labels,Fin (Fintype.card (E鈧€.chargedGridIndex R i step))鈫?
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.尾)^(degree stage+1)*physicalMomentPairFee site.atlas
      鉄╯ite.window,site.closed,site.inside鉄?p (observer stage) (degree stage)
      (鈭憃:芦喂禄,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      鈮の祇bs*h^(9/8:鈩?)
    (joint:鈩? (gaussian:鈭€i:鈫鈧€.labels,鈭€Z鈯?R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J w Z joint)
    (massOne:1鈮ass) (hOne:h鈮?)
    (scale:(w:鈩?=(1+32:鈩?*h^(blockExponent stage/2-blockExponent stage/640)/128)
    (charts:鈭€i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:鈭€i,originalCutoffBody site.atlas chart i鈯唅nterior (site.window i))
    (spatial:let count:=鈭慽:芦喂禄,Fintype.card (bank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=鉄╯ite.window,site.closed,site.inside鉄?
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p (observer stage) count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p (observer stage) (fixedPrimaryMeshOrder par p) count par
        mass joint rate value positive (fun k=>(fees k).2)
      (cont+2*grid)*(Real.sqrt (h^x)/(w:鈩?)^(p+1)鈮の祇bs*h^(9/8:鈩?) :
    let d:=Real.sqrt (h^x)
    let prim:=fun i:鈫鈧€.labels=>E鈧€.chargedGridPrimary R order p scalar par band i d step
    let atoms:=fun i l=>E鈧€.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    鈭€o:芦喂禄,let ob:=site.chart o
      let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
      let sampled:=fun z=>鈭慽:鈫鈧€.labels,鈭憀,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
      鈭€z鈭坰ite.obs o,鈭€k鈮bserver stage,鈭€u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((2*蔚obs*h^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) 鈭?
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((蔚obs*h^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) := by
  classical
  intro d prim atoms
  let count:=鈭慽:芦喂禄,Fintype.card (bank.Label i true)
  let geometry:MixedPriceGeometry site.atlas:=鉄╯ite.window,site.closed,site.inside鉄?
  let orderMesh:=fixedPrimaryMeshOrder par p
  let cont:=physicalPositivePrimaryPairFee site.atlas geometry p (observer stage) count par mass joint rate
    value positive (fun j=>(fees j).2)
  let grid:=physicalFrozenGridPairFee site.atlas geometry p (observer stage) orderMesh count par
    mass joint rate value positive (fun j=>(fees j).2)
  let material:=(d/(w:鈩?)^(p+1)
  let lattice:=((step:鈩?/d)^orderMesh
  have gridPos:0鈮rid:=zero_le_one.trans (le_max_left _ _)
  have contPos:0鈮ont:=zero_le_one.trans (le_max_left _ _)
  have first:(cont+2*grid)*(d/((1+32:鈩?*h^(blockExponent stage/2-blockExponent stage/640)/128))^(p+1)
      鈮の祇bs*h^(9/8:鈩?:=by rw [鈫恠cale]; exact spatial
  have costs:=fixed_primary_spatial_budget par p cont grid 蔚obs gridPos hp hOne band first
  dsimp only at costs
  rw [鈫恠cale,鈫恗esh] at costs
  have fine:(step:鈩?鈮:=costs.2.1
  have both:material*cont+(material+lattice)*grid鈮の祇bs*h^(9/8:鈩?:=costs.2.2.2
  have matPos:0鈮aterial:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
  have meshPos:0鈮attice:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
  have left:(material+lattice)*grid+蔚obs*h^(9/8:鈩?鈮?*蔚obs*h^(9/8:鈩?:=by
    nlinarith only [both,mul_nonneg matPos contPos]
  have right:cont*material鈮の祇bs*h^(9/8:鈩?:=by
    nlinarith only [both,mul_nonneg (add_nonneg matPos meshPos) gridPos]
  have fit:p鈮:=by omega
  have angle:=inventory.observer_estimate (bank:=bank) par hp E鈧€ order p J slots fit scalar rate value mass
    positive 蔚obs fees counted trace values w bumps siteSmall one sources x band admitted floor within
    step fine arity layout packets reserve
  have components:=E鈧€.charged_grid_component_jets_of_site_atoms R order p (observer stage) J orderMesh
    shape scalar count (fun i=>counted i.val) (fun i=>(values i.val).1) par band hp rate value positive
    (fun i=>(values i.val).2.1) w one bumps siteSmall mass joint massOne (fun j=>(fees j).2) step
    (2*蔚obs) 蔚obs (蔚obs*h^(9/8:鈩?) left right (fun i=>(values i.val).2.2.1)
    (fun i a=>(values i.val).2.2.2 a) gaussian (fun i j hj=>sources j (hj.trans fit) i)
    admitted within fine floor atoms
  have obs (o:芦喂禄):site.obs o鈯咰enteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charts cover o
  have jets:=components (fun o z hz k hk=>(angle o).2 k hk z (obs o hz))
  intro o ob physical sampled leading z hz k hk u v
  exact jets o z hz (obs o hz) k hk u v

end CanonicalRadialMomentPrices

/-- Both bands read the same finite radial moment rule. The Gaussian value and all
density coefficients in this price come from the augmented source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageMomentFee
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N J degree:鈩? (slow joint angular coord:鈩? : 鈩?:=
  let count:=鈭憃:芦喂禄,Fintype.card (anchors.Label o true)
  physicalMomentPairFee atlas geometry p N degree count par quote.位
    (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee angular coord
    quote.numbers.2.2.2.2.2.2.2.2.1 (quote.radialStageSourceFees geometry stage J slow joint)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_stage_moment_entry
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N J degree:鈩? (slow joint angular coord:鈩? (eps:鈩? (positive:0<eps) :
    鈭僣ap>0,cap鈮? 鈭?((9/8:鈩?<((degree+1:鈩?:鈩?*par.尾 鈫?鈭€h:鈩?0<h鈫抙鈮ap鈫?
      (r*h^par.尾)^(degree+1)*quote.radialStageMomentFee geometry par p N J degree slow joint angular coord
        鈮ps*h^(9/8:鈩? 鈭?鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          Real.sqrt (h^x)鈮?1+32:鈩?*h^(blockExponent stage/2-blockExponent stage/640)/128) := by
  classical
  by_cases gap:(9/8:鈩?<((degree+1:鈩?:鈩?*par.尾
  路 obtain 鉄╟ap,hcap,one,paid鉄?=exists_fixed_moment_pair_entry atlas geometry par p N degree
      (鈭憃:芦喂禄,Fintype.card (anchors.Label o true)) r quote.位 (radialMaterialValueFee n r quote.gaussianValue)
      anchors.productMassFee angular coord quote.numbers.2.2.2.2.2.2.2.2.1 (未pos.le.trans 未small)
      (quote.radialStageSourceFees geometry stage J slow joint) eps positive gap
    exact 鉄╟ap,hcap,one,fun _=>paid鉄?
  路 exact 鉄?,zero_lt_one,le_rfl,fun h=>False.elim (gap h)鉄?

/-- Spatial lattice and continuum prices for the actual dilated Gaussian menu. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialSpatialSourcePrice
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N J:鈩? (slow joint:鈩? : 鈩?:=
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let value:=radialMaterialValueFee n r quote.gaussianValue
  let gaussian:=radialMaterialJointFee n J r quote.gaussianValue joint
  let prices:=quote.radialStageSourceFees geometry stage J slow joint
  let hp:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  physicalPositivePrimaryPairFee atlas geometry p N count par anchors.productMassFee gaussian quote.位 value
      hp (fun k=>(prices k).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      anchors.productMassFee gaussian quote.位 value hp (fun k=>(prices k).2)

/-- A single numerical receipt pays the angular, spatial and width estimates for both physical bands. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialPrimaryBudget
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N J degree:鈩? (slow joint angular coord eps h:鈩? : Prop :=
  (r*h^par.尾)^(degree+1)*quote.radialStageMomentFee geometry par p N J degree slow joint angular coord
    鈮ps*h^(9/8:鈩? 鈭?
  鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
    let w:=(1+32:鈩?*h^(blockExponent stage/2-blockExponent stage/640)/128
    let d:=Real.sqrt (h^x)
    quote.radialSpatialSourcePrice geometry par p N J slow joint*(d/w)^(p+1)鈮ps*h^(9/8:鈩? 鈭?d鈮

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_primary_moment_entry
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (N J degree:鈩? (slow joint angular coord eps:鈩? (positive:0<eps) :
    let p:=nativeGridFeedbackDepth n stage-520
    鈭僣ap>0,cap鈮? 鈭?((9/8:鈩?<((degree+1:鈩?:鈩?*par.尾 鈫?鈭€h:鈩?0<h鈫抙鈮ap鈫?
      quote.RadialPrimaryBudget geometry par p N J degree slow joint angular coord eps h) := by
  intro p
  let K:=quote.radialSpatialSourcePrice geometry par p N J slow joint
  have one:1鈮:=by
    dsimp only [K,OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialSpatialSourcePrice]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))
  obtain 鉄╯pace,hspace,_,spend鉄?=exists_fixed_positive_primary_entry n stage par K eps one positive
  obtain 鉄╝ngle,hangle,small,marks鉄?=quote.radial_stage_moment_entry geometry par p N J degree
    slow joint angular coord eps positive
  refine 鉄╩in space angle,lt_min hspace hangle,(min_le_right _ _).trans small,?_鉄?
  intro gap h hp paid
  refine 鉄?marks gap h hp (paid.trans (min_le_right _ _))).1,?_鉄?
  exact spend h hp (paid.trans (min_le_left _ _))


/-- The initial angular cap is fixed by the quoted density table and Gaussian derivative
prices before choosing the held strength, correction request or installed map. -/
noncomputable def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:鈩曗啋鈩? (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:鈩? (ht:0<tolerance) (gap:(9/8:鈩?<((degree 0+1:鈩?:鈩?*par.尾) : 鈩?:=
  let buy:=anchors.fixed_moment_jet_costs cash degree observer
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let hp:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  min (originalChargedMeshCap atlas geometry 0)
    (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0) (degree 0) count
    r quote.位 quote.gaussianValue anchors.productMassFee (buy.choose_spec.2.2.choose 0) buy.choose hp
    (未pos.le.trans 未small) (quote.solvedSourceFees geometry) tolerance ht gap).choose

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_pos
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:鈩曗啋鈩? (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:鈩? (ht:0<tolerance) (gap:(9/8:鈩?<((degree 0+1:鈩?:鈩?*par.尾) :
    0<quote.initialMomentCap geometry par degree observer cash tolerance ht gap := by
  let pay:=anchors.fixed_moment_jet_costs cash degree observer
  let hp:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  refine lt_min (originalChargedMeshCap_spec atlas geometry 0).1 ?_
  exact (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0)
    (degree 0) (鈭慽:芦喂禄,Fintype.card (anchors.Label i true)) r quote.位 quote.gaussianValue anchors.productMassFee
    (pay.choose_spec.2.2.choose 0) pay.choose hp (未pos.le.trans 未small) (quote.solvedSourceFees geometry)
    tolerance ht gap).choose_spec.1

/-- The very same first amplitude delivered by the initial angular purchase also
fits the atlas comparison collar and the inner half of the bought phase ball. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_mesh
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:鈩曗啋鈩? (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:鈩? (ht:0<tolerance) (gap:(9/8:鈩?<((degree 0+1:鈩?:鈩?*par.尾) :
    let cmp:=original_charged_chart_displacement atlas geometry
    let 未:=cmp.choose
    let A:=cmp.choose_spec.2.choose
    鈭€h:鈩?0<h鈫抙鈮uote.initialMomentCap geometry par degree observer cash tolerance ht gap鈫?
      let b:=Real.sqrt (h^blockExponent 0)
      let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
      (2*(n+1:鈩?)*b鈮の?鈭?A*((2*(n+1:鈩?)*b)鈮?*w := by
  intro cmp 未 A h hp admitted
  exact (originalChargedMeshCap_spec atlas geometry 0).2.2.2 h hp (admitted.trans (min_le_left _ _))

/-- On the original correction history the initial angular cap pays the two physical
components at stage zero. Every successor uses its own upper bound before choosing
the material centers. Corrected angular packets may then vary independently by site. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_primary_stages
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (cash:anchors.PrepaidGaussianBounds 3)
    (laws_eq:laws=fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (bodies_eq:bodies=fun _ _ k=>nativeSamplingUnitBall k)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (chartId:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€k,PhysicalFeedbackParameters n k) (degree slots:鈩曗啋鈩?
    (gap:鈭€k,(9/8:鈩?<((degree k+1:鈩?:鈩?*(parAt k).尾) (tolerance:鈩曗啋鈩? (tolPos:鈭€k,0<tolerance k) :
  let observer:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let entry:=quote.initialMomentCap geometry (parAt 0) degree observer cash (tolerance 0) (tolPos 0) (gap 0)
  鈭€request:鈩曗啋鈩?鈭€guard:鈩?鈭€ hg:0<guard,installedQuarticAmplitude atlas blocks request guard hg鈮ntry 鈫?
    quote.SpatialPrimaryStages (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
      (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (fun k v=>r*v^(parAt k).尾) smoothFout geometry request guard hg slopePos slopeOne parAt tolerance 鈫?
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).尾
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    鈭?slow jointCost:鈩曗啋鈩?
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry 鈭?jointCost 0=quote.initialJointFee 鈭?slow 0=quote.initialSlowFee) 鈭?
    鈭€ ceiling:鈩曗啋鈩?(鈭€k,0<ceiling k)鈫?
    鈭僺lot:M鈫扢,(鈭€xm,slot xm鈭坮ooms.centers) 鈭?鈭€centers:芦喂禄鈫扢odel,
    鈭僺mall:(terminalWidth:鈩?鈮?,鈭僣aps:鈩曗啋鈩?(鈭€k,0<caps k鈭aps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      (鈭€k:鈩?k鈮?鈫抍aps k鈮eiling k) 鈭?
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg 鈭?
      鈭€(stage:鈩? (state:state岫?,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:鈩?*伪t) stage state 鈫?
      state.amplitude鈮?installedQuarticAmplitude atlas blocks request guard hg 鈫?
      state.amplitude鈮initeExitCap atlas blocks caps guard hg stage 鈫?
      鈥杝tate.low atlas centers terminalWidth鈥栤墹guard 鈫?
      鈭€ (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wave:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout 伪t slopePos slopeOne stage par.尾 par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (fun _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ k=>nativeSamplingUnitBall k) (r*state.amplitude^(parAt stage).尾) xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        (鈭€xm:M,((R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
          (鈭€j,(R xm).packet.arity j鈮nchors.momentArityBound)) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^(parAt stage).尾) quote.位 quote.gaussianValue 鈭?
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€a,((R xm).packet.density a:鈩?鈮nchors.productMassFee) 鈭?
          鈭€Z鈯?R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) 鈭?
        鈭€order:鈩?let target:=E鈧€.sharedTargets R order scalar
        let G:=E鈧€.gaussian R order
        (鈭€k鈮,鈭€i:鈫鈧€.labels,let O:=(E鈧€.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?(target k).chartRead i z) (fee k).1 鈭?
          鈭€a,WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?
            (target k).densityRead R E鈧€ order k scalar i a z) (fee k).2) 鈭?
        (鈭€p鈮,鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) 鈭?
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        鈭€x:鈩?鈭€band:x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾,
          let d:=Real.sqrt (state.amplitude^x)
          let step:{v:鈩?/0<v}:=鉄╠*state.amplitude^par.尾,
            mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
              (Real.rpow_pos_of_pos state.positive _)鉄?
          let prim:=fun i=>E鈧€.chargedGridPrimary R order p scalar par band i d step
          鈭€ packets:鈭€i:鈫鈧€.labels,Fin (Fintype.card (E鈧€.chargedGridIndex R i step))鈫?
              NativeFixedMomentPacket (R i.val).packet.arity (degree stage) (slots stage),
            let atoms:=fun i l=>E鈧€.fixedSiteMomentAtoms R order (degree stage) (slots stage) i (packets i l)
            鈭€o:芦喂禄,let ob:=site.chart o
              let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>鈭慽:鈫鈧€.labels,鈭憀,(atoms i l).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
              鈭€z鈭坰ite.obs o,鈭€k鈮,鈭€u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) 鈭?
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) := by
  classical
  subst laws
  subst bodies
  intro observer pAt count entry
  have positive:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  let source:=anchors.fixed_moment_jet_costs cash degree observer
  let coord:=source.choose
  let cost:=source.choose_spec.2.2.choose
  have coordOne:=source.choose_spec.1
  have coords:=source.choose_spec.2.1
  have gaussian:=source.choose_spec.2.2.choose_spec
  let reserve:=fun (k:鈩? (fees:鈩曗啋鈩澝椻劃)=>
    physicalMomentPairFee atlas geometry (pAt k) (observer k) (degree k) count (parAt k) quote.位
      quote.gaussianValue anchors.productMassFee (cost k) coord positive fees
  have buy(k:鈩?(fees:鈩曗啋鈩澝椻劃):=exists_fixed_moment_pair_entry atlas geometry (parAt k) (pAt k) (observer k)
    (degree k) count r quote.位 quote.gaussianValue anchors.productMassFee (cost k) coord positive
    (未pos.le.trans 未small) fees (tolerance k) (tolPos k) (gap k)
  have payFirst:=(buy 0 (quote.solvedSourceFees geometry)).choose_spec.2.2
  intro request guard hg admittedFirst original grades lossAt orders
  obtain 鉄╯low,jointCost,same,select鉄?=original
  let costs:=fun k=>quote.stageSourceFees geometry k (orders k) (slow k) (jointCost k)
  choose cap capPos capOne pay using fun k=>buy k (costs k)
  refine 鉄╯low,jointCost,same,?_鉄?
  intro ceiling hceil
  obtain 鉄╯lot,belongs,points鉄?=select (fun k=>min (cap k) (ceiling k)) (fun k=>lt_min (capPos k) (hceil k))
  refine 鉄╯lot,belongs,?_鉄?
  intro centers
  obtain 鉄╯mall,caps,hcaps,capsZero,unchanged,below,table,run鉄?=points centers
  refine 鉄╯mall,caps,hcaps,capsZero,unchanged,fun k hk=>(below k hk).trans (min_le_right _ _),table,?_鉄?
  intro stage state standard init exit low phase wave par J fee site t own
  obtain 鉄≧,E鈧€,widths,bumps,admits,layout,hw,roomsAt,targets鉄?=run stage state standard init exit low phase wave
  refine 鉄≧,E鈧€,widths,bumps,admits,fun xm=>鉄?layout xm).1,(layout xm).2.1鉄?hw,roomsAt,?_鉄?
  intro order target G
  obtain 鉄╦ets,floors,bands鉄?=targets order
  refine 鉄╦ets,floors,?_鉄?
  intro depth p N x band d step prim packets
  let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
  have shape:p鈮:=by
    change depth-520鈮?blocks.block (stage+1)).grade+(depth-520)+3+2*(depth+1)+3
    omega
  have widthValue:(w:鈩?=(1+32:鈩?*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-(blockExponent stage/640-par.尾))/128=_
    rw [show blockExponent stage/2-par.尾-(blockExponent stage/640-par.尾)=blockExponent stage/2-blockExponent stage/640 by ring]
  have wOne:(w:鈩?鈮?:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0鈮lockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have paid:(r*state.amplitude^par.尾)^(degree stage+1)*reserve stage fee鈮olerance stage*state.amplitude^(9/8:鈩? 鈭?d鈮?w:鈩?:=by
    rw [widthValue]
    by_cases zero:stage=0
    路 subst stage
      have firstFees:costs 0=quote.solvedSourceFees geometry:=same.1
      have current:=payFirst state.amplitude state.positive (init.trans (admittedFirst.trans (min_le_right _ _)))
      exact 鉄╞y simpa only [reserve,show fee=quote.solvedSourceFees geometry from firstFees] using current.1,current.2 x band鉄?
    路 have last:state.amplitude鈮ap stage:=exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      have current:=pay stage state.amplitude state.positive last
      exact 鉄╟urrent.1,current.2 x band鉄?
  have rulePrice(i:鈫鈧€.labels)(m:鈩?(hm:m鈮):(R i.val).packet.FrozenMomentResponses (degree stage) m (cost stage) coord:=by
    have coordinate:=coords (R i.val).packet.count (layout i.val).1 (R i.val).packet.arity (layout i.val).2.1
    exact ((layout i.val).2.2 (degree stage) m (cost stage) coord ((gaussian stage).2 m hm) coordOne
      coordinate.1 coordinate.2 (fun _ _ hz=>hz)).1
  have fine:(step:鈩?鈮:=by
    change d*state.amplitude^par.尾鈮
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one state.positive.le state.small.le par.beta_pos.le)
  exact E鈧€.fixed_site_moment_primary_return R order p N J (degree stage) (slots stage) count shape scalar par band state.positive
    quote.位 quote.gaussianValue anchors.productMassFee (cost stage) coord positive
    (mul_nonneg (未pos.le.trans 未small) (Real.rpow_nonneg state.positive.le _)) (fun i=>(layout i.val).1)
    (fun i=>(roomsAt i.val).1) (fun i=>(roomsAt i.val).2.1) (fun i=>(roomsAt i.val).2.2.1.1)
    (fun i=>(roomsAt i.val).2.2.1.2) rulePrice w bumps small step paid.2 wOne fine (admits order x band) fee
    (fun i a k hk=>(jets k (hk.trans shape) i).2 a)
    (fun i a z=>by
      rw [E鈧€.actualStrength_eq R order p scalar i a d z]
      exact floors p shape x band d 鉄≧eal.sqrt_nonneg _,le_rfl鉄?i a z)
    (observed_inside_physical_source site chart chartId cover) _ _ _ paid.1 (bands x band).2 packets

/-- A fixed corrected moment layout is chosen for each *actual* stage exponent,
before the Gaussian history is requested.  The count includes the spatial lattice
as well as the angular primaries in each occupied sheet. -/
def OriginalTerminalTemplates.Anchors.SpatialMomentStageHistory
    (geometry:MixedPriceGeometry atlas) (order:鈩曗啋鈩?
    (use:(鈭€k,PhysicalFeedbackParameters n k)鈫?鈩曗啋鈩?鈫扨rop)
    (atLayout:Option ((鈩曗啋鈩?鈫?鈭€k,PhysicalFeedbackParameters n k)鈫扨rop):=none) : Prop :=
  鈭€ {Idx Norm:Type} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup Norm] [NormedSpace 鈩?Norm]
    (尾basis:Module.Basis Idx 鈩?(StrongDual 鈩?Model)) (basis:Module.Basis Idx 鈩?Norm)
    (rates:鈩曗啋Fin 3鈫扢ixedInverseRates) (raw:鈩曗啋NativeGridSeedCosts) (required:鈩曗啋鈩?,
    let par:=fun k=>pricedGridParameters (魏:=鈩曗姇鈩? (q:=qFrame) j鈧€ 尾basis basis atlas geometry k (order k) (rates k)
      (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) 1 1 1 1 1 1)
    let sheets:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
    let multiplicity:=physicalMaterialOverlap (n:=n) M 芦喂禄*sheets
    鈭?degree slots:鈩曗啋鈩?鈭?amplitude rejection:鈩曗啋鈩?
      (鈭€k,0<degree k 鈭?required k<((degree k+1:鈩?:鈩?*(par k).尾 鈭?
        0<slots k 鈭?0<amplitude k 鈭?0<rejection k 鈭?
        (鈭€m鈮heets,鈭€arity:Fin m鈫掆剷,(鈭€j,arity j鈮nchors.momentArityBound) 鈫?
          NativeMomentStrataAt arity (degree k) (slots k) (rejection k) 鈭?
            Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt (slots k)鈮mplitude k) 鈭?
        (鈭€cost鈮?,鈭€ tolerance>0,鈭?entry>0,entry鈮? 鈭?鈭€h:鈩?0<h鈫抙鈮ntry鈫?
          cost*(r*h^(par k).尾)^(degree k+1)鈮olerance*h^(9/8:鈩?) 鈭?
        鈭€ mass intensity shape frequency:鈩濃墺0,
          pricedGridParameters (魏:=鈩曗姇鈩? (q:=qFrame) j鈧€ 尾basis basis atlas geometry k (order k) (rates k)
            (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) multiplicity (slots k)
              mass intensity shape frequency)=par k) 鈭?
      match atLayout with
      | none=>use par (fun k=>(par k).尾)
      | some spend=>use par (fun k=>(par k).尾) 鈭?spend degree par

private theorem OriginalTerminalTemplates.Anchors.spatial_moment_stage_history
    (geometry:MixedPriceGeometry atlas) (order:鈩曗啋鈩?
    (use:(鈭€k,PhysicalFeedbackParameters n k)鈫?鈩曗啋鈩?鈫扨rop)
    (buy:鈭€ par:鈭€k,PhysicalFeedbackParameters n k,鈭€ 蟽:鈩曗啋鈩?(鈭€k,0鈮は?k)鈫抲se par 蟽) :
    鈭€spend:(鈩曗啋鈩?鈫?鈭€k,PhysicalFeedbackParameters n k)鈫扨rop,
      (鈭€deg par,(鈭€k,(9/8:鈩?<((deg k+1:鈩?:鈩?*(par k).尾)鈫抯pend deg par) 鈫?
      anchors.SpatialMomentStageHistory geometry order use (some spend) := by
  classical
  intro spend extra Idx Norm fidx didx nrm space 尾basis basis rates raw required par sheets multiplicity
  have degreeAt(k:鈩?:=original_spatial_moment_degree_before_count (Key鈧?=鈩曗姇鈩? (codim鈧?=qFrame)
    j鈧€ 尾basis basis atlas geometry k (order k) (rates k) (raw k) (max (required k) 2)
  choose degree positive enough agrees using degreeAt
  choose slots slotPos amplitude ampPos rejection rejectPos law using
    fun k:鈩?>anchors.initial_fixed_moment_packets (degree k)
  have gap(k:鈩?:(9/8:鈩?<((degree k+1:鈩?:鈩?*(par k).尾:=
    (show (9/8:鈩?<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)
  refine 鉄╠egree,slots,amplitude,rejection,?_,buy par _ (fun k=>(par k).beta_pos.le),extra degree par gap鉄?
  intro k
  exact 鉄╬ositive k,(le_max_left _ _).trans_lt (enough k),slotPos k,ampPos k,rejectPos k,law k,
    fun cost hcost tolerance ht=>angular_moment_entry (degree k) (未pos.le.trans 未small) hcost ht
      ((show (9/8:鈩?<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)),
    fun mass intensity shape frequency=>
      agrees k multiplicity (slots k) mass intensity shape frequency鉄?

/-- The first positive spatial return retains the same sampled room, amplitude and angular layout throughout the installed history. -/
def OriginalFixedAngularSpatialInstallation {tol:鈩潁 (samplingRadius:鈩? (allowCap:Bool:=false) : Prop :=
    鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies samplingRadius,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹samplingRadius,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.PrepaidGaussianBounds 3 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
      (鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i)) 鈭?
      鈭?cap鈧?(0:鈩?,cap鈧傗墹1 鈭?OriginalTwoColumnSmoothing (q:=qFrame) g atlas j鈧€ tol cap鈧?鈭?
      鈭€shapeOrder:鈩?let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      鈭?L 伪 radius : 鈩?0<L 鈭?0<伪 鈭?0<radius 鈭?radius鈮? 鈭?radius鈮ap鈧?鈭?
      鈭€ room : 鈩?鈭€ positive : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩?鈫?鈩濃墺0,
      鈭?chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity 鈭?
      (鈭€ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) 鈭?
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       鈭€ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) 鈭?
      鈭?collar : PrefixChartCollars atlas bCount,
      鈭?rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),鈭?charge>(0:鈩?,
      鈭?quote:bank.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true 鈭?
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5鈮 鈭?max 1 (J+513)+1鈮uarticFeedbackOrder (chosen.block 1).grade depth 鈭?
      鈭?early>0,鈭€ degree:鈩?鈭?slots:鈩?0<slots 鈭?鈭?amplitudeBound>0,
      let layouts:=鈭€ k:鈩?k鈮も垜i:芦喂禄,Fintype.card (bank.Label i true) 鈫?
        鈭€ arity:Fin k鈫掆剷,(鈭€ j,arity j鈮ank.momentArityBound) 鈫?
          NativeMomentStrata arity degree slots 鈭?Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots鈮mplitudeBound
      (if allowCap then layouts 鈭?鈭?rejection>0,鈭€ k鈮も垜i:芦喂禄,Fintype.card (bank.Label i true),
         鈭€ arity:Fin k鈫掆剷,(鈭€ j,arity j鈮ank.momentArityBound) 鈫?
           NativeMomentStrataAt arity degree slots rejection else layouts) 鈭?
      let purchase:=fun (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (蟽angle tolerance:鈩曗啋鈩? (K upperBound:鈩?=>
         let par:=parAt 0
         鈭?taylorEntry>0,(if allowCap then taylorEntry鈮in 1 upperBound else taylorEntry鈮?) 鈭?
           (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
             let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
             K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance 0*h^(9/8:鈩? 鈭?
             quote.spatialSourcePrice geometry par p N quote.initialJointFee sheetFees*(Real.sqrt (h^x)/w)^(p+1)鈮olerance 0*h^(9/8:鈩? 鈭?
             Real.sqrt (h^x)鈮) 鈭?
         let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
         鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
           (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
           (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
             (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
             quote.K samplingRadius quote.畏 (1+32) 螞 geometricEntry H max渭) 鈭?
         鈭?mc:鈩?鈭?mcPos:0<mc,mc鈮eometricEntry 鈭?mc鈮deEntry 鈭?WeightMetricAllowance g atlas mc 鈭?
         鈭€ request:鈩曗啋鈩?鈭€ req:鈭€ j,0<request j,
           let initial:=weightInitialAllowance request mc
           let hp:=weightInitialAllowance_pos req mcPos
           let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
           let h鈧€ := installedQuarticAmplitude atlas chosen initial room positive
           (0<h鈧€ 鈭?h鈧€鈮equest 0 鈭?h鈧€鈮eometricEntry 鈭?h鈧€鈮deEntry 鈭?
             鈭€ budget:鈩曗啋鈩?budget 0=initial 0 鈫?
               installedQuarticAmplitude atlas chosen budget room positive=h鈧€ 鈭?
               鈭€ amplitude:鈩?0<amplitude鈫抋mplitude鈮?installedQuarticAmplitude atlas chosen budget room positive 鈫?
                 amplitude鈮eometricEntry 鈭?amplitude鈮deEntry 鈭?
                 128*physicalSharedTailPrice J sheetFees*amplitude^(par.尾+par.畏)鈮?/2) 鈭?鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
             鈭?axisPrice>(0:鈩?,鈭?initialPrice鈮?2:鈩?,鈭?upper : 鈩?鈭?lower>0,鈭?stages>0,鈭?column>0,鈭?fund>0,鈭?hist : 芦喂禄 鈫?HistoryPrices,
             鈭?fees : 芦喂禄 鈫?FundedShapeCaps,鈭?bill鈮?0:鈩?,
             鈭?H>0,鈭?max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
               (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.畏
               (1+32) 螞 geometricEntry H max渭 鈭?
             鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
             鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
             鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
               鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
               鈭?渭pos:0<A*totalRatio 蟿 t,鈭?渭one:A*totalRatio 蟿 t鈮?,A*totalRatio 蟿 t鈮ax渭 鈭?
               quote.SpatialPrimaryWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                 (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                 (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                 (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
                 geometry parAt (fun k h=>samplingRadius*h^(蟽angle k)) tolerance 渭pos 渭one initial hp room positive
                   L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      let use:=fun (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (蟽angle:鈩曗啋鈩? =>
       鈭€ tolerance:鈩曗啋鈩?(鈭€stage,0<tolerance stage) 鈫?鈭€K:鈩?0鈮鈫?
       let accept:=purchase parAt 蟽angle tolerance K
       if allowCap then 鈭€ upperBound>0,accept upperBound else accept 1
      let scheduled:=fun (deg:鈩曗啋鈩? (parAt:鈭€k,PhysicalFeedbackParameters n k)=>
        鈭€tolerance:鈩曗啋鈩?鈭€tpos:鈭€k,0<tolerance k,鈭€K:鈩?0鈮鈫掆垁funded:bank.PrepaidGaussianBounds 3,
          鈭€gap:(9/8:鈩?<((deg 0+1:鈩?:鈩?*(parAt 0).尾,
          let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
          let first:=quote.initialMomentCap geometry (parAt 0) deg observer funded (tolerance 0) (tpos 0) gap
          purchase parAt (fun k=>(parAt k).尾) tolerance K first
      let general:=鈭€parAt:鈭€stage,PhysicalFeedbackParameters n stage,鈭€蟽angle:鈩曗啋鈩?
        (鈭€stage,0鈮は僡ngle stage)鈫抲se parAt 蟽angle
      if allowCap then general 鈭?bank.SpatialMomentStageHistory geometry
        (fun k=>(chosen.block (k+1)).grade) use (some scheduled) else general

include hh rawSmooth in
theorem OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation
    {tol:鈩潁 (sample:OriginalFixedMomentSamplingAt
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (metricPos:鈭€Q:Vg,Q鈮?鈫?<met Q Q) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (mass:鈭€i l k,0<laws i l k (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (rad:鈩? (geom:ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot:OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B refImm q)
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields) (allowCap:Bool:=false)
    : OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,serve鉄?=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,limit,hL,h伪,hl,leOne,leSmooth,select鉄?=serve shapeOrder
  refine 鉄↙,伪,limit,hL,h伪,hl,leOne,leSmooth,?_鉄?
  intro guard hg roomFit comparison velocity
  obtain 鉄╟hosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries鉄?=
    select guard hg roomFit comparison velocity
  refine 鉄╟hosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_鉄?
  intro degree
  obtain 鉄╯lots,slotsPos,densityBound,hbound,layouts鉄?=bank.initial_fixed_moment_layouts degree
  refine 鉄╯lots,slotsPos,densityBound,hbound,?_鉄?
  change _ 鈭?_
  constructor
  路 cases allowCap
    路 exact layouts
    路 obtain 鉄╮ejection,positive,all鉄?=finite_native_moment_rejection _ _ degree slots
        (fun k hk arity ha=>(layouts k hk arity ha).1)
      exact 鉄╨ayouts,rejection,positive,all鉄?
  intro purchase use scheduled general
  suffices spent:general by
    cases allowCap
    路 exact spent
    路 refine 鉄╯pent,bank.spatial_moment_stage_history geometry (fun k=>(chosen.block (k+1)).grade) use spent scheduled ?_鉄?
      intro deg params _ tolerances tpos K hK funded gap observer first
      exact spent params (fun k=>(params k).尾) (fun k=>(params k).beta_pos.le) tolerances tpos K hK first
        (quote.initialMomentCap_pos geometry (params 0) deg observer funded (tolerances 0) (tpos 0) gap)
  intro parAt 蟽angle nonnegative tolerance positiveTolerance K hK accept
  suffices paid:鈭€ upperBound>0,accept upperBound by
    cases allowCap
    路 exact paid 1 zero_lt_one
    路 exact paid
  intro upperBound upperPos par
  let eps:=tolerance 0
  have heps:0<eps:=positiveTolerance 0
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
  obtain 鉄╰aylor,hTaylor,capBound,ratios,first鉄?=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one) upperBound upperPos
  have taylorOne:taylor鈮?:=capBound.trans (min_le_left _ _)
  have limit:if allowCap then taylor鈮in 1 upperBound else taylor鈮?:=by
    cases allowCap
    路 exact taylorOne
    路 exact capBound
  have actual (h:鈩? (hh:0<h) (used:h鈮aylor) (x:鈩?
      (band:x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) :
      let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
      K*(Real.sqrt (h^x)/w)^(p+1)鈮ps*h^(9/8:鈩? 鈭?
      calibrated*(Real.sqrt (h^x)/w)^(p+1)鈮ps*h^(9/8:鈩? 鈭?Real.sqrt (h^x)鈮 := by
    intro w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0鈮?Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:鈩?
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1鈮alibrated:=quote.one_le_spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
    have size:(Real.sqrt (h^x)/w)^(p+1)鈮?:=calc
      _鈮ax K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _鈮in eps 1*h^(9/8:鈩?:=spent
      _鈮?:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w鈮?:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow鈧€ larger (Nat.succ_ne_zero p))
    exact 鉄?mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio鉄?
  refine 鉄╰aylor,hTaylor,limit,actual,?_鉄?
  intro entry
  obtain 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=first
  refine 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_鉄?
  intro request hp initial paid G h鈧€
  obtain 鉄╪umeric,minHeld,one,chooseHeld鉄?=respond request hp
  refine 鉄╪umeric,minHeld,one,?_鉄?
  intro held large
  obtain 鉄╝xis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,max渭,hmax渭,firstBand,chooseRatio鉄?=chooseHeld held large
  refine 鉄╝xis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,max渭,hmax渭,firstBand,?_鉄?
  intro ratio hr amplitude ha
  obtain 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick鉄?=chooseRatio ratio hr amplitude ha
  refine 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_鉄?
  intro A鈧?hA鈧?
  obtain 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,windows鉄?=pick A鈧?hA鈧?
  refine 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,?_鉄?
  exact quote.fixed_spatial_primary_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=A鈧?
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt 蟽angle nonnegative tolerance positiveTolerance
    渭pos 渭one initial paid guard hg L 伪 axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _))
    (fun h hh bound x band=>(actual h hh (bound.trans (numeric.2.2.2.1.trans (min_le_right _ _))) x band).2) windows

/-- The installed history with the augmented angular and radial source at every material point.
For each prescribed degree, the positive strata and their velocity allowance precede the first
amplitude. The density entry uses the actual radial Gaussian costs on both bands. -/

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
