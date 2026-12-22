import CriticalEmbedding.Coefficients.NativeElectionRegisteredPairs

/-! Modular slice `NativeElectionRadialRoomTrace` extracted from `NativeSmoothedShapeElection.lean`. -/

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

private local instance nativeMark_borel (k : 鈩? : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : 鈩? :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : 鈩? :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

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
/-- The same packet and its original Haar sources control the complete nonlinear
response on the sampling segment, including independent angles at each finite center. -/
def OriginalRoomFrozenResponses
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (laws i) (bodies i) a xm) : Prop :=
  let P:=R.packet
  鈭€ degree m:鈩?鈭€ price coord:鈩?book.GaussianJets 未鈧?3 (degree+1+m) price 鈫?
    1鈮oord 鈫?鈥?nativeMomentEuclidean P.arity).toContinuousLinearMap鈥栤墹coord 鈫?
    鈥?nativeMomentEuclidean P.arity).symm.toContinuousLinearMap鈥栤墹coord 鈫?
    (鈭€j,nativeSamplingUnitBall (P.arity j)鈯哹odies i (P.sheet j) (P.arity j)) 鈫?
    P.FrozenMomentResponses degree m price coord 鈭?P.FrozenAngularJets (degree+1+m) price

/-- The finite partition and its positive density fields on the actual
installed map and on a single reference budget. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesAtAngularRadiusWithOrders
    (grades:PaidMaterialGrades n) (angularAt:鈩曗啋鈩濃啋鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩? (keepInitial:Bool:=false) (keepLayout:Bool:=true) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    鈭?slow jointCost:鈩曗啋鈩?
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (if keepInitial then costs 0=quote.solvedSourceFees geometry 鈭?jointCost 0=quote.initialJointFee 鈭?slow 0=quote.initialSlowFee
      else costs 0=quote.solvedSourceFees geometry) 鈭?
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
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        (if keepLayout then 鈭€xm:M,
          ((R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
          (鈭€j,(R xm).packet.arity j鈮nchors.momentArityBound) 鈭?
          OriginalRoomFrozenResponses (book:=book) (未鈧?=未鈧? (R xm)
        else 鈭€xm:M,(R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.位 quote.gaussianValue 鈭?
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€a,((R xm).packet.density a:鈩?鈮nchors.productMassFee) 鈭?
          鈭€Z鈯?R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) 鈭?
        鈭€order:鈩?let target:=E鈧€.sharedTargets R order scalar
        let G:=E鈧€.gaussian R order
        (鈭€k鈮,鈭€i:鈫鈧€.labels,let O:=(E鈧€.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?(target k).chartRead i z) (fee k).1 鈭?
          鈭€a,WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?
            (target k).densityRead R E鈧€ order k scalar i a z) (fee k).2) 鈭?
        鈭€p鈮,鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

/-- The original opening, angular marginal and fixed material reference
belong to this elected radial room, including after the spatial partition. -/
def OriginalRadialRoomTrace
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (keepRegistration : Bool := false) : Prop :=
  鈭儁:Model,鈭僋:NormalMeanChart Vg qFrame site.reference (site.chart i) site.蟽,
  鈭働:MaterialHaarRoom (laws i) (bodies i) N y,鈭僪x:xm鈭?extChartAt IM (chart i)).source,
  鈭僺tamp kernel frame,鈭僲enu:anchors.HaarMenu hx stamp kernel frame P a,
    MaterialEstimateWithRows keepRegistration
      (Nonempty (menu.WindowReceipt anchors hx stamp kernel frame
        ((integerFeedbackStressRead j鈧€) 鈭?chartTensorField (site.chart i) site.demand.val)))
      (menu.RegisteredRawWindow anchors hx stamp kernel frame 鈭?Convex 鈩?P.window) 鈭?
    鈭僱abels:Fin P.count鈮僃in R.packet.count,
      R.center=y 鈭?R.normal=N 鈭?P.RadialGaussianReadings R.packet labels 鈭?R.packet.window=P.window 鈭?
      (鈭€j,R.packet.arity (labels j)=P.arity j+1 鈭?R.packet.sheet (labels j)=P.sheet j) 鈭?
      (鈭€ degree m:鈩?鈭€price coord:鈩?0鈮rice 鈫?book.GaussianJets 未鈧?3 (degree+1+m) price 鈫?
        1鈮oord 鈫?鈥?nativeMomentEuclidean P.arity).toContinuousLinearMap鈥栤墹coord 鈫?
        鈥?nativeMomentEuclidean P.arity).symm.toContinuousLinearMap鈥栤墹coord 鈫?
        (鈭€j,nativeSamplingUnitBall (P.arity j)鈯哹odies i (P.sheet j) (P.arity j)) 鈫?
        R.packet.FrozenAngularJets (degree+1+m) (radialMaterialJointFee n (degree+1+m) r price price)) 鈭?
        鈭€ j,鈭?read : nativeRadialBody (bodies i (P.sheet j) (P.arity j)) 鈮冡祼
              nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) 鈭?
          MeasurePreserving ((nativeRadialAngularKey _) 鈭?read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) 鈭?
          MaterialEstimateWithRows keepRegistration
            (鈭€z鈭圥.window,鈭€胃,R.packet.fieldRatio (labels j) z 胃=
              P.fieldRatio j z (nativeRadialAngularKey _ (read.symm 胃)))
            (R.packet.basis=P.basis 鈭?鈭€z鈭圥.window,鈭€胃,
              let draw:=read.symm 胃
              let key:=nativeRadialAngularKey _ draw
              let 伪:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
              let fresh:=R.packet.original (labels j)
              let old:=P.original j
              fresh.frequency (z,fresh.offset z+R.packet.samplingRadius 鈥?胃.val)=
                伪 鈥?old.frequency (z,old.offset z+P.samplingRadius 鈥?key.val)) 鈭?
          鈭€ part reg cc inside order (z : R.active) (胃 : R.packet.commonBody) (d : 鈩?,
            let mark := ((R.dividedGaussian part reg cc inside order).menu (labels j)).mark 胃 (d,z.val)
            let draw := read.symm (R.packet.key (labels j) 胃)
            let key := nativeRadialAngularKey _ draw
            let old := P.original j
            let p := (z.val,old.offset z.val+P.samplingRadius 鈥?key.val)
            let 伪 := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
            let coords := EuclideanSpace.equiv (Fin n) 鈩?
            mark.frequency=伪 鈥?old.frequency p 鈭?
            mark.damping=markHessianForm (伪 鈥?old.angular.hessian p) coords Complex.imCLM 鈭?
            mark.chirp=markHessianForm (伪 鈥?old.angular.hessian p) coords Complex.reCLM 鈭?
            伪鈭圛cc (1:鈩? (1+P.samplingRadius) 鈭?
            鈭€(K:Set Model),IsCompact K 鈫?Convex 鈩?K 鈫?K鈯哖.window 鈫?
            鈭€(v:{s:鈩?/0<s}) (J:鈩?,1鈮 鈫?鈭€fee:鈩?P.JointCoefficientPrice J v K fee 鈫?
            鈭€zref鈭圞,z.val鈭圞 鈫?鈭€transition:Model鈫扡[鈩漖Model,
              let target := 伪 鈥?old.frequency (zref,old.offset zref+P.samplingRadius 鈥?key.val)
              鈥杕ark.frequency.comp transition-target.comp transition鈥栤墹
                (1+P.samplingRadius)*((fee/(v:鈩?)*_root_.Dist.dist z.val zref)*鈥杢ransition鈥?

theorem OriginalRadialRoomTrace.to_unregistered
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm} {keepRegistration:Bool}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R keepRegistration) :
    OriginalRadialRoomTrace (未鈧?=未鈧? anchors R := by
  cases keepRegistration
  路 exact trace
  路 obtain 鉄▂,N,P,hx,stamp,kernel,frame,menu,receipt,labels,center,normal,readings,window,
      shape,angular,fields鉄?=trace
    refine 鉄▂,N,P,hx,stamp,kernel,frame,menu,receipt.1,labels,center,normal,readings,window,
      shape,angular,?_鉄?
    intro j
    obtain 鉄╮ead,law,marginal,ratio,marks鉄?=fields j
    exact 鉄╮ead,law,marginal,ratio.1,marks鉄?

/-- The frequency tested at the reference is the chart frequency of the
original elected cell. The radial scalar, angular coordinate and original
sheet measure all come from the same draw used by the Gaussian position. -/
theorem OriginalRadialRoomTrace.address_frequency_at_reference
    {keepRegistration : Bool := false}
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R keepRegistration) :
    鈭儁:Model,鈭僋:NormalMeanChart Vg qFrame site.reference (site.chart i) site.蟽,
    鈭働:MaterialHaarRoom (laws i) (bodies i) N y,鈭僪x:xm鈭?extChartAt IM (chart i)).source,
    鈭僺tamp kernel frame,鈭僲enu:anchors.HaarMenu hx stamp kernel frame P a,
      鈭僱abels:Fin P.count鈮僃in R.packet.count,
      MaterialEstimateWithRows keepRegistration (R.normal=N)
        (menu.RegisteredRawWindow anchors hx stamp kernel frame) 鈭?R.packet.window=P.window 鈭?
      鈭€j:Fin P.count,鈭價ead:nativeRadialBody (bodies i (P.sheet j) (P.arity j))鈮冡祼
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) 鈭?
        鈭€part reg cc supplied order (胃:R.packet.commonBody) (d:鈩?,
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) 胃)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let 伪:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let target:=fun z:Model=>伪 鈥?fz.directionAt (book:=book) (raw z) P.samplingRadius u
          (鈭€z鈭圧.active,((G.menu (labels j)).mark 胃 (d,z)).frequency=target z) 鈭?
          鈭€(K:Set Model),IsCompact K鈫扖onvex 鈩?K鈫扠鈯哛.active鈫?
          鈭€(v:{s:鈩?/0<s}) (J:鈩?,1鈮鈫掆垁rate value fee:鈩?
            R.packet.PolynomialGaussianBounds a rate value鈫扲.packet.JointCoefficientPrice J v K fee鈫?
          鈭€c鈭圞,鈭€z鈭圞,鈭€C Z:Model鈫扡[鈩漖Model,
            鈥?(G.menu (labels j)).mark 胃 (d,c)).frequency.comp C-(target z).comp Z鈥栤墹
              (fee/(v:鈩?*_root_.Dist.dist c z)*鈥朇鈥?value*鈥朇-Z鈥?:= by
  obtain 鉄▂,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields鉄?=trace
  refine 鉄▂,N,P,hx,stamp,kernel,frame,menu,labels,?_,window,?_鉄?
  路 cases keepRegistration
    路 exact normal
    路 exact 鉄╪ormal,receipt.2.1鉄?
  intro j
  obtain 鉄╮ead,law,_,_,appears鉄?=fields j
  refine 鉄╮ead,law,?_鉄?
  intro part reg cc supplied order 胃 d G fz raw draw u 伪 target
  have mark(z:Model)(hz:z鈭圧.active):((G.menu (labels j)).mark 胃 (d,z)).frequency=target z:=by
    have hzMet:N.metric z=met:=by rw [鈫恘ormal,R.metric_eq]
    have physical:=(appears part reg cc supplied order 鉄▃,hz鉄?胃 d).1
    have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
      (nativeRadialAngularKey _ draw).val d
    have frequency:(P.original j).frequency
        (z,(P.original j).offset z+P.samplingRadius 鈥?(nativeRadialAngularKey _ draw).val)=
        fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
      simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
    exact physical.trans (congrArg (fun 尉:StrongDual 鈩?Model=>伪 鈥?尉) frequency)
  refine 鉄╩ark,?_鉄?
  intro K compact convex subset v J first rate value fee values prices c hc z hz C Z
  rw [鈫恗ark z (subset hz)]
  exact R.divided_draw_frequency_difference part reg cc supplied order (labels j) 胃
    v J first rate value fee values K compact convex subset prices d hc hz C Z


/-- Use the original sheet and its single radial factor on the whole first window.
The reference may lie outside the physical support of this particular site. -/
theorem OriginalRadialRoomTrace.address_frequency_on_window
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R true) :
    鈭儁:Model,鈭僋:NormalMeanChart Vg qFrame site.reference (site.chart i) site.蟽,
    鈭働:MaterialHaarRoom (laws i) (bodies i) N y,鈭僪x:xm鈭?extChartAt IM (chart i)).source,
    鈭僺tamp kernel frame,鈭僲enu:anchors.HaarMenu hx stamp kernel frame P a,
    鈭僱abels:Fin P.count鈮僃in R.packet.count,
      R.normal=N 鈭?R.packet.window=P.window 鈭?menu.RegisteredRawWindow anchors hx stamp kernel frame 鈭?
      鈭€j:Fin P.count,鈭價ead:nativeRadialBody (bodies i (P.sheet j) (P.arity j))鈮冡祼
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) 鈭?
        鈭€part reg cc supplied order (胃:R.packet.commonBody) (d:鈩?,
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) 胃)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let 伪:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let direction:=fun z:Model=>伪 鈥?fz.directionAt (book:=book) (raw z) P.samplingRadius u
          鈭€(v:{s:鈩?/0<s}) (J:鈩?,1鈮鈫掆垁rate value fee:鈩?
            R.packet.PolynomialGaussianBounds a rate value鈫?
          鈭€{c z:Model},c鈭圧.active鈫抸鈭圧.packet.window鈫?
            (鈭€K鈯哛.packet.window,R.packet.JointCoefficientPrice J v K fee)鈫?
          鈭€C Z:Model鈫扡[鈩漖Model,
            鈥?(G.menu (labels j)).mark 胃 (d,c)).frequency.comp C-(direction z).comp Z鈥栤墹
              (fee/(v:鈩?*_root_.Dist.dist c z)*鈥朇鈥?value*鈥朇-Z鈥?:= by
  obtain 鉄▂,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields鉄?=trace
  refine 鉄▂,N,P,hx,stamp,kernel,frame,menu,labels,normal,window,receipt.2.1,?_鉄?
  have convex:Convex 鈩?R.packet.window:=by rw [window]; exact receipt.2.2
  intro j
  obtain 鉄╮ead,law,_,whole,_鉄?=fields j
  refine 鉄╮ead,law,?_鉄?
  intro part reg cc supplied order 胃 d G fz raw draw u 伪 direction v J first rate value fee
    values c z active hz paid C Z
  have cover:segment 鈩?c z鈯哛.packet.window:=convex.segment_subset (R.subset active) hz
  have compact:IsCompact (segment 鈩?c z):=by
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have bound:=R.divided_draw_frequency_to_window part reg cc supplied order (labels j) 胃
    v J first rate value fee values (segment 鈩?c z) compact (convex_segment (饾暅:=鈩? c z) cover
    (paid _ cover) d active (left_mem_segment 鈩?_ _) (right_mem_segment 鈩?_ _) C Z
  have hzP:z鈭圥.window:=window 鈻?hz
  have equal:=whole.2.2 z hzP (R.packet.key (labels j) 胃)
  have hzMet:N.metric z=met:=by rw [鈫恘ormal,R.metric_eq]
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
    (nativeRadialAngularKey _ draw).val d
  have freq:(P.original j).frequency
      (z,(P.original j).offset z+P.samplingRadius 鈥?(nativeRadialAngularKey _ draw).val)=
      fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  let field:=R.packet.original (labels j)
  have target:field.frequency (z,field.offset z+R.packet.samplingRadius 鈥?(R.packet.key (labels j) 胃).val)=
      direction z:=equal.trans (congrArg (fun 尉:StrongDual 鈩?Model=>伪 鈥?尉) freq)
  change 鈥?(G.menu (labels j)).mark 胃 (d,c)).frequency.comp C-
    (field.frequency (z,field.offset z+R.packet.samplingRadius 鈥?(R.packet.key (labels j) 胃).val)).comp Z鈥栤墹_ at bound
  rwa [target] at bound


/-- The radial product purchase keeps the basis of the original signed pencil. -/
theorem OriginalRadialRoomTrace.basis_eq
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R true) : R.packet.basis=eb := by
  obtain 鉄▂,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,_,_,fields鉄?=trace
  obtain 鉄╛,_,_,whole,_鉄?=fields 鉄?,P.positiveCount鉄?
  exact whole.2.1.trans menu.basis_eq


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- For each registered physical sheet choose its live book address once. The
change of variables carries the actual sheet law, and the same transformed draw
gives the frequency tested at every reference in its original room. -/
theorem OriginalRadialRoomTrace.live_sheet_at_reference
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R true) (j:Fin R.packet.count) :
    鈭?frozen live:book.Address i true,
      let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let 渭:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      鈭僼ake:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)鈮冡祼nativeRadialBody K,
        MeasurePreserving take (R.packet.sheetLaw j) (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw 渭)) 鈭?
        鈭€z鈭圧.packet.window,
          Surjective (field z).2.1 鈭?_root_.Dist.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r 鈭?
          let frequency:=fun 胃=>
            let t:=nativeRadialSourceSplit _ (take 胃).val
            (1+a*(t.2+1/2)) 鈥?live.directionAt (book:=book) (field z) a t.1
          Measurable frequency 鈭?
          鈭€part reg cc supplied order (胃:R.packet.commonBody) (d:鈩?
            (v:{s:鈩?/0<s}) (J:鈩?,1鈮鈫掆垁rate value fee:鈩?
            R.packet.PolynomialGaussianBounds a rate value鈫?
            (鈭€Z鈯哛.packet.window,R.packet.JointCoefficientPrice J v Z fee)鈫?
            鈭€c鈭圧.active,鈭€C Z:Model鈫扡[鈩漖Model,
              鈥?((R.dividedGaussian part reg cc supplied order).menu j).mark 胃 (d,c)).frequency.comp C-
                (frequency (R.packet.key j 胃)).comp Z鈥栤墹
                (fee/(v:鈩?*_root_.Dist.dist c z)*鈥朇鈥?value*鈥朇-Z鈥?:= by
  obtain 鉄▂,N,P,hx,stamp,kernel,frames,menu,labels,normal,window,registered,fields鉄?=
    trace.address_frequency_on_window (anchors:=anchors)
  subst N
  obtain 鉄╦,rfl鉄?=labels.surjective j
  let label:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen label
  obtain 鉄╫bserver,member,convertAngle,angleLaw,matched鉄?=
    menu.registered_radial_sheet anchors hx stamp kernel frames registered j
  let live:=anchors.matched label observer member
  obtain 鉄╮ead,readLaw,compares鉄?=fields j
  let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let 渭:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let take:=read.symm.trans convertAngle
  have reverse:MeasurePreserving read.symm (R.packet.sheetLaw (labels j))
      (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
        (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))):=by
    refine 鉄╮ead.symm.measurable,?_鉄?
    rw [鈫恟eadLaw.map_eq,Measure.map_map read.symm.measurable read.measurable,
      show (read.symm:_鈫抇) 鈭?read=id from funext read.symm_apply_apply,Measure.map_id]
  refine 鉄╢rozen,live,take,angleLaw.comp reverse,?_鉄?
  intro z hz
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  have hzP:z鈭圥.window:=window 鈻?hz
  have fit:=matched z hzP
  refine 鉄╢it.1,fit.2.1,?_鉄?
  intro frequency
  have smoothDir:ContinuousOn (live.directionAt (book:=book) raw a) K:=
    registered_address_continuous live raw fit.1 fit.2.1 a
      鉄╩enu.radius 鈻?P.radius_pos.le,menu.scale_le鉄?
  have angular:Measurable (fun t:nativeRadialBody K=>
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ t.val).1):=
    (continuousOn_iff_continuous_restrict.mp smoothDir).measurable.comp
      (nativeRadialAngularKey_continuous K).measurable
  have radial:Continuous (fun t:nativeRadialBody K=>
      1+a*((nativeRadialSourceSplit _ t.val).2+1/2)):=
    continuous_const.add (continuous_const.mul
      ((continuous_snd.comp ((nativeRadialSourceSplit _).continuous.comp continuous_subtype_val)).add continuous_const))
  refine 鉄?radial.measurable.smul angular).comp take.measurable,?_鉄?
  intro part reg cc supplied order 胃 d v J first rate value fee values joint c active C Z
  let draw:=read.symm (R.packet.key (labels j) 胃)
  let shift:=menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ draw).val
  have eqn:=fit.2.2 draw
  have same:frequency (R.packet.key (labels j) 胃)=
      (1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)) 鈥?
        frozen.directionAt (book:=book) raw P.samplingRadius shift:=by
    change (1+a*((nativeRadialSourceSplit _ (convertAngle draw).val).2+1/2)) 鈥?
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ (convertAngle draw).val).1=_
    rw [鈫恗enu.radius,eqn.1,eqn.2]
  rw [same]
  exact compares part reg cc supplied order 胃 d v J first rate value fee values active hz joint C Z


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The addresses and law map for one physical letter. They stay fixed as the
reference, the other letters and the interference covector vary. -/
structure OriginalRadialSheetReading
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (j:Fin R.packet.count) where
  frozen : book.Address i true
  live : book.Address i true
  take : nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)鈮冡祼nativeRadialBody
    (bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))
  law : MeasurePreserving take (R.packet.sheetLaw j)
    (compactMaterialHaar _ (nativeRadialLaw (laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))))
  reference :
    let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
    鈭€z鈭圧.packet.window,
      Surjective (field z).2.1 鈭?_root_.Dist.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r 鈭?
      let frequency:=fun 胃=>
        let t:=nativeRadialSourceSplit _ (take 胃).val
        (1+a*(t.2+1/2)) 鈥?live.directionAt (book:=book) (field z) a t.1
      Measurable frequency 鈭?
      鈭€part reg cc supplied order (胃:R.packet.commonBody) (d:鈩?
        (v:{s:鈩?/0<s}) (J:鈩?,1鈮鈫掆垁rate value fee:鈩?
        R.packet.PolynomialGaussianBounds a rate value鈫?
        (鈭€Z鈯哛.packet.window,R.packet.JointCoefficientPrice J v Z fee)鈫?
        鈭€c鈭圧.active,鈭€C Z:Model鈫扡[鈩漖Model,
          鈥?((R.dividedGaussian part reg cc supplied order).menu j).mark 胃 (d,c)).frequency.comp C-
        (frequency (R.packet.key j 胃)).comp Z鈥栤墹
        (fee/(v:鈩?*_root_.Dist.dist c z)*鈥朇鈥?value*鈥朇-Z鈥?

noncomputable def OriginalRadialRoomTrace.registered_sheet
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R true) (j:Fin R.packet.count) :
    OriginalRadialSheetReading (book:=book) R j :=
  let proof:=trace.live_sheet_at_reference (anchors:=anchors) j
  let lhs:=proof.choose_spec
  let rhs:=lhs.choose_spec
  鉄╬roof.choose,lhs.choose,rhs.choose,rhs.choose_spec.1,rhs.choose_spec.2鉄?

/-- Transfer an event on a pair of independent sheets, including an event for
which only its outer measure has been estimated. -/
private theorem measured_radial_pair_preimage
    {X鈧?Y鈧?X鈧?Y鈧?Type*} [MeasurableSpace X鈧乚 [MeasurableSpace Y鈧乚
    [MeasurableSpace X鈧俔 [MeasurableSpace Y鈧俔
    (e鈧?X鈧佲墐岬怸鈧? (e鈧?X鈧傗墐岬怸鈧? {渭鈧?Measure X鈧亇 {渭鈧?Measure X鈧倉 {谓鈧?Measure Y鈧亇 {谓鈧?Measure Y鈧倉
    [SFinite 渭鈧乚 [SFinite 渭鈧俔 [SFinite 谓鈧乚 [SFinite 谓鈧俔
    (p鈧?MeasurePreserving e鈧?渭鈧?谓鈧? (p鈧?MeasurePreserving e鈧?渭鈧?谓鈧? (event:Set (Y鈧伱梇鈧?) :
    (渭鈧?prod 渭鈧?.real ((e鈧?prodCongr e鈧? 鈦宦? event)=(谓鈧?prod 谓鈧?.real event := by
  have eqn:(渭鈧?prod 渭鈧?.map (e鈧?prodCongr e鈧?=谓鈧?prod 谓鈧?=(p鈧?prod p鈧?.map_eq
  rw [measureReal_def,measureReal_def,鈫恊qn,(e鈧?prodCongr e鈧?.map_apply]

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Price the mixed determinant on the two actual sheet laws of any two
purchased rooms. Each trace fixes the same address and measure-preserving
reading that it uses to compare its Gaussian mark at the reference. -/
theorem OriginalTerminalTemplates.registered_room_pair_cost
    (windows:鈭€i side room,(book.template i side room).QuadraticWindows)
    (haar:鈭€i k l,(laws i k l).IsAddHaarMeasure) (compact:鈭€i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2鈮) :
    let Idx:=危i:芦喂禄,危side:Bool,危room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    鈭?蔚鈧€:鈩?0<蔚鈧€ 鈭?鈭僲 d岬?鈩?0<m 鈭?0<d岬?鈭?
    let exponent:=min (1/(2*(m:鈩?)) (1/(4*(n:鈩?))
    0<exponent 鈭?鈭兾?Idx鈫払asis (Fin n) 鈩?(StrongDual 鈩?Model),
      鈭價owBasis:(u:Idx)鈫払asis (Fin n) 鈩?((templ u).nominatedShape u.2.2.2).ker,
      鈭€inverseBound gain:鈩?0鈮?inverseBound鈫?鈮ain鈫掆垉 fee>0,
      鈭€stage:鈩?鈭€par:PhysicalFeedbackParameters n stage,鈭€h:鈩?0<h鈫抙鈮?鈫抙^(par.畏/2)<蔚鈧€鈫?
      let radius:=r*h^par.尾
      鈭€{site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {i鈧?i鈧?芦喂禄} {xm鈧?xm鈧?M}
        (R鈧?OriginalSpatialSiteRoom (h:=qFrame) site i鈧?j鈧€ met (nativeRadialLaws (laws i鈧?)
          (nativeRadialBodies (bodies i鈧?) radius xm鈧?
        (R鈧?OriginalSpatialSiteRoom (h:=qFrame) site i鈧?j鈧€ met (nativeRadialLaws (laws i鈧?)
          (nativeRadialBodies (bodies i鈧?) radius xm鈧?
        (tr鈧?OriginalRadialRoomTrace (未鈧?=未鈧? anchors R鈧?true)
        (tr鈧?OriginalRadialRoomTrace (未鈧?=未鈧? anchors R鈧?true) (j:Fin R鈧?packet.count) (k:Fin R鈧?packet.count),
      let A:=tr鈧?registered_sheet (anchors:=anchors) j
      let B鈧?=tr鈧?registered_sheet (anchors:=anchors) k
      鈭€z鈧佲垐R鈧?packet.window,鈭€z鈧傗垐R鈧?packet.window,
      鈭€(L:StrongDual 鈩?Model鈮僉[鈩漖StrongDual 鈩?Model),鈥朙.symm.toContinuousLinearMap鈥栤墹 inverseBound鈫?
      鈭€shift:StrongDual 鈩?Model,鈭€c鈧?c鈧?蟻鈧€:鈩?0<蟻鈧€鈫捪佲個鈮c鈧亅鈫捪佲個鈮c鈧倈鈫?
        let raw鈧?=frozen_mean_jet R鈧?normal (A.frozen.mark,A.frozen.action) z鈧?
        let raw鈧?=frozen_mean_jet R鈧?normal (B鈧?frozen.mark,B鈧?frozen.action) z鈧?
        let idx:Idx:=鉄╥鈧?true,A.live.room,A.live.center鉄?
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw鈧?2.1 (rowBasis idx l)
        let 伪:=fun v:鈩?>1+radius*(v+1/2)
        ((R鈧?packet.sheetLaw j).prod (R鈧?packet.sheetLaw k)).real {u |
          let u鈧?=nativeRadialSourceSplit _ (A.take u.1).val
          let u鈧?=nativeRadialSourceSplit _ (B鈧?take u.2).val
          |(nativeRegisteredPencilMatrix j鈧€ (尾 idx) rows
            (shift+(伪 u鈧?2*c鈧? 鈥?A.live.directionAt (book:=book) raw鈧?radius u鈧?1+
              (伪 u鈧?2*c鈧? 鈥?L (B鈧?live.directionAt (book:=book) raw鈧?radius u鈧?1))).det|鈮ain*蟻鈧€^n*h^par.畏} 鈮?
          fee*h^(exponent*par.畏-2*(d岬?鈩?*par.尾) := by
  classical
  intro Idx templ
  obtain 鉄ㄎ?h蔚,m,d岬?hm,hd,he,尾,basis,menu鉄?=book.registered_mixed_sheet_cost windows haar compact rp spatial
  refine 鉄ㄎ?h蔚,m,d岬?hm,hd,he,尾,basis,?_鉄?
  intro inverseBound gain positive nonnegative
  obtain 鉄╢ee,hfee,prices鉄?=menu inverseBound gain positive nonnegative
  refine 鉄╢ee,hfee,?_鉄?
  intro stage par h hp one small radius site i鈧?i鈧?xm鈧?xm鈧?R鈧?R鈧?tr鈧?tr鈧?j k A B鈧?
    z鈧?h鈧?z鈧?h鈧?L hL shift c鈧?c鈧?蟻鈧€ h蟻 ha hb raw鈧?raw鈧?idx rows 伪
  have fit鈧?=A.reference z鈧?h鈧?
  have fit鈧?=B鈧?reference z鈧?h鈧?
  have paid:=prices i鈧?i鈧?true true A.live B鈧?live L hL raw鈧?raw鈧?fit鈧?1 fit鈧?1
    fit鈧?2.1 fit鈧?2.1 stage par h hp one small shift c鈧?c鈧?蟻鈧€ h蟻 ha hb
  let K鈧?=bodies i鈧?(A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let K鈧?=bodies i鈧?(B鈧?live.haarSheet (registry:=book)) (B鈧?live.haarArity (registry:=book))
  let 渭鈧?=laws i鈧?(A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let 渭鈧?=laws i鈧?(B鈧?live.haarSheet (registry:=book)) (B鈧?live.haarArity (registry:=book))
  letI:渭鈧?IsAddHaarMeasure:=haar _ _ _
  letI:渭鈧?IsAddHaarMeasure:=haar _ _ _
  letI:(nativeRadialLaw 渭鈧?.IsAddHaarMeasure:=nativeRadialLaw_haar 渭鈧?
  letI:(nativeRadialLaw 渭鈧?.IsAddHaarMeasure:=nativeRadialLaw_haar 渭鈧?
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K鈧? (nativeRadialLaw 渭鈧?):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K鈧? (nativeRadialLaw 渭鈧?):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:(nativeRadialLaws (laws i鈧? (R鈧?packet.sheet j) (R鈧?packet.arity j)).IsAddHaarMeasure:=R鈧?haar j
  letI:(nativeRadialLaws (laws i鈧? (R鈧?packet.sheet k) (R鈧?packet.arity k)).IsAddHaarMeasure:=R鈧?haar k
  letI:IsFiniteMeasure (R鈧?packet.sheetLaw j):=(compactMaterialHaar_spec _ _ (R鈧?compact j)).1
  letI:IsFiniteMeasure (R鈧?packet.sheetLaw k):=(compactMaterialHaar_spec _ _ (R鈧?compact k)).1
  let bad:Set (nativeRadialBody K鈧伱梟ativeRadialBody K鈧?:={u |
    let u鈧?=nativeRadialSourceSplit _ u.1.val
    let u鈧?=nativeRadialSourceSplit _ u.2.val
    |(nativeRegisteredPencilMatrix j鈧€ (尾 idx) rows
      (shift+(伪 u鈧?2*c鈧? 鈥?A.live.directionAt (book:=book) raw鈧?radius u鈧?1+
        (伪 u鈧?2*c鈧? 鈥?L (B鈧?live.directionAt (book:=book) raw鈧?radius u鈧?1))).det|鈮ain*蟻鈧€^n*h^par.畏}
  exact (measured_radial_pair_preimage A.take B鈧?take A.law B鈧?law bad).le.trans paid


/-- Price the ordinary spectral event for the actual ratio returned by the
elected radial shader. The angular marginal and the ratio identity refer to
the same physical sheet and the same point in its purchased window. -/
theorem OriginalRadialRoomTrace.ordinary_sheet_price
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R true)
    (haar:鈭€k l,(laws i k l).IsAddHaarMeasure) (compact:鈭€k l,IsCompact (bodies i k l))
    (j:Fin R.packet.count) (z:Model) (hz:z鈭圧.packet.window) (蔚鈧€:鈩? (hp:0鈮の碘個) (one:蔚鈧€鈮?) :
    (R.packet.sheetLaw j).real (spectralFailure (R.packet.fieldRatio j z) 蔚鈧€)鈮?
      anchors.ordinaryRatioBudget*蔚鈧€/a := by
  obtain 鉄▂,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields鉄?=trace
  obtain 鉄╓鉄?=receipt.1
  obtain 鉄╦,rfl鉄?=labels.surjective j
  obtain 鉄╮ead,_,marginal,same,_鉄?=fields j
  have hzP:z鈭圥.window:=window 鈻?hz
  have atMetric:N.metric z=met:=by rw [鈫恘ormal,R.metric_eq]
  let B:=spectralFailure (P.fieldRatio j z) 蔚鈧€
  let 渭:=P.sheetLaw j
  let 谓:=R.packet.sheetLaw (labels j)
  let key:=(nativeRadialAngularKey _) 鈭?read.symm
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure 渭:=(compactMaterialHaar_spec _ _ (compact _ _)).1
  letI:(nativeRadialLaws (laws i) (R.packet.sheet (labels j)) (R.packet.arity (labels j))).IsAddHaarMeasure:=R.haar _
  letI:IsFiniteMeasure 谓:=(compactMaterialHaar_spec _ _ (R.compact _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
    anchors hx stamp kernel frames menu W haar compact z hzP j 蔚鈧€ hp one
  rw [鈫恗enu.fieldRatio_eq anchors hx stamp kernel frames j z atMetric] at original
  have paid:渭.real B鈮nchors.ordinaryRatioBudget*蔚鈧€/P.samplingRadius:=by
    have upper:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg
      (zero_le_one.trans anchors.ordinaryRatioBudget_spec.1) hp) P.radius_pos.le)] at upper
    exact upper
  have actual:spectralFailure (R.packet.fieldRatio (labels j) z) 蔚鈧€=key 鈦宦? B:=by
    rw [funext (same.1 z hzP)]
    rfl
  have hullEq:谓.real (key 鈦宦? toMeasurable 渭 B)=渭.real B:=by
    rw [measureReal_def,鈫怣easure.map_apply marginal.measurable (measurableSet_toMeasurable 渭 B),
      marginal.map_eq,measure_toMeasurable,measureReal_def]
  rw [actual,鈫恗enu.radius]
  exact (measureReal_mono (Set.preimage_mono (f:=key) (subset_toMeasurable 渭 B))).trans (hullEq.le.trans paid)


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The exact two-dimensional right kernel at every sampled angular coordinate
comes from the inverse chart of the selected cell throughout its guard. -/
theorem OriginalRadialRoomTrace.sheet_kernel_dimension
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R true) (j:Fin R.packet.count)
    (z:Model) (hz:z鈭圧.packet.window)
    (t:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)) :
    let fresh:=R.packet.original j
    let p:=(z,fresh.offset z+R.packet.samplingRadius 鈥?t.val)
    finrank 鈩?(mixedStressPencil R.normal.stress (R.normal.row z) (fresh.frequency p)).ker=2 := by
  obtain 鉄▂,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields鉄?=trace
  subst N
  obtain 鉄╦,rfl鉄?=labels.surjective j
  intro fresh p
  obtain 鉄╮ead,_,_,whole,_鉄?=fields j
  obtain 鉄╫bserver,member,toLive,_,matched鉄?=
    menu.registered_radial_sheet anchors hx stamp kernel frames receipt.2.1 j
  let l:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen l
  let live:=anchors.matched l observer member
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  let draw:=read.symm t
  let source:=(nativeRadialAngularKey _ draw).val
  let key:=nativeRadialAngularKey _ (toLive draw)
  let 伪:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
  let 尉:=live.directionAt (book:=book) raw P.samplingRadius key.val
  have hzP:z鈭圥.window:=window 鈻?hz
  have fit:=matched z hzP
  have ray:伪鈮?:=by
    have low:=draw.property.2.1
    have nonneg:0鈮?nativeRadialSourceSplit _ draw.val).2+1/2:=by linarith
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.radius_pos.le nonneg)).ne'
  obtain 鉄╛,_,_,works,guard鉄?=live.gaussian_guard_domain book
  have center:=works raw 鉄╢it.1,fit.2.1鉄?
  have radius:P.samplingRadius鈭圛cc 0 r:=鉄≒.radius_pos.le,menu.radius.le.trans menu.scale_le鉄?
  have inside:=guard raw 鉄╢it.1,fit.2.1鉄?P.samplingRadius radius key.val key.property
  obtain 鉄╛,_,_,_,_,_,_,_,_,_,_,_,inverse,_鉄?=center.2
  have chart:=inverse _ inside
  have dimension:finrank 鈩?(mixedStressPencil j鈧€ (R.normal.row z) 尉).ker=2:=
    ((chart.2.2 _ chart.1).mpr rfl).1
  let old:=P.original j
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j z
    (show R.normal.metric z=met by rw [R.metric_eq]) P.samplingRadius source 0
  have value:old.frequency (z,old.offset z+P.samplingRadius 鈥?source)=
      frozen.directionAt (book:=book) raw P.samplingRadius
        (menu.sourceAngle anchors hx stamp kernel frames j source):=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  have equal:fresh.frequency p=伪 鈥?尉:=(whole.2.2 z hzP t).trans
    (congrArg (fun v:StrongDual 鈩?Model=>伪 鈥?v) (value.trans (fit.2.2 draw).2.symm))
  have ker:(mixedStressPencil j鈧€ (R.normal.row z) (伪 鈥?尉)).ker=
      (mixedStressPencil j鈧€ (R.normal.row z) 尉).ker:=by
    ext u
    change mixedStressPencil j鈧€ (R.normal.row z) (伪 鈥?尉) u=0 鈫?mixedStressPencil j鈧€ (R.normal.row z) 尉 u=0
    simp only [map_smul,_root_.smul_apply,smul_eq_zero,ray,false_or]
  rw [R.tensor_eq,equal,ker,dimension]


section OriginalMomentWordPrices

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 Metric MeasureTheory

variable {cbk:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (fun _ _ k=>nativeSamplingUnitBall k) r}
    (bank:cbk.Anchors 未鈧?未pos 未small)
local notation "momentCore" idx:arg =>
  nominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B q (fun a x=>(fields.2.1 a x).2) (chart idx) j鈧€ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx:arg => (fun (_:momentCore idx) k=>(volume:Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx:arg => (fun (_:momentCore idx) k=>nativeSamplingUnitBall k)

/-- Both surviving letters are read on the full, independent site moment laws. Their
integer coefficients retain the ratio of the two actual band wavelengths. -/
theorem OriginalTerminalTemplates.Anchors.registered_moment_word_cost
    (windows:鈭€i side room,(cbk.template i side room).QuadraticWindows)
    (rp:0<r) (spatial:2鈮) :
    let Idx:=危i:芦喂禄,危side:Bool,危room:cbk.rooms i side,(cbk.template i side room).centers
    let templ:=fun u:Idx=>cbk.template u.1 u.2.1 u.2.2.1
    鈭?蔚鈧€:鈩?0<蔚鈧€ 鈭?鈭僲 d岬?鈩?0<m 鈭?0<d岬?鈭?
    let exponent:=min (1/(2*(m:鈩?)) (1/(4*(n:鈩?))
    0<exponent 鈭?鈭兾?Idx鈫払asis (Fin n) 鈩?(StrongDual 鈩?Model),
      鈭價owBasis:(u:Idx)鈫払asis (Fin n) 鈩?((templ u).nominatedShape u.2.2.2).ker,
      鈭€inverseBound gain:鈩?0鈮?inverseBound鈫?鈮ain鈫掆垉 fee>0,
      鈭€stage:鈩?鈭€par:PhysicalFeedbackParameters n stage,鈭€h:鈩?0<h鈫抙鈮?鈫抙^(par.畏/2)<蔚鈧€鈫?
      let radius:=r*h^par.尾
      鈭€{site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {i鈧?i鈧?芦喂禄} {xm鈧?xm鈧?M}
        (R鈧?OriginalSpatialSiteRoom (h:=qFrame) site i鈧?j鈧€ met (nativeRadialLaws (ordinaryLaw i鈧?)
          (nativeRadialBodies (ordinaryBody i鈧?) radius xm鈧?
        (R鈧?OriginalSpatialSiteRoom (h:=qFrame) site i鈧?j鈧€ met (nativeRadialLaws (ordinaryLaw i鈧?)
          (nativeRadialBodies (ordinaryBody i鈧?) radius xm鈧?
        (tr鈧?OriginalRadialRoomTrace (未鈧?=未鈧? bank R鈧?true)
        (tr鈧?OriginalRadialRoomTrace (未鈧?=未鈧? bank R鈧?true) (j:Fin R鈧?packet.count) (k:Fin R鈧?packet.count),
      let A:=tr鈧?registered_sheet (anchors:=bank) j
      let B鈧?=tr鈧?registered_sheet (anchors:=bank) k
      鈭€z鈧佲垐R鈧?packet.window,鈭€z鈧傗垐R鈧?packet.window,
      鈭€(L:StrongDual 鈩?Model鈮僉[鈩漖StrongDual 鈩?Model),鈥朙.symm.toContinuousLinearMap鈥栤墹 inverseBound鈫?
      鈭€(arity鈧?Fin R鈧?packet.count鈫掆剷) (arity鈧?Fin R鈧?packet.count鈫掆剷)
        (shape鈧?R鈧?packet.arity=fun j=>arity鈧?j+1) (shape鈧?R鈧?packet.arity=fun j=>arity鈧?j+1),
      鈭€{Key:Type*} [DecidableEq Key] (word:Key鈫掆個鈩? (fine:Key鈫払ool),
        (鈭憀鈭坵ord.support,|(word l:鈩?|)鈮? 鈫?鈭€a鈭坵ord.support,鈭€b鈭坵ord.support,a鈮燽 鈫?
        let fast:=decide (鈭僱鈭坵ord.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.尾) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:鈩?*(wave fast/wave (fine l))
        let raw鈧?=frozen_mean_jet R鈧?normal (A.frozen.mark,A.frozen.action) z鈧?
        let raw鈧?=frozen_mean_jet R鈧?normal (B鈧?frozen.mark,B鈧?frozen.action) z鈧?
        let idx:Idx:=鉄╥鈧?true,A.live.room,A.live.center鉄?
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw鈧?2.1 (rowBasis idx l)
        let angle鈧?=radialMomentCommonRead R鈧?packet.sheet R鈧?packet.arity arity鈧?shape鈧?
        let angle鈧?=radialMomentCommonRead R鈧?packet.sheet R鈧?packet.arity arity鈧?shape鈧?
        let f鈧?=fun 胃:radialMomentBody arity鈧?>
          let u:=nativeRadialSourceSplit _ (A.take (R鈧?packet.key j (angle鈧?胃))).val
          (1+radius*(u.2+1/2)) 鈥?A.live.directionAt (book:=cbk) raw鈧?radius u.1
        let f鈧?=fun 胃:radialMomentBody arity鈧?>
          let u:=nativeRadialSourceSplit _ (B鈧?take (R鈧?packet.key k (angle鈧?胃))).val
          (1+radius*(u.2+1/2)) 鈥?L (B鈧?live.directionAt (book:=cbk) raw鈧?radius u.1)
        鈭€shift:StrongDual 鈩?Model,
          ((radialMomentHaar arity鈧?.prod (radialMomentHaar arity鈧?).real
            {x | |(nativeRegisteredPencilMatrix j鈧€ (尾 idx) rows
              (shift+coeff a 鈥?f鈧?x.1+coeff b 鈥?f鈧?x.2)).det|鈮ain*h^par.detLoss} 鈮?
            ((radialOtherSheetMass arity鈧?j).toReal*(radialOtherSheetMass arity鈧?k).toReal)*
              (fee*h^(exponent*par.畏-2*(d岬?鈩?*par.尾)) := by
  classical
  intro Idx templ
  obtain 鉄ㄎ碘個,h蔚,m鈧€,d鈧€,hm,hd,he,尾鈧€,basis,menu鉄?=
    OriginalTerminalTemplates.registered_room_pair_cost (book:=cbk) (anchors:=bank)
      windows (fun _ _ _=>inferInstance) (fun _ _ _=>nativeSamplingUnitBall_compact _) rp spatial
  refine 鉄ㄎ碘個,h蔚,m鈧€,d鈧€,hm,hd,he,尾鈧€,basis,?_鉄?
  intro inverseBound gain nonneg gainNonnegative
  obtain 鉄╢ee,hfee,applyPrice鉄?=menu inverseBound gain nonneg gainNonnegative
  refine 鉄╢ee,hfee,?_鉄?
  intro stage par h hp one thin radius site i鈧?i鈧?xm鈧?xm鈧?R鈧?R鈧?tr鈧?tr鈧?j k A B鈧?
    z鈧?h鈧?z鈧?h鈧?L hL arity鈧?arity鈧?shape鈧?shape鈧?Key inst word fine mass a ha b hb _different
    fast wave coeff raw鈧?raw鈧?idx rows angle鈧?angle鈧?f鈧?f鈧?shift
  let 蟻鈧€:=h^(2*par.尾)
  have magnitudes:=quartic_fastest_coefficients (e:=blockExponent stage) word fine hp one par.beta_pos.le mass
  have paid:=applyPrice stage par h hp one thin R鈧?R鈧?tr鈧?tr鈧?j k z鈧?h鈧?z鈧?h鈧?L hL
    shift (coeff a) (coeff b) 蟻鈧€ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).1 (magnitudes b hb).1
  let event:Set ((nativeRadialBodies (ordinaryBody i鈧? (R鈧?packet.sheet j) (R鈧?packet.arity j))脳
      (nativeRadialBodies (ordinaryBody i鈧? (R鈧?packet.sheet k) (R鈧?packet.arity k))):={u |
    let u鈧?=nativeRadialSourceSplit _ (A.take u.1).val
    let u鈧?=nativeRadialSourceSplit _ (B鈧?take u.2).val
    |(nativeRegisteredPencilMatrix j鈧€ (尾鈧€ idx) rows
      (shift+((1+radius*(u鈧?2+1/2))*coeff a) 鈥?A.live.directionAt (book:=cbk) raw鈧?radius u鈧?1+
        ((1+radius*(u鈧?2+1/2))*coeff b) 鈥?L (B鈧?live.directionAt (book:=cbk) raw鈧?radius u鈧?1))).det|鈮?
      gain*蟻鈧€^n*h^par.畏}
  have proj:=material_radial_moment_pair_price R鈧?packet.sheet R鈧?packet.sheet
    R鈧?packet.arity arity鈧?R鈧?packet.arity arity鈧?shape鈧?shape鈧?j k event
  have power:gain*蟻鈧€^n*h^par.畏=gain*h^par.detLoss:=by
    dsimp only [蟻鈧€,PhysicalFeedbackParameters.detLoss]
    rw [鈫怰eal.rpow_mul_natCast hp.le,mul_assoc,鈫怰eal.rpow_add hp]
    congr 2 <;> ring
  let key鈧?=R鈧?packet.key j 鈭?angle鈧?
  let key鈧?=R鈧?packet.key k 鈭?angle鈧?
  have same:{x:radialMomentBody arity鈧伱梤adialMomentBody arity鈧?|
      |(nativeRegisteredPencilMatrix j鈧€ (尾鈧€ idx) rows
        (shift+coeff a 鈥?f鈧?x.1+coeff b 鈥?f鈧?x.2)).det|鈮ain*h^par.detLoss}=
      Prod.map key鈧?key鈧?鈦宦? event:=by
    ext x
    simp only [event,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,f鈧?f鈧?smul_smul,
      mul_comm (coeff a),mul_comm (coeff b),power,key鈧?key鈧?Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))


/-- The one-letter price on the actual full site law uses the ordinary
ratio in this room and the mass of every other sheet in that site. -/
theorem OriginalRadialRoomTrace.ordinary_moment_word_cost
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {stage:鈩晑
    (par:PhysicalFeedbackParameters n stage) {h:鈩潁 (hp:0<h) (one:h鈮?) (rp:0<r)
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) (r*h^par.尾) xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? bank R true) (j:Fin R.packet.count)
    (arity:Fin R.packet.count鈫掆剷) (shape:R.packet.arity=fun j=>arity j+1) (z:Model) (hz:z鈭圧.packet.window) :
    let key:=R.packet.key j 鈭?radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
    (radialMomentHaar arity).real (spectralFailure (R.packet.fieldRatio j z 鈭?key) (h^par.畏))鈮?
      ((radialOtherSheetMass arity j).toReal*(bank.ordinaryRatioBudget/r))*h^(par.畏-par.尾) := by
  intro key
  let bad:=spectralFailure (R.packet.fieldRatio j z) (h^par.畏)
  have localCost:=trace.ordinary_sheet_price (anchors:=bank) (fun _ _=>inferInstance)
    (fun _ l=>nativeSamplingUnitBall_compact l) j z hz (h^par.畏) (Real.rpow_nonneg hp.le _)
    (Real.rpow_le_one hp.le one par.eta_pos.le)
  have projected:=material_radial_moment_event_price R.packet.sheet R.packet.arity arity shape j bad
  have reading:spectralFailure (R.packet.fieldRatio j z 鈭?key) (h^par.畏)=key 鈦宦? bad:=by
    ext 胃
    rfl
  rw [reading]
  refine projected.trans ((mul_le_mul_of_nonneg_left localCost ENNReal.toReal_nonneg).trans_eq ?_)
  rw [Real.rpow_sub hp]
  ring


end OriginalMomentWordPrices

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
