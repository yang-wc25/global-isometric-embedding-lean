import CriticalEmbedding.Coefficients.NativeElectionReachedDensities

/-! Modular slice `NativeElectionDensityWindows` extracted from `NativeSmoothedShapeElection.lean`. -/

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

include hh rawSmooth in
/-- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/

section DensityStageWindows

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09
open scoped NNReal

variable (charge : 鈩? (schedule : Fin (芦D禄.beforePulse + 1) 鈫?鈩?
  (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f
    ((electedInnerDebit 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code 蠂 weight weak fields (fun _ _ => 1)
      (fun k : Fin 芦D禄.beforePulse => prefixRatio schedule k.castSucc)
      (prefixRatio schedule (Fin.last 芦D禄.beforePulse)) (totalRatio 蟿 schedule) strength).family A) A price 畏 u)
  (chosenSeeds : OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
    pl.smooth hh pl.immersive pl.door rooms names)
local notation "runOrd" t:arg => (fun k : Fin bCount => prefixRatio t k.castSucc)
local notation "runPulse" t:arg => prefixRatio t (Fin.last bCount)
local notation "runDebit" t:arg => Hdebit 蔚 (runOrd t) (runPulse t) (totalRatio 蟿 t) strength
local notation "runColumns" => actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member鈧?
local notation "runTrajectory" => realize (n:=n) innerData runColumns (referenceGraph u physicalHeight s) width
  (fun k => A*prefixRatio schedule k.castSucc) pulseWidth (A*(runPulse schedule))
local notation "runLocal" => Window (Register n) (physicalTerminalLabels (runDebit schedule))
  (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRun
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage)
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j) (guard:鈩? (positive:0<guard)
    (L 伪鈧€:鈩? (shapeOrder paidGrade:鈩? (fixedCost:鈩?
    (history:芦喂禄鈫扝istoryPrices) (componentCaps:芦喂禄鈫扚undedShapeCaps) : Prop :=
    鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      鈭?correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (h伪:=initialCaps) (guard:=guard) (hg:=positive),
      鈭?installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks requestCaps guard positive) 鈭?
      鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:鈩?+2) 鈭?
      鈭?starts : 芦喂禄鈫扢odel鈫抮unLocal,(鈭€ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) 鈭?
        (鈭€ a鈭坮ooms.centers,鈭€ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center) 鈭?
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center)) 鈭?
        quote.DensityStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          installedHeight.1 geometry requestCaps guard positive 渭pos 渭one parAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindows
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage)
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j)
    (guard:鈩? (positive:0<guard) (L 伪鈧€ axisCost initialCost:鈩? (shapeOrder paidGrade:鈩?
    (upper lower stageCost columnCost fixedCost:鈩? (history:芦喂禄鈫扝istoryPrices)
    (componentCaps:芦喂禄鈫扚undedShapeCaps) : Prop :=
    鈭?seeds鈧?OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
      pl.smooth hh pl.immersive pl.door rooms names,
      鈭?last>0,鈭€ requested>0,鈭?base:Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮equested 鈭?(base:鈩?鈮? 鈭?(base:鈩?鈮ast/2 鈭?
        RawHorizontalNativeTables atlas g鈧€ ((runDebit schedule).family A) u (A*totalRatio 蟿 schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base 鈭?
        鈭?(widths:Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(鈭€ k,(widths k:鈩?鈮ase) 鈭?(p:鈩?鈮ase 鈭?
          (e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (h伪:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j鈧€ tol L 伪鈧€ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength 蟿 schedule A price 畏 u pl seeds鈧?base widths p e 鈭?
          quote.DensityRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds鈧?
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt 渭pos 渭one requestCaps initialCaps guard positive
            L 伪鈧€ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (blocks.block 1).grade)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.DensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain 鉄╟hosen,last,hLast,serve鉄?=source
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?applyStages鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧??_鉄?
  exact quote.all_reached_densities (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
    (A:=A) (price:=price) (畏:=畏) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap鈧?
    (蟿:=蟿) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors鈧?
    charts compact isHaar heightOk.1 geometry cover L 伪鈧€ guard hg request starts 渭pos 渭one
    parAt comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRunWithOrders
    (grades:PaidMaterialGrades n) {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j) (guard:鈩? (positive:0<guard)
    (L 伪鈧€:鈩? (shapeOrder paidGrade:鈩? (fixedCost:鈩?
    (history:芦喂禄鈫扝istoryPrices) (componentCaps:芦喂禄鈫扚undedShapeCaps) (keepInitial:Bool:=false) : Prop :=
    鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      鈭?correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (h伪:=initialCaps) (guard:=guard) (hg:=positive),
      鈭?installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks requestCaps guard positive) 鈭?
      鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:鈩?+2) 鈭?
      鈭?starts : 芦喂禄鈫扢odel鈫抮unLocal,(鈭€ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) 鈭?
        (鈭€ a鈭坮ooms.centers,鈭€ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center) 鈭?
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center)) 鈭?
        quote.DensityStagesWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive 渭pos 渭one parAt lossAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindowsWithOrders
    (grades:PaidMaterialGrades n) {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j)
    (guard:鈩? (positive:0<guard) (L 伪鈧€ axisCost initialCost:鈩? (shapeOrder paidGrade:鈩?
    (upper lower stageCost columnCost fixedCost:鈩? (history:芦喂禄鈫扝istoryPrices)
    (componentCaps:芦喂禄鈫扚undedShapeCaps) (keepInitial:Bool:=false) : Prop :=
    鈭?seeds鈧?OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
      pl.smooth hh pl.immersive pl.door rooms names,
      鈭?last>0,鈭€ requested>0,鈭?base:Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮equested 鈭?(base:鈩?鈮? 鈭?(base:鈩?鈮ast/2 鈭?
        RawHorizontalNativeTables atlas g鈧€ ((runDebit schedule).family A) u (A*totalRatio 蟿 schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base 鈭?
        鈭?(widths:Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(鈭€ k,(widths k:鈩?鈮ase) 鈭?(p:鈩?鈮ase 鈭?
          (e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (h伪:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j鈧€ tol L 伪鈧€ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength 蟿 schedule A price 畏 u pl seeds鈧?base widths p e 鈭?
          quote.DensityRunWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds鈧?
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt lossAt 渭pos 渭one requestCaps initialCaps guard positive
            L 伪鈧€ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows_with_orders
    (grades:PaidMaterialGrades n) {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss true (parAt stage) (blockExponent stage) (lossAt stage))
    (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindowsWithOrders (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) (keepInitial:Bool:=false) :
    quote.DensityWindowsWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt lossAt 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain 鉄╟hosen,last,hLast,serve鉄?=source
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?applyStages鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧??_鉄?
  exact quote.all_reached_densities_with_orders (keepInitial:=keepInitial) (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
    (A:=A) (price:=price) (畏:=畏) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap鈧?
    (蟿:=蟿) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors鈧?
    charts compact isHaar heightOk.1 geometry cover L 伪鈧€ guard hg request starts 渭pos 渭one
    parAt lossAt wide sampled comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

theorem physical_fixed_flight_loss {stage:鈩晑 (par:PhysicalFeedbackParameters n stage) :
    let loss:=blockExponent stage/640-par.尾
    par.畏鈮oss 鈭?materialWindowLoss true par (blockExponent stage) loss 鈭?
      blockExponent stage/2-par.尾-loss=blockExponent stage/2-blockExponent stage/640 := by
  intro loss
  have n尾:0鈮?*(n:鈩?*par.尾:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
  have det:=par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  refine 鉄?_,?_,?_鉄?
  路 dsimp only [loss]
    linarith only [det,n尾,par.fine_width,blockExponent_pos stage]
  路 change blockExponent stage-blockExponent stage/256鈮lockExponent stage-2*par.尾-2*loss
    dsimp only [loss]
    linarith only [blockExponent_pos stage]
  路 dsimp only [loss]
    ring


def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryRun
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩? (tolerance:鈩曗啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j) (guard:鈩? (positive:0<guard)
    (L 伪鈧€:鈩? (shapeOrder paidGrade:鈩? (fixedCost:鈩?
    (history:芦喂禄鈫扝istoryPrices) (componentCaps:芦喂禄鈫扚undedShapeCaps) : Prop :=
    鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      鈭?correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (h伪:=initialCaps) (guard:=guard) (hg:=positive),
      鈭?installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks requestCaps guard positive) 鈭?
      鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:鈩?+2) 鈭?
      鈭?starts : 芦喂禄鈫扢odel鈫抮unLocal,(鈭€ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) 鈭?
        (鈭€ a鈭坮ooms.centers,鈭€ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center) 鈭?
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center)) 鈭?
        quote.SpatialPrimaryStages (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive 渭pos 渭one parAt tolerance

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryWindows
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩? (tolerance:鈩曗啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j)
    (guard:鈩? (positive:0<guard) (L 伪鈧€ axisCost initialCost:鈩? (shapeOrder paidGrade:鈩?
    (upper lower stageCost columnCost fixedCost:鈩? (history:芦喂禄鈫扝istoryPrices)
    (componentCaps:芦喂禄鈫扚undedShapeCaps) : Prop :=
    鈭?seeds鈧?OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
      pl.smooth hh pl.immersive pl.door rooms names,
      鈭?last>0,鈭€ requested>0,鈭?base:Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮equested 鈭?(base:鈩?鈮? 鈭?(base:鈩?鈮ast/2 鈭?
        RawHorizontalNativeTables atlas g鈧€ ((runDebit schedule).family A) u (A*totalRatio 蟿 schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base 鈭?
        鈭?(widths:Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(鈭€ k,(widths k:鈩?鈮ase) 鈭?(p:鈩?鈮ase 鈭?
          (e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (h伪:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j鈧€ tol L 伪鈧€ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength 蟿 schedule A price 畏 u pl seeds鈧?base widths p e 鈭?
          quote.SpatialPrimaryRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds鈧?
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt tolerance 渭pos 渭one requestCaps initialCaps guard positive
            L 伪鈧€ shapeOrder paidGrade fixedCost history componentCaps

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_spatial_primary_windows
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (蟽angle:鈩曗啋鈩? (nonnegative:鈭€stage,0鈮は僡ngle stage)
    (tolerance:鈩曗啋鈩? (tolerancePos:鈭€stage,0<tolerance stage)
    (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (initial:let p:=nativeGridFeedbackDepth n 0-520
      let N:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
      let K:=quote.spatialSourcePrice geometry (parAt 0) p N quote.initialJointFee (quote.solvedSourceFees geometry)
      鈭€ h,0<h鈫抙鈮?installedQuarticAmplitude atlas blocks request guard hg 鈫掆垁x:鈩?
        (x=blockExponent 0 鈭?x=blockExponent 0+2*(parAt 0).尾) 鈫?
        let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
        K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance 0*h^(9/8:鈩? 鈭?Real.sqrt (h^x)鈮)
    (source:quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.SpatialPrimaryWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt (fun j h=>r*h^(蟽angle j)) tolerance 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain 鉄╟hosen,last,hLast,serve鉄?=source
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?applyStages鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧??_鉄?
  have density:=quote.density_stages_on_sampled_angles (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
    (A:=A) (price:=price) (畏:=畏) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap鈧?
    (蟿:=蟿) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors鈧?
    蟽angle nonnegative charts compact isHaar heightOk.1 geometry cover L 伪鈧€ guard hg request pos starts 渭pos 渭one
    parAt (fun k=>blockExponent k/640-(parAt k).尾) (fun k=>(physical_fixed_flight_loss (parAt k)).1)
    (fun k=>(physical_fixed_flight_loss (parAt k)).2.1) comparison velocity ordinary
    (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid
  exact quote.priced_primary_stages_at_angular_radius (keepLayout:=true) (useGrid:=true)
    (angularAt:=fun j h=>r*h^(蟽angle j)) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
    (A:=A) (price:=price) (畏:=畏) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors鈧?
    heightOk.1 geometry charts cover request guard hg 渭pos 渭one parAt tolerance tolerancePos density initial

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRunWithRowPrices
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j) (guard:鈩? (positive:0<guard)
    (L 伪鈧€:鈩? (shapeOrder paidGrade:鈩? (fixedCost:鈩?
    (history:芦喂禄鈫扝istoryPrices) (componentCaps:芦喂禄鈫扚undedShapeCaps)
    (positiveCost:Option (鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop):=none) : Prop :=
    鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      鈭?correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (h伪:=initialCaps) (guard:=guard) (hg:=positive),
      鈭?installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks requestCaps guard positive) 鈭?
      鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:鈩?+2) 鈭?
      鈭?starts : 芦喂禄鈫扢odel鈫抮unLocal,(鈭€ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) 鈭?
        (鈭€ a鈭坮ooms.centers,鈭€ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center) 鈭?
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center)) 鈭?
        鈭?rowCost inverseCost : 鈩曗啋鈩?
          rowCost 0=max 1 (tol+quote.Kfast+quote.畏) 鈭?inverseCost 0=quote.K 鈭?
          quote.RadialDensityStagesWithRowPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
            (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive 渭pos 渭one parAt (fun k=>blockExponent k/640-(parAt k).尾)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRun
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j) (guard:鈩? (positive:0<guard)
    (L 伪鈧€:鈩? (shapeOrder paidGrade:鈩? (fixedCost:鈩?
    (history:芦喂禄鈫扝istoryPrices) (componentCaps:芦喂禄鈫扚undedShapeCaps)
    (positiveCost:Option (鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop):=none) : Prop :=
    鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      鈭?correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (h伪:=initialCaps) (guard:=guard) (hg:=positive),
      鈭?installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks requestCaps guard positive) 鈭?
      鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:鈩?+2) 鈭?
      鈭?starts : 芦喂禄鈫扢odel鈫抮unLocal,(鈭€ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) 鈭?
        (鈭€ a鈭坮ooms.centers,鈭€ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center) 鈭?
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (蟿:=蟿) (terminalWidth:=terminalWidth)
            i a center (starts i center)) 鈭?
        quote.RadialDensityStagesWithOrders (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive 渭pos 渭one parAt (fun k=>blockExponent k/640-(parAt k).尾)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindowsWithRowPrices
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j)
    (guard:鈩? (positive:0<guard) (L 伪鈧€ axisCost initialCost:鈩? (shapeOrder paidGrade:鈩?
    (upper lower stageCost columnCost fixedCost:鈩? (history:芦喂禄鈫扝istoryPrices)
    (componentCaps:芦喂禄鈫扚undedShapeCaps)
    (positiveCost:Option (鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop):=none) : Prop :=
    鈭?seeds鈧?OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
      pl.smooth hh pl.immersive pl.door rooms names,
      鈭?last>0,鈭€ requested>0,鈭?base:Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮equested 鈭?(base:鈩?鈮? 鈭?(base:鈩?鈮ast/2 鈭?
        RawHorizontalNativeTables atlas g鈧€ ((runDebit schedule).family A) u (A*totalRatio 蟿 schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base 鈭?
        鈭?(widths:Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(鈭€ k,(widths k:鈩?鈮ase) 鈭?(p:鈩?鈮ase 鈭?
          (e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (h伪:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j鈧€ tol L 伪鈧€ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength 蟿 schedule A price 畏 u pl seeds鈧?base widths p e 鈭?
          quote.RadialDensityRunWithRowPrices (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds鈧?
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt 渭pos 渭one requestCaps initialCaps guard positive
            L 伪鈧€ shapeOrder paidGrade fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindows
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule) (渭one:A*totalRatio 蟿 schedule鈮?)
    (requestCaps:鈩曗啋鈩? (initialCaps:鈭€ j,0<requestCaps j)
    (guard:鈩? (positive:0<guard) (L 伪鈧€ axisCost initialCost:鈩? (shapeOrder paidGrade:鈩?
    (upper lower stageCost columnCost fixedCost:鈩? (history:芦喂禄鈫扝istoryPrices)
    (componentCaps:芦喂禄鈫扚undedShapeCaps)
    (positiveCost:Option (鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop):=none) : Prop :=
    鈭?seeds鈧?OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
      pl.smooth hh pl.immersive pl.door rooms names,
      鈭?last>0,鈭€ requested>0,鈭?base:Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮equested 鈭?(base:鈩?鈮? 鈭?(base:鈩?鈮ast/2 鈭?
        RawHorizontalNativeTables atlas g鈧€ ((runDebit schedule).family A) u (A*totalRatio 蟿 schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base 鈭?
        鈭?(widths:Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(鈭€ k,(widths k:鈩?鈮ase) 鈭?(p:鈩?鈮ase 鈭?
          (e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (h伪:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j鈧€ tol L 伪鈧€ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength 蟿 schedule A price 畏 u pl seeds鈧?base widths p e 鈭?
          quote.RadialDensityRun (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds鈧?
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt 渭pos 渭one requestCaps initialCaps guard positive
            L 伪鈧€ shapeOrder paidGrade fixedCost history componentCaps

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows_with_row_prices
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (蟽angle:鈩曗啋鈩? (nonnegative:鈭€stage,0鈮は僡ngle stage)
    (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg鈮uote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithRowPrices (keepRows:=true) (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPrices (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt (fun j h=>r*h^(蟽angle j)) 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain 鉄╟hosen,last,hLast,serve鉄?=source
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?applyStages鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧??_鉄?
  let angularAt:=fun k (h:鈩?=>r*h^(蟽angle k)
  have radiusPos:0<r:=未pos.trans_le 未small
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:鈩? (h:鈩? (hp:0<h) (used:h鈮?installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h鈭圛oc 0 r:=
    鉄╩ul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))鉄?
  obtain 鉄╮owCost,inverseCost,firstRow,firstInverse,stagesWithRows鉄?:=
    applyStages (fun _=>32) (by intro; norm_num) rfl
  refine 鉄╮owCost,inverseCost,firstRow,firstInverse,?_鉄?
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.row_prices_at_angular_radius
      (rowCost:=rowCost) (inverseCost:=inverseCost)
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors鈧? (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap鈧?
      (蟿:=蟿) (blocks:=blocks) quote heightOk.1 request guard hg starts L 伪鈧€ (fun _=>32)
      stagesWithRows angularAt allowed
  exact quote.all_reached_radial_densities_with_row_prices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors鈧? (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
    (A:=A) (price:=price) (畏:=畏) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap鈧? (蟿:=蟿) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L 伪鈧€ guard hg request starts 渭pos 渭one parAt (fun k=>blockExponent k/640-(parAt k).尾)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (蟽angle:鈩曗啋鈩? (nonnegative:鈭€stage,0鈮は僡ngle stage)
    (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg鈮uote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt (fun j h=>r*h^(蟽angle j)) 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain 鉄╟hosen,last,hLast,serve鉄?=source
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?applyStages鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧??_鉄?
  let angularAt:=fun k (h:鈩?=>r*h^(蟽angle k)
  have radiusPos:0<r:=未pos.trans_le 未small
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:鈩? (h:鈩? (hp:0<h) (used:h鈮?installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h鈭圛oc 0 r:=
    鉄╩ul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))鉄?
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors鈧? (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap鈧?
      (蟿:=蟿) (blocks:=blocks) quote heightOk.1 request guard hg starts L 伪鈧€ (fun _=>32)
      (applyStages (fun _=>32) (by intro; norm_num) rfl) angularAt allowed
  exact quote.all_reached_radial_densities (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors鈧? (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio 蟿 schedule) (strength:=strength)
    (A:=A) (price:=price) (畏:=畏) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap鈧? (蟿:=蟿) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L 伪鈧€ guard hg request starts 渭pos 渭one parAt (fun k=>blockExponent k/640-(parAt k).尾)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps_and_row_prices
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (pay:鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop)
    (purchase:鈭€k:鈩?鈭€slow joint eps:鈩?0<eps鈫掆垉entry>0,鈭€h:鈩?0<h鈫抙鈮ntry鈫抪ay k slow joint eps h)
    (windows:quote.RadialDensityWindowsWithRowPrices (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPrices (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain 鉄╟hosen,last,hLast,serve鉄?=windows
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,stagesAt鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,?_鉄?
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain 鉄╯lot,member,perCenter鉄?=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine 鉄╯lot,member,?_鉄?
  intro center
  obtain 鉄╫ne,caps,below,initial,fixed,late,table,points鉄?=perCenter center
  refine 鉄╫ne,caps,below,initial,fixed,?_,table,points鉄?
  intro k notZero
  have hc:caps k鈮in (ceiling k) (entry k):=late k notZero
  refine 鉄╤c.trans (min_le_left _ _),?_鉄?
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (angularAt:鈩曗啋鈩濃啋鈩?
    (渭pos:0<A*totalRatio 蟿 schedule)
    (渭one:A*totalRatio 蟿 schedule鈮?)
    (request:鈩曗啋鈩? (pos:鈭€j,0<request j) (guard:鈩? (hg:0<guard) (L 伪鈧€ axis initialCost:鈩?
    (shapeOrder paidGrade:鈩? (upper lower stages column bill:鈩?
    (hist:芦喂禄鈫扝istoryPrices) (fees:芦喂禄鈫扚undedShapeCaps)
    (pay:鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop)
    (purchase:鈭€k:鈩?鈭€slow joint eps:鈩?0<eps鈫掆垉entry>0,鈭€h:鈩?0<h鈫抙鈮ntry鈫抪ay k slow joint eps h)
    (windows:quote.RadialDensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindows (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt 渭pos 渭one request pos guard hg L 伪鈧€ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain 鉄╟hosen,last,hLast,serve鉄?=windows
  refine 鉄╟hosen,last,hLast,?_鉄?
  intro desired hd
  obtain 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?slow,joint,zero,stagesAt鉄?=serve desired hd
  refine 鉄╞ase,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors鈧?corr,heightOk,
    first,cap鈧?hcap,starts,valid鈧?columns鈧?slow,joint,zero,?_鉄?
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain 鉄╯lot,member,perCenter鉄?=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine 鉄╯lot,member,?_鉄?
  intro center
  obtain 鉄╫ne,caps,below,initial,fixed,late,table,points鉄?=perCenter center
  refine 鉄╫ne,caps,below,initial,fixed,?_,table,points鉄?
  intro k notZero
  have hc:caps k鈮in (ceiling k) (entry k):=late k notZero
  refine 鉄╤c.trans (min_le_left _ _),?_鉄?
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

end DensityStageWindows

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
