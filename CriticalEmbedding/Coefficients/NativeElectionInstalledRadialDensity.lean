import CriticalEmbedding.Coefficients.NativeElectionFixedFlightInstallation

/-! Modular slice `NativeElectionInstalledRadialDensity` extracted from `NativeSmoothedShapeElection.lean`. -/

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

def OriginalRadialPrimaryInstallationFor (registered:Bool) {tol:鈩潁 (r:鈩? : Prop :=
    鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.sampledBookPrices true 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      鈭?early>0,鈭€ (parAt:鈭€k,PhysicalFeedbackParameters n k) (degrees:鈩曗啋鈩?,
      let par:=parAt 0
      鈭?slots:鈩曗啋鈩?鈭?reserve velocity:鈩曗啋鈩?
        (鈭€k,0<slots k 鈭?0<reserve k 鈭?0<velocity k 鈭?鈭€c鈮も垜i:芦喂禄,Fintype.card (bank.Label i true),
          鈭€arity:Fin c鈫掆剷,(鈭€j,arity j鈮ank.momentArityBound)鈫?
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) 鈭?
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)鈮elocity k) 鈭?
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      鈭僣oord:鈩?鈭僡ngular:鈩曗啋鈩?bank.RadialAngularInventory degrees observer coord angular 鈭?
      鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      鈭€ costs:鈩曗啋NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      radialChargeRequest registered (fun charges=>
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:鈩?
      let accept:=fun upperBound:鈩?=>
        鈭?taylorEntry>0,taylorEntry鈮in 1 upperBound 鈭?taylorEntry鈮riginalChargedMeshCap atlas geometry 0 鈭?
          taylorEntry鈮riginalChargedGridRowCap par (detPrice 0) 鈭?
          (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
            let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩?) 鈭?
        (((9/8:鈩?<((degrees 0+1:鈩?:鈩?*par.尾) 鈫?鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫?
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) 鈭?
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
          (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
          (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
            (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.畏 (1+32) 螞 geometricEntry H max渭) 鈭?
        鈭?mc:鈩?鈭?mcPos:0<mc,mc鈮eometricEntry 鈭?mc鈮deEntry 鈭?WeightMetricAllowance g atlas mc 鈭?
        鈭€ request:鈩曗啋鈩?鈭€ req:鈭€ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h鈧€ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h鈧€ 鈭?h鈧€鈮equest 0 鈭?h鈧€鈮eometricEntry 鈭?h鈧€鈮deEntry 鈭?
            鈭€ budget:鈩曗啋鈩?budget 0=initial 0 鈫?
              installedQuarticAmplitude atlas chosen budget room positive=h鈧€ 鈭?
              鈭€ amplitude:鈩?0<amplitude鈫抋mplitude鈮?installedQuarticAmplitude atlas chosen budget room positive 鈫?
                amplitude鈮eometricEntry 鈭?amplitude鈮deEntry 鈭?
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.尾+par.畏)鈮?/2) 鈭?
            (鈭€h:鈩?0<h鈫抙鈮鈧€鈫抮egisteredReturnAt registered
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) 鈭?
            ((9/8:鈩?<((degrees 0+1:鈩?:鈩?*par.尾 鈫?鈭€h:鈩?0<h鈫抙鈮鈧€鈫?
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) 鈭?鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
            鈭?axisPrice>(0:鈩?,鈭?initialPrice鈮?2:鈩?,鈭?upper : 鈩?鈭?lower>0,鈭?stages>0,鈭?column>0,鈭?fund>0,鈭?hist : 芦喂禄 鈫?HistoryPrices,
            鈭?fees : 芦喂禄 鈫?FundedShapeCaps,鈭?bill鈮?0:鈩?,
            鈭?H>0,鈭?max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
              (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.畏
              (1+32) 螞 geometricEntry H max渭 鈭?
            鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
            鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
            鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
              鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
              鈭?渭pos:0<A*totalRatio 蟿 t,鈭?渭one:A*totalRatio 蟿 t鈮?,A*totalRatio 蟿 t鈮ax渭 鈭?
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let par鈧?=parAt k
                 let depth鈧?=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depth鈧?(0:Fin 2).castSucc+3
                 registeredReturnAt registered (entry k slow joint eps) h (OriginalChargedRowReturnAt par鈧?(detPrice k) h) 鈭?
                 ((9/8:鈩?<((degrees k+1:鈩?:鈩?*par鈧?尾 鈫?
                   quote.RadialPrimaryBudget geometry par鈧?(depth鈧?520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).尾) 渭pos 渭one initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      鈭€ upperBound>0,accept upperBound)

def OriginalRadialPrimaryInstallationWithRowPrices {tol:鈩潁 (r:鈩? : Prop :=
  OriginalRadialPrimaryInstallationFor false (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
    (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r

def OriginalRadialDensityInstallationWithRowPrices {tol:鈩潁 (r:鈩? : Prop :=
    鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.sampledBookPrices true 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      鈭?early>0,鈭€ (parAt:鈭€k,PhysicalFeedbackParameters n k) (degrees:鈩曗啋鈩?,
      let par:=parAt 0
      鈭?slots:鈩曗啋鈩?鈭?reserve velocity:鈩曗啋鈩?
        (鈭€k,0<slots k 鈭?0<reserve k 鈭?0<velocity k 鈭?鈭€c鈮も垜i:芦喂禄,Fintype.card (bank.Label i true),
          鈭€arity:Fin c鈫掆剷,(鈭€j,arity j鈮ank.momentArityBound)鈫?
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) 鈭?
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)鈮elocity k) 鈭?
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      鈭僣oord:鈩?鈭僡ngular:鈩曗啋鈩?bank.RadialAngularInventory degrees observer coord angular 鈭?
      鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:鈩?=>
        鈭?taylorEntry>0,taylorEntry鈮in 1 upperBound 鈭?taylorEntry鈮riginalChargedMeshCap atlas geometry 0 鈭?
          (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
            let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩?) 鈭?
        (((9/8:鈩?<((degrees 0+1:鈩?:鈩?*par.尾) 鈫?鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫?
          (r*h^par.尾)^(degrees 0+1)*angularFee鈮olerance*h^(9/8:鈩? 鈭?
          鈭€x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) 鈫?
            Real.sqrt (h^x)鈮?1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128) 鈭?
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
          (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
          (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
            (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.畏 (1+32) 螞 geometricEntry H max渭) 鈭?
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
              (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.畏
              (1+32) 螞 geometricEntry H max渭 鈭?
            鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
            鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
            鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
              鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
              鈭?渭pos:0<A*totalRatio 蟿 t,鈭?渭one:A*totalRatio 蟿 t鈮?,A*totalRatio 蟿 t鈮ax渭 鈭?
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let par鈧?=parAt k
                 let depth鈧?=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depth鈧?(0:Fin 2).castSucc+3
                 (9/8:鈩?<((degrees k+1:鈩?:鈩?*par鈧?尾 鈫?
                   (r*h^par鈧?尾)^(degrees k+1)*quote.radialStageMomentFee geometry par鈧?
                     (depth鈧?520) (observer k) orders (degrees k) slow joint (angular k) coord
                   鈮ps*h^(9/8:鈩? 鈭?鈭€x:鈩?(x=blockExponent k 鈭?x=blockExponent k+2*par鈧?尾) 鈫?
                     Real.sqrt (h^x)鈮?1+32:鈩?*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).尾) 渭pos 渭one initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      鈭€ upperBound>0,accept upperBound

def OriginalRadialDensityInstallation {tol:鈩潁 (r:鈩? : Prop :=
    鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.sampledBookPrices true 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      鈭?early>0,鈭€ (parAt:鈭€k,PhysicalFeedbackParameters n k) (degrees:鈩曗啋鈩?,
      let par:=parAt 0
      鈭?slots:鈩曗啋鈩?鈭?reserve velocity:鈩曗啋鈩?
        (鈭€k,0<slots k 鈭?0<reserve k 鈭?0<velocity k 鈭?鈭€c鈮も垜i:芦喂禄,Fintype.card (bank.Label i true),
          鈭€arity:Fin c鈫掆剷,(鈭€j,arity j鈮ank.momentArityBound)鈫?
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) 鈭?
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)鈮elocity k) 鈭?
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      鈭僣oord:鈩?鈭僡ngular:鈩曗啋鈩?bank.RadialAngularInventory degrees observer coord angular 鈭?
      鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:鈩?=>
        鈭?taylorEntry>0,taylorEntry鈮in 1 upperBound 鈭?taylorEntry鈮riginalChargedMeshCap atlas geometry 0 鈭?
          (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
            let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩?) 鈭?
        (((9/8:鈩?<((degrees 0+1:鈩?:鈩?*par.尾) 鈫?鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫?
          (r*h^par.尾)^(degrees 0+1)*angularFee鈮olerance*h^(9/8:鈩? 鈭?
          鈭€x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) 鈫?
            Real.sqrt (h^x)鈮?1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128) 鈭?
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
          (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
          (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
            (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.畏 (1+32) 螞 geometricEntry H max渭) 鈭?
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
              (chosen.block 0).grade J L 伪 early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.畏
              (1+32) 螞 geometricEntry H max渭 鈭?
            鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
            鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
            鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
              鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
              鈭?渭pos:0<A*totalRatio 蟿 t,鈭?渭one:A*totalRatio 蟿 t鈮?,A*totalRatio 蟿 t鈮ax渭 鈭?
              quote.RadialDensityWindows (positiveCost:=some (fun k slow joint eps h=>
                 let par鈧?=parAt k
                 let depth鈧?=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depth鈧?(0:Fin 2).castSucc+3
                 (9/8:鈩?<((degrees k+1:鈩?:鈩?*par鈧?尾 鈫?
                   (r*h^par鈧?尾)^(degrees k+1)*quote.radialStageMomentFee geometry par鈧?
                     (depth鈧?520) (observer k) orders (degrees k) slow joint (angular k) coord
                   鈮ps*h^(9/8:鈩? 鈭?鈭€x:鈩?(x=blockExponent k 鈭?x=blockExponent k+2*par鈧?尾) 鈫?
                     Real.sqrt (h^x)鈮?1+32:鈩?*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).尾) 渭pos 渭one initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      鈭€ upperBound>0,accept upperBound

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps (registered:Bool)
    {tol:鈩潁 (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialPrimaryInstallationFor registered (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,serve鉄?=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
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
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:鈩?=>
    finite_radial_moment_layouts (鈭慽:芦喂禄,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine 鉄╯lots,reserves,velocities,fun k=>鉄╤slots k,hres k,hvel k,layouts k鉄??_鉄?
  intro observer
  obtain 鉄╟oord,angular,inventory鉄?=bank.radial_moment_jet_costs cash.1 degrees observer
  refine 鉄╟oord,angular,inventory,?_鉄?
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:鈩?
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain 鉄╝ngleCap,positive,_,spent鉄?=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain 鉄╰aylor,ht,below,ratios,spend鉄?=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor鈮hared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor鈮ourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor鈮in 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor鈮in (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor鈮riginalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor鈮in angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor鈮ngleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor鈮riginalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine 鉄╰aylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_鉄?
  intro entry
  obtain 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=spend
  refine 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_鉄?
  intro request hp initial paid G h鈧€
  obtain 鉄╪umeric,minHeld,one,chooseHeld鉄?=respond request hp
  have firstSmall:h鈧€鈮aylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine 鉄ㄢ煥numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))鉄?minHeld,one,?_鉄?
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
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=A鈧?
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).尾) (fun k=>(parAt k).beta_pos.le)
    渭pos 渭one initial paid guard hg L 伪 axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (蟿:=蟿) (A:=A鈧? (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).尾) 渭pos 渭one initial paid guard hg L 伪 axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depth鈧?=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depth鈧?(0:Fin 2).castSucc+3
  obtain 鉄╡ntry鈧?h鈧?_,angularBound鉄?=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:鈩?
  refine 鉄╩in entry鈧?common,lt_min h鈧?(lt_min rowPos sourceGate.property),?_鉄?
  intro h pos used
  have paid:h鈮ommon:=used.trans (min_le_right _ _)
  exact 鉄╮egisteredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))鉄?

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets
    {tol:鈩潁 (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialPrimaryInstallationWithRowPrices (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps false (hh:=hh)
    (rawSmooth:=rawSmooth) sample tolPos charts compact metricPos isHaar mass unitCutoff refSmooth refImm
    rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices
    {tol:鈩潁 (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialDensityInstallationWithRowPrices (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,serve鉄?=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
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
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:鈩?=>
    finite_radial_moment_layouts (鈭慽:芦喂禄,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine 鉄╯lots,reserves,velocities,fun k=>鉄╤slots k,hres k,hvel k,layouts k鉄??_鉄?
  intro observer
  obtain 鉄╟oord,angular,inventory鉄?=bank.radial_moment_jet_costs cash.1 degrees observer
  refine 鉄╟oord,angular,inventory,?_鉄?
  intro K tolerance hK hTol angularFee accept cap capPos
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain 鉄╝ngleCap,positive,_,spent鉄?=quote.radial_stage_moment_entry geometry par p N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain 鉄╰aylor,ht,below,ratios,spend鉄?=entries par K tolerance hK hTol
    (min cap (min angleCap (originalChargedMeshCap atlas geometry 0)))
    (lt_min capPos (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1))
  have observable:taylor鈮in 1 cap:=le_min (below.trans (min_le_left _ _))
    (below.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have both:taylor鈮in angleCap (originalChargedMeshCap atlas geometry 0):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have angularPaid:taylor鈮ngleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor鈮riginalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine 鉄╰aylor,ht,observable,meshPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_鉄?
  intro entry
  obtain 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=spend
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
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=A鈧?
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).尾) (fun k=>(parAt k).beta_pos.le)
    渭pos 渭one initial paid guard hg L 伪 axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (蟿:=蟿) (A:=A鈧? (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).尾) 渭pos 渭one initial paid guard hg L 伪 axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depth鈧?=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depth鈧?(0:Fin 2).castSucc+3
  obtain 鉄╡ntry鈧?h鈧?_,angularBound鉄?=quote.radial_stage_moment_entry geometry (parAt k)
    (depth鈧?520) (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  exact 鉄╡ntry鈧?h鈧?fun h hh used gap=>angularBound gap h hh used鉄?

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities
    {tol:鈩潁 (sample:OriginalQuadraticFixedMomentSamplingAt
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
    : OriginalRadialDensityInstallation (tol:=tol) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap,capOne,smoothed,serve鉄?=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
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
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:鈩?=>
    finite_radial_moment_layouts (鈭慽:芦喂禄,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine 鉄╯lots,reserves,velocities,fun k=>鉄╤slots k,hres k,hvel k,layouts k鉄??_鉄?
  intro observer
  obtain 鉄╟oord,angular,inventory鉄?=bank.radial_moment_jet_costs cash.1 degrees observer
  refine 鉄╟oord,angular,inventory,?_鉄?
  intro K tolerance hK hTol angularFee accept cap capPos
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain 鉄╝ngleCap,positive,_,spent鉄?=quote.radial_stage_moment_entry geometry par p N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain 鉄╰aylor,ht,below,ratios,spend鉄?=entries par K tolerance hK hTol
    (min cap (min angleCap (originalChargedMeshCap atlas geometry 0)))
    (lt_min capPos (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1))
  have observable:taylor鈮in 1 cap:=le_min (below.trans (min_le_left _ _))
    (below.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have both:taylor鈮in angleCap (originalChargedMeshCap atlas geometry 0):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have angularPaid:taylor鈮ngleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor鈮riginalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine 鉄╰aylor,ht,observable,meshPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_鉄?
  intro entry
  obtain 鉄ㄎ?h螞,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=spend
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
  have purchased:=quote.fixed_radial_density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=A鈧?
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).尾) (fun k=>(parAt k).beta_pos.le)
    渭pos 渭one initial paid guard hg L 伪 axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (蟿:=蟿) (A:=A鈧? (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).尾) 渭pos 渭one initial paid guard hg L 伪 axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depth鈧?=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depth鈧?(0:Fin 2).castSucc+3
  obtain 鉄╡ntry鈧?h鈧?_,angularBound鉄?=quote.radial_stage_moment_entry geometry (parAt k)
    (depth鈧?520) (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  exact 鉄╡ntry鈧?h鈧?fun h hh used gap=>angularBound gap h hh used鉄?

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_angular_spatial_primary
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
      j鈧€ chart charts imm) (allowCap:Bool:=false) :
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
      OriginalFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄˙',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_鉄?=
    PreferredMeasuredGaussianProgram.first_fixed_moment_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation (allowCap:=allowCap) (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_primary_budgets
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
      OriginalQuadraticFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalRadialPrimaryInstallationWithRowPrices (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄‥,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus鉄?:= program
  obtain 鉄╮awRadius,魏,jets,total,geometry,hr,h魏,hjets,htotal,hgeometry,chartRooms,purchase鉄?:= menus 1
  have outer:鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro i x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,?_鉄?
  obtain 鉄╮,hr,tol,ht,fit,sampling鉄?=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius 魏 jets total geometry hr.le h魏.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine 鉄╮,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_registered_budgets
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
      OriginalQuadraticFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalRadialPrimaryInstallationFor true (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄‥,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus鉄?:= program
  obtain 鉄╮awRadius,魏,jets,total,geometry,hr,h魏,hjets,htotal,hgeometry,chartRooms,purchase鉄?:= menus 1
  have outer:鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro i x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,?_鉄?
  obtain 鉄╮,hr,tol,ht,fit,sampling鉄?=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius 魏 jets total geometry hr.le h魏.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine 鉄╮,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps true (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_density_with_row_prices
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
      OriginalQuadraticFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalRadialDensityInstallationWithRowPrices (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄‥,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus鉄?:= program
  obtain 鉄╮awRadius,魏,jets,total,geometry,hr,h魏,hjets,htotal,hgeometry,chartRooms,purchase鉄?:= menus 1
  have outer:鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro i x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,?_鉄?
  obtain 鉄╮,hr,tol,ht,fit,sampling鉄?=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius 魏 jets total geometry hr.le h魏.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine 鉄╮,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_density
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
      OriginalQuadraticFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance 鈭?
      OriginalRadialDensityInstallation (tol:=tolerance) (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain 鉄‥,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus鉄?:= program
  obtain 鉄╮awRadius,魏,jets,total,geometry,hr,h魏,hjets,htotal,hgeometry,chartRooms,purchase鉄?:= menus 1
  have outer:鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1}:=by
    intro i x hx
    have h蠂:蠂 i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (蠂 i) (show 蠂 i x鈮? by simpa only [h蠂] using (one_ne_zero : (1:鈩?鈮?)))
  refine 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,?_鉄?
  obtain 鉄╮,hr,tol,ht,fit,sampling鉄?=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius 魏 jets total geometry hr.le h魏.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine 鉄╮,hr,tol,ht,fit,sampling,?_鉄?
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
