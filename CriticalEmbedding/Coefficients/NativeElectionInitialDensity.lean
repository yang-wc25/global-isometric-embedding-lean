import CriticalEmbedding.Coefficients.NativeElectionFlightSources

/-! Modular slice `NativeElectionInitialDensity` extracted from `NativeSmoothedShapeElection.lean`. -/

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


section FirstPhysicalPurchases

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary

/-- Buy the affine flight and the physical two-band density cap on the original
atlas before the metric tolerance, the requested entries and the held strength.
The positive-order fee here is the one built from the common solved source
and sheet prices. The reference and its whole quartic run are those returned
by the same purchase. -/
theorem elect_first_quartic_flight_and_density
    {V鈧€:Type*} [NormedAddCommGroup V鈧€] [InnerProductSpace 鈩?V鈧€] [FiniteDimensional 鈩?V鈧€]
    (tensor鈧€:V鈧€鈮冣倵[鈩漖 SymmetricSquare Model) (shapeOrder : 鈩?
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      鈭?L 伪 radius : 鈩?0<L 鈭?0<伪 鈭?0<radius 鈭?radius鈮? 鈭?
      鈭€ room : 鈩?鈭€ positive : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩?鈫?鈩濃墺0,
      鈭?chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity 鈭?
      (鈭€ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) 鈭?
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       鈭€ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) 鈭?
      鈭?collar : PrefixChartCollars atlas bCount,
      鈭?rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),鈭?charge>(0:鈩?,
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      鈭€ bill valueCost firstCost K limit motion flight:鈩?0鈮ill 鈫?0鈮alueCost 鈫?0鈮irstCost 鈫?0鈮 鈫?
      0<limit 鈫?0<motion 鈫?0<flight 鈫?
      鈭?rowLow>0,鈭?rowHigh>0,鈭?frameLow>0,鈭?frameHigh>0,鈭?螞鈮?,鈭?geometricEntry>0,
      geometricEntry鈮? 鈭?(鈭€ aPos:0<伪,鈭€ fPos:0<1+flight,
        geometricEntry鈮irstRelativeFrameEntry n (criticalDim n) L 伪 螞 (1+flight) aPos fPos) 鈭?
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit
        motion (1+flight) geometricEntry 鈭?
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=tensor鈧€) (qFrame:=qFrame)
        (chosen.block 0).grade (J+513) L 伪 bill room 1 valueCost firstCost K rowLow rowHigh frameLow frameHigh 螞 鈭?
      鈭€ (par:PhysicalFeedbackParameters n 0) (geometry:MixedPriceGeometry atlas) (count:鈩?,
      鈭€ tensorPrice mass joint rate value bound 纬 slow scalar:鈩?鈭€ ratePos:0<rate,鈭€ marginPos:0<纬,
      let sheetFees:=physicalSolvedSourcePrices atlas geometry tensor鈧€ J count
        (鈥杋ntegerFeedbackStressRead tensor鈧€鈥?tensorPrice) mass joint rate value bound (纬/2) slow scalar ratePos (half_pos marginPos)
      let pdeEntry:=physicalSharedDensityEntry par flight atlas.radius sheetFees J
      鈭?mc:鈩?鈭?mcPos:0<mc,mc鈮eometricEntry 鈭?mc鈮deEntry 鈭?WeightMetricAllowance g atlas mc 鈭?
      鈭€ request:鈩曗啋鈩?鈭€ req:鈭€ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h鈧€ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h鈧€ 鈭?h鈧€鈮equest 0 鈭?h鈧€鈮eometricEntry 鈭?h鈧€鈮deEntry 鈭?
          鈭€ budget:鈩曗啋鈩?budget 0=initial 0 鈫?
            installedQuarticAmplitude atlas chosen budget room positive=h鈧€ 鈭?
            鈭€ amplitude:鈩?0<amplitude 鈫?amplitude鈮?installedQuarticAmplitude atlas chosen budget room positive 鈫?
              amplitude鈮eometricEntry 鈭?amplitude鈮deEntry 鈭?amplitude鈮hysicalObserverEntry 0 flight atlas.radius 鈭?
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.尾+par.畏)鈮?/2 鈭?
              (31鈮light 鈫?鈭€ x:鈩? x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾 鈫?
                8*amplitude^(x/2-par.尾)鈮?1+flight)*amplitude^(blockExponent 0/2-par.尾-par.畏)/4)) 鈭?鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
          鈭?axisPrice>(0:鈩?,鈭?initialPrice鈮?2:鈩?,鈭?upper : 鈩?鈭?lower>0,鈭?stages>0,鈭?column>0,鈭?fund>0,鈭?hist : 芦喂禄 鈫?HistoryPrices,
          鈭?fees : 芦喂禄 鈫?FundedShapeCaps,鈭?bill鈮?0:鈩?,
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (h伪:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L 伪 axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held 蟿 t A fee 畏 u pl := by
  intro fullOrder
  obtain 鉄↙,伪,radius,hL,h伪,hr,one,buy鉄?=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄↙,伪,radius,hL,h伪,hr,one,?_鉄?
  intro room positive within comparison velocity
  obtain 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,chargePos,purchase鉄?=
    buy room positive within comparison velocity
  refine 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,chargePos,?_鉄?
  intro J bill valueCost firstCost K limit motion flight billNN valueNN firstNN KNN limitPos motionPos flightPos
  obtain 鉄╮鈧?hr鈧?r鈧?hr鈧?f鈧?hf鈧?f鈧?hf鈧?螞,h螞,geometricEntry,hgeo,geoOne,relative,geometryPaid,fieldsPaid鉄?=
    rooms.initial_affine_flight_purchase (g:=g) (j鈧€:=tensor鈧€) (qFrame:=qFrame)
      (chosen.block 0).grade J L 伪 bill room 1 valueCost firstCost K limit motion (1+flight)
      h伪 billNN positive.le zero_le_one valueNN firstNN KNN limitPos motionPos (by linarith only [flightPos])
  refine 鉄╮鈧?hr鈧?r鈧?hr鈧?f鈧?hf鈧?f鈧?hf鈧?螞,h螞,geometricEntry,hgeo,geoOne,(fun _ _=>relative),geometryPaid,fieldsPaid,?_鉄?
  intro par geometry count tensorPrice mass joint rate value bound 纬 slow scalar ratePos marginPos sheetFees pdeEntry
  have band:=physicalSharedDensityEntry_spec par flight atlas.radius sheetFees J flightPos.le atlas.radius_pos
  obtain 鉄╩c,mcPos,mcGeo,mcBand,metric,respond鉄?=purchase geometricEntry pdeEntry hgeo band.1
  refine 鉄╩c,mcPos,mcGeo,mcBand,metric,?_鉄?
  intro request req initial hp G h鈧€
  obtain 鉄ㄢ煥hpos,requested,geometric,density,forBudget鉄?history鉄?=respond request req
  refine 鉄ㄢ煥hpos,requested,geometric,density,?_鉄?history鉄?
  intro budget sameZero
  obtain 鉄╢ixed,atState鉄?=forBudget budget sameZero
  refine 鉄╢ixed,?_鉄?
  intro amplitude pos small
  have used:=atState amplitude small
  have charged:=band.2 amplitude pos used.2
  refine 鉄╱sed.1,used.2,charged.1,charged.2,?_鉄?
  intro wide x which
  have oneAmp:amplitude鈮?:=used.1.trans geoOne
  have coarse:blockExponent 0鈮:=by
    rcases which with hx|hx
    路 exact hx.ge
    路 rw [hx]
      linarith only [par.beta_pos]
  have power:=Real.rpow_le_rpow_of_exponent_ge pos oneAmp
    (show blockExponent 0/2-par.尾-par.畏鈮/2-par.尾 by linarith only [coarse,par.eta_pos])
  calc
    8*amplitude^(x/2-par.尾) 鈮?8*amplitude^(blockExponent 0/2-par.尾-par.畏) :=
      mul_le_mul_of_nonneg_left power (by norm_num)
    _ 鈮?_ := by
      apply (le_div_iff鈧€ (by norm_num:0<(4:鈩?)).mpr
      calc
        8*amplitude^(blockExponent 0/2-par.尾-par.畏)*4 =
            32*amplitude^(blockExponent 0/2-par.尾-par.畏) := by ring
        _ 鈮?_ := mul_le_mul_of_nonneg_right (by linarith only [wide] : (32:鈩?鈮?+flight)
          (Real.rpow_nonneg pos.le _)


end FirstPhysicalPurchases


section InitialDensityPurchase

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace 鈩?Vg] [FiniteDimensional 鈩?Vg]
  {j鈧€:Vg鈮冣倵[鈩漖SymmetricSquare (CriticalEmbedding.E n)} {basis鈧€:Basis (Fin n) 鈩?(CriticalEmbedding.E n)} {met:Vg鈮僉[鈩漖StrongDual 鈩?Vg}
  {eb:Basis (Fin n) 鈩?(CriticalEmbedding.E n)} {chart:芦喂禄鈫扢} {r:鈩潁
  {laws:(i:芦喂禄)鈫抧ominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g (originalCutoffBody atlas chart i)鈫掆垁k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:芦喂禄)鈫抧ominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g (originalCutoffBody atlas chart i)鈫掆垁k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r} {未鈧?鈩潁 {未pos:0<未鈧亇 {未small:未鈧佲墹r}
  {A鈧€:book.Anchors 未鈧?未pos 未small}

/-- The slow material price paid at stage zero by the initial quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialSlowFee
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧? : 鈩?:=
  let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.畏)
  let host:=max (max A鈧€.stemBudget (max H H)) 2
  max ((J.factorial:鈩?*quote.pJ*(1+((J:鈩?+1)*host)^J)
    (max (鈥杕et.symm.toContinuousLinearMap鈥?((J.factorial:鈩?*quote.K*(1+((J:鈩?+1)*H)^J)) 1)

/-- The stage-zero joint coefficient price is selected by the initial material quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialJointFee
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧? : 鈩?:=
  let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.畏)
  (J.factorial:鈩?*quote.jointFee*(1+((J:鈩?+1)*
    max (r*max quote.angularCap 1) (max (max A鈧€.stemBudget (max H H)) 2))^J

/-- The density fees of the selected weak sampling template. The first tensor
uses the fixed kernel grade at stage zero and the stored scalar is used at
every degree of the shared recursion. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) : 鈩曗啋鈩澝椻劃 :=
  let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.畏)
  let host:=max (max A鈧€.stemBudget (max H H)) 2
  let count:=鈭慾:芦喂禄,Fintype.card (A鈧€.Label j true)
  let bound:=max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1
  let slow:=max ((J.factorial:鈩?*quote.pJ*(1+((J:鈩?+1)*host)^J)
    (max (鈥杕et.symm.toContinuousLinearMap鈥?((J.factorial:鈩?*quote.K*(1+((J:鈩?+1)*H)^J)) 1)
  let joint:=(J.factorial:鈩?*quote.jointFee*(1+((J:鈩?+1)*
    max (r*max quote.angularCap 1) (max (max A鈧€.stemBudget (max H H)) 2))^J
  physicalSolvedSourcePrices atlas geometry j鈧€ J count
    (鈥杋ntegerFeedbackStressRead j鈧€鈥?physicalDemandJetFee atlas 0 J) A鈧€.productMassFee joint
    quote.位 quote.gaussianValue bound (纬/2) slow scalar
    (by obtain 鉄╛,_,_,_,_,_,_,_,h位,_鉄?=quote.numbers; exact h位) (half_pos quote.margin_pos)

/-- The two prices of the actual radial Gaussian parameters. The parameter
derivatives are taken on the original compact tuple domain before any room is selected. -/
def radialMaterialValueFee (n:鈩? (r value:鈩? : 鈩?:=
  ((1+r)+(1+r)^n)*value

def radialMaterialJointFee (n J:鈩? (r value joint:鈩? : 鈩?:=
  (J.factorial:鈩?*(radial_gaussian_joint_price_before_rooms n J r value).choose*
    (1+((J:鈩?+1)*max (1+r) joint)^J

/-- The density recursion on the first elected radial room. The positive
damping, sheet masses, linear template, convex margin and selected scalar
come from the same quote as the angular source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageSourceFees
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (stage J:鈩? (slow joint:鈩? : 鈩曗啋鈩澝椻劃 :=
  let count:=鈭慽:芦喂禄,Fintype.card (A鈧€.Label i true)
  let bound:=max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1
  physicalSolvedSourcePrices atlas geometry j鈧€ J count
    (鈥杋ntegerFeedbackStressRead j鈧€鈥?physicalDemandJetFee atlas stage J) A鈧€.productMassFee
    (radialMaterialJointFee n J r quote.gaussianValue joint) quote.位
    (radialMaterialValueFee n r quote.gaussianValue) bound (纬/2) slow scalar
    (by obtain 鉄╛,_,_,_,_,_,_,_,h位,_鉄?=quote.numbers; exact h位) (half_pos quote.margin_pos)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) : 鈩?:=
  let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  physicalSharedDensityEntry par 32 atlas.radius
    (quote.radialStageSourceFees geometry 0 J quote.initialSlowFee quote.initialJointFee) J

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry_pos
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) :
    0<quote.initialRadialDensityEntry geometry par :=
  (physicalSharedDensityEntry_spec par 32 atlas.radius _ _ (by norm_num) atlas.radius_pos).1

/-- Stage-zero continuum Taylor fee from the very same selected scalar
and Gaussian quote. All inputs precede the analytic request. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialPositivePrimaryFee
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:A鈧€.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) (p N:鈩? : 鈩?:=
  physicalPositivePrimaryPairFee atlas geometry p N (鈭慽:芦喂禄,Fintype.card (A鈧€.Label i true)) par
    A鈧€.productMassFee quote.initialJointFee quote.位 quote.gaussianValue
    (by obtain 鉄╛,_,_,_,_,_,_,_,h位,_鉄?=quote.numbers; exact h位)
    (fun j=>(quote.solvedSourceFees geometry j).2)

/-- Keep the Hessian witnesses of the same finite book through the first
choice of correction prices and through the terminal window purchase. -/
def OriginalTerminalTemplates.Anchors.sampledBookPrices
    (A:book.Anchors 未鈧?未pos 未small) (quadratic:Bool) : Prop :=
  match quadratic with
  | false => A.PrepaidGaussianBounds 3
  | true => A.PrepaidGaussianBounds 3 鈭?鈭€i side room,(book.template i side room).QuadraticWindows

theorem OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian {quadratic:Bool}
    (paid:A鈧€.sampledBookPrices quadratic) : A鈧€.PrepaidGaussianBounds 3 := by
  cases quadratic with
  | false => exact paid
  | true => exact paid.1

def OriginalMaterialQuoteSamplingAt (sampleAll:Bool) (radius tolerance:鈩? (quadratic:Bool:=false) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies radius 鈭?
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart radius tolerance 鈭?
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart tolerance 鈭?
  鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies radius,
    鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹radius,鈭?A:book.Anchors 未鈧?h未 small,
      tolerance鈮の粹倎/8 鈭?A.sampledBookPrices quadratic 鈭?
      鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭€ m鈧?鈩?
        鈭?quote:A.WeakMaterialQuote tolerance physical 纬 scalar m鈧?quote.AngularStageLaw (anchors:=A) sampleAll

theorem OriginalAllStageQuotedGaussianSamplingAt.quote_sampling {r tol:鈩潁
    (sample:OriginalAllStageQuotedGaussianSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) false r tol := by
  obtain 鉄╫rbit,recover,full,book,未,h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,hs,M,hM,law,buy鉄?=sample
  refine 鉄╫rbit,recover,full,book,未,h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,hs,?_鉄?
  intro m鈧?
  obtain 鉄╭uote,same鉄?=buy m鈧?
  refine 鉄╭uote,?_鉄?
  change A.AllStageMaterialLaw _ (纬/2) scalar
  rw [same]
  exact law

theorem OriginalFixedMomentSamplingAt.quote_sampling {r tol:鈩潁
    (sample:OriginalFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) true r tol := by
  obtain 鉄╫rbit,recover,full,book,未,h未,small,A,fit,cash,jets,physical,hp,纬,h纬,scalar,hs,M,hM,law,buy鉄?=sample
  refine 鉄╫rbit,recover,full,book,未,h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,hs,?_鉄?
  intro m鈧?
  obtain 鉄╭uote,same,uniform鉄?=buy m鈧?
  refine 鉄╭uote,?_,uniform,jets鉄?
  rw [same]
  exact law

/-- The scalar and every angular quote belong to the same book that paid
the quadratic sublevel estimates, before any installed amplitude is requested. -/
theorem OriginalQuadraticFixedMomentSamplingAt.quote_sampling {r tol:鈩潁
    (sample:OriginalQuadraticFixedMomentSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) true r tol true := by
  obtain 鉄╫rbit,recover,full,book,未,h未,small,A,fit,cash,jets,physical,hp,纬,h纬,scalar,hs,
    quotes,quadratics鉄?=sample
  obtain 鉄∕,hM,law,buy鉄?=quotes
  refine 鉄╫rbit,recover,full,book,未,h未,small,A,fit,鉄╟ash,quadratics鉄?physical,hp,纬,h纬,scalar,hs,?_鉄?
  intro m鈧?
  obtain 鉄╭uote,same,uniform鉄?=buy m鈧?
  refine 鉄╭uote,?_,uniform,jets鉄?
  rw [same]
  exact law

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order
    {sampleAll quadratic:Bool} {tol:鈩潁 (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?A:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?A.sampledBookPrices quadratic 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      鈭€ extra : 鈩? 鈭?quote:A.WeakMaterialQuote tol physical 纬 scalar ((chosen.block 1).grade+extra),
      quote.AngularStageLaw (anchors:=A) sampleAll 鈭?
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      鈭€ (par:PhysicalFeedbackParameters n 0) (bill:鈩?,0鈮ill 鈫?
      鈭€ ceiling : 鈩?0<ceiling 鈫?
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
        (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
        (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
          (chosen.block 0).grade J L 伪 bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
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
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (h伪:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L 伪 axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held 蟿 t A fee 畏 u pl := by
  classical
  obtain 鉄╛,_,_,book,未鈧?h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,scalarPos,quotes鉄?=sample
  obtain 鉄╣eometry,cover鉄?=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain 鉄╟ap鈧?capPos,capOne,smoothing鉄?=exists_original_two_column_smoothing (q:=qFrame) g atlas j鈧€ tol tolPos
  refine 鉄╞ook,未鈧?h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,scalarPos,geometry,cover,cap鈧?capPos,capOne,smoothing,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,radius,Lpos,伪pos,rpos,rle,install鉄?=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄↙,伪,min radius cap鈧?Lpos,伪pos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_鉄?
  intro room positive within comparison velocity
  obtain 鉄╟hosen,observed,source,grade,collar,rooms,charge,chargePos,purchase鉄?=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine 鉄╟hosen,observed,source,grade,collar,rooms,charge,chargePos,?_鉄?
  intro extra
  obtain 鉄╭uote,same鉄?=quotes ((chosen.block 1).grade+extra)
  refine 鉄╭uote,same,?_鉄?
  intro J sheetFees par bill billNN ceiling ceilingPos pdeEntry
  obtain 鉄ㄎ?h螞,entry,entryPos,entryOne,bufferAt,fieldsAt鉄?=quote.initial_entries (rooms:=rooms)
    (chosen.block 0).grade L 伪 bill room 32 伪pos billNN positive.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain 鉄╩c,mcPos,mcRoom,mcDensity,metric,respond鉄?=purchase entry pdeEntry entryPos (lt_min density.1 ceilingPos)
  refine 鉄ㄎ?h螞,entry,entryPos,entryOne,bufferAt,fieldsAt,mc,mcPos,mcRoom,mcDensity,metric,?_鉄?
  intro request req initial hp鈧€ G h鈧€
  obtain 鉄ㄢ煥firstPos,requested,geometryPaid,sourcePaid,budgets鉄?history鉄?=respond request req
  refine 鉄ㄢ煥firstPos,requested,geometryPaid,sourcePaid,?_鉄?history鉄?
  intro budget sameZero
  obtain 鉄╢ixed,state鉄?=budgets budget sameZero
  refine 鉄╢ixed,?_鉄?
  intro amplitude ampPos reached
  have paid:=state amplitude reached
  exact 鉄╬aid.1,paid.2,(density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2鉄?

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
    {tol:鈩潁 (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?A:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?A.PrepaidGaussianBounds 3 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      鈭€ extra : 鈩? 鈭?quote:A.WeakMaterialQuote tol physical 纬 scalar ((chosen.block 1).grade+extra),
      A.AllStageMaterialLaw (max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1) (纬/2) scalar 鈭?
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      鈭€ (par:PhysicalFeedbackParameters n 0) (bill:鈩?,0鈮ill 鈫?
      鈭€ ceiling : 鈩?0<ceiling 鈫?
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
        (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
        (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
          (chosen.block 0).grade J L 伪 bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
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
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (h伪:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L 伪 axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held 蟿 t A fee 畏 u pl := by
  exact OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact unitCutoff
    refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices

include hh rawSmooth in
/-- Apply the scalar law of the marked source to the chosen first quote and every subsequent correction block. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
    {tol:鈩潁 (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?A:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?A.PrepaidGaussianBounds 3 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      鈭?quote:A.WeakMaterialQuote tol physical 纬 scalar (chosen.block 1).grade,
      A.AllStageMaterialLaw (max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1) (纬/2) scalar 鈭?
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      鈭€ (par:PhysicalFeedbackParameters n 0) (bill:鈩?,0鈮ill 鈫?
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
        (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
        (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
          (chosen.block 0).grade J L 伪 bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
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
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (h伪:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L 伪 axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held 蟿 t A fee 畏 u pl := by
  obtain 鉄╞ook,未鈧?h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,scalarPos,geometry,cover,
    cap鈧?capPos,capOne,smoothing,program鉄?=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
      (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed) (core:=core) (copies:=copies)
      sample tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer
      firsts hn hz solved prices
  refine 鉄╞ook,未鈧?h未,small,A,fit,cash,physical,hp,纬,h纬,scalar,scalarPos,geometry,cover,
    cap鈧?capPos,capOne,smoothing,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,radius,hL,h伪,hr,hrOne,hrSmooth,install鉄?=program shapeOrder
  refine 鉄↙,伪,radius,hL,h伪,hr,hrOne,hrSmooth,?_鉄?
  intro room positive within comparison velocity
  obtain 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,hcharge,pick鉄?=
    install room positive within comparison velocity
  obtain 鉄╭uote,allStages,enter鉄?=pick 0
  refine 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_鉄?
  intro J sheetFees par bill billNN pdeEntry
  have pos:0<pdeEntry:=(physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J
    (by norm_num) atlas.radius_pos).1
  have hmin : min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) pdeEntry=pdeEntry :=
    min_self pdeEntry
  simpa only [hmin] using enter par bill billNN pdeEntry pos

include hh rawSmooth in
/-- Purchase a quartic history from the original weak sampling book.
The scalar and physical coordinate margin precede every held strength.
The selected block of index one specifies the return order, and the
installed block of index zero specifies the actual smoothing kernel. -/
theorem OriginalWeakGaussianSamplingAt.initial_quartic_history
    {tol:鈩潁 (sample:OriginalWeakGaussianSamplingAt
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k))
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?A:book.Anchors 未鈧?h未 small,
      鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
      (鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i)) 鈭?
      鈭€shapeOrder:鈩?let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      鈭?L 伪 radius : 鈩?0<L 鈭?0<伪 鈭?0<radius 鈭?radius鈮? 鈭?
      鈭€ room : 鈩?鈭€ positive : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩?鈫?鈩濃墺0,
      鈭?chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity 鈭?
      (鈭€ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) 鈭?
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       鈭€ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) 鈭?
      鈭?collar : PrefixChartCollars atlas bCount,
      鈭?rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),鈭?charge>(0:鈩?,
      鈭?quote:A.WeakMaterialQuote tol physical 纬 scalar (chosen.block 1).grade,
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      鈭€ (par:PhysicalFeedbackParameters n 0) (bill:鈩?,0鈮ill 鈫?
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      鈭?螞鈮?,鈭?geometricEntry>0,geometricEntry鈮? 鈭?
        (鈭€h w:鈩?0<h鈫抙鈮eometricEntry鈫?<w鈫抴鈮?鈫?*(w*h^(blockExponent 0/2048))鈮tlas.radius) 鈭?
        (鈭€ H:鈩?0鈮鈫掆垉 max渭>0,rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
          (chosen.block 0).grade J L 伪 bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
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
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (h伪:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L 伪 axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held 蟿 t A fee 畏 u pl := by
  have ready:=OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
    (rawSmooth:=rawSmooth) tolPos charts fields.1 hd hsf hds solved.2.1 compact sample
  obtain 鉄╞ook,未鈧?h未,small,A,_,_,physical,hp,纬,h纬,scalar,scalarPos,geometry,cover,_,_,_,_,program鉄?=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) ready tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄╞ook,未鈧?h未,small,A,physical,hp,纬,h纬,scalar,scalarPos,geometry,cover,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,radius,hL,h伪,hr,smallR,_,respond鉄?=program shapeOrder
  refine 鉄↙,伪,radius,hL,h伪,hr,smallR,?_鉄?
  intro room positive fits comparison velocity
  obtain 鉄╟hosen,observed,source,grade,collar,rooms,charge,pos,quote,_,history鉄?=
    respond room positive fits comparison velocity
  exact 鉄╟hosen,observed,source,grade,collar,rooms,charge,pos,quote,history鉄?

include hh rawSmooth in
/-- Use the pre-request curvature price on the already selected collar to
install a quartic trajectory with both first-stage caps and the original
Gaussian source at every later stage. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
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
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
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
      鈭?early>0,鈭€ par:PhysicalFeedbackParameters n 0,
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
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
            0<A*totalRatio 蟿 t 鈭?A*totalRatio 蟿 t鈮? 鈭?A*totalRatio 蟿 t鈮ax渭 鈭?
            quote.QuarticWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  classical
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap鈧?capOne,smoothColumns,program鉄?=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer firsts hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    鉄╯ample.1,sample.2.1,sample.2.2.1,book,未鈧?h未,small,bank,fit,cash鉄?
  refine 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap鈧?capOne,smoothColumns,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,roomCap,hL,h伪,hroom,roomOne,roomSmooth,install鉄?=program shapeOrder
  refine 鉄↙,伪,roomCap,hL,h伪,hroom,roomOne,roomSmooth,?_鉄?
  intro guard hg fits comparison velocity
  obtain 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,enter鉄?=
    install guard hg fits comparison velocity
  refine 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_鉄?
  intro J sheetFees
  have fullPositive:1鈮ullOrder:=by
    exact (show 1鈮hysicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain 鉄╪eeded,neededOne,early,hEarly,terminal鉄?=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j鈧€ basis鈧€ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine 鉄╡arly,hEarly,?_鉄?
  intro par pdeEntry
  obtain 鉄ㄎ?h螞,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=enter par early hEarly.le
  refine 鉄ㄎ?h螞,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_鉄?
  intro request req initial hp G h鈧€
  obtain 鉄╪um,minimum,hmin,historyAt鉄?=respond request req
  refine 鉄╪um,max minimum needed,hmin.trans (le_max_left _ _),?_鉄?
  intro held hheld
  have oldMin:minimum鈮eld:=(le_max_left _ _).trans hheld
  have newMin:needed鈮eld:=(le_max_right _ _).trans hheld
  obtain 鉄╝xis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy鉄?=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1鈮:=by
    have exactGrade:J+513+1鈮:=physical_first_curvature_grade (blocks:=chosen) ordinary shapeOrder
    omega
  obtain 鉄℉,hH,priced鉄?=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L 伪 axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain 鉄╩ax渭,h渭,firstBand鉄?=fieldAt H hH.le
  refine 鉄╝xis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,max渭,h渭,firstBand,?_鉄?
  intro ratioCap hr amplitudeCap ha
  obtain 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick鉄?=
    priced ratioCap hr (min amplitudeCap (min 1 max渭)) (lt_min ha (lt_min zero_lt_one h渭))
  refine 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_鉄?
  intro amplitude ha
  obtain 鉄ㄎ?h畏,u,pl,receipt鉄?=pick amplitude ha
  have ratioPos:0<totalRatio 蟿 t:=mul_pos h蟿.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio 蟿 t鈮?:=
    (mul_le_of_le_one_right h蟿.1.le
      (Finset.prod_le_one鈧€ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans h蟿.2
  have ampCap:amplitude鈮in 1 max渭:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have 渭pos:=mul_pos ha.1 ratioPos
  have 渭le:=mul_le_of_le_one_right ha.1.le ratioOne
  have 渭one:amplitude*totalRatio 蟿 t鈮?:=渭le.trans (ampCap.trans (min_le_left _ _))
  have 渭max:amplitude*totalRatio 蟿 t鈮ax渭:=渭le.trans (ampCap.trans (min_le_right _ _))
  refine 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,?_鉄?
  exact quote.windows_of_priced_history (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=amplitude)
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L 伪 h伪 metricPos isHaar compact mass cash tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early 螞 entry H max渭 entryOne bufferAt firstBand
    渭pos 渭one 渭max num.2.2.1 sampling cap鈧?(fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
/-- Buy the full spatial observation order, Taylor depth and Gaussian
reader jets on the first quote. The remainder constant and tolerance can
depend on this quote. The fixed Taylor ceiling is spent before choosing the
initial amplitude, terminal history, spatial partition or spatial width. -/
theorem OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows : Bool)
    {sampleAll quadratic:Bool} {tol:鈩潁 (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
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
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields) (allowCap:Bool:=false) (radialEntry:Bool:=false)
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.sampledBookPrices quadratic 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      quote.AngularStageLaw (anchors:=bank) sampleAll 鈭?
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5鈮 鈭?max 1 (J+513)+1鈮uarticFeedbackOrder (chosen.block 1).grade depth 鈭?
      鈭?early>0,鈭€ par:PhysicalFeedbackParameters n 0,鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      let accept:=fun upperBound:鈩?=>
        鈭?taylorEntry>0,(if allowCap then taylorEntry鈮in 1 upperBound else taylorEntry鈮?) 鈭?
          (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
            let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩?) 鈭?
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry)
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
              0<A*totalRatio 蟿 t 鈭?A*totalRatio 蟿 t鈮? 鈭?A*totalRatio 蟿 t鈮ax渭 鈭?
              quote.QuarticWindowsWithRowPrices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
                32 initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      if allowCap then 鈭€ upperBound>0,accept upperBound else accept 1 := by
  classical
  obtain 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap鈧?capOne,smoothColumns,program鉄?=
    OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer firsts hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    鉄╯ample.1,sample.2.1,sample.2.2.1,book,未鈧?h未,small,bank,fit,
      OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash鉄?
  refine 鉄╞ook,未鈧?h未,small,bank,fit,cash,physical,hphys,纬,h纬,scalar,hs,geometry,cover,
    cap鈧?hcap鈧?capOne,smoothColumns,?_鉄?
  intro shapeOrder fullOrder
  obtain 鉄↙,伪,roomCap,hL,h伪,hroom,roomOne,roomSmooth,install鉄?=program shapeOrder
  refine 鉄↙,伪,roomCap,hL,h伪,hroom,roomOne,roomSmooth,?_鉄?
  intro guard hg fits comparison velocity
  obtain 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,hcharge,selectQuote鉄?=
    install guard hg fits comparison velocity
  obtain 鉄╭uote,allStages,enter鉄?=selectQuote (nativeGridFeedbackDepth n 0-520+3)
  refine 鉄╟hosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_鉄?
  intro depth p N J sheetFees
  have orders:=
    (PaidMaterialGrades.fixedFlight n).orders 0 (chosen.block 1).grade
  have firstBound:1鈮:=orders.1
  have rawBound:J+514鈮uarticFeedbackOrder (chosen.block 1).grade depth:=orders.2
  have roomBound:max 1 (J+513)+1鈮uarticFeedbackOrder (chosen.block 1).grade depth:=by omega
  refine 鉄?_,roomBound,?_鉄?
  路 change (chosen.block 1).grade+2*(depth+1)+p+5鈮?
      (chosen.block 1).grade+p+3+2*(depth+1)+3
    omega
  have fullPositive:1鈮ullOrder:=by
    exact (show 1鈮hysicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain 鉄╪eeded,neededOne,early,hEarly,terminal鉄?=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j鈧€ basis鈧€ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine 鉄╡arly,hEarly,?_鉄?
  intro par K tolerance cost nonzero accept
  suffices paid:鈭€ upperBound>0,accept upperBound by
    cases allowCap
    路 exact paid 1 zero_lt_one
    路 exact paid
  intro upperBound upperPos
  have returns:4<((depth:鈩?+1)*(32*blockExponent 0/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n 0).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain 鉄╮awEntry,rawPos,rawOne,remainder鉄?=
    exists_fixed_flight_taylor_entry (blockExponent_pos 0) ((blockExponent_le 0).trans (by norm_num)) depth returns
      K (128/33) tolerance cost (by norm_num) nonzero
  let taylorEntry:=min rawEntry upperBound
  have taylorPos:0<taylorEntry:=lt_min rawPos upperPos
  have taylorOne:taylorEntry鈮?:=(min_le_left _ _).trans rawOne
  have limit:if allowCap then taylorEntry鈮in 1 upperBound else taylorEntry鈮?:=by
    cases allowCap
    路 exact taylorOne
    路 exact le_min taylorOne (min_le_right _ _)
  refine 鉄╰aylorEntry,taylorPos,limit,?_,?_鉄?
  路 intro h hh used x band w
    have lower:blockExponent 0鈮:=by
      rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have positiveWidth:0<w:=by dsimp only [w]; positivity
    have hz:Real.sqrt (h^x)=h^(x/2):=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (尾:=par.尾) hh (used.trans taylorOne) lower).1
    rw [show (blockExponent 0-2*(blockExponent 0/640))/2=
      blockExponent 0/2-blockExponent 0/640 by ring] at ratio
    apply remainder h hh (used.trans (min_le_left _ _)) (Real.sqrt (h^x)/w) (div_nonneg (Real.sqrt_nonneg _) positiveWidth.le)
    rw [hz]
    calc
      h^(x/2)/w=(128/33:鈩?*(h^(x/2)/h^(blockExponent 0/2-blockExponent 0/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent 0/2-blockExponent 0/640)).ne'] <;> ring
      _鈮:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  intro pdeEntry
  let ceiling:=if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry
  have ceilingPos:0<ceiling:=by
    cases radialEntry
    路 exact taylorPos
    路 exact lt_min taylorPos (quote.initialRadialDensityEntry_pos geometry par)
  obtain 鉄ㄎ?h螞,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond鉄?=
    enter par early hEarly.le ceiling ceilingPos
  refine 鉄ㄎ?h螞,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_鉄?
  intro request req initial hp G h鈧€
  obtain 鉄╪um,minimum,hmin,historyAt鉄?=respond request req
  refine 鉄╪um,max minimum needed,hmin.trans (le_max_left _ _),?_鉄?
  intro held hheld
  have oldMin:minimum鈮eld:=(le_max_left _ _).trans hheld
  have newMin:needed鈮eld:=(le_max_right _ _).trans hheld
  obtain 鉄╝xis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy鉄?=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1鈮:=by
    have actual:quarticFeedbackOrder (chosen.block 1).grade depth鈮ullOrder:=by
      apply le_trans _ (le_max_right _ _)
      rw [(ordinary.prices 1).1]
      exact Nat.le_succ _
    exact (roomBound.trans actual).trans ((Nat.le_succ _).trans (le_max_left _ _))
  obtain 鉄℉,hH,priced鉄?=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L 伪 axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain 鉄╩ax渭,h渭,firstBand鉄?=fieldAt H hH.le
  refine 鉄╝xis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,max渭,h渭,firstBand,?_鉄?
  intro ratioCap hr amplitudeCap ha
  obtain 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick鉄?=
    priced ratioCap hr (min amplitudeCap (min 1 max渭)) (lt_min ha (lt_min zero_lt_one h渭))
  refine 鉄ㄏ?h蟿,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_鉄?
  intro amplitude ha
  obtain 鉄ㄎ?h畏,u,pl,receipt鉄?=pick amplitude ha
  have ratioPos:0<totalRatio 蟿 t:=mul_pos h蟿.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio 蟿 t鈮?:=
    (mul_le_of_le_one_right h蟿.1.le
      (Finset.prod_le_one鈧€ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans h蟿.2
  have ampCap:amplitude鈮in 1 max渭:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have 渭pos:=mul_pos ha.1 ratioPos
  have 渭le:=mul_le_of_le_one_right ha.1.le ratioOne
  have 渭one:amplitude*totalRatio 蟿 t鈮?:=渭le.trans (ampCap.trans (min_le_left _ _))
  have 渭max:amplitude*totalRatio 蟿 t鈮ax渭:=渭le.trans (ampCap.trans (min_le_right _ _))
  refine 鉄ㄎ?h畏,u,pl,渭pos,渭one,渭max,?_鉄?
  exact quote.windows_of_priced_history_with_row_prices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (蟿:=蟿) (A:=amplitude)
    (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L 伪 h伪 metricPos isHaar compact mass (OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash) tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early 螞 entry H max渭 entryOne bufferAt firstBand
    渭pos 渭one 渭max num.2.2.1 sampling cap鈧?(fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
theorem OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows
    {sampleAll quadratic:Bool} {tol:鈩潁 (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j鈧€:=j鈧€) (basis鈧€:=basis鈧€) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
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
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields) (allowCap:Bool:=false) (radialEntry:Bool:=false)
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
      tol鈮の粹倎/8 鈭?bank.sampledBookPrices quadratic 鈭?鈭?physical>0,鈭?纬>0,鈭?scalar>0,鈭?geometry:MixedPriceGeometry atlas,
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
      quote.AngularStageLaw (anchors:=bank) sampleAll 鈭?
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5鈮 鈭?max 1 (J+513)+1鈮uarticFeedbackOrder (chosen.block 1).grade depth 鈭?
      鈭?early>0,鈭€ par:PhysicalFeedbackParameters n 0,鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      let accept:=fun upperBound:鈩?=>
        鈭?taylorEntry>0,(if allowCap then taylorEntry鈮in 1 upperBound else taylorEntry鈮?) 鈭?
          (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
            let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩?) 鈭?
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry)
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
              0<A*totalRatio 蟿 t 鈭?A*totalRatio 蟿 t鈮? 鈭?A*totalRatio 蟿 t鈮ax渭 鈭?
              quote.QuarticWindowsWithOrders (sampleAll:=sampleAll) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
                32 initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      if allowCap then 鈭€ upperBound>0,accept upperBound else accept 1 := by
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
    : 鈭?book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j鈧€ basis鈧€ chart met eb laws bodies r,
      鈭?未鈧?鈩?鈭?h未:0<未鈧?鈭?small:未鈧佲墹r,鈭?bank:book.Anchors 未鈧?h未 small,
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
      鈭?early>0,鈭€ par:PhysicalFeedbackParameters n 0,鈭€ K tolerance:鈩?0鈮鈫?<tolerance鈫?
      鈭?taylorEntry>0,taylorEntry鈮? 鈭?
        (鈭€h:鈩?0<h鈫抙鈮aylorEntry鈫掆垁x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾)鈫?
          let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)鈮olerance*h^(9/8:鈩?) 鈭?
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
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
            0<A*totalRatio 蟿 t 鈭?A*totalRatio 蟿 t鈮? 鈭?A*totalRatio 蟿 t鈮ax渭 鈭?
            quote.QuarticWindowsWithOrders (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (蟿:=蟿) (A:=A) (price:=fee) (畏:=畏) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L 伪 axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  exact OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
    unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices

end InitialDensityPurchase


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
