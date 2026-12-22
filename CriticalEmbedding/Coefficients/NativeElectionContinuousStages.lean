import CriticalEmbedding.Coefficients.NativeElectionRadialRoomTrace

/-! Modular slice `NativeElectionContinuousStages` extracted from `NativeSmoothedShapeElection.lean`. -/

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



open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Compare one actual registered Gaussian phase with the ordinary sheet at
the first lattice point. Both sides use the same draw, radial factor and
sheet law as the determinant estimate. The early coefficient multiplies
the same two-center displacement used by the lattice entry. -/
theorem OriginalRadialRoomTrace.charged_reference_frequency
    {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {own:M鈫捖孤粆 {a:鈩潁
    {R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met
      (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) a xm}
    (E鈧€:ReachedGaussianPartition R)
    (o:芦喂禄) (z:Model) (seen:z鈭坰ite.obs o) (i j:鈫鈧€.labels) (slot:Fin (R j.val).packet.count)
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors (R j.val) true)
    {c鈧?c鈧?Model} (w:{s:鈩?/0<s}) (small:(w:鈩?鈮?) {t鈧?t鈧?cut鈧?cut鈧?未 A:鈩潁
    (first:ChargedLatticeLetterAt site (own i.val) (R i.val).center c鈧?(w:鈩? t鈧?cut鈧?
      ((site.chart o).symm z))
    (second:ChargedLatticeLetterAt site (own j.val) (R j.val).center c鈧?(w:鈩? t鈧?cut鈧?
      ((site.chart o).symm z))
    (center鈧?c鈧佲垐Metric.closedBall (R i.val).center (E鈧€.width i.val))
    (center鈧?c鈧傗垐Metric.closedBall (R j.val).center (E鈧€.width j.val))
    (wide:鈭€k:鈫鈧€.labels,8*(w:鈩?鈮鈧€.width k.val) (step:t鈧佲墹4*(w:鈩?)
    (hA:1鈮) (compare:ChargedAtlasComparisonNear site.atlas 鉄╯ite.window,site.closed,site.inside鉄?未 A)
    (collar:(site.scale:鈩?*(t鈧?cut鈧?鈮の? (fit:A*(t鈧?cut鈧?+t鈧傗墹4*(w:鈩?) :
    let B:=chargedReferenceJacobianPrice site.atlas 鉄╯ite.window,site.closed,site.inside鉄?
    let sheet:=trace.registered_sheet (anchors:=anchors) slot
    let ob:=site.chart o
    let e鈧?=site.chart (own i.val)
    let e鈧?=site.chart (own j.val)
    let ref:=e鈧?(e鈧?symm c鈧?
    let raw:=frozen_mean_jet (R j.val).normal (sheet.frozen.mark,sheet.frozen.action) ref
    let C:=fderiv 鈩?((e鈧?M鈫扢odel) 鈭?(ob.symm:Model鈫扢)) z
    let Z:=(fderiv 鈩?((e鈧?M鈫扢odel) 鈭?(e鈧?symm:Model鈫扢)) c鈧?.comp
      (fderiv 鈩?((e鈧?M鈫扢odel) 鈭?(ob.symm:Model鈫扢)) z)
    鈭€part reg cc supplied order (胃:(R j.val).packet.commonBody) (d:鈩? (J:鈩?,1鈮鈫?
    鈭€rate value fee:鈩?0鈮ee鈫?鈮alue鈫?R j.val).packet.PolynomialGaussianBounds a rate value鈫?
      (鈭€S鈯?R j.val).packet.window,(R j.val).packet.JointCoefficientPrice J w S fee)鈫?
      let t:=nativeRadialSourceSplit _ (sheet.take ((R j.val).packet.key slot 胃)).val
      let 尉:StrongDual 鈩?Model:=(1+a*(t.2+1/2)) 鈥?sheet.live.directionAt (book:=book) raw a t.1
      let 畏:=((((R j.val).dividedGaussian part reg cc supplied order).menu slot).mark 胃 (d,c鈧?).frequency
      鈥栁?comp C-尉.comp Z鈥栤墹(fee*B+value*B^3)*((A*(t鈧?cut鈧?+t鈧?cut鈧?/(w:鈩?) := by
  intro B sheet ob e鈧?e鈧?ref raw C Z part reg cc supplied order 胃 d J firstOrder rate value fee
    feeNN valueNN values joint t 尉 畏
  have Ann:0鈮:=zero_le_one.trans hA
  obtain 鉄╛,_,_,inWindow,_,travel鉄?=
    E鈧€.charged_lattice_reference_window R first second Ann compare collar fit (wide j)
  have active:=((E鈧€.buffer j.val).2 center鈧?.1
  obtain 鉄╞pos,bound,drift,_鉄?=
    E鈧€.charged_reference_jacobians R o z seen i j first second center鈧?wide step Ann compare collar fit
  have applyLaw:鈥栁?comp C-尉.comp Z鈥栤墹(fee/(w:鈩?*_root_.Dist.dist c鈧?ref)*鈥朇鈥?value*鈥朇-Z鈥?=
    (sheet.reference ref inWindow).2.2.2 part reg cc supplied order 胃 d w J firstOrder
      rate value fee values joint c鈧?active C Z
  let length:=A*(t鈧?cut鈧?+t鈧?cut鈧?
  have stepNN:0鈮鈧?cut鈧?=dist_nonneg.trans first.toLattice
  have otherNN:0鈮鈧?cut鈧?=dist_nonneg.trans second.toLattice
  have lengthLeg:t鈧?cut鈧佲墹length:=by
    have firstLe:=le_mul_of_one_le_left stepNN hA
    dsimp only [length]
    linarith only [firstLe,otherNN]
  have stepRatio:t鈧?cut鈧佲墹length/(w:鈩?:=(le_div_iff鈧€ w.property).mpr
    ((mul_le_of_le_one_right stepNN small).trans lengthLeg)
  have bnn:0鈮:=zero_le_one.trans bpos
  have moved:_root_.Dist.dist c鈧?ref鈮ength:=by rw [dist_comm]; exact travel
  have term鈧?(fee/(w:鈩?*_root_.Dist.dist c鈧?ref)*鈥朇鈥栤墹(fee*B)*(length/(w:鈩?):=by
    calc
      _鈮?fee/(w:鈩?*length)*B:=mul_le_mul
        (mul_le_mul_of_nonneg_left moved (div_nonneg feeNN w.property.le)) bound (norm_nonneg _)
        (mul_nonneg (div_nonneg feeNN w.property.le) (stepNN.trans lengthLeg))
      _=_:=by ring
  have term鈧?value*鈥朇-Z鈥栤墹(value*B^3)*(length/(w:鈩?):=by
    calc
      _鈮alue*(B^3*(length/(w:鈩?)):=mul_le_mul_of_nonneg_left
        (drift.trans (mul_le_mul_of_nonneg_left stepRatio (pow_nonneg bnn _))) valueNN
      _=_:=by ring
  exact applyLaw.trans ((add_le_add term鈧?term鈧?.trans_eq (add_mul _ _ _).symm)



/-- Read the angular dimensions of this elected radial room and use its original layout
to produce moment strata on the augmented coordinates. -/
theorem OriginalRadialRoomTrace.moment_strata
    {i:芦喂禄} {site:MixedPhysicalSite (鈩曗姇鈩? 芦喂禄 n M} {xm:M} {a:鈩潁
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (未鈧?=未鈧? anchors R)
    (degree slots:鈩? (reserve velocity:鈩?
    (count:R.packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true))
    (layouts:鈭€c鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true),鈭€arity:Fin c鈫掆剷,
      (鈭€j,arity j鈮nchors.momentArityBound)鈫扲adialMomentStrata arity degree slots reserve 鈭?
      Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots鈮elocity) :
    鈭僶ldArity:Fin R.packet.count鈫掆剷,(鈭€j,R.packet.arity j=oldArity j+1) 鈭?
      RadialMomentStrata oldArity degree slots reserve 鈭?
      Real.sqrt ((radialMomentHaar oldArity).real univ)*Real.sqrt slots鈮elocity := by
  obtain 鉄▂,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,shape,_鉄?=trace
  let old:=fun j=>P.arity (labels.symm j)
  refine 鉄╫ld,?_,layouts _ count old (fun j=>menu.arity_le anchors hx stamp kernel frame (labels.symm j))鉄?
  intro j
  simpa only [old,labels.apply_symm_apply] using (shape (labels.symm j)).1

theorem radial_estimate_of_rows {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) : estimate := by
  cases keepRows
  路 exact paid
  路 exact paid.1

theorem radial_rows_at_purchase {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) (kept : keepRows=true) : rows := by
  subst keepRows
  exact paid.2

theorem radial_estimate_keep_rows {estimate rows : Prop} (keepRows : Bool)
    (paid : estimate) (price : keepRows=true 鈫?rows) : MaterialEstimateWithRows keepRows estimate rows := by
  cases keepRows
  路 exact paid
  路 exact 鉄╬aid,price rfl鉄?

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithRowPrices
    (keepRows : Bool) (rowCost inverseCost : 鈩曗啋鈩?
    (grades:PaidMaterialGrades n) (angularAt:鈩曗啋鈩濃啋鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (positiveCost:Option (鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop):=none) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    鈭?slow jointCost:鈩曗啋鈩?
    let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (jointCost 0=quote.initialJointFee 鈭?slow 0=quote.initialSlowFee) 鈭?
    鈭€ ceiling:鈩曗啋鈩?(鈭€k,0<ceiling k)鈫?
    鈭僺lot:M鈫扢,(鈭€xm,slot xm鈭坮ooms.centers) 鈭?鈭€centers:芦喂禄鈫扢odel,
    鈭僺mall:(terminalWidth:鈩?鈮?,鈭僣aps:鈩曗啋鈩?(鈭€k,0<caps k鈭aps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      (鈭€k:鈩?k鈮?鈫抦atch positiveCost with
        | none => caps k鈮eiling k
        | some pay => caps k鈮eiling k 鈭?鈭€h:鈩?0<h鈫抙鈮initeExitCap atlas blocks caps guard hg k鈫?
            pay k (slow k) (jointCost k) (ceiling k) h) 鈭?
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
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        (鈭€xm:M,(R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
        (鈭€xm:M,MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (未鈧?=未鈧? anchors (R xm) keepRows)
          (PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t (rowCost stage) (inverseCost stage))) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.位 (radialMaterialValueFee n r quote.gaussianValue) 鈭?
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€a,((R xm).packet.density a:鈩?鈮nchors.productMassFee) 鈭?
          鈭€Z鈯?R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) 鈭?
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

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithOrders
    (grades:PaidMaterialGrades n) (angularAt:鈩曗啋鈩濃啋鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (positiveCost:Option (鈩曗啋鈩濃啋鈩濃啋鈩濃啋鈩濃啋Prop):=none) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    鈭?slow jointCost:鈩曗啋鈩?
    let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (jointCost 0=quote.initialJointFee 鈭?slow 0=quote.initialSlowFee) 鈭?
    鈭€ ceiling:鈩曗啋鈩?(鈭€k,0<ceiling k)鈫?
    鈭僺lot:M鈫扢,(鈭€xm,slot xm鈭坮ooms.centers) 鈭?鈭€centers:芦喂禄鈫扢odel,
    鈭僺mall:(terminalWidth:鈩?鈮?,鈭僣aps:鈩曗啋鈩?(鈭€k,0<caps k鈭aps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      (鈭€k:鈩?k鈮?鈫抦atch positiveCost with
        | none => caps k鈮eiling k
        | some pay => caps k鈮eiling k 鈭?鈭€h:鈩?0<h鈫抙鈮initeExitCap atlas blocks caps guard hg k鈫?
            pay k (slow k) (jointCost k) (ceiling k) h) 鈭?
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
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        (鈭€xm:M,(R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
        (鈭€xm:M,OriginalRadialRoomTrace (未鈧?=未鈧? anchors (R xm)) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.位 (radialMaterialValueFee n r quote.gaussianValue) 鈭?
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€a,((R xm).packet.density a:鈩?鈮nchors.productMassFee) 鈭?
          鈭€Z鈯?R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) 鈭?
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

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesWithOrders
    (grades:PaidMaterialGrades n)
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩? (keepInitial:Bool:=false) : Prop :=
  quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=fun _ _=>r)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial false

/-- The two observer errors for the actual positive positions on one correction history.
The sampled diagonal and the placed strain use the same finite partition and physical width. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryStages
    (angularAt:鈩曗啋鈩濃啋鈩? {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (tolerance:鈩曗啋鈩? : Prop :=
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
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        (鈭€xm:M,((R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
          (鈭€j,(R xm).packet.arity j鈮nchors.momentArityBound) 鈭?
          OriginalRoomFrozenResponses (book:=book) (未鈧?=未鈧? (R xm)) 鈭?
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
          (鈭僡toms:鈭€i:鈫鈧€.labels,OriginalAngularAtoms (G i).law鈧€,
            (鈭€i,(鈭€j,0<Real.sqrt ((atoms i).weight j)) 鈭?
              (鈭慾,(Real.sqrt ((atoms i).weight j))^2=(G i).law鈧€.real univ)) 鈭?
            鈭€o:芦喂禄,let ob:=site.chart o
            let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
            let sampled:=fun z=>鈭慽:鈫鈧€.labels,鈭憀,(atoms i).diagonal (prim i l) ob z
            let leading:=chartTensorField ob site.demand.val-chartTensorField ob
              (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
            鈭€z鈭坰ite.obs o,鈭€k鈮,鈭€u v:Model,
              Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                ((2*tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) 鈭?
              Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                ((tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?))) 鈭?
          E鈧€.SitewisePrimaryReturn R order p N scalar par band state.amplitude d step
            (tolerance stage*state.amplitude^(9/8:鈩?) (2*tolerance stage*state.amplitude^(9/8:鈩?)
            (tolerance stage*state.amplitude^(9/8:鈩?)


/-- Spend the pre-request first-band quote and refine the positive reference
budgets once for the measured continuous primary. Every original window,
source jet and solved density remains attached to the same partition. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.priced_primary_stages_at_angular_radius
    (angularAt:鈩曗啋鈩濃啋鈩? (keepLayout useGrid:Bool)
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (tolerance:鈩曗啋鈩? (pos:鈭€k,0<tolerance k)
    (stages:quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (keepLayout:=keepLayout) (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).尾)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).尾
    let depth鈧€:=nativeGridFeedbackDepth n 0
    let p鈧€:=depth鈧€-520
    let N鈧€:=quarticFeedbackBase (blocks.block 1).grade depth鈧€ (0:Fin 2).castSucc
    (鈭€h:鈩?0<h鈫抙鈮?installedQuarticAmplitude atlas blocks request guard hg鈫掆垁x:鈩?
      (x=blockExponent 0 鈭?x=blockExponent 0+2*(parAt 0).尾)鈫?
      let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
      (if useGrid then quote.spatialSourcePrice geometry (parAt 0) p鈧€ N鈧€ quote.initialJointFee
          (quote.solvedSourceFees geometry) else quote.initialPositivePrimaryFee geometry (parAt 0) p鈧€ N鈧€)*(Real.sqrt (h^x)/w)^(p鈧€+1)鈮?
        tolerance 0*h^(9/8:鈩? 鈭?Real.sqrt (h^x)鈮) 鈫?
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
        (鈭€p鈮,鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) 鈭?
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        鈭€x:鈩?鈭€band:x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾,
          let d:=Real.sqrt (state.amplitude^x)
          if useGrid then
            let step:{v:鈩?/0<v}:=鉄╠*state.amplitude^par.尾,
              mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
                (Real.rpow_pos_of_pos state.positive _)鉄?
            let prim:=fun i=>E鈧€.chargedGridPrimary R order p scalar par band i d step
            (鈭僡toms:鈭€i:鈫鈧€.labels,OriginalAngularAtoms (G i).law鈧€,
              (鈭€i,(鈭€j,0<Real.sqrt ((atoms i).weight j)) 鈭?
                (鈭慾,(Real.sqrt ((atoms i).weight j))^2=(G i).law鈧€.real univ)) 鈭?
              鈭€o:芦喂禄,let ob:=site.chart o
              let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>鈭慽:鈫鈧€.labels,鈭憀,(atoms i).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
              鈭€z鈭坰ite.obs o,鈭€k鈮,鈭€u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) 鈭?
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?))) 鈭?
            E鈧€.SitewisePrimaryReturn R order p N scalar par band state.amplitude d step
              (tolerance stage*state.amplitude^(9/8:鈩?) (2*tolerance stage*state.amplitude^(9/8:鈩?)
              (tolerance stage*state.amplitude^(9/8:鈩?)
          else
            鈭€o:芦喂禄,let ob:=site.chart o
            let leading:=chartTensorField ob site.demand.val-chartTensorField ob
              (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
            let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
            鈭€z鈭坰ite.obs o,鈭€k鈮,鈭€u v:Model,
              Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                ((tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) := by
  classical
  intro grades lossAt depth鈧€ p鈧€ N鈧€ initial orders
  obtain 鉄╯low,jointCost,first,chooseWindows鉄?=stages
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have same:costs 0=quote.solvedSourceFees geometry 鈭?jointCost 0=quote.initialJointFee 鈭?
      slow 0=quote.initialSlowFee:=first
  let count:=鈭憃:芦喂禄,Fintype.card (anchors.Label o true)
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let nAt:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  have rate:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  let continuousCost:=fun k=>physicalPositivePrimaryPairFee atlas geometry (pAt k) (nAt k) count (parAt k)
    anchors.productMassFee (jointCost k) quote.位 quote.gaussianValue rate (fun j=>(costs k j).2)
  let price:=fun k=>if useGrid then quote.spatialSourcePrice geometry (parAt k) (pAt k) (nAt k)
      (jointCost k) (costs k) else continuousCost k
  have one (k:鈩?:1鈮rice k:=by
    cases useGrid
    路 exact le_max_left _ _
    路 exact quote.one_le_spatialSourcePrice geometry (parAt k) (pAt k) (nAt k) (jointCost k) (costs k)
  have before:price 0=(if useGrid then quote.spatialSourcePrice geometry (parAt 0) p鈧€ N鈧€
      quote.initialJointFee (quote.solvedSourceFees geometry) else quote.initialPositivePrimaryFee geometry
      (parAt 0) p鈧€ N鈧€):=by
    cases useGrid
    路 change physicalPositivePrimaryPairFee atlas geometry p鈧€ N鈧€ count (parAt 0) anchors.productMassFee
        (jointCost 0) quote.位 quote.gaussianValue rate (fun j=>(costs 0 j).2)=_
      rw [same.1,same.2.1] <;> rfl
    路 change quote.spatialSourcePrice geometry (parAt 0) p鈧€ N鈧€ (jointCost 0) (costs 0)=_
      rw [same.1,same.2.1]
  choose tail tailPos tailOne spend using fun k=>
    exists_fixed_positive_primary_entry n k (parAt k) (price k) (tolerance k) (one k) (pos k)
  refine 鉄╯low,jointCost,same,?_鉄?
  intro ceiling ceilingPos
  obtain 鉄╯lot,belongs,windows鉄?=chooseWindows (fun k=>min (tail k) (ceiling k))
    (fun k=>lt_min (tailPos k) (ceilingPos k))
  refine 鉄╯lot,belongs,?_鉄?
  intro centers
  obtain 鉄╯mall,caps,paid,capsZero,amplitude,below,table,points鉄?=windows centers
  refine 鉄╯mall,caps,paid,capsZero,amplitude,fun k nz=>(below k nz).trans (min_le_right _ _),table,?_鉄?
  intro stage state standard init exit low phase wave par J fee site t own
  obtain 鉄≧,E鈧€,widths,bumps,admitted,counted,hw,roomsAt,targets鉄?=
    points stage state standard init exit low phase wave
  have number (xm:M):(R xm).packet.count鈮ount:=by
    cases keepLayout
    路 exact counted xm
    路 exact (counted xm).1
  refine 鉄≧,E鈧€,widths,bumps,admitted,counted,hw,roomsAt,?_鉄?
  intro order target G
  obtain 鉄╦ets,floors鉄?=targets order
  refine 鉄╦ets,floors,?_鉄?
  intro depth p N x band d
  let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
  have shape:N+p+5鈮:=by
    change (blocks.block (stage+1)).grade+2*(depth+1)+p+5鈮?
      (blocks.block (stage+1)).grade+p+3+2*(depth+1)+3
    omega
  have widthValue:(w:鈩?=(1+32:鈩?*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-(blockExponent stage/640-par.尾))/128=_
    rw [show blockExponent stage/2-par.尾-(blockExponent stage/640-par.尾)=
      blockExponent stage/2-blockExponent stage/640 by ring]
  have widthOne:(w:鈩?鈮?:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0鈮lockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have cost:price stage*(d/(w:鈩?)^(p+1)鈮olerance stage*state.amplitude^(9/8:鈩? 鈭?d鈮?w:鈩?:=by
    rw [widthValue]
    by_cases zero:stage=0
    路 subst stage
      rw [before]
      exact initial state.amplitude state.positive init x band
    路 have buy:state.amplitude鈮ail stage:=
        exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
          ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      exact spend stage state.amplitude state.positive buy x band
  have half (i:鈫鈧€.labels) (a:Fin (R i.val).packet.count) (c:Model)
      (hc:c鈭坈losedBall (R i.val).center (E鈧€.width i.val)) :
      0鈮鈧€.actualStrength R order p scalar i a d c:=by
    let 尉:(E鈧€.equation R i).domain:=鉄╟,((E鈧€.buffer i.val).2 hc).1鉄?
    rw [E鈧€.actualStrength_eq R order p scalar i a d 尉]
    exact (by norm_num : (0:鈩?鈮?/2).trans
      (floors p (by omega) x band d 鉄≧eal.sqrt_nonneg _,le_rfl鉄?i a 尉)
  cases useGrid
  路 intro o ob leading physical z hz k hk u v
    exact E鈧€.positive_primary_component_at_entry R order p N J shape scalar count
      (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.位 quote.gaussianValue
      rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
      anchors.productMassFee_one (fun j=>(fee j).2) (tolerance stage) cost.1
      (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
      (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
      (admitted order x band) cost.2 half o z (observed_inside_physical_source site chart charts cover o hz) k hk u v
  路 intro step prim
    let m:=fixedPrimaryMeshOrder par p
    let material:=(d/(w:鈩?)^(p+1)
    let mesh:=((step:鈩?/d)^m
    let grid:=physicalFrozenGridPairFee atlas geometry p N m count par anchors.productMassFee (jointCost stage)
      quote.位 quote.gaussianValue rate (fun j=>(fee j).2)
    let cont:=continuousCost stage
    let angular:=tolerance stage*state.amplitude^(9/8:鈩?
    have ap:0<angular:=mul_pos (pos _) (Real.rpow_pos_of_pos state.positive _)
    have gn:0鈮rid:=zero_le_one.trans (le_max_left _ _)
    have cn:0鈮ont:=zero_le_one.trans (le_max_left _ _)
    have matNN:0鈮aterial:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
    have meshNN:0鈮esh:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
    have combined:(cont+2*grid)*material鈮ngular:=cost.1
    let fixedWidth:鈩?=(1+32:鈩?*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128
    have sameRatio:(d/fixedWidth)^(p+1)=material:=by
      rw [鈫恠how (w:鈩?=fixedWidth from widthValue]
    have expanded:(cont+2*grid)*(d/fixedWidth)^(p+1)鈮ngular:=by
      rw [sameRatio]
      exact combined
    have arms:=fixed_primary_spatial_budget par p cont grid (tolerance stage) gn
      state.positive state.small.le band expanded
    change 0<(step:鈩? 鈭?(step:鈩?鈮 鈭?mesh鈮?d/fixedWidth)^(p+1) 鈭?
      (d/fixedWidth)^(p+1)*cont+((d/fixedWidth)^(p+1)+mesh)*grid鈮ngular at arms
    rw [sameRatio] at arms
    have left:(material+mesh)*grid+angular鈮?*tolerance stage*state.amplitude^(9/8:鈩?:=by
      have reserve:=arms.2.2.2
      dsimp only [angular] at reserve 鈯?
      nlinarith only [reserve,mul_nonneg matNN cn]
    have right:cont*material鈮olerance stage*state.amplitude^(9/8:鈩?:=by
      have reserve:=arms.2.2.2
      dsimp only [angular] at reserve
      nlinarith only [reserve,mul_nonneg (add_nonneg matNN meshNN) gn]
    constructor
    路 obtain 鉄╝toms,positive,read鉄?=E鈧€.charged_grid_component_jets R order p N J m shape scalar count
        (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.位 quote.gaussianValue
        rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
        anchors.productMassFee_one (fun j=>(fee j).2) step (2*tolerance stage) (tolerance stage) angular ap left right
        (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
        (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
        (admitted order x band) cost.2 arms.2.1
        (fun i a 尉=>floors p (by omega) x band d 鉄≧eal.sqrt_nonneg _,le_rfl鉄?i a 尉)
      refine 鉄╝toms,positive,?_鉄?
      intro o ob physical sampled leading z hz k hk u v
      exact read o z hz (observed_inside_physical_source site chart charts cover o hz) k hk u v
    路 have use:=E鈧€.charged_grid_component_jets_of_site_atoms R order p N J m shape scalar count
        (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.位 quote.gaussianValue
        rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
        anchors.productMassFee_one (fun j=>(fee j).2) step (2*tolerance stage) (tolerance stage) angular left right
        (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
        (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
        (admitted order x band) cost.2 arms.2.1
        (fun i a 尉=>floors p (by omega) x band d 鉄≧eal.sqrt_nonneg _,le_rfl鉄?i a 尉)
      intro G鈧?prim鈧?atoms angle o ob physical sampled leading z hz k hk u v
      exact use atoms angle o z hz (observed_inside_physical_source site chart charts cover o hz) k hk u v

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.continuous_primary_stages_at_angular_radius
    (angularAt:鈩曗啋鈩濃啋鈩? (keepLayout:Bool)
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (tolerance:鈩曗啋鈩? (pos:鈭€k,0<tolerance k)
    (stages:quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (keepLayout:=keepLayout) (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).尾)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).尾
    let depth鈧€:=nativeGridFeedbackDepth n 0
    let p鈧€:=depth鈧€-520
    let N鈧€:=quarticFeedbackBase (blocks.block 1).grade depth鈧€ (0:Fin 2).castSucc
    (鈭€h:鈩?0<h鈫抙鈮?installedQuarticAmplitude atlas blocks request guard hg鈫掆垁x:鈩?
      (x=blockExponent 0 鈭?x=blockExponent 0+2*(parAt 0).尾)鈫?
      let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
      quote.initialPositivePrimaryFee geometry (parAt 0) p鈧€ N鈧€*(Real.sqrt (h^x)/w)^(p鈧€+1)鈮?
        tolerance 0*h^(9/8:鈩? 鈭?Real.sqrt (h^x)鈮) 鈫?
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
        (鈭€p鈮,鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) 鈭?
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        鈭€x:鈩?鈭€band:x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾,
          let d:=Real.sqrt (state.amplitude^x)
          鈭€o:芦喂禄,let ob:=site.chart o
          let leading:=chartTensorField ob site.demand.val-chartTensorField ob
            (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
          let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
          鈭€z鈭坰ite.obs o,鈭€k鈮,鈭€u v:Model,
            Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
              ((tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) := by
  exact quote.priced_primary_stages_at_angular_radius (angularAt:=angularAt) (keepLayout:=keepLayout)
      (useGrid:=false) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) smoothFout geometry charts cover
      request guard hg slopePos slopeOne parAt tolerance pos stages

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.continuous_primary_stages
    {tol physical 纬 scalar:鈩潁
    (quote:anchors.WeakMaterialQuote tol physical 纬 scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (tolerance:鈩曗啋鈩? (pos:鈭€k,0<tolerance k)
    (stages:quote.DensityStagesWithOrders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).尾)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).尾
    let depth鈧€:=nativeGridFeedbackDepth n 0
    let p鈧€:=depth鈧€-520
    let N鈧€:=quarticFeedbackBase (blocks.block 1).grade depth鈧€ (0:Fin 2).castSucc
    (鈭€h:鈩?0<h鈫抙鈮?installedQuarticAmplitude atlas blocks request guard hg鈫掆垁x:鈩?
      (x=blockExponent 0 鈭?x=blockExponent 0+2*(parAt 0).尾)鈫?
      let w:=(1+32:鈩?*h^(blockExponent 0/2-blockExponent 0/640)/128
      quote.initialPositivePrimaryFee geometry (parAt 0) p鈧€ N鈧€*(Real.sqrt (h^x)/w)^(p鈧€+1)鈮?
        tolerance 0*h^(9/8:鈩? 鈭?Real.sqrt (h^x)鈮) 鈫?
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
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) r xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        (鈭€xm:M,(R xm).packet.count鈮も垜o:芦喂禄,Fintype.card (anchors.Label o true)) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds r quote.位 quote.gaussianValue 鈭?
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
          鈭€o:芦喂禄,let ob:=site.chart o
          let leading:=chartTensorField ob site.demand.val-chartTensorField ob
            (linearStrain (I:=IM) site.蟽 site.reference (E鈧€.triangleMean R order p scalar d).field)
          let physical:=fun z=>鈭慽:鈫鈧€.labels,chartTensorField ob (E鈧€.integratedRoomTensor R order p scalar par band i d).val z
          鈭€z鈭坰ite.obs o,鈭€k鈮,鈭€u v:Model,
            Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
              ((tolerance stage*state.amplitude^(9/8:鈩?)*(鈥杣鈥?鈥杤鈥?)) := by
  exact quote.continuous_primary_stages_at_angular_radius (angularAt:=fun _ _=>r) (keepLayout:=false)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) smoothFout geometry charts cover
      request guard hg slopePos slopeOne parAt tolerance pos stages

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStages
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (blocks.block 1).grade)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (geometry:MixedPriceGeometry atlas)
    (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard) (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    鈭?slow jointCost:鈩曗啋鈩?
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry 鈭?
    鈭僺lot:M鈫扢,(鈭€xm,slot xm鈭坮ooms.centers) 鈭?鈭€centers:芦喂禄鈫扢odel,
    鈭僺mall:(terminalWidth:鈩?鈮?,鈭僣aps:鈩曗啋鈩?(鈭€k,0<caps k鈭aps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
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
      let t:=(1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-par.畏)
      let own:=fun xm:M=>rooms.chart (slot xm)
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) r xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds r quote.位 quote.gaussianValue 鈭?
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

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
