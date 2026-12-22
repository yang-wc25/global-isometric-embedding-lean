import CriticalEmbedding.Coefficients.NativeElectionContinuousStages

/-! Modular slice `NativeElectionReachedDensities` extracted from `NativeSmoothedShapeElection.lean`. -/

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
/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_at_angular_radius
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:鈩曗啋鈩濃啋鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) (keepInitial:Bool:=false) (keepLayout:Bool:=true) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) 鈫?
    quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial keepLayout := by
  classical
  intro orders initialEntry
  obtain 鉄╯low,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states鉄?=run
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroCost:costs 0=quote.solvedSourceFees geometry:=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  have first : jointCost 0=quote.initialJointFee:=jointZero
  have firstSlow : slow 0=quote.initialSlowFee:=slowZero
  refine 鉄╯low,jointCost,?_,?_鉄?
  路 cases keepInitial
    路 exact zeroCost
    路 exact 鉄▃eroCost,first,firstSlow鉄?
  intro ceiling ceilingPos
  refine 鉄╯lot,fun x=>(slots x).1,?_鉄?
  intro centers
  obtain 鉄╯mall,old,oldPaid,oldZero,_,oldTable,points鉄?=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:鈩?>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:鈩?:0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:鈩?:caps k鈮ld k:=by
    by_cases z:k=0
    路 simp [caps,z]
    路 simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:鈩?:0<caps k 鈭?caps k鈮equest k:=by
    refine 鉄?_,(below k).trans (oldPaid k).2鉄?
    by_cases z:k=0
    路 simpa only [caps,if_pos z] using (oldPaid k).1
    路 simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine 鉄╯mall,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_鉄?
  路 intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))鈮eiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  路 intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude鈮ntry stage:=by
    by_cases z:stage=0
    路 subst stage
      change _鈮hysicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroCost]
      exact initial.trans initialEntry
    路 have smallAt:caps stage鈮ntry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let bound:=max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:鈩?/0<s}:=鉄╰/128,by positivity鉄?
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).蔚 exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:鈩?鈮tate.width*state.amplitude^(blocks.block stage).蔚:=by
    obtain 鉄╛,_,_,uSmall,_,sourceSmall,_鉄?=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.尾-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.尾-2*lossAt stage))鈮 at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)/128鈮
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.尾-lossAt stage)]
  have baseWidth:(1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-par.畏)/128鈮?w:鈩?:=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.尾-lossAt stage鈮lockExponent stage/2-par.尾-par.畏 by linarith only [wide stage])
    change (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-par.畏)/128鈮?
      (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:鈩?鈮?:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).蔚_pos.le)).trans state.width_le_one)
  have short:(w:鈩?鈮?*t:=by change t/128鈮?*t; linarith only [tpos]
  let nativeWidth:{s:鈩?/0<s}:=鉄≧eal.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)鉄?
  choose y coord hx reached using points
  have individual (xm:M):
      鈭?R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      R.radius=t/4 鈭?Metric.closedBall R.center (2*R.radius)鈯咰enteredGaussianMenu.sourceInterior site (own xm) 鈭?
      R.ground.cut=physicalGroundCutoff n 鈭?R.active鈯唖ite.obs (own xm) 鈭?
      鈭?m:鈩?鈭?f:Fin m鈮僃in R.packet.count,m鈮ount 鈭?
        (鈭€z鈭圧.active,鈥朢.packet.templateRaw f z鈥栤墹bound) 鈭?
        (鈭€z鈭圧.active,鈭€a:Fin m,鈭€u:Model,鈥杣鈥?1鈫抣et p:=R.packet.templateRaw f z a
          鈭僯,纬/2鈮?inner 鈩?(p.2.1 (p.1 j)) u) 鈭?
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) 鈭?
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.位 quote.gaussianValue 鈭?
        (鈭€Z鈯哛.packet.window,R.packet.JointCoefficientPrice J w Z (jointCost stage)) 鈭?
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
          鈭€j,(R.packet.density j:鈩?鈮nchors.productMassFee) 鈭?
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:鈩? true 鈭?
        (鈭€j,R.packet.arity j鈮nchors.momentArityBound) 鈭?
        OriginalRoomFrozenResponses (book:=book) (未鈧?=未鈧? R := by
    let a:=slot xm
    let i:=own xm
    have member:a鈭坮ooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:鈩? 鈥?y xm鈭?extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:鈩? 鈥?y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain 鉄╤t,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawJet,damping,jointPrice,responses,plan鉄?=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:鈩?*Real.sqrt (state.amplitude^(blockExponent stage-2*par.尾-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:鈩? 鈥?y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:鈩? 鈥?y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)鈯咰enteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active鈯哤.domain:=by rw [equals]; exact room.subset
    have obs:room.active鈯唖ite.obs i:=by
      intro z hz
      have outer:z鈭圡etric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4鈮?*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine 鉄╮oom,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.位 quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.尾 par.beta_pos.le par.fine_width phase wave,
      menu.arity_le anchors (hx xm) _ _ _,responses鉄?
    change Metric.closedBall (y xm) (2*(t/4))鈯哶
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
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have arities (x:M):=(items x).2.2.2.2.2.2.2.2.1
  have responses (x:M):=(items x).2.2.2.2.2.2.2.2.2
  obtain 鉄‥鈧€,kept,bumps鉄?=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count鈮ount:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine 鉄≧,E鈧€,kept,bumps,?_,?_,w.property,?_鉄?
  路 intro order x band i a
    have ex:blockExponent stage鈮:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)鈮?:=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.尾)鈮?R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.尾-lossAt stage鈮/2-par.尾 by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.尾)鈮?1+32)*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.尾-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)鈮tate.amplitude^(x/2-par.尾):=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain 鉄╟apEq,cutoff,_鉄?=E鈧€.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.尾)鈮?(E鈧€.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.尾))
    refine 鉄╯mallWidth,roots.trans capOk,capOk,?_鉄?
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  路 cases keepLayout
    路 exact counts
    路 exact fun xm=>鉄╟ounts xm,arities xm,responses xm鉄?
  路 intro v
    refine 鉄╢un x=>鉄╟ut x,damping x,massBounds x,jointPaid x鉄??_鉄?
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (魏:=鈩曗姇鈩?
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout 伪t slopePos slopeOne
      stage par.尾 par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E鈧€.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.位 quote.gaussianValue anchors.productMassFee (jointCost stage)
      bound 纬 (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:鈩? (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

/-- At every installed stage, select the radial room before its partition and
Gaussian family, and spend the radial first-entry receipt on both physical bands. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices
    (keepRows : Bool) (rowCost inverseCost : 鈩曗啋鈩?
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:鈩曗啋鈩濃啋鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesSelectingWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮uote.initialRadialDensityEntry geometry (parAt 0) 鈫?
    quote.RadialDensityStagesWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  classical
  intro orders initialEntry
  obtain 鉄╯low,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states鉄?=run
  let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroEntry : physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)=
      quote.initialRadialDensityEntry geometry (parAt 0):=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  refine 鉄╯low,jointCost,鉄╦ointZero,slowZero鉄??_鉄?
  intro ceiling ceilingPos
  refine 鉄╯lot,fun x=>(slots x).1,?_鉄?
  intro centers
  obtain 鉄╯mall,old,oldPaid,oldZero,_,oldTable,points鉄?=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:鈩?>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:鈩?:0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:鈩?:caps k鈮ld k:=by
    by_cases z:k=0
    路 simp [caps,z]
    路 simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:鈩?:0<caps k 鈭?caps k鈮equest k:=by
    refine 鉄?_,(below k).trans (oldPaid k).2鉄?
    by_cases z:k=0
    路 simpa only [caps,if_pos z] using (oldPaid k).1
    路 simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine 鉄╯mall,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_鉄?
  路 intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))鈮eiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  路 intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude鈮ntry stage:=by
    by_cases z:stage=0
    路 subst stage
      change _鈮hysicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroEntry]
      exact initial.trans initialEntry
    路 have smallAt:caps stage鈮ntry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let bound:=max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:鈩?/0<s}:=鉄╰/128,by positivity鉄?
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).蔚 exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:鈩?鈮tate.width*state.amplitude^(blocks.block stage).蔚:=by
    obtain 鉄╛,_,_,uSmall,_,sourceSmall,_鉄?=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.尾-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.尾-2*lossAt stage))鈮 at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)/128鈮
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.尾-lossAt stage)]
  have baseWidth:(1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-par.畏)/128鈮?w:鈩?:=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.尾-lossAt stage鈮lockExponent stage/2-par.尾-par.畏 by linarith only [wide stage])
    change (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-par.畏)/128鈮?
      (1+32:鈩?*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:鈩?鈮?:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).蔚_pos.le)).trans state.width_le_one)
  have short:(w:鈩?鈮?*t:=by change t/128鈮?*t; linarith only [tpos]
  let nativeWidth:{s:鈩?/0<s}:=鉄≧eal.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)鉄?
  choose y coord hx reached using points
  have individual (xm:M):
      鈭?R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      R.radius=t/4 鈭?Metric.closedBall R.center (2*R.radius)鈯咰enteredGaussianMenu.sourceInterior site (own xm) 鈭?
      R.ground.cut=physicalGroundCutoff n 鈭?R.active鈯唖ite.obs (own xm) 鈭?
      鈭?m:鈩?鈭?f:Fin m鈮僃in R.packet.count,m鈮ount 鈭?
        (鈭€z鈭圧.active,鈥朢.packet.templateRaw f z鈥栤墹bound) 鈭?
        (鈭€z鈭圧.active,鈭€a:Fin m,鈭€u:Model,鈥杣鈥?1鈫抣et p:=R.packet.templateRaw f z a
          鈭僯,纬/2鈮?inner 鈩?(p.2.1 (p.1 j)) u) 鈭?
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) 鈭?
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.位 (radialMaterialValueFee n r quote.gaussianValue) 鈭?
        (鈭€Z鈯哛.packet.window,R.packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) 鈭?
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
          鈭€j,(R.packet.density j:鈩?鈮nchors.productMassFee) 鈭?
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:鈩? true 鈭?
        MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (未鈧?=未鈧? anchors R keepRows)
          (PurchasedNormalRowBounds R.normal met J R.packet.window t (rowCost stage) (inverseCost stage)) := by
    let a:=slot xm
    let i:=own xm
    have member:a鈭坮ooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:鈩? 鈥?y xm鈭?extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:鈩? 鈥?y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain 鉄╤t,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawPrices,damping,jointPrice,responses,plan鉄?=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:鈩?*Real.sqrt (state.amplitude^(blockExponent stage-2*par.尾-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawPrices jointPrice
    have rawJet := radial_estimate_of_rows rawPrices
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:鈩? 鈥?y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:鈩? 鈥?y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)鈯咰enteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    obtain 鉄╮oom,labels,center,sameN,radius,active,cut,same,win,layout,rawEq,meanAt,fieldsAt鉄?=
      OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference (site:=site) (idx:=i) (keepWindow:=keepRows)
        N P chartBack stress metN menu.radius forcing (isHaar i) (compact i) t ht window physicalBall
        (fun z hz=>signed z (by rwa [equals]))
    have sub:room.active鈯哖.window:=win 鈻?room.subset
    have oldActive:room.active鈯哤.domain:=by rw [equals]; exact sub
    have obs:room.active鈯唖ite.obs i:=by
      intro z hz
      rw [active] at hz
      exact (observed ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4鈮?*t))) hz)).1
    have collar:Metric.closedBall room.center (2*room.radius)鈯咰enteredGaussianMenu.sourceInterior site i:=by
      rwa [center,radius,show 2*(t/4)=t/2 by ring]
    let f:=menu.slots anchors (hx xm) _ _ _
    have raw:=rawEq _ f
    have card:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at card
    have sameRadius:room.packet.samplingRadius=P.samplingRadius:=room.sample_eq.trans menu.radius.symm
    have cap:P.samplingRadius鈮:=menu.radius.le.trans menu.scale_le
    have originalMass:=menu.product_mass_bounds anchors (hx xm) _ _ _ (fun j=>isHaar i _ _) (fun j=>compact i _ _)
    have massEq:=P.radial_product_masses (fun j=>isHaar i _ _) (fun j=>compact i _ _) room.packet labels layout
    refine 鉄╮oom,radius,collar,cut,obs,_,f.trans labels,card.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      ?_,?_,?_,?_,?_,?_,?_,?_鉄?
    路 intro z hz
      rw [raw (sub hz)]
      exact W.cost z (oldActive hz)
    路 intro z hz a u hu
      rw [raw (sub hz)]
      exact W.margin z (oldActive hz) a u hu
    路 have old:=rawJet w short room.active oldActive
      refine 鉄╫ld.1,?_鉄?
      intro k hk z hz
      rw [((raw.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (饾暅:=鈩? k).eq_of_nhds]
      exact old.2 k hk z hz
    路 simpa only [menu.radius] using same.polynomial_bounds win P.radius_pos cap ratePos.le damping
    路 intro Z fit
      have oldZ:Z鈯哖.window:=win 鈻?fit
      exact same.joint_price sameRadius J w wOne Z oldZ r quote.位 quote.gaussianValue (jointCost stage)
        _ cap damping (jointPrice w short wOne Z (by rwa [equals]))
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.1
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.2
    路 refine 鉄╩assEq.1.le.trans originalMass.1,?_鉄?
      intro j
      obtain 鉄╝,rfl鉄?=labels.surjective j
      exact (massEq.2 a).le.trans (originalMass.2 a)
    路 exact meanAt _ f _ _ _ _ true (plan geometry slopePos slopeOne par.尾 par.beta_pos.le par.fine_width phase wave)
    路 refine radial_estimate_keep_rows keepRows ?_ ?_
      路 have convexWindow:Convex 鈩?P.window:=by rw [window]; exact convex_ball _ _
        have registered : MaterialEstimateWithRows keepRows _
            (menu.RegisteredRawWindow anchors (hx xm) _ _ _ 鈭?Convex 鈩?P.window) :=
          radial_estimate_keep_rows keepRows receipt
            (fun kept=>鉄?radial_rows_at_purchase rawPrices kept).2,convexWindow鉄?
        refine 鉄▂ xm,N,P,hx xm,_,_,_,menu,registered,labels,center,sameN,same,win,layout,?_,fieldsAt鉄?
        intro degree m鈧€ price coord pos paid coordOne cf cb insideBody
        exact same.frozen_angular_jets win sameRadius _ cap pos
          ((responses degree m鈧€ price coord paid coordOne cf cb insideBody).2)
          (radial_gaussian_joint_price_before_rooms n (degree+1+m鈧€) r price).choose_spec.2
      路 intro kept
        rw [sameN,win,鈫恊quals]
        exact (radial_rows_at_purchase rawPrices kept).1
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
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have traces (x:M):=(items x).2.2.2.2.2.2.2.2
  obtain 鉄‥鈧€,kept,bumps鉄?=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count鈮ount:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine 鉄≧,E鈧€,kept,bumps,?_,counts,traces,w.property,?_鉄?
  路 intro order x band i a
    have ex:blockExponent stage鈮:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)鈮?:=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.尾)鈮?R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.尾-lossAt stage鈮/2-par.尾 by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.尾)鈮?1+32)*state.amplitude^(blockExponent stage/2-par.尾-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.尾-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)鈮tate.amplitude^(x/2-par.尾):=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain 鉄╟apEq,cutoff,_鉄?=E鈧€.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.尾)鈮?(E鈧€.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.尾))
    refine 鉄╯mallWidth,roots.trans capOk,capOk,?_鉄?
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  路 intro v
    refine 鉄╢un x=>鉄╟ut x,damping x,massBounds x,jointPaid x鉄??_鉄?
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (魏:=鈩曗姇鈩?
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout 伪t slopePos slopeOne
      stage par.尾 par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E鈧€.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.位 (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee
      (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))
      bound 纬 (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:鈩? (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:鈩曗啋鈩濃啋鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮uote.initialRadialDensityEntry geometry (parAt 0) 鈫?
    quote.RadialDensityStagesWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  exact quote.all_reached_radial_densities_with_row_prices (keepRows:=false) (rowCost:=fun _=>0) (inverseCost:=fun _=>0)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
    (grades:=grades) (interpolation:=interpolation) (angularAt:=angularAt) (tol:=tol) (physical:=physical)
    (纬:=纬) (scalar:=scalar) (charts:=charts) (compact:=compact) (isHaar:=isHaar) (smoothFout:=smoothFout)
    (geometry:=geometry) (cover:=cover) (L:=L) (伪鈧€:=伪鈧€) (guard:=guard) (hg:=hg) (request:=request)
    (starts:=starts) (slopePos:=slopePos) (slopeOne:=slopeOne) (parAt:=parAt) (lossAt:=lossAt)
    (wide:=wide) (sampled:=sampled) (comparison:=comparison) (velocity:=velocity) (ordinary:=ordinary)
    (run:=run)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_with_orders
    (grades:PaidMaterialGrades n) (interpolation:Bool)
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) (keepInitial:Bool:=false) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) 鈫?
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
        鈭€p鈮,鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=fun _ _=>r) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    charts compact isHaar smoothFout geometry cover L 伪鈧€ guard hg request starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run keepInitial false

/-- Use the original early angular moment layout on the packet first selected at
`r*h^蟽`. The count and arities of every reached room satisfy that same layout. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_stages_on_sampled_angles
    (grades:PaidMaterialGrades n) (interpolation:Bool) (蟽angle:鈩曗啋鈩? (nonnegative:鈭€stage,0鈮は僡ngle stage)
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (requestPos:鈭€k,0<request k) (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) :
    let angularAt:=fun stage (h:鈩?=>r*h^(蟽angle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) 鈫?
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  have radiusPos:0<r:=lt_of_lt_of_le 未pos 未small
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request requestPos guard hg).2.1
  have allowed (stage:鈩? (h:鈩? (hp:0<h) (capH:h鈮?installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt stage h鈭圛oc 0 r:=by
    change 0<r*h^(蟽angle stage) 鈭?r*h^(蟽angle stage)鈮
    exact 鉄╩ul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (capH.trans amplitudeOne.le) (nonnegative stage))鉄?
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
      quote smoothFout request guard hg starts L 伪鈧€ (fun _=>32) run angularAt allowed
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover L 伪鈧€ guard hg
    request starts slopePos slopeOne parAt lossAt wide sampled comparison velocity ordinary selected true true entry

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_density_stages
    (grades:PaidMaterialGrades n) (interpolation:Bool) (蟽angle:鈩曗啋鈩? (nonnegative:鈭€stage,0鈮は僡ngle stage) (degree:鈩?
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (requestPos:鈭€k,0<request k) (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage) (lossAt:鈩曗啋鈩?
    (wide:鈭€stage,(parAt stage).畏鈮ossAt stage)
    (sampled:鈭€stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) :
    let angularAt:=fun stage (h:鈩?=>r*h^(蟽angle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) 鈫?
    鈭?slots:鈩?0<slots 鈭?鈭?amplitude>0,
      (鈭€ k:鈩?k鈮も垜 i:芦喂禄,Fintype.card (anchors.Label i true) 鈫?
        鈭€ arity:Fin k鈫掆剷,(鈭€ j,arity j鈮nchors.momentArityBound) 鈫?
          NativeMomentStrata arity degree slots 鈭?
          Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots鈮mplitude) 鈭?
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  obtain 鉄╯lots,slotsPos,amplitude,positive,layouts鉄?=anchors.initial_fixed_moment_layouts degree
  refine 鉄╯lots,slotsPos,amplitude,positive,layouts,?_鉄?
  exact quote.density_stages_on_sampled_angles (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) 蟽angle nonnegative
    charts compact isHaar smoothFout geometry cover L 伪鈧€ guard hg request requestPos starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run entry

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
    {tol physical 纬 scalar:鈩潁 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar (blocks.block 1).grade)
    (charts:鈭€i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:鈭€i l k,IsCompact (bodies i l k)) (isHaar:鈭€i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (L 伪鈧€ guard:鈩? (hg:0<guard) (request:鈩曗啋鈩? (starts:芦喂禄鈫扢odel鈫扡ocal)
    (slopePos:0<伪t) (slopeOne:伪t鈮?)
    (parAt:鈭€stage,PhysicalFeedbackParameters n stage)
    (comparison velocity:鈩曗啋鈩濃墺0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L 伪鈧€ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) 鈫?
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
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro orders initialEntry
  obtain 鉄╯low,jointCost,zeroCost,pick鉄?=quote.all_reached_densities_with_orders (keepInitial:=false)
    (grades:=PaidMaterialGrades.blockGrades n) (interpolation:=false)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover
    L 伪鈧€ guard hg request starts slopePos slopeOne parAt (fun k=>(parAt k).畏) (fun _=>le_rfl)
    (fun k=>by change (parAt k).畏鈮?*(parAt k).畏; linarith only [(parAt k).eta_pos])
    comparison velocity ordinary run initialEntry
  obtain 鉄╯lot,slots,states鉄?=pick (fun _=>1) (fun _=>zero_lt_one)
  refine 鉄╯low,jointCost,zeroCost,slot,slots,?_鉄?
  intro centers
  obtain 鉄╯mall,caps,paid,same,first,_,table,reached鉄?=states centers
  refine 鉄╯mall,caps,paid,same,first,table,?_鉄?
  intro stage state standard initial exit low phase wave par J fee site t own
  obtain 鉄≧,E鈧€,width,bumps,bandAdmitted,_,rest鉄?=reached stage state standard initial exit low phase wave
  exact 鉄≧,E鈧€,width,bumps,bandAdmitted,rest鉄?

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
