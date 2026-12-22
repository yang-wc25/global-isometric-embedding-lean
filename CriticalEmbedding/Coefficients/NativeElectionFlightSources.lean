import CriticalEmbedding.Coefficients.NativeElectionSignedHistory

/-! Modular slice `NativeElectionFlightSources` extracted from `NativeSmoothedShapeElection.lean`. -/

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


section ActualMixedSource
open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

variable {Sg : Type} [NormedAddCommGroup Sg] [InnerProductSpace 鈩?Sg] [FiniteDimensional 鈩?Sg]
  (jt : Sg鈮冣倵[鈩漖 SymmetricSquare (CriticalEmbedding.E n))
  (base : Basis (Fin n) 鈩?(CriticalEmbedding.E n)) (metric : Sg鈮僉[鈩漖 StrongDual 鈩?Sg) (xy : Basis (Fin n) 鈩?(CriticalEmbedding.E n))
  (chart : 芦喂禄鈫扢)
variable (law : (i : 芦喂禄) 鈫?(nominalUnitChartCore base 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight
    (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
  (support : (i : 芦喂禄) 鈫?(nominalUnitChartCore base 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight
    (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
  (seeds : OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
    place.smooth hh place.immersive place.door rooms names)

/-- The base point of a terminal stress core is the material point of the
reached comparison, even if the compact nominal shell was originally
described as the image of the uncharted global stress kernel. -/
theorem original_normal_mean_core_member
    (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (r : 鈩?
    (i : 芦喂禄) (x : M) (hx : x鈭?extChartAt IM (chart i)).source)
    {F : M鈫扵arget} {e : OpenPartialHomeomorph M Model} {蟽 : 鈩潁
    (N : NormalMeanChart Sg qFrame F e 蟽) (y : Model) (hy : y鈭圢.domain)
    (hits : OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) jt base metric xy chart law support r i x hx N y) :
    x鈭坥riginalCutoffBody atlas chart i := by
  have cut : tsupport (atlas.cutoff i)鈯?extChartAt IM (chart i)).target := by
    simpa only [鈫恜referred i] using atlas.supportCutoff i
  have into := originalCutoffBody_source atlas chart i cut
  obtain 鉄╛,v,ker,unit鉄?:= actual_full_row_unit_stress base 芦D禄 jt g x hx names (N.row y) (N.onto y hy)
  obtain 鉄╫ld,_,_,_,signs鉄?:= hits v ker unit
  obtain 鉄≧,wR,_鉄?:= signs 1 (Or.inl rfl)
  obtain 鉄╬,_,_,foot,a,t,_,_,_,_,eq鉄?:= R.subset wR
  have chartEq := congrArg (fun v => v.1.1) eq
  change extChartAt IM (chart i) p.val.2.1.proj=extChartAt IM (chart i) x at chartEq
  have same := (extChartAt IM (chart i)).injOn (into foot) hx chartEq
  exact same 鈻?foot

variable (fund cap 蟿 : 鈩?
local notation "obsState" r:arg a:arg centers:arg start:arg small:arg stage:arg state:arg x:arg hx:arg y:arg =>
  OriginalNormalMeanState (hh:=hh) (seed:=seed) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
    jt base metric xy chart law support r a centers start small stage state x hx y

/-- On the actual mixed site of the given transfer state, the populated label
has an interior source buffer, and its normalized stress room produces the
whole physical material table. The phase and wavelength are those supplied
to that same mixed site. -/
theorem OriginalNormalMeanState.original_prepared_spatial_tables
    (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : 鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geom.window i))
    (gpos : 鈭€ v : Sg,v鈮?鈫?<metric v v)
    (haar : 鈭€ i w k,(law i w k).IsAddHaarMeasure) (compact : 鈭€ i w k,IsCompact (support i w k))
    (mass : 鈭€ i w k,0<law i w k (support i w k))
    (r : 鈩? (a : M) (centers : 芦喂禄鈫扢odel) (start : Local) (small : (terminalWidth:鈩?鈮?)
    (stage : 鈩? (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x鈭?extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:鈩? 鈥?y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (slopePos : 0<伪t) (slopeOne : 伪t鈮?)
    (fine : 鈩? (hn : 0鈮ine) (hf : 2*fine鈮lockExponent stage/4096)
    (phase : 芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength : 芦喂禄鈫?鈩曗姇鈩?鈫掆劃)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF 伪t slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt 鈭?chartTensorField (site.chart i) site.demand.val
    鈭?N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.蟽,
      (site.chart i).symm y=x 鈭?y鈭圢.domain 鈭?N.stress=jt 鈭?N.metric=(fun _=>metric) 鈭?
      y鈭圕enteredGaussianMenu.sourceInterior site i 鈭?
      鈭?P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r 鈭?EqOn N.forcing forcing P.window 鈭?
        (P.menu y P.atCenter).Signed 鈭?P.PreparedSpatialTables (site:=site) (i:=i) := by
  intro i site forcing
  obtain 鉄∟,mat,hy,stress,met,_,_,_,hits,pay鉄?:= reached
  have old := original_normal_mean_core_member (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
    (fields:=fields) (spray:=spray) jt base metric xy chart law support preferred r i x hx N y hy hits
  have useSite : y鈭圕enteredGaussianMenu.sourceInterior site i :=
    source_interior_of_interior_window site i y (N.inside hy) (mat.symm 鈻?buys i old)
  have coord : centers i+(terminalWidth:鈩? 鈥?y=extChartAt IM (chart i) x :=
    atPoint.trans (congrArg (fun p : PartialEquiv M Model => p x) (preferred i))
  obtain 鉄≒,atRadius,same,sign鉄?:= FullNormalMeanLocalPayment.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) jt base metric xy chart i N law support
    gpos stress (haar i) (compact i) (mass i) r y (fun t => centers i+(terminalWidth:鈩? 鈥?t)
    forcing x hx coord pay
  refine 鉄∟,mat,hy,stress,met,useSite,P,atRadius,same,sign,?_鉄?
  exact P.prepare_spatial_tables (site:=site) (i:=i) sign useSite

theorem OriginalNormalMeanState.original_spatial_tables_at_radius
    (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : 鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geom.window i))
    (gpos : 鈭€ v : Sg,v鈮?鈫?<metric v v)
    (haar : 鈭€ i w k,(law i w k).IsAddHaarMeasure) (compact : 鈭€ i w k,IsCompact (support i w k))
    (mass : 鈭€ i w k,0<law i w k (support i w k))
    (r : 鈩? (a : M) (centers : 芦喂禄鈫扢odel) (start : Local) (small : (terminalWidth:鈩?鈮?)
    (stage : 鈩? (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x鈭?extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:鈩? 鈥?y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (slopePos : 0<伪t) (slopeOne : 伪t鈮?)
    (fine : 鈩? (hn : 0鈮ine) (hf : 2*fine鈮lockExponent stage/4096)
    (phase : 芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength : 芦喂禄鈫?鈩曗姇鈩?鈫掆劃)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF 伪t slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt 鈭?chartTensorField (site.chart i) site.demand.val
    鈭?N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.蟽,
      (site.chart i).symm y=x 鈭?y鈭圢.domain 鈭?N.stress=jt 鈭?N.metric=(fun _=>metric) 鈭?
      y鈭圕enteredGaussianMenu.sourceInterior site i 鈭?
      鈭?P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r 鈭?EqOn N.forcing forcing P.window 鈭?
        (P.menu y P.atCenter).Signed 鈭?P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain 鉄∟,mat,hy,stress,met,inside,P,radius,same,sign,source鉄?:=
    OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact 鉄∟,mat,hy,stress,met,inside,P,radius,same,sign,?_鉄?
  exact P.tables_of_prepared (site:=_) (i:=rooms.chart a) _ _ source


/-- Forget the radius identity while keeping the same chart, menu and source. -/
theorem OriginalNormalMeanState.original_spatial_tables
    (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : 鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geom.window i))
    (gpos : 鈭€ v : Sg,v鈮?鈫?<metric v v)
    (haar : 鈭€ i w k,(law i w k).IsAddHaarMeasure) (compact : 鈭€ i w k,IsCompact (support i w k))
    (mass : 鈭€ i w k,0<law i w k (support i w k))
    (r : 鈩? (a : M) (centers : 芦喂禄鈫扢odel) (start : Local) (small : (terminalWidth:鈩?鈮?)
    (stage : 鈩? (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x鈭?extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:鈩? 鈥?y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (slopePos : 0<伪t) (slopeOne : 伪t鈮?)
    (fine : 鈩? (hn : 0鈮ine) (hf : 2*fine鈮lockExponent stage/4096)
    (phase : 芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength : 芦喂禄鈫?鈩曗姇鈩?鈫掆劃)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF 伪t slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt 鈭?chartTensorField (site.chart i) site.demand.val
    鈭?N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.蟽,
      (site.chart i).symm y=x 鈭?y鈭圢.domain 鈭?N.stress=jt 鈭?N.metric=(fun _=>metric) 鈭?
      y鈭圕enteredGaussianMenu.sourceInterior site i 鈭?
      鈭?P : MaterialHaarRoom (law i) (support i) N y,EqOn N.forcing forcing P.window 鈭?
        (P.menu y P.atCenter).Signed 鈭?P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain 鉄∟,mat,hy,stress,met,inside,P,_,same,sign,source鉄?:=
    OriginalNormalMeanState.original_spatial_tables_at_radius (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact 鉄∟,mat,hy,stress,met,inside,P,same,sign,source鉄?

/-- Evaluate the purchased iteration at one of its own states. The chart
slot and reference budget are selected just once. Every material point has
a complete physical source on that same site, with its original angular
sampling radius, before the partition or Taylor order is supplied. -/
theorem OriginalNormalMeanIteration.reached_spatial_program
    (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : 鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geom.window i))
    (gpos : 鈭€ v:Sg,v鈮?鈫?<metric v v) (haar : 鈭€ i w k,(law i w k).IsAddHaarMeasure)
    (compact : 鈭€ i w k,IsCompact (support i w k)) (mass : 鈭€ i w k,0<law i w k (support i w k))
    (r : 鈩? (request : 鈩曗啋鈩? (room : 鈩? (posRoom : 0<room) (starts : 芦喂禄鈫扢odel鈫扡ocal) (L鈧€ 伪鈧€ : 鈩?
    (smoothF : ContMDiff IM 饾摌(鈩?Target) 鈭?Fout) (slopePos : 0<伪t) (slopeOne : 伪t鈮?)
    (iteration : OriginalNormalMeanIteration (hh:=hh) (seed:=seed) (place:=place) (doors:=doors)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
      jt base metric xy chart law support r request room posRoom starts L鈧€ 伪鈧€) :
    鈭?slot : M鈫扢,(鈭€ x,slot x鈭坮ooms.centers) 鈭?鈭€ centers : 芦喂禄鈫扢odel,
    鈭?small : (terminalWidth:鈩?鈮?,鈭?budget : 鈩曗啋鈩?
      (鈭€ k,0<budget k 鈭?budget k鈮equest k) 鈭?budget 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks budget room posRoom =
        installedQuarticAmplitude atlas blocks request room posRoom 鈭?
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room posRoom 鈭?
      鈭€ stage (state:State鈧?,
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:鈩?*伪t) stage state 鈫?
        state.amplitude鈮?installedQuarticAmplitude atlas blocks request room posRoom 鈫?
        state.amplitude鈮initeExitCap atlas blocks budget room posRoom stage 鈫?
        鈥杝tate.low atlas centers terminalWidth鈥栤墹room 鈫?
        鈭€ (fine:鈩? (hn:0鈮ine) (hf:2*fine鈮lockExponent stage/4096)
          (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
        let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
          smoothF 伪t slopePos slopeOne stage fine hn hf state phase wavelength
        (鈭€ _ : M,PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout 伪t L鈧€ 伪鈧€ room stage state) 鈭?
        Nonempty (鈭€ x : M,OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
          jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
  classical
  obtain 鉄╯lot,retained,each鉄?:= iteration
  refine 鉄╯lot,retained,?_鉄?
  intro centers
  obtain 鉄╯mall,budget,positive,zero,amplitude,reference,read鉄?:= each centers
  refine 鉄╯mall,budget,positive,zero,amplitude,reference,?_鉄?
  intro stage state standard admitted entry low fine hn hf phase wavelength site
  have localRooms (x : M) :
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout 伪t L鈧€ 伪鈧€ room stage state 鈭?
      Nonempty (OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
        jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
    let i := rooms.chart (slot x)
    obtain 鉄▂,atPoint,hx,test鉄?:= read x
    obtain 鉄╝nalytic,reached鉄?:= test stage state standard admitted entry low
    obtain 鉄∟,mat,hy,tensor,met,_,P,sample,demand,_,a,ha,sub,signed,source,鉄╓鉄┾煩 :=
      OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
        (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
        jt base metric xy chart law support preferred geom buys gpos haar compact mass r (slot x)
        centers (starts i (centers i)) small stage state x hx y atPoint smoothF slopePos slopeOne
        fine hn hf phase wavelength reached
    exact 鉄╝nalytic,鉄▄center:=y,normal:=N,material:=mat,inside:=hy,tensor_eq:=tensor,metric_eq:=met,
      packet:=P,sample_eq:=sample,forcing:=demand,radius:=a,positive:=ha,subset:=sub,signed:=signed,
      source:=source,haar:=fun j=>haar i (P.sheet j) (P.arity j),
      compact:=fun j=>compact i (P.sheet j) (P.arity j),ground:=W}鉄┾煩
  exact 鉄╢un x=>(localRooms x).1,鉄╢un x=>(localRooms x).2.some鉄┾煩

end ActualMixedSource







section PurchasedFlightSource
open scoped NNReal
open CriticalEmbedding.NewBatch09 _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Upgrade
  Convergence Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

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
local notation "prepared岫? i:arg y:arg start:arg => alignNativeWindow ({start with t:=蟿,eOld:=cap}:Local)
  y terminalWidth 伪t strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded岫? i:arg y:arg start:arg => workAt i (prepared岫?i y start) (fun _=>fund) (fun _=>pulseWidth)
local notation "roomBase岫? a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "frame岫? a:arg i:arg w:arg => measuredPolarFrame 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
  place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin 芦D禄.beforePulse => A * ratios k) pulseWidth (A * rp) doors a ((atlas.chart i).symm : Model 鈫?M) (w).point
local notation "state岫? => PhysicalIterationState (n:=n) (M:=M)
local notation "stamp岫? c:arg e:arg x:arg => ((extChartAt IM c) x,centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:鈩? x,
  nominalPulseRepresentative ((pulseWidth:鈩?鈦宦?innerData.pulsePhase x))
local notation "kernel岫? e:arg x:arg => materialAmbientKernel 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f:=f) radius鈧?B (materialRawDecode q)
  (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
    incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
      (referenceGraph u physicalHeight s)
      (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
        (referenceGraph u physicalHeight s) width (fun k : Fin 芦D禄.beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
      (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
      (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
        (referenceGraph u physicalHeight s) width (fun k : Fin 芦D禄.beforePulse => A * ratios k) pulseWidth (A * rp)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
          place.immersive place.door weak member鈧?(fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)


/-- The unnormalised Haar mass of one purchased angular anchor. -/
def OriginalTerminalTemplates.Anchors.anchorSheetMass {i:芦喂禄} (key:anchors.Label i true) : 鈩?:=
  let adr:=anchors.frozen key
  let sheet:=adr.haarSheet (registry:=book)
  let arity:=adr.haarArity (registry:=book)
  (laws i sheet arity).real (bodies i sheet arity)

/-- The bound is chosen before the active subset, its observations and all
band widths. It includes the inverse masses used in the unused factors of
the common product law. -/
def OriginalTerminalTemplates.Anchors.productMassBase : 鈩?:=
  1+鈭慽:芦喂禄,鈭憀:anchors.Label i true,max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)鈦宦?

def OriginalTerminalTemplates.Anchors.productMassFee : 鈩?:=
  anchors.productMassBase^(鈭慽:芦喂禄,Fintype.card (anchors.Label i true))

theorem OriginalTerminalTemplates.Anchors.productMassBase_spec :
    1鈮nchors.productMassBase 鈭?鈭€i,鈭€l:anchors.Label i true,
      anchors.anchorSheetMass l鈮nchors.productMassBase 鈭?(anchors.anchorSheetMass l)鈦宦光墹anchors.productMassBase := by
  classical
  let weight:=fun (i:芦喂禄) (l:anchors.Label i true)=>max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)鈦宦?
  have nn (i:芦喂禄) (l:anchors.Label i true) : 0鈮eight i l :=
    (ENNReal.toReal_nonneg : 0鈮nchors.anchorSheetMass l).trans (le_max_left _ _)
  have each (i:芦喂禄) : 0鈮も垜l,weight i l := Finset.sum_nonneg (fun l _=>nn i l)
  have total:0鈮も垜i:芦喂禄,鈭憀,weight i l:=Finset.sum_nonneg (fun i _=>each i)
  have cap:anchors.productMassBase=1+鈭慽:芦喂禄,鈭憀,weight i l:=rfl
  rw [cap]
  refine 鉄╞y linarith,?_鉄?
  intro i l
  have one:=Finset.single_le_sum (f:=weight i) (fun l _=>nn i l) (Finset.mem_univ l)
  have two:=Finset.single_le_sum (f:=fun i=>鈭憀,weight i l) (fun i _=>each i) (Finset.mem_univ i)
  have bd:weight i l鈮?+鈭慽:芦喂禄,鈭憀,weight i l:=by linarith
  exact 鉄?le_max_left _ _).trans bd,(le_max_right _ _).trans bd鉄?

theorem OriginalTerminalTemplates.Anchors.productMassFee_one : 1鈮nchors.productMassFee :=
  one_le_pow鈧€ anchors.productMassBase_spec.1

/-- Both the law used by the physical offset integral and the scalar
multiplying the selected intensity are controlled by the same finite book. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
    {i:芦喂禄} {x:M} (hx:x鈭?extChartAt IM (chart i)).source)
    (stamp:HeldChartMark Model (n/20)) (ker:Set (Old x))
    (frame:(u:M)鈫扖riticalEmbedding.E ((2*n-1)-n)鈮冣倵岬鈩漖Nrm u)
    {F:M鈫扵arget} {e:OpenPartialHomeomorph M Model} {蟽:鈩潁 {y:Model}
    {N:NormalMeanChart Vg qFrame F e 蟽} {packet:MaterialHaarRoom (laws i) (bodies i) N y}
    {angularScale:鈩潁 (menu:anchors.HaarMenu hx stamp ker frame packet angularScale)
    (haar:鈭€j,(laws i (packet.sheet j) (packet.arity j)).IsAddHaarMeasure)
    (compact:鈭€j,IsCompact (bodies i (packet.sheet j) (packet.arity j))) :
    (compactMaterialHaar packet.commonBody packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
      鈭€j,(packet.density j:鈩?鈮nchors.productMassFee := by
  classical
  let mass:=fun j:Fin packet.count=>(laws i (packet.sheet j) (packet.arity j)).real
    (bodies i (packet.sheet j) (packet.arity j))
  have equal (j:Fin packet.count) : mass j=anchors.anchorSheetMass (menu.index j).val:=by
    dsimp only [mass,OriginalTerminalTemplates.Anchors.anchorSheetMass]
    rw [menu.sheet_eq j,menu.arity_eq j]
  let base:=anchors.productMassBase
  have cap:=anchors.productMassBase_spec
  have bf (s:Finset (Fin packet.count)) (f:Fin packet.count鈫掆劃) (pos:鈭€j,0鈮 j) (bd:鈭€j,f j鈮ase) :
      鈭廽鈭坰,f j鈮nchors.productMassFee:=by
    calc
      _ 鈮?鈭廮j鈭坰,base := Finset.prod_le_prod (fun j _=>pos j) (fun j _=>bd j)
      _ = base^s.card := by simp
      _ 鈮?_ := pow_le_pow_right鈧€ cap.1 ((Finset.card_le_univ s).trans (by
        simpa only [Fintype.card_fin] using menu.count_uniform anchors hx stamp ker frame))
  obtain 鉄╳hole,scales鉄?=packet.product_masses haar compact
  refine 鉄╳hole.le.trans (bf Finset.univ mass (fun _=>ENNReal.toReal_nonneg) (fun j=>?_)),?_鉄?
  路 exact (equal j).le.trans (cap.2 i (menu.index j).val).1
  路 intro j
    apply (scales j).le.trans (bf (Finset.univ.erase j) (fun k=>(mass k)鈦宦?
      (fun _=>inv_nonneg.mpr ENNReal.toReal_nonneg) (fun k=>?_))
    rw [equal k]
    exact (cap.2 i (menu.index k).val).2

include hh rawSmooth in
/-- Buy one source program at the coarser flight radius. Its original
chart, full Haar menu, low-order kernel and spatial estimates serve
both physical wavelengths. The amplitude ceiling and the raw jet fee
are fixed before the incoming state or any material label is given. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_flight_program (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (hs : 1鈮trength) (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x)) (rad : 鈩?
    (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot : OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B imm q)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h)) (hsf : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hds : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h)) (hw : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(weight h))
    (L 伪鈧€:鈩? (h伪:0<伪鈧€) (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (positive:鈭€ Q:Vg,Q鈮?鈫?<met Q Q)
    (isHaar:鈭€ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:鈭€ i l k,IsCompact (bodies i l k)) (mass:鈭€ i l k,0<laws i l k (bodies i l k))
    (physical 纬 M鈧€ K鈧€ K鈧?price 蟻鈧?鈩? (h纬:0<纬) (hM:0鈮鈧€) (hK:0鈮鈧? (hp:0鈮rice)
    (floor:book.WholeHaarFloor 未鈧?strength 3 physical) (value:book.WholeHaarPrice 未鈧?3 0 M鈧€)
    (one:book.WholeHaarPrice 未鈧?3 1 price) (coordinate:anchors.CoordinateMargin physical 纬)
    (zeroJet:鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
      (originalCutoffBody atlas chart i) qFrame met 0 未鈧?K鈧€)
    (firstJet:鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
      (originalCutoffBody atlas chart i) qFrame met 1 蟻鈧?K鈧?
    (allOrders:鈭€ J:鈩?鈭?fee>0,book.WholeHaarPrice 未鈧?3 J fee)
    (rate gaussianValue:鈩? (gaussian:book.GaussianBounds 未鈧?3 rate gaussianValue)
    (gaussianPrices:鈭€ J:鈩?鈭僨ee>0,book.GaussianJets 未鈧?3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (slopePos:0<伪t) (slopeOne:伪t鈮?) (keepFloor:Bool:=false) :
    鈭?scalar>0,鈭?angularCap>0,鈭?osc>0,(鈥杕et.symm.toContinuousLinearMap鈥?K鈧?*(price+M鈧€)*osc<纬/2 鈭?
    鈭?Kfast>0,鈭€ (stage m鈧?鈩? (par:PhysicalFeedbackParameters n stage) (K 未read tol 畏 b:鈩?, 0<畏 鈫?畏鈮sc 鈫?0<b 鈫?畏+tol鈮の磖ead 鈫?未read鈮の粹倎/2 鈫?未read鈮は佲倎 鈫?
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m鈧?returns (0:Fin 2).castSucc+3
      (鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) 未read K) 鈫?
      鈭?pJ>0,book.WholeHaarPrice 未鈧?3 J pJ 鈭?鈭?jointFee>0,book.GaussianJets 未鈧?3 J jointFee 鈭?
      let H:=max 1 (tol+Kfast+畏)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:鈩?*pJ*(1+((J:鈩?+1)*host)^J
      let readerFee:=鈥杕et.symm.toContinuousLinearMap鈥?((J.factorial:鈩?*K*(1+((J:鈩?+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1鈮low 鈭?鈭?unit:鈩濃墺0,
      鈭?entry>0,鈭€ (a:M),a鈭坮ooms.centers 鈫?鈭€ (centers:芦喂禄鈫扢odel) (start:Local)
        (small:(terminalWidth:鈩?鈮?) (state:state岫? (low:鈩?,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:鈩?*伪t) stage state 鈫?
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout 伪t L 伪鈧€ low stage (quarticFeedbackOrder m鈧?returns) state 鈫?
      (blocks.block stage).蔚=blockExponent stage/2048 鈫?
      state.amplitude鈮ntry 鈫?
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let 尾 := state.width*state.amplitude^(blocks.block stage).蔚
      let 蟽 := (terminalWidth:鈩?*伪t
      let Fn := installedPosition Fout state.position 蟽
      let Din := originalTransferDemand g Fn 蟽 state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade 尾 native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 蟽
      let w鈧€ := funded岫?i (centers i) start
      let V := w鈧€.point 鈦宦? roomBase岫?a
      let w := workingShapeWindow w鈧€ V V
      let frame := frame岫?a i w
      let f鈧€ := nativePosition (Fout 鈭?((atlas.chart i).symm : Model 鈫?M)) (centers i) terminalWidth
      let f鈧?:= nativePosition (Fbar 鈭?((atlas.chart i).symm : Model 鈫?M)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength鈧?:= terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f鈧€ f鈧?base
      let actual := fun z => (moved z).comp (strength鈧?z)
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) j鈧€ blocks a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a (centers i) start 鈫?
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a (centers i) start 鈫?
      鈭€ y:Model,y鈭圴 鈫?鈭€ xm:M,鈭€ hx:xm鈭?extChartAt IM (chart i)).source,
      centers i+(terminalWidth:鈩? 鈥?y鈭?extChartAt IM (chart i)).target 鈫?
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:鈩? 鈥?y)=xm 鈫?
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j鈧€ basis鈧€ met eb chart laws bodies r i xm hx (field y) (fderiv 鈩?field y) 鈫?
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j鈧€ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j鈧€ basis鈧€ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol 鈫?
      鈭€ (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout 伪t slopePos slopeOne stage par.尾 par.beta_pos.le par.fine_width state phase wavelength
      let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.尾-par.畏)
      let source:=integerFeedbackStressRead j鈧€ 鈭?chartTensorField e pair.2.val
      鈭?R:OriginalSpatialSiteRoom (h:=qFrame) site i j鈧€ met (laws i) (bodies i) r xm,
        R.center=y 鈭?R.radius=t/4 鈭?R.packet.window=Metric.ball y t 鈭?
        R.normal.row y=field y 鈭?fderiv 鈩?R.normal.row y=fderiv 鈩?field y 鈭?
        Metric.closedBall R.center (2*R.radius)鈯咰enteredGaussianMenu.sourceInterior site i 鈭?
        (鈭€ (x:鈩?, (x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
          8*state.amplitude^(x/2-par.尾)鈮.radius) 鈭?
        鈭?menu:anchors.HaarMenu hx (stamp岫?(chart i) terminalWidth xm)
          (kernel岫?terminalWidth xm : Set (Old xm)) (seeds.basis a) R.packet,
          Nonempty (menu.WindowReceipt anchors hx _ _ _ source) 鈭?
          鈭?W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
            (max M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?K鈧€) 1)+1) (纬/2),
          W.domain=R.packet.window 鈭?(鈭€ (bslow:{t:鈩?// 0<t}), (bslow:鈩?鈮?*t 鈫?鈭€ Z鈯哤.domain,
            WeightedJetBound J bslow Z (R.packet.templateRaw (menu.slots anchors hx _ _ _)) slow) 鈭?
          R.packet.PolynomialGaussianBounds r rate gaussianValue 鈭?
          (鈭€ (bslow:{u:鈩?/0<u}),(bslow:鈩?鈮?*t 鈫?(bslow:鈩?鈮? 鈫?鈭€ Z鈯哤.domain,
            R.packet.JointCoefficientPrice J bslow Z ((J.factorial:鈩?*jointFee*
              (1+((J:鈩?+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) 鈭?
          ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€l,(R.packet.density l:鈩?鈮nchors.productMassFee) 鈭?
          R.active鈯唖ite.obs i 鈭?((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) 鈫?
            R.packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
              鉄≧eal.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)鉄?
              scalar (unit:鈩? (keepFloor:=keepFloor)) 鈭?R.ground.cut=physicalGroundCutoff n := by
  obtain 鉄╯calar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,chooseRaw鉄?=anchors.first_gaussian_material_and_coefficient_prices (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (蟿:=蟿)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs range蠂 marked imm rad geom rot
    hd hsf hds hw L 伪鈧€ h伪 smoothFout positive isHaar compact mass physical 纬 M鈧€ K鈧€ K鈧?price 蟻鈧?
    h纬 hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
  refine 鉄╯calar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,?_鉄?
  intro stage m鈧?par K 未read tol 畏 b h畏 畏le hb enough hhalf hread returns J bought
  obtain 鉄╬J,hpJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,use鉄?=
    chooseRaw stage m鈧?K 未read tol 畏 b h畏 畏le hb enough hhalf hread bought
  have thresh:=fixedSourceThreshold_spec (by norm_num:0鈮?32:鈩?) par.eta_pos hb
  refine 鉄╬J,hpJ,all,jointFee,jfp,gJets,?_鉄?
  intro H host columnFee readerFee slow
  refine 鉄╫neSlow,unit,min entry (fixedSourceThreshold 32 par.畏 b),lt_min he thresh.1,?_鉄?
  intro a ha centers start small state low standard highOrder exp paid i native e 尾 蟽 Fn Din pair Fbar
    w鈧€ V w frame f鈧€ f鈧?base strength鈧?moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast 芦near禄 phase wavelength site t source
  have budget:=le_min_iff.mp paid
  let coarse:=blockExponent stage
  obtain 鉄╤t,N,aff,stress,metN,val,der,P,window,original,graph,menu,receipt,W,observed,same,sign,rawJet,damping,joint,pricePlan鉄?=
    use a ha centers start small state low standard highOrder exp budget.1 columns normals y hy
      xm hx atChart atPoint nodes 芦near禄 par coarse par.畏 (Or.inl rfl) par.eta_pos.le (by linarith only [par.eta_pos])
  have size:(1+b)*Real.sqrt (state.amplitude^(coarse-2*par.尾-2*par.畏))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  rw [size] at ht window observed rawJet joint
  have chartBack:(site.chart i).symm y=xm:=by
    change (atlas.chart i).symm (centers i+(terminalWidth:鈩? 鈥?y)=xm
    exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:鈩? 鈥?y)) (charts i)).trans atPoint
  have sourceBall:Metric.closedBall y (t/2)鈯咰enteredGaussianMenu.sourceInterior site i:=
    observed_flight_ball_source site chart charts buy i ht observed
  let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
    menu.radius original (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window sourceBall
    (fun z hz=>sign z (by rwa [same]))
  have cash:state.amplitude^par.畏*32鈮:=by
    simpa only [one_mul,pow_one] using
      thresh.2.2 state.amplitude 1 state.positive budget.2 one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have prices (x:鈩? (band:x=coarse 鈭?x=coarse+2*par.尾):8*state.amplitude^(x/2-par.尾)鈮/4:=by
    have cmp:coarse鈮:=by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]
    have smaller:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show coarse/2-par.尾鈮/2-par.尾 by linarith)
    have prod:state.amplitude^(coarse/2-par.尾-par.畏)*state.amplitude^par.畏=state.amplitude^(coarse/2-par.尾):=by
      rw [鈫怰eal.rpow_add state.positive]
      congr 1
      ring
    have scaled:=mul_le_mul_of_nonneg_left cash
      (Real.rpow_nonneg state.positive.le (coarse/2-par.尾-par.畏))
    rw [鈫恗ul_assoc,prod] at scaled
    change 8*state.amplitude^(x/2-par.尾)鈮?1+b)*state.amplitude^(coarse/2-par.尾-par.畏)/4
    nlinarith only [scaled,smaller,Real.rpow_nonneg state.positive.le (coarse/2-par.尾-par.畏)]
  have collar:Metric.closedBall y (2*(t/4))鈯咰enteredGaussianMenu.sourceInterior site i:=by
    rwa [show 2*(t/4)=t/2 by ring]
  have activeObs:room.active鈯唖ite.obs i:=by
    intro z hz
    have inside:z鈭圡etric.closedBall y (2*t):=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4鈮?*t))) hz
    exact (observed inside).1
  have earlyAt : P.PolynomialGaussianBounds r rate gaussianValue :=
    (congrArg (fun radius=>P.PolynomialGaussianBounds radius rate gaussianValue) menu.radius).mp damping
  exact 鉄╮oom,rfl,rfl,window,val,der,collar,prices,menu,receipt,W,same,rawJet,earlyAt,joint,
    menu.product_mass_bounds anchors hx _ _ _ room.haar room.compact,activeObs,
    pricePlan geometry slopePos slopeOne par.尾 par.beta_pos.le par.fine_width phase wavelength,rfl鉄?

include hh rawSmooth in
/-- On the reached measured run, choose all original rooms once and form
one finite square partition. Every angular label of both frequency bands
uses that partition, and every retained template keeps its spatial fee. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_partition (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (hs : 1鈮trength) (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x)) (rad : 鈩?
    (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot : OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B imm q)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h)) (hsf : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hds : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h)) (hw : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(weight h))
    (L 伪鈧€:鈩? (h伪:0<伪鈧€) (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (positive:鈭€ Q:Vg,Q鈮?鈫?<met Q Q)
    (isHaar:鈭€ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:鈭€ i l k,IsCompact (bodies i l k)) (mass:鈭€ i l k,0<laws i l k (bodies i l k))
    (physical 纬 M鈧€ K鈧€ K鈧?price 蟻鈧?鈩? (h纬:0<纬) (hM:0鈮鈧€) (hK:0鈮鈧? (hp:0鈮rice)
    (floor:book.WholeHaarFloor 未鈧?strength 3 physical) (value:book.WholeHaarPrice 未鈧?3 0 M鈧€)
    (one:book.WholeHaarPrice 未鈧?3 1 price) (coordinate:anchors.CoordinateMargin physical 纬)
    (zeroJet:鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
      (originalCutoffBody atlas chart i) qFrame met 0 未鈧?K鈧€)
    (firstJet:鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
      (originalCutoffBody atlas chart i) qFrame met 1 蟻鈧?K鈧?
    (allOrders:鈭€ J:鈩?鈭?fee>0,book.WholeHaarPrice 未鈧?3 J fee)
    (rate gaussianValue:鈩? (gaussian:book.GaussianBounds 未鈧?3 rate gaussianValue)
    (gaussianPrices:鈭€ J:鈩?鈭僨ee>0,book.GaussianJets 未鈧?3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (slopePos:0<伪t) (slopeOne:伪t鈮?) (keepFloor:Bool:=false) :
    鈭?scalar>0,鈭?angularCap>0,鈭?osc>0,(鈥杕et.symm.toContinuousLinearMap鈥?K鈧?*(price+M鈧€)*osc<纬/2 鈭?
    鈭?Kfast>0,鈭€ (stage m鈧?鈩? (par:PhysicalFeedbackParameters n stage) (K 未read tol 畏 b:鈩?, 0<畏 鈫?畏鈮sc 鈫?0<b 鈫?畏+tol鈮の磖ead 鈫?未read鈮の粹倎/2 鈫?未read鈮は佲倎 鈫?
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m鈧?returns (0:Fin 2).castSucc+3
      (鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) 未read K) 鈫?
      鈭?pJ>0,book.WholeHaarPrice 未鈧?3 J pJ 鈭?鈭?jointFee>0,book.GaussianJets 未鈧?3 J jointFee 鈭?
      let H:=max 1 (tol+Kfast+畏)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:鈩?*pJ*(1+((J:鈩?+1)*host)^J
      let readerFee:=鈥杕et.symm.toContinuousLinearMap鈥?((J.factorial:鈩?*K*(1+((J:鈩?+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1鈮low 鈭?鈭?unit:鈩濃墺0,
      鈭?entry>0,鈭€ (starts:芦喂禄鈫扢odel鈫扡ocal) (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard),
      (鈭€ a鈭坮ooms.centers,鈭€ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a center (starts i center) 鈭?
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a center (starts i center)) 鈫?
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j鈧€ basis鈧€ met eb chart laws bodies r request guard hg starts L 伪鈧€ tol true 鈫?
      鈭?slot:M鈫扢,(鈭€ xm,slot xm鈭坮ooms.centers) 鈭?鈭€ centers:芦喂禄鈫扢odel,
      鈭?small:(terminalWidth:鈩?鈮?,鈭?caps:鈩曗啋鈩?
      (鈭€k,0<caps k 鈭?caps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg 鈭?
      鈭€ (state:state岫?,
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:鈩?*伪t) stage state 鈫?
        state.amplitude鈮?installedQuarticAmplitude atlas blocks request guard hg 鈫?
        state.amplitude鈮initeExitCap atlas blocks caps guard hg stage 鈫?
        鈥杝tate.low atlas centers terminalWidth鈥栤墹guard 鈫?
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout 伪t L 伪鈧€ guard stage
          (quarticFeedbackOrder m鈧?returns) state 鈫?
        (blocks.block stage).蔚=blockExponent stage/2048 鈫?state.amplitude鈮ntry 鈫?
        鈭€ (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout 伪t slopePos slopeOne stage par.尾 par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.尾-par.畏)
        let own:=fun xm:M=>rooms.chart (slot xm)
        鈭?centersOn:M鈫扢odel,鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) r xm,
        鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun xm=>(R xm).radius/2) 鈭?
          E鈧€.PhysicalBumps R (t/128) 鈭?
          (鈭€J鈧€ o,鈭僷ositive:0<t/128,鈭€i:鈫鈧€.labels,
            WeightedJetBound J鈧€ (鉄╰/128,positive鉄?{s:鈩?/0<s}) (site.obs o)
              ((E鈧€.amplitude R i) 鈭?((site.chart o).symm:Model鈫扢))
              (materialNativeAmplitudePrice atlas geometry J鈧€)) 鈭?
          (鈭€ (H鈧?ReachedGaussianTarget R E鈧€) (order k:鈩? (scalar鈧€:鈩? (i:鈫鈧€.labels)
              (v:{s:鈩?/0<s}),(v:鈩?鈮?*t 鈫?鈭€Z鈯?E鈧€.equation R i).domain,鈭€ targetFee:鈩?
              WeightedJetBound J v Z (H鈧?chartRead i) targetFee 鈫?鈭€l:Fin (R i.val).packet.count,
              WeightedJetBound J v Z (H鈧?densityRead R E鈧€ order k scalar鈧€ i l)
                (2^J*((J.factorial:鈩?*materialSheetPrice (StrongDual 鈩?Vg) n
                   (鈭慾:芦喂禄,Fintype.card (anchors.Label j true))
                   (max M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?K鈧€) 1)+1)
                   (纬/2) (half_pos h纬) J*slow^J)*max 鈥杋f k=0 then scalar鈧€ else 0鈥?targetFee)) 鈭?
          (鈭€ xm,(R xm).center=centersOn xm 鈭?(R xm).radius=t/4 鈭?(R xm).packet.window=Metric.ball (centersOn xm) t 鈭?
              (R xm).ground.cut=physicalGroundCutoff n) 鈭?
          (鈭€(order:鈩? (x:鈩?,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
            Real.sqrt (state.amplitude^x)鈮? 鈭?鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
          (((blocks.block stage).grade=Checks.outputGrade (blockExponent stage)) 鈫?
            鈭€ (order:鈩? (i:鈫鈧€.labels),let N:=E鈧€.equation R i;let A:=E鈧€.cover R i;let G:=E鈧€.gaussian R order i
              let v:{s:鈩?/0<s}:=鉄≧eal.sqrt (state.amplitude^blockExponent stage),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)鉄?
              ForcingJet J v N.domain (N.domain鈭﹕ite.obs (own i.val))
                (N.materialMeanDifference A (E鈧€.table R order i) site.demand scalar 0) (unit:鈩? 鈭?
              鈭€ (a:Fin (R i.val).packet.count) (z:N.domain),
                0<(E鈧€.sharedTargets R order scalar 0).intensities R E鈧€ 0 scalar i z
                  (G.labels z a).1 (G.labels z a).2) 鈭?
          鈭€xm:M,let a:=slot xm;let i:=own xm;let y:=centersOn xm
            let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names)
              (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j鈧€ i a (centers i) y
            let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
              (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j鈧€ basis鈧€ (chart i) a (centers i) y
            鈭?hx:xm鈭?extChartAt IM (chart i)).source,
              鈭?menu:anchors.HaarMenu hx (stamp岫?(chart i) terminalWidth xm)
                (kernel岫?terminalWidth xm:Set (Old xm)) (seeds.basis a) (R xm).packet,
                Nonempty (menu.WindowReceipt anchors hx _ _ _
                  (integerFeedbackStressRead j鈧€ 鈭?chartTensorField (site.chart i) site.demand.val)) 鈭?
                鈭?W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                  (max M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?K鈧€) 1)+1) (纬/2),
                W.domain=(R xm).packet.window 鈭?(鈭€ bslow:{u:鈩?/0<u},(bslow:鈩?鈮?*t 鈫?
                  鈭€ Z鈯哤.domain,WeightedJetBound J bslow Z
                    ((R xm).packet.templateRaw (menu.slots anchors hx _ _ _)) slow) 鈭?
                (R xm).packet.PolynomialGaussianBounds r rate gaussianValue 鈭?
                (鈭€ (bslow:{u:鈩?/0<u}),(bslow:鈩?鈮?*t 鈫?(bslow:鈩?鈮? 鈫?鈭€ Z鈯哤.domain,
                  (R xm).packet.JointCoefficientPrice J bslow Z ((J.factorial:鈩?*jointFee*
                    (1+((J:鈩?+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) 鈭?
                ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
                  鈭€l,((R xm).packet.density l:鈩?鈮nchors.productMassFee) 鈭?
                (R xm).active鈯唖ite.obs i 鈭?((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) 鈫?
                  (R xm).packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
                    鉄≧eal.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)鉄?
                    scalar (unit:鈩? (keepFloor:=keepFloor)) := by
  classical
  obtain 鉄╯calar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,chooseFirst鉄?=anchors.first_spatial_flight_program (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (蟿:=蟿)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs range蠂 marked imm rad geom rot
    hd hsf hds hw L 伪鈧€ h伪 smoothFout positive isHaar compact mass physical 纬 M鈧€ K鈧€ K鈧?price 蟻鈧?
    h纬 hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices geometry buy slopePos slopeOne
  refine 鉄╯calar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_鉄?
  intro stage m鈧?par K 未read tol 畏 b h畏 畏le hb enough hhalf hread returns J bought
  obtain 鉄╬J,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each鉄?=
    chooseFirst stage m鈧?par K 未read tol 畏 b h畏 畏le hb enough hhalf hread bought
  refine 鉄╬J,posJ,all,jointFee,jfp,gJets,?_鉄?
  intro H host columnFee readerFee slow
  let exponent:=blockExponent stage/2-par.尾-par.畏
  have exponentPos:0<exponent:=by
    have coarse:=gaussian_flight_exponent par (x:=blockExponent stage) (loss:=par.畏) (Or.inl rfl)
      (by linarith only [par.eta_pos] : par.畏鈮?*par.畏)
    dsimp [exponent]
    linarith only [coarse,blockExponent_pos stage]
  have guardFee:=fixedSourceThreshold_spec (by positivity : 0鈮?+b) exponentPos (by norm_num:0<(128:鈩?)
  refine 鉄╫neSlow,unit,min entry (fixedSourceThreshold (1+b) exponent 128),lt_min he guardFee.1,?_鉄?
  intro starts request guard hg initials signed
  obtain 鉄╯lot,hslot,states鉄?=signed
  refine 鉄╯lot,fun xm=>(hslot xm).1,?_鉄?
  intro centers
  obtain 鉄╯mall,caps,capsPos,capsZero,firstBudget,reference,points鉄?=states centers
  refine 鉄╯mall,caps,capsPos,capsZero,firstBudget,reference,?_鉄?
  intro state standard amplitude withinBudget low highOrder exp paid phase wavelength site t own
  have under:state.amplitude鈮ntry:=paid.trans (min_le_left _ _)
  have tpos:0<t:=mul_pos (by positivity) (Real.rpow_pos_of_pos state.positive _)
  have t_le:t鈮?28:=by
    have limit:=guardFee.2.2 state.amplitude 1 state.positive (paid.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl (1+b) (by positivity) le_rfl
    change (1+b)*state.amplitude^exponent鈮?28
    simpa only [pow_one,one_mul,mul_one,mul_comm] using limit
  choose y coord hx reached using points
  let get (xm:M) :=
    let a:=slot xm
    let i:=own xm
    have member:a鈭坮ooms.centers:=(hslot xm).1
    have target:centers i+(terminalWidth:鈩? 鈥?y xm鈭?extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:鈩? 鈥?y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:鈩? 鈥?y xm鈭坮oomBase岫?a:=by
      rw [coord xm]
      exact (hslot xm).2
    have info:=reached xm stage state standard amplitude withinBudget low
    have cols:=initials a member (centers i)
    each a member centers (starts i (centers i)) small state guard standard highOrder exp under
      cols.2 cols.1 (y xm) inner xm (hx xm) target back info.2.1.2 info.2.2 phase wavelength
  let R:=fun xm:M=>(get xm).choose
  have report (xm:M):=(get xm).choose_spec
  obtain 鉄‥鈧€,kept,bumps鉄?=exists_reached_gaussian_partition_on_flight R (t/128)
    (by positivity) (by linarith only [t_le]) (fun x=>by rw [(report x).2.1]; ring)
  refine 鉄▂,R,E鈧€,kept,bumps,?_,?_,?_,?_,?_,?_鉄?
  路 intro J鈧€ o
    exact E鈧€.physical_amplitude_observer R (t/128) bumps small J鈧€ o (site.obs o)
      (observed_inside_physical_source site chart charts buy o)
  路 intro H鈧?order k scalar鈧€ i v fits Z inRoom targetFee target
    obtain 鉄╛,_,_,_,_,_,_,menu,_,W,equals,rawPrice,_,_,_,_,_,_鉄?=report i.val
    let slots:=menu.slots anchors (hx i.val) _ _ _
    have legal:(E鈧€.equation R i).domain鈯哤.domain:=by rw [equals]; exact (R i.val).subset
    have count: Fintype.card menu.active鈮も垜j:芦喂禄,Fintype.card (anchors.Label j true):=by
      have eqn:Fintype.card (Fin (Fintype.card 鈫enu.active))=Fintype.card (Fin (R i.val).packet.count):=
        Fintype.card_congr slots
      simp only [Fintype.card_fin] at eqn
      exact eqn.le.trans (menu.count_uniform anchors (hx i.val) _ _ _)
    exact H鈧?densityRead_paid R E鈧€ order k scalar鈧€ i slots _ count _ (纬/2) (half_pos h纬) J v Z
      inRoom slow targetFee oneSlow (fun z hz=>W.cost z (legal hz))
      (fun z hz a u hu=>W.margin z (legal hz) a u hu) (rawPrice v fits Z (inRoom.trans legal)) target
  路 intro xm
    obtain 鉄╟enter,rad,win,_,_,_,_,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut鉄?=report xm
    exact 鉄╟enter,rad,win,cut鉄?
  路 intro order x band
    have lower:0<x:=by rcases band with h|h <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]
    have done:Real.sqrt (state.amplitude^x)鈮?:=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    refine 鉄╠one,?_鉄?
    intro i a
    have full:鈭€j:鈫鈧€.labels,Metric.closedBall (R j.val).center (2*(R j.val).radius)鈯?
        CenteredGaussianMenu.sourceInterior site (own j.val):=fun j=>(report j.val).2.2.2.2.2.1
    obtain 鉄╟apEq,cut,_鉄?=E鈧€.band_geometry_on_original_balls R order kept full i a
    have price:=((report i.val).2.2.2.2.2.2.1) x band
    have dLe:Real.sqrt (state.amplitude^x)鈮tate.amplitude^(x/2-par.尾):=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      apply Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      linarith only [par.beta_pos]
    have capOk:state.amplitude^(x/2-par.尾)鈮?(E鈧€.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg state.positive.le (x/2-par.尾))
    refine 鉄╠one,dLe.trans capOk,capOk,?_鉄?
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  路 intro grade order i N A G v
    obtain 鉄╟enter,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut鉄?=report i.val
    let part:=materialChartPart (site.chart (own i.val)) (E鈧€.part i)
    have strictPrice:(R i.val).packet.PhysicalMeanPrice (menu.slots anchors (hx i.val) _ _ _) site (own i.val) J v scalar (unit:鈩?:=by
      have bought:=pricePlan grade
      cases keepFloor with
      | false => exact bought
      | true =>
        intro h N' eqN subset labels _ _ _ _ _ obs A' G' pol' matched
        obtain 鉄╢,c,fee'鉄?=bought h N' eqN subset labels obs A' G' pol' matched
        exact 鉄╢,fun z hz a hs=>zero_lt_one.trans_le (c z hz a hs),fee'鉄?
    have actual:=(R i.val).divided_material_price part (E鈧€.charts i).1 (E鈧€.charts i).2.1
      (E鈧€.charts i).2.2.1 (menu.slots anchors (hx i.val) _ _ _) order J v scalar (unit:鈩? strictPrice
    refine 鉄╝ctual.1,?_鉄?
    intro a z
    change 0<(A z).selected 0 scalar (N.readGlobalMeanTensor (E鈧€.sharedTargets R order scalar 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E鈧€.sharedTargets_zero R order scalar]
    exact actual.2.1 z (obs z.property) a rfl
  路 intro xm a i yy old fast
    obtain 鉄╟enter,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut鉄?=report xm
    exact 鉄╤x xm,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan鉄?

include hh rawSmooth in
/-- Buy one stage price and a positive entry amplitude before any
realized state. The resulting atlas, physical tensor targets, and
positive intensity polynomials use the same Haar menus for both bands. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_positive_stages (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (hs : 1鈮trength) (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x)) (rad : 鈩?
    (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot : OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B imm q)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h)) (hsf : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hds : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h)) (hw : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(weight h))
    (L 伪鈧€:鈩? (h伪:0<伪鈧€) (smoothFout:ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (positive:鈭€ Q:Vg,Q鈮?鈫?<met Q Q)
    (isHaar:鈭€ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:鈭€ i l k,IsCompact (bodies i l k)) (mass:鈭€ i l k,0<laws i l k (bodies i l k))
    (physical 纬 M鈧€ K鈧€ K鈧?price 蟻鈧?鈩? (h纬:0<纬) (hM:0鈮鈧€) (hK:0鈮鈧? (hp:0鈮rice)
    (floor:book.WholeHaarFloor 未鈧?strength 3 physical) (value:book.WholeHaarPrice 未鈧?3 0 M鈧€)
    (one:book.WholeHaarPrice 未鈧?3 1 price) (coordinate:anchors.CoordinateMargin physical 纬)
    (zeroJet:鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
      (originalCutoffBody atlas chart i) qFrame met 0 未鈧?K鈧€)
    (firstJet:鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
      (originalCutoffBody atlas chart i) qFrame met 1 蟻鈧?K鈧?
    (allOrders:鈭€ J:鈩?鈭?fee>0,book.WholeHaarPrice 未鈧?3 J fee)
    (rate gaussianValue:鈩? (gaussian:book.GaussianBounds 未鈧?3 rate gaussianValue)
    (gaussianPrices:鈭€ J:鈩?鈭僨ee>0,book.GaussianJets 未鈧?3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:鈭€ i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (slopePos:0<伪t) (slopeOne:伪t鈮?) (ratePos:0<rate) :
    鈭?scalar>0,鈭?angularCap>0,鈭?osc>0,(鈥杕et.symm.toContinuousLinearMap鈥?K鈧?*(price+M鈧€)*osc<纬/2 鈭?
    鈭?Kfast>0,鈭€ (stage m鈧?鈩? (par:PhysicalFeedbackParameters n stage) (K 未read tol 畏 b:鈩?, 0<畏 鈫?畏鈮sc 鈫?0<b 鈫?畏+tol鈮の磖ead 鈫?未read鈮の粹倎/2 鈫?未read鈮は佲倎 鈫?
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m鈧?returns (0:Fin 2).castSucc+3
      (鈭€ i,NominalMeanReaderJetsAt basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j鈧€ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) 未read K) 鈫?
      鈭?pJ>0,book.WholeHaarPrice 未鈧?3 J pJ 鈭?鈭?jointFee>0,book.GaussianJets 未鈧?3 J jointFee 鈭?
      let H:=max 1 (tol+Kfast+畏)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:鈩?*pJ*(1+((J:鈩?+1)*host)^J
      let readerFee:=鈥杕et.symm.toContinuousLinearMap鈥?((J.factorial:鈩?*K*(1+((J:鈩?+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      let count:=鈭慾:芦喂禄,Fintype.card (anchors.Label j true)
      let bound:=max M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?K鈧€) 1)+1
      let joint:=(J.factorial:鈩?*jointFee*(1+((J:鈩?+1)*
        max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J
      鈭?tensorPrice鈮?,
      let fee:=physicalSolvedSourcePrices atlas geometry j鈧€ J count
        (鈥杋ntegerFeedbackStressRead j鈧€鈥?tensorPrice) anchors.productMassFee joint rate gaussianValue
        bound (纬/2) slow scalar ratePos (half_pos h纬)
      鈭?entry>0,鈭€ (starts:芦喂禄鈫扢odel鈫扡ocal) (request:鈩曗啋鈩? (guard:鈩? (hg:0<guard),
      (鈭€ a鈭坮ooms.centers,鈭€ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a center (starts i center) 鈭?
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a center (starts i center)) 鈫?
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j鈧€ basis鈧€ met eb chart laws bodies r request guard hg starts L 伪鈧€ tol true 鈫?
      鈭?slot:M鈫扢,(鈭€ xm,slot xm鈭坮ooms.centers) 鈭?鈭€ centers:芦喂禄鈫扢odel,
      鈭?small:(terminalWidth:鈩?鈮?,鈭?caps:鈩曗啋鈩?
      (鈭€k,0<caps k 鈭?caps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg 鈭?
      鈭€ (state:state岫?,
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:鈩?*伪t) stage state 鈫?
        state.amplitude鈮?installedQuarticAmplitude atlas blocks request guard hg 鈫?
        state.amplitude鈮initeExitCap atlas blocks caps guard hg stage 鈫?
        鈥杝tate.low atlas centers terminalWidth鈥栤墹guard 鈫?
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout 伪t L 伪鈧€ guard stage
          (quarticFeedbackOrder m鈧?returns) state 鈫?
        (blocks.block stage).蔚=blockExponent stage/2048 鈫?state.amplitude鈮ntry 鈫?
        鈭€ (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wavelength:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout 伪t slopePos slopeOne stage par.尾 par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.尾-par.畏)
        let own:=fun xm:M=>rooms.chart (slot xm)
        鈭?centersOn:M鈫扢odel,鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met
          (laws (own xm)) (bodies (own xm)) r xm,
        鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun xm=>(R xm).radius/2) 鈭?
          E鈧€.PhysicalBumps R (t/128) 鈭?(鈭€xm,(R xm).center=centersOn xm 鈭?(R xm).radius=t/4) 鈭?
          (鈭€order x,(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
            鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
          鈭?wpos:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,wpos鉄?
          鈭€order:鈩?let targets:=E鈧€.sharedTargets R order scalar
          let G:=E鈧€.gaussian R order
          (鈭€k鈮,鈭€i:鈫鈧€.labels,let O:=(E鈧€.equation R i).domain
            WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?(targets k).chartRead i z) (fee k).1 鈭?
            鈭€a,WeightedJetBound (J-k) w O
              (fun z=>(w:鈩?^k 鈥?(targets k).densityRead R E鈧€ order k scalar i a z) (fee k).2) 鈭?
          ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) 鈫?
            鈭€p鈮,鈭€x:鈩?(x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
            鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
            (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(targets k.val).intensities R E鈧€ k.val scalar i z
              ((G i).labels z a).1 ((G i).labels z a).2) := by
  classical
  obtain 鉄╯calar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,program鉄?=
    anchors.first_spatial_partition (keepFloor:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (蟿:=蟿)
      (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs range蠂 marked imm rad geom rot
      hd hsf hds hw L 伪鈧€ h伪 smoothFout positive isHaar compact mass physical 纬 M鈧€ K鈧€ K鈧?price 蟻鈧?
      h纬 hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
      geometry buy slopePos slopeOne
  refine 鉄╯calar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_鉄?
  intro stage m鈧?par K 未read tol 畏 b h畏 畏le hb enough hhalf hread returns J bought
  obtain 鉄╬J,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each鉄?=
    program stage m鈧?par K 未read tol 畏 b h畏 畏le hb enough hhalf hread bought
  refine 鉄╬J,posJ,all,jointFee,jfp,gJets,?_鉄?
  intro H host columnFee readerFee slow count bound joint
  obtain 鉄╰ensorPrice,tp,tensorLaw鉄?=exists_physicalMixedSite_demand_forcingJet_bound
    (魏:=鈩曗姇鈩? atlas (blocks.block stage).grade J
  refine 鉄╰ensorPrice,tp,?_鉄?
  intro fee
  have finances:=physicalObserverEntry_spec par b atlas.radius hb.le atlas.radius_pos
  have pde:=physicalSharedDensityEntry_spec par b atlas.radius fee J hb.le atlas.radius_pos
  refine 鉄╩in entry (physicalSharedDensityEntry par b atlas.radius fee J),
    lt_min he pde.1,?_鉄?
  intro starts request guard hg initial run
  obtain 鉄╯lot,member,centersLaw鉄?=each starts request guard hg initial run
  refine 鉄╯lot,member,?_鉄?
  intro centers
  obtain 鉄╯mall,caps,cp,cz,amount,reference,states鉄?=centersLaw centers
  refine 鉄╯mall,caps,cp,cz,amount,reference,?_鉄?
  intro state standard amp exit low high exp inEntry phase wavelength site t own
  have oldEntry:=inEntry.trans (min_le_left _ _)
  have inPDE:state.amplitude鈮hysicalSharedDensityEntry par b atlas.radius fee J:=inEntry.trans (min_le_right _ _)
  have obsEntry:=(pde.2 _ state.positive inPDE).1
  have tailEntry:=inPDE.trans (min_le_right _ _)
  obtain 鉄▂,R,E鈧€,kept,bumps,amplitude,sheets,geometry鈧€,bandAdmitted,strict,phys鉄?=
    states state standard amp exit low high exp oldEntry phase wavelength
  refine 鉄▂,R,E鈧€,kept,bumps,fun xm=>鉄?geometry鈧€ xm).1,(geometry鈧€ xm).2.1鉄?
    fun order x band=>(bandAdmitted order x band).2,bumps.choose,?_鉄?
  intro w order stages G
  let hx:=fun xm:M=>(phys xm).choose
  let menu:=fun xm:M=>(phys xm).choose_spec.choose
  let W:=fun xm:M=>(phys xm).choose_spec.choose_spec.2.choose
  have wr (xm:M):=(phys xm).choose_spec.choose_spec.2.choose_spec
  let slots:=fun i:鈫鈧€.labels=>(menu i.val).slots anchors (hx i.val) _ _ _
  let mN:=fun i:鈫鈧€.labels=>Fintype.card 鈫?(menu i.val).active)
  let O:=fun i:鈫鈧€.labels=>(E鈧€.equation R i).domain
  have within:(w:鈩?鈮?*t:=by change t/128鈮?*t; linarith only [bumps.choose]
  have wOne:(w:鈩?鈮?:=bumps.choose_spec.1
  have inWindow (i:鈫鈧€.labels):O i鈯?R i.val).packet.window:=(R i.val).subset
  have legal (i:鈫鈧€.labels):O i鈯?W i.val).domain:=by rw [(wr i.val).1]; exact inWindow i
  have nBound (i:鈫鈧€.labels):mN i鈮ount:=by
    have c:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at c
    exact c.le.trans ((menu i.val).count_uniform anchors (hx i.val) _ _ _)
  have report (i:鈫鈧€.labels):=(wr i.val).2
  have arms:=finances.2 state.amplitude state.positive state.small.le obsEntry state.incomingExponent
    (blocks.block stage).蔚 exp state.width_le_one (standard.feedback_margin exp)
  have source:鈭€o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice:=
    tensorLaw geometry centers terminalWidth small (blocks.block stage) rfl g Fout smoothFout 伪t slopePos slopeOne
      stage par.尾 par.beta_pos.le par.fine_width state phase wavelength standard.1 arms.2 w arms.1
  have observed (i:鈫鈧€.labels):O i鈯唖ite.obs (own i.val):=(report i).2.2.2.2.1
  have leading:=E鈧€.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have computed:=E鈧€.paid_shared_source_jets R order J scalar (鈥杋ntegerFeedbackStressRead j鈧€鈥?tensorPrice)
    w w le_rfl wOne bumps small count rate gaussianValue anchors.productMassFee joint bound (纬/2) slow
    ratePos anchors.productMassFee_one (half_pos h纬) oneSlow mN slots nBound
    (fun i=>(geometry鈧€ i.val).2.2.2) (fun i=>(report i).2.1)
    (fun i=>(report i).2.2.2.1.1) (fun i=>(report i).2.2.2.1.2)
    (fun i z hz=>(W i.val).cost z (legal i hz))
    (fun i z hz a u hu=>(W i.val).margin z (legal i hz) a u hu)
    (fun i=>(report i).1 w within (O i) (legal i))
    (fun i Z subset=>(report i).2.2.1 w within wOne Z (by rw [(wr i.val).1]; exact subset)) leading
  have paid:鈭€k鈮,鈭€i:鈫鈧€.labels,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:鈩?^k 鈥?(stages k).chartRead i z) (fee k).1 鈭?
      鈭€a,WeightedJetBound (J-k) w (O i) (fun z=>(w:鈩?^k 鈥?
        (stages k).densityRead R E鈧€ order k scalar i a z) (fee k).2:=computed
  refine 鉄╬aid,?_鉄?
  intro grade p plen
  have floorOne (i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain):
      1鈮?stages 0).intensities R E鈧€ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (own i.val)) (E鈧€.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E鈧€.charts i).1 (E鈧€.charts i).2.1
      (E鈧€.charts i).2.2.1 (slots i) order J _ scalar (unit:鈩? ((report i).2.2.2.2.2 grade)
    let N:=E鈧€.equation R i
    let A:=E鈧€.cover R i
    change 1鈮?A z).selected 0 scalar (N.readGlobalMeanTensor (stages 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E鈧€.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E鈧€.fixed_positive_density_from_paid_jets R order p stage scalar 1 one_pos par b hb.le w
    state.amplitude state.positive rfl (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2)
    (physicalSharedTailPrice J fee) (physicalSharedTailPrice_prefix J fee plen)
    floorOne (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 a) tailEntry

end PurchasedFlightSource






end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
