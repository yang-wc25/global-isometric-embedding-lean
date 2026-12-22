import CriticalEmbedding.Coefficients.NativeElectionInitialDensity

/-! Modular slice `NativeElectionRegisteredPairs` extracted from `NativeSmoothedShapeElection.lean`. -/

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
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_flight (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (loss:鈩? (wide:par.畏鈮oss)
    (sampled:sampledFeedbackBand true par (blockExponent 0-2*par.尾-2*loss))
    (actualOrder:鈩? (orderPaid:max 1
      (quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3+513)+1鈮ctualOrder)
    (bill guard 螞 entry H max渭:鈩? (hg:0<guard)
    (entryOne:entry鈮?) (bufferAt:鈭€a w:鈩?0<a鈫抋鈮ntry鈫?<w鈫抴鈮?鈫?
      2*(w*a^(blockExponent 0/2048))鈮tlas.radius)
    (slopePos:0<伪t) (slopeOne:伪t鈮?) (slopeBought:伪t鈮ax渭)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).蔚=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
      (blocks.block 0).grade J L 伪鈧€ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.畏 (1+32) 螞 entry H max渭 鈫?
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H 鈫?
    鈭€ (starts:芦喂禄鈫扢odel鈫扡ocal) (request:鈩曗啋鈩?,
    installedQuarticAmplitude atlas blocks request guard hg鈮ntry 鈫?
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry par 32 atlas.radius fee J 鈫?
    (鈭€ a鈭坮ooms.centers,鈭€ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a center (starts i center)) 鈫?
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j鈧€ basis鈧€ met eb chart laws bodies r request guard hg starts L 伪鈧€ tol true 鈫?
    鈭僺lot:M鈫扢,(鈭€xm,slot xm鈭坮ooms.centers) 鈭?鈭€centers:芦喂禄鈫扢odel,
    鈭僺mall:(terminalWidth:鈩?鈮?,鈭僣aps:鈩曗啋鈩?(鈭€k,0<caps k鈭aps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg 鈭?
      鈭€state:state岫?
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:鈩?*伪t) 0 state 鈫?
      state.amplitude鈮?installedQuarticAmplitude atlas blocks request guard hg 鈫?
      state.amplitude鈮initeExitCap atlas blocks caps guard hg 0 鈫?
      鈥杝tate.low atlas centers terminalWidth鈥栤墹guard 鈫?
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout 伪t L 伪鈧€ guard 0
        actualOrder state 鈫?
      鈭€ (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wave:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout 伪t slopePos slopeOne 0 par.尾 par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:鈩?*state.amplitude^(blockExponent 0/2-par.尾-loss)
      let own:=fun xm:M=>rooms.chart (slot xm)
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) r xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds r quote.位 quote.gaussianValue 鈭?
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€a,((R xm).packet.density a:鈩?鈮nchors.productMassFee) 鈭?
          let hostPrice:=max 1 (tol+quote.Kfast+quote.畏)
          let joint:=(J.factorial:鈩?*quote.jointFee*(1+((J:鈩?+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          鈭€Z鈯?R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) 鈭?
        鈭€order:鈩?let target:=E鈧€.sharedTargets R order scalar
        let G:=E鈧€.gaussian R order
        (鈭€k鈮,鈭€i:鈫鈧€.labels,let O:=(E鈧€.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?(target k).chartRead i z) (fee k).1 鈭?
          鈭€a,WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?
            (target k).densityRead R E鈧€ order k scalar i a z) (fee k).2) 鈭?
        鈭€p鈮,鈭€x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro J fee field regular starts request geoCap sourceCap normals run
  let hostPrice:=max 1 (tol+quote.Kfast+quote.畏)
  let host:=max (max anchors.stemBudget (max hostPrice hostPrice)) 2
  let slow:=max ((J.factorial:鈩?*quote.pJ*(1+((J:鈩?+1)*host)^J)
    (max (鈥杕et.symm.toContinuousLinearMap鈥?((J.factorial:鈩?*quote.K*(1+((J:鈩?+1)*hostPrice)^J)) 1)
  let joint:=(J.factorial:鈩?*quote.jointFee*(1+((J:鈩?+1)*
    max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let bound:=max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1
  obtain 鉄╛,_,_,_,_,_,_,_,ratePos,_鉄?=quote.numbers
  have purchase:=anchors.first_weak_material_at_sampled_exponent
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (蟿:=蟿)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs range蠂 marked imm rad geom rot
    hd hsf hds hw L 伪鈧€ h伪 smoothFout positive isHaar compact mass quote (blocks.block 0).grade
    32 bill guard 螞 entry H max渭 (by norm_num) entryOne bufferAt field regular slopePos slopeBought rfl
  obtain 鉄╯lot,slots,states鉄?=run
  refine 鉄╯lot,fun x=>(slots x).1,?_鉄?
  intro centers
  obtain 鉄╯mall,caps,cp,cz,first,reference,points鉄?=states centers
  refine 鉄╯mall,caps,cp,cz,first,reference,?_鉄?
  intro state standard initial exit low high phase wave site t own
  have geo:=initial.trans geoCap
  have pde:=initial.trans sourceCap
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:鈩?/0<s}:=鉄╰/128,by positivity鉄?
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block 0).蔚 exp state.width_le_one (standard.feedback_margin exp)
  have actualWidth:(w:鈩?鈮tate.width*state.amplitude^(blocks.block 0).蔚:=by
    obtain 鉄╛,_,_,uSmall,_,sourceSmall,_鉄?=
      native_flight_interpolation_window standard exp par (blockExponent 0-2*par.尾-2*loss) sampled.floor
    change Real.sqrt (state.amplitude^(blockExponent 0-2*par.尾-2*loss))鈮 at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:鈩?*state.amplitude^(blockExponent 0/2-par.尾-loss)/128鈮
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.尾-loss)]
  have baseWidth:(1+32:鈩?*state.amplitude^(blockExponent 0/2-par.尾-par.畏)/128鈮?w:鈩?:=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent 0/2-par.尾-loss鈮lockExponent 0/2-par.尾-par.畏 by linarith only [wide])
    change (1+32:鈩?*state.amplitude^(blockExponent 0/2-par.尾-par.畏)/128鈮?
      (1+32:鈩?*state.amplitude^(blockExponent 0/2-par.尾-loss)/128
    linarith only [powers]
  have wOne:(w:鈩?鈮?:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block 0).蔚_pos.le)).trans state.width_le_one)
  have short:(w:鈩?鈮?*t:=by change t/128鈮?*t; linarith only [tpos]
  let nativeWidth:{s:鈩?/0<s}:=鉄≧eal.sqrt (state.amplitude^blockExponent 0),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)鉄?
  choose y coord hx reached using points
  have individual (xm:M):
      鈭?R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) r xm,
      R.radius=t/4 鈭?Metric.closedBall R.center (2*R.radius)鈯咰enteredGaussianMenu.sourceInterior site (own xm) 鈭?
      R.ground.cut=physicalGroundCutoff n 鈭?R.active鈯唖ite.obs (own xm) 鈭?
      鈭?m:鈩?鈭?f:Fin m鈮僃in R.packet.count,m鈮ount 鈭?
        (鈭€z鈭圧.active,鈥朢.packet.templateRaw f z鈥栤墹bound) 鈭?
        (鈭€z鈭圧.active,鈭€a:Fin m,鈭€u:Model,鈥杣鈥?1鈫抣et p:=R.packet.templateRaw f z a
          鈭僯,纬/2鈮?inner 鈩?(p.2.1 (p.1 j)) u) 鈭?
        WeightedJetBound J w R.active (R.packet.templateRaw f) slow 鈭?
        R.packet.PolynomialGaussianBounds r quote.位 quote.gaussianValue 鈭?
        (鈭€Z鈯哛.packet.window,R.packet.JointCoefficientPrice J w Z joint) 鈭?
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
          鈭€j,(R.packet.density j:鈩?鈮nchors.productMassFee) 鈭?
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (quote.unit:鈩? true := by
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
    have inner:centers i+(terminalWidth:鈩? 鈥?y xm鈭坮oomBase岫?a:=by rw [coord xm]; exact (slots xm).2
    have info:=reached xm 0 state standard initial exit low
    obtain 鉄╤t,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
       equals,signed,rawJet,damping,jointPrice,plan鉄?=
      purchase a member centers (starts i (centers i)) small state guard _ standard high low orderPaid
        exp geo (normals a member (centers i)) (y xm) inner xm (hx xm) target back
        info.2.1.2 info.2.2 par (blockExponent 0-2*par.尾-2*loss) sampled
        (by linarith only [par.beta_pos,par.eta_pos,wide])
    have size:(1+32:鈩?*Real.sqrt (state.amplitude^(blockExponent 0-2*par.尾-2*loss))=t:=by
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
      plan geometry slopePos slopeOne par.尾 par.beta_pos.le par.fine_width phase wave grade鉄?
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
  have mean (x:M):=(items x).2.2.2.2.2.2.2
  obtain 鉄‥鈧€,kept,bumps鉄?=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  refine 鉄≧,E鈧€,kept,bumps,?_,w.property,?_鉄?
  路 intro order x band i a
    have ex:blockExponent 0鈮:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos 0) ex
    have smallWidth:Real.sqrt (state.amplitude^x)鈮?:=by
      rw [Real.sqrt_eq_rpow,鈫怰eal.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.尾)鈮?R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent 0/2-par.尾-loss鈮/2-par.尾 by linarith only [ex,par.eta_pos,wide])
      change 8*state.amplitude^(x/2-par.尾)鈮?1+32)*state.amplitude^(blockExponent 0/2-par.尾-loss)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.尾-loss)]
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
      atlas (Checks.outputGrade (blockExponent 0)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block 0) grade g Fout smoothFout 伪t slopePos slopeOne
      0 par.尾 par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E鈧€.shared_density_on_larger_scale R order 0 J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.位 quote.gaussianValue anchors.productMassFee joint
      bound 纬 slow scalar ratePos anchors.productMassFee_one quote.margin_pos
      ((le_max_right _ _).trans (le_max_right _ _)) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (quote.unit:鈩? (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

include hh rawSmooth in
/-- Read the initial polynomial on the square partition of the reached state.
The same installed amplitude fits the two previously purchased entries, and
each angular label keeps the initial MTJ quote's strictly positive density. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_run (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (cover:鈭€i,originalCutoffBody atlas chart i鈯唅nterior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (bill guard 螞 entry H max渭:鈩? (hg:0<guard)
    (entryOne:entry鈮?) (bufferAt:鈭€a w:鈩?0<a鈫抋鈮ntry鈫?<w鈫抴鈮?鈫?
      2*(w*a^(blockExponent 0/2048))鈮tlas.radius)
    (slopePos:0<伪t) (slopeOne:伪t鈮?) (slopeBought:伪t鈮ax渭)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).蔚=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j鈧€:=j鈧€) (qFrame:=qFrame)
      (blocks.block 0).grade J L 伪鈧€ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.畏 (1+32) 螞 entry H max渭 鈫?
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H 鈫?
    鈭€ (starts:芦喂禄鈫扢odel鈫扡ocal) (request:鈩曗啋鈩?,
    installedQuarticAmplitude atlas blocks request guard hg鈮ntry 鈫?
    installedQuarticAmplitude atlas blocks request guard hg鈮hysicalSharedDensityEntry par 32 atlas.radius fee J 鈫?
    (鈭€ a鈭坮ooms.centers,鈭€ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) i a center (starts i center)) 鈫?
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j鈧€ basis鈧€ met eb chart laws bodies r request guard hg starts L 伪鈧€ tol true 鈫?
    鈭僺lot:M鈫扢,(鈭€xm,slot xm鈭坮ooms.centers) 鈭?鈭€centers:芦喂禄鈫扢odel,
    鈭僺mall:(terminalWidth:鈩?鈮?,鈭僣aps:鈩曗啋鈩?(鈭€k,0<caps k鈭aps k鈮equest k) 鈭?caps 0=request 0 鈭?
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg 鈭?
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg 鈭?
      鈭€state:state岫?
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:鈩?*伪t) 0 state 鈫?
      state.amplitude鈮?installedQuarticAmplitude atlas blocks request guard hg 鈫?
      state.amplitude鈮initeExitCap atlas blocks caps guard hg 0 鈫?
      鈥杝tate.low atlas centers terminalWidth鈥栤墹guard 鈫?
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout 伪t L 伪鈧€ guard 0
        (quarticFeedbackOrder m鈧?(nativeGridFeedbackDepth n 0)) state 鈫?
      鈭€ (phase:芦喂禄鈫?鈩曗姇鈩?鈫扢odel鈫掆劃) (wave:芦喂禄鈫?鈩曗姇鈩?鈫掆劃),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout 伪t slopePos slopeOne 0 par.尾 par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:鈩?*state.amplitude^(blockExponent 0/2-par.尾-par.畏)
      let own:=fun xm:M=>rooms.chart (slot xm)
      鈭?R:鈭€xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j鈧€ met (laws (own xm)) (bodies (own xm)) r xm,
      鈭?E鈧€:ReachedGaussianPartition R,E鈧€.width=(fun x=>(R x).radius/2) 鈭?
        E鈧€.PhysicalBumps R (t/128) 鈭?
        (鈭€order x,(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) 鈫?
          鈭€i a,E鈧€.admitsBand R order par x state.amplitude i a) 鈭?
        鈭?hw:0<t/128,let w:{s:鈩?/0<s}:=鉄╰/128,hw鉄?
        (鈭€xm:M,(R xm).ground.cut=physicalGroundCutoff n 鈭?
          (R xm).packet.PolynomialGaussianBounds r quote.位 quote.gaussianValue 鈭?
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ鈮nchors.productMassFee 鈭?
            鈭€a,((R xm).packet.density a:鈩?鈮nchors.productMassFee) 鈭?
          let hostPrice:=max 1 (tol+quote.Kfast+quote.畏)
          let joint:=(J.factorial:鈩?*quote.jointFee*(1+((J:鈩?+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          鈭€Z鈯?R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) 鈭?
        鈭€order:鈩?let target:=E鈧€.sharedTargets R order scalar
        let G:=E鈧€.gaussian R order
        (鈭€k鈮,鈭€i:鈫鈧€.labels,let O:=(E鈧€.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?(target k).chartRead i z) (fee k).1 鈭?
          鈭€a,WeightedJetBound (J-k) w O (fun z=>(w:鈩?^k 鈥?
            (target k).densityRead R E鈧€ order k scalar i a z) (fee k).2) 鈭?
        鈭€p鈮,鈭€x:鈩?(x=blockExponent 0 鈭?x=blockExponent 0+2*par.尾) 鈫?
          鈭€d鈭圛cc (0:鈩? (Real.sqrt (state.amplitude^x)),鈭€(i:鈫鈧€.labels) a (z:(E鈧€.equation R i).domain),
          (1/2:鈩?鈮も垜k:Fin(p+1),d^k.val*(target k.val).intensities R E鈧€ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  let J:=quarticFeedbackBase m鈧?(nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  have orderPaid:max 1 (J+513)+1鈮uarticFeedbackOrder m鈧?(nativeGridFeedbackDepth n 0):=by
    obtain 鉄╝,b鉄?=native_quartic_moment_orders n 0 m鈧?
    change 1鈮 at a
    change J+514鈮 at b
    omega
  exact anchors.first_quoted_density_on_flight (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed)
    (spray:=spray) (q:=q) (U:=U) (names:=names) (rooms:=rooms) (width:=width)
    (pulseWidth:=pulseWidth) (place:=place) (seeds:=seeds) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs range蠂 marked imm rad geom rot hd hsf hds hw L 伪鈧€ h伪 smoothFout positive
    isHaar compact mass quote geometry cover par par.畏 le_rfl
    (gaussian_flight_exponent par (Or.inl rfl) (by linarith only [par.eta_pos]))
    (quarticFeedbackOrder m鈧?(nativeGridFeedbackDepth n 0)) orderPaid
    bill guard 螞 entry H max渭 hg entryOne bufferAt slopePos slopeOne slopeBought grade exp

/-- The primitive budget for a positive block uses its own canonical grade,
the priced spatial derivatives on that block, and the same scalar as the first block. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) (stage J:鈩? (slow joint:鈩? : 鈩曗啋鈩澝椻劃 :=
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let bound:=max quote.M鈧€ (max (鈥杕et.symm.toContinuousLinearMap鈥?quote.K鈧€) 1)+1
  physicalSolvedSourcePrices atlas geometry j鈧€ J count
    (鈥杋ntegerFeedbackStressRead j鈧€鈥?physicalDemandJetFee atlas stage J) anchors.productMassFee joint
    quote.位 quote.gaussianValue bound (纬/2) slow scalar
    (by obtain 鉄╛,_,_,_,_,_,_,_,h位,_鉄?=quote.numbers; exact h位) (half_pos quote.margin_pos)

/-- Compute the price which must precede the initial or successor
amplitude. All derivative data in it belongs to the original quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N:鈩? (joint:鈩? (prices:鈩曗啋鈩澝椻劃) : 鈩?:=
  let count:=鈭慽:芦喂禄,Fintype.card (anchors.Label i true)
  let pos:0<quote.位:=quote.numbers.2.2.2.2.2.2.2.2.1
  let mass:=anchors.productMassFee
  physicalPositivePrimaryPairFee atlas geometry p N count par mass joint quote.位 quote.gaussianValue
      pos (fun j=>(prices j).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      mass joint quote.位 quote.gaussianValue pos (fun j=>(prices j).2)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.one_le_spatialSourcePrice
    {tol physical 纬 scalar:鈩潁 {m鈧?鈩晑 (quote:anchors.WeakMaterialQuote tol physical 纬 scalar m鈧?
    (geometry:MixedPriceGeometry atlas) {stage:鈩晑 (par:PhysicalFeedbackParameters n stage)
    (p N:鈩? (joint:鈩? (prices:鈩曗啋鈩澝椻劃) : 1鈮uote.spatialSourcePrice geometry par p N joint prices := by
  unfold OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
  dsimp only
  exact (le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))

/-- Purchase a common two-band positive-width remainder threshold at a
fixed stage. Both the price and the physical chart scale are explicit. -/
theorem exists_fixed_positive_primary_entry (n stage:鈩? (par:PhysicalFeedbackParameters n stage)
    (K tolerance:鈩? (one:1鈮) (ht:0<tolerance) :
    let p:=nativeGridFeedbackDepth n stage-520
    鈭?entry>0,entry鈮? 鈭?鈭€h:鈩?0<h鈫抙鈮ntry鈫掆垁x:鈩?
      (x=blockExponent stage 鈭?x=blockExponent stage+2*par.尾) 鈫?
      let d:=Real.sqrt (h^x)
      let w:=(1+32:鈩?*h^(blockExponent stage/2-blockExponent stage/640)/128
      K*(d/w)^(p+1)鈮olerance*h^(9/8:鈩? 鈭?d鈮 := by
  intro p
  let depth:=nativeGridFeedbackDepth n stage
  have returns:4<((depth:鈩?+1)*(32*blockExponent stage/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n stage).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain 鉄╡ntry,hEntry,entryOne,price鉄?=exists_fixed_flight_taylor_entry (blockExponent_pos stage)
    (blockExponent_le stage) depth returns K (128/33) (min tolerance 1) (zero_le_one.trans one)
    (by norm_num) (lt_min ht zero_lt_one)
  refine 鉄╡ntry,hEntry,entryOne,?_鉄?
  intro h hh used x band d w
  have small:=used.trans entryOne
  have lower:blockExponent stage鈮:=by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have hw:0<w:=by dsimp only [w]; positivity
  have dn:0鈮:=Real.sqrt_nonneg _
  have base:d/w鈮?128/33:鈩?*h^(blockExponent stage/640):=by
    have hz:d=h^(x/2):=by
      rw [show d=Real.sqrt (h^x) from rfl,Real.sqrt_eq_rpow,鈫怰eal.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (尾:=par.尾) hh small lower).1
    rw [show (blockExponent stage-2*(blockExponent stage/640))/2=
      blockExponent stage/2-blockExponent stage/640 by ring] at ratio
    rw [hz]
    calc
      h^(x/2)/w=(128/33:鈩?*(h^(x/2)/h^(blockExponent stage/2-blockExponent stage/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
      _鈮:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  have nn:=div_nonneg dn hw.le
  have spent:=price h hh used (d/w) nn base
  have short:(d/w)^(p+1)鈮?:=calc
    _鈮*(d/w)^(p+1):=le_mul_of_one_le_left (pow_nonneg nn _) one
    _鈮in tolerance 1*h^(9/8:鈩?:=spent
    _鈮?:=by
      have low:=mul_le_mul_of_nonneg_right (min_le_right tolerance 1) (Real.rpow_nonneg hh.le (9/8:鈩?)
      rw [one_mul] at low
      exact low.trans (Real.rpow_le_one hh.le small (by norm_num))
  have ratio:d/w鈮?:=by
    by_contra! larger
    exact (not_lt_of_ge short) (one_lt_pow鈧€ larger (Nat.succ_ne_zero p))
  exact 鉄╯pent.trans (mul_le_mul_of_nonneg_right (min_le_left tolerance 1) (Real.rpow_nonneg hh.le _)),
    (div_le_one hw).1 ratio鉄?

section RegisteredAddressPairs

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)脳Vg)脳(RegisteredOutput鈫扡[鈩漖RegisteredOutput))脳
  ((Vg鈫扡[鈩漖RegisteredOutput)脳(Model鈫扡[鈩漖Vg鈫扡[鈩漖RegisteredOutput))
local notation "registeredValues" i鈧€:arg => (fun p:HeldChartMark Model (n/20)脳Vg=>
  nominalPacketShape basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i鈧€) j鈧€ p.1)
local notation "registeredDerivatives" i鈧€:arg => (fun p:HeldChartMark Model (n/20)脳Vg=>
  nominalPacketDerivative basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i鈧€) j鈧€ p.1)

/-- The angular covector of the actual addressed native sheet, before
multiplication by its independently sampled radial coordinate. -/
def OriginalTerminalTemplates.Address.directionAt {i:芦喂禄} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (radius:鈩? (u:NativeMarkSource 96 (a.haarArity (registry:=book))) :
    StrongDual 鈩?Model :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  (T.source a.center.val).chart (1,cell.angle (rawAt,cell.sectionPoint rawAt+radius 鈥?u))

/-- Reindex the actual radial sheet into the live cell that controls the
complete material row on the entire selected window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet
    {i:芦喂禄} {x:M} (hx:x鈭?extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)鈫扖riticalEmbedding.E ((2*n-1)-n)鈮冣倵岬鈩漖Nrm a)
    {F鈧?M鈫扵arget} {e鈧?OpenPartialHomeomorph M Model} {蟽鈧?鈩潁 {N鈧?NormalMeanChart Vg qFrame F鈧?e鈧?蟽鈧亇
    {y:Model} {radius:鈩潁 {P:MaterialHaarRoom (laws i) (bodies i) N鈧?y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius)
    (registered:menu.RegisteredRawWindow anchors hx stamp kernel frames) (j:Fin P.count) :
    let l:anchors.Label i true:=(menu.index j).val
    let fz:=anchors.frozen l
    鈭?observer:l.1.val.core 脳刷 orthogonalOutputActions RegisteredOutput,
      鈭?member:observer鈭?anchors.family i true l.1).window l.2,
      let live:=anchors.matched l observer member
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let 渭:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      鈭?read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))鈮冡祼nativeRadialBody K,
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
          (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw 渭)) 鈭?
        鈭€z鈭圥.window,let rawAt:=frozen_mean_jet N鈧?(fz.mark,fz.action) z
          Surjective rawAt.2.1 鈭?_root_.Dist.dist rawAt ((live.mark,live.action),live.nominalJetPair book)<r 鈭?
          鈭€t,let draw:=nativeRadialSourceSplit _ (read t).val
            draw.2=(nativeRadialSourceSplit _ t.val).2 鈭?
            live.directionAt (book:=book) rawAt P.samplingRadius draw.1=
              fz.directionAt (book:=book) rawAt P.samplingRadius
                (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val) := by
  intro l fz
  obtain 鉄╫bserver,member,close鉄?=registered j
  obtain 鉄╮ead,law,split鉄?=menu.radial_source_angle anchors hx stamp kernel frames j
  refine 鉄╫bserver,member,read,law,?_鉄?
  intro z hz rawAt
  refine 鉄∟鈧?onto z (P.inDomain hz),close z hz,?_鉄?
  intro t draw
  exact 鉄╟ongrArg Prod.snd (split t),congrArg (fz.directionAt (book:=book) rawAt P.samplingRadius)
    (congrArg Prod.fst (split t))鉄?


private theorem registered_address_membership {i:芦喂禄} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r) :
    let T:=book.template i side a.room
    rawAt鈭坣ativeRawCoverBody (outputOrbitShape (a.room.val.shape (registeredValues i)))
      (outputOrbitJet (a.room.val.jet (registeredDerivatives i))) (T.window a.center) r := by
  intro T
  let o:a.room.val.core 脳刷 orthogonalOutputActions RegisteredOutput:=
    鉄?a.mark,a.action),a.inCore,a.orthogonal鉄?
  obtain 鉄╯tem,operators鉄?=max_lt_iff.mp close
  obtain 鉄╮ow,deriv鉄?=max_lt_iff.mp operators
  exact 鉄╫,a.selected,stem.le,by simpa only [dist_eq_norm] using row.le,
    by simpa only [dist_eq_norm] using deriv.le鉄?

theorem registered_address_continuous {i:芦喂禄} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (row:Surjective rawAt.2.1)
    (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:鈩? (scale:radius鈭圛cc 0 r):
    ContinuousOn (a.directionAt (book:=book) rawAt radius)
      (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))) := by
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let take:=fun u:NativeMarkSource 96 (a.haarArity (registry:=book))=>
    (rawAt,cell.sectionPoint rawAt+radius 鈥?u)
  have cont:Continuous take:=continuous_const.prodMk (continuous_const.add (continuous_id.const_smul radius))
  obtain 鉄╛,_,regular,_,fits鉄?=a.gaussian_guard_domain book
  have active:=fits rawAt 鉄╮ow,close鉄?radius scale
  exact (T.source a.center.val).chart.continuous.comp_continuousOn
    (continuousOn_const.prodMk (regular.2.2.2.continuousOn.comp cont.continuousOn active))

/-- On two addressed cells the second quadratic test is pulled back
through its actual cotangent chart change. The Hessian floor is for the
same changed chart and the first cell's moving kernel basis. -/
theorem OriginalTerminalTemplates.addressed_radial_pair_price
    {i鈧?i鈧?芦喂禄} {s鈧?s鈧?Bool} (a:book.Address i鈧?s鈧? (b:book.Address i鈧?s鈧?
    (jet鈧?jet鈧?RegisteredJet) (sur鈧?Surjective jet鈧?2.1) (sur鈧?Surjective jet鈧?2.1)
    (close鈧?_root_.Dist.dist jet鈧?((a.mark,a.action),a.nominalJetPair book)<r)
    (close鈧?_root_.Dist.dist jet鈧?((b.mark,b.action),b.nominalJetPair book)<r)
    (尾鈧€:Basis (Fin n) 鈩?(StrongDual 鈩?Model))
    (尾row:Basis (Fin n) 鈩?((book.template i鈧?s鈧?a.room).nominatedShape a.center).ker)
    (transport:StrongDual 鈩?Model鈮僉[鈩漖StrongDual 鈩?Model)
    {魏 coeffC smallTest:鈩潁 {power:鈩晑 (h魏:0<魏)
    (hessian:(book.template i鈧?s鈧?a.room).RegisteredHessianPrice a.center 尾鈧€ 尾row
      (((book.template i鈧?s鈧?b.room).source b.center.val).chart.trans transport) 魏)
    (quadratic:(book.template i鈧?s鈧?b.room).QuadraticCellPrice b.center coeffC smallTest power)
    (haar:鈭€i k l,(laws i k l).IsAddHaarMeasure) (compact:鈭€i k l,IsCompact (bodies i k l))
    (dim:2鈮) (shift:StrongDual 鈩?Model) (c鈧?c鈧?鈩? {h鈧€ 畏 蟻鈧€ radius gain:鈩潁
    (hp:0<h鈧€) (rp:0<蟻鈧€) (positive:0<radius) (small:radius鈮) (nn:0鈮ain)
    (ha:蟻鈧€鈮c鈧亅) (hb:蟻鈧€鈮c鈧倈) (tested:h鈧€^(畏/2)<smallTest) :
    let t鈧?=book.template i鈧?s鈧?a.room
    let t鈧?=book.template i鈧?s鈧?b.room
    let K:=bodies i鈧?(a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let L鈧?=bodies i鈧?(b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let 渭:=laws i鈧?(a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let 谓:=laws i鈧?(b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let rows:=fun l=>rankQKernelGraph (t鈧?nominatedShape a.center) jet鈧?2.1 (尾row l)
    let detAt:=fun 尉=>(nativeRegisteredPencilMatrix j鈧€ 尾鈧€ rows 尉).det
    let 伪:=fun t:鈩?>1+radius*(t+1/2)
    let law鈧?=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw 渭)
    let law鈧?=compactMaterialHaar (nativeRadialBody L鈧? (nativeRadialLaw 谓)
    let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law鈧?prod law鈧? {z:nativeRadialBody K脳nativeRadialBody L鈧?|
      let x:=nativeRadialSourceSplit _ z.1.val
      let y:=nativeRadialSourceSplit _ z.2.val
      |detAt (shift+(伪 x.2*c鈧? 鈥?a.directionAt (book:=book) jet鈧?radius x.1+
        (伪 y.2*c鈧? 鈥?transport (b.directionAt (book:=book) jet鈧?radius y.1))|鈮ain*蟻鈧€^n*h鈧€^畏} 鈮?
      渭 K*(ENNReal.ofReal ((radius^finrank 鈩?(NativeMarkSource 96 (b.haarArity (registry:=book))))鈦宦?*
        ENNReal.ofReal (coeffC*(h鈧€^(畏/2))^((power:鈩?鈦宦?))+
      (渭 K*谓 L鈧?*ENNReal.ofReal (radius鈦宦筤2*(rem*gain/魏)^(((2*n:鈩?:鈩?鈦宦?*h鈧€^(畏/(4*(n:鈩?))) := by
  intro t鈧?t鈧?K L鈧?渭 谓 rows detAt 伪 law鈧?law鈧?rem
  letI:渭.IsAddHaarMeasure:=haar _ _ _
  letI:谓.IsAddHaarMeasure:=haar _ _ _
  have kc:IsCompact K:=compact _ _ _
  have lc:IsCompact L鈧?=compact _ _ _
  let dir鈧?=a.directionAt (book:=book) jet鈧?radius
  let dir鈧?=fun y=>transport (b.directionAt (book:=book) jet鈧?radius y)
  have meas鈧?Measurable (fun x:K=>dir鈧?x.val):=(continuousOn_iff_continuous_restrict.mp
    (registered_address_continuous a jet鈧?sur鈧?close鈧?radius 鉄╬ositive.le,small鉄?).measurable
  have meas鈧?Measurable (fun y:L鈧?>dir鈧?y.val):=transport.continuous.measurable.comp
    (continuousOn_iff_continuous_restrict.mp
      (registered_address_continuous b jet鈧?sur鈧?close鈧?radius 鉄╬ositive.le,small鉄?).measurable
  obtain 鉄╱,hu,ru鉄?=(MeasurableEmbedding.subtype_coe kc.measurableSet).exists_measurable_extend
    meas鈧?(fun _=>inferInstance)
  obtain 鉄╲,hv,rv鉄?=(MeasurableEmbedding.subtype_coe lc.measurableSet).exists_measurable_extend
    meas鈧?(fun _=>inferInstance)
  have one (x) (hx:x鈭圞):u x=dir鈧?x:=congrFun ru 鉄▁,hx鉄?
  have two (x) (hx:x鈭圠鈧?:v x=dir鈧?x:=congrFun rv 鉄▁,hx鉄?
  have input鈧?=registered_address_membership a jet鈧?close鈧?
  have input鈧?=registered_address_membership b jet鈧?close鈧?
  let chart鈧?=((t鈧?source b.center.val).chart.trans transport)
  have signed:=hessian jet鈧?input鈧?
  have charge:=native_registered_mixed_sheet_price 渭 谓 K L鈧?kc lc j鈧€ 尾鈧€ rows
    (by simpa only [Fintype.card_fin] using dim) u v hu hv chart鈧?shift c鈧?c鈧?hp rp positive
    small h魏 nn ha hb tested
  have quadraticCharge (Q:QuadraticForm 鈩?(StrongDual 鈩?Model))
      (normed:homogeneousCoefficientNorm (Q.comp chart鈧?toLinearMap)=1) (t:鈩? (ht:0<t) (ht':t<smallTest) :
      谓 {y鈭圠鈧?| |Q (v y)|鈮}鈮NNReal.ofReal ((radius^finrank 鈩?
        (NativeMarkSource 96 (b.haarArity (registry:=book))))鈦宦?*ENNReal.ofReal (coeffC*t^((power:鈩?鈦宦?) := by
    have actual:{y鈭圠鈧?| |Q (v y)|鈮}={y鈭圠鈧?| |(Q.comp transport.toLinearMap)
        (b.directionAt (book:=book) jet鈧?radius y)|鈮} := by
      ext y
      constructor <;> rintro 鉄╥nside,h鉄?<;> refine 鉄╥nside,?_鉄?
      路 simpa only [two y inside] using h
      路 simpa only [two y inside] using h
    rw [actual]
    exact quadratic jet鈧?input鈧?radius positive small (Q.comp transport.toLinearMap) normed t ht ht'
  have lower(x)(hx:x鈭圞):
      2*魏鈮omogeneousCoefficientNorm ((LinearMap.BilinMap.toQuadraticMap (fderiv 鈩?(fderiv 鈩?detAt) (u x)).toLinearMap鈧佲倐).comp
        chart鈧?toLinearMap):=by rw [one x hx];exact signed.2 radius positive.le small x hx
  have bound:=charge quadraticCharge lower
  simp only [Fintype.card_fin] at bound
  apply le_trans (le_of_eq _) bound
  congr 1
  ext z
  change |detAt _|鈮 鈫?|detAt _|鈮
  rw [one _ z.1.property.1,two _ z.2.property.1]

/-- The ordinary failure estimate is read from the very sheet used in
the positive moment rule. The new radial coordinate disappears under
the original angular marginal, while the other sheets keep their mass. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.registered_ordinary_price
    {i:芦喂禄} {x:M} (hx:x鈭?extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)鈫扖riticalEmbedding.E ((2*n-1)-n)鈮冣倵岬鈩漖Nrm a)
    {F鈧?M鈫扵arget} {e鈧?OpenPartialHomeomorph M Model} {蟽鈧?鈩潁 {N鈧?NormalMeanChart Vg qFrame F鈧?e鈧?蟽鈧亇
    {y:Model} {radius:鈩潁 {P:MaterialHaarRoom (laws i) (bodies i) N鈧?y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius) {demand:Model鈫扴trongDual 鈩?Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (haar:鈭€l k,(laws i l k).IsAddHaarMeasure) (compact:鈭€l k,IsCompact (bodies i l k))
    (z鈧€:Model) (hz:z鈧€鈭圥.window) (atMetric:N鈧?metric z鈧€=met)
    (j:Fin P.count) {k:鈩晑 (arity:Fin k鈫掆剷) (l:Fin k)
    (read:nativeRadialBody (nativeSamplingUnitBall (arity l))鈫抌odies i (P.sheet j) (P.arity j))
    (projected:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity l)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l))))) (P.sheetLaw j))
    (rate:radialMomentBody arity鈫掆劃)
    (same:鈭€胃,rate 胃=P.fieldRatio j z鈧€ (read (radialMomentSheet arity l 胃)))
    (蔚鈧€:鈩? (positive:0鈮の碘個) (unit:蔚鈧€鈮?) :
    (radialMomentHaar arity).real (spectralFailure rate 蔚鈧€)鈮?
      (radialOtherSheetMass arity l).toReal*(anchors.ordinaryRatioBudget*蔚鈧€/P.samplingRadius) := by
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure (P.sheetLaw j):=(compactMaterialHaar_spec _ _ (compact _ _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure anchors hx stamp kernel frames menu receipt haar compact
    z鈧€ hz j 蔚鈧€ positive unit
  rw [鈫恗enu.fieldRatio_eq anchors hx stamp kernel frames j z鈧€ atMetric] at original
  let B:=spectralFailure (P.fieldRatio j z鈧€) 蔚鈧€
  have source:(P.sheetLaw j).real B鈮nchors.ordinaryRatioBudget*蔚鈧€/P.samplingRadius:=by
    have price:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (zero_le_one.trans
      anchors.ordinaryRatioBudget_spec.1) positive) P.radius_pos.le)] at price
    exact price
  have pull:spectralFailure rate 蔚鈧€=(read 鈭?radialMomentSheet arity l) 鈦宦? B:=by
    rw [funext same]
    rfl
  rw [pull]
  exact (radialMomentSheet_event_price arity l (P.sheetLaw j) read projected B).trans
    (mul_le_mul_of_nonneg_left source ENNReal.toReal_nonneg)





/-- All the determinants used by the two-sheet sublevel bound are
charged to the original finite book. The kernel basis is chosen once per
first cell, independently of the second cell, the frame and the amplitude. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost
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
      鈭€(i鈧?i鈧?芦喂禄) (s鈧?s鈧?Bool) (a:book.Address i鈧?s鈧? (b:book.Address i鈧?s鈧?
        (L:StrongDual 鈩?Model鈮僉[鈩漖StrongDual 鈩?Model),鈥朙.symm.toContinuousLinearMap鈥栤墹 inverseBound鈫?
      鈭€(jet鈧?jet鈧?RegisteredJet),Surjective jet鈧?2.1鈫扴urjective jet鈧?2.1鈫?
        _root_.Dist.dist jet鈧?((a.mark,a.action),a.nominalJetPair book)<r 鈫?
        _root_.Dist.dist jet鈧?((b.mark,b.action),b.nominalJetPair book)<r 鈫?
      鈭€stage:鈩?鈭€par:PhysicalFeedbackParameters n stage,鈭€h:鈩?0<h鈫抙鈮?鈫抙^(par.畏/2)<蔚鈧€鈫?
      鈭€shift:StrongDual 鈩?Model,鈭€c鈧?c鈧?蟻鈧€:鈩?0<蟻鈧€鈫捪佲個鈮c鈧亅鈫捪佲個鈮c鈧倈鈫?
        let idx:Idx:=鉄╥鈧?s鈧?a.room,a.center鉄?
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape a.center) jet鈧?2.1 (rowBasis idx l)
        let K:=bodies i鈧?(a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let L鈧?=bodies i鈧?(b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let 渭:=laws i鈧?(a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let 谓:=laws i鈧?(b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let law鈧?=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw 渭)
        let law鈧?=compactMaterialHaar (nativeRadialBody L鈧? (nativeRadialLaw 谓)
        let radius:=r*h^par.尾
        let 伪:=fun t:鈩?>1+radius*(t+1/2)
        (law鈧?prod law鈧?.real {z:nativeRadialBody K脳nativeRadialBody L鈧?|
          let x:=nativeRadialSourceSplit _ z.1.val
          let y:=nativeRadialSourceSplit _ z.2.val
          |(nativeRegisteredPencilMatrix j鈧€ (尾 idx) rows
            (shift+(伪 x.2*c鈧? 鈥?a.directionAt (book:=book) jet鈧?radius x.1+
             (伪 y.2*c鈧? 鈥?L (b.directionAt (book:=book) jet鈧?radius y.1))).det|鈮ain*蟻鈧€^n*h^par.畏} 鈮?
          fee*h^(exponent*par.畏-2*(d岬?鈩?*par.尾) := by
  classical
  intro Idx templ
  obtain 鉄–,蔚鈧€,m,d岬?hC,h蔚,_,hm,hd,qbound鉄?=book.quadratic_sublevel_inventory haar windows
  obtain 鉄ㄎ?rowBasis,hessian鉄?=book.registered_hessian_transport_inventory windows
  have hn:0<n:=by omega
  refine 鉄ㄎ碘個,h蔚,m,d岬?hm,hd,?_鉄?
  intro exponent
  refine 鉄╨t_min (by positivity) (by positivity),尾,rowBasis,?_鉄?
  intro inverseBound gain hInv hGain
  obtain 鉄ㄎ?h魏,pairs鉄?=hessian inverseBound hInv
  let dimension (u:Idx):鈩?=finrank 鈩?(NativeMarkSource 96 ((templ u).cell u.2.2.2).d)
  let mass (u:Idx):鈩?=(laws u.1 鉄╱.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1鉄?
    ((templ u).cell u.2.2.2).d).real (bodies u.1
      鉄╱.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1鉄?((templ u).cell u.2.2.2).d)
  let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
  let factor:=(rem*gain/魏)^(((2*n:鈩?:鈩?鈦宦?
  have remPos:0<rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN:0鈮actor:=Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) h魏.le) _
  let cost (uv:Idx脳Idx):鈩?=(r^dimension uv.2)鈦宦?(mass uv.1*C)+r鈦宦筤2*(mass uv.1*mass uv.2*factor)
  have costNN (uv:Idx脳Idx):0鈮ost uv:=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) (mul_nonneg ENNReal.toReal_nonneg hC.le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN))
  let fee:=1+鈭憉v:Idx脳Idx,cost uv
  refine 鉄╢ee,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun uv _=>costNN uv)),?_鉄?
  intro i鈧?i鈧?s鈧?s鈧?a b L hL jet鈧?jet鈧?sur鈧?sur鈧?close鈧?close鈧?stage par h hp one tested
    shift c鈧?c鈧?蟻鈧€ h蟻 ha hb idx rows K L鈧?渭 谓 law鈧?law鈧?radius 伪
  let other:Idx:=鉄╥鈧?s鈧?b.room,b.center鉄?
  letI:渭.IsAddHaarMeasure:=haar _ _ _
  letI:谓.IsAddHaarMeasure:=haar _ _ _
  have mf:渭 K鈮犫垶:=(show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf:谓 L鈧傗墵鈭?=(show IsCompact L鈧?from compact _ _ _).measure_lt_top.ne
  have pos:0<radius:=mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small:radius鈮:=mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad:=qbound i鈧?s鈧?b.room b.center
  have dimBound:dimension other鈮岬?=by have hdim:=quad.1;change dimension other+1鈮岬?at hdim;omega
  have raw:=book.addressed_radial_pair_price a b jet鈧?jet鈧?sur鈧?sur鈧?close鈧?close鈧?
    (尾 idx) (rowBasis idx) L h魏 (pairs idx other L hL) quad.2 haar compact spatial
    shift c鈧?c鈧?hp h蟻 pos small hGain ha hb tested
  have A:0鈮ass idx*C:=mul_nonneg ENNReal.toReal_nonneg hC.le
  have B:0鈮ass idx*mass other*factor:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN
  have analytic:=mixed_radial_sublevel_power hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    A B (min_le_left _ _) (min_le_right _ _)
  have finite鈧?渭 K*(ENNReal.ofReal ((radius^dimension other)鈦宦?*
      ENNReal.ofReal (C*(h^(par.畏/2))^((m:鈩?鈦宦?))鈮犫垶:=ENNReal.mul_ne_top mf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have finite鈧?渭 K*谓 L鈧?ENNReal.ofReal (radius鈦宦筤2*factor*h^(par.畏/(4*(n:鈩?)))鈮犫垶:=ENNReal.mul_ne_top (ENNReal.mul_ne_top mf nf) ENNReal.ofReal_ne_top
  have reduced:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr 鉄╢inite鈧?finite鈧傗煩) raw
  rw [ENNReal.toReal_add finite鈧?finite鈧俔 at reduced
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg pos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) factorNN) (Real.rpow_nonneg hp.le _))] at reduced
  have major:cost (idx,other)鈮ee:=by
    have bound:=Finset.single_le_sum (f:=cost) (fun x _=>costNN x) (Finset.mem_univ (idx,other))
    dsimp only [fee];linarith
  apply le_trans reduced
  apply le_trans _ (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg hp.le _))
  convert analytic using 1 <;> dsimp only [cost,mass,dimension,idx,other,factor,rem,radius,exponent] <;> ring


end RegisteredAddressPairs

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
