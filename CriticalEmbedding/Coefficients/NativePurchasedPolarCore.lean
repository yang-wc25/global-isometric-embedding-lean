import CriticalEmbedding.Coefficients.NativePurchasedMetricUnitsCore
import CriticalEmbedding.Coefficients.NativeOriginalAnalyticStarts
import CriticalEmbedding.Coefficients.NativeMaterialSpectralCharts
/-! Purchased polar nominal values, grouped values, and smooth grouped germs (Chain-B-independent). -/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option linter.all false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Coefficients.RewrittenPrefix
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance 2100] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i

open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray (materialRawDecode q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4))))
    (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "grade" => (blocks.block 0).grade

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ordRatio" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ordRatio t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)

section ChainADependentFromCore
open SignedPencils SignedPencils.P03 SignedPencils.P04
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)
  (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth terminalWidth : Installation.FiniteInstallationFamily.Scale)
local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "initialRef" => referenceGraph u physicalHeight s
local notation "graphCols" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "graphColsValid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation "alphaRatios" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "stRun" => realize (n := n) innerData graphCols initialRef width alphaRatios pulseWidth αp
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n) (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)) (referenceGraph u (inventoryHeight «D» height) s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)) (referenceGraph u (inventoryHeight «D» height) s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)
local notation "carry" => realize_carries innerData graphCols initialRef width alphaRatios pulseWidth αp graphColsValid doors bCount
local notation "prior" => stRun bCount
local notation "speed" => incomingPulseMark innerData graphCols initialRef prior graphColsValid carry pulseWidth
local notation "pulseTime" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table₀" => Tread B spray q pulseTime
local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width alphaRatios pulseWidth αp doors x))
local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ table₀ lastLift paidPhase paidStrength
local notation "paidCols" => criticalHistoryColumns «D» h₇ graphCols
local notation "preHist" => historyMap (n := n) innerData paidCols (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width alphaRatios pulseWidth αp (bCount+1)
local notation "FoutMap" => terminalInstalledMap table₀ H₁ (fun x => terminalWeakReader (lastLift x)) (fun i x => terminalNamedAxis (lastLift x) i) invoice preHist terminalWidth αt strength
local notation "pull" i:arg => ((atlas.chart i).symm : CriticalEmbedding.E n → M)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- At these paid widths and projection doors the height certificate and
the block entrance apply to the literal terminal installed map. -/
theorem OriginalInstalledHeight.measured_embedded_start
    (correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg))
    (fullHeight : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
      (guard:=guard) (hg:=hg) (fun x => s • height x) cb db FoutMap terminalWidth αt := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := fullHeight
  obtain ⟨margin,closed⟩ := heightAt hdist
  have projected : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨smooth,closed,margin,?_,correction⟩
  rw [← projected]
  exact ⟨installed, len.symm ▸ (Nat.le_add_left 2 bCount)⟩


/-- At a true pulse field the angle, held operator and every one of the
residual columns of the named Gaussian packet agree with the installed
table. This equality holds for the full stress space. -/
theorem groupedNominalRow_at_pulse (pulse : M → Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm x) (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    {c : M} (chart : x∈(extChartAt IM c).source) :
    let mark : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let held := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let cols := SliceCoordinates.electedSliceColumn (f:=f) «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
      spray (materialRawDecode q) (fun v => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse v))
    let residual := originalFourierResidual «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark order basis tensor chart =
      chartNamedShape tensor chart (completePacketOperator order basis held residual) := by
  intro mark held cols residual
  have column (l : OldLine n) :
      materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l=cols l x := by
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 radius₁ B spray]
    have hpt : physicalPulseCoordinate (materialPulseInterval 4).2.1
        (sprayPulse lowerₚ upperₚ orderₚ (groupedUnitMark mark).1.2) =
        physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x) :=
      congrArg (physicalPulseCoordinate (materialPulseInterval 4).2.1)
        (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))
    have hfn : ∀ (t₁ t₂ : Pulse), t₁ = t₂ →
        SliceCoordinates.electedSliceColumn (f:=f) «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
          spray (materialRawDecode q) (fun _ => t₁) l x =
        SliceCoordinates.electedSliceColumn (f:=f) «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
          spray (materialRawDecode q) (fun _ => t₂) l x := by
      rintro _ _ rfl
      rfl
    have hbeta :
        SliceCoordinates.electedSliceColumn (f:=f) «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
          spray (materialRawDecode q) (fun _ => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x)) l x =
        cols l x := rfl
    exact (hfn _ _ hpt).trans hbeta
  have sameHeld :
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (sprayMark orderₚ (groupedUnitMark mark))).toLinearMap=held := by
    change nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
      (x, angle, sprayPulse lowerₚ upperₚ orderₚ (physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))) =
      nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x, angle, pulse x)
    rw [sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x)]
  have sameResidual :
      originalFourierResidual «D» raw z sf ds x (fun l =>
        (materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l).toLinearMap) angle=residual :=
    congrArg (fun columns => originalFourierResidual «D» raw z sf ds x columns angle)
      (funext fun l => congrArg (fun L : FourEnergy →L[ℝ] Nrm x => L.toLinearMap) (column l))
  apply congrArg (chartNamedShape tensor chart)
  exact congrArg₂ (completePacketOperator order basis) sameHeld sameResidual

private theorem fundedCarriedMainPacket_eq_carriedMainPacket
    {n N m : ℕ} {Reg Res Ord Ax Mode SiteT : Type*} [Fintype Reg]
    {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode (EuclideanSpace ℝ (Fin n)) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode SiteT (EuclideanSpace ℝ (Fin n)))
    (L : ∀ x, WithLp 2 (EuclideanSpace ℝ (Fin (m+1)) × W x) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (receive : Ax → Fin (m+1)) :
    fundedCarriedMainPacket T data L receive = carriedMainPacket T data L receive := by
  unfold fundedCarriedMainPacket carriedMainPacket
  congr 1

variable (selectedSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)

include rawSmooth b in
/-- Evaluate the purchased model on the exact Gaussian nominal row at a
positive-scale observation. Both coordinate bases come from its selected
polar seed. The incoming pulse uses the same widths and projection doors. -/
theorem purchased_polar_nominal_value
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1}) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let mark := registeredPhysicalPaidMark «D» raw x terminalWidth (speed x)
    originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y =
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy) := by
  intro x mark
  have eq₀ := groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (q:=q) (spray:=spray) speed x (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      terminalWidth x) names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  refine Eq.trans ?_ eq₀.symm
  have invEq : (pull i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun tab : PartialEquiv M Model => (tab.symm : Model→M)) preferred
  have rows := elected_packet_tensor_original
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength) (weight:=weight)
    (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh)
    (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields) (radii:=width) (slopes:=alphaRatios)
    (rp:=pulseWidth) (up:=αp) (gap:=doors) (names:=names) (S:=selectedSeeds.original a)
    (basis:=selectedSeeds.basis a) (same:=selectedSeeds.original_columns a)
    (horizontal:=selectedSeeds.horizontal_read a) (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray)
    (rotation:=materialRawDecode q) (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor rawSmooth solved.2.1 hs ranged marked b c center terminalWidth y hy
  apply ContinuousLinearMap.ext
  intro Q₀
  ext h
  have hfn : ∀ (inv₁ inv₂ : Model → M), inv₁ = inv₂ →
    (let point := fun v : Model => center+(terminalWidth:ℝ) • v
     let frame₁ := recipeTerminalFrame names innerData
       (fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc)
       inv₁ point
       (fun v => recipeCarriedAxes initialRef (selectedSeeds.original a) (stRun (bCount+1))
         (realize_carries innerData graphCols initialRef width alphaRatios pulseWidth αp graphColsValid doors (bCount+1))
         (inv₁ (point v)))
       (fun z₀ : M => pulseK innerData graphCols prior (z₀, (pulseWidth:ℝ)⁻¹ * (innerData).pulsePhase z₀))
     let packet₁ := fundedCarriedMainPacket (terminalFourierChartData table₀ inv₁)
       (terminalDebitChartData H₁ inv₁)
       (fun v => realizedTerminalSplit innerData f u physicalHeight s place.smooth
         (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
         (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width alphaRatios pulseWidth αp doors (inv₁ v)) id
     terminalTensorStressRead tensor
       (frame₁.model strength point y + readTensor (frame₁.reader strength y)
         (packetAcceleration packet₁ center terminalWidth y)) Q₀ h) =
    (let point := fun v : Model => center+(terminalWidth:ℝ) • v
     let frame₂ := recipeTerminalFrame names innerData
       (fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc)
       inv₂ point
       (fun v => recipeCarriedAxes initialRef (selectedSeeds.original a) (stRun (bCount+1))
         (realize_carries innerData graphCols initialRef width alphaRatios pulseWidth αp graphColsValid doors (bCount+1))
         (inv₂ (point v)))
       (fun z₀ : M => pulseK innerData graphCols prior (z₀, (pulseWidth:ℝ)⁻¹ * (innerData).pulsePhase z₀))
     let packet₂ := carriedMainPacket (terminalFourierChartData table₀ inv₂)
       (terminalDebitChartData H₁ inv₂)
       (fun v => realizedTerminalSplit innerData f u physicalHeight s place.smooth
         (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
         (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width alphaRatios pulseWidth αp doors (inv₂ v)) id
     terminalTensorStressRead tensor
       (frame₂.model strength point y + readTensor (frame₂.reader strength y)
         (packetAcceleration packet₂ center terminalWidth y)) Q₀ h) := by
    rintro inv₁ _ rfl
    dsimp only
    rw [fundedCarriedMainPacket_eq_carriedMainPacket]
  exact (hfn (pull i) (extChartAt IM c).symm invEq).trans (rows Q₀ h)


include rawSmooth in
/-- Each model value of the funded history is realized on a compact grouped
core. The material tensor, chosen normal basis and full output are the ones
in the terminal chart of the history at this observation. -/
theorem purchased_polar_grouped_value
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let mark := registeredPhysicalPaidMark «D» raw x terminalWidth (speed x)
    let model := originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y
    let nominal := fun (k : PaidMark n M lowerₚ upperₚ) (atX : k.1=x) =>
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) k names
        (selectedSeeds.basis a k.1) tensor (atX.symm ▸ (show x ∈ (extChartAt IM c).source from (extChartAt IM c).map_target hy))
    ∃ (j : T.ids) (v : HeldChartMark Model (n/20)) (atMark : T.decode j v=mark),
      v∈T.K j ∧ model=nominal (T.decode j v) (congrArg Prod.fst atMark) ∧ Surjective model := by
  classical
  intro x mark model nominal
  obtain ⟨seed₀,rep⟩ := nativeClosedAngleMark_onto mark
  obtain ⟨j,sector⟩ := T.covering seed₀
  have hK := interior_subset sector
  let v := nativeLiftCoordinates (I:=IM) (T.center j:M) seed₀
  have member : v∈T.K j := ⟨seed₀,hK,rfl⟩
  have decoder : T.decode j v=mark :=
    (nativeLiftDecode_coordinates (I:=IM) (T.center j:M) j.val.2.2 seed₀ (T.source j seed₀ hK)).trans rep
  have modelEq : model=nominal mark rfl := purchased_polar_nominal_value
    (b:=b) (rawSmooth:=rawSmooth) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (selectedSeeds:=selectedSeeds) (terminalWidth:=terminalWidth) i c a preferred tensor center y
    hy solved hs ranged marked
  have onto : Surjective (nominal mark rfl) := groupedNominalRow_surjective
    (spray:=spray) imm rad geom groups mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  have same (k : PaidMark n M lowerₚ upperₚ) (hk : k=mark) :
      model=nominal k (congrArg Prod.fst hk) := by
    subst k
    exact modelEq
  exact ⟨j,v,decoder,member,same _ decoder,modelEq.symm ▸ onto⟩


variable (fixedSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)

include rawSmooth b in
/-- The full physical model agrees on a neighborhood with one fixed
grouped chart composed with the true smooth lifted mark. The derivative
is the full material derivative, including the changing pulse and basis. -/
theorem purchased_polar_grouped_germ
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1}) :
    let point := fun v : Model => (extChartAt IM c).symm (center+(terminalWidth:ℝ) • v)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (speed (point v))
    let model := originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=fixedSeeds) (terminalWidth:=terminalWidth) tensor i a center
    ∃ (j : T.ids) (t : Model → HeldChartMark Model (n/20)),
      let nominal := groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
        (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        T j names (fixedSeeds.basis a) tensor c
      t y∈T.K j ∧ T.decode j (t y)=mark y ∧ ContDiffAt ℝ ∞ t y ∧
        (∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v) ∧
        model=ᶠ[𝓝 y] nominal ∘ t ∧ fderiv ℝ model y=fderiv ℝ (nominal ∘ t) y := by
  classical
  intro point mark model
  have invEq : (pull i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun tab : PartialEquiv M Model => (tab.symm : Model→M)) preferred
  have inChart : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target := by
    simpa only [←preferred] using hy
  obtain ⟨j,t,inK,dec,regular,_,_,«near»⟩ := smooth_terminal_grouped_coordinates
    (width:=width) (pulseWidth:=pulseWidth) (hh:=hh) (place:=place) (rawSmooth:=rawSmooth) (doors:=doors) (terminalWidth:=terminalWidth)
    (atlas:=atlas) T solved i center y inChart
  refine ⟨j,t,?_⟩
  intro nominal
  have actual : T.decode j (t y)=mark y := by simpa only [point,mark,invEq] using dec
  have nearby : ∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v := by
    simpa only [point,mark,invEq] using «near»
  have inTarget : ∀ᶠ v in 𝓝 y,center+(terminalWidth:ℝ) • v∈(extChartAt IM c).target :=
    (continuous_const.add (continuous_id.const_smul (terminalWidth:ℝ))).continuousAt
      ((isOpen_extChartAt_target (I:=IM) c).mem_nhds hy)
  have same : model=ᶠ[𝓝 y] nominal ∘ t := by
    filter_upwards [nearby,inTarget] with v hv hTarget
    have read := purchased_polar_nominal_value
      (b:=b) (rawSmooth:=rawSmooth) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (selectedSeeds:=fixedSeeds) (terminalWidth:=terminalWidth)
      i c a preferred tensor center v hTarget solved hs ranged marked
    have hsource : (mark v).1∈(extChartAt IM c).source := (extChartAt IM c).map_target hTarget
    change model v=groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      T j names (fixedSeeds.basis a) tensor c (t v)
    unfold groupedSectorNominal
    rw [hv.2.2]
    simp only [hsource, ↓reduceDIte]
    exact read
  exact ⟨inK,actual,regular,nearby,same,same.fderiv_eq⟩


end ChainADependentFromCore

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
