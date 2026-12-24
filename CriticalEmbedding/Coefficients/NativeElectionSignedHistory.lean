import CriticalEmbedding.Coefficients.NativeElectionSmoothedHistory
import CriticalEmbedding.Coefficients.NativeElectionNormalMeanHistory
import CriticalEmbedding.Coefficients.NativeElectionQuarticEndpoint
import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeMeasuredTerminalRun

/-! Modular slice `NativeElectionSignedHistory` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open CriticalEmbedding.Endpoint.InvoicePrimitives SliceCoordinates

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

/-- Use the fiber norm of the prescribed Riemannian metric, matching `NativeEmbeddedInitialMetric` and `NativePurchasedPolarCore`. -/
private local instance (priority := 2100) embeddedRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
local notation "Site" => RetainedSite n («D».beforePulse + 1)
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "αt" => (A * rt)
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names

section SignedMetricHistory

open Module CriticalEmbedding.SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "signedShell" basis₀:arg chart:arg i:arg =>
  nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i)

/-- The metric start and every signed comparison state share one literal
terminal map. The fixed seed and last-width ceiling precede all requests
for a smaller base width. -/
def OriginalSignedMetricHistory
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (requireRank : Bool := false) : Prop :=
  0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
  ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ bound>(0:ℝ),
    ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u
        (A*totalRatio τ t) (installedQuarticAmplitude atlas blocks analytic guard hg) (blocks.block 0).grade base ∧
      ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),(∀ k,(width k:ℝ)≤base) ∧
        (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks analytic guard hg) ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks analytic guard hg / 4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalSignedIteration (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
              tensor basis₀ metric coords chart law support r analytic guard hg starts L₀ α₀ requireRank

include hh in
/-- Every smaller-width request keeps the same purchased seed and one
terminal map. Its embedded metric entrance and actual normal-mean
iteration are obtained from that map, with its original funded windows. -/
theorem OriginalSignedMetricHistory.normal_mean_starts
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (source : OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl true) :
    0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ bound>(0:ℝ),
      ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),(∀ k,(width k:ℝ)≤bound) ∧
        (p:ℝ)≤bound ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks analytic guard hg / 4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks) (names:=names) (rooms:=rooms)
              tensor basis₀ metric coords chart law support r analytic guard hg starts L₀ α₀ := by
  obtain ⟨μpos,μone,seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound boundPos
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,installed,first,savedCap,savedBound,starts,windows,nodes⟩ := buy bound boundPos
  refine ⟨width,p,e,(fun k => (widthBound k).trans within),pulseBound.trans within,
    terminalBound,ratio,terminalLast,runDoors,installed,savedCap,savedBound,starts,windows,?_⟩
  exact OriginalSignedIteration.normal_mean_iteration
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks) (names:=names) (rooms:=rooms)
    tensor basis₀ metric positive coords chart preferred law support r analytic guard hg starts
    L₀ α₀ installed.1 nodes

include hh in
/-- Spend the already selected absolute width once. The correction
entrance, retained height, reference windows and signed iteration all
come from the projection doors and starts of this same terminal run. -/
theorem PricedMeasuredTerminalHistory.signed_metric_history
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (q:=q) (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L₀ α₀ cap₂ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ)
    (charge fund upper lower stages column bill : ℝ) (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (heldLarge : 1≤held) (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol
      tol L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl := by
  obtain ⟨seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound positive
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run⟩ := buy bound positive
  obtain ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes⟩ :=
    MeasuredTerminalRun.signed_iteration_with_height
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis₀ metric coords href solve heldLarge rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance supports mass analytic hα guard hg
      L₀ α₀ cap₂ axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base μpos μone guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes⟩
  simpa only [originalMeasuredTerminalMap] using installed

include hh in
/-- The same terminal map carries its embedded metric start and full
physical row rank at every protected smoothed iteration state. The rank
allowance is paid before the common width; no frame or map is reselected. -/
theorem PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (q:=q) (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (q:=q) (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L₀ α₀ cap₂ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ)
    (charge fund upper lower stages column bill : ℝ) (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (heldLarge : 1≤held) (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol
      tol L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl true := by
  obtain ⟨seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound positive
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run⟩ := buy bound positive
  obtain ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes⟩ :=
    MeasuredTerminalRun.full_rank_signed_iteration
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis₀ metric coords href solve heldLarge rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance rankBought supports mass analytic hα guard hg
      L₀ α₀ cap₂ axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base μpos μone guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes⟩
  simpa only [originalMeasuredTerminalMap] using installed

/-- A single paid program yields arbitrary smaller terminal widths, while
the final map supplies the metric entrance and the full signed row geometry
for every protected correction state. All choices precede the amplitudes. -/
def OriginalFullRankMetricProgram
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (shapeOrder : ℕ) : Prop :=
  ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ roomPos : 0<room,room≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
    ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ→ℝ,∀ req : ∀ j,0<request j,
      let initial := weightInitialAllowance request mc
      let hp := weightInitialAllowance_pos req mcPos
      let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ regions : FundedPolarChartCover atlas collar (referencePolarPatch f),
      ∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ fund>(0:ℝ),∃ hist : «ι»→HistoryPrices,∃ fees : «ι»→FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
      ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>(0:ℝ),
      ∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M→Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
        OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
          (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
          tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
          hist fees held τ t A fee η u pl true

include hh in
/-- Consume the actual purchased width histories. The upper amplitude is
capped before selecting its value, so the same terminal amplitude is positive
and at most one without choosing a different graph or installation. -/
theorem MeasuredShapePurchase.full_rank_signed_metric_program
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (tolPos : 0<tol) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (q:=q) (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (q:=q) (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tol shapeOrder) :
    OriginalFullRankMetricProgram (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ metric coords chart law support r shapeOrder := by
  obtain ⟨_,cap₂,pos₂,one₂,early,L₀,α₀,radius,hL,hα,hr,unit,guarded,elect⟩ :=
    MeasuredShapePurchase.purchase_terminal_widths_observed (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol tolPos tol shapeOrder purchase
  refine ⟨L₀,α₀,radius,hL,hα,hr,unit,?_⟩
  intro room roomPos cap comparison velocity
  obtain ⟨chosen,quartic,mc,mcPos,metricPaid,atRequest⟩ := elect room roomPos cap comparison velocity
  refine ⟨chosen,quartic,mc,mcPos,metricPaid,?_⟩
  intro request req
  let initial := weightInitialAllowance request mc
  let hp := weightInitialAllowance_pos req mcPos
  let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨axis,haxis,initialPrice,hfirst,upper,lower,hl,stages,hstages,column,hcolumn,
    fund,hfund,hist,fees,bill,hbill,pick⟩ := atHeld held large
  refine ⟨fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,_,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick ratioCap hRatio (min amplitudeCap 1) (lt_min hAmplitude zero_lt_one)
  have maxOne : maxA≤1 := within.trans (min_le_right _ _)
  refine ⟨τ,hτ,below,t,ht,maxA,hmax,within.trans (min_le_left _ _),maxOne,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,paid⟩ := atA A hA
  have positiveRatio : 0<totalRatio τ t := by
    change 0<τ*(∏ i,t i)
    exact mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1)
  have unitRatio : totalRatio τ t≤1 := by
    change τ*(∏ i,t i)≤1
    exact (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2
  have μpos : 0<A*totalRatio τ t := mul_pos hA.1 positiveRatio
  have μone : A*totalRatio τ t≤1 :=
    (mul_le_of_le_one_right hA.1.le unitRatio).trans (hA.2.le.trans maxOne)
  refine ⟨η,hη,u,pl,?_⟩
  exact PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=chosen) (analytic:=initial) (hα:=hp) (guard:=room) (hg:=roomPos)
    (U:=collar) (names:=names) (rooms:=regions) tensor basis₀ metric coords href imm solve rangeχ
    marked rad geom rot hd hflag hsite smooth chart charts law support r tol fits book allowance
    rankBought supports mass hdist L₀ α₀ cap₂ axis initialPrice shapeOrder G charge fund upper lower
    stages column bill hist fees held τ t A fee η u pl (hmin.trans large) μpos μone (cap.trans guarded) early paid

open scoped Matrix.Norms.Elementwise

include hh in
/-- The original preferred Gaussian election supplies the orbit book, the
kernel recovery and full row rank at one common positive tolerance. Haar
measure and the compact unit sampling balls are fixed here, before any
terminal width or amplitude. No late normal frame is an extra input. -/
theorem PreferredMeasuredGaussianProgram.full_rank_metric_program
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v : Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ r>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
        OriginalFullRankMetricProgram (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
          (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
          (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
          tensor basis₀ metric coords chart
          (fun (i : «ι») (_ : nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B' p (fun h x => (fields.2.1 h x).2) (chart i) tensor g
            (originalCutoffBody atlas chart i)) (k : ℕ) => (volume : Measure (NativeMarkSource 96 k)))
          (fun (i : «ι») (_ : nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B' p (fun h x => (fields.2.1 h x).2) (chart i) tensor g
            (originalCutoffBody atlas chart i)) (k : ℕ) => nativeSamplingUnitBall k) r shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  obtain ⟨r,rPos,tol,tolPos,fits,book,allowance,rankBought⟩ :=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=live) (q:=p) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chart charts
      chartRooms geom fields.1 rawSmooth hd hflag hsite solve.2.1 metric positive coords
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ _ => inferInstance)
      (fun _ _ k => nativeSamplingUnitBall k) (fun _ _ k => nativeSamplingUnitBall_compact k)
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,?_⟩
  intro shapeOrder high
  exact MeasuredShapePurchase.full_rank_signed_metric_program
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names)
    tensor basis₀ metric coords href imm solve rangeχ marked rad geom rotation hd hflag hsite fields.1
    chart charts (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k => nativeSamplingUnitBall k) r tol tolPos fits book allowance rankBought
    (fun _ _ k => nativeSamplingUnitBall_compact k)
    (fun _ _ k => nativeSamplingUnitBall_pos k volume) hdist shapeOrder (purchase tol tolPos shapeOrder high)

include hh in
/-- The critical register fixes the material tensor, output names and
positive coordinate metric. The complete original matrix rows and the
signed metric histories are properties of the same returned rotation. -/
theorem RegisteredPreferredGaussianProgram.full_rank_metric_program
    (basis₀ : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
        (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
        (src : x∈(extChartAt IM c).source),
        OriginalCriticalPacketRows (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
          (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (B:=B') (q:=p) (spray:=live) pulse x angle frame src) ∧
      ∃ r>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
        OriginalFullRankMetricProgram (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
          (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
          (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
          (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) basis₀
          (registeredStressCoordinateMetric n) basis₀ chart
          (fun (i : «ι») (_ : nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B' p (fun h x => (fields.2.1 h x).2) (chart i) (registeredMaterialTensor n) g
            (originalCutoffBody atlas chart i)) (k : ℕ) => (volume : Measure (NativeMarkSource 96 k)))
          (fun (i : «ι») (_ : nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B' p (fun h x => (fields.2.1 h x).2) (chart i) (registeredMaterialTensor n) g
            (originalCutoffBody atlas chart i)) (k : ℕ) => nativeSamplingUnitBall k) r shapeOrder := by
  have preferred := RegisteredPreferredGaussianProgram.to_preferred
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) chart charts imm program
  obtain ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,menus⟩ :=
    PreferredMeasuredGaussianProgram.full_rank_metric_program
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n)
      basis₀ (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      basis₀ href imm solve rangeχ marked rad geom hd hflag hsite chart charts hdist preferred
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_,r,rPos,menus⟩
  intro pulse x angle frame center src
  exact ElectedPulseGeometry.complete_registered_rows (spray:=live) imm rad geom rotation
    pulse x angle frame src

end SignedMetricHistory

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
