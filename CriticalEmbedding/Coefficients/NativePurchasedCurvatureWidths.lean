import CriticalEmbedding.Coefficients.NativePurchasedMetricUnitsCore
import CriticalEmbedding.Coefficients.NativeOriginalAnalyticStarts
import CriticalEmbedding.Coefficients.NativeMaterialTerminalPrices
/-! Purchased terminal curvature widths and fixed-collar purchases (Chain-B-independent). -/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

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

section PurchasedTerminalWidths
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
local notation "Fout" => terminalInstalledMap table₀ H₁ (fun x => terminalWeakReader (lastLift x)) (fun i x => terminalNamedAxis (lastLift x) i) invoice preHist terminalWidth αt strength
local notation "pull" i:arg => ((atlas.chart i).symm : CriticalEmbedding.E n → M)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]


/-- Complete divided jets of the installed physical map in its original
charts, including all the observations of each elected terminal center. -/
def InstalledReferenceCurvatureAt (order:ℕ) (early late:ℝ) : Prop :=
  ∀ i:«ι»,∀ center y:Model,y∈atlas.observationSet (fun _=>center) terminalWidth i →
    ∀ k≤order,‖αt⁻¹ • iteratedFDeriv ℝ (k+2)
      (nativePosition (Fout ∘ (pull i)) center terminalWidth) y‖≤early+1+(if k=0 then late else 1)

/-- Use exactly the funded starts stored in the measured quartic run. The
terminal bill precedes all held strengths and requests. Later prefix tables
supply a ratio ceiling and a Hessian price, and the responding graph
supplies a base ceiling. Only the Hessian retains the later prefix price. -/
theorem original_measured_reference_curvature_purchase_before_request (J:ℕ) (charge:ℝ) (cost:0≤charge)
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (solved:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initPrice stages:ℝ),0<lower → 0 ≤ initPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc (0:ℝ) 1 → τ≤rmax → (∀ j,t j∈Ioc (0:ℝ) 1) →
      ∀ (A fee η:ℝ),A∈Ioc (0:ℝ) 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∃ bmax>0,∀ (seeds:seedBank held u pl) (base:Installation.FiniteInstallationFamily.Scale) (width:Fin bCount→Installation.FiniteInstallationFamily.Scale)
        (p e:Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤bmax → (base:ℝ)≤1 →
        ∀ (radius L₀ α₀ axes:ℝ) (shapeOrder G:ℕ) (fund column oldBill:ℝ)
          (fees:«ι»→FundedShapeCaps),J+1≤G →
        MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          material radius L₀ α₀ axes initPrice shapeOrder G charge fund upper lower stages column oldBill
          hist fees held τ t A fee η u pl seeds base width p e →
        let seq₀:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
          width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
        ∀ doors₀:∀ j≤bCount,ProjectionDoor (n:=n) (seq₀ j).F (seq₀ (j+1)).F,
          InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early H := by
  classical
  obtain ⟨early,earlyPos,chartPrices⟩:=elected_original_atlas_terminal_price_before_history
    («D»:=«D») (seed:=seed) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (atlas₁:=atlas) (B₁:=B) (spr₁:=spray) (q₁:=q)
    (J+1) U charge cost rawSmooth hflag hd hsite
  refine ⟨early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initPrice stages lo iniNN stNN hist
  have ph:=contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨H,hH,r₁,hr₁,prefixWindow⟩:=original_prefix_window_before_chart_grade U (recipe held)
    (fun i=>ph i.castSucc) (ph (Fin.last bCount)) J upper lower initPrice stages lo iniNN stNN
  obtain ⟨r₂,hr₂,s₂,hs₂,terminal⟩:=chartPrices hist
  refine ⟨H,hH,min r₁ r₂,lt_min hr₁ hr₂,s₂,hs₂,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl
  let bank:=criticalHistoryColumns «D» h₇ (col held u pl)
  let F:=criticalF u
  obtain ⟨bmax,hbmax,graph⟩:=prefixWindow A τ t aSmall ht (under.trans (min_le_left _ _))
    rates bank F pl.graph_smooth
  refine ⟨bmax,hbmax,?_⟩
  intro seeds base width p e bsmall unitBase radius L₀ α₀ axes shapeOrder G fund column oldBill fees
    gradeOK measured seq₀ doors₀
  obtain ⟨payment,runDoors,_,_,_,_,_,err,ini,stagesAt,cap,_,_,starts,windows,_⟩:=measured.1
  have same:runDoors=doors₀:=Subsingleton.elim _ _
  subst runDoors
  intro i center y seen k hk
  obtain ⟨good,covered,_,_,old,_,whole,_⟩:=windows i center
  have visible:center+(e:ℝ) • y∈tsupport (atlas.cutoff i):=by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) center e) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have jets:=terminal i (ordRatio t) (pulseR t) (termR τ t) held _ _ _ rfl
    (original_window_lower_order good gradeOK) covered (under.trans (min_le_right _ _)) amp
  exact graph G gradeOK (installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁/4) err column base width p e bsmall unitBase ini stagesAt payment i center
    (Register n) _ (Fin bCount) (Fin 2) _ _ _ _ good rfl old _ _ whole early jets
    y visible (U.observes i visible) k hk


/-- Specialize the uniform purchase to an already supplied sequence of
requests. The earlier curvature bound is the same witness used by the
version quantified before all blocks and requests. -/
theorem original_measured_reference_curvature_purchase (J:ℕ) (charge:ℝ) (cost:0≤charge)
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (solved:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) :
    ∃ early>0,∀ (held upper lower initPrice stages:ℝ),0<lower → 0 ≤ initPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc (0:ℝ) 1 → τ≤rmax → (∀ j,t j∈Ioc (0:ℝ) 1) →
      ∀ (A fee η:ℝ),A∈Ioc (0:ℝ) 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∃ bmax>0,∀ (seeds:seedBank held u pl) (base:Installation.FiniteInstallationFamily.Scale) (width:Fin bCount→Installation.FiniteInstallationFamily.Scale)
        (p e:Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤bmax → (base:ℝ)≤1 →
        ∀ (radius L₀ α₀ axes:ℝ) (shapeOrder G:ℕ) (fund column oldBill:ℝ)
          (fees:«ι»→FundedShapeCaps),J+1≤G →
        MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
          (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
          material radius L₀ α₀ axes initPrice shapeOrder G charge fund upper lower stages column oldBill
          hist fees held τ t A fee η u pl seeds base width p e →
        let seq₀:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
          width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
        ∀ doors₀:∀ j≤bCount,ProjectionDoor (n:=n) (seq₀ j).F (seq₀ (j+1)).F,
          InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early H := by
  obtain ⟨early,positive,paid⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=material) J charge cost hflag hsite hd solved
  exact ⟨early,positive,paid blocks analytic hα guard hg⟩

/-- A purchased history retains its original graph, polar seeds and funded
starts, with the divided curvature bound on the same physical map. -/
def PricedQuarticTerminalHistoryWithCurvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late:ℝ) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
          let seq₁:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
            width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
          ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
            InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late

/-- Impose the curvature ceiling through the original base-width choice.
All comparisons are carried by the same widths and projection doors. -/
theorem PricedQuarticTerminalHistory.with_curvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late bmax:ℝ) (bpos:0<bmax)
    (history:PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl)
    (curvature:∀ (seeds:seedBank held u pl) (base:Installation.FiniteInstallationFamily.Scale) (width:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),
      (base:ℝ)≤bmax → (base:ℝ)≤1 →
      MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e →
      let seq₁:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
      ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
        InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
          (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late) :
    PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early late := by
  obtain ⟨seeds,last,lastPos,chooseBase⟩:=history
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,under,unit,lastBound,tables,width,p,e,ordinary,pulse,terminal,ratio,small,comparison,run⟩:=
    chooseBase (min desiredBound bmax) (lt_min boundPos bpos)
  refine ⟨base,under.trans (min_le_left _ _),unit,lastBound,tables,width,p,e,
    ordinary,pulse,terminal,ratio,small,comparison,run,?_⟩
  exact curvature seeds base width p e (under.trans (min_le_right _ _)) unit run

/-- The terminal curvature price is fixed before every request sequence.
The later choices of ratio, amplitude and base width attach that same
price to the full original terminal history. -/
theorem original_measured_reference_curvature_history_before_request
    (tensor:Fibre≃ₗ[ℝ]SymmetricSquare Model) (basis₀:Module.Basis (Fin n) ℝ Model)
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart:«ι»→M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (packetRadius:ℝ) (J:ℕ) (charge:ℝ) (cost:0≤charge) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initialPrice stages:ℝ),0<lower → 0 ≤ initialPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc (0:ℝ) 1 → τ≤rmax → (∀ j,t j∈Ioc (0:ℝ) 1) →
      ∀ (A fee η:ℝ),A∈Ioc (0:ℝ) 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∀ (radius L₀ α₀ axisPrice:ℝ) (shapeOrder G:ℕ) (fund column bill:ℝ)
        (fees:«ι»→FundedShapeCaps),J+1≤G →
      PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl →
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨early,positive,bought⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=tensor) J charge cost hflag hsite hd solve
  refine ⟨early,positive,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  obtain ⟨H,hH,rmax,hr,amax,ha,consume⟩:=
    bought blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  refine ⟨H,hH,rmax,hr,amax,ha,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK history
  obtain ⟨bmax,hbmax,atBase⟩:=consume τ t ht under rates A fee η aSmall amp u pl
  apply PricedQuarticTerminalHistory.with_curvature
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl J early H bmax hbmax history
  intro seeds base width p e small unit run
  exact atBase seeds base width p e small unit radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK run


/-- On a fixed original collar, pay the shape and two-column schedules
before choosing any held strength or request sequence. The supplied
history chooser is used with smaller ratio and amplitude ceilings, so
the transfer blocks, initial amplitude and reference data are retained. -/
theorem original_fixed_collar_terminal_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ),shapeOrder+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0<lower → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  classical
  let Idx:=↥rooms.centers
  let ec (a:Idx):=atlas.chart (rooms.chart a.1)
  let K (a:Idx):=Metric.closedBall ((ec a) a.1) (rooms.radius a.1/8)
  let Ω (a:Idx):=Metric.ball ((ec a) a.1) (rooms.radius a.1/4)
  have nested (a:Idx):K a⊆Ω a:=
    Metric.closedBall_subset_ball (show rooms.radius a.1/8 < rooms.radius a.1/4 by
      linarith only [rooms.positive a.1])
  have target (a:Idx):Ω a⊆(ec a).target:=by
    intro x hx
    have hr:=rooms.positive a.1
    have inside:=rooms.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a.1/4≤rooms.radius a.1 by linarith) hx))
    exact U.patch_target _ inside.1
  obtain ⟨minimum,oneMinimum,summer⟩:=exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) tensor rawSmooth ec (fun a=>atlas.smoothChart (rooms.chart a.1))
    shapeOrder shapePositive K Ω (fun _=>isCompact_closedBall _ _) (fun _=>Metric.isOpen_ball)
    nested target (fun _=>charge) (fun _=>radius) (fun _=>chargeNonnegative) (fun _=>radiusPositive)
  refine ⟨minimum,oneMinimum,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  let costs:=fun a:↥rooms.centers=>fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
    shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
  obtain ⟨tiny,htiny,late,hlate,shape⟩:=summer held large costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,columnFit,t₀,posT,aMax,posA,_,_,spend⟩:=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs axisPrice tiny late hx htiny hlate
  let valid (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  let outputPrice:=completePacketOutputBound bCount ((2*n-1)-n)
  let ratioPurchase:=original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _=>1)
    (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
    (fun i x=>(fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos packetPositive (by norm_num))
  have ratioPositive:0<ratioPurchase.choose:=ratioPurchase.choose_spec.1
  intro ratioCap ratioCapPos amplitudeCap amplitudeCapPos
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    chooseHistory (min ratioCap (min t₀ (ratioPurchase.choose/2)))
      (lt_min ratioCapPos (lt_min posT (half_pos ratioPositive)))
      (min amplitudeCap aMax) (lt_min amplitudeCapPos posA)
  have scheduleRatio:τ≤t₀:=under.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ratioSmall:τ<ratioPurchase.choose:=lt_of_le_of_lt
    (under.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self ratioPositive)
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  let initialAmplitude:=installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁
  have ampOne:initialAmplitude≤1:=
    (installedQuarticAmplitude_spec atlas blocks₁ analytic₁ hα₁ guard₁ hg₁).2.1.le
  have selected (old:ℝ) (bound:old≤τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)):=
    spend τ A initialAmplitude old t ⟨hτ.1,scheduleRatio⟩
      ⟨hA.1,(hA.2.le.trans ampUnder).trans (min_le_right _ _)⟩ ht ampOne bound
  have rate:τ*(2*(1+(2:ℝ))*axisPrice)≤1:=
    (selected (τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)) le_rfl).1
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalTightFeedbackHistory.spend_terminal
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl shapePositive enough hx hl hc hb
    (zero_lt_one.trans_le (oneMinimum.trans large)) hA.1 regular ranged outer layer
    hτ.2 tiny late reader threshold history ratioSmall shape columnFit rate
    (fun old bound=>(selected old bound).2)


/-- Choose the fixed collar's held threshold and curvature price before
all requests. Every later physical map is selected once from the supplied
history family, with its original funded widths and the same early price. -/
theorem original_fixed_collar_curvature_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder J:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ),shapeOrder+1≤G → J+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0 ≤ initialPrice → 0<lower → 0≤stages → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∃ H>0,
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨minimum,oneMinimum,payTerminal⟩:=original_fixed_collar_terminal_purchase
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius radiusPositive shapeOrder shapePositive charge chargeNonnegative regular ranged outer layer
  obtain ⟨early,earlyPos,payCurvature⟩:=original_measured_reference_curvature_history_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius J charge chargeNonnegative
  refine ⟨minimum,oneMinimum,early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough high held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hi hl hs hc hb hist fees chooseHistory
  have priced:=payTerminal blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  obtain ⟨H,hH,rmax,hr,amax,ha,curve⟩:=
    payCurvature blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages hl hi hs hist
  refine ⟨H,hH,?_⟩
  intro ratioCap ratioPositive amplitudeCap amplitudePositive
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    priced (min ratioCap rmax) (lt_min ratioPositive hr)
      (min amplitudeCap (min 1 amax)) (lt_min amplitudePositive (lt_min zero_lt_one ha))
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  have unitA:A≤1:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ampA:A≤amax:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have amp:A*termR τ t≤amax:=
    (mul_le_of_le_one_right hA.1.le ratioOne).trans ampA
  refine ⟨η,hη,u,pl,?_⟩
  exact curve τ t hτ (under.trans (min_le_right _ _)) ht A fee η ⟨hA.1,unitA⟩ amp u pl
    radius L₀ α₀ axisPrice shapeOrder G fund column bill fees high history



end PurchasedTerminalWidths

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
