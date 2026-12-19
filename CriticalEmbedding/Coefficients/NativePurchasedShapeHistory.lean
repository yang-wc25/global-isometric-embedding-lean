import CriticalEmbedding.Coefficients.NativePurchasedMetricUnitsCore
import CriticalEmbedding.Coefficients.NativeOriginalAnalyticStarts
import CriticalEmbedding.Coefficients.NativeOriginalMaterialSpectralRoom
/-! All funded starts of one fixed elected trajectory carry the normal
columns and the terminal jet comparison at their original polar charts. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)
private local instance oldNorm (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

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

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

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
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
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
  exact ⟨installed,len.symm ▸ (by omega : 2≤bCount+2)⟩


/-- At a true pulse field the angle, held operator and every one of the
residual columns of the named Gaussian packet agree with the installed
table. This equality holds for the full stress space. -/
theorem groupedNominalRow_at_pulse (pulse : M → Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm x) (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    {c : M} (chart : x∈(extChartAt IM c).source) :
    let mark : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let held := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let cols := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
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
    simp only [groupedUnitMark,mark,sprayPulse_physicalPulseCoordinate] <;> rfl
  have sameHeld :
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (sprayMark orderₚ (groupedUnitMark mark))).toLinearMap=held := by
    exact congrArg (fun v : Icc lowerₚ upperₚ =>
      nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,angle,v))
      (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))
  have sameResidual :
      originalFourierResidual «D» raw z sf ds x (fun l =>
        (materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l).toLinearMap) angle=residual :=
    congrArg (fun columns => originalFourierResidual «D» raw z sf ds x columns angle)
      (funext fun l => congrArg (fun L : FourEnergy →L[ℝ] Nrm x => L.toLinearMap) (column l))
  apply congrArg (chartNamedShape tensor chart)
  change completePacketOperator order basis _ _ = _
  rw [sameHeld,sameResidual]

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
    originalPolarTerminalModel (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y =
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy) := by
  intro x mark
  have eq₀ := groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (q:=q) (spray:=spray) speed x (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      terminalWidth x) names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  rw [show groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark names
    (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)=_ from eq₀]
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
  simpa only [originalPolarTerminalModel,invEq] using rows Q₀ h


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
    let model := originalPolarTerminalModel (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y
    let nominal := fun (k : PaidMark n M lowerₚ upperₚ) (atX : k.1=x) =>
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) k names
        (selectedSeeds.basis a k.1) tensor (atX.symm ▸ (extChartAt IM c).map_target hy)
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
    (b:=b) (rawSmooth:=rawSmooth) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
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
    let model := originalPolarTerminalModel (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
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
    (hh:=hh) (place:=place) (rawSmooth:=rawSmooth) (doors:=doors) (terminalWidth:=terminalWidth)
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
      (b:=b) (rawSmooth:=rawSmooth) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (selectedSeeds:=fixedSeeds) (terminalWidth:=terminalWidth)
      i c a preferred tensor center v hTarget solved hs ranged marked
    have hsource : (mark v).1∈(extChartAt IM c).source := (extChartAt IM c).map_target hTarget
    change model v=groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      T j names (fixedSeeds.basis a) tensor c (t v)
    unfold groupedSectorNominal
    rw [hv.2.2]
    simpa only [dif_pos hsource] using read
  exact ⟨inK,actual,regular,nearby,same,same.fderiv_eq⟩


end ChainADependentFromCore

section PurchasedTerminalWidths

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
  obtain ⟨H,hH,r₁,hr₁,prefix⟩:=original_prefix_window_before_chart_grade U (recipe held)
    (fun i=>ph i.castSucc) (ph (Fin.last bCount)) J upper lower initPrice stages lo iniNN stNN
  obtain ⟨r₂,hr₂,s₂,hs₂,terminal⟩:=chartPrices hist
  refine ⟨H,hH,min r₁ r₂,lt_min hr₁ hr₂,s₂,hs₂,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl
  let bank:=criticalHistoryColumns «D» h₇ (col held u pl)
  let F:=criticalF u
  obtain ⟨bmax,hbmax,graph⟩:=prefix A τ t aSmall ht (under.trans (min_le_left _ _))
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
    Metric.closedBall_subset_ball (by dsimp only [K,Ω]; linarith [rooms.positive a.1])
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

section CanonicalMeasuredMaterial

open Module GlobalEmbedding.Upgrade SignedPencils SignedPencils.P03 SignedPencils.P04

/-- A horizontal start for the reserved metric supplies the reference used
in the complete measured material. The preferred atlas and the corrected
graph both retain the original height and its readout. -/
theorem original_metric_canonical_measured_starts
    (large : originalMeasuredThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec large).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              CanonicalGroupedMeasuredMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charted,responding,buffered⟩ :=
    original_metric_preferred_buffered_starts_of_horizontalStart
      (originalMeasuredThreshold_spec large).1 g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charted,responding,?_⟩
  exact BufferedGaussianMaterialData.canonical_grouped_material
    (hh:=hh) (atlas:=atlas) large unit smoothRef immRef U Nmin buffered

end CanonicalMeasuredMaterial


section PreferredMeasuredGaussian

open Module GlobalEmbedding.Upgrade SignedPencils SignedPencils.P03 SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- The finite signed Gaussian charts and the full terminal histories use
one fixed winning rotation. Their core sets are the actual cutoff bodies
in the preferred material atlas. -/
def PreferredMeasuredGaussianProgram
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=names)
                  (material:=tensor) tolerance shapeOrder

/-- Price the chart readers on both signs after choosing the winning
rotation only once. The price menu and the shape purchase are obtained
from the same order of the original program. -/
theorem BufferedMeasuredPencilProgram.preferred_gaussian_program
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (program : BufferedMeasuredPencilProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=names) (rawSmooth:=rawSmooth) (material:=tensor) imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=names) (rawSmooth:=rawSmooth) tensor chart charts imm := by
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,pick⟩ := program
  obtain ⟨q,hq,p,hp,_,regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ :=
    pick (fun _ => True) (Filter.Eventually.of_forall (fun _ => trivial))
      (Metric.ball 0 1) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rotation,
    unit,reads,pair,stable,signs,complex,?_⟩
  intro order
  obtain ⟨r,κ,cap,hr,hκ,hcap,rawRooms,history⟩ := menus order
  have onto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  have priced (sg : ℝ) (hs : sg=1 ∨ sg= -1) :=
    (rawRooms sg hs).with_original_reader_bound href (materialPulseInterval 4).2.1
      spray rawSmooth hsf hds hd solve.2.1 onto
  obtain ⟨plus,hplus,payPlus⟩ := priced 1 (Or.inl rfl)
  obtain ⟨minus,hminus,payMinus⟩ := priced (-1) (Or.inr rfl)
  let total := max plus minus
  have readers (sg : ℝ) (hs : sg=1 ∨ sg= -1) : FiniteGaussianReaderRooms b «D» raw z m
      ρ sf θ d ds ε δ C code g orderₚ radius₁ B imm q p sg order r κ cap total := by
    rcases hs with rfl | rfl
    · exact payPlus _ (le_max_left _ _)
    · exact payMinus _ (le_max_right _ _)
  have compact (i : «ι») := originalCutoffBody_compact atlas chart i (cut i)
  obtain ⟨geometry,positive,both⟩ :=
    finite_signed_chart_geometry tensor chart (originalCutoffBody atlas chart) inChart compact readers
  exact ⟨r,κ,cap,total,geometry,hr,hκ,hcap,hplus.trans_le (le_max_left _ _),positive,both,history⟩


/-- The named cutoffs, actual integer and grouped frames whose selected
Gaussian pulse buys both signed chart menus and every H7 tolerance. -/
def FundedPreferredGaussianFiber
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts.{_,0,0} «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            PreferredMeasuredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) tensor chart charts imm

/-- Keep the selected raw field and the integer table while passing the
same solved pulse, geometry, smooth flag switch and true scalar supports
to the preferred Gaussian program. -/
theorem FundedGroupedPencilFiber.preferred_gaussian_fiber
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=tensor)
      imm r Nmin f₀ hf₀ t old bank w region) :
    FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names)
      tensor chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,firsts,prices,?_⟩
  exact BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=«D») (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies)
    (atlas:=atlas) (names:=names) tensor chart charts href imm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solve geom program

/-- The actual row inventory, registered material tensor and preferred charts
are fixed before asking for a terminal tolerance. -/
def OriginalPreferredGaussianMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E Q)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
          (registeredMaterialTensor n) chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

/-- Put the code in the open unit ball of its own register. For every
positive target error the original integer can still be elected in any
prescribed neighborhood of the original coordinates. -/
theorem CanonicalGroupedMeasuredMaterial.preferred_gaussian_histories
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : CanonicalGroupedMeasuredMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas) :
    OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by

  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,pick⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  let region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ) := Metric.ball 0 1
  have positiveVolume : 0 < volume region :=
    measure_ball_pos volume (0 : Fin ((«D».beforePulse+1)*colors n) → ℝ) zero_lt_one
  exact FundedGroupedPencilFiber.preferred_gaussian_fiber (hh:=hh) (seed:=seed)
    (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n)
    chart charts href imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w region (pick region positiveVolume)

/-- Apply the charted signed Gaussian menus and their terminal histories to
the original reserved metric on the preferred reference atlas. -/
theorem original_metric_preferred_gaussian_histories
    (large : originalMeasuredThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec large).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalPreferredGaussianMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_canonical_measured_starts large g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact CanonicalGroupedMeasuredMaterial.preferred_gaussian_histories (hh:=hh) (atlas:=atlas)
    smoothRef immRef U Nmin (fun i : indices => (i:M)) charts measured

end PreferredMeasuredGaussian


section CriticalReadingMatrices

open Module SignedPencils.P04

local notation "matrixNames" => inventoryMeasuredRowNames «D»
local notation "criticalMark" x:arg angle:arg pulse:arg => ((x,angle,pulse x) : PaidMark n M lowerₚ upperₚ)
local notation "criticalColumns" pulse:arg => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ
  radius₁ B spray (materialRawDecode q) (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))

/-- The explicit matrix of the full original held and Fourier packet in the
registered coordinates of this observation. -/
def OriginalCriticalPacketRows
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) : Prop :=
    let mark := criticalMark x angle pulse
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let R := originalFourierResidual «D» raw z sf ds x (fun i => (criticalColumns pulse i x).toLinearMap) angle
    let full := completePacketOperator matrixNames frame G R
    let F := originalReadingMatrix co full
    let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
      frame (registeredMaterialTensor n) chart
    OriginalCompleteMatrixRows co matrixNames frame G R ∧
    F.rank=criticalDim n-n ∧ finrank ℝ F.mulVecLin.ker=n ∧
      (∀ Q : Old x,∀ i,F.mulVec (co Q) i=
        physical (originalChartTensorEquiv (registeredMaterialTensor n) chart Q) i) ∧
      ∃ lift : (Fin (criticalDim n-n)→ℝ) →L[ℝ] Old x,∃ price>0,
        (∀ v,F.mulVec (co (lift v))=v) ∧ ∀ v,‖lift v‖≤price*‖v‖

/-- At any pulse field evaluate the chosen complete nominal row in the
registered coordinates of the original stress. Its matrix has the
critical codimension, an n-dimensional kernel, and the same action as
the purchased chart on every original stress. -/
theorem ElectedPulseGeometry.complete_registered_rows
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) :
    OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart := by
  let mark := criticalMark x angle pulse
  let co := originalStressCoordinates b chart
  let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
  let R := originalFourierResidual «D» raw z sf ds x (fun i => (criticalColumns pulse i x).toLinearMap) angle
  let full := completePacketOperator matrixNames frame G R
  let F := originalReadingMatrix co full
  let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
    frame (registeredMaterialTensor n) chart

  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have same : R.domRestrict G.ker=
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q) mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      radius₁ B spray (materialRawDecode q) pulse x angle
  have hR : Surjective (R.domRestrict G.ker) := by
    rw [same]
    exact (rot.2.1 mark).2
  have rows := originalCompleteMatrixRows co matrixNames frame G R held.1 hR
  have total := rows.nullity
  change finrank ℝ F.mulVecLin.ker+((2*n-1)-n)=finrank ℝ G.ker at total
  rw [held.2.1] at total
  have chartRead : physical=chartNamedShape (registeredMaterialTensor n) chart full :=
    groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle matrixNames frame (registeredMaterialTensor n) chart
  refine ⟨rows,rows.rowRank,by omega,?_,?_⟩
  · intro Q i
    rw [chartRead]
    exact (congrFun (originalReadingMatrix_apply co full Q) i).trans
      (chartNamedShape_apply (registeredMaterialTensor n) chart full Q i).symm
  · obtain ⟨lift,price,positive,sectionEq,bound⟩ :=
      completePacketOperator_rightInverse matrixNames frame G R held.1 hR
    exact ⟨lift,price,positive,fun v => (originalReadingMatrix_apply co full (lift v)).trans (sectionEq v),bound⟩


/-- The actual Gaussian selection and finite signed rooms on the fixed
critical register. Matrix statements and all tolerances are properties
of this single selected rotation and spray. -/
def RegisteredPreferredGaussianProgram
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
              (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
              (src : x∈(extChartAt IM c).source),
              OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
                (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B') (q:=p) (spray:=live)
                pulse x angle frame src) ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g (registeredMaterialTensor n) chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=inventoryMeasuredRowNames «D»)
                  (material:=registeredMaterialTensor n) tolerance shapeOrder

theorem PreferredMeasuredGaussianProgram.registered_menus
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (source : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm) :
    RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩ := source
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,?_,menus⟩
  intro pulse x angle frame center hc
  exact ElectedPulseGeometry.complete_registered_rows (spray:=spray) imm rad geom rot
    pulse x angle frame hc



/-- The raw affine material, original integer and coupling carry both
registered matrices together with every price of their selected pulse. -/
def FundedRegisteredCriticalFiber
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts.{_,0,0} «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            (∀ (mark : PaidMark n M lowerₚ upperₚ) (c : M) (src : mark.1∈(extChartAt IM c).source),
              OriginalRegisteredGammaAt (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
                (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) mark src) ∧
            RegisteredPreferredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) chart charts imm

theorem FundedPreferredGaussianFiber.registered_candidate
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
      (registeredMaterialTensor n) chart charts imm r Nmin f₀ hf₀ t old bank w region) :
    FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
      chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,firsts,prices,?_,?_⟩
  · intro mark c src
    exact ElectedPulseGeometry.registered_gamma_rows (rawSmooth:=smoothRaw) r geom mark src
  · exact PreferredMeasuredGaussianProgram.registered_menus
      (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas)
      chart charts imm r geom program

/-- The original preferred atlas with its canonical material coordinates,
held matrix and full critical matrix at the winning Gaussian rotation. -/
def OriginalRegisteredCriticalMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E Q)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
          chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

theorem OriginalPreferredGaussianMaterial.registered_critical_material
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas chart charts) :
    OriginalRegisteredCriticalMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by
  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,chosen⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  exact FundedPreferredGaussianFiber.registered_candidate (hh:=hh) (seed:=seed)
    (atlas:=atlas) chart charts imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w (Metric.ball 0 1) chosen

/-- Choose the absolute dimension first, the prescribed metric and original
horizontal start next, and the raw material, coupling and rotation once. -/
theorem original_metric_registered_critical_starts
    (large : originalCriticalMeasurementThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec (originalCriticalMeasurementThreshold_spec large).1).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalRegisteredCriticalMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_preferred_gaussian_histories (originalCriticalMeasurementThreshold_spec large).1 g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact OriginalPreferredGaussianMaterial.registered_critical_material (hh:=hh) (atlas:=atlas)
    immRef U Nmin (fun i : indices => (i:M)) charts measured

end CriticalReadingMatrices


section RegisteredMetricUnits

open Module SignedPencils.P04


/-- The entire unit common kernel at the selected pulse is exactly the
Gram ellipsoid in the null space of its measured matrix. This also
produces a unit stress at each given material point. -/
theorem OriginalCriticalPacketRows.unit_kernel
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source)
    (rows : OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart) :
    let k : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
    let cols := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
      (materialRawDecode q) (fun y => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse y))
    let R := originalFourierResidual «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    let full := completePacketOperator (inventoryMeasuredRowNames «D») frame G R
    let A := originalReadingMatrix co full
    let gram := originalRegisteredMetricGram (g:=g) b x chart
    gram.PosDef ∧ (registeredUnitKernel A gram).Nonempty ∧
      (∀ v,v∈registeredUnitKernel A gram ↔
        (co.symm v∈G.ker ∧ co.symm v∈R.ker) ∧ stressMetricForm g x (co.symm v) (co.symm v)=1) ∧
      ∃ e : {Q : Old x // Q∈full.ker ∧ stressMetricForm g x Q Q=1} ≃ₜ registeredUnitKernel A gram,
        (∀ Q,(e Q).val=co Q.val) ∧ ∀ v,(e.symm v).val=co.symm v.val := by
  intro k co G cols R full A gram
  have dim : finrank ℝ A.mulVecLin.ker=n := rows.2.2.1
  have oldDim := (originalReadingMatrix_kernelEquiv co full).finrank_eq.symm.trans dim
  refine ⟨originalRegisteredMetricGram_positive (g:=g) b x chart,
    registeredUnitKernel_exists (g:=g) b x chart full (by rw [oldDim]; exact pos),?_,?_⟩
  · intro v
    have eq := registeredUnitKernel_mem co full (stressMetricCLM g x) v
    rw [show full.ker=G.ker⊓R.ker from completePacketOperator_ker _ _ _ _] at eq
    exact eq
  · exact ⟨registeredUnitKernelHomeomorph co full (stressMetricCLM g x),fun _ => rfl,fun _ => rfl⟩


/-- Forget the displayed matrices while retaining the finite signed rooms
and the entire terminal purchase of this same rotation. -/
theorem RegisteredPreferredGaussianProgram.to_preferred
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (source : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,_,menus⟩ := source
  exact ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩


end RegisteredMetricUnits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
