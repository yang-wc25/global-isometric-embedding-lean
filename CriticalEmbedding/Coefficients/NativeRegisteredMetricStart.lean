import CriticalEmbedding.Coefficients.NativeOriginalInstalledCorrection
import CriticalEmbedding.Coefficients.NativeEmbeddedInitialMetric

/-! Extract the embedded start, both jet tables, and the original terminal
window readings from a single choice of widths. The full metric order is purchased on that
same graph before its zeroth-block entrance is read. Every measured
metric row retains the elected finer accuracy. -/

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) installedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev installedRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (installedRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev installedWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.PolarGap
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

/-- The mark used both as the Fourier clock and as the last donor strength. -/
private abbrev registeredTerminalPulse : M → Icc lowerₚ upperₚ := speed

/-- The terminal split of this very sequence of maps and doors. -/
private abbrev registeredTerminalLift :
    ∀ x : M, WithLp 2 (CriticalEmbedding.E (bCount+1) × Nrm x) →ₗᵢ[ℝ] Target :=
  lastLift

/-- The critical-dimensional map on the chosen graph, widths and doors. -/
abbrev registeredInstalledTerminal : M → Target :=
  let clock₀ := registeredTerminalPulse (hh:=hh) (place:=place)
    (width:=width) (pulseWidth:=pulseWidth) (doors:=doors)
  let lift₀ := registeredTerminalLift (hh:=hh) (place:=place)
    (width:=width) (pulseWidth:=pulseWidth) (doors:=doors)
  let data₀ := Th (fun x : M => physicalPulseCoordinate
    (And.left (And.right (materialPulseInterval 4))) (clock₀ x))
  let debit₀ := H₁
  let rates₀ := fundedHistoryStrength «D» χ strength (fun x => Subtype.val (clock₀ x))
  let invoice₀ := nativeFundedMaterials (N:=criticalDim n) (W:=fun x => Nrm x)
    «D» debit₀ z m raw rawSmooth ε ψ data₀ lift₀ paidPhase rates₀
  let pre₀ := historyMap (n:=n) innerData paid physical width α pulseWidth αp (bCount+1)
  terminalInstalledMap (n:=n) (N:=criticalDim n) (W:=fun x => Nrm x)
    (Donor:=Fin bCount) (Copy:=Fin 2) data₀ debit₀
    (fun x => fundedTerminalWeakReader (lift₀ x))
    (fun i x => fundedTerminalNamedAxis (lift₀ x) i) invoice₀ pre₀ terminalWidth αt strength

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
private abbrev installedFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "grade" => installedFirstOrder atlas blocks
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation:max "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t

local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)

/-- Use the fiber norm of the prescribed metric, just as in OriginalInstalledHeight. -/
private local instance (priority := 2100) embeddedRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

private theorem registered_terminal_slope {k : ℕ} {τ A : ℝ} {t : Fin k → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ j, t j ∈ Ioc (0:ℝ) 1) (hA : A ∈ Ioc (0:ℝ) 1) :
    0 < A * totalRatio τ t ∧ A * totalRatio τ t ≤ 1 := by
  have pos : 0 < ∏ j, t j := Finset.prod_pos fun j _ => (ht j).1
  have unit : (∏ j, t j) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  exact ⟨mul_pos hA.1 (mul_pos hτ.1 pos),
    (mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le unit).trans hτ.2)).trans hA.2⟩

variable {rawSmooth core copies blocks analytic hα guard hg U}

/-- The same projected height and the same entrance give the embedded
start at these particular terminal widths. No second history is chosen. -/
private theorem registered_embedded_at_width
    (geometry : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))
    (entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
      (guard:=guard) (hg:=hg) (fun x => s • height x) cb db
      (registeredInstalledTerminal (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)) terminalWidth (A*rt) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  obtain ⟨smooth,⟨installed,len,_,_⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨smooth,closed,margin,?_,entrance⟩
  rw [← exactHeight]
  exact ⟨installed,len.symm ▸ (by omega : 2≤bCount+2)⟩

/-- Keep all remaining charges at their actual widths. The embedded
entrance and the two tables below refer to the very same map that occurs
in every funded reference window. -/
theorem OriginalTightSeedHistoryWithAllRowsAtOrder.embedded_start
    {initialPrice : ℝ} {shapeOrder G : ℕ} {charge fund upper lower stages column bill : ℝ}
    {hist : «ι» → HistoryPrices} {fees : «ι» → FundedShapeCaps}
    {held τ : ℝ} {t : Fin («D».beforePulse+1) → ℝ} {A fee η : ℝ} {u : M → ReferenceAmbient n}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u}
    (current : grade ≤ G)
    (history : OriginalTightSeedHistoryWithAllRowsAtOrder
      (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (B:=B) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (g:=g) (g₀:=g₀)
      (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (f:=f) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
      (guard:=guard) (hg:=hg) U G initialPrice shapeOrder G charge fund upper lower stages column
      bill hist fees held τ t A fee η u pl)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ j, t j ∈ Ioc (0:ℝ) 1) (hA : A ∈ Ioc (0:ℝ) 1)
    {fine : ℕ → ℝ} (same : analytic = fine)
    (bound : ℝ) (positive : 0 < bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    0 < A*(termR τ t) ∧ A*(termR τ t) ≤ 1 ∧
    ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        let last := registeredInstalledTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (e:ℝ)≤bound ∧ (e:ℝ)≤1 ∧
        EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
          (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e (A*(termR τ t)) ∧
        (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
          ∀ j≤G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((e:ℝ)*(A*(termR τ t))) last
            (atlas.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude atlas blocks fine guard hg) ∧
        (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
          ∀ j : ℕ, 1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
            (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖≤1/2) ∧
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  obtain ⟨posSlope,unitSlope⟩ := registered_terminal_slope hτ ht hA
  obtain ⟨base,within,small,rawTable,width,p,e,prefixPaid,doors,measured,geometry,rows,rest⟩ :=
    history bound positive
  have entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) := by
    intro centers
    obtain ⟨narrow,jets,entered⟩ := measured centers
    exact ⟨narrow,fun i y hy k hk ↦ jets i y hy k (hk.trans current),entered⟩
  have amount : entry = installedQuarticAmplitude atlas blocks fine guard hg :=
    congrArg (fun r => installedQuarticAmplitude atlas blocks r guard hg) same
  refine ⟨posSlope,unitSlope,base,within,small,rawTable,width,p,e,prefixPaid,doors,
    prefixPaid.terminal_below_base.trans within,prefixPaid.terminal_below_base.trans small,
    ?_,?_,rows,entrance,geometry,rest⟩
  · exact registered_embedded_at_width (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) geometry entrance hd
  · intro centers i y hy j hj
    obtain ⟨_,jets,_⟩ := measured centers
    exact (jets i y hy j hj).trans amount.le

local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε


/-- Buy one metric limit before the block family. The slope is set before
the width bound. The two tables and the terminal windows keep their
actual common installation and all paid prices. -/
theorem elect_registered_metric_starts (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (metric : ℝ) (mpos : 0 < metric), metric ≤ 1/2 ∧ WeightMetricAllowance g atlas metric ∧
    ∀ blocks : PhysicalTransferBlocks atlas,
    let G := max (shapeOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    ∃ collar : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    ∀ (guard : ℝ) (hg : 0 < guard) (fine : ℕ → ℝ) (finePos : ∀ r, 0 < fine r),
    weightInitialAllowance fine metric = fine →
    let fineRequest := weightInitialAllowance fine metric
    let positive := weightInitialAllowance_pos finePos mpos
    let h := installedQuarticAmplitude atlas blocks fineRequest guard hg
    ∃ minimum≥(1:ℝ),∀ held≥minimum,
    ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
    ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
    ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
    ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
    ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
      let μ := A*(termR τ t)
      0 < μ ∧ μ ≤ 1 ∧
      ∀ bound > (0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u μ h (blocks.block 0).grade base ∧
      ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
        let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
        let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
          (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
        NativePrefixPayment collar (recipe held) bank₀ (criticalF u) (blocks.block 0).grade t τ (h/4) A base width p e ∧
        ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
          let last := registeredInstalledTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (e:ℝ)≤bound ∧ (e:ℝ)≤1 ∧
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=fineRequest) (hα:=positive)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ ∧
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j≤G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((e:ℝ)*μ) last
              (atlas.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude atlas blocks fine guard hg) ∧
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j : ℕ, 1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖≤1/2) ∧
          OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
            (analytic:=fineRequest) (hα:=positive) (guard:=guard) (hg:=hg) ∧
          OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
          ∃ err : ℝ,PrefixInitialData collar (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
            FixedPrefixChartPrices collar (recipe held) bank₀ (criticalF u) G t τ (h/4) A
              base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(h/4)/((bCount:ℝ)+2) ∧
            (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (collar.patch i) G width p
              (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
            ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
              FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
                (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
                (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
                i center (starts i center) shapeOrder (hist i) (fees i) bill := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  obtain ⟨metric,mpos,half,geometry,_⟩ := exists_prepaid_weight_geometry g atlas
  refine ⟨metric,mpos,half,geometry,?_⟩
  intro blocks G
  have current : (blocks.block 0).grade ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨collar,charge,chargePos,elect⟩ := elect_original_components_at_order
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) shapeOrder G current le_rfl refSmooth refImm regular ranged hsf hds
    hd outer layer (@firsts) hn hz solved prices
  refine ⟨collar,charge,chargePos,?_⟩
  intro guard hg fine finePos same fineRequest positive h
  obtain ⟨minimum,one,book⟩ := elect fineRequest positive guard hg metric geometry (min_le_right _ _)
  refine ⟨minimum,one,?_⟩
  intro held big
  obtain ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,rates⟩ :=
    book held big
  refine ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,within,t,ht,maxA,hmax,unit,fee,hfee,atAmplitude⟩ :=
    rates ratioCap ratioPos (min amplitudeCap 1) (lt_min ampPos zero_lt_one)
  have narrow : maxA ≤ 1 := unit.trans (min_le_right _ _)
  refine ⟨τ,hτ,within,t,ht,maxA,hmax,unit.trans (min_le_left _ _),narrow,fee,hfee,?_⟩
  intro A hA
  have unitA : A ∈ Ioc (0:ℝ) 1 := ⟨hA.1,hA.2.le.trans narrow⟩
  obtain ⟨η,hη,u,pl,history⟩ := atAmplitude A hA
  obtain ⟨slope,short⟩ := registered_terminal_slope hτ ht unitA
  refine ⟨η,hη,u,pl,slope,short,?_⟩
  intro bound widthPos
  exact (OriginalTightSeedHistoryWithAllRowsAtOrder.embedded_start
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (blocks:=blocks) (U:=collar) (pl:=pl)
    (analytic:=fineRequest) (hα:=positive) (guard:=guard) (hg:=hg)
    current history hτ ht unitA same bound widthPos distance).2.2

#print axioms elect_registered_metric_starts
#print axioms registeredInstalledTerminal
#print axioms OriginalTightSeedHistoryWithAllRowsAtOrder.embedded_start

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
