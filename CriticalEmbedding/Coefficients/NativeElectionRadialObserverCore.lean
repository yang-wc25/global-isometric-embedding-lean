import CriticalEmbedding.Coefficients.NativeElectionRadialMomentCore
import CriticalEmbedding.Coefficients.NativeChargedPrimaryReceivers

/-! Independent canonical radial observer & primary-return leaf extracted from
`NativeElectionContinuousStages.lean`. Exports `observer_estimate` and
`primary_return_on_registered_atoms` directly on top of
`NativeElectionRadialMomentCore` and `NativeChargedPrimaryReceivers`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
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
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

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

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

section CanonicalRadialMomentPrices

open scoped NNReal
open Module SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline
  _root_.CriticalEmbedding.Endpoint GaussianPrimary Convergence.Smoothing Installation.TerminalShapeBudget
  Correction.Phase1 MeasureTheory Metric

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}

local notation "originalMomentMarks" i:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)

variable {canonicalBook:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g)
    (spray:=spray) (fields:=fields) j₀ basis₀ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ _ k=>nativeSamplingUnitBall k) r}
  {bank:canonicalBook.Anchors δ₁ δpos δsmall}

private theorem inspect_z_types
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition (H := fun i => originalMomentMarks i)
      (law := constRadialLaw (fun i => originalMomentMarks i))
      (body := constRadialBody (fun i => originalMomentMarks i)) R)
    (order p:ℕ) (scalar:ℝ) (i:↥E₀.labels)
    (pt:(E₀.equation (H := fun i => originalMomentMarks i)
      (law := constRadialLaw (fun i => originalMomentMarks i))
      (body := constRadialBody (fun i => originalMomentMarks i)) R i).domain) (k:Fin (p+1)) : True := by
  let intFn := (E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i
  have htrace : True := by
    clear * - pt intFn
    set_option pp.proofs false in
    set_option pp.explicit true in
    set_option pp.notation false in
    trace_state
    trivial
  let _testEta := intFn ⟨pt.1, pt.2⟩
  trivial

theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.observer_estimate
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition (H := fun i => originalMomentMarks i)
      (law := constRadialLaw (fun i => originalMomentMarks i))
      (body := constRadialBody (fun i => originalMomentMarks i)) R) (order p J slots:ℕ) (fit:p≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (bank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*h^par.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,∀pt:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑ k : Fin (p+1), (Real.sqrt (h^x))^k.val*((E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i pt)
        ((G.labels pt a).1) ((G.labels pt a).2))
    (within:Real.sqrt (h^x)≤(w:ℝ)) (step:{s:ℝ//0<s}) (fine:(step:ℝ)≤Real.sqrt (h^x))
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:«ι»,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ)) :
    let wd:=Real.sqrt (h^x)
    let δobs:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p scalar par band i wd step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀o:«ι»,let ob:=site.chart o
      let sample:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p scalar par band i wd step ob z
      WeightedJetBound (observer stage) δobs (CenteredGaussianMenu.sourceInterior site o)
        (sample-grid) (εobs*h^(9/8:ℝ)) := by
  classical
  let count:=∑o:«ι»,Fintype.card (bank.Label o true)
  have coords (i:↥E₀.labels) :=
    inventory.2.1 _ (counted i.val) (fun j=>arity i j+1)
      (fun j=>(congrFun (layout i).symm j).le.trans (OriginalRadialRoomTrace.arity_le (anchors:=bank) (trace i.val) j))
  have charged (i:↥E₀.labels) (k:ℕ) (hk:k≤observer stage) :=
    inventory.2.2.2 stage (own i.val) site i.val (r*h^par.β) (R i.val) (trace i.val)
      (fun _ _=>Subset.rfl) k hk
  have rad:0≤r*h^par.β:=mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg hp.le _)
  have output:=E₀.radial_site_moment_observer_error R order p (observer stage) J (degree stage) slots count fit scalar par band hp
    rate value mass (angleCost stage) coord positive rad (fun i=>counted i.val)
    (fun i=>(values i.val).1) (fun i=>(values i.val).2.1)
    (fun i=>(values i.val).2.2.1) (fun i a=>(values i.val).2.2.2 a)
    arity layout charged inventory.1 (fun i=>(coords i).1) (fun i=>(coords i).2)
    w bumps siteSmall step within one fine admitted fees (fun i a k hk=>sources k (hk.trans fit) i a)
    (fun i a z=>by rw [E₀.actualStrength_eq R order p scalar i a _ z]; exact floor i a z) packets
  dsimp only
  intro o
  have bound:=output o
  refine ⟨bound.1,?_⟩
  intro k hk z hz
  apply (bound.2 k hk z hz).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rad _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p
    (observer stage) (degree stage) count rate value (2*par.β/x) mass (angleCost stage) coord
    positive (physical_band_radius par band).1 fees≤_
  unfold physicalMomentPairFee
  rcases band with eq|eq <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The full physical and placed-strain errors for the actual registered nodal diagonal. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.primary_return_on_registered_atoms
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition (H := fun i => originalMomentMarks i)
      (law := constRadialLaw (fun i => originalMomentMarks i))
      (body := constRadialBody (fun i => originalMomentMarks i)) R) (order p J slots:ℕ) (shape:observer stage+p+5≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (bank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*h^par.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,∀pt:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑ k : Fin (p+1), (Real.sqrt (h^x))^k.val*((E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i pt)
        ((G.labels pt a).1) ((G.labels pt a).2))
    (within:Real.sqrt (h^x)≤(w:ℝ)) (step:{s:ℝ//0<s}) (mesh:(step:ℝ)=Real.sqrt (h^x)*h^par.β)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:«ι»,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ))
    (joint:ℝ) (gaussian:∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J w Z joint)
    (massOne:1≤mass) (hOne:h≤1)
    (scale:(w:ℝ)=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128)
    (charts:∀i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (spatial:let count:=∑i:«ι»,Fintype.card (bank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p (observer stage) count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p (observer stage) (fixedPrimaryMeshOrder par p) count par
        mass joint rate value positive (fun k=>(fees k).2)
      (cont+2*grid)*(Real.sqrt (h^x)/(w:ℝ))^(p+1)≤εobs*h^(9/8:ℝ)) :
    let d:=Real.sqrt (h^x)
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p scalar par band i d step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀o:«ι»,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
      ∀z∈site.obs o,∀k≤observer stage,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((2*εobs*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((εobs*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  let count:=∑i:«ι»,Fintype.card (bank.Label i true)
  let geometry:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let orderMesh:=fixedPrimaryMeshOrder par p
  let cont:=physicalPositivePrimaryPairFee site.atlas geometry p (observer stage) count par mass joint rate
    value positive (fun j=>(fees j).2)
  let grid:=physicalFrozenGridPairFee site.atlas geometry p (observer stage) orderMesh count par
    mass joint rate value positive (fun j=>(fees j).2)
  let material:=(d/(w:ℝ))^(p+1)
  let lattice:=((step:ℝ)/d)^orderMesh
  have gridPos:0≤grid:=zero_le_one.trans (le_max_left _ _)
  have contPos:0≤cont:=zero_le_one.trans (le_max_left _ _)
  have first:(cont+2*grid)*(d/((1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128))^(p+1)
      ≤εobs*h^(9/8:ℝ):=by rw [←scale]; exact spatial
  have costs:=fixed_primary_spatial_budget par p cont grid εobs gridPos hp hOne band first
  dsimp only at costs
  rw [←scale,←mesh] at costs
  have fine:(step:ℝ)≤d:=costs.2.1
  have both:material*cont+(material+lattice)*grid≤εobs*h^(9/8:ℝ):=costs.2.2.2
  have matPos:0≤material:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
  have meshPos:0≤lattice:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
  have left:(material+lattice)*grid+εobs*h^(9/8:ℝ)≤2*εobs*h^(9/8:ℝ):=by
    nlinarith only [both,mul_nonneg matPos contPos]
  have right:cont*material≤εobs*h^(9/8:ℝ):=by
    nlinarith only [both,mul_nonneg (add_nonneg matPos meshPos) gridPos]
  have fit:p≤J:=by omega
  have angle:=inventory.observer_estimate (bank:=bank) par hp E₀ order p J slots fit scalar rate value mass
    positive εobs fees counted trace values w bumps siteSmall one sources x band admitted floor within
    step fine arity layout packets reserve
  have components:=E₀.charged_grid_component_jets_of_site_atoms R order p (observer stage) J orderMesh
    shape scalar count (fun i=>counted i.val) (fun i=>(values i.val).1) par band hp rate value positive
    (fun i=>(values i.val).2.1) w one bumps siteSmall mass joint massOne (fun j=>(fees j).2) step
    (2*εobs) εobs (εobs*h^(9/8:ℝ)) left right (fun i=>(values i.val).2.2.1)
    (fun i a=>(values i.val).2.2.2 a) gaussian (fun i j hj=>sources j (hj.trans fit) i)
    admitted within fine floor atoms
  have obs (o:«ι»):site.obs o⊆CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charts cover o
  have jets:=components (fun o z hz k hk=>(angle o).2 k hk z (obs o hz))
  intro o ob physical sampled leading z hz k hk u v
  exact jets o z hz (obs o hz) k hk u v

end CanonicalRadialMomentPrices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
