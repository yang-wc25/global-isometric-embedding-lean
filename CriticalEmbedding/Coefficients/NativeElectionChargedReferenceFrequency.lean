import CriticalEmbedding.Coefficients.NativeElectionRegisteredRoomCore
import CriticalEmbedding.Coefficients.NativeChargedLatticeLetters

/-! Independent leaf `NativeElectionChargedReferenceFrequency` extracted from
`NativeElectionContinuousStages.lean`. Proves
`OriginalRadialRoomTrace.charged_reference_frequency` directly from verified
`NativeElectionRegisteredRoomCore` and `NativeChargedLatticeLetters`, with zero
dependence on `NativeElectionAnchorPrices` or `NativeElectionRadialRoomTrace`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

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

section ChargedReferenceFrequency

open scoped NNReal
open Module SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline
  _root_.CriticalEmbedding.Endpoint GaussianPrimary Convergence.Smoothing Installation.TerminalShapeBudget
  Correction.Phase1 MeasureTheory Metric

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Compare one actual registered Gaussian phase with the ordinary sheet at
the first lattice point. Both sides use the same draw, radial factor and
sheet law as the determinant estimate. The early coefficient multiplies
the same two-center displacement used by the lattice entry. -/
theorem OriginalRadialRoomTrace.charged_reference_frequency
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {a:ℝ}
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
      (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) a xm}
    (E₀:ReachedGaussianPartition (law := fun i => nativeRadialLaws (laws i))
      (body := fun i => nativeRadialBodies (bodies i)) R)
    (o:«ι») (z:Model) (seen:z∈site.obs o) (i j:↥E₀.labels) (slot:Fin (R j.val).packet.count)
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R j.val) true)
    {c₁ c₂:Model} (w:{s:ℝ//0<s}) (small:(w:ℝ)≤1) {t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site (own i.val) (R i.val).center c₁ (w:ℝ) t₁ cut₁
      ((site.chart o).symm z))
    (second:ChargedLatticeLetterAt site (own j.val) (R j.val).center c₂ (w:ℝ) t₂ cut₂
      ((site.chart o).symm z))
    (center₁:c₁∈Metric.closedBall (R i.val).center (E₀.width i.val))
    (center₂:c₂∈Metric.closedBall (R j.val).center (E₀.width j.val))
    (wide:∀k:↥E₀.labels,8*(w:ℝ)≤E₀.width k.val) (step:t₁≤4*(w:ℝ))
    (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*(w:ℝ)) :
    let B:=chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let sheet:=trace.registered_sheet (anchors:=anchors) slot
    let ob:=site.chart o
    let e₁:=site.chart (own i.val)
    let e₂:=site.chart (own j.val)
    let ref:=e₂ (e₁.symm c₁)
    let raw:=frozen_mean_jet (R j.val).normal (sheet.frozen.mark,sheet.frozen.action) ref
    let C:=fderiv ℝ ((e₂:M→Model) ∘ (ob.symm:Model→M)) z
    let Z:=(fderiv ℝ ((e₂:M→Model) ∘ (e₁.symm:Model→M)) c₁).comp
      (fderiv ℝ ((e₁:M→Model) ∘ (ob.symm:Model→M)) z)
    ∀part reg cc supplied order (θ:(R j.val).packet.commonBody) (d:ℝ) (J:ℕ),1≤J→
    ∀rate value fee:ℝ,0≤fee→0≤value→(R j.val).packet.PolynomialGaussianBounds a rate value→
      (∀S⊆(R j.val).packet.window,(R j.val).packet.JointCoefficientPrice J w S fee)→
      let t:=nativeRadialSourceSplit _ (sheet.take ((R j.val).packet.key slot θ)).val
      let ξ:StrongDual ℝ Model:=(1+a*(t.2+1/2)) • sheet.live.directionAt (book:=book) raw a t.1
      let η:=((((R j.val).dividedGaussian part reg cc supplied order).menu slot).mark θ (d,c₂)).frequency
      ‖η.comp C-ξ.comp Z‖≤(fee*B+value*B^3)*((A*(t₁+cut₁)+t₂+cut₂)/(w:ℝ)) := by
  intro B sheet ob e₁ e₂ ref raw C Z part reg cc supplied order θ d J firstOrder rate value fee
    feeNN valueNN values joint t ξ η
  have Ann:0≤A:=zero_le_one.trans hA
  obtain ⟨_,_,_,inWindow,_,travel⟩:=
    ReachedGaussianPartition.charged_lattice_reference_window
      (law := fun i => nativeRadialLaws (laws i)) (body := fun i => nativeRadialBodies (bodies i))
      R E₀ (j := j) first second Ann compare collar fit (wide j)
  have active:=((E₀.buffer j.val).2 center₂).1
  obtain ⟨bpos,bound,drift,_⟩:=
    ReachedGaussianPartition.charged_reference_jacobians
      (law := fun i => nativeRadialLaws (laws i)) (body := fun i => nativeRadialBodies (bodies i))
      R E₀ o z seen i j first second center₁ wide step Ann compare collar fit
  have applyLaw:‖η.comp C-ξ.comp Z‖≤(fee/(w:ℝ)*_root_.Dist.dist c₂ ref)*‖C‖+value*‖C-Z‖:=
    (sheet.reference ref inWindow).2.2.2 part reg cc supplied order θ d w J firstOrder
      rate value fee values joint c₂ active C Z
  let length:=A*(t₁+cut₁)+t₂+cut₂
  have stepNN:0≤t₁+cut₁:=dist_nonneg.trans first.toLattice
  have otherNN:0≤t₂+cut₂:=dist_nonneg.trans second.toLattice
  have lengthLeg:t₁+cut₁≤length:=by
    have firstLe:=le_mul_of_one_le_left stepNN hA
    dsimp only [length]
    linarith only [firstLe,otherNN]
  have stepRatio:t₁+cut₁≤length/(w:ℝ):=(le_div_iff₀ w.property).mpr
    ((mul_le_of_le_one_right stepNN small).trans lengthLeg)
  have bnn:0≤B:=zero_le_one.trans bpos
  have moved:_root_.Dist.dist c₂ ref≤length:=by rw [dist_comm]; exact travel
  have term₁:(fee/(w:ℝ)*_root_.Dist.dist c₂ ref)*‖C‖≤(fee*B)*(length/(w:ℝ)):=by
    calc
      _≤(fee/(w:ℝ)*length)*B:=mul_le_mul
        (mul_le_mul_of_nonneg_left moved (div_nonneg feeNN w.property.le)) bound (norm_nonneg _)
        (mul_nonneg (div_nonneg feeNN w.property.le) (stepNN.trans lengthLeg))
      _=_:=by ring
  have term₂:value*‖C-Z‖≤(value*B^3)*(length/(w:ℝ)):=by
    calc
      _≤value*(B^3*(length/(w:ℝ))):=mul_le_mul_of_nonneg_left
        (drift.trans (mul_le_mul_of_nonneg_left stepRatio (pow_nonneg bnn _))) valueNN
      _=_:=by ring
  exact applyLaw.trans ((add_le_add term₁ term₂).trans_eq (add_mul _ _ _).symm)

end ChargedReferenceFrequency

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
