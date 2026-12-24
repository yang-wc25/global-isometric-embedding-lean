import CriticalEmbedding.Coefficients.NativeMeasuredHaarMenuData
import CriticalEmbedding.Coefficients.NativeMeasuredHaarPriceCore
import CriticalEmbedding.Coefficients.NativeMeasuredHaarRatio
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredReadings
import CriticalEmbedding.Coefficients.NativeRegisteredAngularRadial
import CriticalEmbedding.Coefficients.NativePlacedFiniteMaterialTables
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges

/-!
# Decoupled Registered Address Pairs (`NativeElectionRegisteredAddressPairs`)

Clean zero-blocker slice of `section RegisteredAddressPairs` extracted from
`NativeElectionAnchorPrices.lean` (6 public declarations, zero overlap with
`NativeMeasuredRadialTraceData`, zero dependence on `NativeMeasuredAnchoredStressTests`,
`WeakMaterialQuote`, `NativeMeasuredAnchoredQuotePrograms`, or `NativeElectionSignedHistory`):
1. `OriginalTerminalTemplates.Address.directionAt`
2. `OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet`
3. `registered_address_continuous`
4. `OriginalTerminalTemplates.addressed_radial_pair_price`
5. `OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.registered_ordinary_price`
6. `OriginalTerminalTemplates.registered_mixed_sheet_cost`
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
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

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Continuation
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
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _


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

variable («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code g weight weak fields}
variable {B spray q}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)

section RegisteredAddressPairs

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))
local notation "registeredValues" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
local notation "registeredDerivatives" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)

/-- The angular covector of the actual addressed native sheet, before
multiplication by its independently sampled radial coordinate. -/
def OriginalTerminalTemplates.Address.directionAt {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (radius:ℝ) (u:NativeMarkSource 96 (a.haarArity (registry:=book))) :
    StrongDual ℝ Model :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  (T.source a.center.val).chart (1,cell.angle (rawAt,cell.sectionPoint rawAt+radius • u))

/-- Reindex the actual radial sheet into the live cell that controls the
complete material row on the entire selected window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius)
    (registered:menu.RegisteredRawWindow anchors hx stamp kernel frames) (j:Fin P.count) :
    let l:anchors.Label i true:=(menu.index j).val
    let fz:=anchors.frozen l
    ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions RegisteredOutput,
      ∃ member:observer∈(anchors.family i true l.1).window l.2,
      let live:=anchors.matched l observer member
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃ read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐnativeRadialBody K,
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
          (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈P.window,let rawAt:=frozen_mean_jet N₁ (fz.mark,fz.action) z
          Surjective rawAt.2.1 ∧ _root_.Dist.dist rawAt ((live.mark,live.action),live.nominalJetPair book)<r ∧
          ∀t,let draw:=nativeRadialSourceSplit _ (read t).val
            draw.2=(nativeRadialSourceSplit _ t.val).2 ∧
            live.directionAt (book:=book) rawAt P.samplingRadius draw.1=
              fz.directionAt (book:=book) rawAt P.samplingRadius
                (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val) := by
  intro l fz
  obtain ⟨observer,member,close⟩:=registered j
  obtain ⟨read,law,split⟩:=menu.radial_source_angle anchors hx stamp kernel frames j
  refine ⟨observer,member,read,law,?_⟩
  intro z hz rawAt
  refine ⟨N₁.onto z (P.inDomain hz),close z hz,?_⟩
  intro t draw
  exact ⟨congrArg Prod.snd (split t),congrArg (fz.directionAt (book:=book) rawAt P.samplingRadius)
    (congrArg Prod.fst (split t))⟩


private theorem registered_address_membership {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r) :
    let T:=book.template i side a.room
    rawAt∈nativeRawCoverBody (outputOrbitShape (a.room.val.shape (registeredValues i)))
      (outputOrbitJet (a.room.val.jet (registeredDerivatives i))) (T.window a.center) r := by
  intro T
  let o:a.room.val.core ×ˢ orthogonalOutputActions RegisteredOutput:=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨stem,operators⟩:=max_lt_iff.mp close
  obtain ⟨row,deriv⟩:=max_lt_iff.mp operators
  exact ⟨o,a.selected,stem.le,by simpa only [dist_eq_norm] using row.le,
    by simpa only [dist_eq_norm] using deriv.le⟩

theorem registered_address_continuous {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (row:Surjective rawAt.2.1)
    (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (scale:radius∈Icc 0 r):
    ContinuousOn (a.directionAt (book:=book) rawAt radius)
      (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))) := by
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let take:=fun u:NativeMarkSource 96 (a.haarArity (registry:=book))=>
    (rawAt,cell.sectionPoint rawAt+radius • u)
  have cont:Continuous take:=continuous_const.prodMk (continuous_const.add (continuous_id.const_smul radius))
  obtain ⟨_,_,regular,_,fits⟩:=a.gaussian_guard_domain book
  have active:=fits rawAt ⟨row,close⟩ radius scale
  exact (T.source a.center.val).chart.continuous.comp_continuousOn
    (continuousOn_const.prodMk (regular.2.2.2.continuousOn.comp cont.continuousOn active))

/-- On two addressed cells the second quadratic test is pulled back
through its actual cotangent chart change. The Hessian floor is for the
same changed chart and the first cell's moving kernel basis. -/
theorem OriginalTerminalTemplates.addressed_radial_pair_price
    {i₁ i₂:«ι»} {s₁ s₂:Bool} (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
    (jet₁ jet₂:RegisteredJet) (sur₁:Surjective jet₁.2.1) (sur₂:Surjective jet₂.2.1)
    (close₁:_root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r)
    (close₂:_root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r)
    (β₀:Basis (Fin n) ℝ (StrongDual ℝ Model))
    (βrow:Basis (Fin n) ℝ ((book.template i₁ s₁ a.room).nominatedShape a.center).ker)
    (transport:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model)
    {κ coeffC smallTest:ℝ} {power:ℕ} (hκ:0<κ)
    (hessian:(book.template i₁ s₁ a.room).RegisteredHessianPrice a.center β₀ βrow
      (((book.template i₂ s₂ b.room).source b.center.val).chart.trans transport) κ)
    (quadratic:(book.template i₂ s₂ b.room).QuadraticCellPrice b.center coeffC smallTest power)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (dim:2≤n) (shift:StrongDual ℝ Model) (c₁ c₂:ℝ) {h₀ η ρ₀ radius gain:ℝ}
    (hp:0<h₀) (rp:0<ρ₀) (positive:0<radius) (small:radius≤r) (nn:0≤gain)
    (ha:ρ₀≤|c₁|) (hb:ρ₀≤|c₂|) (tested:h₀^(η/2)<smallTest) :
    let t₁:=book.template i₁ s₁ a.room
    let t₂:=book.template i₂ s₂ b.room
    let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let rows:=fun l=>rankQKernelGraph (t₁.nominatedShape a.center) jet₁.2.1 (βrow l)
    let detAt:=fun ξ=>(nativeRegisteredPencilMatrix j₀ β₀ rows ξ).det
    let α:=fun t:ℝ=>1+radius*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
    let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₂ |
      let x:=nativeRadialSourceSplit _ z.1.val
      let y:=nativeRadialSourceSplit _ z.2.val
      |detAt (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
        (α y.2*c₂) • transport (b.directionAt (book:=book) jet₂ radius y.1))|≤gain*ρ₀^n*h₀^η} ≤
      μ K*(ENNReal.ofReal ((radius^finrank ℝ (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*
        ENNReal.ofReal (coeffC*(h₀^(η/2))^((power:ℝ)⁻¹)))+
      (μ K*ν L₂)*ENNReal.ofReal (radius⁻¹^2*(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h₀^(η/(4*(n:ℝ)))) := by
  intro t₁ t₂ K L₂ μ ν rows detAt α law₁ law₂ rem
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have kc:IsCompact K:=compact _ _ _
  have lc:IsCompact L₂:=compact _ _ _
  let dir₁:=a.directionAt (book:=book) jet₁ radius
  let dir₂:=fun y=>transport (b.directionAt (book:=book) jet₂ radius y)
  have meas₁:Measurable (fun x:K=>dir₁ x.val):=(continuousOn_iff_continuous_restrict.mp
    (registered_address_continuous a jet₁ sur₁ close₁ radius ⟨positive.le,small⟩)).measurable
  have meas₂:Measurable (fun y:L₂=>dir₂ y.val):=transport.continuous.measurable.comp
    (continuousOn_iff_continuous_restrict.mp
      (registered_address_continuous b jet₂ sur₂ close₂ radius ⟨positive.le,small⟩)).measurable
  obtain ⟨u,hu,ru⟩:=(MeasurableEmbedding.subtype_coe kc.measurableSet).exists_measurable_extend
    meas₁ (fun _=>inferInstance)
  obtain ⟨v,hv,rv⟩:=(MeasurableEmbedding.subtype_coe lc.measurableSet).exists_measurable_extend
    meas₂ (fun _=>inferInstance)
  have one (x) (hx:x∈K):u x=dir₁ x:=congrFun ru ⟨x,hx⟩
  have two (x) (hx:x∈L₂):v x=dir₂ x:=congrFun rv ⟨x,hx⟩
  have input₁:=registered_address_membership a jet₁ close₁
  have input₂:=registered_address_membership b jet₂ close₂
  let chart₂:=((t₂.source b.center.val).chart.trans transport)
  have signed:=hessian jet₁ input₁
  have charge:=native_registered_mixed_sheet_price μ ν K L₂ kc lc j₀ β₀ rows
    (by simpa only [Fintype.card_fin] using dim) u v hu hv chart₂ shift c₁ c₂ hp rp positive
    small hκ nn ha hb tested
  have quadraticCharge (Q:QuadraticForm ℝ (StrongDual ℝ Model))
      (normed:homogeneousCoefficientNorm (Q.comp chart₂.toLinearMap)=1) (t:ℝ) (ht:0<t) (ht':t<smallTest) :
      ν {y∈L₂ | |Q (v y)|≤t}≤ENNReal.ofReal ((radius^finrank ℝ
        (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*ENNReal.ofReal (coeffC*t^((power:ℝ)⁻¹)) := by
    have actual:{y∈L₂ | |Q (v y)|≤t}={y∈L₂ | |(Q.comp transport.toLinearMap)
        (b.directionAt (book:=book) jet₂ radius y)|≤t} := by
      ext y
      constructor <;> rintro ⟨inside,h⟩ <;> refine ⟨inside,?_⟩
      · simpa only [two y inside] using h
      · simpa only [two y inside] using h
    rw [actual]
    exact quadratic jet₂ input₂ radius positive small (Q.comp transport.toLinearMap) normed t ht ht'
  have lower(x)(hx:x∈K):
      2*κ≤homogeneousCoefficientNorm ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ detAt) (u x)).toLinearMap₁₂).comp
        chart₂.toLinearMap):=by rw [one x hx];exact signed.2 radius positive.le small x hx
  have bound:=charge quadraticCharge lower
  simp only [Fintype.card_fin] at bound
  apply le_trans (le_of_eq _) bound
  congr 1
  ext z
  change |detAt _|≤_ ↔ |detAt _|≤_
  rw [one _ z.1.property.1,two _ z.2.property.1]

/-- The ordinary failure estimate is read from the very sheet used in
the positive moment rule. The new radial coordinate disappears under
the original angular marginal, while the other sheets keep their mass. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.registered_ordinary_price
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius) {demand:Model→StrongDual ℝ Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (haar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z₀:Model) (hz:z₀∈P.window) (atMetric:N₁.metric z₀=met)
    (j:Fin P.count) {k:ℕ} (arity:Fin k→ℕ) (l:Fin k)
    (read:nativeRadialBody (nativeSamplingUnitBall (arity l))→bodies i (P.sheet j) (P.arity j))
    (projected:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity l)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l))))) (P.sheetLaw j))
    (rate:radialMomentBody arity→ℝ)
    (same:∀θ,rate θ=P.fieldRatio j z₀ (read (radialMomentSheet arity l θ)))
    (ε₀:ℝ) (positive:0≤ε₀) (unit:ε₀≤1) :
    (radialMomentHaar arity).real (spectralFailure rate ε₀)≤
      (radialOtherSheetMass arity l).toReal*(anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure (P.sheetLaw j):=(compactMaterialHaar_spec _ _ (compact _ _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure anchors hx stamp kernel frames menu receipt haar compact
    z₀ hz j ε₀ positive unit
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z₀ atMetric] at original
  let B:=spectralFailure (P.fieldRatio j z₀) ε₀
  have source:(P.sheetLaw j).real B≤anchors.ordinaryRatioBudget*ε₀/P.samplingRadius:=by
    have price:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (zero_le_one.trans
      anchors.ordinaryRatioBudget_spec.1) positive) P.radius_pos.le)] at price
    exact price
  have pull:spectralFailure rate ε₀=(read ∘ radialMomentSheet arity l) ⁻¹' B:=by
    rw [funext same]
    rfl
  rw [pull]
  exact (radialMomentSheet_event_price arity l (P.sheetLaw j) read projected B).trans
    (mul_le_mul_of_nonneg_left source ENNReal.toReal_nonneg)





/-- All the determinants used by the two-sheet sublevel bound are
charged to the original finite book. The kernel basis is chosen once per
first cell, independently of the second cell, the frame and the amplitude. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>0,
      ∀(i₁ i₂:«ι») (s₁ s₂:Bool) (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
        (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀(jet₁ jet₂:RegisteredJet),Surjective jet₁.2.1→Surjective jet₂.2.1→
        _root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r →
        _root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r →
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let idx:Idx:=⟨i₁,s₁,a.room,a.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape a.center) jet₁.2.1 (rowBasis idx l)
        let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
        let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
        let radius:=r*h^par.β
        let α:=fun t:ℝ=>1+radius*(t+1/2)
        (law₁.prod law₂).real {z:nativeRadialBody K×nativeRadialBody L₂ |
          let x:=nativeRadialSourceSplit _ z.1.val
          let y:=nativeRadialSourceSplit _ z.2.val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
             (α y.2*c₂) • L (b.directionAt (book:=book) jet₂ radius y.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨C,ε₀,m,dᵥ,hC,hε,_,hm,hd,qbound⟩:=book.quadratic_sublevel_inventory haar windows
  obtain ⟨β,rowBasis,hessian⟩:=book.registered_hessian_transport_inventory windows
  have hn:0<n:=by omega
  refine ⟨ε₀,hε,m,dᵥ,hm,hd,?_⟩
  intro exponent
  refine ⟨lt_min (by positivity) (by positivity),β,rowBasis,?_⟩
  intro inverseBound gain hInv hGain
  obtain ⟨κ,hκ,pairs⟩:=hessian inverseBound hInv
  let dimension (u:Idx):ℕ:=finrank ℝ (NativeMarkSource 96 ((templ u).cell u.2.2.2).d)
  let mass (u:Idx):ℝ:=(laws u.1 ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩
    ((templ u).cell u.2.2.2).d).real (bodies u.1
      ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩ ((templ u).cell u.2.2.2).d)
  let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
  let factor:=(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)
  have remPos:0<rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN:0≤factor:=Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) hκ.le) _
  let cost (uv:Idx×Idx):ℝ:=(r^dimension uv.2)⁻¹*(mass uv.1*C)+r⁻¹^2*(mass uv.1*mass uv.2*factor)
  have costNN (uv:Idx×Idx):0≤cost uv:=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) (mul_nonneg ENNReal.toReal_nonneg hC.le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN))
  let fee:=1+∑uv:Idx×Idx,cost uv
  refine ⟨fee,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun uv _=>costNN uv)),?_⟩
  intro i₁ i₂ s₁ s₂ a b L hL jet₁ jet₂ sur₁ sur₂ close₁ close₂ stage par h hp one tested
    shift c₁ c₂ ρ₀ hρ ha hb idx rows K L₂ μ ν law₁ law₂ radius α
  let other:Idx:=⟨i₂,s₂,b.room,b.center⟩
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have mf:μ K≠∞:=(show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf:ν L₂≠∞:=(show IsCompact L₂ from compact _ _ _).measure_lt_top.ne
  have pos:0<radius:=mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small:radius≤r:=mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad:=qbound i₂ s₂ b.room b.center
  have dimBound:dimension other≤dᵥ:=by have hdim:=quad.1;change dimension other+1≤dᵥ at hdim;omega
  have raw:=book.addressed_radial_pair_price a b jet₁ jet₂ sur₁ sur₂ close₁ close₂
    (β idx) (rowBasis idx) L hκ (pairs idx other L hL) quad.2 haar compact spatial
    shift c₁ c₂ hp hρ pos small hGain ha hb tested
  have A:0≤mass idx*C:=mul_nonneg ENNReal.toReal_nonneg hC.le
  have B:0≤mass idx*mass other*factor:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN
  have analytic:=mixed_radial_sublevel_power hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    A B (min_le_left _ _) (min_le_right _ _)
  have finite₁:μ K*(ENNReal.ofReal ((radius^dimension other)⁻¹)*
      ENNReal.ofReal (C*(h^(par.η/2))^((m:ℝ)⁻¹)))≠∞:=ENNReal.mul_ne_top mf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have finite₂:μ K*ν L₂*ENNReal.ofReal (radius⁻¹^2*factor*h^(par.η/(4*(n:ℝ))))≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top mf nf) ENNReal.ofReal_ne_top
  have reduced:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite₁,finite₂⟩) raw
  rw [ENNReal.toReal_add finite₁ finite₂] at reduced
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg pos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) factorNN) (Real.rpow_nonneg hp.le _))] at reduced
  have major:cost (idx,other)≤fee:=by
    have bound:=Finset.single_le_sum (f:=cost) (fun x _=>costNN x) (Finset.mem_univ (idx,other))
    dsimp only [fee];linarith
  apply le_trans reduced
  apply le_trans _ (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg hp.le _))
  convert analytic using 1 <;> dsimp only [cost,mass,dimension,idx,other,factor,rem,radius,exponent] <;> ring


end RegisteredAddressPairs

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
