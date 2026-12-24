import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredStressTests
import CriticalEmbedding.Coefficients.NativeRegisteredAngularRadial
import CriticalEmbedding.Coefficients.NativePlacedFiniteMaterialTables
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges

/-!
# Decoupled Registered Address Pairs & Radial Room Trace (`NativeElectionRegisteredRoomTrace`)

Cleanly isolates `radialMaterialJointFee`, `section RegisteredAddressPairs`, `OriginalRadialRoomTrace`,
`OriginalRadialSheetReading`, `registered_room_pair_cost`, `registered_moment_word_cost`, and
`ordinary_moment_word_cost` from `NativeElectionAnchorPrices` / `NativeElectionRadialRoomTrace`.
Depends only on `NativeMeasuredAnchoredStressTests` (zero dependence on `WeakMaterialQuote`,
`NativeMeasuredAnchoredWeakQuotes`, `NativeMeasuredAnchoredQuotePrograms`, or `NativeElectionSignedHistory`),
preserving exact namespace `CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths` and bit-for-bit
identical public signatures.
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

def radialMaterialJointFee (n J:ℕ) (r value joint:ℝ) : ℝ :=
  (J.factorial:ℝ)*(radial_gaussian_joint_price_before_rooms n J r value).choose*
    (1+((J:ℝ)+1)*max (1+r) joint)^J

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

/-- The original opening, angular marginal and fixed material reference
belong to this elected radial room, including after the spatial partition. -/
def OriginalRadialRoomTrace
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (keepRegistration : Bool := false) : Prop :=
  ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
  ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
  ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
    MaterialEstimateWithRows keepRegistration
      (Nonempty (menu.WindowReceipt anchors hx stamp kernel frame
        ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart i) site.demand.val)))
      (menu.RegisteredRawWindow anchors hx stamp kernel frame ∧ Convex ℝ P.window) ∧
    ∃labels:Fin P.count≃Fin R.packet.count,
      R.center=y ∧ R.normal=N ∧ P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
      (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
      (∀ degree m:ℕ,∀price coord:ℝ,0≤price → book.GaussianJets δ₁ 3 (degree+1+m) price →
        1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
        ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
        (∀j,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
        R.packet.FrozenAngularJets (degree+1+m) (radialMaterialJointFee n (degree+1+m) r price price)) ∧
        ∀ j,∃ read : nativeRadialBody (bodies i (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepRegistration
            (∀z∈P.window,∀θ,R.packet.fieldRatio (labels j) z θ=
              P.fieldRatio j z (nativeRadialAngularKey _ (read.symm θ)))
            (R.packet.basis=P.basis ∧ ∀z∈P.window,∀θ,
              let draw:=read.symm θ
              let key:=nativeRadialAngularKey _ draw
              let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
              let fresh:=R.packet.original (labels j)
              let old:=P.original j
              fresh.frequency (z,fresh.offset z+R.packet.samplingRadius • θ.val)=
                α • old.frequency (z,old.offset z+P.samplingRadius • key.val)) ∧
          ∀ part reg cc inside order (z : R.active) (θ : R.packet.commonBody) (d : ℝ),
            let mark := ((R.dividedGaussian part reg cc inside order).menu (labels j)).mark θ (d,z.val)
            let draw := read.symm (R.packet.key (labels j) θ)
            let key := nativeRadialAngularKey _ draw
            let old := P.original j
            let p := (z.val,old.offset z.val+P.samplingRadius • key.val)
            let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
            let coords := EuclideanSpace.equiv (Fin n) ℝ
            mark.frequency=α • old.frequency p ∧
            mark.damping=markHessianForm (α • old.angular.hessian p) coords Complex.imCLM ∧
            mark.chirp=markHessianForm (α • old.angular.hessian p) coords Complex.reCLM ∧
            α∈Icc (1:ℝ) (1+P.samplingRadius) ∧
            ∀(K:Set Model),IsCompact K → Convex ℝ K → K⊆P.window →
            ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J → ∀fee:ℝ,P.JointCoefficientPrice J v K fee →
            ∀zref∈K,z.val∈K → ∀transition:Model→L[ℝ]Model,
              let target := α • old.frequency (zref,old.offset zref+P.samplingRadius • key.val)
              ‖mark.frequency.comp transition-target.comp transition‖≤
                (1+P.samplingRadius)*((fee/(v:ℝ))*_root_.Dist.dist z.val zref)*‖transition‖

theorem OriginalRadialRoomTrace.to_unregistered
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm} {keepRegistration:Bool}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRegistration) :
    OriginalRadialRoomTrace (δ₁:=δ₁) anchors R := by
  cases keepRegistration
  · exact trace
  · obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,center,normal,readings,window,
      shape,angular,fields⟩:=trace
    refine ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt.1,labels,center,normal,readings,window,
      shape,angular,?_⟩
    intro j
    obtain ⟨read,law,marginal,ratio,marks⟩:=fields j
    exact ⟨read,law,marginal,ratio.1,marks⟩

/-- The frequency tested at the reference is the chart frequency of the
original elected cell. The radial scalar, angular coordinate and original
sheet measure all come from the same draw used by the Gaussian position. -/
theorem OriginalRadialRoomTrace.address_frequency_at_reference
    {keepRegistration : Bool := false}
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRegistration) :
    ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
    ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
    ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
      ∃labels:Fin P.count≃Fin R.packet.count,
      MaterialEstimateWithRows keepRegistration (R.normal=N)
        (menu.RegisteredRawWindow anchors hx stamp kernel frame) ∧ R.packet.window=P.window ∧
      ∀j:Fin P.count,∃read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐ
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
        ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ),
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) θ)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let target:=fun z:Model=>α • fz.directionAt (book:=book) (raw z) P.samplingRadius u
          (∀z∈R.active,((G.menu (labels j)).mark θ (d,z)).frequency=target z) ∧
          ∀(K:Set Model),IsCompact K→Convex ℝ K→K⊆R.active→
          ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→R.packet.JointCoefficientPrice J v K fee→
          ∀c∈K,∀z∈K,∀C Z:Model→L[ℝ]Model,
            ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-(target z).comp Z‖≤
              (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  refine ⟨y,N,P,hx,stamp,kernel,frame,menu,labels,?_,window,?_⟩
  · cases keepRegistration
    · exact normal
    · exact ⟨normal,receipt.2.1⟩
  intro j
  obtain ⟨read,law,_,_,appears⟩:=fields j
  refine ⟨read,law,?_⟩
  intro part reg cc supplied order θ d G fz raw draw u α target
  have mark(z:Model)(hz:z∈R.active):((G.menu (labels j)).mark θ (d,z)).frequency=target z:=by
    have hzMet:N.metric z=met:=by rw [←normal,R.metric_eq]
    have physical:=(appears part reg cc supplied order ⟨z,hz⟩ θ d).1
    have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
      (nativeRadialAngularKey _ draw).val d
    have frequency:(P.original j).frequency
        (z,(P.original j).offset z+P.samplingRadius • (nativeRadialAngularKey _ draw).val)=
        fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
      simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
    exact physical.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) frequency)
  refine ⟨mark,?_⟩
  intro K compact convex subset v J first rate value fee values prices c hc z hz C Z
  rw [←mark z (subset hz)]
  exact R.divided_draw_frequency_difference part reg cc supplied order (labels j) θ
    v J first rate value fee values K compact convex subset prices d hc hz C Z


/-- Use the original sheet and its single radial factor on the whole first window.
The reference may lie outside the physical support of this particular site. -/
theorem OriginalRadialRoomTrace.address_frequency_on_window
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) :
    ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
    ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
    ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
    ∃labels:Fin P.count≃Fin R.packet.count,
      R.normal=N ∧ R.packet.window=P.window ∧ menu.RegisteredRawWindow anchors hx stamp kernel frame ∧
      ∀j:Fin P.count,∃read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐ
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
        ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ),
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) θ)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let direction:=fun z:Model=>α • fz.directionAt (book:=book) (raw z) P.samplingRadius u
          ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→
          ∀{c z:Model},c∈R.active→z∈R.packet.window→
            (∀K⊆R.packet.window,R.packet.JointCoefficientPrice J v K fee)→
          ∀C Z:Model→L[ℝ]Model,
            ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-(direction z).comp Z‖≤
              (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  refine ⟨y,N,P,hx,stamp,kernel,frame,menu,labels,normal,window,receipt.2.1,?_⟩
  have convex:Convex ℝ R.packet.window:=by rw [window]; exact receipt.2.2
  intro j
  obtain ⟨read,law,_,whole,_⟩:=fields j
  refine ⟨read,law,?_⟩
  intro part reg cc supplied order θ d G fz raw draw u α direction v J first rate value fee
    values c z active hz paid C Z
  have cover:segment ℝ c z⊆R.packet.window:=convex.segment_subset (R.subset active) hz
  have compact:IsCompact (segment ℝ c z):=by
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have bound:=R.divided_draw_frequency_to_window part reg cc supplied order (labels j) θ
    v J first rate value fee values (segment ℝ c z) compact (convex_segment (𝕜:=ℝ) c z) cover
    (paid _ cover) d active (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) C Z
  have hzP:z∈P.window:=window ▸ hz
  have equal:=whole.2.2 z hzP (R.packet.key (labels j) θ)
  have hzMet:N.metric z=met:=by rw [←normal,R.metric_eq]
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
    (nativeRadialAngularKey _ draw).val d
  have freq:(P.original j).frequency
      (z,(P.original j).offset z+P.samplingRadius • (nativeRadialAngularKey _ draw).val)=
      fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  let field:=R.packet.original (labels j)
  have target:field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)=
      direction z:=equal.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) freq)
  change ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-
    (field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)).comp Z‖≤_ at bound
  rwa [target] at bound


/-- The radial product purchase keeps the basis of the original signed pencil. -/
theorem OriginalRadialRoomTrace.basis_eq
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) : R.packet.basis=eb := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,_,_,fields⟩:=trace
  obtain ⟨_,_,_,whole,_⟩:=fields ⟨0,P.positiveCount⟩
  exact whole.2.1.trans menu.basis_eq


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- For each registered physical sheet choose its live book address once. The
change of variables carries the actual sheet law, and the same transformed draw
gives the frequency tested at every reference in its original room. -/
theorem OriginalRadialRoomTrace.live_sheet_at_reference
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count) :
    ∃ frozen live:book.Address i true,
      let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃take:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)≃ᵐnativeRadialBody K,
        MeasurePreserving take (R.packet.sheetLaw j) (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈R.packet.window,
          Surjective (field z).2.1 ∧ _root_.Dist.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r ∧
          let frequency:=fun θ=>
            let t:=nativeRadialSourceSplit _ (take θ).val
            (1+a*(t.2+1/2)) • live.directionAt (book:=book) (field z) a t.1
          Measurable frequency ∧
          ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ)
            (v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→
            (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J v Z fee)→
            ∀c∈R.active,∀C Z:Model→L[ℝ]Model,
              ‖(((R.dividedGaussian part reg cc supplied order).menu j).mark θ (d,c)).frequency.comp C-
                (frequency (R.packet.key j θ)).comp Z‖≤
                (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,labels,normal,window,registered,fields⟩:=
    trace.address_frequency_on_window (anchors:=anchors)
  subst N
  obtain ⟨j,rfl⟩:=labels.surjective j
  let label:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen label
  obtain ⟨observer,member,convertAngle,angleLaw,matched⟩:=
    menu.registered_radial_sheet anchors hx stamp kernel frames registered j
  let live:=anchors.matched label observer member
  obtain ⟨read,readLaw,compares⟩:=fields j
  let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let take:=read.symm.trans convertAngle
  have reverse:MeasurePreserving read.symm (R.packet.sheetLaw (labels j))
      (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
        (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))):=by
    refine ⟨read.symm.measurable,?_⟩
    rw [←readLaw.map_eq,Measure.map_map read.symm.measurable read.measurable,
      show (read.symm:_→_) ∘ read=id from funext read.symm_apply_apply,Measure.map_id]
  refine ⟨frozen,live,take,angleLaw.comp reverse,?_⟩
  intro z hz
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  have hzP:z∈P.window:=window ▸ hz
  have fit:=matched z hzP
  refine ⟨fit.1,fit.2.1,?_⟩
  intro frequency
  have smoothDir:ContinuousOn (live.directionAt (book:=book) raw a) K:=
    registered_address_continuous live raw fit.1 fit.2.1 a
      ⟨menu.radius ▸ P.radius_pos.le,menu.scale_le⟩
  have angular:Measurable (fun t:nativeRadialBody K=>
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ t.val).1):=
    (continuousOn_iff_continuous_restrict.mp smoothDir).measurable.comp
      (nativeRadialAngularKey_continuous K).measurable
  have radial:Continuous (fun t:nativeRadialBody K=>
      1+a*((nativeRadialSourceSplit _ t.val).2+1/2)):=
    continuous_const.add (continuous_const.mul
      ((continuous_snd.comp ((nativeRadialSourceSplit _).continuous.comp continuous_subtype_val)).add continuous_const))
  refine ⟨(radial.measurable.smul angular).comp take.measurable,?_⟩
  intro part reg cc supplied order θ d v J first rate value fee values joint c active C Z
  let draw:=read.symm (R.packet.key (labels j) θ)
  let shift:=menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ draw).val
  have eqn:=fit.2.2 draw
  have same:frequency (R.packet.key (labels j) θ)=
      (1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)) •
        frozen.directionAt (book:=book) raw P.samplingRadius shift:=by
    change (1+a*((nativeRadialSourceSplit _ (convertAngle draw).val).2+1/2)) •
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ (convertAngle draw).val).1=_
    rw [←menu.radius,eqn.1,eqn.2]
  rw [same]
  exact compares part reg cc supplied order θ d v J first rate value fee values active hz joint C Z


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The addresses and law map for one physical letter. They stay fixed as the
reference, the other letters and the interference covector vary. -/
structure OriginalRadialSheetReading
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (j:Fin R.packet.count) where
  frozen : book.Address i true
  live : book.Address i true
  take : nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)≃ᵐnativeRadialBody
    (bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))
  law : MeasurePreserving take (R.packet.sheetLaw j)
    (compactMaterialHaar _ (nativeRadialLaw (laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))))
  reference :
    let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
    ∀z∈R.packet.window,
      Surjective (field z).2.1 ∧ _root_.Dist.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r ∧
      let frequency:=fun θ=>
        let t:=nativeRadialSourceSplit _ (take θ).val
        (1+a*(t.2+1/2)) • live.directionAt (book:=book) (field z) a t.1
      Measurable frequency ∧
      ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ)
        (v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
        R.packet.PolynomialGaussianBounds a rate value→
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J v Z fee)→
        ∀c∈R.active,∀C Z:Model→L[ℝ]Model,
          ‖(((R.dividedGaussian part reg cc supplied order).menu j).mark θ (d,c)).frequency.comp C-
        (frequency (R.packet.key j θ)).comp Z‖≤
        (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖

noncomputable def OriginalRadialRoomTrace.registered_sheet
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count) :
    OriginalRadialSheetReading (book:=book) R j :=
  let proof:=trace.live_sheet_at_reference (anchors:=anchors) j
  let lhs:=proof.choose_spec
  let rhs:=lhs.choose_spec
  ⟨proof.choose,lhs.choose,rhs.choose,rhs.choose_spec.1,rhs.choose_spec.2⟩

/-- Transfer an event on a pair of independent sheets, including an event for
which only its outer measure has been estimated. -/
private theorem measured_radial_pair_preimage
    {X₁ Y₁ X₂ Y₂:Type*} [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (e₁:X₁≃ᵐY₁) (e₂:X₂≃ᵐY₂) {μ₁:Measure X₁} {μ₂:Measure X₂} {ν₁:Measure Y₁} {ν₂:Measure Y₂}
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    (p₁:MeasurePreserving e₁ μ₁ ν₁) (p₂:MeasurePreserving e₂ μ₂ ν₂) (event:Set (Y₁×Y₂)) :
    (μ₁.prod μ₂).real ((e₁.prodCongr e₂) ⁻¹' event)=(ν₁.prod ν₂).real event := by
  have eqn:(μ₁.prod μ₂).map (e₁.prodCongr e₂)=ν₁.prod ν₂:=(p₁.prod p₂).map_eq
  rw [measureReal_def,measureReal_def,←eqn,(e₁.prodCongr e₂).map_apply]

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Price the mixed determinant on the two actual sheet laws of any two
purchased rooms. Each trace fixes the same address and measure-preserving
reading that it uses to compare its Gaussian mark at the reference. -/
theorem OriginalTerminalTemplates.registered_room_pair_cost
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
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (laws i₁))
          (nativeRadialBodies (bodies i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (laws i₂))
          (nativeRadialBodies (bodies i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=anchors) j
      let B₂:=tr₂.registered_sheet (anchors:=anchors) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let α:=fun v:ℝ=>1+radius*(v+1/2)
        ((R₁.packet.sheetLaw j).prod (R₂.packet.sheetLaw k)).real {u |
          let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
          let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
              (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨ε,hε,m,dᵥ,hm,hd,he,β,basis,menu⟩:=book.registered_mixed_sheet_cost windows haar compact rp spatial
  refine ⟨ε,hε,m,dᵥ,hm,hd,he,β,basis,?_⟩
  intro inverseBound gain positive nonnegative
  obtain ⟨fee,hfee,prices⟩:=menu inverseBound gain positive nonnegative
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp one small radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL shift c₁ c₂ ρ₀ hρ ha hb raw₁ raw₂ idx rows α
  have fit₁:=A.reference z₁ h₁
  have fit₂:=B₂.reference z₂ h₂
  have paid:=prices i₁ i₂ true true A.live B₂.live L hL raw₁ raw₂ fit₁.1 fit₂.1
    fit₁.2.1 fit₂.2.1 stage par h hp one small shift c₁ c₂ ρ₀ hρ ha hb
  let K₁:=bodies i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let K₂:=bodies i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  let μ₁:=laws i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let μ₂:=laws i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  letI:μ₁.IsAddHaarMeasure:=haar _ _ _
  letI:μ₂.IsAddHaarMeasure:=haar _ _ _
  letI:(nativeRadialLaw μ₁).IsAddHaarMeasure:=nativeRadialLaw_haar μ₁
  letI:(nativeRadialLaw μ₂).IsAddHaarMeasure:=nativeRadialLaw_haar μ₂
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₁) (nativeRadialLaw μ₁)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₂) (nativeRadialLaw μ₂)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:(nativeRadialLaws (laws i₁) (R₁.packet.sheet j) (R₁.packet.arity j)).IsAddHaarMeasure:=R₁.haar j
  letI:(nativeRadialLaws (laws i₂) (R₂.packet.sheet k) (R₂.packet.arity k)).IsAddHaarMeasure:=R₂.haar k
  letI:IsFiniteMeasure (R₁.packet.sheetLaw j):=(compactMaterialHaar_spec _ _ (R₁.compact j)).1
  letI:IsFiniteMeasure (R₂.packet.sheetLaw k):=(compactMaterialHaar_spec _ _ (R₂.compact k)).1
  let bad:Set (nativeRadialBody K₁×nativeRadialBody K₂):={u |
    let u₁:=nativeRadialSourceSplit _ u.1.val
    let u₂:=nativeRadialSourceSplit _ u.2.val
    |(nativeRegisteredPencilMatrix j₀ (β idx) rows
      (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
        (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η}
  exact (measured_radial_pair_preimage A.take B₂.take A.law B₂.law bad).le.trans paid


/-- Price the ordinary spectral event for the actual ratio returned by the
elected radial shader. The angular marginal and the ratio identity refer to
the same physical sheet and the same point in its purchased window. -/
theorem OriginalRadialRoomTrace.ordinary_sheet_price
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true)
    (haar:∀k l,(laws i k l).IsAddHaarMeasure) (compact:∀k l,IsCompact (bodies i k l))
    (j:Fin R.packet.count) (z:Model) (hz:z∈R.packet.window) (ε₀:ℝ) (hp:0≤ε₀) (one:ε₀≤1) :
    (R.packet.sheetLaw j).real (spectralFailure (R.packet.fieldRatio j z) ε₀)≤
      anchors.ordinaryRatioBudget*ε₀/a := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  obtain ⟨W⟩:=receipt.1
  obtain ⟨j,rfl⟩:=labels.surjective j
  obtain ⟨read,_,marginal,same,_⟩:=fields j
  have hzP:z∈P.window:=window ▸ hz
  have atMetric:N.metric z=met:=by rw [←normal,R.metric_eq]
  let B:=spectralFailure (P.fieldRatio j z) ε₀
  let μ:=P.sheetLaw j
  let ν:=R.packet.sheetLaw (labels j)
  let key:=(nativeRadialAngularKey _) ∘ read.symm
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (compact _ _)).1
  letI:(nativeRadialLaws (laws i) (R.packet.sheet (labels j)) (R.packet.arity (labels j))).IsAddHaarMeasure:=R.haar _
  letI:IsFiniteMeasure ν:=(compactMaterialHaar_spec _ _ (R.compact _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
    anchors hx stamp kernel frames menu W haar compact z hzP j ε₀ hp one
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z atMetric] at original
  have paid:μ.real B≤anchors.ordinaryRatioBudget*ε₀/P.samplingRadius:=by
    have upper:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg
      (zero_le_one.trans anchors.ordinaryRatioBudget_spec.1) hp) P.radius_pos.le)] at upper
    exact upper
  have actual:spectralFailure (R.packet.fieldRatio (labels j) z) ε₀=key ⁻¹' B:=by
    rw [funext (same.1 z hzP)]
    rfl
  have hullEq:ν.real (key ⁻¹' toMeasurable μ B)=μ.real B:=by
    rw [measureReal_def,←Measure.map_apply marginal.measurable (measurableSet_toMeasurable μ B),
      marginal.map_eq,measure_toMeasurable,measureReal_def]
  rw [actual,←menu.radius]
  exact (measureReal_mono (Set.preimage_mono (f:=key) (subset_toMeasurable μ B))).trans (hullEq.le.trans paid)


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The exact two-dimensional right kernel at every sampled angular coordinate
comes from the inverse chart of the selected cell throughout its guard. -/
theorem OriginalRadialRoomTrace.sheet_kernel_dimension
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count)
    (z:Model) (hz:z∈R.packet.window)
    (t:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)) :
    let fresh:=R.packet.original j
    let p:=(z,fresh.offset z+R.packet.samplingRadius • t.val)
    finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row z) (fresh.frequency p)).ker=2 := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  subst N
  obtain ⟨j,rfl⟩:=labels.surjective j
  intro fresh p
  obtain ⟨read,_,_,whole,_⟩:=fields j
  obtain ⟨observer,member,toLive,_,matched⟩:=
    menu.registered_radial_sheet anchors hx stamp kernel frames receipt.2.1 j
  let l:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen l
  let live:=anchors.matched l observer member
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  let draw:=read.symm t
  let source:=(nativeRadialAngularKey _ draw).val
  let key:=nativeRadialAngularKey _ (toLive draw)
  let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
  let ξ:=live.directionAt (book:=book) raw P.samplingRadius key.val
  have hzP:z∈P.window:=window ▸ hz
  have fit:=matched z hzP
  have ray:α≠0:=by
    have low:=draw.property.2.1
    have nonneg:0≤(nativeRadialSourceSplit _ draw.val).2+1/2:=by linarith
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.radius_pos.le nonneg)).ne'
  obtain ⟨_,_,_,works,guard⟩:=live.gaussian_guard_domain book
  have center:=works raw ⟨fit.1,fit.2.1⟩
  have radius:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have inside:=guard raw ⟨fit.1,fit.2.1⟩ P.samplingRadius radius key.val key.property
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,inverse,_⟩:=center.2
  have chart:=inverse _ inside
  have dimension:finrank ℝ (mixedStressPencil j₀ (R.normal.row z) ξ).ker=2:=
    ((chart.2.2 _ chart.1).mpr rfl).1
  let old:=P.original j
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j z
    (show R.normal.metric z=met by rw [R.metric_eq]) P.samplingRadius source 0
  have value:old.frequency (z,old.offset z+P.samplingRadius • source)=
      frozen.directionAt (book:=book) raw P.samplingRadius
        (menu.sourceAngle anchors hx stamp kernel frames j source):=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  have equal:fresh.frequency p=α • ξ:=(whole.2.2 z hzP t).trans
    (congrArg (fun v:StrongDual ℝ Model=>α • v) (value.trans (fit.2.2 draw).2.symm))
  have ker:(mixedStressPencil j₀ (R.normal.row z) (α • ξ)).ker=
      (mixedStressPencil j₀ (R.normal.row z) ξ).ker:=by
    ext u
    change mixedStressPencil j₀ (R.normal.row z) (α • ξ) u=0 ↔ mixedStressPencil j₀ (R.normal.row z) ξ u=0
    simp only [map_smul,_root_.smul_apply,smul_eq_zero,ray,false_or]
  rw [R.tensor_eq,equal,ker,dimension]


section OriginalMomentWordPrices

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 Metric MeasureTheory

variable {cbk:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (fun _ _ k=>nativeSamplingUnitBall k) r}
    (bank:cbk.Anchors δ₁ δpos δsmall)
local notation "momentCore" idx:arg =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun a x=>(fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx:arg => (fun (_:momentCore idx) k=>(volume:Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx:arg => (fun (_:momentCore idx) k=>nativeSamplingUnitBall k)

/-- Both surviving letters are read on the full, independent site moment laws. Their
integer coefficients retain the ratio of the two actual band wavelengths. -/
theorem OriginalTerminalTemplates.Anchors.registered_moment_word_cost
    (windows:∀i side room,(cbk.template i side room).QuadraticWindows)
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:cbk.rooms i side,(cbk.template i side room).centers
    let templ:=fun u:Idx=>cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Key:Type*} [DecidableEq Key] (word:Key→₀ℤ) (fine:Key→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀shift:StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,hε,m₀,d₀,hm,hd,he,β₀,basis,menu⟩:=
    OriginalTerminalTemplates.registered_room_pair_cost (book:=cbk) (anchors:=bank)
      windows (fun _ _ _=>inferInstance) (fun _ _ _=>nativeSamplingUnitBall_compact _) rp spatial
  refine ⟨ε₀,hε,m₀,d₀,hm,hd,he,β₀,basis,?_⟩
  intro inverseBound gain nonneg gainNonnegative
  obtain ⟨fee,hfee,applyPrice⟩:=menu inverseBound gain nonneg gainNonnegative
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ Key inst word fine mass a ha b hb _different
    fast wave coeff raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂ shift
  let ρ₀:=h^(2*par.β)
  have magnitudes:=quartic_fastest_coefficients (e:=blockExponent stage) word fine hp one par.beta_pos.le mass
  have paid:=applyPrice stage par h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ L hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).1 (magnitudes b hb).1
  let event:Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j))×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))):={u |
    let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
    let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
    |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
      (shift+((1+radius*(u₁.2+1/2))*coeff a) • A.live.directionAt (book:=cbk) raw₁ radius u₁.1+
        ((1+radius*(u₂.2+1/2))*coeff b) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u₂.1))).det|≤
      gain*ρ₀^n*h^par.η}
  have proj:=material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power:gain*ρ₀^n*h^par.η=gain*h^par.detLoss:=by
    dsimp only [ρ₀,PhysicalFeedbackParameters.detLoss]
    rw [←Real.rpow_mul_natCast hp.le,mul_assoc,←Real.rpow_add hp]
    congr 2 <;> ring
  let key₁:=R₁.packet.key j ∘ angle₁
  let key₂:=R₂.packet.key k ∘ angle₂
  have same:{x:radialMomentBody arity₁×radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
        (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss}=
      Prod.map key₁ key₂ ⁻¹' event:=by
    ext x
    simp only [event,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,f₁,f₂,smul_smul,
      mul_comm (coeff a),mul_comm (coeff b),power,key₁,key₂,Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))


/-- The one-letter price on the actual full site law uses the ordinary
ratio in this room and the mass of every other sheet in that site. -/
theorem OriginalRadialRoomTrace.ordinary_moment_word_cost
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h) (one:h≤1) (rp:0<r)
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) (r*h^par.β) xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) bank R true) (j:Fin R.packet.count)
    (arity:Fin R.packet.count→ℕ) (shape:R.packet.arity=fun j=>arity j+1) (z:Model) (hz:z∈R.packet.window) :
    let key:=R.packet.key j ∘ radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
    (radialMomentHaar arity).real (spectralFailure (R.packet.fieldRatio j z ∘ key) (h^par.η))≤
      ((radialOtherSheetMass arity j).toReal*(bank.ordinaryRatioBudget/r))*h^(par.η-par.β) := by
  intro key
  let bad:=spectralFailure (R.packet.fieldRatio j z) (h^par.η)
  have localCost:=trace.ordinary_sheet_price (anchors:=bank) (fun _ _=>inferInstance)
    (fun _ l=>nativeSamplingUnitBall_compact l) j z hz (h^par.η) (Real.rpow_nonneg hp.le _)
    (Real.rpow_le_one hp.le one par.eta_pos.le)
  have projected:=material_radial_moment_event_price R.packet.sheet R.packet.arity arity shape j bad
  have reading:spectralFailure (R.packet.fieldRatio j z ∘ key) (h^par.η)=key ⁻¹' bad:=by
    ext θ
    rfl
  rw [reading]
  refine projected.trans ((mul_le_mul_of_nonneg_left localCost ENNReal.toReal_nonneg).trans_eq ?_)
  rw [Real.rpow_sub hp]
  ring


end OriginalMomentWordPrices

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
