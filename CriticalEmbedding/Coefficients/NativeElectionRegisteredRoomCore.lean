import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeElectionRegisteredAddressCore
import CriticalEmbedding.Coefficients.NativeRegisteredAngularRadial
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges

/-!
# Decoupled Radial Room Trace Core Readings & Ordinary Word Prices (`NativeElectionRegisteredRoomCore`)

Clean Part-2 slice importing verified `NativeMeasuredRadialTraceData` (`OriginalRadialRoomTrace`,
`radialMaterialJointFee`, `.to_unregistered`, `.basis_eq`) and `NativeElectionRegisteredAddressPairs`
(`directionAt`..`registered_mixed_sheet_cost`), providing ONLY the 10 remaining sheet-reading and
moment-word pricing declarations with zero overlap and zero dependence on `StressTests`,
`WeakMaterialQuote`, `QuotePrograms`, or `SignedHistory`.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 3200000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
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

variable {names}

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


/-- The frequency tested at the reference is the chart frequency of the
original elected cell. The radial scalar, angular coordinate and original
sheet measure all come from the same draw used by the Gaussian position. -/
theorem OriginalRadialRoomTrace.address_frequency_at_reference
    {keepRegistration : Bool}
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
      have h := congrArg Prod.fst tuple
      simp only [MaterialHaarRoom.sheetPolynomial, one_smul] at h
      exact h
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
    have h := congrArg Prod.fst tuple
    simp only [MaterialHaarRoom.sheetPolynomial, one_smul] at h
    exact h
  let field:=R.packet.original (labels j)
  have target:field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)=
      direction z:=equal.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) freq)
  change ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-
    (field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)).comp Z‖≤_ at bound
  rwa [target] at bound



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
    have hrad : a = P.samplingRadius := menu.radius.symm
    exact congrArg₂ (· • ·)
      ((congrArg (fun rad => 1 + rad * ((nativeRadialSourceSplit _ (convertAngle draw).val).2 + 1 / 2)) hrad).trans
        (congrArg (fun s => 1 + P.samplingRadius * (s + 1 / 2)) eqn.1))
      ((congrArg (fun rad => live.directionAt (book := book) raw rad
        (nativeRadialSourceSplit _ (convertAngle draw).val).1) hrad).trans eqn.2)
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
  rw [menu.radius] at paid
  rw [actual]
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
    have h := congrArg Prod.fst tuple
    simp only [MaterialHaarRoom.sheetPolynomial, one_smul] at h
    exact h
  have equal:fresh.frequency p=α • ξ:=(whole.2.2 z hzP t).trans
    (congrArg (fun v:StrongDual ℝ Model=>α • v) (value.trans (fit.2.2 draw).2.symm))
  have ker:(mixedStressPencil j₀ (R.normal.row z) (α • ξ)).ker=
      (mixedStressPencil j₀ (R.normal.row z) ξ).ker:=by
    ext u
    rw [mem_mixedStressPencil_ker_iff, mem_mixedStressPencil_ker_iff]
    refine forall₂_congr fun t _ => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_zero]
    exact or_iff_right ray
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
