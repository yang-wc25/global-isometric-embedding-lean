import CriticalEmbedding.Feedback.FundedRowInverse
import CriticalEmbedding.Feedback.FundedFramePrice
import CriticalEmbedding.Feedback.FundedKernelDifferential

noncomputable section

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
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)

local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}

variable {hh}

local notation "bCount" => «D».beforePulse

variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
variable {rawSmooth core copies}

local notation "ψ" => originalPaidCopyWeight core copies

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline

open scoped NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ : Type*} [DecidableEq κ] (requestedJ : ℕ)

section GroupedInstallation

open DirectedMasterFunding Endpoint.InvoicePrimitives

open SignedPencils SignedPencils.P03 SignedPencils.P04 Correction.IntegerCarriers
open Installation.FirstJetClass Installation.PolarGap Installation.TerminalShapeBudget CriticalEmbedding.NewBatch09
open GlobalEmbedding.Upgrade GlobalEmbedding.NormalPolar SignedPencilScratch
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "Rnormal" => Fin ((2*n-1)-n)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 9600

/-- The original room charts and all of their performed updates, priced on
the domains covering the funded partition. The slope and terminal map are
the ones used to construct each smoothed comparison. -/
def _root_.CriticalEmbedding.Endpoint.FundedRightInverseRows
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare Model) (q : ℕ)
    (F : M → CriticalEmbedding.E (criticalDim n)) (e : Scale) (μ guard B : ℝ) : Prop :=
  ∃ (rooms : Finset M) (chart : ↥rooms → idx)
    (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
    (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
    ∀ (mOrd : ℕ) (c : idx → Model) (l : ↥rooms),
      let i := chart l
      let ep := ag.nativeCharts c e i
      let f₀ := nativeReferenceMap ag c e F i
      ∃ (old : Endpoint.NormalMeanChart S q F ep ((e:ℝ)*μ))
        (ef : Model → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E (criticalDim n))
        (gainF : Model → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
        old.support = ep '' tsupport (part l) ∧ old.stress = jg ∧
        old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
        old.row = physicalMaterialShapeRow jg μ f₀ ef gainF ∧
        ∀ (state : PhysicalIterationState (n:=n) (M:=M)), ‖state.low ag c e‖ ≤ guard →
        ∀ β : ℝ, 0 < β → β ≤ 1 → 2*β ≤ ag.radius → ∀ D₀ : SymmetricTensorSection (I:=IM) (M:=M),
        let pair := smoothedCorrectionPair mOrd ((e:ℝ)*β) ag.part ag.chart ag.cutoff state.position D₀
        let Fbar := installedPosition F pair.1 ((e:ℝ)*μ)
        let fbar := nativeReferenceMap ag c e Fbar i
        let moved := carrierTransportedFrame f₀ fbar ef
        ∃ upd : Endpoint.NormalMeanChart S q Fbar ep ((e:ℝ)*μ),
          upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
          upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
          upd.row = physicalMaterialShapeRow jg μ fbar moved gainF ∧
          upd.support ⊆ ag.observationSet c e i ∧
          ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ B ∧
            ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row x)‖ ≤ B ∧ ‖upd.frame x‖ ≤ 1 ∧
            ‖fderiv ℝ (fun y ↦ metricKernelProjection
              (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row y)) x‖ ≤ B ∧
            ∀ h v, v ∈ (upd.row x).ker → ‖fderiv ℝ upd.row x h v‖ ≤ B * ‖h‖ * ‖v‖

/-- Forget the inverse estimate without changing the partition or the
charts on either side of the smoothing step. -/
theorem _root_.CriticalEmbedding.Endpoint.FundedRightInverseRows.toRows
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {jg : S ≃ₗ[ℝ] SymmetricSquare Model} {q : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)} {e : Scale} {μ guard B : ℝ}
    (funded : Endpoint.FundedRightInverseRows ag jg q F e μ guard B) :
    Endpoint.FundedUpdatedRoomRows ag jg q F e μ guard B := by
  obtain ⟨rooms,chart,part,total,inside,per⟩ := funded
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro mOrd c l i ep f₀
  obtain ⟨old,ef,gain,support,stress,frame,row,atState⟩ := per mOrd c l
  refine ⟨old,ef,gain,support,stress,frame,row,?_⟩
  intro state low β hp h1 small T pair Fbar fbar moved
  obtain ⟨upd,domain,supp,metric,st,fr,rr,_,prices⟩ := atState state low β hp h1 small T
  exact ⟨upd,domain,supp,metric,st,fr,rr,fun x hx ↦ (prices x hx).1⟩

#print axioms CriticalEmbedding.Endpoint.FundedRightInverseRows.toRows

local notation "GroupedFundedInverseSchedules" inventory:arg basis:arg bounds:arg =>
    ∃ (Tg : NativeCompactMarkAtlas (inventory).atlas n lowerₚ upperₚ)
      (ag : BufferedScalarAtlas Tg.ids n M) (unitCut : ∀ i y, |ag.cutoff i y| ≤ 1),
    ∃ (L₀ α₀ guard : ℝ) (hg : 0 < guard), 0 < L₀ ∧ 0 < α₀ ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
        (criticalHeightReadout n h₇) (half_pos (bounds).1) (half_pos (bounds).2.1)).choose ∧
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ K fee schedule,
        Endpoint.NativePricedComponentRunWith ag g h₇ (fun x ↦ s • height x) cb db L₀ α₀ guard hg κ K fee schedule
          (fun F e μ run ↦ Endpoint.FundedRightInverseRows ag (NativeStress.coordinateEquiv basis).toLinearEquiv.symm
            (Fintype.card (Fin (inventory).beforePulse ⊕ (Unit ⊕ Rnormal))) F e μ guard B₀ ∧ run)

include rawSmooth hh requestedJ in
/-- The grouped sectors supply their own unit cutoff and physical readers.
At a common reserve the grouped installation elects the priced blocks, then
realizes every requested allowance on a single terminal map. Its four
component weights enter the series at the displayed measured budget. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_inverse_price
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedFundedInverseSchedules «D» b margins := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,scoreFloor,posUpper,_,atMaterial⟩ :=
    Installation.GroupedTerminalMarkAtlas.exists_grouped_registered_window_with_physical_readers
      (Reg:=Register n) (Lab:=Fin (4*n)) (Donor:=Fin bCount) (Copy:=Fin 2)
      (S:=StressCoordinateModel n) (F:=CriticalEmbedding.E (criticalDim n))
      (q₁:=n) (m₁:=n) (s₁:=n) (v₁:=n) (d₁:=n) (p₁:=n)
      (D:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (δ:=δ) (C:=C) (code:=code) (lo:=lowerₚ) (hi:=upperₚ) (f:=f) (hr:=rawSmooth)
      (bandOrdered:=orderₚ) (hlarge:=hlarge) (hN:=by change 2*n-1=n+(n-1); omega)
      (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
      (metric:=g) (hw:=rankWindow) (hf:=refSmooth) (hinj:=refImm)
  refine ⟨upper,posUpper,?_⟩
  intro ε hε firsts solved debits program
  obtain ⟨_,baseRows,centG,groups,Tg,H₀,_,_,anchors,_,terms,ag,pad,frame,unitCut,frameSmooth,geom,sectors,_⟩ :=
    atMaterial ε hε
  let names := (Fintype.equivFin (Fin bCount ⊕ (Unit ⊕ Rnormal))).symm
  let preordered := max requestedJ (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
  have installed := native_grouped_cell_book_and_funded_history_with_entrance
    (GReg:=Register n) (GLab:=Fin (4*n)) (GDon:=Fin bCount) (GCopy:=Fin 2)
    (GS:=StressCoordinateModel n) (GF:=CriticalEmbedding.E (criticalDim n))
    (q₁:=n) (m₁:=n) (s₁:=n) (v₁:=n) (d₁:=n) (p₁:=n)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm) (Tg:=Tg) (ag:=ag)
    (jg:=(NativeStress.coordinateEquiv b).toLinearEquiv.symm)
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=fun _ ↦ b) (terms:=terms (fun _ ↦ b)) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=fun i ↦ (geom i).1)
    (sectors:=fun i x hx v ↦ by
      obtain ⟨j,hj,chart,_,_,inside⟩ := sectors i x hx v
      exact ⟨j,hj,chart,inside⟩)
    (ord:=fun _ ↦ names) (frame:=fun i ↦ frame i.val.1) (frameOn:=fun i ↦ frameSmooth i.val.1)
    (padM:=pad) (compactPad:=fun i ↦ (geom i).2.1) (inChartPad:=fun i ↦ (geom i).2.2.2.1)
    (seenPad:=fun i z hz ↦ interior_subset ((geom i).2.2.1 (Or.inl hz)))
    (requestedJ:=preordered) (gain:=1) (gainTol:=1) (hGain:=zero_lt_one) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd) (outer:=outer)
    (layer:=layer) (firsts:=firsts) (hn:=hn) (hz:=hz) (solved:=solved) (debits:=debits) (program:=program)
  obtain ⟨_,_,kernelGap,_,Lbook,aBook,rBase,_,haBook,hrBase,hrOne,lowBook,_,elect⟩ := installed
  obtain ⟨ep,V,B₁,_,_,_,_,_,sp,Bg,O,_,_,_,_,_,_,hΩ,equiv,_,r₀,_,pick⟩ := elect
  obtain ⟨q₀,_,p,_,_,_,_,_,nom,regOpen,ontoNom,_,fastContinuous,_,_,_,_,_,_,_,atOrder⟩ :=
    pick (fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial)) Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨r₁,κ₁,cap₁,_,_,_,_,ids,patch,baseAt,subsetAt,_,covers,bought,atCell⟩ := atOrder preordered
  obtain ⟨L₀,α₀,radius,hL₀,hα₀,hradius,_,radiusLow,atGuard⟩ := atCell
  choose per nominalBound using fun i ↦ (Tg.compactK i).exists_bound_of_continuousOn
    ((regOpen i).continuousOn.mono (Tg.K_subset_smoothDomain i))
  choose speed speedBound using fun i ↦ (Tg.compactK i).exists_bound_of_continuousOn
    ((fastContinuous i).mono (Tg.K_subset_smoothDomain i))
  let both := fun i : Tg.ids ↦ max (per i) (speed i)
  let nominalPrice : ℝ := ∑ i : Tg.ids, max 0 (both i)
  have hNom : 0 ≤ nominalPrice := Finset.sum_nonneg (fun i _ ↦ le_max_left 0 (both i))
  have perBound (i : Tg.ids) : both i ≤ nominalPrice :=
    (le_max_right 0 (both i)).trans
      (Finset.single_le_sum (fun a _ ↦ le_max_left 0 (both a)) (Finset.mem_univ i))
  have normNom (i : Tg.ids) (key) (hk : key ∈ Tg.K i) : ‖nom i key‖ ≤ nominalPrice :=
    (nominalBound i key hk).trans ((le_max_left _ _).trans (perBound i))
  let radii := bought.choose_spec.choose_spec.choose_spec.choose_spec
  let tol := min radii.choose radii.choose_spec.2.choose / 2
  have tolPos : 0 < tol := half_pos (lt_min radii.choose_spec.1 radii.choose_spec.2.choose_spec.1)
  have hTol := tolPos.le
  let riesz := (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
  obtain ⟨projFee,hProjFee,project⟩ := exists_funded_kernel_differential_price
    (X:=Model) (W:=CriticalEmbedding.E (Fintype.card (Fin bCount ⊕ (Unit ⊕ Rnormal))))
    riesz (fun _ hu ↦ real_inner_self_pos.mpr hu) tol⁻¹
  let reserve := (exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos margins.1) (half_pos margins.2.1)
  let guard := min radius reserve.choose
  have hg : 0 < guard := lt_min hradius reserve.choose_spec.1
  refine ⟨Tg,ag,unitCut,L₀,α₀,guard,hg,hL₀,hα₀,min_le_right _ _,
    max (nominalPrice+tol) (max tol⁻¹ (projFee * (nominalPrice+tol))),
    (add_nonneg hNom hTol).trans (le_max_left _ _),?_⟩
  intro K fee schedule
  obtain ⟨within,blocks,ticket,mc,mcPos,metric,atRequest⟩ :=
    Endpoint.absoluteEndpoint_native_priced_guard (K:=K) (fee:=fee) (g:=g) (h₇:=h₇)
      (hA:=unitCut) (hcb:=margins.1) (hdb:=margins.2.1) radius hradius atGuard
  refine ⟨blocks,ticket,mc,mcPos,metric,?_⟩
  intro request req analytic h spec depth
  obtain ⟨UG,RG,charge,posCharge,minimum,hMinimum,atStrength⟩ := atRequest request req
  obtain ⟨ax,_,initialPrice,_,B₀,low,hl,stages,_,col,_,fund,_,hist,fees,bill,_,τ,_,_,t,_,maxA,maxPos,price,_,atAmplitude⟩ :=
    atStrength minimum le_rfl
  let A := maxA/2
  obtain ⟨η,_,u,pl,sg,atCeiling⟩ := atAmplitude A ⟨half_pos maxPos,half_lt_self maxPos⟩
  obtain ⟨base,_,_,_,widths,pulse,e,_,_,_,_,doors,oldCap,_,starts,selected⟩ := atCeiling 1 zero_lt_one
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_selected_components (κ:=κ)
    (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (u:=u) (A:=A) (η:=η) (price:=price) (strength:=minimum) (ratios:=fun k ↦ prefixRatio t k.castSucc)
    (rp:=prefixRatio t (Fin.last bCount)) (rt:=totalRatio τ t)
    (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
    (atlas:=ag) (blocks:=blocks) (analytic:=analytic) (hα:=weightInitialAllowance_pos req mcPos)
    (guard:=guard) (hg:=hg) (L₀:=L₀) (α₀:=α₀)
    (K:=K) (fee:=fee) (requestedJ:=requestedJ) (hA:=unitCut) (hcb:=margins.1) (hdb:=margins.2.1)
    (sampling:=schedule) (ticket:=ticket) (within:=within) selected hdist
  refine ⟨_,selected.2.installedHeight.1,e,_,selected.1.1.2.1,selected.1.1.2.2.1,I,length,?_,?_⟩
  · let spent := selected.1.2
    let history := spent.choose_spec.choose
    refine ⟨RG.centers,(fun l ↦ RG.chart l.val),history.choose,history.choose_spec.2.1,?_,?_⟩
    · intro l x hx
      exact (history.choose_spec.1.1 l hx).1
    intro mOrd c l i ep f₀
    let room := history.choose_spec.2.2 mOrd 0 c l
    let base := room.choose_spec.2.2 (fun _ ↦ 0) contDiffOn_const
    let old := base.choose
    let oldData := base.choose_spec.choose_spec
    obtain ⟨_,_,inOld,inV,hSupport,hStress,_,_,_,hFrame,hRow,_,_,_,picked⟩ := oldData
    refine ⟨old,_,_,hSupport,hStress,hFrame,hRow,?_⟩
    intro state low β hβ unitβ small D₀ pair Fbar fbar moved
    let updates := picked.choose_spec.choose_spec.choose_spec.2
    obtain ⟨upd,inUpd,toOld,sSupport,sStress,sMetric,_,_,sFrame,sRow,atX⟩ :=
      updates state ((low.trans (min_le_left _ _)).trans radiusLow) β hβ unitβ small D₀
    refine ⟨upd,toOld.antisymm (inV.trans inUpd),sSupport,sMetric,sStress,sFrame,sRow,?_,?_⟩
    · rw [sSupport,hSupport]
      rintro _ ⟨x,hx,rfl⟩
      have member := (history.choose_spec.1.1 l hx).2
      have hc := RG.supported l.val (ag.chart i x)
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (show RG.radius l.val/8 ≤ RG.radius l.val by linarith [RG.positive l.val]) member))
      change nativeChart (ag.chart i) (c i) e x ∈ tsupport (nativeOuterCutoff (ag.cutoff i) (c i) e)
      rw [nativeOuterCutoff_tsupport,Set.mem_preimage]
      change (nativeCoordinateHomeomorph (c i) e).symm
        ((nativeCoordinateHomeomorph (c i) e) (ag.chart i x)) ∈ tsupport (ag.cutoff i)
      rw [Homeomorph.symm_apply_apply]
      exact subset_tsupport _ (hc.2.1.trans_ne one_ne_zero)
    intro x hx
    obtain ⟨gi,key,lift,_,_,_,_,_,inK,_,_,_,_,diffTest,_,fit,_,whole⟩ :=
      ((atX x (inV (toOld hx))).2.2 (le_max_left 1 preordered)).2
    have nearJet := fit tol tol (by simpa only [min_self] using spent.choose)
    have close := nearJet.1.le
    simp only [min_self] at close
    have bound {U : Type*} [NormedAddCommGroup U] {a b : U}
        (withinTol : ‖a-b‖ ≤ tol) (model : ‖b‖ ≤ nominalPrice) : ‖a‖ ≤ nominalPrice+tol := by
      calc
        ‖a‖ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
        _ ≤ ‖a-b‖+‖b‖ := norm_add_le _ _
        _ ≤ tol+nominalPrice := add_le_add withinTol model
        _ = _ := add_comm _ _
    have frameBound : ‖upd.frame x‖ ≤ 1 := by
      refine funded_terminal_frame_norm sFrame hMinimum x ?_
      intro k _
      let foot : M := (ag.chart i).symm (c i + (e:ℝ) • x)
      let fraction := fun a : Fin bCount ↦ donorFraction χ
        (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) a.castSucc
      let t : Fin bCount ⊕ (Unit ⊕ Rnormal) → ℝ := fun slot ↦
        match slot with
        | .inl a => fraction a foot
        | .inr _ => 0
      change 0 ≤ t (names k) ∧ t (names k) ≤ 1
      cases names k with
      | inl a => exact donorFraction_range χ ranged upperSiteLabel a.castSucc foot
      | inr _ => exact ⟨le_rfl,zero_le_one⟩
    have namedBound := bound close (normNom gi key inK)
    have inverse : ‖metricRowRightInverse
        (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv (upd.row x)‖ ≤
          tol⁻¹ := by
      refine funded_row_price_of_named (upd.row x) tolPos close ?_ ⟨_,(whole x (inV (toOld hx))).2.1⟩
      intro candidate near
      have small : ‖candidate - nom gi key‖ ≤ radii.choose := by
        apply near.trans
        dsimp only [tol]
        rw [two_mul,add_halves]
        exact min_le_left _ _
      obtain ⟨tile,inTile⟩ := covers gi key inK
      let ix : Σ i : Tg.ids, (↥(ids i) × Bool) := ⟨gi,tile,false⟩
      let material := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let read := (originalChartTensorEquiv material (Tg.K_point gi key inK).1).symm
      let y := (Tg.decode gi key).1
      let energy := fun v ↦ stressMetricForm g y (read v) (read v)
      have positive (v : StressCoordinateModel n) (hv : v ≠ 0) : 0 < energy v := by
        apply stressMetricForm_pos
        exact fun h ↦ hv (read.injective (h.trans (map_zero _).symm))
      have scales (v : StressCoordinateModel n) (t : ℝ) : energy (t • v) = t*t*energy v := by
        dsimp only [energy]
        rw [map_smul]
        change stressMetricCLM g y (t • _) (t • _) = t*t*stressMetricCLM g y _ _
        simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      obtain ⟨v,unit,hv⟩ := funded_nominal_unit (nom gi key) kernelGap energy positive scales
      let tubes := radii.choose_spec.2.choose_spec.2.2.2.1
      let ready := tubes.choose_spec.choose_spec
      let R := tubes.choose_spec.choose ix
      have nn : 0 ≤ R := (ready.1 ix).1.le
      have same {V : Type*} [NormedAddCommGroup V] (z : V) : ‖z-z‖ ≤ R := by simpa using nn
      have sameSign (s : ℝ) : |s-s| ≤ R := by simpa using nn
      obtain ⟨tag,owner⟩ := ready.2.1 ix ⟨(key,v),inTile,unit,hv⟩
      have paid := ((ready.2.2.1 ix tag).2.2.2 _ owner (key,v)
        (by simpa only [dist_self] using nn) candidate (small.trans (ready.1 ix).2)
        _ (same _) _ (same _) _ (sameSign _)).1
      exact funded_sample_onto ((paid.2.2.2.2.2.2.2.2.2.2.2.1 _ paid.1).1)
    have speedHere := (speedBound gi key inK).trans ((le_max_right _ _).trans (perBound gi))
    have costHere := bound nearJet.2.le speedHere
    have rowPaid := funded_kernel_row_differential_price (row:=upd.row) (x:=x)
      (whole x (inV (toOld hx))).2.1 (whole x (inV (toOld hx))).2.2 costHere
    have differential := project upd.row _ upd.domain x upd.openDomain hx diffTest
      (fun y hy ↦ ⟨upd.onto y hy,(whole y (inV (toOld hy))).1,
        _,(whole y (inV (toOld hy))).2.1⟩) inverse
    have paid := differential.trans (mul_le_mul_of_nonneg_left costHere hProjFee)
    refine ⟨le_trans ?_ (le_max_left _ _),
      inverse.trans ((le_max_left _ _).trans (le_max_right _ _)),frameBound,
      paid.trans ((le_max_right _ _).trans (le_max_right _ _)),
      fun h v hv ↦ (rowPaid h v hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _))⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hNom hTol)
    intro v
    rw [(whole x (inV (toOld hx))).2.1 v, LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right namedBound (norm_nonneg _))
  intro c
  obtain ⟨narrow,budget,rowPrice,under,zero,same,nonneg,reference,measured,reader,hessian,_,run⟩ := ready c
  exact ⟨narrow,budget,rowPrice,under,zero,same,nonneg,reference,measured,reader,hessian,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_inverse_price

end GroupedInstallation
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

@[reducible] private local instance (priority := 2500) fundedInverseRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)

section FundedInversePurchase
open MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
  Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
  Installation.FirstJetClass Installation.PolarGap Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 GlobalEmbedding.NormalPolar SignedPencilScratch
  DirectedMasterFunding Installation.PulseStageMetricBudget Installation.NativeAccelerationJets
open scoped AtlasParameterInstances MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000

/-- Select the grouped atlas, its coordinate frame and its row bound on
the prescribed metric. The same atlas and bound serve every subsequent
choice of four prices and sampling parameters. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_inverse_price
    {κ : Type*} [DecidableEq κ] {g : Reference.Draft.Metric n M} (requestedJ : ℕ)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos)
      (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (Tg : NativeCompactMarkAtlas inventory.atlas n (materialPulseLower 4) (materialPulseUpper 4))
      (ag : BufferedScalarAtlas Tg.ids n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
        (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
    ∃ rowBound : ℝ, 0 ≤ rowBound ∧ ∀ K fee sampling,
      Endpoint.NativePricedComponentRunWith ag g h7 (fun x ↦ scale • height x) chord gap L α guard hg
        κ K fee sampling (fun F e μ run ↦
          Endpoint.FundedRightInverseRows ag (NativeStress.coordinateEquiv b).toLinearEquiv.symm
            (Fintype.card (Fin inventory.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))) F e μ guard rowBound ∧ run) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hlarge : exactNativeGroupThreshold ≤ n := (le_max_left _ _).trans dimension
  have hg₀ : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans hg₀))
  obtain ⟨b₀,smoothHeight,_,scale,posScale,reserved,chord,gap,_,_,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg₀ g
      (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let height := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ :=
    Reference.exists_c1_reference ((show 3 ≤ 7 by decide).trans h7) reserved
  obtain ⟨_,_,_,_,refSmooth,refImm,_,_,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,_,_,hpos,inventory,_,C,_,_,_,_,_,_,library,w,t,_,_,atRegion⟩ :=
    material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex
    (finCongr (show Module.finrank ℝ (CriticalEmbedding.E n) = n by simp [CriticalEmbedding.E]))
  let f₀ : inventory.Inputs → M → ℝ := fun _ _ ↦ 0
  have hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j) := fun _ ↦ contMDiff_const
  let raw' := affineGlobalField inventory.atlas f₀ (inventory.jetCoordinates t)
  have smoothRaw (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff inventory.atlas (inventory.jetCoordinates t) j)
  let baseCoords : AllCoordinates n hpos (RemainingRegister n) (MasterRegister n) :=
    ((w,fun _ ↦ 1),initialMasterChoices n)
  obtain ⟨ρ,_,sf,_,θ,hθ,sw,_,prog,tubes,_,core,outerSet,d,ds,dw,sites,copies,χ,inner,layer,_,
    code,_,_,pick⟩ := atRegion univ room
  obtain ⟨z,m,_,candidate,main,_,_,coupled,_,_⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have window := NativeMainlineWindow.basic inventory raw' z m ρ sf θ d ds b g
    (materialPulseLower 4) (materialPulseUpper 4) 1 C code main
  obtain ⟨upper,positive,installRows⟩ :=
    Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_inverse_price
      (κ:=κ) (requestedJ:=requestedJ) («D»:=inventory) (raw:=raw')
      (seed:=seed) (hh:=hh) (rawSmooth:=smoothRaw) (core:=core) (copies:=copies)
      (g₀:=reserved) (g:=g) (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields)
      (h₇:=h7) (height:=height) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap)
      (b:=b) (hlarge:=hlarge) (sw:=sw) (choices:=baseCoords) (K₀:=core) (O₀:=outerSet) (dw:=dw)
      (sites:=sites) (rankWindow:=window) (refSmooth:=refSmooth) (refImm:=refImm)
      (regular:=fun i ↦ (inner i).1) (ranged:=fun i ↦ (inner i).2) (hsf:=prog.switch_smooth)
      (hds:=sites.layout.selector_smooth) (hd:=sites.layout.donor_smooth)
      (outer:=sites.layout.selector_plateau) (layer:=layer) (hn:=hn) (hz:=hz) (margins:=bounds) rfl
  obtain ⟨ε,hε,⟨solved,_,program,debits⟩,firsts⟩ :=
    original_copy_firsts_and_election inventory z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
      baseCoords dw (materialPulseLower 4) (materialPulseUpper 4) 1 sites tubes (library.1 θ hθ)
      code C candidate copies coupled upper positive
  exact ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,
    installRows ε ⟨hε.1,hε.2.le⟩ firsts solved debits program⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_inverse_price

end FundedInversePurchase
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
