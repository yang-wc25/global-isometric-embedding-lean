import CriticalEmbedding.Coefficients.NativePolarAxisInstallation
import CriticalEmbedding.Coefficients.NativePolarTerminalBudgets
import CriticalEmbedding.Coefficients.NativeTwoColumnSchedule
import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance
import CriticalEmbedding.Coefficients.NativeElectedShapeJetWindow
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt

/-! Choose the smoothing tolerance at the fixed value two before
buying the initial quartic entry. All later shape costs use precisely
the program, ratios, critical map and width of that entry. -/

noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

private theorem prepaid_at_bound {cut : ℝ} {rate : Prop} {checks : ℝ → Prop}
    (pay : ∀ old : ℝ, old ≤ cut → rate ∧ checks old) :
    rate ∧ ∀ old : ℝ, old ≤ cut → checks old :=
  ⟨(pay cut le_rfl).1, fun old h => (pay old h).2⟩

private abbrev prepaidChoices {m : ℕ} (P : ℝ → (Fin (m+1) → ℝ) → ℝ → ℝ → Prop) : Prop :=
  ∀ rc > (0:ℝ), ∀ ac > (0:ℝ), ∃ τ ∈ Ioc (0:ℝ) 1, τ ≤ rc ∧
  ∃ t : Fin (m+1) → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) 1) ∧ ∃ top > (0:ℝ), top ≤ ac ∧
  ∃ fee > (0:ℝ), ∀ A ∈ Ioo (0:ℝ) top, P τ t fee A

private theorem prepaid_restrict {m : ℕ} {P Q : ℝ → (Fin (m+1) → ℝ) → ℝ → ℝ → Prop}
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (pick : prepaidChoices P)
    (go : ∀ (τ : ℝ) (t : Fin (m+1) → ℝ) (fee A : ℝ), τ ∈ Ioc (0:ℝ) r → A ∈ Ioc (0:ℝ) a →
      (∀ i, t i ∈ Ioc (0:ℝ) 1) → P τ t fee A → Q τ t fee A) : prepaidChoices Q := by
  intro rc hrc ac hac
  obtain ⟨τ,hτ,tr,t,ht,top,pt,atop,fee,pf,get⟩ :=
    pick (min rc r) (lt_min hrc hr) (min ac a) (lt_min hac ha)
  refine ⟨τ,hτ,tr.trans (min_le_left _ _),t,ht,top,pt,atop.trans (min_le_left _ _),fee,pf,?_⟩
  intro A hA
  exact go τ t fee A ⟨hτ.1,tr.trans (min_le_right _ _)⟩
    ⟨hA.1,(hA.2.le.trans atop).trans (min_le_right _ _)⟩ ht (get A hA)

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
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev prepaidRawDecode :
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

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (prepaidRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
local notation "bCount" => «D».beforePulse
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε


open Correction.Phase1 GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held:arg u:arg smoothPl:arg immersivePl:arg doorPl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    smoothPl hh immersivePl doorPl rooms names
local notation "fraction" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)


open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "shapeRoom" roomIndex:arg roomRadius:arg a:arg order:arg charge:arg radius:arg held:arg hist₀:arg η:arg late:arg => ElectedShapeChartRoom
  («D»:=«D») (seed:=seed) (spray:=spray) (q:=prepaidRawDecode (n:=n) q) (σ:=χ) (weight:=weight)
  (weak:=weak) (fields:=fields) (h:=qFrame) material (atlas.chart roomIndex) rawSmooth order
  (Metric.closedBall (atlas.chart roomIndex a) (roomRadius/8))
  (Metric.ball (atlas.chart roomIndex a) (roomRadius/4)) charge radius held hist₀ η late

local notation "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)
local notation "columnRoom" h:arg η:arg cost:arg => TwoColumnRoom (n:=n) (d:=criticalDim n) (p:=criticalDim n)
  (q:=qFrame) (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2) h η cost

/-- One physical election selects the early tolerance and its guard,
the held threshold, the history and complete reader prices, and then
the terminal ratio and slope. The terminal old error appearing in the
last inequalities is that of the same funded prefix. -/
theorem elect_original_prepaid_shape_history_observed (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
            shapeOrder bCount qFrame upper lower lp ⟨column,cp.le⟩ ⟨bill,bp⟩ ⟨axisPrice,xp.le⟩ 2
          ∃ tiny>(0:ℝ),∃ late>(0:ℝ),∃ reader threshold : ↥rooms.centers→ℝ,
            (∀ a,0<reader a) ∧ (∀ a,0<threshold a) ∧
            (∀ a,shapeRoom (rooms.chart a.1) (rooms.radius a.1) a.1 shapeOrder charge tolerance held (costs a) tiny late) ∧
            (∀ a,columnRoom (costs a) (threshold a) (reader a)) ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            τ*(2*(1+(2:ℝ))*axisPrice)≤1 ∧
            (∀ old : ℝ, old≤τ^2*((installedQuarticAmplitude atlas chosen initial room positive)/4)/((bCount:ℝ)+2) →
              ∀ a : ↥rooms.centers, A*totalRatio τ t≤tiny ∧ old+τ+A*totalRatio τ t≤late ∧
                  A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) ∧
            OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨cap₂,pos₂,one₂,smoothing⟩ :=
    exists_original_two_column_smoothing (q:=qFrame) g atlas material tolerance hTolerance
  obtain ⟨L,α,r,hL,hα,hr,one,atGuard⟩ := elect_original_tight_polar_history_observed
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨cap₂,pos₂,one₂,smoothing,L,α,min r cap₂,hL,hα,lt_min hr pos₂,
    (min_le_left _ _).trans one,min_le_right _ _,?_⟩
  intro guard hguard guarded comparison velocity
  obtain ⟨chosen,qprice,mc,mcPos,metric,atRequest⟩ :=
    atGuard guard hguard (guarded.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,qprice,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨U,rooms,charge,posCharge,h₀,one₀,quoted⟩ := atRequest request req
  let Idx := ↥rooms.centers
  let chart (a : Idx) := atlas.chart (rooms.chart a.1)
  let K (a : Idx) := Metric.closedBall ((chart a) a.1) (rooms.radius a.1/8)
  let Ω (a : Idx) := Metric.ball ((chart a) a.1) (rooms.radius a.1/4)
  have nested (a : Idx) : K a⊆Ω a :=
    Metric.closedBall_subset_ball (by linarith only [rooms.positive a.1] : rooms.radius a.1/8 < rooms.radius a.1/4)
  have target (a : Idx) : Ω a⊆(chart a).target := by
    intro x hx
    have hr := rooms.positive a.1
    have inside := rooms.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a.1/4≤rooms.radius a.1 by linarith only [hr]) hx))
    exact U.patch_target _ inside.1
  obtain ⟨cmin,oneC,summer⟩ := exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=prepaidRawDecode (n:=n) q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) material rawSmooth chart (fun a => atlas.smoothChart (rooms.chart a.1))
    shapeOrder hShape K Ω (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
    nested target (fun _ => charge) (fun _ => tolerance) (fun _ => posCharge.le) (fun _ => hTolerance)
  refine ⟨U,rooms,charge,posCharge,max h₀ cmin,one₀.trans (le_max_left _ _),?_⟩
  intro held large
  obtain ⟨ax,hx,R,hR,B₀,a₀,ha,P,hP,columnPrice,hc,fund,hf,hist,fees,bill,hb,pick⟩ :=
    quoted held ((le_max_left _ _).trans large)
  refine ⟨ax,hx,R,hR,B₀,a₀,ha,P,hP,columnPrice,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro costs
  obtain ⟨tiny,htiny,late,hlate,roomsPaid⟩ :=
    summer held ((le_max_right _ _).trans large) costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,colPaid,t₀,posT,aMax,posA,_,_,spend⟩ :=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs ax tiny late hx.le htiny hlate
  refine ⟨tiny,htiny,late,hlate,reader,threshold,readerPos,thresholdPos,roomsPaid,colPaid,?_⟩
  refine prepaid_restrict (m := bCount) posT posA pick ?_
  intro τ t fee A hτ hA ht graphAt
  obtain ⟨η,hη,u,pl,history⟩ := graphAt
  let amp := installedQuarticAmplitude atlas chosen initial guard hguard
  have ampOne : amp≤1 := (installedQuarticAmplitude_spec atlas chosen initial hp guard hguard).2.1.le
  have selected (old : ℝ) (bound : old≤τ^2*(amp/4)/((bCount:ℝ)+2)) :=
    spend (m := bCount) τ A amp old t hτ hA ht ampOne bound
  have paid := prepaid_at_bound selected
  exact ⟨η,hη,u,pl,paid.1,paid.2,history⟩

/-- Elect smoothing rooms against the same first quartic purchase and its original witnesses. -/
theorem elect_full_quartic_prepaid_shape_history (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
            fullOrder bCount qFrame upper lower lp ⟨column,cp.le⟩ ⟨bill,bp⟩ ⟨axisPrice,xp.le⟩ 2
          ∃ tiny>(0:ℝ),∃ late>(0:ℝ),∃ reader threshold : ↥rooms.centers→ℝ,
            (∀ a,0<reader a) ∧ (∀ a,0<threshold a) ∧
            (∀ a,shapeRoom (rooms.chart a.1) (rooms.radius a.1) a.1 fullOrder charge tolerance held (costs a) tiny late) ∧
            (∀ a,columnRoom (costs a) (threshold a) (reader a)) ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            τ*(2*(1+(2:ℝ))*axisPrice)≤1 ∧
            (∀ old : ℝ, old≤τ^2*((installedQuarticAmplitude atlas chosen initial room positive)/4)/((bCount:ℝ)+2) →
              ∀ a : ↥rooms.centers, A*totalRatio τ t≤tiny ∧ old+τ+A*totalRatio τ t≤late ∧
                  A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) ∧
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  intro fullOrder
  have hOrder:1≤fullOrder:=hShape.trans (le_max_left _ _)
  obtain ⟨cap₂,pos₂,one₂,smoothing⟩ :=
    exists_original_two_column_smoothing (q:=qFrame) g atlas material tolerance hTolerance
  obtain ⟨L,α,r,hL,hα,hr,one,atGuard⟩ := elect_full_quartic_polar_history
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨cap₂,pos₂,one₂,smoothing,L,α,min r cap₂,hL,hα,lt_min hr pos₂,
    (min_le_left _ _).trans one,min_le_right _ _,?_⟩
  intro guard hguard guarded comparison velocity
  obtain ⟨chosen,qprice,paidOrder,exactOrder,mc,mcPos,metric,atRequest⟩ :=
    atGuard guard hguard (guarded.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,qprice,paidOrder,exactOrder,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨U,rooms,charge,posCharge,h₀,one₀,quoted⟩ := atRequest request req
  let Idx := ↥rooms.centers
  let chart (a : Idx) := atlas.chart (rooms.chart a.1)
  let K (a : Idx) := Metric.closedBall ((chart a) a.1) (rooms.radius a.1/8)
  let Ω (a : Idx) := Metric.ball ((chart a) a.1) (rooms.radius a.1/4)
  have nested (a : Idx) : K a⊆Ω a :=
    Metric.closedBall_subset_ball (by linarith only [rooms.positive a.1] : rooms.radius a.1/8 < rooms.radius a.1/4)
  have target (a : Idx) : Ω a⊆(chart a).target := by
    intro x hx
    have hr := rooms.positive a.1
    have inside := rooms.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a.1/4≤rooms.radius a.1 by linarith only [hr]) hx))
    exact U.patch_target _ inside.1
  obtain ⟨cmin,oneC,summer⟩ := exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=prepaidRawDecode (n:=n) q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) material rawSmooth chart (fun a => atlas.smoothChart (rooms.chart a.1))
    fullOrder hOrder K Ω (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
    nested target (fun _ => charge) (fun _ => tolerance) (fun _ => posCharge.le) (fun _ => hTolerance)
  refine ⟨U,rooms,charge,posCharge,max h₀ cmin,one₀.trans (le_max_left _ _),?_⟩
  intro held large
  obtain ⟨ax,hx,R,hR,B₀,a₀,ha,P,hP,columnPrice,hc,fund,hf,hist,fees,bill,hb,pick⟩ :=
    quoted held ((le_max_left _ _).trans large)
  refine ⟨ax,hx,R,hR,B₀,a₀,ha,P,hP,columnPrice,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro costs
  obtain ⟨tiny,htiny,late,hlate,roomsPaid⟩ :=
    summer held ((le_max_right _ _).trans large) costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,colPaid,t₀,posT,aMax,posA,_,_,spend⟩ :=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs ax tiny late hx.le htiny hlate
  refine ⟨tiny,htiny,late,hlate,reader,threshold,readerPos,thresholdPos,roomsPaid,colPaid,?_⟩
  refine prepaid_restrict (m := bCount) posT posA pick ?_
  intro τ t fee A hτ hA ht graphAt
  obtain ⟨η,hη,u,pl,history⟩ := graphAt
  let amp := installedQuarticAmplitude atlas chosen initial guard hguard
  have ampOne : amp≤1 := (installedQuarticAmplitude_spec atlas chosen initial hp guard hguard).2.1.le
  have selected (old : ℝ) (bound : old≤τ^2*(amp/4)/((bCount:ℝ)+2)) :=
    spend (m := bCount) τ A amp old t hτ hA ht ampOne bound
  have paid := prepaid_at_bound selected
  exact ⟨η,hη,u,pl,paid.1,paid.2,history⟩

/-- Retain the numerical statement for callers using the original quartic prices. -/
theorem elect_original_prepaid_shape_history (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
            shapeOrder bCount qFrame upper lower lp ⟨column,cp.le⟩ ⟨bill,bp⟩ ⟨axisPrice,xp.le⟩ 2
          ∃ tiny>(0:ℝ),∃ late>(0:ℝ),∃ reader threshold : ↥rooms.centers→ℝ,
            (∀ a,0<reader a) ∧ (∀ a,0<threshold a) ∧
            (∀ a,shapeRoom (rooms.chart a.1) (rooms.radius a.1) a.1 shapeOrder charge tolerance held (costs a) tiny late) ∧
            (∀ a,columnRoom (costs a) (threshold a) (reader a)) ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            τ*(2*(1+(2:ℝ))*axisPrice)≤1 ∧
            (∀ old : ℝ, old≤τ^2*((installedQuarticAmplitude atlas chosen initial room positive)/4)/((bCount:ℝ)+2) →
              ∀ a : ↥rooms.centers, A*totalRatio τ t≤tiny ∧ old+τ+A*totalRatio τ t≤late ∧
                  A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) ∧
            OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,elect⟩ := elect_original_prepaid_shape_history_observed
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩

#print axioms prepaidChoices
#print axioms prepaid_at_bound
#print axioms prepaid_restrict
#print axioms elect_original_prepaid_shape_history_observed
#print axioms elect_full_quartic_prepaid_shape_history
#print axioms elect_original_prepaid_shape_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
