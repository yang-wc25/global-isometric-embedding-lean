import CriticalEmbedding.Coefficients.NativeBufferedWindowBook
import CriticalEmbedding.Coefficients.NativePaidPrefixCorrection
import CriticalEmbedding.Coefficients.NativeLastMapInstallation
import CriticalEmbedding.Coefficients.NativeFundedReferenceGrade
import CriticalEmbedding.Coefficients.NativeComponentReferenceWindow

/-! The responding graph, its original critical-dimensional installed
map and the finite correction entrance. The actual cap, invoices,
pulse and three frequency ratios all belong to one graph and one
coefficient choice. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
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

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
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

section
open Installation.PolarGap

private theorem installedCapSplit {a b c d y : ℝ} (hb : b ≤ 1)
    (h : y ∈ Ioo (0 : ℝ) (min (min (min a b) c) d)) :
    y ∈ Ioo (0 : ℝ) a ∧ y < b ∧ y ∈ Ioo (0 : ℝ) c ∧ y ∈ Ioc (0 : ℝ) 1 := by
  have first : y < min (min a b) c := h.2.trans_le (min_le_left _ _)
  have pair : y < min a b := first.trans_le (min_le_left _ _)
  have yb : y < b := pair.trans_le (min_le_right _ _)
  exact ⟨⟨h.1,pair.trans_le (min_le_left _ _)⟩,yb,
    ⟨h.1,first.trans_le (min_le_right _ _)⟩,h.1,yb.le.trans hb⟩

private theorem installedScaleBound {m : ℕ} {A τ : ℝ} {t : Fin (m+1) → ℝ}
    (hA : 0 < A) (ht : τ ∈ Ioc (0:ℝ) 1) (ratios : ∀ i, t i ∈ Ioc (0:ℝ) 1) :
    A * totalRatio τ t ≤ A := by
  unfold totalRatio
  exact mul_le_of_le_one_right hA.le
    ((mul_le_of_le_one_right ht.1.le
      (Finset.prod_le_one₀ (fun i _ => (ratios i).1.le) (fun i _ => (ratios i).2))).trans ht.2)

private theorem installedResponseAmplitude (count : ℕ) (a K cb db : ℝ) (ha : 0<a)
    (nn : 0≤K) (hc : 0<cb) (hd : 0<db) :
    ∃ embeddingRadius>0, embeddingRadius≤1 ∧ ∀ A : ℝ, 0<A → A<embeddingRadius →
      (count:ℝ)*(2*((2/a)*(K*A)))≤cb/2 ∧ (count:ℝ)*(2*(K*A))≤db/4 := by
  let horizontalCost := (count:ℝ)*(2*((2/a)*K))
  let V := (count:ℝ)*(2*K)
  have d : 0≤horizontalCost := by dsimp only [horizontalCost]; positivity
  have v : 0≤V := by dsimp only [V]; positivity
  have denD : 0<1+horizontalCost := by linarith
  have denV : 0<1+V := by linarith
  let embeddingRadius := min 1 (min ((cb/2)/(1+horizontalCost)) ((db/4)/(1+V)))
  refine ⟨embeddingRadius,lt_min zero_lt_one (lt_min (div_pos (half_pos hc) denD) (div_pos (by linarith) denV)),
    min_le_left _ _,?_⟩
  intro A hp small
  have inner := small.trans_le (min_le_right _ _)
  have dpaid := (lt_div_iff₀ denD).mp (inner.trans_le (min_le_left _ _))
  have vpaid := (lt_div_iff₀ denV).mp (inner.trans_le (min_le_right _ _))
  dsimp only [horizontalCost] at dpaid
  dsimp only [V] at vpaid
  constructor <;> nlinarith only [dpaid,vpaid,hp]

private theorem installedPrefixRates {Charts : Type*} {Rates : Type*}
    (R : Charts → Rates → ℝ → ℝ → Prop)
    {r₀ r₁ : Rates} {p₀ p₁ ceiling : ℝ}
    (ratesEq : r₀ = r₁) (pulseEq : p₀ = p₁)
    (charts : ∃ old : ℝ, ∀ i, old ≤ ceiling ∧ R i r₀ p₀ old) :
    ∃ cap : ℝ, cap ≤ ceiling ∧ (∀ i, R i r₀ p₀ cap) ∧ (∀ i, R i r₁ p₁ cap) := by
  obtain ⟨old,h⟩ := charts
  have atCap (i : Charts) : R i r₀ p₀ (min old ceiling) := by
    rw [min_eq_left (h i).1]
    exact (h i).2
  refine ⟨min old ceiling,min_le_right _ _,atCap,?_⟩
  rw [← ratesEq,← pulseEq]
  exact atCap

private theorem installedTerminalRates {a₀ a₁ r₀ r₁ bound column : ℝ}
    (ampEq : a₀ = a₁) (ratioEq : r₀ = r₁)
    (narrow : r₀ ≤ bound) (unit : a₀ ≤ 1) (short : r₀ ≤ 1) (quarter : r₀*column ≤ 1/4) :
    r₁ ≤ bound ∧ a₁ ≤ 1 ∧ r₁ ≤ 1 ∧ r₁*column ≤ 1/4 := by
  rw [← ratioEq,← ampEq]
  exact ⟨narrow,unit,short,quarter⟩


-- Purchase the common history before choosing a ratio or amplitude.
-- The two additional estimates must use that same history.
private theorem installedPaidPrices {H : Type*} {F : Type*}
    {Early : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    {Windows : ℝ → ℝ → ℝ → ℝ → ℝ → H → F → Prop}
    {Move Jets : H → ℝ → Prop}
    {Result : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → H → F → ℝ → Prop}
    (start : ∃ initialPrice≥(2:ℝ), ∃ upper>(0:ℝ), ∃ lower>(0:ℝ), ∃ stages>(0:ℝ),
      ∃ column>(0:ℝ), ∃ pre>(0:ℝ), Early initialPrice upper lower stages column pre)
    (book : ∀ upper lower stages column : ℝ, 0<lower → 0≤stages → 0≤column →
      ∃ fund>(0:ℝ), ∃ hist fees, Windows upper lower stages column fund hist fees)
    (motion : ∀ hist, ∃ cost≥(0:ℝ), Move hist cost)
    (position : ∀ hist, ∃ bill≥(0:ℝ), Jets hist bill)
    (finish : ∀ initialPrice upper lower stages column pre, 0<lower → 0<stages → 0<column →
      0<pre → Early initialPrice upper lower stages column pre →
      ∀ fund hist fees, 0<fund → Windows upper lower stages column fund hist fees →
      ∀ cost, 0≤cost → Move hist cost → ∀ bill, 0≤bill → Jets hist bill →
      Result initialPrice upper lower stages column fund hist fees bill) :
    ∃ initialPrice≥(2:ℝ), ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist fees, ∃ bill≥(0:ℝ),
      Result initialPrice upper lower stages column fund hist fees bill := by
  obtain ⟨price,hprice,upper,_,lower,low,stages,hs,column,hc,pre,hpre,early⟩ := start
  obtain ⟨fund,hf,hist,fees,windows⟩ := book upper lower stages column low hs.le hc.le
  obtain ⟨cost,hcost,move⟩ := motion hist
  obtain ⟨bill,hbill,jets⟩ := position hist
  exact ⟨price,hprice,upper,lower,low,stages,hs,column,hc,fund,hf,hist,fees,bill,hbill,
    finish price upper lower stages column pre low hs hc hpre early fund hist fees hf windows
      cost hcost move bill hbill jets⟩

-- The initial price can be retained or forgotten after selecting the same
-- collar, charge and threshold for the incoming request.
private theorem projectInstalledSeed {X : Type*}
    {P : X → ℝ → ℝ → ℝ → Prop} {R : X → ℝ → ℝ → Prop}
    (source : ∃ U : X, ∃ charge>(0:ℝ), ∃ minimum≥(1:ℝ), ∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ), P U charge held initialPrice)
    (project : ∀ U charge held price, 2≤price → P U charge held price → R U charge held) :
    ∃ U : X, ∃ charge>(0:ℝ), ∃ minimum≥(1:ℝ), ∀ held≥minimum, R U charge held := by
  obtain ⟨U,charge,hcharge,minimum,hmin,buy⟩ := source
  refine ⟨U,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨price,hprice,choice⟩ := buy held large
  exact project U charge held price hprice choice

-- Keep the full sequence of prices and both arbitrary caps, changing
-- only the receipt attached to the graph returned for each amplitude.
private theorem projectInstalledPrices {I : Type*} {V : Type*} {H : Type*} {F : Type*}
    {Graph : ℝ → (I → ℝ) → ℝ → ℝ → ℝ → V → Prop}
    {P R : ∀ (upper lower stages column fund : ℝ) (_ : H) (_ : F) (bill τ : ℝ)
      (t : I → ℝ) (A fee η : ℝ) (u : V), Graph τ t A fee η u → Prop}
    (source : ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist : H, ∃ fees : F, ∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ), ∀ amplitudeCap>(0:ℝ), ∃ τ∈Ioc (0:ℝ) 1, τ≤ratioCap ∧
      ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), maxA≤amplitudeCap ∧ ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4), ∃ (u : V) (pl : Graph τ t A fee η u),
        P upper lower stages column fund hist fees bill τ t A fee η u pl)
    (project : ∀ upper lower stages column fund hist fees bill τ t A fee η u pl,
      P upper lower stages column fund hist fees bill τ t A fee η u pl →
      R upper lower stages column fund hist fees bill τ t A fee η u pl) :
    ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist : H, ∃ fees : F, ∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ), ∀ amplitudeCap>(0:ℝ), ∃ τ∈Ioc (0:ℝ) 1, τ≤ratioCap ∧
      ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), maxA≤amplitudeCap ∧ ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4), ∃ (u : V) (pl : Graph τ t A fee η u),
        R upper lower stages column fund hist fees bill τ t A fee η u pl := by
  obtain ⟨upper,lower,low,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,pick⟩ := source
  refine ⟨upper,lower,low,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,hcap,t,ht,maximum,hmax,within,fee,hfee,move⟩ := pick ratioCap hr amplitudeCap ha
  refine ⟨τ,hτ,hcap,t,ht,maximum,hmax,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,actual⟩ := move A hA
  exact ⟨η,hη,u,pl,project upper lower stages column fund hist fees bill τ t A fee η u pl actual⟩

-- The first table only needs the response at unit caps. Its threshold,
-- graph and widths are those of the full component purchase.
private theorem selectInstalledTable {X : Type*} {I : Type*} {V : Type*} {H : Type*} {F : Type*}
    {Graph : ℝ → ℝ → (I → ℝ) → ℝ → ℝ → ℝ → V → Prop}
    {P : ∀ (_ : X) (charge held upper lower stages column fund : ℝ) (_ : H) (_ : F)
      (bill τ : ℝ) (t : I → ℝ) (A fee η : ℝ) (u : V), Graph held τ t A fee η u → Prop}
    {R : ∀ (_ : X) (held τ : ℝ) (t : I → ℝ) (A fee η : ℝ) (u : V),
      Graph held τ t A fee η u → Prop}
    (source : ∃ U : X, ∃ charge>(0:ℝ), ∃ minimum≥(1:ℝ), ∀ held≥minimum,
      ∃ upper : ℝ, ∃ lower>(0:ℝ), ∃ stages>(0:ℝ), ∃ column>(0:ℝ),
      ∃ fund>(0:ℝ), ∃ hist : H, ∃ fees : F, ∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ), ∀ amplitudeCap>(0:ℝ), ∃ τ∈Ioc (0:ℝ) 1, τ≤ratioCap ∧
      ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), maxA≤amplitudeCap ∧ ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4), ∃ (u : V) (pl : Graph held τ t A fee η u),
        P U charge held upper lower stages column fund hist fees bill τ t A fee η u pl)
    (project : ∀ U charge held upper lower stages column fund hist fees bill τ t A fee η u pl,
      P U charge held upper lower stages column fund hist fees bill τ t A fee η u pl →
      R U held τ t A fee η u pl) :
    ∃ U : X, ∃ minimum≥(1:ℝ), ∀ held≥minimum,
      ∃ τ∈Ioc (0:ℝ) 1, ∃ t : I → ℝ, (∀ i, t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ), ∃ fee>(0:ℝ), ∀ A∈Ioo (0:ℝ) maxA, ∃ η∈Ioc (0:ℝ) (1/4),
      ∃ (u : V) (pl : Graph held τ t A fee η u), R U held τ t A fee η u pl := by
  obtain ⟨U,charge,_,minimum,unit,choosePrices⟩ := source
  refine ⟨U,minimum,unit,?_⟩
  intro held lower
  obtain ⟨upper,lo,_,stages,_,column,_,fund,_,hist,fees,bill,_,chooseRates⟩ := choosePrices held lower
  obtain ⟨τ,hτ,_,t,ht,amax,hmax,_,fee,hfee,buy⟩ := chooseRates 1 zero_lt_one 1 zero_lt_one
  refine ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,actual⟩ := buy A hA
  exact ⟨η,hη,u,pl,project U charge held upper lo stages column fund hist fees bill τ t A fee η u pl actual⟩

private abbrev InstalledWidth := Installation.FiniteInstallationFamily.Scale

-- The graph determines the doors from the ordinary and pulse widths.
-- No projection below may change them or the paid terminal width.
private theorem projectInstalledRun {m : ℕ}
    {Table : InstalledWidth → Prop}
    {Pay : InstalledWidth → (Fin m → InstalledWidth) → InstalledWidth → InstalledWidth → Prop}
    {Doors : (Fin m → InstalledWidth) → InstalledWidth → Prop}
    {P R : ∀ (_ : InstalledWidth) (width : Fin m → InstalledWidth) (p e : InstalledWidth),
      Doors width p → Prop}
    (source : ∀ bound>(0:ℝ), ∃ base : InstalledWidth, (base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      Table base ∧ ∃ (width : Fin m → InstalledWidth) (p e : InstalledWidth),
      Pay base width p e ∧ ∃ doors : Doors width p, P base width p e doors)
    (project : ∀ base width p e doors, P base width p e doors → R base width p e doors) :
    ∀ bound>(0:ℝ), ∃ base : InstalledWidth, (base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      Table base ∧ ∃ (width : Fin m → InstalledWidth) (p e : InstalledWidth),
      Pay base width p e ∧ ∃ doors : Doors width p, R base width p e doors := by
  intro bound positive
  obtain ⟨base,hbase,unit,table,width,p,e,pay,doors,rows⟩ := source bound positive
  exact ⟨base,hbase,unit,table,width,p,e,pay,doors,project base width p e doors rows⟩

-- Project the history on the selected graph while preserving every earlier choice.
private theorem projectInstalledHistories {X : Type*} {I : Type*} {V : Type*}
    {Graph : ℝ → ℝ → (I → ℝ) → ℝ → ℝ → ℝ → V → Sort _}
    {P R : ∀ (_ : X) (held τ : ℝ) (t : I → ℝ) (A fee η : ℝ) (u : V),
      Graph held τ t A fee η u → Prop}
    (source : ∃ U : X, ∃ minimum ≥ (1:ℝ), ∀ held ≥ minimum,
      ∃ τ ∈ Ioc (0:ℝ) 1, ∃ t : I → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) 1) ∧
      ∃ maxA > (0:ℝ), ∃ fee > 0, ∀ A ∈ Ioo (0:ℝ) maxA, ∃ η ∈ Ioc (0:ℝ) (1/4),
      ∃ (u : V) (pl : Graph held τ t A fee η u), P U held τ t A fee η u pl)
    (project : ∀ U held τ t A fee η u pl,
      P U held τ t A fee η u pl → R U held τ t A fee η u pl) :
    ∃ U : X, ∃ minimum ≥ (1:ℝ), ∀ held ≥ minimum,
      ∃ τ ∈ Ioc (0:ℝ) 1, ∃ t : I → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) 1) ∧
      ∃ maxA > (0:ℝ), ∃ fee > 0, ∀ A ∈ Ioo (0:ℝ) maxA, ∃ η ∈ Ioc (0:ℝ) (1/4),
      ∃ (u : V) (pl : Graph held τ t A fee η u), R U held τ t A fee η u pl := by
  obtain ⟨U,minimum,ge,buy⟩ := source
  refine ⟨U,minimum,ge,?_⟩
  intro held big
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,run⟩ := buy held big
  refine ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,chosen⟩ := run A hA
  exact ⟨η,hη,u,pl,project U held τ t A fee η u pl chosen⟩

end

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

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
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
local notation "Th" t:arg => Tread B spray q t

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
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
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
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev installedChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => installedChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev installedFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "grade" => installedFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

/-- The unweighted rows bought at the first installation, including every
observation center and the actual terminal width. -/
def OriginalInstalledPositiveRows (G : ℕ) : Prop :=
  ∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers terminalWidth i →
    ∀ j : ℕ, 1≤j → j≤G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth) y‖≤1/2

/-- The first corrected block, including the full physical tensor bound
at this width and the ellipticity of this particular installed map. -/
def OriginalInstalledCorrectionAtOrder (order₀ : ℕ) : Prop :=
  ∀ centers : «ι» → Model,∃ narrow : (terminalWidth:ℝ)≤1,
      (∀ i y,y∈atlas.observationSet centers terminalWidth i → ∀ j≤order₀,
        ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
          (atlas.nativeCharts centers terminalWidth i)) y‖≤entry) ∧
      BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth narrow blocks.block g Fout ((terminalWidth:ℝ)*αt))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
      CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 ∧
        ‖(start₀).low atlas centers terminalWidth‖<guard


def OriginalInstalledCorrectionAt : Prop :=
  ∀ centers : «ι» → Model,∃ narrow : (terminalWidth:ℝ)≤1,
      (∀ i y,y∈atlas.observationSet centers terminalWidth i → ∀ j≤grade,
        ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
          (atlas.nativeCharts centers terminalWidth i)) y‖≤entry) ∧
      BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth narrow blocks.block g Fout ((terminalWidth:ℝ)*αt))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
      CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 ∧
        ‖(start₀).low atlas centers terminalWidth‖<guard

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

/-- The absolute scale can be placed inside every prescribed positive
bound without moving the integer, the rotation, or the horizontal map. -/
def OriginalCorrectionHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)

/-- The same arbitrarily narrow schedule certifies both its correction
entrance and its complete projected-height installation. -/
def OriginalCorrectionHeightHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)

/-- The derivative observations, the height projection and the first
metric block are certified for one and the same finite installation. -/
def OriginalCorrectionReferenceHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        (2≤grade →
          OriginalInstalledReference (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))

/-- The succeeding block receives its full requested reference grade
on the map and width already returned for the first metric block. -/
def OriginalCorrectionFirstTableHistory (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry

/-- The chart costs precede the selected ratios, scalar amplitude and
horizontal map. Its held pulse, terminal map and window starts agree
in the reference, Gram and localized component accounts. -/
def OriginalCorrectionComponentHistory (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        ∃ err : ℝ,FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The radius-independent initial price and the actual initial
tensor at the one width used by the whole terminal family. -/
def OriginalSeedComponentHistory (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The old-error bound applies to the cap inserted into the
particular window attached to each selected start. -/
def OriginalTightSeedHistory (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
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
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The same first run with the positive reference rows before discarding their excess order. -/
def OriginalTightSeedHistoryWithAllRowsAtOrder (order₀ : ℕ) (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAtOrder (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) order₀ ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            G ∧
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
              i center (starts i center) shapeOrder (hist i) (fees i) bill


def OriginalTightSeedHistoryWithAllRows (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            G ∧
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
              i center (starts i center) shapeOrder (hist i) (fees i) bill


set_option maxHeartbeats 12000000 in
/-- Consume one actual component invoice throughout the original graph,
terminal receipts and physical windows. No new collar or charge is elected. -/
theorem elect_original_components_with_component_quote
    (U : PrefixChartCollars atlas bCount) (charge : ℝ) (hcharge : 0<charge)
    (invoices : ∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installedRawDecode (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge)
    (rawOrder : ℕ → ℕ) (cover : ∀ G, G ≤ rawOrder G) (shapeOrder order₀ : ℕ)
    (coversFirst : grade ≤ order₀)
    (ordered : order₀ ≤ max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade)))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    let G := rawOrder (max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade)))
      ∀ (requested : ℕ → ℝ) (positive : ∀ j,0<requested j) (size : ℝ) (positiveSize : 0<size)
        (metricCap : ℝ), WeightMetricAllowance g atlas metricCap → requested 0≤metricCap →
      ∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightSeedHistoryWithAllRowsAtOrder (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requested) (hα:=positive)
            (guard:=size) (hg:=positiveSize) U order₀ initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  classical
  intro G
  have lower : max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade)) ≤ G := cover _
  have orderedRows : order₀ ≤ G := ordered.trans lower
  have shapePaid : shapeOrder+1≤G := (le_max_left _ _).trans lower
  have firstOrder : grade≤G := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans lower
  have nextOrder : (blocks.block 1).grade≤G := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans lower
  have two : 2≤G := ((le_max_left _ _).trans (le_max_right _ _)).trans lower
  have receiptAt (order₀ : ℕ) := elected_terminal_atlas_receipt («D»:=«D») (σ:=χ) (atlas:=atlas) (seed:=seed) (spray:=spray)
    (q:=installedRawDecode (n:=n) q) (weight:=weight) (weak:=weak) (fields:=fields) rawSmooth hn hz order₀ U.patch
    U.patch_open U.observes U.patch_target (fun _ _ => charge) (fun _ _ => hcharge.le)
  let lead := (receiptAt order₀).choose
  let highLead := (receiptAt G).choose
  intro requested positiveReq size sizePos metricCap geom first
  let startPrice := installedQuarticAmplitude atlas blocks requested size sizePos
  have spec₀ := installedQuarticAmplitude_spec atlas blocks requested positiveReq size sizePos
  obtain ⟨minimum,one,limit⟩ := terminal_receipt_error_allowance lead startPrice spec₀.1
  refine ⟨minimum,one,?_⟩
  intro held big
  have ge := one.trans big
  have posHeld := zero_lt_one.trans_le ge
  refine installedPaidPrices (H:=«ι» → HistoryPrices) (F:=«ι» → FundedShapeCaps)
    (original_preterminal_seed_height
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) U G refSmooth refImm regular ranged posHeld solved prices hn hz)
    (invoices G held ge)
    (elected_atlas_displacement_price («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installedRawDecode (n:=n) q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      rawSmooth U.patch U.patch_open U.observes U.patch_target (fun _ _ => charge))
    (elected_atlas_position_jets («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installedRawDecode (n:=n) q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      rawSmooth G U.patch U.patch_open U.observes U.patch_target (fun _ _ => charge) (fun _ _ => hcharge.le)) ?_
  intro initialPrice upper lower stages columnPrice Kpre low hst hcol Kpos early
    fund hist fees hfund windows Kterm Knn move Bjet hnnJet positionJets
  obtain ⟨Ajet,AjetPos,jetQuarter⟩ := terminal_amplitude_reference_quarter Bjet hnnJet
  let cb' := if 0<cb then cb else (1:ℝ)
  let db' := if 0<db then db else (1:ℝ)
  have cp : 0<cb' := by dsimp only [cb']; split_ifs with h <;> first | exact h | exact zero_lt_one
  have dp : 0<db' := by dsimp only [db']; split_ifs with h <;> first | exact h | exact zero_lt_one
  obtain ⟨αEmb,posEmb,oneEmb,buyEmb⟩ :=
    installedResponseAmplitude (bCount+2) lower (Kpre+Kterm) cb' db' low (add_nonneg Kpos.le Knn) cp dp
  -- Both orders use the history of this particular chart purchase.
  have receiptFor (order₀ : ℕ) := (receiptAt order₀).choose_spec.2 held ge hist
  let tail := (receiptFor order₀).choose
  let highTail := (receiptFor G).choose
  have reservedRows := (receiptFor order₀).choose_spec.2
  have highReceipts := (receiptFor G).choose_spec.2
  obtain ⟨budget,hbudget,allow⟩ := limit held big tail (receiptFor order₀).choose_spec.1
  have target : 0<startPrice/4 := div_pos spec₀.1 (by norm_num)
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,ht,ratioSmall,smallτ,pulseQuarter,err⟩ := terminal_ratio_under_paid_cap bCount
    (startPrice/4) budget fund columnPrice ratioCap target hbudget hfund hcol.le ratioPos
  have ratesOffer := early (startPrice/4) target τ ht startPrice spec₀.1
  let t := ratesOffer.choose
  have ratios := ratesOffer.choose_spec.1
  have errorOffer := ratesOffer.choose_spec.2
  let err₀ := errorOffer.choose
  have amplitudeOffer := errorOffer.choose_spec.2
  let amax := amplitudeOffer.choose
  have hmax := amplitudeOffer.choose_spec.1
  have feeOffer := amplitudeOffer.choose_spec.2
  let fee := feeOffer.choose
  have hfee := feeOffer.choose_spec.1
  have response := feeOffer.choose_spec.2
  refine ⟨τ,ht,ratioSmall,t,ratios,min (min (min amax αEmb) Ajet) amplitudeCap,
    lt_min (lt_min (lt_min hmax posEmb) AjetPos) ampPos,min_le_right _ _,fee,hfee,?_⟩
  intro A hA
  have bounds := installedCapSplit oneEmb hA
  have jetA := bounds.2.2.1
  have smallA := bounds.2.2.2
  have okA := bounds.1
  have atA := response A okA
  have posLast := atA.1
  have unitLast := atA.2.1
  have tolerance := atA.2.2
  let η := tolerance.choose
  have horizontal := tolerance.choose_spec.2
  let u := horizontal.choose
  have pl := horizontal.choose_spec.choose
  have responseAt := horizontal.choose_spec.choose_spec
  refine ⟨η,tolerance.choose_spec.1,u,pl,?_⟩
  have onGraph := windows u height s pl.smooth hh pl.immersive pl.door pl.graph_smooth
  let cut := onGraph.choose
  have windowAt := onGraph.choose_spec.2
  have paidEmb := buyEmb A hA.1 bounds.2.1
  simp only [cb', db', if_pos pl.height_margin.1, if_pos pl.height_margin.2.1] at paidEmb
  intro bound positive
  have scaleOffer := responseAt.2.2 (min bound cut) (lt_min positive onGraph.choose_spec.1)
  let base := scaleOffer.choose
  have atBase := scaleOffer.choose_spec
  have hbase := atBase.1
  have small := atBase.2.1
  have rawTables := atBase.2.2.1
  have widthOffer := atBase.2.2.2
  let width := widthOffer.choose
  have pulseOffer := widthOffer.choose_spec
  let p := pulseOffer.choose
  have terminalOffer := pulseOffer.choose_spec
  let e := terminalOffer.choose
  have atWidths := terminalOffer.choose_spec
  have pay := atWidths.1
  have initialBound := atWidths.2.1
  have fixed := atWidths.2.2.1
  have prefixMove := atWidths.2.2.2.1
  have floor := atWidths.2.2.2.2.1
  have doors := atWidths.2.2.2.2.2
  have metricPayment := pay.lower_order firstOrder
  have metricTable := original_table_lower_order rawTables firstOrder
  refine ⟨base,hbase.trans (min_le_left _ _),small,metricTable,width,p,e,metricPayment,doors,?_⟩
  let data' := recipe held
  let L := A/(base:ℝ)
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let F' := criticalF u
  have idents := paid_chart_rate_identities U data' bank F' G t τ (startPrice/4) A base width p e pay
  have ordinaryRates := idents.1
  have hp := idents.2.1
  have he := idents.2.2.1
  have hτ := idents.2.2.2
  have chartRates := installedPrefixRates
    (fun (i : «ι») (rates : Fin bCount → ℝ) (pulse fee₀ : ℝ) =>
      PrefixChartReadings data' bank F' (atlas.chart i) (U.patch i) G width p
        rates pulse L upper lower columnPrice fee₀)
    ordinaryRates hp fixed.2
  let cap := chartRates.choose
  have capBound := chartRates.choose_spec.1
  have readOld := chartRates.choose_spec.2.1
  have readNew := chartRates.choose_spec.2.2
  have terminalRates := installedTerminalRates he hτ smallτ unitLast ht.2 pulseQuarter
  have installed := windowAt base (hbase.trans (min_le_right _ _)) width p e t τ (startPrice/4) A err₀ pay fixed
  have all := paid_prefix_registered_entrance_at_order (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=requested) (hα:=positiveReq) (guard:=size) (hg:=sizePos) (U:=U)
    order₀ coversFirst t τ cap budget charge lead tail base small hist
    (pay.lower_order orderedRows) rfl rfl rfl (original_table_lower_order rawTables orderedRows) refSmooth refImm regular ranged hsf hds hd
    posHeld hn hz solved metricCap geom first posLast unitLast reservedRows allow (err t ratios A smallA cap capBound)
  have bought (i : «ι») (y : Model) := elected_component_chart_change_rates («D»:=«D») (seed:=seed) (spray:=spray) (q:=installedRawDecode (n:=n) q)
    (held:=held) (core:=core) (copies:=copies) (h₇:=h₇) (chart:=atlas.chart i) (K:=tsupport (atlas.cutoff i))
    (U:=U.patch i) (J:=G) (fund:=fund) (e:=e) (cap:=cap) (hu:=pl.smooth) (hv:=hh)
      (hi:=pl.immersive) (door:=pl.door) (width:=width) (p:=p) (s:=s) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) (B:=B)
    (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A*(termR τ t)) τ doors
    L (fees i) (ord t) (pulseR t) (termR τ t) charge (hist i) y ordinaryRates hp he hτ
    (fun ds => installed ds cap readNew terminalRates.1 terminalRates.2.1 (div_pos hA.1 base.property)
      (ord t) (pulseR t) (termR τ t) i y)
  let heldStart (i : «ι») (y : Model) := Exists.choose (bought i y)
  have heldRows (i : «ι») (y : Model) := Exists.choose_spec (bought i y)
  have byChart (i : «ι») (y : Model) :
      ElectedChartAtRates («D»:=«D») (seed:=seed) (spray:=spray) (q:=installedRawDecode (n:=n) q)
        (held:=held) (core:=core) (copies:=copies) (h₇:=h₇) (chart:=atlas.chart i) (K:=tsupport (atlas.cutoff i))
        (U:=U.patch i) (J:=G) (fund:=fund) (e:=e) (cap:=cap) (hu:=pl.smooth) (hv:=hh)
      (hi:=pl.immersive) (door:=pl.door) (width:=width) (p:=p) (s:=s) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) (B:=B)
        (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A*(termR τ t)) τ doors
        (ord t) (pulseR t) (termR τ t) charge (hist i) y :=
    ⟨heldStart i y,(heldRows i y).1,(heldRows i y).2.1⟩
  constructor
  · intro centers
    exact all centers (fun i => heldStart i (centers i)) (fun _ _ => fund) (fun _ _ => p)
      (fun i => original_window_lower_order (heldRows i (centers i)).1 orderedRows)
      (fun i => (heldRows i (centers i)).2.1)
  · have slope : A*(termR τ t)≤A := installedScaleBound hA.1 ht ratios
    have geomFinal := funded_last_map_height (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors) (rawSmooth:=rawSmooth)
        (core:=core) (copies:=copies) (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
        t base Kpre Kterm lower highLead highTail hist Kpos.le Knn low hA.1 small pay.terminal_below_base
        posLast.le unitLast slope rfl rfl paidEmb.1 paidEmb.2 refSmooth refImm regular ranged hsf hds hd
        posHeld solved responseAt.2.1 floor prefixMove move highReceipts byChart
    have allPositive := funded_all_positive_reference_rows (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors) (rawSmooth:=rawSmooth)
        (core:=core) (copies:=copies) (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
        L upper lower columnPrice Bjet highLead highTail hcol.le terminalRates.2.2.1 terminalRates.2.2.2
        (jetQuarter A jetA _ slope) hist positionJets highReceipts readOld refSmooth refImm regular ranged posHeld solved byChart
    refine ⟨geomFinal,allPositive,err₀,initialBound,fixed,cap,capBound,readOld,heldStart,?_⟩
    · intro i center
      exact funded_reference_window_at (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors) (rawSmooth:=rawSmooth)
        (core:=core) (copies:=copies) (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
        i center (heldStart i center) shapeOrder shapePaid (hist i) (fees i) Bjet highLead highTail
        (positionJets i) (highReceipts i) refSmooth refImm regular ranged posHeld solved
        (heldRows i center).1 (heldRows i center).2.1 (heldRows i center).2.2

/-- The collar, copy charge and complete component invoices are fixed
before the block table and analytic requests. Every later installation
consumes these same witnesses. -/
theorem elect_original_components_before_blocks
    (rawOrder : ℕ → ℕ) (cover : ∀ G, G ≤ rawOrder G) (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),
      (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installedRawDecode (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
      ∀ (blocks : PhysicalTransferBlocks atlas) (order₀ : ℕ),
        (blocks.block 0).grade ≤ order₀ →
        order₀ ≤ max (shapeOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade)) →
        let G := rawOrder (max (shapeOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade)))
          ∀ (requested : ℕ → ℝ) (positive : ∀ j,0<requested j) (size : ℝ) (positiveSize : 0<size)
            (metricCap : ℝ), WeightMetricAllowance g atlas metricCap → requested 0≤metricCap →
          ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
          ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
            ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              OriginalTightSeedHistoryWithAllRowsAtOrder (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
                (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requested) (hα:=positive)
                (guard:=size) (hg:=positiveSize) U order₀ initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  classical
  let U := Classical.choice (exists_prefix_chart_collars atlas bCount)
  have charges := elected_uniform_buffered_component_book («D»:=«D») (σ:=χ)
    (atlas:=atlas) (seed:=seed) (spray:=spray) (q:=installedRawDecode (n:=n) q)
    (weight:=weight) (weak:=weak) (fields:=fields)
    h₇ refSmooth refImm rawSmooth hsf hds hd outer (fun j => ⟨regular j,ranged j⟩)
    layer core copies (@firsts) (contMDiff_pi_module_iff.mp solved.2.1)
  let charge := charges.choose
  have hcharge : 0<charge := charges.choose_spec.1
  have invoices := charges.choose_spec.2 U
  refine ⟨U,charge,hcharge,invoices,?_⟩
  intro blocks order₀ coversFirst ordered
  exact elect_original_components_with_component_quote
    (atlas:=atlas) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    U charge hcharge invoices rawOrder cover shapeOrder order₀ coversFirst ordered
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

/-- Preserve the original public interface by specializing the actual
quote that was elected before the block table. -/
theorem elect_original_components_with_raw_rows
    (rawOrder : ℕ → ℕ) (cover : ∀ G, G ≤ rawOrder G) (shapeOrder order₀ : ℕ)
    (coversFirst : grade ≤ order₀)
    (ordered : order₀ ≤ max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade)))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    let G := rawOrder (max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade)))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),
      ∀ (requested : ℕ → ℝ) (positive : ∀ j,0<requested j) (size : ℝ) (positiveSize : 0<size)
        (metricCap : ℝ), WeightMetricAllowance g atlas metricCap → requested 0≤metricCap →
      ∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightSeedHistoryWithAllRowsAtOrder (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requested) (hα:=positive)
            (guard:=size) (hg:=positiveSize) U order₀ initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  intro G
  obtain ⟨U,charge,hcharge,invoices,install⟩ := elect_original_components_before_blocks
    (atlas:=atlas) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    rawOrder cover shapeOrder refSmooth refImm regular ranged hsf hds hd outer layer
    (@firsts) hn hz solved prices
  exact ⟨U,charge,hcharge,install blocks order₀ coversFirst ordered⟩

theorem elect_original_components_at_order (shapeOrder order₀ : ℕ)
    (coversFirst : grade ≤ order₀)
    (ordered : order₀ ≤ max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade)))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    let G := max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),
      ∀ (requested : ℕ → ℝ) (positive : ∀ j,0<requested j) (size : ℝ) (positiveSize : 0<size)
        (metricCap : ℝ), WeightMetricAllowance g atlas metricCap → requested 0≤metricCap →
      ∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightSeedHistoryWithAllRowsAtOrder (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requested) (hα:=positive)
            (guard:=size) (hg:=positiveSize) U order₀ initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  exact elect_original_components_with_raw_rows (atlas:=atlas) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (fun G => G) (fun _ => le_rfl) shapeOrder order₀ coversFirst ordered
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

theorem elect_original_components_before_entry (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    let G := max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),
      ∀ (requested : ℕ → ℝ) (positive : ∀ j,0<requested j) (size : ℝ) (positiveSize : 0<size)
        (metricCap : ℝ), WeightMetricAllowance g atlas metricCap → requested 0≤metricCap →
      ∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightSeedHistoryWithAllRows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requested) (hα:=positive)
            (guard:=size) (hg:=positiveSize) U initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  exact elect_original_components_at_order (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    shapeOrder grade le_rfl (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

local notation "paidSeedGraph" =>
  (fun (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb) =>
    OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)

/-- The original correction entrance at the prescribed analytic table and guard.
The chart collars and component invoice come from the same installation. -/
theorem elect_original_tight_seed_history_with_all_rows (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    let G := max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightSeedHistoryWithAllRows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  classical
  intro G
  have offer := elect_original_components_before_entry
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) shapeOrder refSmooth refImm regular ranged hsf hds
    hd outer layer (@firsts) hn hz solved prices
  have charges := offer.choose_spec
  exact ⟨offer.choose,charges.choose,charges.choose_spec.1,
    charges.choose_spec.2 analytic hα guard hg metricCap geom first⟩


/-- Projection to the original two bounds and the next block's first-derivative
table. All existential witnesses are those of the same installation. -/
theorem elect_original_tight_seed_history (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    let G := max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightSeedHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  intro G
  refine projectInstalledSeed (elect_original_tight_seed_history_with_all_rows
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) shapeOrder refSmooth refImm
    regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U charge held price floor scheduled
  refine ⟨price,floor,?_⟩
  refine projectInstalledPrices (Graph:=paidSeedGraph held) (H:=«ι» → HistoryPrices)
    (F:=«ι» → FundedShapeCaps) scheduled ?_
  intro upper lower stages column fund hist fees bill τ t A fee η u pl run
  refine projectInstalledRun (m:=bCount) run ?_
  intro base width p e doors rows
  obtain ⟨entrance,height,allRows,remaining⟩ := rows
  have two:2≤G := (le_max_left _ _).trans (le_max_right _ _)
  have next:(blocks.block 1).grade≤G :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have payment₁ := positive_rows_to_first_table (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (atlas:=atlas) (blocks.block 1).grade G (blocks.block 0).ε
    entry (entrySpec).1.le (entrySpec).2.1.le (blocks.block 0).ε_pos.le two next height.1 allRows
  exact ⟨entrance,height,payment₁,remaining⟩

/-- Forget the numerical cap when only weak, chart and component
readings are requested. -/
theorem elect_original_seed_component_history (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    let G := max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalSeedComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  intro G
  refine projectInstalledSeed (elect_original_tight_seed_history
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) shapeOrder refSmooth refImm
    regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U charge held price floor scheduled
  refine ⟨price,floor,?_⟩
  refine projectInstalledPrices (Graph:=paidSeedGraph held) (H:=«ι» → HistoryPrices)
    (F:=«ι» → FundedShapeCaps) scheduled ?_
  intro upper lower stages column fund hist fees bill τ t A fee η u pl run
  refine projectInstalledRun (m:=bCount) run ?_
  intro base width p e doors rows
  obtain ⟨entrance,height,refs,err,initialBounds,fixed,cap,_,rest⟩ := rows
  exact ⟨entrance,height,refs,err,initialBounds,fixed,cap,rest⟩

/-- Projection of the stronger program to the original chart receipt. -/
theorem elect_original_installed_component_history (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    let G := max (shapeOrder+1) (max 2 (max grade (blocks.block 1).grade))
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
      ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
      ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalCorrectionComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by
  intro G
  refine projectInstalledSeed (elect_original_seed_component_history
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) shapeOrder refSmooth refImm
    regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U charge held price floor scheduled
  refine projectInstalledPrices (Graph:=paidSeedGraph held) (H:=«ι» → HistoryPrices)
    (F:=«ι» → FundedShapeCaps) scheduled ?_
  intro upper lower stages column fund hist fees bill τ t A fee η u pl run
  refine projectInstalledRun (m:=bCount) run ?_
  intro base width p e doors rows
  obtain ⟨entrance,height,firstTable,err,_,fixed,localRows⟩ := rows
  exact ⟨entrance,height,firstTable,err,fixed,localRows⟩

/-- Election of the original installed correction state. The graph
response uses the actual smooth integer-coupled scalar family and its
fixed protected copies. The local bounds in the conclusion are
evaluated on the resulting last map. -/
theorem elect_original_installed_first_table
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    ∃ U : PrefixChartCollars atlas bCount,∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ τ∈Ioc (0:ℝ) 1,∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalCorrectionFirstTableHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U held τ t A fee η u pl := by
  refine selectInstalledTable (Graph:=paidSeedGraph) (H:=«ι» → HistoryPrices)
    (F:=«ι» → FundedShapeCaps)
    (elect_original_installed_component_history (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) 1
      refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U charge held upper lower stages column fund hist fees bill τ t A fee η u pl actual
  refine projectInstalledRun (m:=bCount) actual ?_
  intro base width p e doors rows
  exact ⟨rows.1,rows.2.1,rows.2.2.1⟩

/-- Election of the original installed correction state. The graph
response uses the actual smooth integer-coupled scalar family and its
fixed protected copies. The local bounds in the conclusion are
evaluated on the resulting last map. -/
theorem elect_original_installed_correction_with_reference
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    ∃ U : PrefixChartCollars atlas bCount,∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ τ∈Ioc (0:ℝ) 1,∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalCorrectionReferenceHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U held τ t A fee η u pl := by
  refine projectInstalledHistories (Graph:=paidSeedGraph) (elect_original_installed_first_table
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U held τ t A fee η u pl chosen
  refine projectInstalledRun (m:=bCount) chosen ?_
  intro base width p e doors rows
  exact ⟨rows.1,rows.2.1,fun _ centers => (rows.2.2 centers).1⟩


/-- Election of the original installed correction state. The graph
response uses the actual smooth integer-coupled scalar family and its
fixed protected copies. The local bounds in the conclusion are
evaluated on the resulting last map. -/
theorem elect_original_installed_correction_with_height
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    ∃ U : PrefixChartCollars atlas bCount,∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ τ∈Ioc (0:ℝ) 1,∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalCorrectionHeightHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U held τ t A fee η u pl := by
  refine projectInstalledHistories (Graph:=paidSeedGraph) (elect_original_installed_correction_with_reference
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U held τ t A fee η u pl chosen
  refine projectInstalledRun (m:=bCount) chosen ?_
  intro base width p e doors rows
  exact ⟨rows.1,rows.2.1⟩


/-- Election of the original installed correction state. The graph
response uses the actual smooth integer-coupled scalar family and its
fixed protected copies. The local bounds in the conclusion are
evaluated on the resulting last map. -/
theorem elect_original_installed_correction
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    ∃ U : PrefixChartCollars atlas bCount,∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ τ∈Ioc (0:ℝ) 1,∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
      ∃ maxA>(0:ℝ),∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalCorrectionHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) U held τ t A fee η u pl := by
  refine projectInstalledHistories (Graph:=paidSeedGraph) (elect_original_installed_correction_with_height
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices metricCap geom first) ?_
  intro U held τ t A fee η u pl chosen
  refine projectInstalledRun (m:=bCount) chosen ?_
  intro base width p e doors rows
  exact rows.1

#print axioms installedResponseAmplitude
#print axioms installedCapSplit
#print axioms installedScaleBound
#print axioms installedPrefixRates
#print axioms installedTerminalRates
#print axioms installedPaidPrices
#print axioms projectInstalledSeed
#print axioms projectInstalledPrices
#print axioms selectInstalledTable
#print axioms projectInstalledRun
#print axioms projectInstalledHistories
#print axioms elect_original_components_before_entry
#print axioms elect_original_tight_seed_history_with_all_rows
#print axioms elect_original_tight_seed_history
#print axioms elect_original_seed_component_history
#print axioms elect_original_installed_component_history
#print axioms elect_original_installed_first_table
#print axioms elect_original_installed_correction_with_reference
#print axioms elect_original_installed_correction_with_height
#print axioms elect_original_installed_correction
#print axioms OriginalInstalledPositiveRows
#print axioms OriginalInstalledCorrectionAt
#print axioms OriginalCorrectionHistory
#print axioms OriginalCorrectionHeightHistory
#print axioms OriginalCorrectionReferenceHistory
#print axioms OriginalCorrectionFirstTableHistory
#print axioms OriginalCorrectionComponentHistory
#print axioms OriginalSeedComponentHistory
#print axioms OriginalTightSeedHistory
#print axioms OriginalTightSeedHistoryWithAllRows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
