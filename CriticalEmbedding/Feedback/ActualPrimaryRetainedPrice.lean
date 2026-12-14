import CriticalEmbedding.Feedback.ActualPrimaryBilled
import CriticalEmbedding.Feedback.ActualPrimaryVisitPrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade GlobalEmbedding.Continuation
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09 Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets
open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.NewBatch08 SignedPencils.P04 Endpoint.GaussianPrimary
open scoped BigOperators ContDiff Topology NNReal Classical Manifold
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 36000

variable {n h : ℕ} {M L : Type*} [Fintype L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- The representatives are fixed before the slot, moment, order and
observation region. Each later price uses that same visit in both sums. -/
abbrev OriginalSpatialSiteRoom.RegisteredActualRetainedPrices
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (c : X)
    (w : Pos) (L₀ : ℕ) (source : X → ℝ) (guard : Set X) (F H : M → Y)
    (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ) (J : ℕ) (positionPrice : ℝ) (stage : ℕ)
    (Gate : Prop) (ord : ℕ) (cG G₀ freq Bβ B₁ invoice : ℝ) : Prop :=
  let ob := site.chart o
  let d₂ := registeredPrimaryWidth w
  let field := R.packet.original j
  let addr := (c,field.offset c+R.packet.samplingRadius • (R.packet.key j θ).val)
  let ξ := field.frequency addr
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ))
    (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d₂:ℝ)^2)
  let I := Finset.range (L₀+1)
  ∃ (χ : ℕ → X → ℝ) (U V : ℕ → M → Y)
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) (sv : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)),
    F = ∑ i ∈ I, U i ∧ H = ∑ i ∈ I, V i ∧
    (∀ i, tsupport (χ i) ⊆ guard) ∧
    (∀ i, tsupport (U i) ⊆ ob.symm '' tsupport (χ i)) ∧
    (∀ i, tsupport (V i) ⊆ ob.symm '' tsupport (χ i)) ∧
    (∀ i, (fun z => χ i z * source z) = source) ∧
    (∀ i : Fin (L₀+1),
      let δₚ : Pos := ⟨(d₂:ℝ)^2,pow_pos d₂.property 2⟩
      let amount := positionPrice*(bill i/(d₂:ℝ))
      ForcingJet J δₚ ob.target ob.target (U i.val ∘ (ob.symm : X → M)) amount ∧
      ForcingJet J δₚ ob.target ob.target (V i.val ∘ (ob.symm : X → M)) amount) ∧
    (∀ i : Fin (L₀+1), Gate →
      let e := blockExponent stage
      let h₀ := site.amplitude
      let mesh : Pos := ⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ForcingJet (grade i.val+1) mesh univ univ (χ i.val) positionPrice ∧
      (d₂:ℝ) ≤ mesh ∧ (d₂:ℝ) ≤ 33*h₀^(e/2-e/640)/128 ∧
      33*h₀^(e/2-e/640)/128 ≤ 1) ∧
    ∀ (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slot : Fin W.weight.count)
      (phase : (ℕ⊕ℕ) → X → ℝ) (length : (ℕ⊕ℕ) → ℝ) (clock : Set X),
    IsOpen clock → guard ⊆ clock →
    EqOn ((WeightCarrierTable.integer W.weight W.label phase length).phase slot) carrier clock →
    Gate → ∀ (i : Fin (L₀+1)) (m p : ℕ), m+1 ≤ grade i.val → m+2 ≤ ord → p ≤ grade i.val →
    ∀ radius > (0:ℝ), ∀ v : Pos, (v:ℝ) ≤ d₂ →
    ∀ O : Set X, IsOpen O → O ⊆ ob.target →
    (p = 0 ∨ ∀ z ∈ O, radius ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
    let read := registeredFineSlotVelocity W slot phase length ob (U i.val) (V i.val) (su i.val)
    let price := registeredActualVisitPrice tensor h m cG G₀ positionPrice freq Bβ B₁ invoice *
      ((bill i/(d₂:ℝ)^3)/radius^p)
    ForcingJet m v O O (fun z => (read z).1) price ∧
      ForcingJet m v O O (fun z => (read z).2) price

#print axioms OriginalSpatialSiteRoom.RegisteredActualRetainedPrices

/-- The retained cutoff bounds and the original profile invoice yield
both columns without choosing a new visit or changing the invoice. -/
theorem OriginalSpatialSiteRoom.RetainedBilledVisits.weighted
    {R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x}
    {j : Fin R.packet.count} {θ : R.packet.commonBody} {c : X}
    {w : Pos} {L₀ : ℕ} {source : X → ℝ} {guard : Set X} {F H : M → Y}
    {grade : ℕ → ℕ} {bill : Fin (L₀+1) → ℝ}
    {J stage ord : ℕ} {positionPrice : ℝ} {Gate : Prop}
    (paid : R.RetainedBilledVisits j θ c w L₀ source guard F H grade bill J positionPrice stage Gate)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice freq Bβ : ℝ}
    (geo : PhysicalSourceRowGeometry R.normal.stress site.slope
      (site.G ∘ ((site.chart o).symm : X → M)) R.normal.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      (R.packet.window ∩ (site.chart o).target) R.active ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (rows : PurchasedNormalRowBounds R.normal metric ord R.packet.window τ B₁ invoice)
    (scale : ℓ = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (fit : ℓ ≤ 2*τ) (cg : 0 < cG) (hg : 0 ≤ G₀) (hc : c ∈ R.normal.domain)
    (right : ‖(R.packet.original j).angular.right
      (c,(R.packet.original j).offset c + R.packet.samplingRadius • (R.packet.key j θ).val)‖ ≤ Bβ)
    (hf : ‖(R.packet.original j).frequency
      (c,(R.packet.original j).offset c + R.packet.samplingRadius • (R.packet.key j θ).val)‖ ≤ freq)
    (visible : guard ⊆ R.active) :
    R.RegisteredActualRetainedPrices j θ c w L₀ source guard F H grade bill J positionPrice
      stage Gate ord cG G₀ freq Bβ B₁ invoice := by
  obtain ⟨χ,A,B,a,b,U,V,ef,eh,_,_,below,identity,_,_,_,profiles,
    positions,_,su,sv,kU,kV,cut,reps⟩ := paid
  unfold OriginalSpatialSiteRoom.RegisteredActualRetainedPrices
  intro ob d₂ field addr ξ carrier I
  refine ⟨χ,U,V,su,sv,ef,eh,below,kU,kV,identity,positions,cut,?_⟩
  intro W slot phase length clock opened cover same enabled i m p hi order hp
    radius rp v width O opO target far
  obtain ⟨jet,fits,narrow,unit⟩ := cut i enabled
  have price : RegisteredProfileCosts (grade i.val) p (A i.val) (B i.val) (a i.val) (b i.val)
      ((d₂:ℝ)^3*(bill i/(d₂:ℝ)^3)) := by
    rw [mul_div_cancel₀ _ (pow_ne_zero 3 d₂.property.ne')]
    exact profiles i p hp
  let Z := R.active ∩ clock
  have op : IsOpen Z := (show IsOpen R.active from isOpen_ball).inter opened
  have active : Z ⊆ R.active := inter_subset_left
  have room : Z ⊆ R.packet.window := active.trans R.subset
  have dom : Z ⊆ R.normal.domain := fun _ hz => R.packet.inDomain (room hz)
  have chart : Z ⊆ ob.target := fun _ hz => R.normal.inside (dom hz)
  have held : tsupport (χ i.val) ⊆ Z :=
    fun _ hz => ⟨visible (below i.val hz),cover (below i.val hz)⟩
  have atlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  exact registered_actual_visit_slot (site:=site) (o:=o) (J:=m) (d₀:=d₂)
    (amount:=bill i/(d₂:ℝ)^3) (p:=p) (radius:=radius)
    R.normal tensor metric c hc R.tensor_eq (congrFun R.metric_eq c) geo
    op (subset_inter room chart) active dom room order fits (narrow.trans_eq scale.symm)
    (narrow.trans unit) fit cg hg rows (field.angular.right addr) ξ right hf
    (A i.val) (B i.val) (a i.val) (b i.val) (χ i.val) hi jet price rp
    (U i.val) (V i.val) (su i.val) W slot phase length width opO far
    atlas target chart held (fun _ hz => same hz.2) (kU i.val) (kV i.val) (reps i.val)

#print axioms OriginalSpatialSiteRoom.RetainedBilledVisits.weighted

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
