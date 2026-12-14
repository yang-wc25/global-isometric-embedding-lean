import CriticalEmbedding.Feedback.ActualPrimaryVisitFiber
import CriticalEmbedding.Feedback.ActualPrimaryVisitPrefix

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

/-- The pre-weight charge at the requested jet order, including a single
amplitude factor for the whole collection of occupied cells. -/
def registeredActualVisitCharge (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (dim m : ℕ)
    (cG G₀ positionPrice freq Bβ B₁ invoice overlap mag bill : ℝ) (d₂ : Pos) : ℝ :=
  |mag|*(overlap*(registeredActualVisitPrice tensor dim m cG G₀ positionPrice freq Bβ B₁ invoice *
    (bill/(d₂:ℝ)^3)))

#print axioms registeredActualVisitCharge

/-- The complete prefix is the installed clock on its own chart target.
The moment radius enters as the denominator of the corresponding charge. -/
abbrev OriginalSpatialSiteRoom.RegisteredActualVisitSlot
    (_R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x)
    (c : X) (w : Pos) (L₀ : ℕ) (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ)
    (positionPrice : ℝ) (Gate : Prop) (ord : ℕ)
    (cG G₀ freq Bβ B₁ invoice overlap mag : ℝ) (full : X → RegisteredClockPair n) : Prop :=
  let ob := site.chart o
  let d₂ := registeredPrimaryWidth w
  ∃ layer : ℕ → X → RegisteredClockPair n,
    let P := registeredActualVisitPrefix layer
    (∀ z, P 0 z = 0) ∧ (∀ i z, layer i z = P (i+1) z - P i z) ∧
    EqOn (P (L₀+1)) full ob.target ∧
    ∀ (_ : Gate) (i : Fin (L₀+1)) (m p : ℕ), m+1 ≤ grade i.val → m+2 ≤ ord → p ≤ grade i.val →
    ∀ radius > (0:ℝ), ∀ v : Pos, (v:ℝ) ≤ d₂ →
    ∀ O : Set X, IsOpen O → O ⊆ ob.target →
    (p = 0 ∨ ∀ z ∈ O, radius ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
    let charge := registeredActualVisitCharge tensor h m cG G₀ positionPrice freq Bβ B₁ invoice
      overlap mag (bill i) d₂
    RegisteredClockJet m v O (layer i.val) (charge/radius^p)

#print axioms OriginalSpatialSiteRoom.RegisteredActualVisitSlot

/-- Use the same material slot for the carrier identity, the installed
pair, and every term of the prefix. The last identity is the exact clock
read of that pair in the selected table. -/
theorem OriginalSpatialSiteRoom.RegisteredActualVisitFiber.slot
    {R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x}
    {j : Fin R.packet.count} {θ : R.packet.commonBody} {c : X} {w : Pos}
    {L₀ ord : ℕ} {grade : ℕ → ℕ} {bill : Fin (L₀+1) → ℝ}
    {positionPrice cG G₀ freq Bβ B₁ invoice overlap : ℝ} {Gate : Prop}
    {D : Type*} [Fintype D] {guard : D → Set X} {F H : D → M → Y} {rawF rawH : M → Y}
    (paid : R.RegisteredActualVisitFiber j θ c w L₀ grade bill positionPrice Gate ord cG G₀
      freq Bβ B₁ invoice overlap guard F H rawF rawH)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slot : Fin W.weight.count)
    (phase : (ℕ⊕ℕ) → X → ℝ) (length : (ℕ⊕ℕ) → ℝ)
    (mag : ℝ) (A B : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ A)
    (re : A = mag • rawF) (im : B = mag • rawH)
    (clock : Set X) (opened : IsOpen clock) (covers : ∀ q, guard q ⊆ clock)
    (same : let field := R.packet.original j
            let addr := (c,field.offset c+R.packet.samplingRadius • (R.packet.key j θ).val)
            let ξ := field.frequency addr
            let d₂ := registeredPrimaryWidth w
            let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ))
              (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d₂:ℝ)^2)
            EqOn ((WeightCarrierTable.integer W.weight W.label phase length).phase slot) carrier clock)
    (full : X → RegisteredClockPair n)
    (read : ∀ z, full z = registeredFineSlotVelocity W slot phase length (site.chart o) A B smooth z) :
    R.RegisteredActualVisitSlot c w L₀ grade bill positionPrice Gate ord cG G₀
      freq Bβ B₁ invoice overlap mag full := by
  obtain ⟨U,V,su,sv,_,_,_,run⟩ := paid
  obtain ⟨sa,sb,swap,fullRe,fullIm,jets⟩ := run mag
  let I := Finset.range (L₀+1)
  have ef : A = mag • ∑ q, ∑ i ∈ I, U q i :=
    re.trans (fullRe.symm.trans (swap I).1)
  have eh : B = mag • ∑ q, ∑ i ∈ I, V q i :=
    im.trans (fullIm.symm.trans (swap I).2)
  have atlas : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  obtain ⟨zero,adjacent,finish⟩ := registered_actual_visit_prefix W slot phase length
    (site.chart o) atlas U V su sv mag (L₀+1) A B smooth ef eh
  unfold OriginalSpatialSiteRoom.RegisteredActualVisitSlot
  intro ob d₂
  refine ⟨registeredActualVisitLayer W slot phase length ob U V su mag,zero,adjacent,
    fun z hz => (finish hz).trans (read z).symm,?_⟩
  intro enabled i m p hi order hp radius rp v width O op target far charge
  have weighted := jets W slot phase length clock opened covers same enabled i m p
    hi order hp radius rp v width O op target far
  simp only [charge,registeredActualVisitCharge,mul_div_assoc]
  exact weighted

#print axioms OriginalSpatialSiteRoom.RegisteredActualVisitFiber.slot

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
