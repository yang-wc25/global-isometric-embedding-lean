import CriticalEmbedding.Feedback.ActualPrimaryRetainedPrice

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

/-- The whole family can be empty. The preselected charges still give
nonnegative prices for every visit in the schedule. -/
theorem registered_actual_visit_bill_nonneg {stage L₀ : ℕ}
    (par : PhysicalFeedbackParameters n stage) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (J : ℕ) (floor freq : ℝ) (fee solution : Fin (L₀+1) → ℝ)
    (nn : ∀ i, 0 ≤ fee i ∧ 0 ≤ solution i) (a : ℝ) (ha : 0 < a) (small : a ≤ 1) (w : Pos) :
    let rect := registeredPrimaryRectangles (registeredFineSlots ids) (registeredFineMoments par) J (L₀+1)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    let vals := registeredFineValues fee a par.η (7*(blockExponent stage/5120)) initial
    let d₂ := registeredPrimaryWidth w
    ∀ i, 0 ≤ solution i*a^(-par.η)*((d₂:ℝ)^3*vals i.val) := by
  intro rect initial vals d₂ i
  have start : 0 ≤ initial :=
    Finset.sum_nonneg fun q _ => registeredVacuumPrice_nonneg n floor freq q.1 q.2
  have paid := (registered_fine_values_sharp par fee solution (fun k => (nn k).1)
    (fun k => (nn k).2) a initial ha small start).1 i.val
  exact mul_nonneg (mul_nonneg (nn i).2 (Real.rpow_nonneg ha.le _))
    (mul_nonneg (pow_nonneg d₂.property.le _) paid.1)

#print axioms registered_actual_visit_bill_nonneg

/-- Each cell has a single sequence of representatives. The order of the
two finite sums can be exchanged on every prefix. Their full sums recover
the original pair for any amplitude. -/
abbrev OriginalSpatialSiteRoom.RegisteredActualVisitFiber
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (c : X) (w : Pos)
    (L₀ : ℕ) (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ) (positionPrice : ℝ)
    (Gate : Prop) (ord : ℕ) (cG G₀ freq Bβ B₁ invoice overlap : ℝ)
    {D : Type*} [Fintype D] (guard : D → Set X) (F H : D → M → Y) (rawF rawH : M → Y) : Prop :=
  let ob := site.chart o
  let d₂ := registeredPrimaryWidth w
  let field := R.packet.original j
  let addr := (c,field.offset c+R.packet.samplingRadius • (R.packet.key j θ).val)
  let ξ := field.frequency addr
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ))
    (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d₂:ℝ)^2)
  let I := Finset.range (L₀+1)
  ∃ (U V : D → ℕ → M → Y)
    (su : ∀ q i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U q i)) (sv : ∀ q i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V q i)),
    (∀ q, F q = ∑ i ∈ I, U q i ∧ H q = ∑ i ∈ I, V q i) ∧
    (∀ q i, tsupport (U q i) ∪ tsupport (V q i) ⊆ ob.symm '' guard q) ∧
    (∀ i (y : M), ((Finset.univ.filter fun q => y ∈ tsupport (U q i) ∪
      tsupport (V q i)).card:ℝ) ≤ overlap) ∧
    ∀ mag : ℝ,
    let A := fun i => mag • ∑ q, U q i
    let B := fun i => mag • ∑ q, V q i
    ∃ (sa : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (A i)) (sb : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (B i)),
      (∀ P : Finset ℕ, (∑ i ∈ P, A i) = mag • ∑ q, ∑ i ∈ P, U q i ∧
        (∑ i ∈ P, B i) = mag • ∑ q, ∑ i ∈ P, V q i) ∧
      (∑ i ∈ I, A i) = mag • rawF ∧ (∑ i ∈ I, B i) = mag • rawH ∧
      ∀ (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slot : Fin W.weight.count)
        (phase : (ℕ⊕ℕ) → X → ℝ) (length : (ℕ⊕ℕ) → ℝ) (clock : Set X),
      IsOpen clock → (∀ q, guard q ⊆ clock) →
      EqOn ((WeightCarrierTable.integer W.weight W.label phase length).phase slot) carrier clock →
      Gate → ∀ (i : Fin (L₀+1)) (m p : ℕ), m+1 ≤ grade i.val → m+2 ≤ ord → p ≤ grade i.val →
      ∀ radius > (0:ℝ), ∀ v : Pos, (v:ℝ) ≤ d₂ →
      ∀ O : Set X, IsOpen O → O ⊆ ob.target →
      (p = 0 ∨ ∀ z ∈ O, radius ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      let read := registeredFineSlotVelocity W slot phase length ob (A i.val) (B i.val) (sa i.val)
      let price := registeredActualVisitPrice tensor h m cG G₀ positionPrice freq Bβ B₁ invoice *
        ((bill i/(d₂:ℝ)^3)/radius^p)
      let total := |mag|*(overlap*price)
      ForcingJet m v O O (fun z => (read z).1) total ∧
        ForcingJet m v O O (fun z => (read z).2) total

#print axioms OriginalSpatialSiteRoom.RegisteredActualVisitFiber

/-- Aggregate the weighted columns with the occupied-cell bound of the
actual layout, keeping the common shift and the exact visit price. -/
theorem OriginalSpatialSiteRoom.actual_visit_fiber [DecidableEq L]
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x)
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (live : Cut → Prop) {j : Fin R.packet.count} {θ : R.packet.commonBody}
    {c : X} {w err : Pos} {ξ : StrongDual ℝ X} {count : ℝ}
    {L₀ J stage ord : ℕ} {grade : ℕ → ℕ} {bill : Fin (L₀+1) → ℝ}
    {positionPrice cG G₀ freq Bβ B₁ invoice : ℝ} {Gate : Prop} {rawF rawH : M → Y} :
    let D := {q : Cut // live q}
    let overlap := min (registeredClosedMultiplicity n (Fintype.card L))
      (site.amplitude^(-(4*C₀*(β+η))))
    ∀ (sources : D → X → ℝ) (guard : D → Set X) (F H : D → M → Y),
    rawF = ∑ q, F q → rawH = ∑ q, H q → 0 ≤ freq → (∀ i, 0 ≤ bill i) →
    (∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count w c ξ (guard q) (F q) (H q) ∧
      (∃ p : registeredFineSlotsUsed G, p.val.1 = q.val) ∧
      R.RegisteredActualRetainedPrices j θ c w L₀ (sources q) (guard q) (F q) (H q)
        grade bill J positionPrice stage Gate ord cG G₀ freq Bβ B₁ invoice) →
    R.RegisteredActualVisitFiber j θ c w L₀ grade bill positionPrice Gate ord cG G₀
      freq Bβ B₁ invoice overlap guard F H rawF rawH := by
  classical
  intro D overlap sources guard F H re im hf hb each
  unfold OriginalSpatialSiteRoom.RegisteredActualVisitFiber
  intro ob d₂ field addr ξ₀ carrier I
  choose χ U V su sv data using fun q => (each q).2.2.2
  have rows (q : D) : F q = ∑ i ∈ I, U q i ∧ H q = ∑ i ∈ I, V q i :=
    ⟨(data q).1,(data q).2.1⟩
  have held (q : D) (i : ℕ) : tsupport (U q i) ∪ tsupport (V q i) ⊆ ob.symm '' guard q := by
    obtain ⟨_,_,under,ku,kv,_⟩ := data q
    exact (union_subset (ku i) (kv i)).trans (image_mono (under i))
  have active (i : ℕ) (y : M) :
      ((Finset.univ.filter fun q : D => y ∈ tsupport (U q i) ∪ tsupport (V q i)).card:ℝ) ≤ overlap := by
    refine registered_fine_fiber_overlap (site:=site) (phase:=phase) (wave:=wave)
      G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct live
      (fun q => (each q).2.2.1) (fun q => (each q).1) y _ ?_
    intro q hq
    obtain ⟨_,_,_,_,_,placed,_⟩ := (each q).2.1
    exact (placed.2 y (held q i (Finset.mem_filter.mp hq).2)).2
  refine ⟨U,V,su,sv,rows,held,active,?_⟩
  intro mag A B
  have smooth (T : D → ℕ → M → Y) (s : ∀ q i, ContMDiff IM 𝓘(ℝ,Y) ∞ (T q i))
      (i : ℕ) : ContMDiff IM 𝓘(ℝ,Y) ∞ (mag • ∑ q, T q i) :=
    (show ContDiff ℝ ∞ (fun y : Y => mag • y) from contDiff_id.const_smul _).contMDiff.comp
      (contMDiff_finsetSum' (t:=Finset.univ) (f:=fun q => T q i) (fun q _ => s q i))
  have swap (T : D → ℕ → M → Y) (P : Finset ℕ) :
      (∑ i ∈ P, mag • ∑ q, T q i) = mag • ∑ q, ∑ i ∈ P, T q i := by
    rw [← Finset.smul_sum,Finset.sum_comm]
  refine ⟨smooth U su,smooth V sv,fun P => ⟨swap U P,swap V P⟩,?_,?_,?_⟩
  · exact (swap U I).trans (congrArg (fun t : M → Y => mag • t)
      ((Finset.sum_congr rfl (fun q _ => (rows q).1.symm)).trans re.symm))
  · exact (swap V I).trans (congrArg (fun t : M → Y => mag • t)
      ((Finset.sum_congr rfl (fun q _ => (rows q).2.symm)).trans im.symm))
  intro weights slot φ length clock opened covers same enabled i m p hi order hp
    radius rp v width O op target far
  have atlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have np : 0 ≤ registeredActualVisitPrice tensor h m cG G₀ positionPrice freq Bβ B₁ invoice *
      ((bill i/(d₂:ℝ)^3)/radius^p) := by
    unfold registeredActualVisitPrice
    exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
      (div_nonneg (div_nonneg (hb i) (pow_nonneg d₂.property.le _)) (pow_nonneg rp.le _))
  refine registered_actual_visit_fiber weights slot φ length ob atlas (fun q => U q i.val)
    (fun q => V q i.val) (fun q => su q i.val) (fun q => sv q i.val)
    (J:=m) (v:=v) op target np (active i.val) mag (A i.val) (B i.val) (smooth U su i.val) rfl rfl ?_
  intro q
  obtain ⟨_,_,_,_,_,_,_,_,jets⟩ := data q
  exact jets weights slot φ length clock opened (covers q) same enabled i m p hi order hp
    radius rp v width O op target far

#print axioms OriginalSpatialSiteRoom.actual_visit_fiber

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
