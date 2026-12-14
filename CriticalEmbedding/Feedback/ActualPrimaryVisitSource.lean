import CriticalEmbedding.Feedback.ActualPrimaryVisitSlot
import CriticalEmbedding.Feedback.ActualPrimaryInitial

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric
open GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- Fix the actual prefix before selecting a source or its requested
orders. Each source with the prescribed reading has this exact finite
decomposition in the original kernel, with both cross terms retained. -/
abbrev OriginalSpatialSiteRoom.RegisteredActualVisitSource
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law body rad x)
    (c : X) (w : Pos) (L₀ : ℕ) (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ)
    (positionPrice : ℝ) (Gate : Prop) (ord : ℕ)
    (cG G₀ freq Bβ B₁ invoice overlap mag : ℝ) (full : X → RegisteredClockPair n)
    (mask : X → ℝ) (proj : X → S →L[ℝ] S) (O : Set X)
    (N : ℕ) (C : ℝ) (projectionFee : ℕ → ℝ) : Prop :=
  let K := (R.normal.row c).ker
  let d₂ := registeredPrimaryWidth w
  let affine := fun y : X => c+(w:ℝ) • y
  ∃ layer : ℕ → X → RegisteredClockPair n,
    EqOn (registeredActualVisitPrefix layer (L₀+1)) full (site.chart o).target ∧
    ∀ seed : SchwartzMap X (K →L[ℝ] ℂ),
      (∀ y (q : K), seed y q = registeredActualVisitRaw tensor mask full (affine y)
        (proj (affine y) q.val)/2) →
      ∀ (_ : Gate) (P m : Fin (L₀+1) → ℕ),
      (∀ i k : Fin (L₀+1), k.val ≤ i.val → m i+1 ≤ grade k.val ∧ P i ≤ grade k.val) →
      (∀ i, m i+2 ≤ ord ∧ m i ≤ N) →
      let charge := fun i k => registeredActualVisitCharge tensor h (m i) cG G₀
        positionPrice freq Bβ B₁ invoice overlap mag (bill k) d₂
      RegisteredActualVisitDecomposition K tensor c w mask proj layer seed P m
        (fun _ => C) (fun i => ∑ k, charge i k) (fun i => projectionFee (m i)) charge

/-- The same slot receipt supplies every weighted increment. The
cutoff and moving projection are restricted only to their bought grades;
the old width and the precise bill divided by its cube are unchanged. -/
theorem OriginalSpatialSiteRoom.RegisteredActualVisitSlot.source
    {R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law body rad x}
    {c : X} {w : Pos} {L₀ ord : ℕ} {grade : ℕ → ℕ} {bill : Fin (L₀+1) → ℝ}
    {positionPrice cG G₀ freq Bβ B₁ invoice overlap mag : ℝ} {Gate : Prop}
    {full : X → RegisteredClockPair n}
    (paid : R.RegisteredActualVisitSlot c w L₀ grade bill positionPrice Gate ord cG G₀
      freq Bβ B₁ invoice overlap mag full)
    (nf : 0 ≤ freq) (nb : ∀ i, 0 ≤ bill i) (no : 0 ≤ overlap)
    (mask : X → ℝ) (proj : X → S →L[ℝ] S) (O : Set X)
    (op : IsOpen O) (target : O ⊆ (site.chart o).target)
    (compact : HasCompactSupport mask) (guard : tsupport mask ⊆ O)
    {N : ℕ} {C : ℝ} (cut : ForcingJet N w O O mask C)
    (projectionFee : ℕ → ℝ)
    (moving : ∀ m, m+2 ≤ ord → ForcingJet m w O O proj (projectionFee m)) :
    R.RegisteredActualVisitSource c w L₀ grade bill positionPrice Gate ord cG G₀
      freq Bβ B₁ invoice overlap mag full mask proj O N C projectionFee := by
  obtain ⟨layer,_,_,finish,weighted⟩ := paid
  unfold OriginalSpatialSiteRoom.RegisteredActualVisitSource
  intro K d₂ affine
  refine ⟨layer,finish,?_⟩
  intro seed read enabled P m bought orders charge
  have widen : (w:ℝ) ≤ d₂ := by
    apply (sq_le_sq₀ w.property.le d₂.property.le).mp
    rw [registeredPrimaryWidth_sq]
    nlinarith only [sq_nonneg (w:ℝ)]
  have width : (d₂:ℝ) ≤ 2*(w:ℝ) := by
    apply (sq_le_sq₀ d₂.property.le (mul_nonneg (by norm_num) w.property.le)).mp
    rw [registeredPrimaryWidth_sq,mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^2) (sq_nonneg _)
  have nn (i k : Fin (L₀+1)) : 0 ≤ charge i k := by
    dsimp only [charge,registeredActualVisitCharge,registeredActualVisitPrice]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg no (mul_nonneg
      (mul_nonneg (by positivity) (abs_nonneg _))
      (div_nonneg (nb k) (pow_nonneg d₂.property.le _))))
  have localCut (i : Fin (L₀+1)) : ForcingJet (m i) w O O mask C := by
    simpa only [div_self w.property.ne',max_self,one_pow,one_mul] using
      cut.change_width (v:=w) (orders i).2 (Subset.refl O) (Subset.refl O)
  refine registered_actual_visit_decomposition K tensor c w d₂ width O op mask proj
    compact guard layer full (fun _ hz => finish (target hz)) seed P m (fun _ => C)
    (fun i => ∑ k, charge i k) (fun i => projectionFee (m i)) charge nn
    (fun _ => le_rfl) localCut (fun i => moving (m i) (orders i).1) ?_ read
  intro i k before p hp radius positive Z openZ inside far
  exact weighted enabled k (m i) p (bought i k before).1 (orders i).1
    (hp.trans (bought i k before).2) radius positive w widen Z openZ
    (inside.trans target) far

#print axioms OriginalSpatialSiteRoom.RegisteredActualVisitSlot.source

/-- Read the actual elected table on the original projection ball. The
mask price and projection price are the same preselected tables used by
the existing initial kernel receipt. -/
abbrev OriginalSpatialSiteRoom.RegisteredActualProjectedVisits [DecidableEq L]
    (R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site o (registeredMaterialTensor n)
      (registeredStressCoordinateMetric n) law body rad x)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (c : X) (w : Pos) (L₀ : ℕ) (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ)
    (positionPrice : ℝ) (Gate : Prop) (ord : ℕ)
    (cG G₀ freq Bβ B₁ invoice overlap mag : ℝ) (N : ℕ) : Prop :=
  let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
  let chart := site.chart o
  let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
  let tab := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
  let full := fun z => fullIntegerVelocityOperators tab chart z (some slot)
  let proj := fun z => metricKernelProjection (R.normal.metric z) (R.normal.row z)
  let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
  let radius := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
  let O := ball (chart anchor) (2*radius)
  R.RegisteredActualVisitSource c w L₀ grade bill positionPrice Gate ord cG G₀
    freq Bβ B₁ invoice overlap mag full source proj O N
    (registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N)
    (fun m => registeredActualProjectionPrice n m B₁ invoice)

/-- The old low-order receipt, the high-order paths, the initial prices,
and the visit increments all describe one Schwartz source. The source
is selected before any request table or delayed derivative schedule. -/
abbrev OriginalSpatialSiteRoom.RegisteredActualInitialVisits [DecidableEq L]
    (R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site o (registeredMaterialTensor n)
      (registeredStressCoordinateMetric n) law body rad x)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (w : Pos) (A : ℝ)
    (floor freq ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ freq)
    (j : Fin R.packet.count) (center : c ∈ R.packet.window)
    (t : body (R.packet.sheet j) (R.packet.arity j))
    (initialBill paletteCompare coefficient : ℝ) (schedule L₀ dim : ℕ) (power : Pos)
    (target material degree : ℕ) (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ)
    (positionPrice : ℝ) (Gate : Prop) (ord : ℕ) (cG G₀ Bβ overlap mag : ℝ) : Prop :=
  let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
  let chart := site.chart o
  let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
  let tab := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
  let full := fun z => fullIntegerVelocityOperators tab chart z (some slot)
  let proj := fun z => metricKernelProjection (R.normal.metric z) (R.normal.row z)
  let K := (R.normal.row c).ker
  let d₂ := registeredPrimaryWidth w
  let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
  ∃ seed : SchwartzMap X (K →L[ℝ] ℂ),
    RegisteredActualFullIteratedKernelReceipt site par o R.packet W src other wave slot mask θ anchor
      rate J N J₀ B I c w A floor freq ε lower upper j center t initialBill
      (schedule+registeredFineMoments par-1) seed ∧
    (∀ ids : ℕ → ℕ → Finset (ℕ × ℕ),
      RegisteredHermiteBudget ids 7 schedule L₀ par dim power target material degree →
      RegisteredActualInitialSeedPrice site par o R.packet anchor initialBill
        (schedule+registeredFineMoments par-1) N B I c w paletteCompare coefficient ids schedule L₀ seed) ∧
    ∃ layer : ℕ → X → RegisteredClockPair n,
      EqOn (registeredActualVisitPrefix layer (L₀+1)) full chart.target ∧
      ∀ (_ : Gate) (P m : Fin (L₀+1) → ℕ),
      (∀ i k : Fin (L₀+1), k.val ≤ i.val → m i+1 ≤ grade k.val ∧ P i ≤ grade k.val) →
      (∀ i, m i+2 ≤ ord ∧ m i ≤ N) →
      let charge := fun i k => registeredActualVisitCharge (registeredMaterialTensor n)
        (criticalDim n-n) (m i) cG G₀ positionPrice freq Bβ B I overlap mag (bill k) d₂
      RegisteredActualVisitDecomposition K (registeredMaterialTensor n) c w source proj layer seed P m
        (fun _ => C) (fun i => ∑ k, charge i k)
        (fun i => registeredActualProjectionPrice n (m i) B I) charge

/-- The pointwise reading of the old initial receipt is exactly the
quadratic raw clock used for the telescoping increments. No second
choice of the projected source is made. -/
theorem OriginalSpatialSiteRoom.registered_actual_initial_visits [DecidableEq L]
    (R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site o (registeredMaterialTensor n)
      (registeredStressCoordinateMetric n) law body rad x)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (w : Pos) (A : ℝ)
    (floor freq ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ freq)
    (j : Fin R.packet.count) (center : c ∈ R.packet.window)
    (t : body (R.packet.sheet j) (R.packet.arity j))
    (initialBill paletteCompare coefficient : ℝ) (schedule L₀ dim : ℕ) (power : Pos)
    (target material degree : ℕ) (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ)
    (positionPrice : ℝ) (Gate : Prop) (ord : ℕ) (cG G₀ Bβ overlap mag : ℝ)
    (named : W.label = sampledPrimaryLabel)
    (held : tsupport ((site.chart o).target.indicator (mask ∘ ((site.chart o).symm : X → M))) ⊆
      (site.chart o).target)
    (initial : RegisteredActualInitialKernelSource site par o R.packet W src other wave slot mask θ anchor
      rate J N J₀ B I c w A floor freq ε lower upper j center t initialBill paletteCompare coefficient
      schedule L₀ dim power target material degree)
    (visits : R.RegisteredActualProjectedVisits par W src other wave slot mask anchor c w L₀ grade bill
      positionPrice Gate ord cG G₀ freq Bβ B I overlap mag N) :
    R.RegisteredActualInitialVisits par W src other wave slot mask θ anchor rate J N J₀ B I c w A
      floor freq ε lower upper j center t initialBill paletteCompare coefficient schedule L₀ dim power
      target material degree grade bill positionPrice Gate ord cG G₀ Bβ overlap mag := by
  obtain ⟨seed,whole,initialPrice⟩ := initial
  unfold OriginalSpatialSiteRoom.RegisteredActualInitialVisits
  intro actual chart source tab full proj K d₂ C
  obtain ⟨layer,finish,run⟩ := visits
  refine ⟨seed,whole,initialPrice,layer,finish,?_⟩
  refine run seed ?_
  intro y q
  rw [registered_actual_visit_raw_eq_rows actual W named (registeredMaterialTensor n) slot o source held
    (c+(w:ℝ) • y) (proj (c+(w:ℝ) • y) q.val)]
  simpa only [R.tensor_eq] using whole.1.1 y q

#print axioms OriginalSpatialSiteRoom.registered_actual_initial_visits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
