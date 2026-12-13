import CriticalEmbedding.Feedback.FineSlotMotion

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredFineSlotSums
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter IsManifold
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Sum the chart velocities of finitely many smooth physical positions.
Only points in the chart target enter this identity. -/
theorem registered_fine_chart_velocity_sum {Idx : Type*}
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (f : Idx → M → Y) (sf : ∀ a, ContMDiff IM 𝓘(ℝ,Y) ∞ (f a))
    (A : Finset Idx) (z : X) (hz : z ∈ e.target) (u : X) :
    weightChartVelocity e (∑ a ∈ A, f a) z u = ∑ a ∈ A, weightChartVelocity e (f a) z u := by
  have read (g : M → Y) (sg : ContMDiff IM 𝓘(ℝ,Y) ∞ g) :
      weightChartVelocity e g z u = fderiv ℝ (g ∘ (e.symm : X → M)) z u :=
    (fderiv_chart_repr_apply g e he hz (sg.contMDiffAt.mdifferentiableAt (by simp)) u).symm
  have diff (g : M → Y) (sg : ContMDiff IM 𝓘(ℝ,Y) ∞ g) :
      DifferentiableAt ℝ (g ∘ (e.symm : X → M)) z := by
    have reg := (sg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    exact (reg.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,read (0 : M → Y) contMDiff_const]
    change fderiv ℝ (fun _ : X => (0:Y)) z u = 0
    simp
  | @insert a A ha ih =>
    have sumSmooth := contMDiff_finsetSum' (t:=A) (f:=f) (fun i _ => sf i)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,← ih,
      read (f a + ∑ i ∈ A, f i) ((sf a).add sumSmooth),
      read (f a) (sf a),read (∑ i ∈ A, f i) sumSmooth]
    change fderiv ℝ ((f a ∘ (e.symm : X → M)) +
      ((∑ i ∈ A, f i) ∘ (e.symm : X → M))) z u = _
    rw [fderiv_add (diff _ (sf a)) (diff _ sumSmooth),ContinuousLinearMap.add_apply]

#print axioms registered_fine_chart_velocity_sum

/-- The carrier is read from the old slot. The field pair, and only the
field pair, varies from one cell to the next. -/
def registeredFineSlotVelocity (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (z : X) :
    (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
  let R := registeredFineSwap W i U V su
  let tab := WeightCarrierTable.integer R.weight R.label φ wave
  fullIntegerVelocityOperators tab e z (some i)

#print axioms registeredFineSlotVelocity

/-- Both dephased components are linear in the pair with the same
clock. The two sums do not involve the old field at this slot. -/
theorem registered_fine_slot_velocity_linear {Idx : Type*} [Fintype Idx]
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (U V : Idx → M → Y)
    (su : ∀ p, ContMDiff IM 𝓘(ℝ,Y) ∞ (U p)) (sv : ∀ p, ContMDiff IM 𝓘(ℝ,Y) ∞ (V p))
    (z : X) (hz : z ∈ e.target) :
    let read := registeredFineSlotVelocity W i φ wave e
    let smooth := contMDiff_finsetSum' (t:=Finset.univ) (f:=U) (fun p _ => su p)
    let total := read (∑ p, U p) (∑ p, V p) smooth z
    total.1 = ∑ p, (read (U p) (V p) (su p) z).1 ∧
    total.2 = ∑ p, (read (U p) (V p) (su p) z).2 := by
  intro read smooth total
  let base := WeightCarrierTable.integer W.weight W.label φ wave
  let b := (base.phase i z)⁻¹
  have atPoint (u : X) (F H : M → Y) (s : ContMDiff IM 𝓘(ℝ,Y) ∞ F) :
      (read F H s z).1 u = b.re • weightChartVelocity e F z u - b.im • weightChartVelocity e H z u ∧
      (read F H s z).2 u =
        (-b.im) • weightChartVelocity e F z u - b.re • weightChartVelocity e H z u := by
    let R := registeredFineSwap W i F H s
    have raw :
        (read F H s z).1 u = b.re • weightChartVelocity e (R.weight.realField i) z u -
          b.im • weightChartVelocity e (R.weight.imagField i) z u ∧
        (read F H s z).2 u = (-b.im) • weightChartVelocity e (R.weight.realField i) z u -
          b.re • weightChartVelocity e (R.weight.imagField i) z u := ⟨rfl,rfl⟩
    obtain ⟨_,_,_,_,_,real,imag,_⟩ := registered_fine_swap_same W i F H s φ wave
    change R.weight.realField i = F at real
    change R.weight.imagField i = H at imag
    rw [real,imag] at raw
    exact raw
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.sum_apply]
    change (read (∑ p, U p) (∑ p, V p) smooth z).1 u = _
    rw [(atPoint u (∑ p, U p) (∑ p, V p) smooth).1,registered_fine_chart_velocity_sum e he U su Finset.univ z hz u,
      registered_fine_chart_velocity_sum e he V sv Finset.univ z hz u,Finset.smul_sum,Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (atPoint u (U p) (V p) (su p)).1.symm
  · apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.sum_apply]
    change (read (∑ p, U p) (∑ p, V p) smooth z).2 u = _
    rw [(atPoint u (∑ p, U p) (∑ p, V p) smooth).2,registered_fine_chart_velocity_sum e he U su Finset.univ z hz u,
      registered_fine_chart_velocity_sum e he V sv Finset.univ z hz u,Finset.smul_sum,Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (atPoint u (U p) (V p) (su p)).2.symm

#print axioms registered_fine_slot_velocity_linear

/-- Off the joint physical support both operators vanish on a neighborhood.
This statement does not involve the support of the previous positions. -/
theorem registered_fine_slot_velocity_support
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (z : X) (hz : z ∈ e.target) :
    let F := registeredFineSlotVelocity W i φ wave e U V su
    z ∈ tsupport (fun y => (F y).1) ∪ tsupport (fun y => (F y).2) →
      e.symm z ∈ tsupport U ∪ tsupport V := by
  intro F live
  by_contra out
  let R := registeredFineSwap W i U V su
  let tab := WeightCarrierTable.integer R.weight R.label φ wave
  obtain ⟨_,_,_,_,_,real,imag,_⟩ := registered_fine_swap_same W i U V su φ wave
  change R.weight.realField i = U at real
  change R.weight.imagField i = V at imag
  have nearOff : ∀ᶠ y in 𝓝 z, e.symm y ∉ tsupport U ∪ tsupport V :=
    (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
      (((isClosed_tsupport U).union (isClosed_tsupport V)).isOpen_compl.mem_nhds out)
  have off : F =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [nearOff] with y hy
    apply fullIntegerVelocityOperators_zero_off_positions tab e y i
    · rw [real]
      exact fun h => hy (Or.inl h)
    · rw [imag]
      exact fun h => hy (Or.inr h)
  rcases live with l | r
  · have dead : (fun y => (F y).1) =ᶠ[𝓝 z] 0 := by
      filter_upwards [off] with y hy
      exact congrArg Prod.fst hy
    exact (notMem_tsupport_iff_eventuallyEq.mpr dead) l
  · have dead : (fun y => (F y).2) =ᶠ[𝓝 z] 0 := by
      filter_upwards [off] with y hy
      exact congrArg Prod.snd hy
    exact (notMem_tsupport_iff_eventuallyEq.mpr dead) r

#print axioms registered_fine_slot_velocity_support

/-- The active count is evaluated in the manifold before differentiating
the slot sum. A point outside a cell's support pays nothing for that cell. -/
theorem registered_fine_slot_velocity_sum {Idx : Type*} [Fintype Idx]
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (U V : Idx → M → Y)
    (su : ∀ p, ContMDiff IM 𝓘(ℝ,Y) ∞ (U p)) (sv : ∀ p, ContMDiff IM 𝓘(ℝ,Y) ∞ (V p))
    {N : ℕ} {v : Pos} {count speed overlap : ℝ} (cp : 0 < count) (ns : 0 ≤ speed)
    (active : ∀ x : M,
      ((Finset.univ.filter fun p => x ∈ tsupport (U p) ∪ tsupport (V p)).card:ℝ) ≤ overlap) :
    let read := registeredFineSlotVelocity W i φ wave e
    let F := fun p => read (U p) (V p) (su p)
    let smooth := contMDiff_finsetSum' (t:=Finset.univ) (f:=U) (fun p _ => su p)
    let total := read (∑ p, U p) (∑ p, V p) smooth
    (∀ p, ∃ price : ℝ, price*count ≤ speed ∧
      ForcingJet N v e.target e.target (fun z => (F p z).1) price ∧
      ForcingJet N v e.target e.target (fun z => (F p z).2) price) →
    let bill := overlap*(speed/count)
    ForcingJet N v e.target e.target (fun z => (total z).1) bill ∧
      ForcingJet N v e.target e.target (fun z => (total z).2) bill := by
  intro read F smooth total each bill
  let fee := speed/count
  have nf : 0 ≤ fee := div_nonneg ns cp.le
  have nonneg : 0 ≤ overlap := (Nat.cast_nonneg _).trans (active (e.symm 0))
  have uniform (p : Idx) :
      ForcingJet N v e.target e.target (fun z => (F p z).1) fee ∧
        ForcingJet N v e.target e.target (fun z => (F p z).2) fee := by
    obtain ⟨price,paid,re,im⟩ := each p
    have bound : price ≤ fee := (le_div_iff₀ cp).mpr paid
    exact ⟨re.increase bound,im.increase bound⟩
  have add (f : Idx → X → X →L[ℝ] Y)
      (jets : ∀ p, ForcingJet N v e.target e.target (f p) fee)
      (held : ∀ p, tsupport (f p) ⊆
        tsupport (fun z => (F p z).1) ∪ tsupport (fun z => (F p z).2)) :
      ForcingJet N v e.target e.target (fun z => ∑ p, f p z) bill := by
    have sm : ContDiffOn ℝ ∞ (fun z => ∑ p, f p z) e.target :=
      ContDiffOn.sum (s:=Finset.univ) fun p _ => (jets p).smooth
    have paid : ForcingJet N v e.target e.target (fun z => ∑ p, f p z)
        ((⌊overlap⌋₊:ℝ)*fee) := by
      refine ⟨sm,sm.of_le (by simp),?_⟩
      refine weighted_jet_sum_overlap f e.open_target (fun p => (jets p).smooth)
        Subset.rfl v N ⌊overlap⌋₊ (fun p => (jets p).budget.2) nf ?_
      intro z hz
      refine (Finset.card_le_card ?_).trans (Nat.le_floor (active (e.symm z)))
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        registered_fine_slot_velocity_support W i φ wave e (U p) (V p) (su p)
          z hz (held p (Finset.mem_filter.mp hp).2)⟩
    exact paid.increase (mul_le_mul_of_nonneg_right (Nat.floor_le nonneg) nf)
  have eq := registered_fine_slot_velocity_linear W i φ wave e he U V su sv
  exact ⟨ForcingJet.congr e.open_target Subset.rfl
    (add (fun p z => (F p z).1) (fun p => (uniform p).1) (fun _ => subset_union_left)) (fun z hz => (eq z hz).1),
    ForcingJet.congr e.open_target Subset.rfl
    (add (fun p z => (F p z).2) (fun p => (uniform p).2) (fun _ => subset_union_right)) (fun z hz => (eq z hz).2)⟩

#print axioms registered_fine_slot_velocity_sum

/-- A finite sum has no physical support outside the individual supports. -/
theorem registered_fine_slot_sum_support {Idx : Type*} [Fintype Idx]
    (f : Idx → M → Y) {Z : Set M} (held : ∀ p, tsupport (f p) ⊆ Z) :
    tsupport (∑ p, f p) ⊆ Z := by
  intro x hx
  by_contra out
  have allOff : ∀ᶠ y in 𝓝 x, ∀ p, f p y = 0 := by
    apply eventually_all.mpr
    intro p
    have off : x ∉ tsupport (f p) := fun h => out (held p h)
    exact notMem_tsupport_iff_eventuallyEq.mp off
  have zero : (∑ p, f p) =ᶠ[𝓝 x] 0 := by
    filter_upwards [allOff] with y hy
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun p _ => hy p
  exact (notMem_tsupport_iff_eventuallyEq.mpr zero) hx

#print axioms registered_fine_slot_sum_support

variable {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)

/-- The two orientations of an occupied cell have just one representative. -/
abbrev registeredFineSlotCells (slot : Fin W.weight.count) :=
  {p : registeredFineSlotsUsed G // p.val.2 = slot}

#print axioms registeredFineSlotCells

/-- Group the already chosen physical positions by their original slot.
The sum over all slots is the same sum that enters the strain estimate. -/
theorem registered_fine_sum_by_slot (f : registeredFineSlotsUsed G → M → Y) :
    (∑ slot : Fin W.weight.count, ∑ p : registeredFineSlotCells G slot, f p.val) = ∑ p, f p := by
  let decode : (Σ slot : Fin W.weight.count, registeredFineSlotCells G slot) ≃
      registeredFineSlotsUsed G :=
    ⟨fun p => p.2.val,fun p => ⟨p.val.2,⟨p,rfl⟩⟩,by
      rintro ⟨i,p,hp⟩
      subst i
      rfl,fun _ => rfl⟩
  have eq := decode.sum_comp f
  rw [Fintype.sum_sigma] at eq
  exact eq

#print axioms registered_fine_sum_by_slot

/-- For one slot a physical point can only see distinct grid cells. The
same set also injects into the selected harmonic entries. -/
theorem registered_fine_slot_overlap
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (slot : Fin W.weight.count) (x : M) (A : Finset (registeredFineSlotCells G slot))
    (live : ∀ p ∈ A,
      let c := p.val.val.1
      (tsupport (G.partition c)).Nonempty ∧ site.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh)) :
    (A.card:ℝ) ≤ min (registeredClosedMultiplicity n (Fintype.card L))
      (site.amplitude^(-(4*C₀*(β+η)))) := by
  let I := registeredFineSlotCells G slot
  let cell := fun p : I => p.val.val.1
  let entry := fun p : I => registeredFineSlotEntry G p.val
  have inj : Function.Injective cell := by
    intro p q same
    exact Subtype.ext (Subtype.ext (Prod.ext same (p.property.trans q.property.symm)))
  have one : Function.Injective entry :=
    fun _ _ eq => Subtype.ext (registered_fine_slot_entry_injective G eq)
  apply le_min
  · let coord := fun l : L => (fun j => ((mesh:ℝ)⁻¹ • (site.chart l x - origins l)) j)
    rw [← Finset.card_image_of_injective A inj]
    apply primary_grid_card_of_real_coordinate_bounds (A.image cell) G.origin idx distinct coord
      (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    apply primaryGrid_coordinate_bound (origins (G.origin (cell p))) (site.chart (G.origin (cell p)) x)
      mesh (idx (cell p))
    intro j
    have h := (live p hp).2
    rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm (Real.sqrt (n:ℝ)+1)] at h
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (site.chart (G.origin (cell p)) x -
        nativeGridCenter (origins (G.origin (cell p))) mesh (idx (cell p))) j).trans h
  rw [← Finset.card_image_of_injective A one]
  refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
    (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
    origins mesh idx distinct x (A.image entry) ?_ ?_
  · intro a ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    exact registered_fine_slot_entry_single G p.val
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  have eq : mixedGridCell G.labels (entry p) = cell p := (registered_fine_slot_entry_spec G p.val).1
  simpa only [eq] using live p hp

#print axioms registered_fine_slot_overlap

/-- Read each selected pair once in the same physical slot. The new
positions are supported in its material body. Their operator jets are
priced on the full owner target and can replace the old slot in each
existing observation window, with the exact fee difference. -/
theorem registered_fine_slow_slot_sum
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (slot : Fin W.weight.count) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (material : Set X) (guard : registeredFineSlotsUsed G → Set X)
    (U V : registeredFineSlotsUsed G → M → Y) (J : ℕ) (err v : Pos) :
    let actual := site.withMaterialPhases phase wave
    let ob := site.chart o
    let count := site.amplitude^(-(4*C₀*(β+η)))
    let speed := site.amplitude^(-(1:ℝ)/40)
    let overlap := min (registeredClosedMultiplicity n (Fintype.card L)) count
    let bill := overlap*(speed/count)
    let I := registeredFineSlotCells G slot
    (∀ p : I,
      let q := p.val.val.1
      (tsupport (G.partition q)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q)
        (nativeGridCenter (origins (G.origin q)) mesh (idx q)) (materialGridRadius n mesh)
        J err count v c ξ (guard p.val) (U p.val) (V p.val) ∧
      guard p.val ⊆ material ∧
      ∃ (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U p.val)) (fee : ℝ),
        let F := registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o)
          ob (U p.val) (V p.val) su
        fee*count ≤ speed ∧
        ∀ k : ℕ, k+1 ≤ J →
          ForcingJet k v ob.target ob.target (fun x => (F x).1) fee ∧
          ForcingJet k v ob.target ob.target (fun x => (F x).2) fee) →
    let F := ∑ p : I, U p.val
    let H := ∑ p : I, V p.val
    ∃ sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F,
      ContMDiff IM 𝓘(ℝ,Y) ∞ H ∧
      tsupport F ∪ tsupport H ⊆ ob.symm '' (material ∩ CenteredGaussianMenu.sourceInterior site o) ∧
      0 ≤ bill ∧ bill ≤ speed ∧
      let R := registeredFineSwap W slot F H sf
      let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
      ∀ k : ℕ, k+1 ≤ J →
        ForcingJet k v ob.target ob.target
          (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).1) bill ∧
        ForcingJet k v ob.target ob.target
          (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).2) bill ∧
        ∀ {O Z : Set X} {fee : Option (Fin W.weight.count) → ℝ},
          IsOpen O → Z ⊆ O → O ⊆ ob.target →
          FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label
            (actual.phase o) (actual.wavelength o)) ob k v O Z fee →
          let updated := fun t : Option (Fin W.weight.count) => if t = some slot then bill else fee t
          FullVelocityJetTable tab ob k v O Z updated ∧
            (∑ t, updated t) = (∑ t, fee t) + (bill - fee (some slot)) := by
  intro actual ob count speed overlap bill I each F H
  have su (p : I) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U p.val) := (each p).2.1.1
  have sv (p : I) : ContMDiff IM 𝓘(ℝ,Y) ∞ (V p.val) := (each p).2.1.2.1
  have sf := contMDiff_finsetSum' (t:=Finset.univ) (f:=fun p : I => U p.val) (fun p _ => su p)
  have sh := contMDiff_finsetSum' (t:=Finset.univ) (f:=fun p : I => V p.val) (fun p _ => sv p)
  let support := material ∩ CenteredGaussianMenu.sourceInterior site o
  have held (p : I) : tsupport (U p.val) ∪ tsupport (V p.val) ⊆ ob.symm '' support := by
    obtain ⟨_,contribution,home,_⟩ := each p
    obtain ⟨_,_,ku,kv,inside,_⟩ := contribution
    exact (union_subset ku kv).trans (image_mono (subset_inter home inside))
  have active (x : M) :
      ((Finset.univ.filter fun p : I => x ∈ tsupport (U p.val) ∪ tsupport (V p.val)).card:ℝ)
        ≤ overlap := by
    refine registered_fine_slot_overlap (site:=site) (phase:=phase) (wave:=wave)
      G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct
      slot x _ ?_
    intro p hp
    obtain ⟨occupied,contribution,_⟩ := each p
    obtain ⟨_,_,ku,kv,_,placed,_⟩ := contribution
    exact ⟨occupied,(placed.2 x (union_subset ku kv (Finset.mem_filter.mp hp).2)).2⟩
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  have np := div_nonneg ns cp.le
  have nonneg : 0 ≤ overlap := (Nat.cast_nonneg _).trans (active (ob.symm 0))
  have enough : bill ≤ speed := by
    have le : overlap ≤ count := min_le_right _ count
    refine (mul_le_mul_of_nonneg_right le np).trans_eq ?_
    rw [mul_comm,div_mul_cancel₀ _ cp.ne']
  refine ⟨sf,sh,union_subset
    (registered_fine_slot_sum_support (fun p : I => U p.val) (fun p => subset_union_left.trans (held p)))
    (registered_fine_slot_sum_support (fun p : I => V p.val) (fun p => subset_union_right.trans (held p))),
    mul_nonneg nonneg np,enough,?_⟩
  intro R tab k order
  have he : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have jets := registered_fine_slot_velocity_sum W slot (actual.phase o) (actual.wavelength o)
    ob he (fun p : I => U p.val) (fun p : I => V p.val) su sv (N:=k) (v:=v) cp ns active
      (fun p => by
        obtain ⟨_,_,_,s,price,paid,read⟩ := each p
        exact ⟨price,paid,read k order⟩)
  refine ⟨jets.1,jets.2,?_⟩
  intro O Z fee op sub target old
  exact registered_fine_swap_table W slot F H sf (actual.phase o) (actual.wavelength o)
    ob op sub target old jets.1 jets.2

#print axioms registered_fine_slow_slot_sum

end RegisteredFineSlotSums

section RegisteredFineAssemblyFields
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}


section RegisteredFineContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredFineFamilyFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineFamilyFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Decode only occupied pairs, using the zeroth packet family of the
installed primary table. The sign of a double label is used for incidence
only. The charged velocity is the first harmonic in that same slot. -/
theorem OriginalTerminalTemplates.registered_fine_actual_family [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms) (positionPrice : ℝ)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (width : site.exponent = blockExponent stage+2*par.β)
    (bought : OriginalTerminalTemplates.registeredFineGridFieldsWith
      (parameter:=parameter) cbk (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) par floor freq (registeredFineTransitionTolerance atlas geometry J err)
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true)
    (order : ℕ) (step : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {slots : ℕ}
    (packets : ∀ _b : Fin 2, ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    {halo : ℝ} (haloNN : 0 ≤ halo) :
    let Node := Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots
    let Key := Σ _b : Fin 2, Node
    let center := fun a : Key => physicalLatticeSite (step:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ (fresh : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let h₀ := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (h₀^blockExponent stage),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let v : Pos := ⟨Real.sqrt (h₀^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let count := h₀^(-(4*C₀*(par.β+par.η)))
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets 0 ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let wave := chargedWaveRegister W.weight.count v later
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister src other
    let actual := site.withMaterialPhases phase wave
    let groups := part.chargedGridRoom rooms order step atoms
    let number : Node ≃ Fin W.weight.count :=
      registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ cover : MixedPrimaryCover actual W,
    part.ChargedBufferedLayout rooms cover src (part.chargedGridPhaseData rooms order step v atoms) groups →
    (∀ a, groups (number a) = a.1) →
    ∀ {Cut : Type*} [Fintype Cut] [DecidableEq Cut] (G : RegisteredGridSpectrum actual W W W 0 Cut)
      (origins : L → X) (idx : Cut → Fin n → ℤ),
    (∀ q, G.body q = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin q) (idx q)) →
    (∀ q, (G.partition q : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin q) (idx q)) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover →
    Function.Injective (fun q => (G.origin q,idx q)) →
    ∀ rate : ℝ≥0, cover.countRate = rate →
    (cover.loss:ℝ) = C₀*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) → (q:ℝ) ≤ count) →
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let answer := fun (p : Used) (guard : Set X) (U V : M → Y) =>
      let q := p.val.1
      let slot := p.val.2
      let node := number.symm slot
      let key : Key := ⟨0,node⟩
      let i := node.1
      let j := node.2.1.1
      let c := center key
      let P := (rooms i.val).packet
      let sample := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
      let field := P.original j
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key j sample).val)
      let o := owner i.val
      let ob := site.chart o
      let mask := physicalGridMask site.atlas site.center site.scale origins mesh (G.origin q) (idx q)
      let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      (tsupport (G.partition q)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q)
        (nativeGridCenter (origins (G.origin q)) mesh (idx q)) (materialGridRadius n mesh)
        J err count v c ξ guard U V ∧
      (rooms i.val).RegisteredFineVisits j sample c v L₀ source guard U V ∧
      guard ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
      ∃ su : ContMDiff IM 𝓘(ℝ,Y) ∞ U,
        let R := registeredFineSwap W slot U V su
        let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
        cover.source slot = o ∧ actual.wavelength o (Sum.inl slot.val) = (v:ℝ)^2 ∧
        (∀ k : Fin W.weight.count, R.weight.wavelength k = actual.wavelength o (Sum.inl k.val)) ∧
        ∃ (B₀ : Set X) (price : ℝ), IsOpen B₀ ∧ guard ⊆ B₀ ∧ B₀ ⊆ ob.target ∧
          EqOn (tab.phase slot) carrier B₀ ∧
          0 ≤ price ∧ price*count ≤ h₀^(-(1:ℝ)/40) ∧
          ∀ k : ℕ, k+1 ≤ J →
            ForcingJet k v ob.target ob.target
              (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).1) price ∧
            ForcingJet k v ob.target ob.target
              (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).2) price
    ∃ (guard : Used → Set X) (U V : Used → M → Y),
      (∀ p, answer p (guard p) (U p) (V p)) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, U p) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, V p) ∧
      (∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ p, U p) (∑ p, V p) (m+2) err) ∧
      ∀ slot : Fin W.weight.count,
        let i := (number.symm slot).1
        let o := owner i.val
        let ob := site.chart o
        let material := closedBall (rooms i.val).center (part.width i.val)
        let speed := site.amplitude^(-(1:ℝ)/40)
        let overlap := min (registeredClosedMultiplicity n (Fintype.card L)) count
        let bill := overlap*(speed/count)
        let I := registeredFineSlotCells G slot
        let F := ∑ p : I, U p.val
        let H := ∑ p : I, V p.val
        ∃ sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F,
          ContMDiff IM 𝓘(ℝ,Y) ∞ H ∧
          tsupport F ∪ tsupport H ⊆ ob.symm '' (material ∩ CenteredGaussianMenu.sourceInterior site o) ∧
          0 ≤ bill ∧ bill ≤ speed ∧
          let R := registeredFineSwap W slot F H sf
          let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
          ∀ k : ℕ, k+1 ≤ J →
            ForcingJet k v ob.target ob.target
              (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).1) bill ∧
            ForcingJet k v ob.target ob.target
              (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).2) bill ∧
            ∀ {O Z : Set X} {fee : Option (Fin W.weight.count) → ℝ},
              IsOpen O → Z ⊆ O → O ⊆ ob.target →
              FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label
                (actual.phase o) (actual.wavelength o)) ob k v O Z fee →
              let updated := fun t : Option (Fin W.weight.count) => if t = some slot then bill else fee t
              FullVelocityJetTable tab ob k v O Z updated ∧
                (∑ t, updated t) = (∑ t, fee t) + (bill - fee (some slot)) := by
  classical
  intro Node Key center zone ratio draw tested fresh other later h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct rate amount loss ticket Used answer
  have vEq : (v:ℝ) = Real.sqrt site.δ := by
    change Real.sqrt (h₀^(blockExponent stage+2*par.β)) = Real.sqrt (h₀^site.exponent)
    rw [width]
  have buy (p : Used) : ∃ guard U V, answer p guard U V := by
    let q := p.val.1
    let slot := p.val.2
    let node := number.symm slot
    let key : Key := ⟨0,node⟩
    let i := node.1
    let ob := site.chart (owner i.val)
    obtain ⟨anchor,hp,_,_,both,_⟩ := registered_fine_group_anchor
      (site:=site) (phase:=phase) (wave:=wave) (owner:=owner) (tensor:=j₀) (met:=met)
      (Host:=fun j => momentCore j) (law:=fun j => nativeRadialLaws (ordinaryLaw j))
      (bodies:=fun j => nativeRadialBodies (ordinaryBody j)) (radius:=radius) (h:=qFrame)
      rooms part G cover layout (fun _ => rfl) origins mesh idx body masks step slots
      number read q slot p.property
    obtain ⟨ψ,_,_,offer⟩ := bought origins (G.origin q) (idx q)
    let guard := ob.target.indicator (ψ ∘ (ob.symm : X → M))
    obtain ⟨_,χ,below,_,identity,_,nested,_,guardInside,placed,
        _,A,B,a,b,_,zero,_,_,_,_,_,U,V,_,_,_,_,reps,lastU,lastV,smoothU,smoothV,
        stress,leading,cell,_,home,slow,_,motion⟩ :=
      offer (fun _ => step) arity selected packets haloNN tested key anchor (both 0)
    let F := ∑ k ∈ Finset.range (L₀+1), U k
    let H := ∑ k ∈ Finset.range (L₀+1), V k
    have ku : tsupport F ⊆ ob.symm '' tsupport guard :=
      lastU.trans (image_mono (below L₀))
    have kv : tsupport H ⊆ ob.symm '' tsupport guard :=
      lastV.trans (image_mono (below L₀))
    have observed := registered_fine_observation_at_width geometry site (owner i.val)
      same windows F H smoothU smoothV (guard:=tsupport guard) guardInside ku kv v vEq err
      (J:=J) (C₀:=C₀) (β:=par.β) (η:=par.η) stress motion
    have turn := registered_fine_slow_actual (owner:=owner) (site:=site)
      (Host:=fun j => momentCore j) (tensor:=j₀) (metric:=met) (radius:=radius) (h:=qFrame)
      rooms part order step v arity selected (packets 0) fresh other later src cover layout slot
      F H smoothU (guard:=tsupport guard) (J:=J) (count:=count)
      home (union_subset ku kv) slow
    refine ⟨tsupport guard,F,H,⟨anchor,hp⟩,?_,?_,home,smoothU,turn⟩
    · exact ⟨smoothU,smoothV,ku,kv,guardInside,placed,cell,slow,observed⟩
    · exact ⟨χ,A,B,a,b,U,V,rfl,rfl,zero,leading,below,identity,nested,reps⟩
  choose guard U V spec using buy
  let source := fun p : Used => owner (number.symm p.val.2).1.val
  let markCenter := fun p : Used => center ⟨0,number.symm p.val.2⟩
  let markFrequency := fun p : Used =>
    let key : Key := ⟨0,number.symm p.val.2⟩
    let i := key.2.1
    let j := key.2.2.1.1
    let P := (rooms i.val).packet
    let sample := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
    let field := P.original j
    let c := center key
    field.frequency (c,field.offset c+P.samplingRadius • (P.key j sample).val)
  obtain ⟨su,sv,joint⟩ := registered_fine_whole_joint (site:=site) (phase:=phase) (wave:=wave)
    G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
    origins mesh idx distinct source guard markCenter markFrequency U V J err v
    (fun p => ⟨(spec p).1,(spec p).2.1⟩)
  refine ⟨guard,U,V,spec,su,sv,joint,?_⟩
  intro slot
  let key : Key := ⟨0,number.symm slot⟩
  let i := key.2.1
  let j := key.2.2.1.1
  let P := (rooms i.val).packet
  let sample := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
  let field := P.original j
  let c := center key
  let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key j sample).val)
  refine registered_fine_slow_slot_sum (site:=site) (phase:=phase) (wave:=wave)
    G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
    origins mesh idx distinct slot (owner i.val) c ξ
    (closedBall (rooms i.val).center (part.width i.val)) guard U V J err v ?_
  rintro ⟨p,rfl⟩
  obtain ⟨occupied,piece,_,home,smooth,_,_,_,_,price,_,_,_,_,_,charged,jets⟩ := spec p
  exact ⟨occupied,piece,home,smooth,price,charged,jets⟩

#print axioms OriginalTerminalTemplates.registered_fine_actual_family

end RegisteredFineContributions

end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
