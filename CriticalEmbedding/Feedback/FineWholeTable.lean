import CriticalEmbedding.Feedback.FineChosenSlots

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

section RegisteredFineWholeTable
open Metric Filter Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 84000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Install a family of replacement pairs on the original integer register.
Taking all indices installs the whole family at once. -/
def registeredFineReplace (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (A : Finset (Fin W.weight.count))
    (U V : Fin W.weight.count → M → Y) (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) :
    MixedPhysicalWeight (ℕ⊕ℕ) n M :=
  let R : QuarticWeight n M :=
    ⟨W.weight.count,W.weight.mean,
      (fun i => if i ∈ A then U i else W.weight.realField i),
      (fun i => if i ∈ A then V i else W.weight.imagField i),
      W.weight.meanSmooth,fun i => by
        by_cases h : i ∈ A
        · rw [if_pos h]
          exact su i
        · rw [if_neg h]
          exact W.weight.realSmooth i,
      W.weight.wavelength⟩
  ⟨R,W.label⟩

#print axioms registeredFineReplace

/-- Each operator in the simultaneous table is exactly the operator of
the corresponding individual replacement, or the original operator if
the slot was retained. The clock, mean and labels agree in every chart. -/
theorem registered_fine_replace_read (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (A : Finset (Fin W.weight.count)) (U V : Fin W.weight.count → M → Y)
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i))
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) :
    let R := registeredFineReplace W A U V su
    let tab := WeightCarrierTable.integer R.weight R.label φ wave
    let base := WeightCarrierTable.integer W.weight W.label φ wave
    R.weight.count = W.weight.count ∧ R.weight.mean = W.weight.mean ∧
    R.weight.wavelength = W.weight.wavelength ∧ R.label = W.label ∧
    (∀ i, tab.phase i = base.phase i) ∧
    ∀ i : Fin W.weight.count,
      (i ∈ A → R.weight.realField i = U i ∧ R.weight.imagField i = V i ∧
        ∀ (e : OpenPartialHomeomorph M X) (z : X),
          fullIntegerVelocityOperators tab e z (some i) =
            registeredFineSlotVelocity W i φ wave e (U i) (V i) (su i) z) ∧
      (i ∉ A → R.weight.realField i = W.weight.realField i ∧
        R.weight.imagField i = W.weight.imagField i ∧
        ∀ (e : OpenPartialHomeomorph M X) (z : X),
          fullIntegerVelocityOperators tab e z (some i) =
            fullIntegerVelocityOperators base e z (some i)) := by
  intro R tab base
  refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,?_⟩
  intro i
  constructor
  · intro hi
    have re : R.weight.realField i = U i := by
      change (if i ∈ A then U i else W.weight.realField i) = _
      exact if_pos hi
    have im : R.weight.imagField i = V i := by
      change (if i ∈ A then V i else W.weight.imagField i) = _
      exact if_pos hi
    refine ⟨re,im,?_⟩
    intro e z
    let A₁ := registeredFineSwap W i (U i) (V i) (su i)
    let one := WeightCarrierTable.integer A₁.weight A₁.label φ wave
    obtain ⟨_,_,_,_,_,r,s,_⟩ := registered_fine_swap_same W i (U i) (V i) (su i) φ wave
    change A₁.weight.realField i = U i at r
    change A₁.weight.imagField i = V i at s
    have clock : tab.phase i z = one.phase i z := rfl
    change _ = fullIntegerVelocityOperators one e z (some i)
    simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,
      clock,re,im,r,s] <;> rfl
  intro hi
  have re : R.weight.realField i = W.weight.realField i := by
    change (if i ∈ A then U i else W.weight.realField i) = _
    exact if_neg hi
  have im : R.weight.imagField i = W.weight.imagField i := by
    change (if i ∈ A then V i else W.weight.imagField i) = _
    exact if_neg hi
  refine ⟨re,im,?_⟩
  intro e z
  have clock : tab.phase i z = base.phase i z := rfl
  simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,
    clock,re,im] <;> rfl

#print axioms registered_fine_replace_read

/-- Exactly the replaced slots whose new positions meet the given point. -/
def registeredFineReplaceActive {d : ℕ} (A : Finset (Fin d)) (U V : Fin d → M → Y) (x : M) :=
  A.filter fun i => x ∈ tsupport (U i) ∪ tsupport (V i)

#print axioms registeredFineReplaceActive

/-- All unreplaced slots keep their previous fees, including the mean.
A replaced slot outside the new joint support has fee zero. -/
def registeredFineReplaceFees {d : ℕ} (A : Finset (Fin d)) (U V : Fin d → M → Y)
    (x : M) (fee : Option (Fin d) → ℝ) (price : ℝ) : Option (Fin d) → ℝ :=
  let selected := Finset.univ.filter fun i => i ∉ A ∨ x ∈ tsupport (U i) ∪ tsupport (V i)
  Option.elim' (fee none) (fun i => if i ∈ selected then
    (if i ∈ A then price else fee (some i)) else 0)

#print axioms registeredFineReplaceFees

/-- Credit every removed fee and charge only active replacement slots. -/
theorem registered_fine_replace_total {d : ℕ} (A : Finset (Fin d)) (U V : Fin d → M → Y)
    (x : M) (fee : Option (Fin d) → ℝ) (price : ℝ) :
    let active := registeredFineReplaceActive A U V x
    let updated := registeredFineReplaceFees A U V x fee price
    (∀ i, i ∉ A → updated (some i) = fee (some i)) ∧
      (∀ i, i ∈ A → updated (some i) = if i ∈ active then price else 0) ∧
      (∑ t, updated t) = (∑ t, fee t) + ((active.card:ℝ)*price - ∑ i ∈ A, fee (some i)) := by
  intro active updated
  have stay (i : Fin d) (hi : i ∉ A) : updated (some i) = fee (some i) := by
    simp [updated,registeredFineReplaceFees,Option.elim',hi]
  have changeFee (i : Fin d) (hi : i ∈ A) :
      updated (some i) = if i ∈ active then price else 0 := by
    simp [updated,registeredFineReplaceFees,Option.elim',active,registeredFineReplaceActive,hi]
  refine ⟨stay,changeFee,?_⟩
  have each (i : Fin d) : updated (some i) = fee (some i) +
      ((if i ∈ active then price else 0) - (if i ∈ A then fee (some i) else 0)) := by
    by_cases hi : i ∈ A
    · rw [changeFee i hi,if_pos hi]
      abel
    · have off : i ∉ active := fun h => hi (Finset.mem_filter.mp h).1
      rw [stay i hi,if_neg hi,if_neg off,sub_zero,add_zero]
  rw [Fintype.sum_option,Fintype.sum_option]
  simp_rw [each]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter]
  have setEq (B : Finset (Fin d)) : (Finset.univ.filter fun i => i ∈ B) = B := by
    ext i
    simp
  rw [setEq,setEq,Finset.sum_const,nsmul_eq_mul,show updated none = fee none from rfl]
  abel

#print axioms registered_fine_replace_total

variable {L : Type*} [Fintype L] [DecidableEq L]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}

/-- The transition price is paid once. At the original primary width
the change of width factor is one. -/
def registeredFineObserverFee (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (k : ℕ) (v w : Pos) (bill : ℝ) : ℝ :=
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  (returnedVelocityChartPrice T k:ℝ)*((max 1 ((w:ℝ)/(v:ℝ)))^k*bill)

#print axioms registeredFineObserverFee

theorem registered_fine_observer_fee_native (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (k : ℕ) (v : Pos) (bill : ℝ) :
    let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
    registeredFineObserverFee site k v v bill = (returnedVelocityChartPrice T k:ℝ)*bill := by
  intro T
  simp only [registeredFineObserverFee,div_self v.property.ne',max_self,one_pow,one_mul]
  <;> rfl

#print axioms registered_fine_observer_fee_native

/-- Transfer the new fields from their own charts on the actual primary
register. Each live pair uses its material source interior. All retained
slots and the mean are read on the previous observation window. -/
theorem registered_fine_replace_window
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (A : Finset (Fin W.weight.count))
    (U V : Fin W.weight.count → M → Y) (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i))
    (source : Fin W.weight.count → L) (k : ℕ) (v w : Pos) (small : (w:ℝ) ≤ 1)
    (bill : ℝ) (o : L) (z : X) (hz : z ∈ site.obs o)
    {O : Set X} {fee : Option (Fin W.weight.count) → ℝ}
    (op : IsOpen O) (mem : z ∈ O) (inside : O ⊆ (site.chart o).target) :
    let actual := site.withMaterialPhases phase wave
    let ob := site.chart o
    let x := ob.symm z
    let base := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
    let R := registeredFineReplace W A U V su
    let tab := fun b => WeightCarrierTable.integer R.weight R.label (actual.phase b) (actual.wavelength b)
    let price := registeredFineObserverFee site k v w bill
    let updated := registeredFineReplaceFees A U V x fee price
    (∀ t : Option (Fin W.weight.count), (∀ i ∈ A, t ≠ some i) →
      ForcingJet k w O {z} (fun y => (fullIntegerVelocityOperators base ob y t).1) (fee t) ∧
      ForcingJet k w O {z} (fun y => (fullIntegerVelocityOperators base ob y t).2) (fee t)) →
    (∀ i ∈ A,
      let e := site.chart (source i)
      let f := registeredFineSlotVelocity W i (actual.phase (source i)) (actual.wavelength (source i))
        e (U i) (V i) (su i)
      tsupport (U i) ∪ tsupport (V i) ⊆ e.symm '' CenteredGaussianMenu.sourceInterior site (source i) ∧
      ForcingJet k v e.target e.target (fun y => (f y).1) bill ∧
      ForcingJet k v e.target e.target (fun y => (f y).2) bill) →
    ∃ P : Set X, IsOpen P ∧ z ∈ P ∧ P ⊆ O ∧
      FullVelocityJetTable (tab o) ob k w P {z} updated := by
  intro actual ob x base R tab price updated old rows
  let selected := Finset.univ.filter fun i => i ∉ A ∨ x ∈ tsupport (U i) ∪ tsupport (V i)
  let cost := fun i => if i ∈ A then price else fee (some i)
  have target : z ∈ ob.target := inside mem
  have sub : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr mem
  have read (b : L) := (registered_fine_replace_read W A U V su
    (actual.phase b) (actual.wavelength b)).2.2.2.2.2
  have off (i : Fin W.weight.count) (hi : i ∉ selected) :
      x ∉ tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i) := by
    have ia : i ∈ A := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩)
    obtain ⟨re,im,_⟩ := (read o i).1 ia
    change R.weight.realField i = U i at re
    change R.weight.imagField i = V i at im
    rw [re,im]
    exact fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)
  have carried (i : Fin W.weight.count) (hi : i ∈ selected) :
      ∃ P : Set X, IsOpen P ∧ z ∈ P ∧
        ForcingJet k w P {z}
          (fun y => (fullIntegerVelocityOperators (tab o) ob y (some i)).1) (cost i) ∧
        ForcingJet k w P {z}
          (fun y => (fullIntegerVelocityOperators (tab o) ob y (some i)).2) (cost i) := by
    by_cases ia : i ∈ A
    case neg =>
      have same := ((read o i).2 ia).2.2 ob
      have keep := old (some i) (fun j hj eq => ia ((Option.some.inj eq).symm ▸ hj))
      rw [show cost i = fee (some i) from if_neg ia]
      exact ⟨O,op,mem,ForcingJet.congr op sub keep.1
          (fun y _ => congrArg Prod.fst (same y)),
        ForcingJet.congr op sub keep.2 (fun y _ => congrArg Prod.snd (same y))⟩
    let e := site.chart (source i)
    have live : x ∈ tsupport (U i) ∪ tsupport (V i) :=
      (Finset.mem_filter.mp hi).2.resolve_left (fun h => h ia)
    obtain ⟨held,re,im⟩ := rows i ia
    have here : x ∈ e.source ∧ x ∈ site.window (source i) := by
      obtain ⟨p,hp,eq⟩ := held live
      rw [← eq]
      exact ⟨e.map_target (interior_subset hp).1,(interior_subset hp).2⟩
    have same := ((read (source i) i).1 ia).2.2 e
    have fr : ForcingJet k v e.target e.target
        (fun y => (fullIntegerVelocityOperators (tab (source i)) e y (some i)).1) bill :=
      ForcingJet.congr e.open_target Subset.rfl re (fun y _ => congrArg Prod.fst (same y))
    have fi : ForcingJet k v e.target e.target
        (fun y => (fullIntegerVelocityOperators (tab (source i)) e y (some i)).2) bill :=
      ForcingJet.congr e.open_target Subset.rfl im (fun y _ => congrArg Prod.snd (same y))
    let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    rw [show cost i = price from if_pos ia]
    exact returnedVelocity_at_observer R site phase wave (source i) o (some i) k w small
      e.target e.target e.open_target z target here.1 T (by exact_mod_cast tr.1)
      (e.map_source here.1) (e.map_source here.1)
      (fun l positive enough => tr.2 site.center site.scale site.smallScale _ _ z hz
        here.2 l positive (by omega)) ((max 1 ((w:ℝ)/(v:ℝ)))^k*bill)
      ⟨fr.change_width (v:=w) le_rfl Subset.rfl Subset.rfl,
       fi.change_width (v:=w) le_rfl Subset.rfl Subset.rfl⟩
  exact exists_singleton_fullVelocityJetTable (tab o) ob z target k w O op mem selected cost
    (fee none) off (old none (fun _ _ => by simp)) carried

#print axioms registered_fine_replace_window

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)

/-- Support of the sum for a slot forces an occupied cell at the same
physical point. Projection to slots can only decrease the active count. -/
theorem registered_fine_replace_active_count
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (U V : registeredFineSlotsUsed G → M → Y)
    (live : ∀ p : registeredFineSlotsUsed G, ∀ x ∈ tsupport (U p) ∪ tsupport (V p),
      let c := p.val.1
      (tsupport (G.partition c)).Nonempty ∧ site.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (A : Finset (Fin W.weight.count)) (x : M) :
    let F := fun i => ∑ p : registeredFineSlotCells G i, U p.val
    let H := fun i => ∑ p : registeredFineSlotCells G i, V p.val
    let active := registeredFineReplaceActive A F H x
    (active.card:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))) := by
  intro F H active
  let occupied := Finset.univ.filter fun p => x ∈ tsupport (U p) ∪ tsupport (V p)
  let slot := fun p : registeredFineSlotsUsed G => p.val.2
  have incl : active ⊆ occupied.image slot := by
    intro i hi
    have hit : x ∈ tsupport (F i) ∪ tsupport (H i) := (Finset.mem_filter.mp hi).2
    by_contra miss
    let I := registeredFineSlotCells G i
    have away (p : I) :
        tsupport (U p.val) ∪ tsupport (V p.val) ⊆ ({x} : Set M)ᶜ := by
      intro y hy hyx
      have eq : y = x := mem_singleton_iff.mp hyx
      subst y
      exact miss (Finset.mem_image.mpr
        ⟨p.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,p.property⟩)
    have off : tsupport (F i) ∪ tsupport (H i) ⊆ ({x} : Set M)ᶜ :=
      union_subset
        (registered_fine_slot_sum_support (fun p : I => U p.val) (fun p => subset_union_left.trans (away p)))
        (registered_fine_slot_sum_support (fun p : I => V p.val) (fun p => subset_union_right.trans (away p)))
    exact off hit (mem_singleton x)
  refine (Nat.cast_le.mpr ((Finset.card_le_card incl).trans Finset.card_image_le)).trans ?_
  rw [← Finset.card_image_of_injective occupied (registered_fine_slot_entry_injective G)]
  refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
    (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct
    x (occupied.image (registeredFineSlotEntry G)) ?_ ?_
  · intro a ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    exact registered_fine_slot_entry_single G p
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  rw [(registered_fine_slot_entry_spec G p).1]
  exact live p x (Finset.mem_filter.mp hp).2

#print axioms registered_fine_replace_active_count

/-- The slot receipt needed for simultaneous replacement. All columns are
the already chosen cell sums. There is no additional phase assumption. -/
def RegisteredFineReplacementRows (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (source : Fin W.weight.count → L)
    (F H : Fin W.weight.count → M → Y) (sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i))
    (J : ℕ) (v : Pos) (bill : ℝ) : Prop :=
  let actual := site.withMaterialPhases phase wave
  ∀ i : Fin W.weight.count,
    let e := site.chart (source i)
    let f := registeredFineSlotVelocity W i (actual.phase (source i)) (actual.wavelength (source i))
      e (F i) (H i) (sf i)
    tsupport (F i) ∪ tsupport (H i) ⊆ e.symm '' CenteredGaussianMenu.sourceInterior site (source i) ∧
    ∀ k : ℕ, k+1 ≤ J →
      ForcingJet k v e.target e.target (fun y => (f y).1) bill ∧
      ForcingJet k v e.target e.target (fun y => (f y).2) bill

#print axioms RegisteredFineReplacementRows

/-- A zero mean allows a completely new table on the old register
without asking for any prior velocity estimates. -/
theorem registered_fine_replace_all
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (zero : W.weight.mean = 0)
    (source : Fin W.weight.count → L) (F H : Fin W.weight.count → M → Y)
    (sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i)) {J : ℕ} {v : Pos} {bill : ℝ}
    (rows : RegisteredFineReplacementRows site phase wave W source F H sf J v bill)
    (k : ℕ) (order : k+1 ≤ J) (w : Pos) (small : (w:ℝ) ≤ 1)
    (o : L) (z : X) (hz : z ∈ site.obs o) :
    let actual := site.withMaterialPhases phase wave
    let ob := site.chart o
    let x := ob.symm z
    let R := registeredFineReplace W Finset.univ F H sf
    let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
    let active := registeredFineReplaceActive Finset.univ F H x
    let price := registeredFineObserverFee site k v w bill
    let updated := registeredFineReplaceFees Finset.univ F H x 0 price
    (∑ t, updated t) = (active.card:ℝ)*price ∧
      ∃ P : Set X, IsOpen P ∧ z ∈ P ∧ P ⊆ ob.target ∧ FullVelocityJetTable tab ob k w P {z} updated := by
  intro actual ob x R tab active price updated
  have target : z ∈ ob.target := nativeOuterCutoff_support_in_chart
    (site.atlas.supportCutoff o) _ _ hz
  let base := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
  constructor
  · have total := (registered_fine_replace_total Finset.univ F H x 0 price).2.2
    simpa only [Pi.zero_apply,Finset.sum_const_zero,sub_zero,zero_add] using total
  refine registered_fine_replace_window (site:=site) (phase:=phase) (wave:=wave)
    W Finset.univ F H sf source k v w small bill o z hz (fee:=0)
    ob.open_target target Subset.rfl ?_ (fun i _ => ⟨(rows i).1,(rows i).2 k order⟩)
  intro t unused
  cases t with
  | some i => exact (unused i (Finset.mem_univ i) rfl).elim
  | none =>
    refine fullIntegerVelocityOperators_mean base ob
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
      k w ob.target {z} ob.open_target (singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl ?_
    intro j _ y _
    change (w:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (W.weight.mean ∘ (ob.symm : X → M)) y‖ ≤ 0
    rw [zero]
    change (w:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _ : X => (0:Y)) y‖ ≤ 0
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:Y),Pi.zero_apply,norm_zero,mul_zero]

#print axioms registered_fine_replace_all

/-- Normalize the total active charge at any observation width. The
native-width specialization has no derivative loss. -/
theorem registered_fine_replace_price (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (k : ℕ)
    (v w : Pos) {count speed overlap active : ℝ} (cp : 0 < count) (ns : 0 ≤ speed)
    (no : 0 ≤ overlap) (bound : active ≤ count) :
    let bill := overlap*(speed/count)
    active*registeredFineObserverFee site k v w bill ≤
      registeredFineObserverFee site k v w (overlap*speed) := by
  intro bill
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let P := (returnedVelocityChartPrice T k:ℝ)
  let ratio := (max 1 ((w:ℝ)/(v:ℝ)))^k
  have np : 0 ≤ P := NNReal.coe_nonneg _
  have nr : 0 ≤ ratio := pow_nonneg (le_max_of_le_left zero_le_one) k
  have nb : 0 ≤ bill := mul_nonneg no (div_nonneg ns cp.le)
  change active*(P*(ratio*bill)) ≤ P*(ratio*(overlap*speed))
  refine (mul_le_mul_of_nonneg_right bound (mul_nonneg np (mul_nonneg nr nb))).trans_eq ?_
  unfold bill
  rw [mul_left_comm count P,mul_left_comm count ratio,mul_left_comm count overlap,
    mul_comm count,div_mul_cancel₀ _ cp.ne']

#print axioms registered_fine_replace_price

/-- Every subset has a table on each observer window. For the whole
register the second clause gives the table without using any old window. -/
def RegisteredFineWholeTables (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (F H : Fin W.weight.count → M → Y)
    (J : ℕ) (v : Pos) (count : ℝ) : Prop :=
  let actual := site.withMaterialPhases phase wave
  let speed := site.amplitude^(-(1:ℝ)/40)
  let overlap := min (registeredClosedMultiplicity n (Fintype.card L)) count
  let bill := overlap*(speed/count)
  ∃ sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i),
    ∀ k : ℕ, k+1 ≤ J → ∀ w : Pos, (w:ℝ) ≤ 1 →
    ∀ o : L, ∀ z ∈ site.obs o,
    let ob := site.chart o
    let x := ob.symm z
    let price := registeredFineObserverFee site k v w bill
    let cap := registeredFineObserverFee site k v w (overlap*speed)
    let base := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
    let tab := fun A : Finset (Fin W.weight.count) =>
      let R := registeredFineReplace W A F H sf
      WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
    (∀ A : Finset (Fin W.weight.count),
      let active := registeredFineReplaceActive A F H x
      (active.card:ℝ) ≤ count ∧ (active.card:ℝ)*price ≤ cap ∧
      ∀ {O : Set X} {fee : Option (Fin W.weight.count) → ℝ},
        IsOpen O → z ∈ O → O ⊆ ob.target → FullVelocityJetTable base ob k w O {z} fee →
      let updated := registeredFineReplaceFees A F H x fee price
      (∀ i, i ∉ A → updated (some i) = fee (some i)) ∧
      (∀ i, i ∈ A → updated (some i) = if i ∈ active then price else 0) ∧
      (∑ t, updated t) = (∑ t, fee t) + ((active.card:ℝ)*price - ∑ i ∈ A, fee (some i)) ∧
      ∃ P : Set X, IsOpen P ∧ z ∈ P ∧ P ⊆ O ∧ FullVelocityJetTable (tab A) ob k w P {z} updated) ∧
    (W.weight.mean = 0 →
      let active := registeredFineReplaceActive Finset.univ F H x
      let updated := registeredFineReplaceFees Finset.univ F H x 0 price
      (∑ t, updated t) = (active.card:ℝ)*price ∧ (∑ t, updated t) ≤ cap ∧
      ∃ P : Set X, IsOpen P ∧ z ∈ P ∧ P ⊆ ob.target ∧
        FullVelocityJetTable (tab Finset.univ) ob k w P {z} updated)

#print axioms RegisteredFineWholeTables

/-- Apply the actual active-count receipt to the very same slot sums as
in the primary displacement. No estimate involves the size of the box. -/
theorem registered_fine_whole_table
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (U V : registeredFineSlotsUsed G → M → Y)
    (live : ∀ p : registeredFineSlotsUsed G, ∀ x ∈ tsupport (U p) ∪ tsupport (V p),
      let c := p.val.1
      (tsupport (G.partition c)).Nonempty ∧ site.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (source : Fin W.weight.count → L) (J : ℕ) (v : Pos) :
    let count := site.amplitude^(-(4*C₀*(β+η)))
    let speed := site.amplitude^(-(1:ℝ)/40)
    let overlap := min (registeredClosedMultiplicity n (Fintype.card L)) count
    let F := fun i => ∑ p : registeredFineSlotCells G i, U p.val
    let H := fun i => ∑ p : registeredFineSlotCells G i, V p.val
    (∃ sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i),
      RegisteredFineReplacementRows site phase wave W source F H sf J v (overlap*(speed/count))) →
    RegisteredFineWholeTables site phase wave W F H J v count := by
  intro count speed overlap F H given
  obtain ⟨sf,rows⟩ := given
  let bill := overlap*(speed/count)
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  have no : 0 ≤ overlap := le_min (by unfold registeredClosedMultiplicity; positivity) cp.le
  unfold RegisteredFineWholeTables
  intro actual _ _ _
  refine ⟨sf,?_⟩
  intro k order w small o z hz ob x price cap base tab
  have paid (A : Finset (Fin W.weight.count)) :
      let active := registeredFineReplaceActive A F H x
      (active.card:ℝ) ≤ count ∧ (active.card:ℝ)*price ≤ cap := by
    intro active
    have card := registered_fine_replace_active_count (site:=site) (phase:=phase) (wave:=wave)
      G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct U V live A x
    exact ⟨card,registered_fine_replace_price site k v w cp ns no card⟩
  constructor
  · intro A active
    refine ⟨(paid A).1,(paid A).2,?_⟩
    intro O fee op mem inside old updated
    obtain ⟨keep,charge,total⟩ := registered_fine_replace_total A F H x fee price
    refine ⟨keep,charge,total,?_⟩
    exact registered_fine_replace_window (site:=site) (phase:=phase) (wave:=wave)
      W A F H sf source k v w small bill o z hz (fee:=fee) op mem inside
      (fun t _ => old t) (fun i _ => ⟨(rows i).1,(rows i).2 k order⟩)
  intro zero active updated
  obtain ⟨total,table⟩ :=
    registered_fine_replace_all W zero source F H sf rows k order w small o z hz
  exact ⟨total,total.trans_le (paid Finset.univ).2,table⟩

#print axioms registered_fine_whole_table

/-- Read the all-slot table at a named rate. The only remaining price
test is scalar. It includes the requested width change and chart cost. -/
theorem registered_fine_whole_observed
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (zero : W.weight.mean = 0)
    (F H : Fin W.weight.count → M → Y) {J : ℕ} {v : Pos} {count : ℝ}
    (paid : RegisteredFineWholeTables site phase wave W F H J v count) :
    let actual := site.withMaterialPhases phase wave
    let speed := site.amplitude^(-(1:ℝ)/40)
    let overlap := min (registeredClosedMultiplicity n (Fintype.card L)) count
    ∃ sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i),
      let R := registeredFineReplace W Finset.univ F H sf
      ∀ k : ℕ, k+1 ≤ J → ∀ w : Pos, (w:ℝ) ≤ 1 →
      ∀ (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ),
      rate.Pays site.amplitude site.δ τ prior
        (registeredFineObserverFee site k v w (overlap*speed)) →
      ∀ o : L, ∀ z ∈ site.obs o, actual.observedVelocityWindow R o k w rate τ prior z := by
  intro actual speed overlap
  obtain ⟨sf,all⟩ := paid
  refine ⟨sf,?_⟩
  intro R k order w small rate τ prior price o z hz
  obtain ⟨_,le,P,op,hit,domain,table⟩ := (all k order w small o z hz).2 zero
  exact ⟨P,_,op,hit,domain,table,price.down
    (Finset.sum_nonneg fun t _ => (table t).1.budget.2.1) le⟩

#print axioms registered_fine_whole_observed

end RegisteredFineWholeTable

section RegisteredFineFirstRooms
open Metric Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

variable {L : Type*} [Fintype L] [DecidableEq L]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}

/-- At level zero, both later fields can be the installed primary.
Retain the very same spectrum and the continuation for its mixed entries. -/
theorem registered_fine_entry_rooms
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (origins : L → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origins a) mesh x) ⊆ box) :
    let observed := site.withMaterialPhases phase wave
    let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition site.atlas site.center site.scale origins mesh box enough
    let origin := fun c : ↥cuts => c.val.1
    let idx := fun c : ↥cuts => c.val.2
    ∀ inside : ∀ c, tsupport (part c) ⊆ (observed.chart (origin c)).source,
    let two : 1 ≤ (0 : Fin 3).val → W.hasLetterOrder 2 :=
      fun h => False.elim ((by decide : ¬ 1 ≤ (0 : Fin 3).val) h)
    let three : 2 ≤ (0 : Fin 3).val → W.hasLetterOrder 3 :=
      fun h => False.elim ((by decide : ¬ 2 ≤ (0 : Fin 3).val) h)
    let G := RegisteredGridSpectrum.on_rooms observed W W W 0 cover.hasLetterOrder
      two three origin part inside
    let bodies := ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale
      origins mesh (G.origin c) (idx c)
    let masks := ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin c) (idx c)
    let paid := RegisteredGridSpectrum.roomPaletteBound site phase wave G cover
    ∀ {overlap labels carried second third rest : Prop},
      (overlap ∧ bodies ∧ masks ∧ labels ∧ carried ∧
        ((1 ≤ (0 : Fin 3).val → second) → (2 ≤ (0 : Fin 3).val → third) → paid ∧ rest)) →
      bodies ∧ masks ∧ paid ∧ Function.Injective (fun c => (G.origin c,idx c)) ∧ rest := by
  intro observed cuts part origin idx inside two three G bodies masks paid
    overlap labels carried second third rest offered
  obtain ⟨_,body,mask,_,_,read⟩ := offered
  obtain ⟨palette,more⟩ := read
    (fun h => False.elim ((by decide : ¬ 1 ≤ (0 : Fin 3).val) h))
    (fun h => False.elim ((by decide : ¬ 2 ≤ (0 : Fin 3).val) h))
  refine ⟨body,mask,palette,?_,more⟩
  intro p q eq
  change (p.val.1,p.val.2) = (q.val.1,q.val.2) at eq
  exact Subtype.ext (Prod.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))

#print axioms registered_fine_entry_rooms

/-- The physical seed's primary count survives both tariff changes.
The prepayment uses this exact rate, with the full chart multiplicity. -/
theorem registered_fine_entry_count
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (grade tags slots dim : ℕ) (power : Pos) (base : NativeGridSeedCosts)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let h := site.amplitude
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots base dim power pre mass intensity shape frequency)
    let rate := samplingGridCountRate n (tags*slots) 2 (fun _ : Unit => dim) (fun _ => power)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let scale := registeredClosedMultiplicity n (Fintype.card L)*8
    cover.countRate = cost.primaryCount.coefficient →
    (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ scale*(rate.coefficient:ℝ)*h^(-(C₀*(par.β+par.η))) →
      (q:ℝ) ≤ h^(-(4*C₀*(par.β+par.η)))) →
    cover.countRate = rate.coefficient ∧
    (cover.loss:ℝ) = C₀*(par.β+par.η) ∧
    ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (cover.countRate:ℝ)*h^(-(C₀*(par.β+par.η))) →
      (q:ℝ) ≤ h^(-(4*C₀*(par.β+par.η))) := by
  intro h cost rate C₀ scale amount loss ticket
  have primary : cost.primaryCount = rate := rfl
  have exactRate : cover.countRate = rate.coefficient :=
    amount.trans (congrArg ForcingSeedRate.coefficient primary)
  have exponent : (cost.primaryCount.loss:ℝ) = C₀ := rfl
  refine ⟨exactRate,loss.trans (congrArg (fun z : ℝ => z*(par.β+par.η)) exponent),?_⟩
  intro q small
  rw [exactRate] at small
  exact ticket q small

#print axioms registered_fine_entry_count

end RegisteredFineFirstRooms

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

@[reducible] private local instance registeredFineTableFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineTableFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Choose one set of visits. Its grouped positions simultaneously furnish the
whole velocity table, and their joint strain is the one before grouping. -/
theorem OriginalTerminalTemplates.registered_fine_actual_tables [DecidableEq L]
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
      let F := fun i => ∑ p : registeredFineSlotCells G i, U p.val
      let H := fun i => ∑ p : registeredFineSlotCells G i, V p.val
      W.weight.mean = 0 ∧ (∑ i, F i) = ∑ p, U p ∧ (∑ i, H i) = ∑ p, V p ∧
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (H i)) ∧
      RegisteredFineWholeTables site phase wave W F H J v count := by
  classical
  intro Node Key center zone ratio draw tested fresh other later h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct rate amount loss ticket Used answer
  obtain ⟨guard,U,V,spec,su,sv,joint,slotsPaid⟩ :=
    OriginalTerminalTemplates.registered_fine_actual_family
      (parameter:=parameter) (cbk:=cbk) (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) (site:=site) (owner:=owner) (radius:=radius)
      geometry par floor freq err fee solution rooms part positionPrice same windows width bought
      order step arity selected packets haloNN tested fresh other later src cover layout read G
      origins idx body masks palette distinct rate amount loss ticket
  refine ⟨guard,U,V,spec,su,sv,joint,?_⟩
  intro F H
  let source := fun i : Fin W.weight.count => owner (number.symm i).1.val
  choose sf sh held nn bounded paid using slotsPaid
  refine ⟨rfl,registered_fine_sum_by_slot (site:=site) (phase:=phase) (wave:=wave) G U,
    registered_fine_sum_by_slot (site:=site) (phase:=phase) (wave:=wave) G V,sh,?_⟩
  refine registered_fine_whole_table (site:=site) (phase:=phase) (wave:=wave) G cover palette
    (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket origins mesh idx distinct U V ?_
    source J v ⟨sf,?_⟩
  · intro p x hx
    obtain ⟨hit,piece,_⟩ := spec p
    obtain ⟨_,_,ku,kv,_,placed,_⟩ := piece
    exact ⟨hit,(placed.2 x (union_subset ku kv hx)).2⟩
  unfold RegisteredFineReplacementRows
  intro installed i e f
  refine ⟨(held i).trans (image_mono inter_subset_right),?_⟩
  intro k hk
  exact ⟨(paid i k hk).1,(paid i k hk).2.1⟩

#print axioms OriginalTerminalTemplates.registered_fine_actual_tables

end RegisteredFineContributions
end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
