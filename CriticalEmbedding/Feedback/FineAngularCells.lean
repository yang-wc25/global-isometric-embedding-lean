import CriticalEmbedding.Feedback.FinePrimarySlots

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

section RegisteredFineFiberSlow
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Convergence.Smoothing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- A live cell has a representative, whose slot can vary with the cell.
The cell coordinate makes the chosen harmonic representatives injective. -/
theorem registered_fine_fiber_overlap
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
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
    (live : Cut → Prop)
    (represented : ∀ q : {q : Cut // live q}, ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val)
    (occupied : ∀ q : {q : Cut // live q}, (tsupport (G.partition q.val)).Nonempty)
    (x : M) (A : Finset {q : Cut // live q})
    (hit : ∀ q ∈ A, site.chart (G.origin q.val) x ∈ closedBall
      (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)) :
    (A.card:ℝ) ≤ min (registeredClosedMultiplicity n (Fintype.card L))
      (site.amplitude^(-(4*C₀*(β+η)))) := by
  let D := {q : Cut // live q}
  let cell : D → Cut := Subtype.val
  have inj : Function.Injective cell := fun _ _ h => Subtype.ext h
  choose pick same using represented
  let entry := fun q : D => registeredFineSlotEntry G (pick q)
  have locate (q : D) : mixedGridCell G.labels (entry q) = q.val :=
    (registered_fine_slot_entry_spec G (pick q)).1.trans (same q)
  have one : Function.Injective entry := by
    intro q r eq
    exact Subtype.ext ((locate q).symm.trans ((congrArg (mixedGridCell G.labels) eq).trans (locate r)))
  apply le_min
  · let coord := fun l : L => (fun j => ((mesh:ℝ)⁻¹ • (site.chart l x - origins l)) j)
    rw [← Finset.card_image_of_injective A inj]
    apply primary_grid_card_of_real_coordinate_bounds (A.image cell) G.origin idx distinct coord
      (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    apply primaryGrid_coordinate_bound (origins (G.origin q.val)) (site.chart (G.origin q.val) x)
      mesh (idx q.val)
    intro j
    have h := hit q hq
    rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm (Real.sqrt (n:ℝ)+1)] at h
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (site.chart (G.origin q.val) x -
        nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) j).trans h
  rw [← Finset.card_image_of_injective A one]
  refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
    (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
    origins mesh idx distinct x (A.image entry) ?_ ?_
  · intro a ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
    exact registered_fine_slot_entry_single G (pick q)
  intro a ha
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
  rw [locate q]
  exact ⟨occupied q,hit q hq⟩

#print axioms registered_fine_fiber_overlap

/-- The two dephased jets at one slot acquire exactly the absolute
scalar multiplier. The smooth proof may come from the installed table. -/
theorem registered_fine_primary_scaled_jet
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    (a : ℝ) (U₁ V₁ : M → Y) (su₁ : ContMDiff IM 𝓘(ℝ,Y) ∞ U₁)
    (re : U₁ = a • U) (im : V₁ = a • V)
    {N : ℕ} {v : Pos} {O Z : Set X} {bill : ℝ} (op : IsOpen O) (sub : Z ⊆ O) :
    let f := registeredFineSlotVelocity W i φ wave e U V su
    let g := registeredFineSlotVelocity W i φ wave e U₁ V₁ su₁
    ForcingJet N v O Z (fun z => (f z).1) bill →
    ForcingJet N v O Z (fun z => (f z).2) bill →
    ForcingJet N v O Z (fun z => (g z).1) (|a|*bill) ∧
      ForcingJet N v O Z (fun z => (g z).2) (|a|*bill) := by
  intro f g first second
  have eq (z : X) : g z = a • f z :=
    registered_fine_primary_scaled W i φ wave e U V su sv a U₁ V₁ su₁ re im z
  exact ⟨ForcingJet.congr op sub (ForcingJet.scale op sub a first) (fun z _ => congrArg Prod.fst (eq z)),
    ForcingJet.congr op sub (ForcingJet.scale op sub a second) (fun z _ => congrArg Prod.snd (eq z))⟩

#print axioms registered_fine_primary_scaled_jet

end RegisteredFineFiberSlow

section RegisteredFineFiberCount
open Metric Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

variable {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}

/-- Count the harmonics at the original palette rate and loss, before
using any allowance for powers of the amplitude. -/
theorem registered_fine_harmonic_count_raw
    {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i.castSucc Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (x : M) (A : Finset (Fin G.count))
    (single : ∀ a ∈ A, (mixedGridLabel G.labels a).support.card ≤ 1)
    (hit : ∀ a ∈ A,
      let c := mixedGridCell G.labels a
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall (nativeGridCenter (origins (G.origin c)) mesh (idx c))
        (materialGridRadius n mesh)) :
    (A.card:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
  let cells := A.image (mixedGridCell G.labels)
  have placed : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells :=
    fun _ ha => Finset.mem_image_of_mem _ ha
  have live : ∀ c ∈ cells, (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall (nativeGridCenter (origins (G.origin c)) mesh (idx c))
        (materialGridRadius n mesh) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    exact hit a ha
  have counted := registered_fine_active_count (site:=site) (phase:=phase) (wave:=wave)
    G cover rooms origins mesh idx distinct x cells live A 8 (G.harmonic_count A cells single placed)
  simpa only [show ((8:ℕ):ℝ) = 8 by norm_num] using counted

#print axioms registered_fine_harmonic_count_raw

/-- Each active physical slot comes from some occupied unsigned pair
and an angular index in that pair's fiber. Repeated points and repeated
witnesses do not increase the cardinality of the image. -/
theorem registered_fine_fiber_active_count
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    {I : Type*} {D : I → Type*} {slots : ℕ}
    (number : (Σ i : I, D i × Fin slots) ≃ Fin W.weight.count)
    (F H : Fin W.weight.count → M → Y) (x : M)
    (hit : ∀ slot, x ∈ tsupport (F slot) ∪ tsupport (H slot) →
      ∃ p : registeredFineSlotsUsed G,
        ((tsupport (G.partition p.val.1)).Nonempty ∧
          site.chart (G.origin p.val.1) x ∈ closedBall
            (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
            (materialGridRadius n mesh)) ∧
        ∃ j : Fin slots,
          number ⟨(number.symm p.val.2).1,(number.symm p.val.2).2.1,j⟩ = slot) :
    let active := registeredFineReplaceActive Finset.univ F H x
    (active.card:ℝ) ≤ (slots:ℝ)*registeredClosedMultiplicity n (Fintype.card L)*8*
      (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
  intro active
  let occupied := Finset.univ.filter fun p : registeredFineSlotsUsed G =>
    (tsupport (G.partition p.val.1)).Nonempty ∧
      site.chart (G.origin p.val.1) x ∈ closedBall
        (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
        (materialGridRadius n mesh)
  let expand := fun t : Fin slots × registeredFineSlotsUsed G =>
    let node := number.symm t.2.val.2
    number ⟨node.1,node.2.1,t.1⟩
  have incl : active ⊆ (Finset.univ ×ˢ occupied).image expand := by
    intro slot hs
    obtain ⟨p,hp,j,eq⟩ := hit slot (Finset.mem_filter.mp hs).2
    exact Finset.mem_image.mpr ⟨(j,p),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩,eq⟩
  have bound : active.card ≤ slots*occupied.card := by
    have size := (Finset.card_le_card incl).trans Finset.card_image_le
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at size
    exact size
  have raw : (occupied.card:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
    rw [← Finset.card_image_of_injective occupied (registered_fine_slot_entry_injective G)]
    refine registered_fine_harmonic_count_raw (site:=site) (phase:=phase) (wave:=wave)
      (i:=(0:Fin 2)) G cover rooms origins mesh idx distinct x
      (occupied.image (registeredFineSlotEntry G)) ?_ ?_
    · intro a ha
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
      exact registered_fine_slot_entry_single G p
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    rw [(registered_fine_slot_entry_spec G p).1]
    exact (Finset.mem_filter.mp hp).2
  calc
    (active.card:ℝ) ≤ (slots:ℝ)*(occupied.card:ℝ) := by exact_mod_cast bound
    _ ≤ (slots:ℝ)*(registeredClosedMultiplicity n (Fintype.card L)*8*
      (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ))) :=
      mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg _)
    _ = _ := by simp only [mul_assoc]

#print axioms registered_fine_fiber_active_count

end RegisteredFineFiberCount

section RegisteredFineFiberRow
open Metric Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Sum all live cells for this angular value on its actual clock.
Only the geometric overlap enters the price. Each point in the scaled
support has a contributing cell, even if different cells used different
representatives when they entered the spectrum. -/
theorem registered_fine_fiber_row_at
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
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
    (live : Cut → Prop) (slot : Fin W.weight.count) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (J S₁ : ℕ) (err v : Pos) (count price : ℝ) (np : 0 ≤ price) :
    let D := {q : Cut // live q}
    let ob := site.chart o
    let actual := site.withMaterialPhases phase wave
    ∀ (guard : D → Set X) (U V : D → M → Y),
    ∀ (each : ∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count v c ξ (guard q) (U q) (V q) ∧
      ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val),
    (∀ q : D,
      let f := registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o)
        ob (U q) (V q) (each q).2.1.1
      ∀ k : ℕ, k+1 ≤ S₁ →
        ForcingJet k v ob.target ob.target (fun z => (f z).1) price ∧
        ForcingJet k v ob.target ob.target (fun z => (f z).2) price) →
    let F := ∑ q : D, U q
    let H := ∑ q : D, V q
    ∀ (a : ℝ) (F₁ H₁ : M → Y) (sf₁ : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁),
    F₁ = a • F → H₁ = a • H →
    let g := registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o) ob F₁ H₁ sf₁
    let bill := |a|*(registeredClosedMultiplicity n (Fintype.card L)*price)
    tsupport F₁ ∪ tsupport H₁ ⊆ ob.symm '' CenteredGaussianMenu.sourceInterior site o ∧
    (∀ x ∈ tsupport F₁ ∪ tsupport H₁, ∃ q : D,
      x ∈ tsupport (U q) ∪ tsupport (V q) ∧
      (tsupport (G.partition q.val)).Nonempty ∧
      site.chart (G.origin q.val) x ∈ closedBall
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)) ∧
    ∀ k : ℕ, k+1 ≤ S₁ →
      ForcingJet k v ob.target ob.target (fun z => (g z).1) bill ∧
      ForcingJet k v ob.target ob.target (fun z => (g z).2) bill := by
  intro D ob actual guard U V each rows F H a F₁ H₁ sf₁ re im g bill
  let seen := {x : M | ∃ q : D, x ∈ tsupport (U q) ∪ tsupport (V q)}
  have first : tsupport F ⊆ seen :=
    registered_fine_slot_sum_support U (Z:=seen) (fun q _ hx => ⟨q,Or.inl hx⟩)
  have second : tsupport H ⊆ seen :=
    registered_fine_slot_sum_support V (Z:=seen) (fun q _ hx => ⟨q,Or.inr hx⟩)
  have included : tsupport F₁ ∪ tsupport H₁ ⊆ seen := by
    rw [re,im]
    exact union_subset ((tsupport_smul_subset_right (fun _ : M => a) F).trans first)
      ((tsupport_smul_subset_right (fun _ : M => a) H).trans second)
  have place (q : D) (x : M) (hx : x ∈ tsupport (U q) ∪ tsupport (V q)) :
      x ∈ ob.symm '' CenteredGaussianMenu.sourceInterior site o ∧
      site.chart (G.origin q.val) x ∈ closedBall
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh) := by
    obtain ⟨_,_,ku,kv,inside,placed,_⟩ := (each q).2.1
    have marked := union_subset ku kv hx
    exact ⟨image_mono inside marked,(placed.2 x marked).2⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq⟩ := included hx
    exact (place q x hq).1
  · intro x hx
    obtain ⟨q,hq⟩ := included hx
    exact ⟨q,hq,(each q).1,(place q x hq).2⟩
  intro k order
  let B := registeredClosedMultiplicity n (Fintype.card L)
  let overlap := min B (site.amplitude^(-(4*C₀*(β+η))))
  have active (x : M) :
      ((Finset.univ.filter fun q : D => x ∈ tsupport (U q) ∪ tsupport (V q)).card:ℝ) ≤ overlap := by
    refine registered_fine_fiber_overlap (site:=site) (phase:=phase) (wave:=wave)
      G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct live
      (fun q => (each q).2.2) (fun q => (each q).1) x _ ?_
    intro q hq
    exact (place q x (Finset.mem_filter.mp hq).2).2
  have su (q : D) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U q) := (each q).2.1.1
  have sv (q : D) : ContMDiff IM 𝓘(ℝ,Y) ∞ (V q) := (each q).2.1.2.1
  have sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F :=
    contMDiff_finsetSum' (t:=Finset.univ) (f:=U) (fun q _ => su q)
  have sh : ContMDiff IM 𝓘(ℝ,Y) ∞ H :=
    contMDiff_finsetSum' (t:=Finset.univ) (f:=V) (fun q _ => sv q)
  have atlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have sum := registered_fine_slot_velocity_sum W slot (actual.phase o) (actual.wavelength o)
    ob atlas U V su sv (N:=k) (v:=v) (count:=1) one_pos np active
    (fun q => ⟨price,(mul_one price).le,rows q k order⟩)
  have paid : overlap*(price/1) ≤ B*price := by
    rw [div_one]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) np
  exact registered_fine_primary_scaled_jet W slot (actual.phase o) (actual.wavelength o)
    ob F H sf sh a F₁ H₁ sf₁ re im (N:=k) (v:=v) (Z:=ob.target) ob.open_target Subset.rfl
    (sum.1.increase paid) (sum.2.increase paid)

#print axioms registered_fine_fiber_row_at

theorem registered_fine_fiber_row
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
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
    (live : Cut → Prop) (slot : Fin W.weight.count) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (J : ℕ) (err v : Pos) (count price : ℝ) (np : 0 ≤ price) :
    let D := {q : Cut // live q}
    let ob := site.chart o
    let actual := site.withMaterialPhases phase wave
    ∀ (guard : D → Set X) (U V : D → M → Y),
    ∀ (each : ∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count v c ξ (guard q) (U q) (V q) ∧
      ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val),
    (∀ q : D,
      let f := registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o)
        ob (U q) (V q) (each q).2.1.1
      ∀ k : ℕ, k+1 ≤ J →
        ForcingJet k v ob.target ob.target (fun z => (f z).1) price ∧
        ForcingJet k v ob.target ob.target (fun z => (f z).2) price) →
    let F := ∑ q : D, U q
    let H := ∑ q : D, V q
    ∀ (a : ℝ) (F₁ H₁ : M → Y) (sf₁ : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁),
    F₁ = a • F → H₁ = a • H →
    let g := registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o) ob F₁ H₁ sf₁
    let bill := |a|*(registeredClosedMultiplicity n (Fintype.card L)*price)
    tsupport F₁ ∪ tsupport H₁ ⊆ ob.symm '' CenteredGaussianMenu.sourceInterior site o ∧
    (∀ x ∈ tsupport F₁ ∪ tsupport H₁, ∃ q : D,
      x ∈ tsupport (U q) ∪ tsupport (V q) ∧
      (tsupport (G.partition q.val)).Nonempty ∧
      site.chart (G.origin q.val) x ∈ closedBall
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)) ∧
    ∀ k : ℕ, k+1 ≤ J →
      ForcingJet k v ob.target ob.target (fun z => (g z).1) bill ∧
      ForcingJet k v ob.target ob.target (fun z => (g z).2) bill :=
  registered_fine_fiber_row_at (site:=site) (phase:=phase) (wave:=wave)
    G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct live
    slot o c ξ J J err v count price np

#print axioms registered_fine_fiber_row

end RegisteredFineFiberRow

section RegisteredFineSharpSlot
open Metric Filter Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000

/-- Deploy the common price at an original slot. Only the original
phase is tested, and only on a neighborhood of the physical support. -/
theorem RegisteredFineSharpClock.slot
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (ob : OpenPartialHomeomorph M X)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (c : X) (ξ : StrongDual ℝ X) (v : Pos) (J : ℕ)
    (guard H : Set X) {price : ℝ} :
    let d₀ := registeredPrimaryWidth v
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let original := WeightCarrierTable.integer W.weight W.label φ wave
    IsOpen H → guard ⊆ H → EqOn (original.phase i) carrier H →
    tsupport U ∪ tsupport V ⊆ ob.symm '' guard →
    RegisteredFineSharpClock ob J d₀ carrier U V guard price →
    let F := registeredFineSlotVelocity W i φ wave ob U V su
    ∀ k : ℕ, k+1 ≤ J →
      ForcingJet k v ob.target ob.target (fun x => (F x).1) price ∧
      ForcingJet k v ob.target ob.target (fun x => (F x).2) price := by
  intro d₀ carrier original opH withinH same supp paid F k hk
  obtain ⟨O,opO,withinO,target,_,read⟩ := paid
  let B := O ∩ H
  have opB : IsOpen B := opO.inter opH
  have held : guard ⊆ B := subset_inter withinO withinH
  let R := registeredFineSwap W i U V su
  let tab := WeightCarrierTable.integer R.weight R.label φ wave
  obtain ⟨_,_,_,_,phaseEq,real,imag,_⟩ := registered_fine_swap_same W i U V su φ wave
  change R.weight.realField i = U at real
  change R.weight.imagField i = V at imag
  have inside : tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i) ⊆
      ob.symm '' B := by
    rw [real,imag]
    exact supp.trans (image_mono held)
  have phase : EqOn (tab.phase i) carrier B :=
    fun x hx => (congrFun (phaseEq i) x).trans (same hx.2)
  exact registered_fine_swap_outer (N:=k) (v:=v) (price:=price) tab i ob opB
    (inter_subset_left.trans target) inside (read tab i real imag opB inter_subset_left phase k hk)

#print axioms RegisteredFineSharpClock.slot

end RegisteredFineSharpSlot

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


section RegisteredFinePrimaryGain
open Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical MeasureTheory
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The existing Neumann solve supplies the same upper bound on every
sheet before angular nodes are read. -/
theorem registered_fine_primary_gain_solved {I : Type*} {gain : I → ℝ} {η : ℝ}
    (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η)) :
    ∀ i, gain i ≤ 2 := by
  have limit : η/(1-η) ≤ 1 := (div_le_one (by linarith : 0 < 1-η)).mpr (by linarith)
  intro i
  have bound := ((le_abs_self _).trans (close i)).trans limit
  linarith only [bound]

#print axioms registered_fine_primary_gain_solved

/-- Retain the square root of the spatial Jacobian in addition to
the uniform mass and intensity bound used by the original table. -/
theorem registered_fine_primary_gain
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    {Host : L → Type*} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner p)) site (owner p)
      tensor metric (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius p)
    (part : ReachedGaussianPartition rooms) (order p J : ℕ) (scalar : ℝ)
    (step v w : Pos) (within : (v:ℝ) ≤ w)
    {β : ℝ} (bp : 0 ≤ β) (spacing : (step:ℝ) = (v:ℝ)*site.amplitude^β)
    (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      OriginalAngularAtoms (part.gaussian rooms order i).law₀)
    (gain : part.registeredSheetIndex rooms step → ℝ) (upper : ∀ i, gain i ≤ 2)
    (fees : ℕ → ℝ × ℝ) (μcap sheetCap : ℝ≥0)
    (lawBound : ∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ μcap)
    (sheetMass : ∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ sheetCap)
    (source : ∀ (i : ↥part.labels) a j, j ≤ p →
      WeightedJetBound (J-j) w (part.equation rooms i).domain
        (fun z => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead
          rooms part order j scalar i a z) (fees j).2) :
    let mass : ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),
      Real.sqrt_nonneg _⟩
    let price := ((mass*material:ℝ≥0):ℝ)
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let center := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order p scalar i (index i l).1 v (center i l))
    let jac := ((step:ℝ)/(v:ℝ))^n
    let magnitude := fun i l j =>
      Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
    let spatial := site.amplitude^((n:ℝ)*β/2)
    Real.sqrt jac = spatial ∧
    (∀ i l j, 0 ≤ magnitude i l j ∧ magnitude i l j ≤ spatial*price ∧ magnitude i l j ≤ price) ∧
    ∀ prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms prim (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let layout := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        Fin 1 × Fin (atoms a.1 a.2).count
      let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
      ∀ slot : Fin W.weight.count,
        let m := magnitude (enum slot).1.1 (enum slot).1.2 (enum slot).2.2
        0 ≤ m ∧ m ≤ spatial*price ∧ m ≤ price := by
  intro mass material price index center strength jac magnitude spatial
  have ratio : (step:ℝ)/(v:ℝ) = site.amplitude^β := by
    rw [div_eq_iff v.property.ne',mul_comm]
    exact spacing
  have exactSpace : Real.sqrt jac = spatial := by
    dsimp only [jac,spatial]
    rw [ratio,← Real.rpow_mul_natCast site.positive.le,Real.sqrt_eq_rpow,
      ← Real.rpow_mul site.positive.le]
    congr 1
    ring
  have sp : 0 ≤ spatial := Real.rpow_nonneg site.positive.le _
  have one : spatial ≤ 1 :=
    Real.rpow_le_one site.positive.le site.small
      (div_nonneg (mul_nonneg (Nat.cast_nonneg n) bp) (by norm_num))
  have priceNN : 0 ≤ price := (mass*material).property
  have read (i l j) :
      0 ≤ magnitude i l j ∧ magnitude i l j ≤ spatial*price ∧ magnitude i l j ≤ price := by
    have hc : center i l ∈ (part.equation rooms i).domain := by
      apply ((part.buffer i.val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (index i l).2.property
    have amount : (atoms i l).weight j * strength i l ≤
        (Real.sqrt μcap * Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees))^2 :=
      part.charged_grid_atomic_intensity_le rooms order p J scalar i (index i l).1 v w within
        (center i l) hc fees (source i (index i l).1) μcap sheetCap (lawBound i)
        (sheetMass i (index i l).1) (atoms i l) j
    have bought := (Real.sqrt_le_sqrt amount).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have root : Real.sqrt (gain ⟨i,l⟩) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,(upper ⟨i,l⟩).trans (by norm_num)⟩
    have cap : Real.sqrt (gain ⟨i,l⟩)*Real.sqrt ((atoms i l).weight j * strength i l) ≤ price := by
      simpa only [price,mass,material,NNReal.coe_mul,mul_assoc] using
        mul_le_mul root bought (Real.sqrt_nonneg _) (by norm_num)
    have cost : magnitude i l j ≤ spatial*price := by
      dsimp only [magnitude]
      rw [exactSpace,mul_left_comm (Real.sqrt (gain ⟨i,l⟩)) spatial]
      exact mul_le_mul_of_nonneg_left cap sp
    exact ⟨by dsimp only [magnitude]; positivity,cost,
      cost.trans (mul_le_of_le_one_left priceNN one)⟩
  refine ⟨exactSpace,read,?_⟩
  intro prim W layout enum slot m
  exact read (enum slot).1.1 (enum slot).1.2 (enum slot).2.2

#print axioms registered_fine_primary_gain

/-- A single small-amplitude cutoff covers all slots simultaneously.
Taking the requested exponent to be zero gives a unit bound for any
fixed additional factor. -/
theorem registered_fine_primary_gain_cut {β a : ℝ} (room : a < (n:ℝ)*β/2)
    (price : ℝ≥0) (factor : ℝ) :
    ∃ cap : Pos, ∀ t : ℝ, 0 < t → t ≤ (cap:ℝ) →
      ∀ m : ℝ, m ≤ t^((n:ℝ)*β/2)*(price:ℝ) → m*|factor| ≤ t^a := by
  let gap := (n:ℝ)*β/2-a
  let K := (price:ℝ)*|factor|
  have gp : 0 < gap := sub_pos.mpr room
  have nn : 0 ≤ K := mul_nonneg price.property (abs_nonneg _)
  have gate := fixedSourceThreshold_spec nn gp one_pos
  refine ⟨⟨_,gate.1⟩,?_⟩
  intro t tp entered m cost
  have small : t^gap*K ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      gate.2.2 t 1 tp entered one_pos le_rfl 1 le_rfl K nn le_rfl
  calc
    _ ≤ t^((n:ℝ)*β/2)*(price:ℝ)*|factor| := mul_le_mul_of_nonneg_right cost (abs_nonneg _)
    _ = t^a*(t^gap*K) := by
      rw [mul_assoc,← mul_assoc (t^a),← Real.rpow_add tp,
        show a+gap = (n:ℝ)*β/2 by dsimp only [gap]; ring]
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg tp.le _) small

#print axioms registered_fine_primary_gain_cut

end RegisteredFinePrimaryGain

section RegisteredFineContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredFineAngularFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineAngularFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Take the union of the cells of all occurrences of the same physical
angle at one lattice site. Each cell is solved once. Its representative
may have any angular index, since the contact is shared by the room. -/
theorem OriginalTerminalTemplates.registered_fine_angular_cells [DecidableEq L]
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
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let live := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (q : Cut) =>
      ∃ j : Fin slots, (atoms i l).point j = θ ∧
        ∃ p : Used, p.val.1 = q ∧ p.val.2 = number ⟨i,index i l,j⟩
    let receipt := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (F H : M → Y) =>
      let D := {q : Cut // live i l θ q}
      let loc := index i l
      let a := loc.1
      let c := physicalLatticeSite (step:ℝ) loc.2.val
      let P := (rooms i.val).packet
      let field := P.original a
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
      let o := owner i.val
      let ob := site.chart o
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      ∃ (guard : D → Set X) (U V : D → M → Y),
        F = ∑ q, U q ∧ H = ∑ q, V q ∧
        ∀ q : D,
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
          let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
          (tsupport (G.partition q.val)).Nonempty ∧
          RegisteredFineContribution site o b
            (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
            J err count v c ξ (guard q) (U q) (V q) ∧
          (rooms i.val).RegisteredFineVisits a θ c v L₀ source (guard q) (U q) (V q) ∧
          guard q ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
          RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier (U q) (V q) (guard q) (positionPrice*h₀^(-par.η))
    ∀ i l j, ∃ F H : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ H ∧
      receipt i l ((atoms i l).point j) F H := by
  classical
  intro Node Key center zone ratio draw tested fresh other later h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    Used live receipt
  have vEq : (v:ℝ) = Real.sqrt site.δ := by
    change Real.sqrt (h₀^(blockExponent stage+2*par.β)) = Real.sqrt (h₀^site.exponent)
    rw [width]
  intro i l j
  let Q := atoms i l
  let θ := Q.point j
  let D := {q : Cut // live i l θ q}
  let loc := index i l
  let a := loc.1
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  let P := (rooms i.val).packet
  let field := P.original a
  let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
  let o := owner i.val
  let ob := site.chart o
  let d₀ := registeredPrimaryWidth v
  let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
    (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
  have buy (q : D) :
      ∃ (T : Set X) (F H : M → Y),
        let b := G.origin q.val
        let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
        let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
        (tsupport (G.partition q.val)).Nonempty ∧
        RegisteredFineContribution site o b
          (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
          J err count v c ξ T F H ∧
        (rooms i.val).RegisteredFineVisits a θ c v L₀ source T F H ∧
        T ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
        RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier F H T (positionPrice*h₀^(-par.η)) := by
    obtain ⟨k,_,p,atQ,atSlot⟩ := q.property
    let node : Node := ⟨i,loc,k⟩
    have occurs : ∃ a, mixedGridCell G.labels a = q.val ∧
        (mixedGridLabel G.labels a = Finsupp.single (Sum.inl (number node).val) (2:ℤ) ∨
         mixedGridLabel G.labels a = -Finsupp.single (Sum.inl (number node).val) (2:ℤ)) := by
      obtain ⟨t,eq,letter⟩ := p.property
      exact ⟨t,eq.trans atQ,by rw [atSlot] at letter; exact letter⟩
    obtain ⟨anchor,hp,_,_,_,allNodes⟩ := registered_fine_group_anchor
      (site:=site) (phase:=phase) (wave:=wave) (owner:=owner) (tensor:=j₀) (met:=met)
      (Host:=fun u => momentCore u) (law:=fun u => nativeRadialLaws (ordinaryLaw u))
      (bodies:=fun u => nativeRadialBodies (ordinaryBody u)) (radius:=radius) (h:=qFrame)
      rooms part G cover layout (fun _ => rfl) origins mesh idx body masks step slots
      number read q.val (number node) occurs
    let key : Key := ⟨0,i,loc,j⟩
    have sameRoom : key.2.1 = (number.symm (number node)).1 :=
      congrArg (fun p : Node => p.1) (number.symm_apply_apply node).symm
    obtain ⟨ψ,_,_,offer⟩ := bought origins (G.origin q.val) (idx q.val)
    let guard := ob.target.indicator (ψ ∘ (ob.symm : X → M))
    obtain ⟨_,χ,below,_,identity,_,nested,_,guardInside,placed,
        _,A,B,u,w,_,zero,_,_,_,_,_,U,V,_,_,_,_,reps,lastU,lastV,smoothU,smoothV,
        stress,leading,cell,_,home,slow,sharp,motion⟩ :=
      offer (fun _ => step) arity selected packets haloNN tested key anchor (allNodes key sameRoom)
    let F := ∑ k ∈ Finset.range (L₀+1), U k
    let H := ∑ k ∈ Finset.range (L₀+1), V k
    have ku : tsupport F ⊆ ob.symm '' tsupport guard :=
      lastU.trans (image_mono (below L₀))
    have kv : tsupport H ⊆ ob.symm '' tsupport guard :=
      lastV.trans (image_mono (below L₀))
    have observed := registered_fine_observation_at_width geometry site (owner i.val)
      same windows F H smoothU smoothV (guard:=tsupport guard) guardInside ku kv v vEq err
      (J:=J) (C₀:=C₀) (β:=par.β) (η:=par.η) stress motion
    refine ⟨tsupport guard,F,H,⟨anchor,hp⟩,?_,?_,home,sharp⟩
    · exact ⟨smoothU,smoothV,ku,kv,guardInside,placed,cell,slow,observed⟩
    · exact ⟨χ,A,B,u,w,U,V,rfl,rfl,zero,leading,below,identity,nested,reps⟩
  choose T U V bundle using buy
  have su (q : D) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U q) := (bundle q).2.1.1
  have sv (q : D) : ContMDiff IM 𝓘(ℝ,Y) ∞ (V q) := (bundle q).2.1.2.1
  exact ⟨∑ q, U q,∑ q, V q,
    contMDiff_finsetSum' (t:=Finset.univ) (f:=U) (fun q _ => su q),
    contMDiff_finsetSum' (t:=Finset.univ) (f:=V) (fun q _ => sv q),
    T,U,V,rfl,rfl,bundle⟩

#print axioms OriginalTerminalTemplates.registered_fine_angular_cells

end RegisteredFineContributions
end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
