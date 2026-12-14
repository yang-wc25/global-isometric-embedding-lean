import CriticalEmbedding.Feedback.RadialPaymentInputs

/-! Price the fourth mixed modes at the observation where they are active.
An old room through the point and a patch for the secondary cover give one
open set for both appended fields, even at a zero of the folded source. -/

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal

set_option backward.isDefEq.respectTransparency false

variable {κ L M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype L] [DecidableEq L] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  {site : MixedPhysicalSite κ L n M} {phase : κ → M → ℝ} {wave : κ → ℝ}
  {U V Z W C : MixedPhysicalWeight κ n M}

private theorem radial_room_word {A : MixedPhysicalWeight κ n M} {k : ℕ}
    (order : A.hasLetterOrder k) {p : Finset κ} {B : Set M}
    (letters : A.occupiedLetters B ⊆ p) {x : M} (hit : x ∈ B)
    (i : Fin A.weight.count)
    (used : x ∈ tsupport (A.weight.realField i) ∪ tsupport (A.weight.imagField i)) :
    A.label i ∈ integerPrimaryWords p k := by
  classical
  obtain ⟨_,word⟩ := order i
  apply integerPrimaryWords_of_label_support word
  intro l hl
  exact letters (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hit,used⟩,hl⟩)

/-- The old bound concerns the support of a *small* partition, even when
the new partition is the entire atlas. Choose one nonzero old row at the
point. An open part of this row suffices for every mixed word whose
closed forcing body contains the point. -/
theorem radial_observed_palette
    (old : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (grid : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave grid old)
    (source : ∀ c, grid.palette c =
      occupiedFeedbackPalette U V Z 2 (tsupport (grid.partition c)))
    (second : V.hasLetterOrder 2) (third : Z.hasLetterOrder 3)
    (live : MixedPhysicalSite κ L n M) (same : site.amplitude = live.amplitude)
    (fresh : MixedPrimaryCover live W) (uses : live.uses C (live.forcing U W U 1))
    (b : L) (z : CriticalEmbedding.E n) (hz : z ∈ live.obs b) :
    ∃ p : Finset κ, (p.card:ℝ) ≤ ((old.countRate:ℝ)+fresh.countRate)*
      live.amplitude^(-max (old.loss:ℝ) (fresh.loss:ℝ)) ∧
    ∃ O : Set (CriticalEmbedding.E n), IsOpen O ∧ z ∈ O ∧
      (∀ y ∈ O, ∀ v, IntegerVelocityWordsAt (U.carriers (live.phase b) (live.wavelength b))
        p 1 (live.chart b) y v) ∧
      (∀ y ∈ O, ∀ v, IntegerVelocityWordsAt
        ((V.appendModes W).carriers (live.phase b) (live.wavelength b)) p 2 (live.chart b) y v) ∧
      (∀ y ∈ O, ∀ v, IntegerVelocityWordsAt
        ((Z.appendModes C).carriers (live.phase b) (live.wavelength b)) p 3 (live.chart b) y v) := by
  classical
  let ob := live.chart b
  let x := ob.symm z
  have ht : z ∈ ob.target := nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) _ _ hz
  obtain ⟨s,hs,paid⟩ := rooms x
  rw [same] at hs
  obtain ⟨c,hc⟩ := grid.partition.exists_pos_of_mem (mem_univ x)
  let B := tsupport (grid.partition c)
  have sub : occupiedFeedbackPalette U V Z 2 B ⊆ s := by
    rw [show occupiedFeedbackPalette U V Z 2 B = grid.palette c from (source c).symm]
    exact paid c (subset_tsupport (grid.partition c) hc.ne')
  let t := integerObservedPrimaries live.chart fresh.source fresh.body fresh.primary b z
  have count : (t.card:ℝ) ≤ (fresh.countRate:ℝ)*live.amplitude^(-(fresh.loss:ℝ)) := by
    apply le_trans _ (fresh.count b z hz)
    exact_mod_cast integerObservedPrimaries_card live.chart fresh.source fresh.body fresh.primary b z
  let p := s ∪ t
  obtain ⟨N,opN,target,hit,lift⟩ := exists_local_primary_palette live W fresh b z ht
  let row := Function.support (grid.partition c : M → ℝ)
  have opened : IsOpen row := isOpen_ne_fun (grid.partition c).contMDiff.continuous continuous_const
  let O := N ∩ (ob.target ∩ (ob.symm : CriticalEmbedding.E n → M) ⁻¹' row)
  have op : IsOpen O := opN.inter (ob.isOpen_inter_preimage_symm opened)
  have here : z ∈ O := ⟨hit,ht,hc.ne'⟩
  have back (y : CriticalEmbedding.E n) (hy : y ∈ O) : ob.symm y ∈ B :=
    subset_tsupport (grid.partition c) hy.2.2
  have active : occupiedFeedbackPalette U V Z 2 B ⊆ p := fun _ hl =>
    Finset.mem_union.mpr (Or.inl (sub hl))
  change U.occupiedLetters B ∪ (if 1 ≤ (2:ℕ) then V.occupiedLetters B else ∅) ∪
    (if 2 ≤ (2:ℕ) then Z.occupiedLetters B else ∅) ⊆ p at active
  rw [if_pos (by decide : 1 ≤ (2:ℕ)),if_pos le_rfl] at active
  have hu : U.occupiedLetters B ⊆ p := fun _ h =>
    active (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  have hv : V.occupiedLetters B ⊆ p := fun _ h =>
    active (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hZ : Z.occupiedLetters B ⊆ p := fun _ h => active (Finset.mem_union.mpr (Or.inr h))
  have hw : fourierCellPrimaryPalette live W fresh b N ⊆ p := by
    intro l hl
    obtain ⟨i,eq,body⟩ := lift l hl
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,body⟩,eq⟩))
  have one (y : CriticalEmbedding.E n) (hy : y ∈ O) (v : CriticalEmbedding.E n) :=
    U.velocity_of_occupiedLetters old.hasLetterOrder live b y v B (back y hy) hu
  have two (y : CriticalEmbedding.E n) (hy : y ∈ O) (i : Fin W.weight.count)
      (used : ob.symm y ∈ tsupport (W.weight.realField i) ∪ tsupport (W.weight.imagField i)) :
      W.label i ∈ integerPrimaryWords p 2 := by
    have h := palette_letter_at live W fresh b N p hw y hy.1 i used
    simpa only [add_zero] using integerPrimaryWords_add h (integerPrimaryWords_zero_mem p 1)
  have cross := grid_returned_label live C U W U 1 p b O
    (uses b O op (inter_subset_left.trans target)) one
    (fun _ y hy => grid_velocities live W p 2 b y (two y hy))
    (fun bad => False.elim ((by decide : ¬ 2 ≤ (1:Fin 3).val) bad))
  refine ⟨p,marked_union_count s t live.positive live.small old.countRate.2 fresh.countRate.2
    hs count,O,op,here,one,?_,?_⟩
  · intro y hy
    exact grid_velocities live (V.appendModes W) p 2 b y
      (appended_label_at V W (ob.symm y) (fun l => l ∈ integerPrimaryWords p 2)
        (radial_room_word second hv (back y hy)) (two y hy))
  · intro y hy
    exact grid_velocities live (Z.appendModes C) p 3 b y
      (appended_label_at Z C (ob.symm y) (fun l => l ∈ integerPrimaryWords p 3)
        (radial_room_word third hZ (back y hy)) (cross y hy))

#print axioms radial_observed_palette

section MixedCharges
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {S F : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (old : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
  (grid : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
  (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave grid old)
  (source : ∀ c, grid.palette c =
    occupiedFeedbackPalette U V Z 2 (tsupport (grid.partition c)))
  (second : V.hasLetterOrder 2) (third : Z.hasLetterOrder 3)

include rooms source second third in
/-- Sum the actual seed of each active nonzero source at most once per
chart and label. There is no bound on the number of labels present
somewhere in a chart. The fourth power counts both appended fields. -/
theorem radial_observed_seed_sum
    (live : MixedPhysicalSite κ L n M) (same : site.amplitude = live.amplitude)
    (fresh : MixedPrimaryCover live W) (uses : live.uses C (live.forcing U W U 1))
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {N : ℕ} (word : Fin N → MixedIntegerWord κ L S F n q)
    (cell : Fin N → L) (mask : Fin N → CriticalEmbedding.E n → ℝ)
    (unique : Injective (fun a => (cell a,(word a).label)))
    (inside : ∀ a, (word a).domain ⊆ (live.chart (word a).source).target)
    (body : ∀ a, (word a).body ⊆ (live.chart (word a).source).target)
    (read : ∀ a b, (word a).reads j (live.chart (word a).source) (live.chart b)
      (mask a) (live.forcing U (V.appendModes W) (Z.appendModes C) 2 b))
    (c : MixedStageRates)
    (cuts : (Fintype.card L:ℝ) ≤ (c.cut:ℝ)*live.amplitude^(-c.cutLoss))
    (seed : ∀ a, (word a).seed ≤ (c.seed:ℝ)*live.amplitude^(-c.seedLoss)*
      live.δ^(-3*((2:ℕ):ℝ)/2))
    (b : L) (z : CriticalEmbedding.E n) (hz : z ∈ live.obs b) :
    let active := activeIntegerPacketModes live.chart (fun a => (word a).source)
      (fun a => (word a).body) b z
    (∑ a ∈ active, (word a).seed) ≤
      ((c.cut:ℝ)*(1+2*((old.countRate:ℝ)+fresh.countRate))^4*c.seed)*
      live.amplitude^(-(c.cutLoss+((4:ℕ):ℝ)*max (old.loss:ℝ) (fresh.loss:ℝ)+c.seedLoss))*
      live.δ^(-3*((2:ℕ):ℝ)/2) := by
  classical
  intro active
  obtain ⟨p,count,O,op,here,one,two,three⟩ :=
    radial_observed_palette old grid rooms source second third live same fresh uses b z hz
  have ht : z ∈ (live.chart b).target :=
    nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) _ _ hz
  have pieces : ((Finset.univ : Finset L).card:ℝ) ≤ (c.cut:ℝ)*live.amplitude^(-c.cutLoss) := by
    simpa only [Finset.card_univ] using cuts
  refine mixedWord_active_source_price active Finset.univ cell (fun a => (word a).label)
    p 4 2 (fun a => (word a).seed) live.positive live.small
    (Real.rpow_pos_of_pos live.positive _) (add_nonneg old.countRate.2 fresh.countRate.2)
    c.seed.2 c.cut.2 (le_max_of_le_left old.loss.2) count pieces
    (fun _ _ => Finset.mem_univ _) ?_ unique.injOn (fun a _ => seed a)
  intro a ha
  exact (word a).body_character j (live.chart (word a).source) (live.chart b) (inside a)
    (body a) (U.carriers (live.phase b) (live.wavelength b))
    ((V.appendModes W).carriers (live.phase b) (live.wavelength b))
    ((Z.appendModes C).carriers (live.phase b) (live.wavelength b))
    2 p op here ht (Finset.mem_filter.mp ha).2 one (fun _ => two) (fun _ => three)
    (mask a) (fun y hy hit _ => read a b y hy hit)

#print axioms radial_observed_seed_sum

variable {J : Type*} [Fintype J] [DecidableEq J]

include rooms source second third in
/-- Pay exactly the nonsingleton part of the installed spectrum. The
only room price used is the previously bought one for the old fields.
The new cover is used solely at the current observation. -/
theorem radialFourthGrid_mixed_bill_at_point
    (base : MixedPhysicalSite κ L n M) (same : site.amplitude = base.amplitude)
    (fresh : MixedPrimaryCover (base.withMaterialPhases phase wave) W)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F)
    (shape : L → (κ →₀ ℤ) → MixedIntegerWord κ L S F n q)
    (inverse : MixedInverseRates) (m depth : ℕ) (c : MixedStageRates) :
    let live := base.withMaterialPhases phase wave
    live.uses C (live.forcing U W U 1) →
    ∀ G : RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 L,
    let cell := mixedGridCell G.labels
    let many := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    let raw := mixedGridWord live G.labels G.origin shape
    let mask := fun a : Fin G.count => fun y : CriticalEmbedding.E n =>
      G.partition (cell a) ((live.chart (raw a).source).symm y)
    let words := fun a => (raw a).withFoldedSource j live U (V.appendModes W) (Z.appendModes C) 2
      (mask a)
    let fees := mixedUnitFees (κ:=κ) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth
    let data := mixedComponentData words j live.chart depth m live.slope live.amplitude
      fees.1 fees.2 (live.transition m) live.δ (fun _ _ => 0) (fun _ _ _ => 0)
    (Fintype.card L:ℝ) ≤ (c.cut:ℝ)*live.amplitude^(-c.cutLoss) →
    (∀ a, many a → inverse.words j dual basis (words a) (live.chart (words a).source)
      live.G live.slope live.amplitude (m+3+depth)) →
    (∀ a, many a → let w := live.amplitude^(words a).exponent
      live.δ ≤ w ∧ w ≤ 1 ∧ 0 < (words a).determinant ∧
      live.δ^(1/2:ℝ) ≤ c.determinant*(words a).determinant ∧
      w/(Real.sqrt w*(words a).determinant) ≤ c.determinant*live.amplitude^c.gap) →
    (∀ a, many a → (words a).seed ≤
      (c.seed:ℝ)*live.amplitude^(-c.seedLoss)*live.δ^(-3*((2:ℕ):ℝ)/2)) →
    3 ≤ c.gap*((depth+1:ℕ):ℝ) →
    fees.1*((c.determinant:ℝ)*live.amplitude^c.gap) ≤ 1 →
    mixedReturnFitsFour (q:=q) j dual basis live inverse c m depth 2
      ((old.countRate:ℝ)+fresh.countRate) (max (old.loss:ℝ) (fresh.loss:ℝ)) →
    quarticModeBill live 3 m data many := by
  classical
  intro live uses G cell many raw mask words fees data cuts geom band seed long small fit
  let kept := Finset.univ.filter many
  let e := (Fintype.equivFin ↥kept).symm
  let pick := fun t => (e t).val
  let family := fun t => words (pick t)
  have inj : Injective pick := fun _ _ h => e.injective (Subtype.ext h)
  have valid (t) : many (pick t) := (Finset.mem_filter.mp (e t).property).2
  have reindex (f : Fin G.count → ℝ) : (∑ a ∈ kept, f a) = ∑ t, f (pick t) := by
    rw [← Finset.sum_attach kept f]
    exact (e.sum_comp (fun t : ↥kept => f t.val)).symm
  have unique : Injective (fun t => (cell (pick t),(family t).label)) :=
    (mixedGridCell_label_injective G.labels).comp inj
  have body (t) : (family t).body ⊆ (live.chart (family t).source).target := by
    have geo := geom _ (valid t)
    have outer : (family t).body ⊆ (family t).outerBody :=
      mixedWordBody_subset (family t).forcing geo.compact.isClosed geo.input.2.2.1
    exact outer.trans (geo.sampledBody.trans (geo.sample.trans geo.inChart))
  have read (t) (b : L) : (family t).reads j (live.chart (family t).source) (live.chart b)
      (mask (pick t)) (live.forcing U (V.appendModes W) (Z.appendModes C) 2 b) :=
    (raw (pick t)).withFoldedSource_reads j base phase wave U (V.appendModes W) (Z.appendModes C)
      2 (mask (pick t)) (geom _ (valid t)).inChart b
  have unit := mixedUnitFees_spec (κ:=κ) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans unit.1
  have kk : 0 ≤ fees.2 := unit.2.1
  have hT : 0 ≤ live.transition m :=
    zero_le_one.trans (live.atlas.integerPacketTransitionCost_spec live.window live.closed live.inside m).1
  have hv : 0 < live.δ := Real.rpow_pos_of_pos live.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (live.transition m) c.determinant fees.2 m depth := by
    dsimp only [mixedMovementPrice,packetTransitionPrice]
    positivity
  have nonnegE : 0 ≤ mixedLastPrice (live.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp only [mixedLastPrice,packetTransportPrice]
    positivity
  let B := (c.cut:ℝ)*(1+2*((old.countRate:ℝ)+fresh.countRate))^4*c.seed
  obtain ⟨tight,_,_,discount⟩ := fit
  have discounted (x y : ℝ) (hx : 0 ≤ x) (hf : (x+y)*live.amplitude^(3/160:ℝ) ≤ 1) :
      y*live.amplitude^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx) (Real.rpow_nonneg live.positive.le _)).trans hf
  intro o z hz
  have total := radial_observed_seed_sum old grid rooms source second third live same fresh uses
    j family (fun t => cell (pick t)) (fun t => mask (pick t)) unique
    (fun t => (geom _ (valid t)).inChart) body read c cuts (fun t => seed _ (valid t)) o z hz
  have bound := mixedComponentData_charges family j live.chart depth m live.positive live.slope_le hv
    unit.1 kk c.determinant.2 hT small (fun t => (geom _ (valid t)).seed_pos.le)
    (fun t => band _ (valid t)) (fun _ _ => 0) (fun _ _ _ => 0) o z
  have pay (k : ℕ) (hk : k ≤ m) := registered_mode_sums (r:=2) (L:=depth)
    live.positive live.small live.exponent_nonneg live.exponent_small (by decide)
    (show 0 ≤ B by dsimp only [B]; positivity) nonnegM nonnegE tight long
    (discounted _ _ c.meanMovement.property discount.1)
    (discounted _ _ c.meanError.property discount.2)
    total bound.1 (bound.2 k hk)
  constructor
  · rw [reindex (data.packetValue o z)]
    exact (pay 0 (Nat.zero_le m)).1.trans_eq (one_mul _)
  · intro k hk
    rw [reindex (data.packetError o z k)]
    exact (pay k hk).2.trans_eq (one_mul _)

#print axioms radialFourthGrid_mixed_bill_at_point

end MixedCharges

/-- A single chart contributes at most one copy of a given label. The
determinant allowance is increased by one before setting the entry cap,
so the price book also admits a zero nominal rate. -/
def radialPointTariff (charts r : ℕ) (seed det : ℝ≥0) (loss : ℝ) : MixedStageRates :=
  ⟨charts,seed,1+det,0,loss,physicalFeedbackGain r,0,0⟩

theorem radialPointTariff_positive (charts r : ℕ) (seed det : ℝ≥0) (loss : ℝ) :
    0 < ((radialPointTariff charts r seed det loss).determinant:ℝ) := by
  change 0 < ((1+det:ℝ≥0):ℝ)
  positivity

private theorem radial_square_schedule (K : ℝ) (nonneg : 0 ≤ K) {h : ℝ}
    (pos : 0 < h) (below : h ≤ fixedSourceThreshold K (1/40) 1) :
    ∀ coeff gain : ℝ, coeff ≤ K → 1/40 ≤ gain → coeff*h^gain ≤ 1 := by
  have gate := fixedSourceThreshold_spec nonneg (by norm_num : (0:ℝ) < 1/40) zero_lt_one
  have small : h ≤ 1 := below.trans gate.2.1.le
  have paid : h^(1/40:ℝ)*K ≤ 1 := by
    simpa only [one_mul,pow_one] using gate.2.2 h 1 pos below one_pos le_rfl 1 le_rfl K nonneg le_rfl
  intro coeff gain fits gap
  have pay := mul_le_mul fits (Real.rpow_le_rpow_of_exponent_ge pos small gap)
    (Real.rpow_nonneg pos.le _) nonneg
  exact pay.trans ((mul_comm K _).le.trans paid)

private theorem radial_point_square {K h : ℝ} (pos : 0 < h)
    (schedule : ∀ coeff gain : ℝ, coeff ≤ K → 1/40 ≤ gain → coeff*h^gain ≤ 1)
    {x : ℝ} (fits : x^2 ≤ K) : x*h^(3/160:ℝ) ≤ 1 := by
  have sq := schedule (x^2) (3/160+3/160) fits (by norm_num)
  rw [Real.rpow_add pos,← pow_two,← mul_pow] at sq
  nlinarith only [sq,sq_nonneg (x*h^(3/160:ℝ)-1)]

/-- The tariff, grade, determinant coefficient and primary count ceiling
are fixed before the amplitude. The actual count may be smaller, even
zero. Both the square schedule used by the cross solver and the cash
discounts used by the fourth solver follow from this same threshold. -/
theorem exists_radial_point_gate
    {S F J : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (r m degree : ℕ) (inverse : MixedInverseRates) (seed det rate : ℝ≥0) (loss : ℝ) :
    let depth := nativeGridFeedbackDepth n r
    let tariff := radialPointTariff (Fintype.card L) r seed det loss
    let fees := mixedUnitFees (κ:=κ) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth
    ∃ gate : {x : ℝ // 0 < x}, ∀ live : MixedPhysicalSite κ L n M,
      live.atlas = atlas → live.window = geometry.window → live.amplitude ≤ (gate:ℝ) →
      ∀ observed : ℝ≥0, observed ≤ rate →
      let price := mixedChainPrices (q:=q) j dual basis live inverse tariff m depth degree observed
      live.amplitude ≤ physicalFeedbackEntryCap r tariff.determinant fees.1 ∧
      fees.1*((tariff.determinant:ℝ)*live.amplitude^tariff.gap) ≤ 1 ∧
      (∃ cap : ℝ, (∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*live.amplitude^gain ≤ 1) ∧
        price.1^2 ≤ cap ∧ price.2^2 ≤ cap) ∧
      price.1*live.amplitude^(3/160:ℝ) ≤ 1 ∧ price.2*live.amplitude^(3/160:ℝ) ≤ 1 := by
  intro depth tariff fees
  let book := earlyMixedPrice (κ:=κ) (q:=q) j dual basis atlas geometry inverse tariff m depth degree rate
  let K := book.1^2 + book.2^2
  have nonneg : 0 ≤ K := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have allowed := physicalFeedbackEntryCap_spec (r:=r)
    (radialPointTariff_positive (Fintype.card L) r seed det loss)
    (mixedUnitFees_spec (κ:=κ) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth).1
  let gate := min (physicalFeedbackEntryCap r tariff.determinant fees.1)
    (fixedSourceThreshold K (1/40) 1)
  have positive : 0 < gate := lt_min allowed.1
    (fixedSourceThreshold_spec nonneg (by norm_num : (0:ℝ) < 1/40) zero_lt_one).1
  refine ⟨⟨gate,positive⟩,?_⟩
  intro live ha hw entered observed fits price
  have entry : live.amplitude ≤ physicalFeedbackEntryCap r tariff.determinant fees.1 :=
    entered.trans (min_le_left _ _)
  have schedule := radial_square_schedule K nonneg live.positive (entered.trans (min_le_right _ _))
  have monotone : price.1 ≤ book.1 ∧ price.2 ≤ book.2 := by
    have h := mixedChainPrices_mono_primaryCount (q:=q) j dual basis live inverse tariff
      m depth degree fits
    have early := mixedChainPrices_eq_early (q:=q) j dual basis atlas geometry live ha hw
      inverse tariff m depth degree (rate:ℝ)
    exact ⟨h.1.trans_eq (congrArg Prod.fst early),h.2.trans_eq (congrArg Prod.snd early)⟩
  have nn : 0 ≤ price.1 ∧ 0 ≤ price.2 := by
    unfold price
    rw [mixedChainPrices_eq_early (q:=q) j dual basis atlas geometry live ha hw]
    exact earlyMixedPrice_nonneg (κ:=κ) (q:=q) j dual basis atlas geometry inverse tariff
      m depth degree observed.2
  have left : price.1^2 ≤ K := (pow_le_pow_left₀ nn.1 monotone.1 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))
  have right : price.2^2 ≤ K := (pow_le_pow_left₀ nn.2 monotone.2 2).trans
    (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨entry,(allowed.2.2 _ live.positive entry).1,⟨K,schedule,left,right⟩,
    radial_point_square live.positive schedule left,radial_point_square live.positive schedule right⟩

/-- The returned fourth modes can have any of the three physical widths,
including an intermediate old fine width. Only the two endpoint bounds
on the exponent are used. -/
theorem radial_point_band (r : ℕ) {h p outWidth Δ detCost : ℝ} (pos : 0 < h) (small : h ≤ 1)
    (paid : 0 < detCost) (floor : h^(physicalFeedbackMargin r/4) ≤ detCost*Δ)
    (low : blockExponent r ≤ p) (high : p ≤ outWidth) :
    let δ := h^outWidth
    let w := h^p
    δ ≤ w ∧ w ≤ 1 ∧ 0 < Δ ∧ δ^(1/2:ℝ) ≤ detCost*Δ ∧
      w/(Real.sqrt w*Δ) ≤ detCost*h^(physicalFeedbackGain r) := by
  intro δ w
  have hd : 0 < Δ :=
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos pos _).trans_le floor) paid.le
  have margin : physicalFeedbackMargin r ≤ blockExponent r/2 := by
    unfold physicalFeedbackMargin
    linarith only [blockExponent_pos r]
  have gap : physicalFeedbackGain r ≤ p/2-physicalFeedbackMargin r/4 := by
    unfold physicalFeedbackGain
    linarith only [margin,low]
  refine ⟨Real.rpow_le_rpow_of_exponent_ge pos small high,
    Real.rpow_le_one pos.le small ((blockExponent_pos r).le.trans low),hd,?_,?_⟩
  · unfold δ
    rw [← Real.rpow_mul pos.le]
    have half : physicalFeedbackMargin r/4 ≤ outWidth*(1/2) := by
      linarith only [margin,physicalFeedbackMargin_pos r,low,high]
    exact (Real.rpow_le_rpow_of_exponent_ge pos small half).trans floor
  · have root : Real.sqrt w = h^(p/2) := by
      unfold w
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul pos.le]
      congr 1 <;> ring
    rw [root]
    exact integerReturn_slow_gain pos small hd floor gap

#print axioms radialPointTariff
#print axioms radialPointTariff_positive
#print axioms exists_radial_point_gate
#print axioms radial_point_band

end CriticalEmbedding.Convergence
end
