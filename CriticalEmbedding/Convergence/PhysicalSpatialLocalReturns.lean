import CriticalEmbedding.Convergence.PhysicalOccupiedNeighborhood
import CriticalEmbedding.Convergence.PhysicalSpatialReturnPurchase

/-!
# Local prices for the mixed return

The chart partition used for a return may be much coarser than the
partition on which the earlier modes were installed. An active word is
charged on the closed body of its *folded source*. At each observation we
can therefore use the letters of the three incoming fields at that point,
even when their supports extend beyond the original cells.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

section Supports

/-- Charge the extra register using its given closed cover. Coincident
letters are charged at most once, even if both quadratures are active. -/
theorem MixedPrimaryCover.occupied_letter_price
    {L : MixedPhysicalSite κ idx n M} {W : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L W) (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ L.obs b) :
    ((W.occupiedLetters {(L.chart b).symm z}).card : ℝ) ≤
      (cover.countRate : ℝ) * L.amplitude ^ (-(cover.loss : ℝ)) := by
  classical
  let x := (L.chart b).symm z
  have slots : W.occupiedModes {x} ⊆
      activeIntegerPacketModes L.chart cover.source cover.body b z := by
    intro a ha
    obtain ⟨_, y, hy, hit⟩ := Finset.mem_filter.mp ha
    have eq : y = x := hy
    subst y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (union_subset (cover.realBody a) (cover.imagBody a)) hit⟩
  have bound := W.occupiedLetters_bound cover.hasLetterOrder {x}
  rw [Nat.mul_one] at bound
  apply le_trans _ (cover.count b z hz)
  exact Nat.cast_le.mpr (bound.trans (Finset.card_le_card slots))

/-- Read the earlier grid's room estimate at the point of observation.
It suffices to take one partition cell carrying the point. -/
theorem RegisteredGridSpectrum.roomPaletteBound.at_point [Fintype Cut]
    {site : MixedPhysicalSite κ idx n M} {phase : κ → M → ℝ} {wave : κ → ℝ}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U}
    (paid : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (uses : ∀ c, G.palette c = occupiedFeedbackPalette U V Z i (tsupport (G.partition c)))
    (x : M) :
    ((occupiedFeedbackPalette U V Z i {x}).card : ℝ) ≤
      (cover.countRate : ℝ) * site.amplitude ^ (-(cover.loss : ℝ)) := by
  obtain ⟨P, size, bound⟩ := paid x
  obtain ⟨c, pos⟩ := G.partition.exists_pos_of_mem (mem_univ x)
  have hit : x ∈ tsupport (G.partition c) := subset_tsupport (G.partition c : M → ℝ) pos.ne'
  have inc : ({x} : Set M) ⊆ tsupport (G.partition c) := singleton_subset_iff.mpr hit
  have sub : occupiedFeedbackPalette U V Z i {x} ⊆ G.palette c := by
    rw [uses c]
    unfold occupiedFeedbackPalette
    refine Finset.union_subset_union (Finset.union_subset_union (U.occupiedLetters_mono inc) ?_) ?_
    · by_cases hi : 1 ≤ i.val
      · simpa only [if_pos hi] using V.occupiedLetters_mono inc
      · simpa only [if_neg hi] using (Finset.Subset.refl (∅ : Finset κ))
    · by_cases hi : 2 ≤ i.val
      · simpa only [if_pos hi] using Z.occupiedLetters_mono inc
      · simpa only [if_neg hi] using (Finset.Subset.refl (∅ : Finset κ))
  apply le_trans _ size
  exact Nat.cast_le.mpr (Finset.card_le_card (sub.trans (bound c hit)))

/-- A fresh primary cover and an already funded local alphabet cost
the sum of the two count coefficients at the larger of the two losses. -/
theorem mixed_return_union_price
    {L : MixedPhysicalSite κ idx n M} {W : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L W) (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ L.obs b)
    (old current : Finset κ) (rate loss : ℝ≥0)
    (prior : (old.card : ℝ) ≤ (rate : ℝ) * L.amplitude ^ (-(loss : ℝ)))
    (sub : current ⊆ old ∪ W.occupiedLetters {(L.chart b).symm z}) :
    (current.card : ℝ) ≤ ((rate : ℝ) + cover.countRate) *
      L.amplitude ^ (-max (loss : ℝ) (cover.loss : ℝ)) := by
  let fresh := W.occupiedLetters {(L.chart b).symm z}
  have size : current.card ≤ old.card + fresh.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have enlarge (v p t : ℝ) (hv : 0 ≤ v) (le : p ≤ t) :
      v * L.amplitude ^ (-p) ≤ v * L.amplitude ^ (-t) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge L.positive L.small (neg_le_neg le)) hv
  rw [add_mul]
  have left := prior.trans (enlarge _ _ _ rate.property (le_max_left _ (cover.loss : ℝ)))
  have right := (cover.occupied_letter_price b z hz).trans
    (enlarge _ _ _ cover.countRate.property (le_max_right (loss : ℝ) _))
  refine le_trans ?_ (add_le_add left right)
  exact_mod_cast size

/-- A returned field introduces no new letters at a point of its closed
support. The local source witness may be at a nearby point, so the three
lower fields must be read on a common open neighbourhood. -/
theorem MixedPhysicalWeight.occupied_letters_of_source
    (outField : MixedPhysicalWeight κ n M) (L : MixedPhysicalSite κ idx n M)
    (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3)
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (uses : L.uses outField (L.forcing U V Z i)) (x : M) :
    outField.occupiedLetters {x} ⊆ occupiedFeedbackPalette U V Z i {x} := by
  classical
  let P := occupiedFeedbackPalette U V Z i {x}
  obtain ⟨B, opened, center, first, second, third⟩ := exists_open_feedback_palette U V Z i x
  obtain ⟨b, pos⟩ := L.atlas.part.exists_pos_of_mem (mem_univ x)
  let d := L.chart b
  have hit : x ∈ d.source := L.atlas.subordinate b (subset_tsupport (L.atlas.part b) pos.ne')
  let O := d.target ∩ (d.symm : CriticalEmbedding.E n → M) ⁻¹' B
  have op : IsOpen O := d.isOpen_inter_preimage_symm opened
  have here : d x ∈ O := ⟨d.map_source hit, by
    change d.symm (d x) ∈ B
    rw [d.left_inv hit]
    exact center⟩
  intro l hl
  obtain ⟨a, ha, letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_, y, hy, active⟩ := Finset.mem_filter.mp ha
  have eq : y = x := hy
  subst y
  have word := grid_returned_label L outField U V Z i P b O (uses b O op inter_subset_left)
    (fun z hz u => U.velocity_of_occupiedLetters one L b z u B hz.2 first)
    (fun h z hz u => V.velocity_of_occupiedLetters (two h) L b z u B hz.2 (second h))
    (fun h z hz u => Z.velocity_of_occupiedLetters (three h) L b z u B hz.2 (third h))
    (d x) here a (by
      change d.symm (d x) ∈ _
      rw [d.left_inv hit]
      exact active)
  exact (integerPrimaryWords_support_mass word).1 letter

/-- The cross term uses the original primary and the added primary.
It costs no third palette. The two containment hypotheses concern only
the concatenation of the actual lists of modes. -/
theorem mixed_fourth_return_price
    {L : MixedPhysicalSite κ idx n M} {U V Z W C V' Z' : MixedPhysicalWeight κ n M}
    (first : MixedPrimaryCover L U) (extra : MixedPrimaryCover L W)
    (uses : L.uses C (L.forcing U W U 1))
    (second : ∀ x, V'.occupiedLetters {x} ⊆ V.occupiedLetters {x} ∪ W.occupiedLetters {x})
    (third : ∀ x, Z'.occupiedLetters {x} ⊆ Z.occupiedLetters {x} ∪ C.occupiedLetters {x})
    (prior : ∀ x, ((occupiedFeedbackPalette U V Z 2 {x}).card : ℝ) ≤
      (first.countRate : ℝ) * L.amplitude ^ (-(first.loss : ℝ)))
    (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ L.obs b) :
    ((occupiedFeedbackPalette U V' Z' 2 {(L.chart b).symm z}).card : ℝ) ≤
      ((first.countRate : ℝ) + extra.countRate) *
        L.amplitude ^ (-max (first.loss : ℝ) (extra.loss : ℝ)) := by
  let x := (L.chart b).symm z
  have two : W.hasLetterOrder 2 := by
    intro a
    obtain ⟨P, word⟩ := extra.hasLetterOrder a
    refine ⟨P, ?_⟩
    simpa only [add_zero] using integerPrimaryWords_add word (integerPrimaryWords_zero_mem P 1)
  have cross : C.occupiedLetters {x} ⊆ U.occupiedLetters {x} ∪ W.occupiedLetters {x} := by
    have sub := C.occupied_letters_of_source L U W U 1 first.hasLetterOrder
      (fun _ => two) (fun h => by omega) uses x
    change C.occupiedLetters {x} ⊆
      (U.occupiedLetters {x} ∪ W.occupiedLetters {x}) ∪ (∅ : Finset κ) at sub
    rw [Finset.union_empty] at sub
    exact sub
  refine mixed_return_union_price extra b z hz
    (occupiedFeedbackPalette U V Z 2 {x}) (occupiedFeedbackPalette U V' Z' 2 {x})
    first.countRate first.loss (prior x) ?_
  change (U.occupiedLetters {x} ∪ V'.occupiedLetters {x}) ∪ Z'.occupiedLetters {x} ⊆
    ((U.occupiedLetters {x} ∪ V.occupiedLetters {x}) ∪ Z.occupiedLetters {x}) ∪ W.occupiedLetters {x}
  intro l hl
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hl with firstTwo | last
  · rcases Finset.mem_union.mp firstTwo with u | vw
    · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl u))))
    · rcases Finset.mem_union.mp (second x vw) with v | w
      · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr v))))
      · exact Or.inr w
  · rcases Finset.mem_union.mp (third x last) with z | c
    · exact Or.inl (Finset.mem_union.mpr (Or.inr z))
    · rcases Finset.mem_union.mp (cross c) with u | w
      · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl u))))
      · exact Or.inr w

end Supports

section LocalWords

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {S F : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Even if the coefficient vanishes at the observed point, membership
in its closed body implies that its label belongs to the pointwise
palette. The two chart derivatives in the folded reading are unchanged. -/
theorem MixedIntegerWord.label_at_observation
    (W : MixedIntegerWord κ idx S F n q)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (L : MixedPhysicalSite κ idx n M) (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3)
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ (L.chart b).target)
    (mask : CriticalEmbedding.E n → ℝ)
    (read : W.reads j (L.chart W.source) (L.chart b) mask (L.forcing U V Z i b))
    (domain : W.domain ⊆ (L.chart W.source).target)
    (body : W.body ⊆ (L.chart W.source).target)
    (hit : (L.chart b).symm z ∈ (L.chart W.source).symm '' W.body) :
    W.label ∈ integerPrimaryWords
      (occupiedFeedbackPalette U V Z i {(L.chart b).symm z}) (i.val+2) := by
  let d := L.chart b
  let x := d.symm z
  let P := occupiedFeedbackPalette U V Z i {x}
  obtain ⟨B, op, here, first, second, third⟩ := exists_open_feedback_palette U V Z i x
  let O := d.target ∩ (d.symm : CriticalEmbedding.E n → M) ⁻¹' B
  have opened : IsOpen O := d.isOpen_inter_preimage_symm op
  have center : z ∈ O := ⟨hz, here⟩
  exact W.body_character j (L.chart W.source) d domain body
    (U.carriers (L.phase b) (L.wavelength b)) (V.carriers (L.phase b) (L.wavelength b))
    (Z.carriers (L.phase b) (L.wavelength b)) i P opened center hz hit
    (fun y hy a => U.velocity_of_occupiedLetters one L b y a B hy.2 first)
    (fun h y hy a => V.velocity_of_occupiedLetters (two h) L b y a B hy.2 (second h))
    (fun h y hy a => Z.velocity_of_occupiedLetters (three h) L b y a B hy.2 (third h))
    mask (fun y hy live _ => read y hy live)

namespace RegisteredGridSpectrum

variable [Fintype Cut] [DecidableEq Cut]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite κ idx n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (shape : Cut → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)

/-- Select the actual labels of the given grid. This uses its own partition
and the original three fields for the folded source in each chart. -/
def localReturnWord (a : Fin G.count) : MixedIntegerWord κ idx S F n q :=
  let L := site.withMaterialPhases phase wave
  let base := mixedGridWord L G.labels G.origin shape a
  let cell := mixedGridCell G.labels a
  base.withFoldedSource j L U V Z i (fun y => G.partition cell ((L.chart base.source).symm y))

/-- Both the cell and its word are counted only where the folded body
is charged. No bound for the union of the labels in a chart is needed. -/
theorem mixed_slots_of_local_letters
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b)
    (a : Fin G.count) :
    let W := localReturnWord j site phase wave G shape a
    W.domain ⊆ (site.chart W.source).target →
    W.body ⊆ (site.chart W.source).target →
    (site.chart b).symm z ∈ (site.chart W.source).symm '' W.body →
    mixedGridCell G.labels a ∈ G.partition.fintsupport ((site.chart b).symm z) ∧
      W.label ∈ integerPrimaryWords
        (occupiedFeedbackPalette U V Z i {(site.chart b).symm z}) (i.val+2) := by
  intro W domain body hit
  let L := site.withMaterialPhases phase wave
  let base := mixedGridWord L G.labels G.origin shape a
  let t := mixedGridCell G.labels a
  let mask := fun y => G.partition t ((L.chart base.source).symm y)
  have target : z ∈ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have carried : (site.chart W.source).symm '' W.body ⊆ tsupport (G.partition t) :=
    mixedFoldedBody_subset_partition base j L U V Z i G.partition t mask
      (fun _ _ h => h) body
  have read : W.reads j (L.chart W.source) (L.chart b) mask (L.forcing U V Z i b) :=
    base.withFoldedSource_reads j site phase wave U V Z i mask domain b
  exact ⟨(G.partition.mem_fintsupport_iff _ _).mpr (carried hit),
    W.label_at_observation j L U V Z i one two three b z target mask read domain body hit⟩

/-- Sum the actual raw forcing seeds over any injective enumeration
of retained slots. Repetitions of a label in distinct cells are paid
separately. In particular this covers the enumeration of mixed slots. -/
theorem local_return_seed_sum
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (rate loss : ℝ≥0) (c : MixedStageRates)
    {N : ℕ} (pick : Fin N → Fin G.count) (unique : Injective pick)
    (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
    let W := fun a => localReturnWord j site phase wave G shape (pick a)
    let x := (site.chart b).symm z
    let active := activeIntegerPacketModes site.chart (fun a => (W a).source)
      (fun a => (W a).body) b z
    ((occupiedFeedbackPalette U V Z i {x}).card : ℝ) ≤
      (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)) →
    ((G.partition.fintsupport x).card : ℝ) ≤
      (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss) →
    (∀ a, (W a).domain ⊆ (site.chart (W a).source).target) →
    (∀ a, (W a).body ⊆ (site.chart (W a).source).target) →
    (∀ a, (W a).seed ≤ (c.seed : ℝ) * site.amplitude ^ (-c.seedLoss) *
      site.δ ^ (-3 * (i.val : ℝ) / 2)) →
    (∑ a ∈ active, (W a).seed) ≤
      ((c.cut : ℝ) * (1 + 2 * (rate : ℝ)) ^ (i.val + 2) * c.seed) *
      site.amplitude ^ (-(c.cutLoss + ((i.val + 2 : ℕ) : ℝ) * loss + c.seedLoss)) *
      site.δ ^ (-3 * (i.val : ℝ) / 2) := by
  classical
  intro W x active letters cuts domain body seed
  let P := occupiedFeedbackPalette U V Z i {x}
  let cell := fun a => mixedGridCell G.labels (pick a)
  have slots (a : Fin N) (ha : a ∈ active) :
      cell a ∈ G.partition.fintsupport x ∧ (W a).label ∈ integerPrimaryWords P (i.val+2) :=
    mixed_slots_of_local_letters j site phase wave G shape one two three b z hz
      (pick a) (domain a) (body a) (Finset.mem_filter.mp ha).2
  have distinct : Injective (fun a => (cell a, (W a).label)) :=
    (mixedGridCell_label_injective G.labels).comp unique
  exact mixedWord_active_source_price active (G.partition.fintsupport x) cell
    (fun a => (W a).label) P (i.val+2) i.val (fun a => (W a).seed)
    site.positive site.small (Real.rpow_pos_of_pos site.positive _)
    rate.property c.seed.property c.cut.property loss.property letters cuts
    (fun a ha => (slots a ha).1) (fun a ha => (slots a ha).2)
    distinct.injOn (fun a _ => seed a)

end RegisteredGridSpectrum

end LocalWords

section LocalAccounting

/-- Move exactly the unspent exponent from the source price to both
unit charges. The finite depth and scale remain those of the return. -/
private theorem local_return_unit_prices
    {h exponent gap rate move last mass velocity error loss : ℝ} {depth r : ℕ}
    (hp : 0 < h) (h₁ : h ≤ 1) (ep : 0 ≤ exponent) (e₁ : exponent ≤ 1/100)
    (order : r ≤ 2) (nn : 0 ≤ rate) (mv : 0 ≤ move) (err : 0 ≤ last)
    (slack : loss ≤ 1/160) (gain : 3 ≤ gap * ((depth+1 : ℕ) : ℝ))
    (vm : move * rate * h ^ (3/160 : ℝ) ≤ 1)
    (em : last * rate * h ^ (3/160 : ℝ) ≤ 1) :
    let δ := h ^ exponent
    let a := r + 1
    mass ≤ rate * h ^ (-loss) * δ ^ (-3 * (r : ℝ) / 2) →
    velocity ≤ move * δ ^ (-3/2 : ℝ) * mass →
    error ≤ last * h ^ (gap * ((depth+1 : ℕ) : ℝ)) * mass →
    (Real.sqrt h) ^ (a+1) * velocity ≤
      h ^ (((a : ℝ)+1)/2 - 1/40) * δ ^ (-3 * (a : ℝ) / 2) ∧
    (Real.sqrt h) ^ (a+1) * error ≤ h ^ (2+1/8 : ℝ) := by
  intro δ a active motion residual
  let scale := rate * h ^ (3/160 : ℝ)
  have scaleNN : 0 ≤ scale := mul_nonneg nn (Real.rpow_nonneg hp.le _)
  have budget : loss + 3/160 ≤ 1/40 := by linarith only [slack]
  have mass' : mass ≤ scale * h ^ (-(loss+3/160)) * δ ^ (-3 * (r : ℝ) / 2) := by
    unfold scale
    rw [mul_assoc rate, ← Real.rpow_add hp,
      show (3:ℝ)/160 + -(loss + 3/160) = -loss by ring]
    exact active
  have paid := integerReturn_quartic_purchase (r:=r) (L:=depth) hp h₁ ep e₁ order
    scaleNN mv err budget gain mass' motion residual
  have m : move * scale ≤ 1 := by simpa only [scale, mul_assoc] using vm
  have e : last * scale ≤ 1 := by simpa only [scale, mul_assoc] using em
  have positive : 0 < δ := Real.rpow_pos_of_pos hp _
  exact ⟨paid.1.trans (mul_le_of_le_one_left
      (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg positive.le _)) m),
    paid.2.trans (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) e)⟩

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {S F J : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [Fintype idx] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

namespace RegisteredGridSpectrum

/-- Convert the local seed sum into the two sums charged by a physical
return. The same finite enumeration, observer and scale are used for every
derivative, including order zero. -/
theorem local_return_mode_charge
    (L : MixedPhysicalSite κ idx n M) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth : ℕ) (i : Fin 3) (rate loss : ℝ≥0)
    (price : mixedModeFitsFour (q:=q) j dual basis L R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1)
    {N : ℕ} (W : Fin N → MixedIntegerWord κ idx S F n q)
    (nn : ∀ a, 0 ≤ (W a).seed)
    (band : ∀ a, let w := L.amplitude ^ (W a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      L.δ ^ (1/2 : ℝ) ≤ c.determinant * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ c.determinant * L.amplitude ^ c.gap)
    (value : idx → CriticalEmbedding.E n → ℝ)
    (error : idx → CriticalEmbedding.E n → ℕ → ℝ)
    (b : idx) (z : CriticalEmbedding.E n) :
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j L.chart depth m L.slope L.amplitude
      fees.1 fees.2 (L.transition m) L.δ value error
    let active := activeIntegerPacketModes L.chart (fun a => (W a).source)
      (fun a => (W a).body) b z
    (∑ a ∈ active, (W a).seed) ≤
      ((c.cut : ℝ) * (1 + 2 * (rate : ℝ)) ^ (i.val + 2) * c.seed) *
      L.amplitude ^ (-(c.cutLoss + ((i.val + 2 : ℕ) : ℝ) * loss + c.seedLoss)) *
      L.δ ^ (-3 * (i.val : ℝ) / 2) →
    (Real.sqrt L.amplitude) ^ (i.succ.val+1) * (∑ a, data.packetValue b z a) ≤
      L.amplitude ^ (((i.succ.val : ℝ)+1)/2-1/40) * L.δ ^ (-3 * (i.succ.val : ℝ)/2) ∧
    ∀ k ≤ m, (Real.sqrt L.amplitude) ^ (i.succ.val+1) * (∑ a, data.packetError b z k a) ≤
      L.amplitude ^ (2+1/8 : ℝ) := by
  intro fees data active total
  have unit := mixedUnitFees_spec (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans unit.1
  have kk : 0 ≤ fees.2 := unit.2.1
  have transition : 0 ≤ L.transition m :=
    zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have width : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have motion : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp only [mixedMovementPrice, packetTransitionPrice]
    positivity
  have residual : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp only [mixedLastPrice, packetTransportPrice]
    positivity
  let K := (c.cut : ℝ) * (1 + 2 * (rate : ℝ)) ^ (i.val + 2) * c.seed
  have hn : 0 ≤ K := by dsimp only [K]; positivity
  have rows := mixedComponentData_charges W j L.chart depth m L.positive L.slope_le width
    unit.1 kk c.determinant.property transition small nn band value error b z
  obtain ⟨tight, discount⟩ := price
  have discounted (a x : ℝ) (ha : 0 ≤ a)
      (afford : (a+x) * L.amplitude ^ (3/160 : ℝ) ≤ 1) :
      x * L.amplitude ^ (3/160 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
      (Real.rpow_nonneg L.positive.le _)).trans afford
  have pay (k : ℕ) (hk : k ≤ m) :=
    local_return_unit_prices (r:=i.val) (depth:=depth) L.positive L.small
      L.exponent_nonneg L.exponent_small (by omega) hn motion residual tight long
      (discounted _ _ c.meanMovement.property discount.1)
      (discounted _ _ c.meanError.property discount.2) total rows.1 (rows.2 k hk)
  exact ⟨(pay 0 (Nat.zero_le m)).1, fun k hk => (pay k hk).2⟩

/-- Use the same estimate when the full return price is available. -/
theorem local_return_charge
    (L : MixedPhysicalSite κ idx n M) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth : ℕ) (i : Fin 3) (rate loss : ℝ≥0)
    (price : mixedReturnFitsFour (q:=q) j dual basis L R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1)
    {N : ℕ} (W : Fin N → MixedIntegerWord κ idx S F n q)
    (nn : ∀ a, 0 ≤ (W a).seed)
    (band : ∀ a, let w := L.amplitude ^ (W a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      L.δ ^ (1/2 : ℝ) ≤ c.determinant * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ c.determinant * L.amplitude ^ c.gap)
    (value : idx → CriticalEmbedding.E n → ℝ)
    (error : idx → CriticalEmbedding.E n → ℕ → ℝ)
    (b : idx) (z : CriticalEmbedding.E n) :
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j L.chart depth m L.slope L.amplitude
      fees.1 fees.2 (L.transition m) L.δ value error
    let active := activeIntegerPacketModes L.chart (fun a => (W a).source)
      (fun a => (W a).body) b z
    (∑ a ∈ active, (W a).seed) ≤
      ((c.cut : ℝ) * (1 + 2 * (rate : ℝ)) ^ (i.val + 2) * c.seed) *
      L.amplitude ^ (-(c.cutLoss + ((i.val + 2 : ℕ) : ℝ) * loss + c.seedLoss)) *
      L.δ ^ (-3 * (i.val : ℝ) / 2) →
    (Real.sqrt L.amplitude) ^ (i.succ.val+1) * (∑ a, data.packetValue b z a) ≤
      L.amplitude ^ (((i.succ.val : ℝ)+1)/2-1/40) * L.δ ^ (-3 * (i.succ.val : ℝ)/2) ∧
    ∀ k ≤ m, (Real.sqrt L.amplitude) ^ (i.succ.val+1) * (∑ a, data.packetError b z k a) ≤
      L.amplitude ^ (2+1/8 : ℝ) :=
  local_return_mode_charge j dual basis L R c m depth i rate loss
    (mixedReturnFitsFour.modes j dual basis price) long small W nn band value error b z

end RegisteredGridSpectrum

end LocalAccounting

section ReturnBill

namespace RegisteredGridSpectrum
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {S F J : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [Fintype idx] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype Cut] [DecidableEq Cut]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ idx n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (shape : Cut → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)

/-- On the actual grid, charge just the chosen slots. The geometry,
frequency window and seed are required on those slots alone. -/
theorem bill_of_local_mode_price
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (rate loss : ℝ≥0) (keep : Fin G.count → Prop) [DecidablePred keep]
    (price : mixedModeFitsFour (q:=q) j dual basis site R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (letters : ∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)))
    (cuts : ∀ x, ((G.partition.fintsupport x).card : ℝ) ≤
      (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss))
    (value : idx → CriticalEmbedding.E n → ℝ)
    (error : idx → CriticalEmbedding.E n → ℕ → ℝ) :
    let W := localReturnWord j site phase wave G shape
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude
      fees.1 fees.2 (site.transition m) site.δ value error
    (∀ a, keep a → R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → let w := site.amplitude ^ (W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ ^ (1/2 : ℝ) ≤ c.determinant * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ c.determinant * site.amplitude ^ c.gap) →
    (∀ a, keep a → (W a).seed ≤ (c.seed : ℝ) * site.amplitude ^ (-c.seedLoss) *
      site.δ ^ (-3 * (i.val : ℝ) / 2)) →
    quarticModeBill (site.withMaterialPhases phase wave) i.succ m data keep := by
  classical
  intro W fees data geom band seed
  let retained := Finset.univ.filter keep
  let enum := (Fintype.equivFin ↥retained).symm
  let pick := fun a => (enum a).val
  let family := fun a => W (pick a)
  have unique : Injective pick := fun _ _ h => enum.injective (Subtype.ext h)
  have ok (a) : keep (pick a) := (Finset.mem_filter.mp (enum a).property).2
  have reindex (f : Fin G.count → ℝ) : (∑ a ∈ retained, f a) = ∑ k, f (pick k) := by
    rw [← Finset.sum_attach retained f]
    exact (enum.sum_comp (fun a : ↥retained => f a.val)).symm
  have inside (a) : (family a).body ⊆ (site.chart (family a).source).target := by
    have raw := geom _ (ok a)
    have outer : (family a).body ⊆ (family a).outerBody :=
      mixedWordBody_subset (family a).forcing raw.compact.isClosed raw.input.2.2.1
    exact outer.trans (raw.sampledBody.trans (raw.sample.trans raw.inChart))
  intro b z hz
  have total := local_return_seed_sum j site phase wave G shape one two three
    rate loss c pick unique b z hz (letters b z hz) (cuts _)
    (fun a => (geom _ (ok a)).inChart) inside (fun a => seed _ (ok a))
  have cost := local_return_mode_charge j dual basis site R c m depth i rate loss
    price long small family (fun a => (geom _ (ok a)).seed_pos.le)
    (fun a => band _ (ok a)) value error b z total
  constructor
  · rw [reindex (data.packetValue b z)]
    exact cost.1
  · intro k hk
    rw [reindex (data.packetError b z k)]
    exact cost.2 k hk

/-- Use the same estimate when the full return price is available. -/
theorem bill_of_local_letters
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (rate loss : ℝ≥0) (keep : Fin G.count → Prop) [DecidablePred keep]
    (price : mixedReturnFitsFour (q:=q) j dual basis site R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (letters : ∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)))
    (cuts : ∀ x, ((G.partition.fintsupport x).card : ℝ) ≤
      (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss))
    (value : idx → CriticalEmbedding.E n → ℝ)
    (error : idx → CriticalEmbedding.E n → ℕ → ℝ) :
    let W := localReturnWord j site phase wave G shape
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude
      fees.1 fees.2 (site.transition m) site.δ value error
    (∀ a, keep a → R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → let w := site.amplitude ^ (W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ ^ (1/2 : ℝ) ≤ c.determinant * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ c.determinant * site.amplitude ^ c.gap) →
    (∀ a, keep a → (W a).seed ≤ (c.seed : ℝ) * site.amplitude ^ (-c.seedLoss) *
      site.δ ^ (-3 * (i.val : ℝ) / 2)) →
    quarticModeBill (site.withMaterialPhases phase wave) i.succ m data keep :=
  bill_of_local_mode_price j dual basis site phase wave G shape
    one two three R c m depth rate loss keep (mixedReturnFitsFour.modes j dual basis price) long small letters cuts value error

/-- The mixed component of a return may use the ambient atlas partition.
Only the letters at the observation are counted. The entire atlas index
type supplies a state-independent upper bound on the cut multiplicity. -/
theorem mixed_bill_of_local_mode_price
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (rate loss : ℝ≥0)
    (price : mixedModeFitsFour (q:=q) j dual basis site R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (letters : ∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)))
    (cuts : (Fintype.card Cut : ℝ) ≤ (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss)) :
    let W := localReturnWord j site phase wave G shape
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude
      fees.1 fees.2 (site.transition m) site.δ (fun _ _ => 0) (fun _ _ _ => 0)
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → let w := site.amplitude ^ (W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ ^ (1/2 : ℝ) ≤ c.determinant * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ c.determinant * site.amplitude ^ c.gap) →
    (∀ a, keep a → (W a).seed ≤ (c.seed : ℝ) * site.amplitude ^ (-c.seedLoss) *
      site.δ ^ (-3 * (i.val : ℝ) / 2)) →
    quarticModeBill (site.withMaterialPhases phase wave) i.succ m data keep := by
  intro W fees data keep
  have bound (x : M) : ((G.partition.fintsupport x).card : ℝ) ≤
      (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss) := by
    apply le_trans _ cuts
    exact Nat.cast_le.mpr (Finset.card_le_univ (G.partition.fintsupport x))
  exact bill_of_local_mode_price j dual basis site phase wave G shape one two three
    R c m depth rate loss keep price long small letters bound (fun _ _ => 0) (fun _ _ _ => 0)

/-- Use the same estimate when the full return price is available. -/
theorem mixed_bill_of_local_letters
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (rate loss : ℝ≥0)
    (price : mixedReturnFitsFour (q:=q) j dual basis site R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (letters : ∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)))
    (cuts : (Fintype.card Cut : ℝ) ≤ (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss)) :
    let W := localReturnWord j site phase wave G shape
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude
      fees.1 fees.2 (site.transition m) site.δ (fun _ _ => 0) (fun _ _ _ => 0)
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → let w := site.amplitude ^ (W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ ^ (1/2 : ℝ) ≤ c.determinant * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ c.determinant * site.amplitude ^ c.gap) →
    (∀ a, keep a → (W a).seed ≤ (c.seed : ℝ) * site.amplitude ^ (-c.seedLoss) *
      site.δ ^ (-3 * (i.val : ℝ) / 2)) →
    quarticModeBill (site.withMaterialPhases phase wave) i.succ m data keep :=
  mixed_bill_of_local_mode_price j dual basis site phase wave G shape
    one two three R c m depth rate loss (mixedReturnFitsFour.modes j dual basis price) long small letters cuts

end RegisteredGridSpectrum

end ReturnBill

#print axioms MixedPrimaryCover.occupied_letter_price
#print axioms RegisteredGridSpectrum.roomPaletteBound.at_point
#print axioms mixed_return_union_price
#print axioms MixedPhysicalWeight.occupied_letters_of_source
#print axioms mixed_fourth_return_price
#print axioms MixedIntegerWord.label_at_observation
#print axioms RegisteredGridSpectrum.mixed_slots_of_local_letters
#print axioms RegisteredGridSpectrum.local_return_seed_sum
#print axioms RegisteredGridSpectrum.local_return_mode_charge
#print axioms RegisteredGridSpectrum.local_return_charge
#print axioms RegisteredGridSpectrum.bill_of_local_mode_price
#print axioms RegisteredGridSpectrum.bill_of_local_letters
#print axioms RegisteredGridSpectrum.mixed_bill_of_local_mode_price
#print axioms RegisteredGridSpectrum.mixed_bill_of_local_letters

end CriticalEmbedding.Convergence
end
