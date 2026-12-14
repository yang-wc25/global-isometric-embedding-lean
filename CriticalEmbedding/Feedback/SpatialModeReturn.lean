import CriticalEmbedding.Feedback.SpatialModeTariff
import CriticalEmbedding.Convergence.PhysicalSpatialLocalModes

/-! The two registers use the sum of their actual active slot counts.
The two earlier returns and the cubic cross term add no letters. The
purchased three-stage rates then pay the mixed part of each local grid. -/

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z W C V' Z' : MixedPhysicalWeight κ n M}

/-- This bound uses both quadratures of the closed bodies. No price
from the old cover is needed. -/
theorem MixedPrimaryCover.letters_le_active (cover : MixedPrimaryCover L U)
    (b : idx) (z : CriticalEmbedding.E n) :
    (U.occupiedLetters {(L.chart b).symm z}).card ≤
      (activeIntegerPacketModes L.chart cover.source cover.body b z).card := by
  classical
  let x := (L.chart b).symm z
  have bound := U.occupiedLetters_bound cover.hasLetterOrder {x}
  rw [Nat.mul_one] at bound
  refine bound.trans (Finset.card_le_card ?_)
  intro a ha
  obtain ⟨_, y, hy, hit⟩ := Finset.mem_filter.mp ha
  have eq : y = x := hy
  subst y
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (union_subset (cover.realBody a) (cover.imagBody a)) hit⟩

/-- On the original grid, the two earlier nonzero sources introduce
no letter outside the primary support at the same point. -/
theorem MixedPrimaryCover.return_letters (first : MixedPrimaryCover L U) (i : Fin 3)
    (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (priorV : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorZ : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) (x : M) :
    occupiedFeedbackPalette U V Z i {x} ⊆ U.occupiedLetters {x} := by
  have middle (hi : 1 ≤ i.val) : V.occupiedLetters {x} ⊆ U.occupiedLetters {x} := by
    have sub := V.occupied_letters_of_source L U U U 0 first.hasLetterOrder
      (fun h => by omega) (fun h => by omega) (priorV hi) x
    change V.occupiedLetters {x} ⊆
      (U.occupiedLetters {x} ∪ (∅ : Finset κ)) ∪ (∅ : Finset κ) at sub
    simpa only [Finset.union_empty] using sub
  have last (hi : 2 ≤ i.val) : Z.occupiedLetters {x} ⊆ U.occupiedLetters {x} := by
    have h : 1 ≤ i.val := by omega
    have sub := Z.occupied_letters_of_source L U V U 1 first.hasLetterOrder
      (fun _ => two h) (fun h => by omega) (priorZ hi) x
    change Z.occupiedLetters {x} ⊆
      (U.occupiedLetters {x} ∪ V.occupiedLetters {x}) ∪ (∅ : Finset κ) at sub
    rw [Finset.union_empty] at sub
    exact sub.trans (Finset.union_subset (Finset.Subset.refl _) (middle h))
  unfold occupiedFeedbackPalette
  refine Finset.union_subset (Finset.union_subset (Finset.Subset.refl _) ?_) ?_
  · split
    · exact middle (by assumption)
    · exact fun _ h => False.elim (Finset.notMem_empty _ h)
  · split
    · exact last (by assumption)
    · exact fun _ h => False.elim (Finset.notMem_empty _ h)

/-- On the extended grid, charge each old and new slot once. This
inequality is on the two actual label sets before any calibration. -/
theorem MixedPrimaryCover.fourth_letters (first : MixedPrimaryCover L U)
    (extra : MixedPrimaryCover L W) (two : V.hasLetterOrder 2)
    (priorV : L.uses V (L.forcing U U U 0)) (priorZ : L.uses Z (L.forcing U V U 1))
    (cross : L.uses C (L.forcing U W U 1))
    (second : ∀ x, V'.occupiedLetters {x} ⊆ V.occupiedLetters {x} ∪ W.occupiedLetters {x})
    (third : ∀ x, Z'.occupiedLetters {x} ⊆ Z.occupiedLetters {x} ∪ C.occupiedLetters {x})
    (b : idx) (z : CriticalEmbedding.E n) :
    (occupiedFeedbackPalette U V' Z' 2 {(L.chart b).symm z}).card ≤
      (activeIntegerPacketModes L.chart first.source first.body b z).card +
      (activeIntegerPacketModes L.chart extra.source extra.body b z).card := by
  let x := (L.chart b).symm z
  have old := first.return_letters (V:=V) (Z:=Z) 2 (fun _ => two) (fun _ => priorV) (fun _ => priorZ) x
  change (U.occupiedLetters {x} ∪ V.occupiedLetters {x}) ∪ Z.occupiedLetters {x} ⊆
    U.occupiedLetters {x} at old
  have added := C.occupied_letters_of_source L U W U 1 first.hasLetterOrder
    (fun _ => extra.hasSecondOrder) (fun h => by omega) cross x
  change C.occupiedLetters {x} ⊆
    (U.occupiedLetters {x} ∪ W.occupiedLetters {x}) ∪ (∅ : Finset κ) at added
  rw [Finset.union_empty] at added
  have sub : occupiedFeedbackPalette U V' Z' 2 {x} ⊆ U.occupiedLetters {x} ∪ W.occupiedLetters {x} := by
    change (U.occupiedLetters {x} ∪ V'.occupiedLetters {x}) ∪ Z'.occupiedLetters {x} ⊆ _
    intro l hl
    rcases Finset.mem_union.mp hl with left | right
    · rcases Finset.mem_union.mp left with hit | hit
      · exact Finset.mem_union.mpr (Or.inl hit)
      rcases Finset.mem_union.mp (second x hit) with v | w
      · exact Finset.mem_union.mpr (Or.inl (old (Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inr v))))))
      · exact Finset.mem_union.mpr (Or.inr w)
    · rcases Finset.mem_union.mp (third x right) with zed | mix
      · exact Finset.mem_union.mpr (Or.inl (old (Finset.mem_union.mpr (Or.inr zed))))
      · exact added mix
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (first.letters_le_active b z) (extra.letters_le_active b z)))

/-- A coordinate estimate for a placed moment rule charges its
geometric tag and its actual quadrature node. The center map need
not enumerate the whole lattice. -/
theorem MixedPrimaryCover.active_from_moment_coordinates
    (cover : MixedPrimaryCover L U) {r nodes : ℕ} (P : PhysicalFeedbackParameters n r)
    {Center Tag : Type*} [Fintype Tag]
    (slot : Fin U.weight.count ≃ Center × Fin nodes)
    (tag : Center → Tag) (index : Center → Fin n → ℤ)
    (unique : Injective (fun c ↦ (tag c,index c)))
    (b : idx) (z : CriticalEmbedding.E n)
    (coordinate : Tag → Fin n → ℝ)
    (close : ∀ a ∈ activeIntegerPacketModes L.chart cover.source cover.body b z, ∀ j,
      |coordinate (tag (slot a).1) j - (index (slot a).1 j:ℝ)| ≤
        2*L.amplitude^(-(P.β+P.β))) :
    ((activeIntegerPacketModes L.chart cover.source cover.body b z).card:ℝ) ≤
      (Fintype.card Tag*nodes:ℕ)*(2*(2*L.amplitude^(-(P.β+P.β)))+5)^n := by
  let full := fun a : Fin U.weight.count ↦ (tag (slot a).1,(slot a).2)
  let cell := fun a : Fin U.weight.count ↦ index (slot a).1
  have inj : Injective (fun a ↦ (full a,cell a)) := by
    intro a b eq
    have first : full a = full b := congrArg Prod.fst eq
    have second : cell a = cell b := congrArg Prod.snd eq
    have tags : tag (slot a).1 = tag (slot b).1 :=
      congrArg (fun x : Tag × Fin nodes ↦ x.1) first
    have grid : (slot a).2 = (slot b).2 :=
      congrArg (fun x : Tag × Fin nodes ↦ x.2) first
    have same : (slot a).1 = (slot b).1 := unique (Prod.ext tags second)
    exact slot.injective (Prod.ext same grid)
  have raw := primary_grid_card_of_real_coordinate_bounds
    (activeIntegerPacketModes L.chart cover.source cover.body b z) full cell inj
    (fun j ↦ coordinate j.1) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Real.rpow_nonneg L.positive.le (-(P.β+P.β)))) close
  simpa only [Fintype.card_prod,Fintype.card_fin] using raw

/-- Add the costs of the two actual lattices before applying the one
calibrated tariff. They may have different numbers of quadrature nodes. -/
theorem MixedPrimaryCover.active_pair
    (first : MixedPrimaryCover L U) (extra : MixedPrimaryCover L W)
    {r a d tags : ℕ} (P : PhysicalFeedbackParameters n r)
    (enough : a+d ≤ tags) (b : idx) (z : CriticalEmbedding.E n) :
    let factor := (2*(2*L.amplitude^(-(P.β+P.β)))+5)^n
    let old := (activeIntegerPacketModes L.chart first.source first.body b z).card
    let fresh := (activeIntegerPacketModes L.chart extra.source extra.body b z).card
    (old:ℝ) ≤ a*factor → (fresh:ℝ) ≤ d*factor → ((old+fresh:ℕ):ℝ) ≤ tags*factor := by
  intro factor old fresh left right
  have pos : 0 ≤ factor := by
    have hp := L.positive
    unfold factor
    positivity
  rw [Nat.cast_add]
  refine (add_le_add left right).trans ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr enough) pos

#print axioms MixedPrimaryCover.active_from_moment_coordinates
#print axioms MixedPrimaryCover.active_pair
#print axioms MixedPrimaryCover.letters_le_active
#print axioms MixedPrimaryCover.return_letters
#print axioms MixedPrimaryCover.fourth_letters

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- Charge the observed alphabet against the very same row of the
executed book, including its spectral calibration. -/
theorem ModeEntry.letters
    (entry : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan) (cells : Finset Key) (h : ℝ)
    (positive : 0 < h) (small : h ≤ 1) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let count := (plan.seed r).primaryCount
    (cells.card:ℝ) ≤ ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*h^(-(P.β+P.β)))+5)^n →
    (cells.card:ℝ) ≤ (count.coefficient:ℝ)*h^(-((count.loss:ℝ)*(P.β+P.η))) := by
  intro P count actual
  obtain ⟨k,_,_,_,_,seed,_⟩ := entry.1
  have calibrated : count = samplingGridCountRate n ((price r).multiplicity*(price r).nodes)
      2 (loss r).dimension (loss r).exponent :=
    congrArg NativeGridSeedCosts.primaryCount seed
  have paid := samplingGridCountRate_original_count P ((price r).multiplicity*(price r).nodes)
    2 (loss r).dimension (loss r).exponent cells positive small (δ:=1) zero_le_one
    (by simpa only [NNReal.coe_ofNat] using actual)
  rw [calibrated]
  simpa only [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero,
    mul_one, neg_mul] using paid.bound

/-- All source orders, the supplied inverse, the two raw mean fees
and the losses are those of the one paid seed. -/
def modeRates (plan : SpatialGridPriceBook) (r : ℕ) : Fin 3 → MixedStageRates :=
  let m := samplingGrade r
  let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
  let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m
    (nativeGridFeedbackDepth n r) R cost (nativeGridCountRate idx n) (samplingAt (q:=q) j dual basis ag geometry plan r)

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
  {U V Z W C V' Z' : MixedPhysicalWeight Key n M} {i : Fin 3}

/-- The estimates still required of the signed sources and the
actual conclusion consumed by the next local solver. -/
def ModeReturn (plan : SpatialGridPriceBook) (r : ℕ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (shape : Cut → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q) : Prop :=
  let L := site.withMaterialPhases phase wave
  let depth := nativeGridFeedbackDepth n r
  let g := quarticFeedbackBase (samplingGrade r) depth i
  let R := (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
  let c := modeRates (q:=q) j dual basis ag geometry plan r i
  let raw := mixedGridWord L G.labels G.origin shape
  let mask := fun (a : Fin G.count) y =>
    G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
  let installed := RegisteredGridSpectrum.localReturnWord j site phase wave G shape
  let fees := mixedUnitFees (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis R g depth
  ∀ (value : idx → CriticalEmbedding.E n → ℝ) (error : idx → CriticalEmbedding.E n → ℕ → ℝ),
  let data := mixedComponentData installed j site.chart depth g site.slope site.amplitude
    fees.1 fees.2 (site.transition g) site.δ value error
  let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
  (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
    L.G L.slope L.amplitude (g+3+depth)) →
  (∀ a, keep a → MixedWordNativeSource j (raw a) L U V Z i (g+3+depth) (mask a)) →
  (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
  (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
  (∀ a, keep a → blockExponent r ≤ (raw a).exponent ∧ (raw a).exponent ≤ L.exponent) →
  (∀ a, keep a → L.amplitude ^ (physicalFeedbackMargin r / 4) ≤
    (c.determinant : ℝ) * (raw a).determinant) →
  (∀ a, keep a → (raw a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) *
    L.δ ^ (-3 * (i.val : ℝ) / 2)) →
  (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
    data.ModeReady site.chart site.obs site.reference site.σ site.δ g a P ∧
    (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (g+2) site.δ P.imagField
      (data.packetValue b z a)) ∧
    tsupport P.realField ∪ tsupport P.imagField ⊆
      tsupport (G.partition (mixedGridCell G.labels a))) ∧
  quarticModeBill L i.succ g data keep

/-- Apply the mixed solver with the original mean prices. At every
grade the available alphabet comes from the actual installed mesh. -/
theorem ModeEntry.local_modes
    (entry : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan)
    (atlas : site.atlas = ag) (window : site.window = geometry.window)
    (tiny : site.amplitude ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (shape : Cut → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q)
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    (∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    ModeReturn j dual basis ag geometry site phase wave plan r G shape := by
  intro P active
  let count := (plan.seed r).primaryCount
  let growth : ℝ≥0 := ⟨(count.loss:ℝ)*(P.β+P.η),
    mul_nonneg count.loss.2 (add_nonneg P.beta_pos.le P.eta_pos.le)⟩
  have letters (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card:ℝ) ≤
        (count.coefficient:ℝ)*site.amplitude^(-(growth:ℝ)) :=
    ModeEntry.letters (q:=q) j dual basis ag geometry collar entry _ site.amplitude
      site.positive site.small (active b z hz)
  obtain ⟨bought,small⟩ := entry.2 site atlas window tiny i count.coefficient growth le_rfl le_rfl
  unfold ModeReturn
  intro L depth g R c raw mask installed fees value error data keep blank slow inside inWindow kind floor seed
  have cuts (x : M) : ((G.partition.fintsupport x).card:ℝ) ≤
      (c.cut:ℝ)*site.amplitude^(-c.cutLoss) := by
    change _ ≤ (nativeGridCountRate idx n:ℝ)*site.amplitude^(-(0:ℝ))
    rw [neg_zero, Real.rpow_zero, mul_one]
    have h : ((G.partition.fintsupport x).card:ℝ) ≤ (Fintype.card idx:ℝ)*2^n := by
      exact_mod_cast overlap x
    simpa only [nativeGridCountRate, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat] using h
  have band (a : Fin G.count) (ha : keep a) :=
    L.local_return_band r c.determinant (kind a ha) (floor a ha)
  have geom (a : Fin G.count) (ha : keep a) :
      R.words j dual basis (installed a) (site.chart (installed a).source)
        site.G site.slope site.amplitude (g+3+depth) :=
    RegisteredGridSpectrum.local_return_geometry j dual basis site phase wave G shape R g depth a
      (blank a ha) (slow a ha) (band a ha).2.1
  constructor
  · intro a ha
    exact RegisteredGridSpectrum.local_return_entry j dual basis site phase wave G shape R g depth a
      (geom a ha) (inside a ha) (inWindow a ha) (band a ha).2.2.1 (band a ha).2.1
  · exact RegisteredGridSpectrum.bill_of_local_mode_price j dual basis site phase wave G shape
      one two three R c g depth count.coefficient growth keep bought
      (nativeGridFeedbackDepth_spec n r).2 small letters cuts value error geom band seed

/-- The initial three returns need only the original closed-slot bound.
Neither the number of registered words nor the old cover fee enters. -/
theorem ModeEntry.original_modes
    (entry : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan)
    (atlas : site.atlas = ag) (window : site.window = geometry.window)
    (tiny : site.amplitude ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (shape : Cut → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q)
    (first : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3) :
    let L := site.withMaterialPhases phase wave
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    (1 ≤ i.val → L.uses V (L.forcing U U U 0)) →
    (2 ≤ i.val → L.uses Z (L.forcing U V U 1)) →
    (∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart first.source first.body b z).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    ModeReturn j dual basis ag geometry site phase wave plan r G shape := by
  intro L P priorV priorZ active
  refine ModeEntry.local_modes j dual basis ag geometry collar site phase wave entry atlas window tiny
    G overlap shape first.hasLetterOrder two three ?_
  intro b z hz
  have letters := first.return_letters i two priorV priorZ ((site.chart b).symm z)
  exact le_trans (Nat.cast_le.mpr ((Finset.card_le_card letters).trans (first.letters_le_active b z)))
    (active b z hz)

/-- In the fourth return add the actual two register counts before
calibration. Their cardinality bounds cannot be charged separately at
the full price of the combined register. -/
theorem ModeEntry.fourth_modes
    (entry : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan)
    (atlas : site.atlas = ag) (window : site.window = geometry.window)
    (tiny : site.amplitude ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V' Z' 2 Cut)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (shape : Cut → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q)
    (first : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (extra : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (two : V.hasLetterOrder 2) (second : V'.hasLetterOrder 2 ∧
      ∀ x, V'.occupiedLetters {x} ⊆ V.occupiedLetters {x} ∪ W.occupiedLetters {x})
    (third : Z'.hasLetterOrder 3 ∧
      ∀ x, Z'.occupiedLetters {x} ⊆ Z.occupiedLetters {x} ∪ C.occupiedLetters {x}) :
    let L := site.withMaterialPhases phase wave
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    L.uses V (L.forcing U U U 0) → L.uses Z (L.forcing U V U 1) →
    L.uses C (L.forcing U W U 1) →
    (∀ b z, z ∈ site.obs b →
      (((activeIntegerPacketModes site.chart first.source first.body b z).card +
        (activeIntegerPacketModes site.chart extra.source extra.body b z).card:ℕ):ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    ModeReturn j dual basis ag geometry site phase wave plan r G shape := by
  intro L P priorV priorZ cross active
  refine ModeEntry.local_modes j dual basis ag geometry collar site phase wave entry atlas window tiny
    G overlap shape first.hasLetterOrder (fun _ => second.1) (fun _ => third.1) ?_
  intro b z hz
  have letters := first.fourth_letters extra two priorV priorZ cross second.2 third.2 b z
  exact le_trans (Nat.cast_le.mpr letters) (active b z hz)

#print axioms ModeEntry.letters
#print axioms modeRates
#print axioms ModeReturn
#print axioms ModeEntry.local_modes
#print axioms ModeEntry.original_modes
#print axioms ModeEntry.fourth_modes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
