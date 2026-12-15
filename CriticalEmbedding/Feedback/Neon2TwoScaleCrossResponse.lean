import CriticalEmbedding.Feedback.HistoryCompleteSplit
import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnBudget
import CriticalEmbedding.Feedback.HistoryFineReturnGate
import CriticalEmbedding.Feedback.HistoryMixedMesh
import CriticalEmbedding.Feedback.HistoryFineWords

/-!
# Two-Scale Stage-2 Cross-Response `R` Solving `-2 G(dX, dP)`

When the primary layer `X` carries strictly left-register labels (`Sum.inl`) and the
auxiliary fourth-order fine layer `P` carries strictly right-register labels (`Sum.inr`),
both with zero mean (`X.weight.mean = 0`, `P.weight.mean = 0`), the cross-forcing
`live.forcing X P X 1 = -(G(dX, dP) + G(dP, dX))` satisfies four structural invariants:

1. **Disjoint-register spectrum (`twoScaleCrossSpectrum`)**: using the union cell palette
   `paletteX ∪ paletteP` directly yields a `RegisteredGridSpectrum live X P X 1 Cuts`
   without requiring `live.uses P (live.forcing X X X 0)`.
2. **Zero DC mean (`twoScaleCross_zero_mean_data`)**: every cross pair
   `± inl k ± inr j` is nonzero, so `(mixedChartLift live X P X 1).formalMean = 0`
   identically and `MaterialGridMeanData ... X P X 1` is realized with `count = 0`.
3. **No single-letter harmonics (`twoScaleCross_selected_labels`)**: every selected word
   `l` has `2 ≤ l.support.card`, `∃ k, l (.inl k) ≠ 0`, and `∃ j, l (.inr j) ≠ 0`.
   Consequently all single-letter obligations in `history_complete_split` and
   `HistoryHarmonicReceipts ... 0 0` in `history_fine_return_read` are vacuous, and
   the upgraded return book `historyFineReturnBook cost 1 0` equals `cost` itself with
   no loss restriction on `cost.mean 0` or `cost.mean 1`!
4. **Fine-width stage-3 velocity return (`exists_twoScale_cross_response_stage`)**:
   combines `history_fine_words`, `history_complete_split` (via `Or.inr roomPaletteBound`),
   `history_fine_return_read`, and `history_fine_return_book` to construct
   `A : RegisteredSplitStage ... X P X 1 Cuts` whose output `R := A.output` satisfies
   `R.weight.mean = 0`, `HasSomeRightLabel R`, `(live).uses R ((live).forcing X P X 1)`,
   and `observedVelocityWindow R` at the exact fine width `meshFine` and book rate
   `((bookₛ cost).2 2)` for stage 3 (`k = 2`).
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section DisjointRegisters

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

/-- Every carrier label of `W` vanishes on the right register `Sum.inr`. -/
def HasOnlyLeftLabels (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ a k, W.label a (Sum.inr k) = 0

/-- Every carrier label of `W` vanishes on the left register `Sum.inl`. -/
def HasOnlyRightLabels (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ a k, W.label a (Sum.inl k) = 0

/-- Every carrier label of `W` has at least one nonzero right-register coordinate. -/
def HasSomeRightLabel (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ a, ∃ k, W.label a (Sum.inr k) ≠ 0

private lemma support_card_ge_two_of_left_right {m : Reg →₀ ℤ}
    {k j : ℕ} (hk : m (Sum.inl k) ≠ 0) (hj : m (Sum.inr j) ≠ 0) :
    2 ≤ m.support.card := by
  have h1 : Sum.inl k ∈ m.support := Finsupp.mem_support_iff.mpr hk
  have h2 : Sum.inr j ∈ m.support := Finsupp.mem_support_iff.mpr hj
  have hne : (Sum.inl k : Reg) ≠ Sum.inr j := Sum.inl_ne_inr
  have hsub : ({Sum.inl k, Sum.inr j} : Finset Reg) ⊆ m.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hcard : ({Sum.inl k, Sum.inr j} : Finset Reg).card = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

private lemma primary_pair_left_right_nonzero {k j : ℕ} {l r : Reg →₀ ℤ}
    (hl : l = Finsupp.single (Sum.inl k) 1 ∨ l = Finsupp.single (Sum.inl k) (-1))
    (hr : r = Finsupp.single (Sum.inr j) 1 ∨ r = Finsupp.single (Sum.inr j) (-1)) :
    ((l - r) (Sum.inl k) ≠ 0 ∧ (l - r) (Sum.inr j) ≠ 0) ∧
    ((l + r) (Sum.inl k) ≠ 0 ∧ (l + r) (Sum.inr j) ≠ 0) := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp [Sum.inl_ne_inr, Sum.inr_ne_inl]

private lemma integerPrimaryWords_succ_subset {κ : Type*} [DecidableEq κ]
    (P : Finset κ) {k : ℕ} {x : κ →₀ ℤ} (hx : x ∈ integerPrimaryWords P k) :
    x ∈ integerPrimaryWords P (k + 1) :=
  (mem_integerPrimaryWords_succ P k x).2
    ⟨x, hx, 0, (mem_integerPrimaryLetters P 0).2 (Or.inl rfl), (add_zero x).symm⟩

end DisjointRegisters

section CoverAndSpectrum

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "Site" => MixedPhysicalSite Reg «ι» n M

/-- Enlarge the rate and loss of a `MixedPrimaryCover` without changing its carriers,
bodies, or primary coordinates. -/
def enlargePrimaryCover (L : Site) {U : Weight} (cover : MixedPrimaryCover L U)
    (C L' : ℝ≥0) (hC : cover.countRate ≤ C) (hL : cover.loss ≤ L') :
    MixedPrimaryCover L U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := C
  loss := L'
  count := fun b z hz => by
    refine (cover.count b z hz).trans ?_
    exact mul_le_mul (by exact_mod_cast hC)
      (Real.rpow_le_rpow_of_exponent_ge L.positive L.small
        (neg_le_neg (by exact_mod_cast hL)))
      (Real.rpow_nonneg L.positive.le _) C.property

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
@[simp] theorem enlargePrimaryCover_countRate (L : Site) {U : Weight}
    (cover : MixedPrimaryCover L U) (C L' : ℝ≥0) (hC : cover.countRate ≤ C) (hL : cover.loss ≤ L') :
    (enlargePrimaryCover L cover C L' hC hL).countRate = C := rfl

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
@[simp] theorem enlargePrimaryCover_loss (L : Site) {U : Weight}
    (cover : MixedPrimaryCover L U) (C L' : ℝ≥0) (hC : cover.countRate ≤ C) (hL : cover.loss ≤ L') :
    (enlargePrimaryCover L cover C L' hC hL).loss = L' := rfl

/-- Registered grid spectrum for the two-scale cross forcing `L.forcing U P U 1`
using the union palette `palette(U) ∪ palette(P)` on each native grid cell.
No `L.uses P (L.forcing U U U 0)` assumption is needed because `P` carries its own
primary cover `coverP`. -/
def twoScaleCrossSpectrum
    (L : Site) (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (origin i) mesh x) ⊆ box)
    (U P : Weight) (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P) :
    RegisteredGridSpectrum L U P U 1 (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) where
  origin := fun c => c.val.1
  palette := fun c =>
    let o := c.val.1
    let sec := nativeGridPaletteWindow L origin mesh o c.val.2
    fourierCellPrimaryPalette L U coverU o sec ∪ fourierCellPrimaryPalette L P coverP o sec
  body := fun c =>
    physicalGridSourceBody L.atlas L.center L.scale origin mesh c.val.1 c.val.2
  partition := physicalGridPartition L.atlas L.center L.scale origin mesh box enough
  support := by
    intro c y hy u v
    let o := c.val.1
    let sec := nativeGridPaletteWindow L origin mesh o c.val.2
    let palU := fourierCellPrimaryPalette L U coverU o sec
    let palP := fourierCellPrimaryPalette L P coverP o sec
    let pal := palU ∪ palP
    have hySec : y ∈ sec := (nativeGridPaletteWindow_spec L origin mesh o c.val.2).2.2 hy
    have hU : ∀ a, (L.chart o).symm y ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) →
        U.label a ∈ integerPrimaryWords pal 1 := by
      intro a hact
      have hbody : (L.chart o).symm y ∈ (L.chart (coverU.source a)).symm '' coverU.body a :=
        hact.elim (fun h => coverU.realBody a h) (fun h => coverU.imagBody a h)
      have hmem : coverU.primary a ∈ palU :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hySec, hbody⟩, rfl⟩
      exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pal _).2
        (Or.inr ⟨coverU.primary a, Finset.mem_union_left palP hmem, coverU.label a⟩))
    have hP : ∀ a, (L.chart o).symm y ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
        P.label a ∈ integerPrimaryWords pal 1 := by
      intro a hact
      have hbody : (L.chart o).symm y ∈ (L.chart (coverP.source a)).symm '' coverP.body a :=
        hact.elim (fun h => coverP.realBody a h) (fun h => coverP.imagBody a h)
      have hmem : coverP.primary a ∈ palP :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hySec, hbody⟩, rfl⟩
      exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pal _).2
        (Or.inr ⟨coverP.primary a, Finset.mem_union_right palU hmem, coverP.label a⟩))
    let ka := U.carriers (L.phase o) (L.wavelength o)
    let kb := P.carriers (L.phase o) (L.wavelength o)
    have velU := fun d => grid_velocities L U pal 1 o y hU d
    have velP := fun d => grid_velocities L P pal 1 o y hP d
    have h12 := physicalGram_integerTableOn ka kb pal 1 1 (L.chart o) y u v (velU u) (velP v)
    have h21 := physicalGram_integerTableOn kb ka pal 1 1 (L.chart o) y u v (velP u) (velU v)
    have hsum : IntegerTableOn pal 2
        (-(physicalGramCoefficients ka kb (L.chart o) y u v +
          physicalGramCoefficients kb ka (L.chart o) y u v)) :=
      (h12.add h21).neg
    intro w hw
    exact hsum w (fun hw2 => hw (integerPrimaryWords_succ_subset pal hw2))
  carries := by
    intro c x hx
    have hlive : x ∈ tsupport (physicalGridMask L.atlas L.center L.scale origin mesh c.val.1 c.val.2) :=
      subset_tsupport _ hx
    exact ⟨L.atlas.subordinate c.val.1
      (physicalGridMask_tsupport L.atlas L.center L.scale origin mesh _ _ hlive), x, hlive, rfl⟩

theorem twoScaleCrossSpectrum_spec
    (L : Site) (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (origin i) mesh x) ⊆ box)
    (U P : Weight) (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let G := twoScaleCrossSpectrum L origin mesh box enough U P coverU coverP
    Injective (fun c : Cuts => (G.origin c, c.val.2)) ∧
    (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
    ∀ c, G.body c = L.chart (G.origin c) '' tsupport (G.partition c) ∧
      G.body c = physicalGridSourceBody L.atlas L.center L.scale origin mesh (G.origin c) c.val.2 ∧
      (G.partition c : M → ℝ) =
        physicalGridMask L.atlas L.center L.scale origin mesh (G.origin c) c.val.2 ∧
      G.labels c = selectedReturnWordSet (G.palette c) 3 (G.body c) (L.forcing U P U 1 (G.origin c)) := by
  intro Cuts G
  exact ⟨fun _ _ h => Subtype.ext h,
    (physicalGridPartition_spec L.atlas L.center L.scale origin mesh box enough).2.2.1,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Combine pointwise room palette bounds for `U` and `P` into a single `roomPaletteBound`
for `twoScaleCrossSpectrum` under the enlarged cover `enlargePrimaryCover`. -/
theorem twoScaleCross_roomPaletteBound
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
      gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
    (U P : Weight)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (CU CP LU LP : ℝ≥0)
    (hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U coverU t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PU)
    (hroomP : ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) P coverP t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PP)
    {C L' : ℝ≥0} (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCsum : CU + CP ≤ C) (hLU' : LU ≤ L') (hLP' : LP ≤ L') :
    roomPaletteBound site phase wave
      (twoScaleCrossSpectrum (site.withMaterialPhases phase wave) origin mesh box enough U P coverU coverP)
      (enlargePrimaryCover (site.withMaterialPhases phase wave) coverU C L' hCU hLU) := by
  intro x
  obtain ⟨PU, hPUcard, hPUsub⟩ := hroomU x
  obtain ⟨PP, hPPcard, hPPsub⟩ := hroomP x
  refine ⟨PU ∪ PP, ?_, ?_⟩
  · have hcard : ((PU ∪ PP).card : ℝ) ≤ (PU.card : ℝ) + (PP.card : ℝ) := by
      exact_mod_cast Finset.card_union_le PU PP
    have hpowU : site.amplitude ^ (-(LU : ℝ)) ≤ site.amplitude ^ (-(L' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (neg_le_neg (by exact_mod_cast hLU'))
    have hpowP : site.amplitude ^ (-(LP : ℝ)) ≤ site.amplitude ^ (-(L' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (neg_le_neg (by exact_mod_cast hLP'))
    have hCsumR : (CU : ℝ) + (CP : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCsum
    calc
      ((PU ∪ PP).card : ℝ)
        ≤ (PU.card : ℝ) + (PP.card : ℝ) := hcard
      _ ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) + (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) :=
          add_le_add hPUcard hPPcard
      _ ≤ (CU : ℝ) * site.amplitude ^ (-(L' : ℝ)) + (CP : ℝ) * site.amplitude ^ (-(L' : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpowU CU.property)
            (mul_le_mul_of_nonneg_left hpowP CP.property)
      _ = ((CU : ℝ) + (CP : ℝ)) * site.amplitude ^ (-(L' : ℝ)) := by ring
      _ ≤ (C : ℝ) * site.amplitude ^ (-(L' : ℝ)) :=
          mul_le_mul_of_nonneg_right hCsumR (Real.rpow_nonneg site.positive.le _)
  · intro t ht
    exact Finset.union_subset_union (hPUsub t ht) (hPPsub t ht)

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
/-- When `U` carries strictly left-register primary labels with zero mean and `P` carries
strictly right-register primary labels with zero mean, the cross forcing `L.forcing U P U 1`
vanishes at every frequency `m` that either has `m.support.card ≤ 1`, or has no left
coordinate, or has no right coordinate. -/
theorem twoScaleCross_forcing_zero_of_not_mixed
    (L : Site) (U P : Weight)
    (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j, coverP.primary b = Sum.inr j)
    (o : «ι») (u v y : X) (m : Reg →₀ ℤ)
    (hbad : m.support.card ≤ 1 ∨ (∀ k, m (Sum.inl k) = 0) ∨ (∀ j, m (Sum.inr j) = 0)) :
    (L.forcing U P U 1 o u v y).1 m = 0 ∧ (L.forcing U P U 1 o u v y).2 m = 0 := by
  let ka := U.carriers (L.phase o) (L.wavelength o)
  let kb := P.carriers (L.phase o) (L.wavelength o)
  have hmissLR : ∀ a b,
      realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label (L.phase o) (L.wavelength o))
        (L.chart o) y u a ≠ 0 →
      realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label (L.phase o) (L.wavelength o))
        (L.chart o) y v b ≠ 0 →
      m ≠ ka.slotLabel a - kb.slotLabel b ∧ m ≠ ka.slotLabel a + kb.slotLabel b := by
    intro a b ha hb
    cases a with
    | none => exact (ha (realVelocityCoefficients_none_of_zero_mean _ hzeroU (L.chart o) y u)).elim
    | some a =>
      cases b with
      | none => exact (hb (realVelocityCoefficients_none_of_zero_mean _ hzeroP (L.chart o) y v)).elim
      | some b =>
        obtain ⟨k, hk⟩ := hleftU a
        obtain ⟨j', hj⟩ := hrightP b
        have hka : ka.slotLabel (some a) = U.label a := rfl
        have hkb : kb.slotLabel (some b) = P.label b := rfl
        have hl : ka.slotLabel (some a) = Finsupp.single (Sum.inl k) 1 ∨
            ka.slotLabel (some a) = Finsupp.single (Sum.inl k) (-1) := by
          rw [hka, ← hk]
          exact coverU.label a
        have hr : kb.slotLabel (some b) = Finsupp.single (Sum.inr j') 1 ∨
            kb.slotLabel (some b) = Finsupp.single (Sum.inr j') (-1) := by
          rw [hkb, ← hj]
          exact coverP.label b
        obtain ⟨⟨hdL, hdR⟩, ⟨hsL, hsR⟩⟩ := primary_pair_left_right_nonzero hl hr
        constructor
        · intro heq
          subst heq
          rcases hbad with hcard | hnoL | hnoR
          · exact Nat.not_succ_le_self 1 ((support_card_ge_two_of_left_right hdL hdR).trans hcard)
          · exact hdL (hnoL k)
          · exact hdR (hnoR j')
        · intro heq
          subst heq
          rcases hbad with hcard | hnoL | hnoR
          · exact Nat.not_succ_le_self 1 ((support_card_ge_two_of_left_right hsL hsR).trans hcard)
          · exact hsL (hnoL k)
          · exact hsR (hnoR j')
  have hmissRL : ∀ b a,
      realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label (L.phase o) (L.wavelength o))
        (L.chart o) y u b ≠ 0 →
      realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label (L.phase o) (L.wavelength o))
        (L.chart o) y v a ≠ 0 →
      m ≠ kb.slotLabel b - ka.slotLabel a ∧ m ≠ kb.slotLabel b + ka.slotLabel a := by
    intro b a hb ha
    cases b with
    | none => exact (hb (realVelocityCoefficients_none_of_zero_mean _ hzeroP (L.chart o) y u)).elim
    | some b =>
      cases a with
      | none => exact (ha (realVelocityCoefficients_none_of_zero_mean _ hzeroU (L.chart o) y v)).elim
      | some a =>
        obtain ⟨k, hk⟩ := hleftU a
        obtain ⟨j', hj⟩ := hrightP b
        have hka : ka.slotLabel (some a) = U.label a := rfl
        have hkb : kb.slotLabel (some b) = P.label b := rfl
        have hl : ka.slotLabel (some a) = Finsupp.single (Sum.inl k) 1 ∨
            ka.slotLabel (some a) = Finsupp.single (Sum.inl k) (-1) := by
          rw [hka, ← hk]
          exact coverU.label a
        have hr : kb.slotLabel (some b) = Finsupp.single (Sum.inr j') 1 ∨
            kb.slotLabel (some b) = Finsupp.single (Sum.inr j') (-1) := by
          rw [hkb, ← hj]
          exact coverP.label b
        obtain ⟨⟨hdL, hdR⟩, ⟨hsL, hsR⟩⟩ := primary_pair_left_right_nonzero hl hr
        have hsub : kb.slotLabel (some b) - ka.slotLabel (some a) =
            -(ka.slotLabel (some a) - kb.slotLabel (some b)) := by abel
        have hadd : kb.slotLabel (some b) + ka.slotLabel (some a) =
            ka.slotLabel (some a) + kb.slotLabel (some b) := add_comm _ _
        constructor
        · intro heq
          rw [heq, hsub] at hbad
          rcases hbad with hcard | hnoL | hnoR
          · rw [Finsupp.support_neg] at hcard
            exact Nat.not_succ_le_self 1 ((support_card_ge_two_of_left_right hdL hdR).trans hcard)
          · exact hdL (neg_eq_zero.mp (hnoL k))
          · exact hdR (neg_eq_zero.mp (hnoR j'))
        · intro heq
          rw [heq, hadd] at hbad
          rcases hbad with hcard | hnoL | hnoR
          · exact Nat.not_succ_le_self 1 ((support_card_ge_two_of_left_right hsL hsR).trans hcard)
          · exact hsL (hnoL k)
          · exact hsR (hnoR j')
  have h1 := physicalGram_zero_of_no_resonance ka kb (L.chart o) y u v m hmissLR
  have h2 := physicalGram_zero_of_no_resonance kb ka (L.chart o) y u v m hmissRL
  change (-((physicalGramCoefficients ka kb (L.chart o) y u v).1 +
      (physicalGramCoefficients kb ka (L.chart o) y u v).1)) m = 0 ∧
    (-((physicalGramCoefficients ka kb (L.chart o) y u v).2 +
      (physicalGramCoefficients kb ka (L.chart o) y u v).2)) m = 0
  simp [h1.1, h1.2, h2.1, h2.2]

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
/-- Every selected word of the disjoint-register cross forcing has at least two supporting
letters, including at least one left-register letter and at least one right-register letter. -/
theorem twoScaleCross_selected_labels
    (L : Site) (U P : Weight)
    (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j, coverP.primary b = Sum.inr j)
    (o : «ι») (Q : Finset Reg) (O : Set X) {m : Reg →₀ ℤ}
    (hm : m ∈ selectedReturnWordSet Q 3 O (L.forcing U P U 1 o)) :
    2 ≤ m.support.card ∧ (∃ k, m (Sum.inl k) ≠ 0) ∧ (∃ j, m (Sum.inr j) ≠ 0) := by
  obtain ⟨_, _, _, y, _, u, v, hnz⟩ := selectedReturnWordSet_spec hm
  have hpresent := (foldedIntegerSource_ne_zero_iff _ _).1 hnz
  have hkill : ∀ (hbad : m.support.card ≤ 1 ∨ (∀ k, m (Sum.inl k) = 0) ∨ (∀ j, m (Sum.inr j) = 0)), False := by
    intro hbad
    have hbadNeg : (-m).support.card ≤ 1 ∨ (∀ k, (-m) (Sum.inl k) = 0) ∨ (∀ j, (-m) (Sum.inr j) = 0) := by
      rcases hbad with h1 | h2 | h3
      · exact Or.inl (by simpa [Finsupp.support_neg] using h1)
      · exact Or.inr (Or.inl (fun k => by simp [h2 k]))
      · exact Or.inr (Or.inr (fun j => by simp [h3 j]))
    have hp := twoScaleCross_forcing_zero_of_not_mixed L U P coverU coverP hzeroU hzeroP hleftU hrightP o u v y m hbad
    have hn := twoScaleCross_forcing_zero_of_not_mixed L U P coverU coverP hzeroU hzeroP hleftU hrightP o u v y (-m) hbadNeg
    simp [hp.1, hp.2, hn.1, hn.2] at hpresent
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    exact hkill (Or.inl (by omega))
  · by_contra hnoL
    exact hkill (Or.inr (Or.inl fun k => not_not.mp fun hk => hnoL ⟨k, hk⟩))
  · by_contra hnoR
    exact hkill (Or.inr (Or.inr fun j' => not_not.mp fun hj => hnoR ⟨j', hj⟩))

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
/-- Exact zero formal mean of the two-scale cross forcing `L.forcing U P U 1`. -/
theorem twoScaleCross_formalMean_zero
    (L : Site) (U P : Weight)
    (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j')
    (b : «ι») (u v z : X) :
    (mixedChartLift L U P U 1).formalMean b (L.chart b) u v z = 0 := by
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := P.carriers (L.phase b) (L.wavelength b)
  have hz := twoScaleCross_forcing_zero_of_not_mixed L U P coverU coverP hzeroU hzeroP hleftU hrightP
    b u v z 0 (Or.inl (by simp))
  change -((physicalGramCoefficients ka kb (L.chart b) z u v).1 0 +
    (physicalGramCoefficients kb ka (L.chart b) z u v).1 0) = 0
  have hz1 : (-((physicalGramCoefficients ka kb (L.chart b) z u v).1 +
      (physicalGramCoefficients kb ka (L.chart b) z u v).1)) 0 = 0 := hz.1
  simpa only [Finsupp.neg_apply, Finsupp.add_apply] using hz1

end CoverAndSpectrum

section StageSolve

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "Site" => MixedPhysicalSite Reg «ι» n M

/-- Empty (`count = 0`) `MaterialGridMeanData` for the two-scale cross stage `i = 1`
with `(U, P, U)`. -/
def twoScaleCross_zero_mean_data
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U P : Weight)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j') :
    MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1 := by
  let means : Fin 0 → QuarticMeanField n M := fun a => Fin.elim0 a
  have hfield : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by
    simp [finiteNormalMean]
  have hformal := twoScaleCross_formalMean_zero (site.withMaterialPhases phase wave) U P
    coverU coverP hzeroU hzeroP hleftU hrightP
  have hzeroJet (z : X) (k : ℕ) :
      Nonempty (QuarticComponentJet (fun _ : X => (0 : ℝ)) z k (site.withMaterialPhases phase wave).δ 0) := by
    refine ⟨⟨univ, isOpen_univ, mem_univ _, contDiffWithinAt_const, ?_⟩⟩
    cases k with
    | zero => simp
    | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
  refine { count := 0, summands := means, value := fun _ _ => 0, error := fun _ _ _ => 0,
           movement := ?_, remaining := ?_, paidPosition := ?_, paidError := ?_, jets := ?_ }
  · intro a z _
    rw [hfield]
    have hfree : meanObservationPrice (fun _ : X => (0 : Y)) z
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1)
        (site.withMaterialPhases phase wave).δ = 0 := by
      simp [meanObservationPrice]
    simpa only [Function.comp_def, Pi.zero_apply] using hfree.le
  · intro a z _ k _ u v
    refine ⟨univ, (fun t => Fin.elim0 t), (fun _ => (0 : ℝ)), 0, 0,
      isOpen_univ, mem_univ _, ?_, by simp, ?_, ?_⟩
    · intro t
      exact Fin.elim0 t
    · simpa only [hformal, sub_zero] using hzeroJet z k
    · simpa using hzeroJet z k
  · intro a z _
    simp only [mul_zero]
    exact mul_nonneg (cost.meanMovement 1).property
      (mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro a z _ k _
    simp only [mul_zero]
    exact mul_nonneg (cost.meanError 1).property (Real.rpow_nonneg site.positive.le _)
  · intro l _ a z _
    refine ⟨fun _ => (0 : ℝ), ⟨by simp, ?_⟩, ?_⟩
    · simp only [Finset.sum_const_zero]
      exact (cost.mean l).value_nonneg site.positive.le
        (Real.rpow_nonneg site.positive.le _) _ (l.val + 1)
    · intro t
      exact Fin.elim0 t

omit [CompactSpace M] in
@[simp] theorem twoScaleCross_zero_mean_data_count
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U P : Weight)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j') :
    (twoScaleCross_zero_mean_data (q := q) j β basis site phase wave r m₀ rawRates cost
      U P coverU coverP hzeroU hzeroP hleftU hrightP).count = 0 := rfl

private lemma historyFineReturnBook_zero (K : NativeGridSeedCosts) (t : Fin 2) :
    historyFineReturnBook K t 0 = K := by
  cases K with
  | mk primary primaryCount mask det mean chart meanMovement meanError =>
    simp only [historyFineReturnBook, NativeGridSeedCosts.mk.injEq, true_and, and_true]
    funext a
    by_cases h : a = t
    · subst h
      cases mean a
      simp
    · simp [h]

private lemma cross_zero_harmonic_book_eq
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let depth := nativeGridFeedbackDepth n r
    let rates := fun a : Fin 3 => (rawRates a).buffered
    let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let cuts := nativeGridCountRate «ι» n
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m₀ depth rates prices cuts
    let offer := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rates 1) (quarticFeedbackBase m₀ depth 1) depth (prices.det 1)
    let src := (book.1 1).positiveRate
    let singleCount := historyFineCellRate «ι» n prices.primaryCount
    let rate := historyFineSingleRate src (quarticFeedbackBase m₀ depth 1) 0 0
    let many := mixedActiveSeedRate 3 prices.primaryCount (ForcingSeedRate.fixed cuts) (src.times offer.2)
    let fee := (cost.mean 1).plus ((ForcingSeedRate.fixed (prices.chart 1)).times
      ((singleCount.times rate).plus many))
    book.2 2 = fee := by
  intro depth rates prices cuts book offer src singleCount rate many fee
  have hbook := history_fine_return_book (q := q) j β basis atlas win r m₀ rawRates cost 1 singleCount rate
  have hcoeff : prices.chart 1 * (singleCount.times rate).coefficient = 0 := by
    change prices.chart 1 * (singleCount.coefficient * (src.coefficient *
      (8 * 2 ^ (quarticFeedbackBase m₀ depth 1 + 2) * (0 : ℝ≥0)))) = 0
    simp
  have hloss : (singleCount.times rate).loss ≤ max (cost.mean 1).loss many.loss := by
    refine le_trans ?_ (le_max_right _ _)
    change (0 + prices.primaryCount.loss) + (src.loss + 0) ≤
      (0 + ((3 : ℕ) : ℝ≥0) * prices.primaryCount.loss) + (src.loss + offer.2.loss)
    rw [zero_add, zero_add, add_zero]
    have hpc : prices.primaryCount.loss ≤ ((3 : ℕ) : ℝ≥0) * prices.primaryCount.loss := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ≥0) ≤ ((3 : ℕ) : ℝ≥0) by norm_num)
        prices.primaryCount.loss.property
    exact add_le_add hpc (le_add_of_nonneg_right offer.2.loss.property)
  have heq := hbook.2.2.2 hloss
  rw [hcoeff, historyFineReturnBook_zero] at heq
  exact heq

/-- Pre-state amplitude entry gate for the two-scale stage-2 cross response `R`,
quantified strictly before the reached state, site, phase table, grid box, and fields. -/
theorem exists_twoScaleCross_entry_limit
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernel : MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) (fraction : Pos) :
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates cost
    let amount := historyFineWeightQuote (q := q) j β basis atlas win r m₀ rawRates cost
    let cap := max 1 amount
    ∃ limit : Pos,
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates cost fraction ∧
      amount ≤ cap ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        ∀ mesh : Pos, (mesh : ℝ) = Real.sqrt (h ^ blockExponent r) →
          (mesh : ℝ) ≤ 1 ∧
          2 * materialGridRadius n mesh ≤ atlas.radius ∧
          (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r + 2 * par.β →
            Real.sqrt (h ^ x) ≤ (mesh : ℝ)) ∧
          ∀ Δ : ℝ, h ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
            materialGridRadius n mesh ≤
              (commonMaterialSpectralFraction
                (fun _ : Fin 3 => kernel.spectralFraction j β basis (rawRates 1)) : ℝ) * Δ) := by
  intro par amount cap
  let uOne : Pos := ⟨1, one_pos⟩
  obtain ⟨limGate, hEc, _, _, hAc, _, _, hGate⟩ :=
    history_fine_return_gate (q := q) j β basis atlas win r m₀ rawRates cost cost cost fraction uOne
  let frac : Pos := commonMaterialSpectralFraction
    (fun _ : Fin 3 => kernel.spectralFraction j β basis (rawRates 1))
  let charge : Pos := commonMaterialDeterminantPrice cost.determinant
  obtain ⟨limMesh, hMesh⟩ := history_mixed_mesh par ⟨atlas.radius, atlas.radius_pos⟩ frac charge
  let lim : Pos := ⟨min (limGate : ℝ) (limMesh : ℝ), lt_min limGate.property limMesh.property⟩
  have hleGate : (lim : ℝ) ≤ (limGate : ℝ) := min_le_left _ _
  have hleMesh : (lim : ℝ) ≤ (limMesh : ℝ) := min_le_right _ _
  have hcapEq : max 1 (max amount (max amount amount)) = cap := by
    simp [cap, max_self]
  refine ⟨lim, hleGate.trans hEc, le_max_right 1 amount, ?_, ?_⟩
  · intro h hp hle coeff gain hcoeff hgain
    exact hGate h hp (hle.trans hleGate) coeff gain (hcapEq.symm ▸ hcoeff) hgain
  · intro h hp hle mesh hmesh
    exact hMesh h hp (hle.trans hleMesh) mesh hmesh

end StageSolve

section CrossStage

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)

local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "bookₛ" =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ cutsₛ)
local notation "parₛ" =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates cost)
local notation "fineₛ" => (blockExponent r + 2 * (parₛ).β)
local notation "tauₛ" => ((parₛ).β + (parₛ).η)

set_option linter.constructorNameAsVariable false in
private lemma twoScaleCross_blanks_of_carrier
    (raw1 : MixedInverseRates) (kernel : MaterialGridKernelCosts)
    (stable : MaterialGridKernelCosts.rates basis raw1 = raw1)
    (par : PhysicalFeedbackParameters n r) (N : ℕ)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U P : Weight)
    (coverU : MixedPrimaryCover (live) U) (coverP : MixedPrimaryCover (live) P)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (hdetRadius : ∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun _ : Fin 3 => kernel.spectralFraction j β basis raw1) : ℝ) * Δ)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det 1 : ℝ))
    {high : ℕ} (hOrder : N ≤ high)
    (hcarrier : ∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) mesh idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
      let sec := nativeGridPaletteWindow (live) origin mesh o idx
      let pal := fourierCellPrimaryPalette (live) U coverU o sec ∪
        fourierCellPrimaryPalette (live) P coverP o sec
      closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 3 mask ((live).forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis raw1 kernel high o l z
        (materialGridRadius n mesh) (blockExponent r + 2 * par.β)
        (materialCenterReserve site.amplitude par.detLoss fee))) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let G := twoScaleCrossSpectrum (live) origin mesh box enough U P coverU coverP
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cuts → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord (live) G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        (((live).chart (G.origin (mixedGridCell G.labels a))).symm y)
      raw1.buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = blockExponent r + 2 * par.β ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det 1 : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro Cuts G keep
  have hspec := twoScaleCrossSpectrum_spec (live) origin mesh box enough U P coverU coverP
  have hwords := history_fine_words (q := q) G j β basis
    (fun _ => raw1) (fun _ => kernel) cost par origin mesh (fun c => c.val.2)
    (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
    hcarry hcollar hdetRadius hOrder
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det 1 : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hraw := hwords (by
    intro a ha hseen
    have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
    exact hcarrier (G.origin (mixedGridCell G.labels a)) (mixedGridCell G.labels a).val.2
      hseen (mixedGridLabel G.labels a) hsel ha)
  rcases hraw with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha => ?_⟩
    have hrow := hshape a ha
    refine ⟨?_, hrow.2⟩
    have h1 := hrow.1
    rw [stable] at h1
    exact h1

set_option linter.constructorNameAsVariable false in
/-- **Same-state producer for the two-scale cross response `R` solving `-2 G(dX, dP)`.**
Given `X` on `Sum.inl` and `P` on `Sum.inr` (both zero-mean with primary covers and room
palette bounds fitting `cost.primaryCount`), velocity windows `velocity X 0` and
`velocity P 1` at fine width `meshFine`, and mixed carrier sources on `twoScaleCrossSpectrum`,
produces `A : RegisteredSplitStage ... X P X 1 Cuts` whose output `R := A.output` has:
- `R.weight.mean = 0`,
- `HasSomeRightLabel R` and `∀ a, 2 ≤ (R.label a).support.card`,
- `R.hasLetterOrder 3`,
- `(live).uses R ((live).forcing X P X 1)`,
- `HistoryFineReceipts ... A`, and
- **`observedVelocityWindow R` at fine width `meshFine` and exact book rate `(bookₛ).2 2`
  for stage 3 (`k = 2`)** — with ZERO single-letter harmonic obligation and ZERO book change! -/
theorem exists_twoScale_cross_response_stage
    (kernel : MaterialGridKernelCosts)
    (stable : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (hmove : (cost.meanMovement 1 : ℝ) ≤ 3) (hlast : (cost.meanError 1 : ℝ) ≤ 3)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U P : Weight)
    (coverU : MixedPrimaryCover (live) U) (coverP : MixedPrimaryCover (live) P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j')
    (CU CP LU LP C L' : ℝ≥0)
    (hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (live) U coverU t.val.1
          (nativeGridPaletteWindow (live) origin mesh t.val.1 t.val.2) ⊆ PU)
    (hroomP : ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (live) P coverP t.val.1
          (nativeGridPaletteWindow (live) origin mesh t.val.1 t.val.2) ⊆ PP)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCsum : CU + CP ≤ C) (hLU' : LU ≤ L') (hLP' : LP ≤ L')
    (hmany : C ≤ cost.primaryCount.coefficient)
    {cap : ℝ} (fraction : Pos)
    (hpaid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det 1 : ℝ))
    {high : ℕ} (hOrder : quarticFeedbackSourceOrder m₀ depthₛ 1 ≤ high) :
    let par := parₛ
    let bk := bookₛ
    let fine := blockExponent r + 2 * par.β
    let τ := par.β + par.η
    let vFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let G := twoScaleCrossSpectrum (live) origin mesh box enough U P coverU coverP
    (L' : ℝ) ≤ (cost.primaryCount.loss : ℝ) * τ →
    historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates cost ≤ cap →
    site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates cost fraction →
    site.exponent = fine →
    Real.sqrt (site.amplitude ^ fine) ≤ (mesh : ℝ) →
    (∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun _ : Fin 3 => kernel.spectralFraction j β basis (rawRates 1)) : ℝ) * Δ) →
    (∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) mesh idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
      let sec := nativeGridPaletteWindow (live) origin mesh o idx
      let pal := fourierCellPrimaryPalette (live) U coverU o sec ∪
        fourierCellPrimaryPalette (live) P coverP o sec
      closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 3 mask ((live).forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 1) kernel high o l z
        (materialGridRadius n mesh) fine (materialCenterReserve site.amplitude par.detLoss fee))) →
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        vFine (bk.2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        vFine (bk.2 1) τ 1 z) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1 Cuts,
      A.spectrum = G ∧
      A.output.weight.mean = 0 ∧
      HasSomeRightLabel A.output ∧
      (∀ a, 2 ≤ (A.output.label a).support.card) ∧
      A.output.hasLetterOrder 3 ∧
      (live).uses A.output ((live).forcing U P U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A ∧
      ∀ b z, z ∈ site.obs b →
        (live).observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ 2)
          vFine (bk.2 2) τ 2 z := by
  intro par bk fine τ vFine Cuts G hloss hfits hsmall hwidth hfitsFine hdetRadius hcarrier hvelU hvelP
  have hspec := twoScaleCrossSpectrum_spec (live) origin mesh box enough U P coverU coverP
  let coverXP := enlargePrimaryCover (live) coverU C L' hCU hLU
  have hrooms : roomPaletteBound site phase wave G coverXP :=
    twoScaleCross_roomPaletteBound site phase wave origin mesh box enough U P coverU coverP
      CU CP LU LP hroomU hroomP hCU hLU hCsum hLU' hLP'
  have hallGeTwo : ∀ a : Fin G.count,
      2 ≤ (mixedGridLabel G.labels a).support.card ∧
      (∃ k, mixedGridLabel G.labels a (Sum.inl k) ≠ 0) ∧
      (∃ j', mixedGridLabel G.labels a (Sum.inr j') ≠ 0) := by
    intro a
    have hmem : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    exact twoScaleCross_selected_labels (live) U P coverU coverP hzeroU hzeroP hleftU hrightP
      (G.origin (mixedGridCell G.labels a)) (G.palette (mixedGridCell G.labels a))
      (G.body (mixedGridCell G.labels a)) hmem
  have hnoSingle : ∀ a : Fin G.count, ¬ ((mixedGridLabel G.labels a).support.card ≤ 1) :=
    fun a hle => Nat.not_succ_le_self 1 ((hallGeTwo a).1.trans hle)
  let mean0 := twoScaleCross_zero_mean_data (q := q) j β basis site phase wave r m₀ rawRates cost
    U P coverU coverP hzeroU hzeroP hleftU hrightP
  let dummyHarm : QuarticComponentData n «ι» G.count :=
    { wavelength := fun _ => 1
      carrier := fun _ _ _ => 0
      principal := fun _ _ _ _ _ => 0
      meanValue := fun _ _ => 0
      packetValue := fun _ _ _ => 0
      meanError := fun _ _ _ => 0
      packetError := fun _ _ _ _ => 0 }
  let dummyMode : Fin G.count → QuarticModeField n M :=
    fun _ => { realField := 0, imagField := 0, realSmooth := contMDiff_const }
  have hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads dummyHarm a ∧
      dummyHarm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ 1) a (dummyMode a) :=
    fun a ha => False.elim (hnoSingle a ha)
  have hfiltEmpty : Finset.univ.filter (fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hnoSingle a (Finset.mem_filter.mp ha).2
  have hone : quarticModeBill (live) (1 : Fin 3).succ (quarticFeedbackBase m₀ depthₛ 1) dummyHarm
      (fun a => (mixedGridLabel G.labels a).support.card ≤ 1) := by
    intro b z _
    constructor
    · rw [hfiltEmpty, Finset.sum_empty, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
    · intro k _
      rw [hfiltEmpty, Finset.sum_empty, mul_zero]
      exact Real.rpow_nonneg site.positive.le _
  have hblanks := twoScaleCross_blanks_of_carrier (q := q) j β basis site phase wave r cost
    (rawRates 1) kernel stable par (quarticFeedbackSourceOrder m₀ depthₛ 1)
    origin mesh box enough U P coverU coverP hcarry hcollar hdetRadius hfee hdetCharge
    hOrder hcarrier
  obtain ⟨A, hAspec, hAmean, hAord, _, hAuses, _, _, hAreceipts⟩ :=
    history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates cost
      mean0 hmove hlast dummyHarm dummyMode hsingle hone coverXP (Or.inr hrooms)
      hmany hloss (cap := cap) (u := 1) le_rfl hpaid hfits hwidth fraction hsmall
      hspec.2.1 origin mesh (fun c => c.val.2)
      (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks hvelU (fun _ => hvelP) (fun h => by omega)
  have hAmeanZero : A.output.weight.mean = 0 := by
    have hzero : ∀ (M' : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1),
        M' = mean0 → (finiteNormalMean Finset.univ M'.summands).field = 0 := by
      rintro M' rfl
      simp [mean0, twoScaleCross_zero_mean_data, finiteNormalMean]
    exact hzero A.mean hAmean
  have hAlabels : ∀ a : Fin A.output.weight.count,
      2 ≤ (A.output.label a).support.card ∧
      (∃ k, A.output.label a (Sum.inl k) ≠ 0) ∧
      (∃ j', A.output.label a (Sum.inr j') ≠ 0) := by
    intro a
    change 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card ∧ _
    have hmem : mixedGridLabel A.spectrum.labels a ∈
        A.spectrum.labels (mixedGridCell A.spectrum.labels a) :=
      (mixedGridIndex A.spectrum.labels a).2.property
    exact twoScaleCross_selected_labels (live) U P coverU coverP hzeroU hzeroP hleftU hrightP
      (A.spectrum.origin (mixedGridCell A.spectrum.labels a))
      (A.spectrum.palette (mixedGridCell A.spectrum.labels a))
      (A.spectrum.body (mixedGridCell A.spectrum.labels a)) hmem
  have hAharm : HistoryHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost
      (t := (1 : Fin 2)) A origin mesh (fun c : Cuts => c.val.2) 0 0 := by
    intro a ha
    exact False.elim (Nat.not_succ_le_self 1 ((hAlabels a).1.trans ha))
  have hread := history_fine_return_read (q := q) j β basis site phase wave r m₀ rawRates cost
    (t := (1 : Fin 2)) A hAreceipts coverXP
    (by rw [hAspec]; exact hrooms)
    (by rw [hAspec]; exact hspec.2.1)
    hmany hloss origin mesh (fun c => c.val.2)
    (by rw [hAspec]; exact hspec.1)
    (by rw [hAspec]; exact fun c => (hspec.2.2 c).1)
    hwidth 0 0 hAharm
  have hbookEq := cross_zero_harmonic_book_eq (q := q) j β basis site.atlas winₛ r m₀ rawRates cost
  refine ⟨A, hAspec, hAmeanZero, fun a => (hAlabels a).2.2, fun a => (hAlabels a).1,
    hAord, hAuses (fun a ha => False.elim (hnoSingle a ha)), hAreceipts, ?_⟩
  intro b z hz
  have hw := hread 2 (by decide) b z hz
  exact hbookEq.symm ▸ hw

end CrossStage

#print axioms enlargePrimaryCover
#print axioms twoScaleCrossSpectrum
#print axioms twoScaleCross_roomPaletteBound
#print axioms twoScaleCross_forcing_zero_of_not_mixed
#print axioms twoScaleCross_selected_labels
#print axioms twoScaleCross_formalMean_zero
#print axioms twoScaleCross_zero_mean_data
#print axioms exists_twoScaleCross_entry_limit
#print axioms exists_twoScale_cross_response_stage

end CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
