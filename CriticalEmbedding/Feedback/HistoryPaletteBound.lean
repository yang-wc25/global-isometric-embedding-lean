import CriticalEmbedding.Feedback.HistoryPaletteCount
import CriticalEmbedding.Feedback.HistoryPaletteMotion
import CriticalEmbedding.Feedback.HistoryMixedSpectrum

/-! # The common palette of the selected split stage

For a fixed observation take all retained addresses used by any
incident open palette. Their original lattice indices are distinct
after recording the room, layer, sheet and slot. Count this union
once at the same price as the primary cover.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Endpoint Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

variable {n stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_palette_bound (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels) :
    ∃ limit : Pos, ∀ (base : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ),
    base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit:ℝ) →
    (∀ o, tsupport (base.atlas.part o) ⊆ base.window o) →
    let site := base.withMaterialPhases phase wave
    let h := base.amplitude
    let e := blockExponent stage
    ∀ (w : Pos), (w:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ {Room Test : Type*} [Fintype Room] [Fintype Test],
    ∀ (owner : Room → L) (center : Room → X) (overlap : ℕ),
    (∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w:ℝ))).card ≤ overlap) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
      (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    ∀ step : Fin levels → Pos,
    let d := fun t : Fin levels => bandWidth par levels h (t.val+1)
    (∀ t, (step t:ℝ) = d t*h^par.β) →
    ∀ (dv : Test → ℕ) (power : Test → Pos),
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    let count := samplingGridCountRate n ((levels*roomCap)*maxSheet*maxSlot) 2 dv power
    ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U)
      (ix : Fin U.weight.count ↪ (Σ t, HistoryLayerLabels K compact sheets slots (step t))),
    let room := fun j => (ix j).2.1
    let point := fun j => physicalLatticeSite (step (ix j).1:ℝ) (ix j).2.2.2.1.val
    cover.countRate = count.coefficient → (cover.loss:ℝ) = (count.loss:ℝ)*(par.β+par.η) →
    (∀ j, point j ∈ closedBall (center (room j)) (4*(w:ℝ)) ∧
      ∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
        x ∈ site.window (owner (room j)) ∧
        ‖site.chart (owner (room j)) x-point j‖ ≤ d (ix j).1*(2/h^par.β)) →
    ∀ [DecidableEq L] (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
        gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
      (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
      (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
      (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
    let G := historyMixedSpectrum site origin mesh box enough U V Z i cover priorB priorC
    RegisteredGridSpectrum.roomPaletteBound base phase wave G cover := by
  obtain ⟨limit,motion⟩ := history_palette_motion atlas win par
  refine ⟨limit,?_⟩
  intro base phase wave same paid entered carry site h e w width Room Test roomF testF owner center overlap bound K compact
    sheets slots maxSheet maxSlot hs ha step d spacing dv power roomCap count U cover ix room point
    rate loss held dec origin mesh wide box enough V Z i priorB priorC G x
  let Cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
  let kept := Finset.univ.filter (fun j : Fin U.weight.count =>
    ∃ c : ↥Cuts, x ∈ tsupport (G.partition c) ∧
      ∃ z ∈ nativeGridPaletteWindow site origin mesh c.val.1 c.val.2,
        (site.chart c.val.1).symm z ∈ (site.chart (cover.source j)).symm '' cover.body j)
  refine ⟨kept.image cover.primary,?_,?_⟩
  · have charged := history_palette_count par dv power owner center w overlap bound K compact
      sheets slots maxSheet maxSlot hs ha step site.positive site.small site.positive.le ix
      (fun o => site.chart o x) kept (by
        intro j hj
        obtain ⟨c,hx,z,hz,hit⟩ := (Finset.mem_filter.mp hj).2
        have placed := (held j).2 _ hit
        rw [spacing]
        exact motion site same paid entered carry w width origin mesh wide c.val.1 c.val.2 x hx
          z hz positive (ix j).1 (owner (room j)) (point j) (center (room j)) placed.1
          (held j).1 placed.2)
    apply (show ((kept.image cover.primary).card:ℝ) ≤ (kept.card:ℝ) from
      Nat.cast_le.mpr Finset.card_image_le).trans
    rw [rate,loss]
    simpa only [count,roomCap,ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,
      Real.rpow_zero,mul_one,neg_mul,neg_zero] using! charged.bound
  · intro c hx l hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hx,
      (Finset.mem_filter.mp hj).2⟩,rfl⟩

#print axioms history_palette_bound

end CriticalEmbedding.Feedback.PhysicalBand
