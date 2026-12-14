import CriticalEmbedding.Feedback.HistoryReturnMotion
import CriticalEmbedding.Feedback.HistoryPaletteCount
import CriticalEmbedding.Feedback.HistoryChartComparison

/-! # Original charged addresses for all three physical spectra

For each occupied letter retain one address from the same positive
rule. Every point of the current mask lies in the owner's window and
satisfies the full visibility and local counting inequalities. -/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Endpoint Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

variable {n stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_return_address (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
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
    (∀ j, cover.primary j = Sum.inl j.val) →
    (∀ r, closedBall (center r) (8*(w:ℝ)) ⊆ (site.chart (owner r)).target ∩
      (site.chart (owner r)).symm ⁻¹' site.window (owner r)) →
    ∀ (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
        gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
      (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
      (second : 1 ≤ i.val → V.hasLetterOrder 2) (third : 2 ≤ i.val → Z.hasLetterOrder 3),
    let G := historyReturnSpectrum site origin mesh box enough U V Z i cover second third
    let W := fun c => historyReceiver site origin mesh (G.origin c) c.val.2
    let B := fun c => tsupport (G.partition c)
    (1 ≤ i.val → V.carriedByRooms W (fun c => U.occupiedLetters (B c))) →
    (2 ≤ i.val → Z.carriedByRooms W
      (fun c => U.occupiedLetters (B c) ∪ V.occupiedLetters (B c))) →
    RegisteredGridSpectrum.roomPaletteBound base phase wave G cover ∧
    ∀ c, ∀ l ∈ G.palette c, ∃ j : Fin U.weight.count,
      (Sum.inl j.val : Reg) = l ∧ ∀ x ∈ tsupport (G.partition c),
      x ∈ site.window (owner (room j)) ∧
      ‖site.chart (owner (room j)) x-point j‖ ≤ (mesh:ℝ)*(2/h^par.β) := by
  obtain ⟨δ,dp,A,one,compare⟩ := history_chart_comparison atlas win
  obtain ⟨limit,motion⟩ := history_return_motion (L:=L) (M:=M) par dp one positive
  refine ⟨limit,?_⟩
  intro base phase wave same paid entered carry site h e w width Room Test roomF testF
    owner center overlap bound K compact sheets slots maxSheet maxSlot hs ha step d spacing
    dv power roomCap count U cover ix room point rate loss held named window origin mesh wide
    box enough V Z i second third G W B priorB priorC
  let Cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
  have address (c : Cuts) (l : Reg) (hl : l ∈ G.palette c) :
      ∃ j : Fin U.weight.count, cover.primary j = l ∧ ∀ x ∈ B c,
        x ∈ site.window (owner (room j)) ∧
        dist (center (room j)) (site.chart (owner (room j)) x) ≤ 17*(w:ℝ) ∧
        ‖site.chart (owner (room j)) x-point j‖ ≤
          (step (ix j).1:ℝ)*(2*h^(-(2:ℝ)*(par.β+par.η))) ∧
        ‖site.chart (owner (room j)) x-point j‖ ≤ (mesh:ℝ)*(2/h^par.β) := by
    obtain ⟨j,eq,y,hy,hj⟩ := history_return_ancestry site origin mesh box enough U V Z i cover
      second third priorB priorC c l hl
    refine ⟨j,eq,?_⟩
    intro x hx
    obtain ⟨target,close⟩ := (held j).2 y hj
    have fitted := motion site entered (by
      intro a b p z hp ha hz near₀
      exact compare site same paid a b p p z hp ha hz (site.inside a ha)
        (by rw [dist_self,mul_zero];exact dp.le) near₀) carry origin mesh wide box enough
      c x hx (ix j).1 (owner (room j)) (point j) (center (room j))
    rw [spacing,width]
    exact fitted (by rw [← width];exact (held j).1) (by rw [← width];exact window _)
      y hy target close
  refine ⟨?_,?_⟩
  · intro x
    let kept := Finset.univ.filter (fun j : Fin U.weight.count =>
      dist (center (room j)) (site.chart (owner (room j)) x) ≤ 17*(w:ℝ) ∧
      ‖site.chart (owner (room j)) x-point j‖ ≤
        (step (ix j).1:ℝ)*(2*h^(-(2:ℝ)*(par.β+par.η))))
    refine ⟨kept.image cover.primary,?_,?_⟩
    · have charged := history_palette_count par dv power owner center w overlap bound K compact
        sheets slots maxSheet maxSlot hs ha step site.positive site.small site.positive.le ix
        (fun o => site.chart o x) kept (fun _ hj => (Finset.mem_filter.mp hj).2)
      apply (show ((kept.image cover.primary).card:ℝ) ≤ (kept.card:ℝ) from
        Nat.cast_le.mpr Finset.card_image_le).trans
      rw [rate,loss]
      simpa only [count,roomCap,ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,
        Real.rpow_zero,mul_one,neg_mul,neg_zero] using! charged.bound
    · intro c hx l hl
      obtain ⟨j,eq,all⟩ := address c l hl
      obtain ⟨_,first,other,_⟩ := all x hx
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,first,other⟩,eq⟩
  · intro c l hl
    obtain ⟨j,eq,all⟩ := address c l hl
    exact ⟨j,(named j).symm.trans eq,fun x hx => ⟨(all x hx).1,(all x hx).2.2.2⟩⟩

#print axioms history_return_address

end CriticalEmbedding.Feedback.PhysicalBand
