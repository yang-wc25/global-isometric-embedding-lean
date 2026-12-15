import CriticalEmbedding.Feedback.NeonCarrierAndVisibleBridge
import CriticalEmbedding.Feedback.HistoryMixedBlanks
import CriticalEmbedding.Feedback.HistoryFineReturnTables
import CriticalEmbedding.Feedback.PhysicalPrimaryDraw
import CriticalEmbedding.Feedback.PhysicalMaterialGate
import CriticalEmbedding.Feedback.HistoryRowMotion

/-! # Neon Visible Blanks, Quantifier-Ordered Return Books, and Room-Geometry Discharges

This module pushes straight through both remaining gaps after `NeonCarrierAndVisibleBridge`:

* **Part A — Pre-`par` Quantifier Upgrade & Zero-Mismatch Mixed-Blank Producer at
  `mesh = Real.sqrt (h ^ blockExponent stage)`**:
  1. `coarseBlockMesh`, `NativeGridSeedCosts.withDetFloor`, and return-book determinant
     invariance lemmas (`historyFineReturnBook_det`, `historyFineReturnBook_buffered_det`).
  2. `history_mixed_blanks_at_three_return_books`: single pre-state threshold delivering
     `HistoryMixedBlanks.history_mixed_blanks` simultaneously across all three stages
     `i : Fin 3` and across the three return books
     `(cost, middle := historyFineReturnBook cost 0 second, last := historyFineReturnBook middle 1 third)`
     at `mesh = Real.sqrt (h ^ blockExponent stage)` with canonical
     `box := standardQuadraticGridBox ...` and `enough := standardQuadraticGridBox_spec ...`.
  3. **Quantifier-order breakthrough (`exists_pre_par_visible_carrier_oracle_at_reached_site`
     and `exists_visible_mixed_blanks_at_reached_site`)**: breaks the circularity between
     `(rates, det)` and `par := pricedGridParameters ... (fun _ ↦ rates) cost` by choosing
     `(A, rates, kernel, stable, det)` strictly **BEFORE** `cost`, `par`, `second`, `third`,
     and any reached site, and then returning a single `limit : Pos` producing the exact
     `HistoryCompleteSplit.history_complete_split` mixed-blank disjunction for all `i : Fin 3`
     and all three return books `(cost, middle, last)`.
  4. `quadratic_solve_of_visible_blanks_at_coarse_mesh`: wires directly into
     `quadratic_solve_of_history_complete_split` at `mesh = Real.sqrt (h ^ blockExponent stage)`
     with zero circularity and zero mesh mismatch.

* **Part B — Discharging Retained-Band Geometric Hypotheses from Verified `origin/main` Modules**:
  1. Room overlap count from material bump multiplicity (`chart_overlap_of_material_bump_multiplicity`)
     and unconditional pre-state room overlap partition (`exists_quantitative_room_overlap_partition`).
  2. Unified primary cover + wavelength schedule + support placement + `roomPaletteBound`
     across all stages (`exists_primary_draw_cover_and_room_palette`, wiring `primary_draw_cover`
     and `historyMixedSpectrum_roomPaletteBound_at_reached_site`).
  3. Smooth (`draw_bound_and_lipschitz_of_fderiv_bound`) and room-constant
     (`draw_bound_and_lipschitz_of_constant`) covector-draw Lipschitz estimates.
  4. Scale conversion `min t (1/2) → 128 * u` for `PurchasedNormalRowBounds`
     (`purchased_normal_rows_at_room_scale`, wiring `material_radius_entry` + `registered_material_rows`).
  5. Exact point-matrix pencil comparison (`pencil_det_bound_of_point_matrix`, `graph = 1`),
     room-center-to-point pencil drift (`pencil_det_drift_from_room_center`, wiring
     `history_pencil_motion` + `history_row_grades`), and sharp pre-`par` room-center determinant
     transport (`exists_room_center_pencil_det_upgrade`, wiring `history_center_gate`).
  6. Unified end-to-end Round 4 master bridge (`exists_pre_par_visible_blanks_of_primary_draw_rooms`)
     combining Parts A and B with zero circularity and zero mesh mismatch.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.MaterialHaarRoom

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section CoarseMeshAndReturnBooks

variable {n q stage : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)
local notation "Word" => MixedIntegerWord Reg L S X n q

/-- Canonical coarse block mesh `√(h ^ blockExponent stage)` matching `HistoryVisibleCarrier`,
`HistoryMixedBlanks`, and `HistoryPaletteBound`. -/
def coarseBlockMesh (stage : ℕ) {h : ℝ} (hp : 0 < h) : Pos :=
  ⟨Real.sqrt (h ^ blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩

@[simp]
theorem coarseBlockMesh_val (stage : ℕ) {h : ℝ} (hp : 0 < h) :
    (coarseBlockMesh stage hp : ℝ) = Real.sqrt (h ^ blockExponent stage) := rfl

/-- Raise the determinant budget entries of a `NativeGridSeedCosts` book to at least `2 * det`
without changing masks, primary counts, means, chart tariffs, or mean-error caps. -/
def NativeGridSeedCosts.withDetFloor (cost : NativeGridSeedCosts) (det : ℝ) (hdet : 1 ≤ det) :
    NativeGridSeedCosts :=
  { cost with
    determinant := fun i ↦
      ⟨max (cost.determinant i : ℝ) (2 * det),
        lt_of_lt_of_le (by linarith only [hdet] : (0 : ℝ) < 2 * det) (le_max_right _ _)⟩ }

theorem NativeGridSeedCosts.two_mul_le_withDetFloor_det
    (cost : NativeGridSeedCosts) {det : ℝ} (hdet : 1 ≤ det) (i : Fin 3) :
    2 * det ≤ ((cost.withDetFloor det hdet).det i : ℝ) :=
  le_max_right _ _

theorem historyFineReturnBook_det (cost : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0)
    (i : Fin 3) :
    (RegisteredGridSpectrum.historyFineReturnBook cost t extra).det i = cost.det i := rfl

theorem historyFineReturnBook_buffered_det (cost : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0)
    (i : Fin 3) :
    (RegisteredGridSpectrum.historyFineReturnBook cost t extra).buffered.det i =
      cost.buffered.det i := rfl

/-- Parameter-stripped `history_mixed_blanks` bridge at `mesh = coarseBlockMesh stage site.positive`
with canonical `standardQuadraticGridBox`, working simultaneously across all three stages
`i : Fin 3` and across the three return books
`cost`, `middle := historyFineReturnBook cost 0 second`, and
`last := historyFineReturnBook middle 1 third`. -/
theorem history_mixed_blanks_at_three_return_books
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (second third : ℝ≥0)
    (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts)
    (stable : MaterialGridKernelCosts.rates basis rates = rates)
    {fee : ℝ} (one : 1 ≤ fee) (hdet : ∀ i : Fin 3, 2 * fee ≤ (cost.det i : ℝ)) :
    let middle := RegisteredGridSpectrum.historyFineReturnBook cost 0 second
    let last := RegisteredGridSpectrum.historyFineReturnBook middle 1 third
    let par := pricedGridParameters (κ := Reg) (q := q) tensor dual basis atlas win stage m₀
      rawRates cost
    pricedGridParameters (κ := Reg) (q := q) tensor dual basis atlas win stage m₀ rawRates middle = par ∧
    pricedGridParameters (κ := Reg) (q := q) tensor dual basis atlas win stage m₀ rawRates last = par ∧
    ∃ limit : Pos,
      ∀ site : MixedPhysicalSite Reg L n M,
        site.atlas = atlas → site.window = win.window → site.amplitude ≤ (limit : ℝ) →
        let h := site.amplitude
        let e := blockExponent stage
        let mesh := coarseBlockMesh stage site.positive
        ∀ origins : L → X,
          let box := standardQuadraticGridBox site.atlas site.center site.scale origins mesh
          let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origins mesh
          let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          ∀ (U V Z : MixedPhysicalWeight Reg n M) (i : Fin 3) (cover : MixedPrimaryCover site U)
            (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
            (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
            let G := historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC
            let label := mixedGridLabel G.labels
            let cell := mixedGridCell G.labels
            let own := fun a ↦ G.origin (cell a)
            ∀ {N high : ℕ}, N ≤ high →
              (∀ (o : L) (idx : Fin n → ℤ),
                let z := nativeGridCenter (origins o) mesh idx
                let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
                let palette := fourierCellPrimaryPalette site U cover o
                  (nativeGridPaletteWindow site origins mesh o idx)
                closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
                ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (site.forcing U V Z i o),
                  2 ≤ l.support.card →
                  Nonempty (MaterialGridCarrierSource (q := q) site tensor dual basis rates kernel
                    high o l z (materialGridRadius n mesh) (e + 2 * par.β)
                    (materialCenterReserve h par.detLoss fee))) →
              (mesh : ℝ) ≤ 1 ∧
              (∀ x : ℝ, x = e ∨ x = e + 2 * par.β → Real.sqrt (h ^ x) ≤ mesh) ∧
              ((∀ a, (label a).support.card ≤ 1) ∨
                ∃ shape : Cut → (Reg →₀ ℤ) → Word, ∀ a, 2 ≤ (label a).support.card →
                  let W := mixedGridWord site G.labels G.origin shape a
                  rates.buffered.words tensor dual basis ({W.blank with seed := 1} : Word)
                    (site.chart (own a)) site.G site.slope h N ∧
                  W.domain ∩ tsupport (fun y ↦ G.partition (cell a) ((site.chart (own a)).symm y))
                    ⊆ W.outerBody ∧
                  G.body (cell a) ⊆ W.domain ∧
                  (site.chart (own a)).symm '' W.outerBody ⊆ site.window (own a) ∧
                  W.exponent = e + 2 * par.β ∧
                  h ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
                  h ^ par.detLoss ≤ (middle.buffered.det i : ℝ) * W.determinant ∧
                  h ^ par.detLoss ≤ (last.buffered.det i : ℝ) * W.determinant ∧
                  W.samples = G.body (cell a)) := by
  intro middle last par
  have htables := RegisteredGridSpectrum.history_fine_return_tables (q := q)
    tensor dual basis atlas win stage m₀ rawRates cost second third
  refine ⟨htables.1, htables.2.1, ?_⟩
  obtain ⟨limit, hblanks⟩ := history_mixed_blanks (q := q) (stage := stage)
    tensor dual basis atlas par rates kernel stable cost one
  refine ⟨limit, ?_⟩
  intro site ha hw hamp h e mesh origins box enough Cut U V Z i cover priorB priorC
    G label cell own N high hN hsrc
  have hcarried : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o := by
    rw [ha, hw]
    exact carried
  obtain ⟨hmesh1, hfits, hbranch⟩ := hblanks site ha hamp hcarried origins mesh rfl box enough
    U V Z i cover priorB priorC (hdet i) hN hsrc
  refine ⟨hmesh1, hfits, ?_⟩
  rcases hbranch with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha2 ↦ ?_⟩
    obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hshape a ha2
    exact ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw6, hw6, hw7⟩

end CoarseMeshAndReturnBooks

section PreParVisibleBlanks

variable {n k stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Private quantifier-order refinement of `HistoryObservedLetters.history_observed_letters`:
pulls the pure atlas transition constants `(B, T)` from `history_center_pair` and
`history_observer_reading` strictly BEFORE `par : PhysicalFeedbackParameters n stage`. -/
private theorem history_observed_letters_pre_par
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (collar : MaterialPhaseCollar atlas window)
    {A ε fee value : ℝ} (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) :
    let span := historyCenterSpan n A
    ∃ B : ℝ, 1 ≤ B ∧ ∃ T : ℝ, 1 ≤ T ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
      ∃ limit : Pos,
        ∀ site : MixedPhysicalSite Reg L n M, site.atlas = atlas → site.window = window →
        site.amplitude ≤ (limit : ℝ) →
        (∀ (i j : L) (p y : M),
          p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
          (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ ε →
          y ∈ (site.chart j).source ∧
            dist (site.chart j y) (site.chart j p) ≤ A * dist (site.chart i y) (site.chart i p)) →
        let h := site.amplitude
        let e := blockExponent stage
        let reach := h ^ (e / 2 - par.β)
        let u := 33 * h ^ (e / 2 - e / 640) / 128
        ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
        ∀ (o : L) (m : Fin n → ℤ) (y : X),
          y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o m →
        let z := nativeGridCenter (origins o) mesh m
        let Z := closedBall z (materialGridRadius n mesh)
        let ob := site.chart o
        Z ⊆ site.obs o →
        ∀ (word : Reg →₀ ℤ) (owner : Reg → L) (point center : Reg → X)
          (d : Reg → Pos) (letter : Reg → Cov) (offset : Reg → ℝ) (draw : Reg → X → Cov),
        let chart := fun k ↦ site.chart (owner k)
        let phase := fun k ↦ (collar.affine site.center site.scale (owner k) (letter k) (offset k)).phase
          ∘ (ob.symm : X → M)
        (∀ k ∈ word.support,
          (d k : ℝ) ≤ (mesh : ℝ) ∧
          closedBall (center k) (8 * u) ⊆ (chart k).target ∩ (chart k).symm ⁻¹' site.window (owner k) ∧
          point k ∈ closedBall (center k) (4 * u) ∧ ob.symm y ∈ site.window (owner k) ∧
          dist (chart k (ob.symm y)) (point k) ≤ (d k : ℝ) * (2 / h ^ par.β) ∧
          ∀ ref ∈ closedBall (center k) (8 * u), ‖draw k ref‖ ≤ value ∧
            ‖letter k - draw k ref‖ ≤ (fee / u) * dist (point k) ref) →
        0 < u ∧ u ≤ 1 ∧ 2 * materialGridRadius n mesh ≤ (collar.radius : ℝ) ∧
        ∀ a ∈ word.support,
        let own := chart a
        let back := (own : M → X) ∘ (ob.symm : X → M)
        let J := fderiv ℝ back z
        let frozen := fun k ↦
          let cross := ((chart k) : M → X) ∘ (own.symm : X → M)
          (draw k (cross (point a))).comp (fderiv ℝ cross (point a))
        (∀ x ∈ Z, ob.symm x ∈ own.source ∧ ob.symm x ∈ site.window (owner a) ∧
          back x ∈ closedBall (center a) (8 * u) ∧ dist (back x) (point a) ≤ span * reach) ∧
        ∀ k ∈ word.support,
          ‖frozen k‖ ≤ value * B ∧ ‖(frozen k).comp J‖ ≤ value * B * T ∧
          dist (fderiv ℝ (phase k) z) ((frozen k).comp J) ≤
            historyDriftFee A B T span fee value * (reach / u) := by
  intro span
  obtain ⟨B, bp, crossing⟩ := history_center_pair atlas window closed inside
  obtain ⟨T, tp, observer⟩ := history_observer_reading (Key := Reg) atlas window closed inside
  refine ⟨B, bp, T, tp, ?_⟩
  intro par
  obtain ⟨sp, limit, flight⟩ := history_center_span par (lt_min ep collar.radius.property) big
  refine ⟨limit, ?_⟩
  intro site same paid small compare h e reach u origins mesh width o m y hit z Z ob seen
    word owner point center d letter offset draw chart phase live
  obtain ⟨up, unit, _, narrow, short, wide, coarse⟩ := flight h site.positive site.small small
  obtain ⟨diameter, cap⟩ := coarse mesh width
  have an := zero_le_one.trans big
  have actual (i) : tsupport (site.atlas.part i) ⊆ site.window i := by
    rw [same, paid]
    exact carried i
  have target (x) (hx : x ∈ Z) : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (seen hx)
  have placed (a) (ha : a ∈ word.support) (x) (hx : x ∈ Z) :
      ob.symm x ∈ (chart a).source ∧ ob.symm x ∈ site.window (owner a) ∧
      chart a (ob.symm x) ∈ closedBall (center a) (8 * u) ∧
      dist (chart a (ob.symm x)) (point a) ≤ span * reach := by
    obtain ⟨size, src, inner, visit, close, _⟩ := live a ha
    obtain ⟨valid, belongs, room, _, motion⟩ := (history_center_placement site an compare actual
      origins mesh o m short (diameter.trans (min_le_left _ _))
      (cap (d a) size) inner src hit visit close).2.2 x hx (target x hx)
    exact ⟨valid, belongs, room, motion⟩
  refine ⟨up, unit, diameter.trans (min_le_right _ _), ?_⟩
  intro a ha own back J frozen
  refine ⟨placed a ha, ?_⟩
  have centerMem : z ∈ Z := mem_closedBall_self (materialGridRadius_pos n mesh).le
  obtain ⟨_, first, root, moved⟩ := placed a ha z centerMem
  have Jcap := (observer site same paid o (owner a) z (seen centerMem) first).2.2.1
  intro k hk
  obtain ⟨_, second, _, nearby⟩ := placed k hk z centerMem
  obtain ⟨_, source, inner, _, _, cost⟩ := live k hk
  obtain ⟨ref, travel, bound, drift⟩ := crossing site same paid o (owner a) (owner k)
    A ε (span * reach) u an up (narrow.trans (min_le_left _ _)) wide (compare _ _)
    (center a) (center k) (point a) (point k) z (target z centerMem)
    (live a ha).2.1 source (live a ha).2.2.1 inner first second root moved nearby
  obtain ⟨size, changeFee⟩ := cost _ ref
  exact history_frequency_drift (zero_le_one.trans bp) fnn (zero_le_one.trans sp)
    (show 0 ≤ reach from Real.rpow_nonneg site.positive.le _) up unit atlas window collar
    site same paid o (owner a) (owner k) z (point a) (point k) (seen centerMem) second
    (letter k) _ (offset k) Jcap travel bound (drift _ _) size changeFee

/-- Private quantifier-order refinement of `HistorySelectedSource.history_selected_source`:
returns `(B, T)` strictly BEFORE `par`, then for every `par : PhysicalFeedbackParameters n stage`
returns the selected-source amplitude threshold `limit : Pos`. -/
private theorem history_selected_source_pre_par {J : Type*} [Fintype J] [DecidableEq J]
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (collar : MaterialPhaseCollar atlas window)
    {A ε fee value : ℝ} (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) :
    let span := historyCenterSpan n A
    ∃ B : ℝ, 1 ≤ B ∧ ∃ T : ℝ, 1 ≤ T ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
      ∃ limit : Pos,
        ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = window →
        base.amplitude ≤ (limit : ℝ) →
        (∀ (i j : L) (p y : M),
          p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
          (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
          y ∈ (base.chart j).source ∧
            dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
        let h := base.amplitude
        let e := blockExponent stage
        let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
        let ref := h ^ (e + 2 * par.β)
        let reach := h ^ (e / 2 - par.β)
        ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        ∀ {levels : ℕ}, 0 < levels → ∀ (family : Fin levels → PhysicalBand n M)
          (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
          (slot : ∀ t, Fin (family t).count ↪ Bank t),
        let Key := Σ t, Bank t
        let idx := historyRetainedIndex family slot
        let width := fun a : Key ↦ bandWidth par levels h (a.1.val + 1)
        let U := PhysicalBand.total family s
        ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
          (pencil : Key → Cov → Matrix J J ℝ) (draw : Key → X → Cov),
        let zone := historyVisibleZone base.chart owner point active halo
        let chart := fun a ↦ base.chart (owner a)
        let frozen := fun a b ↦
          let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
          (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
        (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
        (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
          (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
        (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val + 1)) ^ 2) →
        (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
          (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
          ∃ a ∈ full.support,
            let coeff := fun b : Key ↦ (full b : ℝ) * (ref / (width b) ^ 2)
            (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b) ^ 2 ∧
              h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
            h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
        let src := fun j ↦ owner (idx j)
        let letter := fun j ↦ draw (idx j) (point (idx j))
        let offset := fun j ↦ -(letter j (point (idx j)))
        let φ := historyPad (fun j ↦
          (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
        let tune := historyPad (PhysicalBand.wave family) 1
        let site := base.withMaterialPhases φ tune
        ∀ cover : MixedPrimaryCover site U,
        (∀ j, let a := idx j
          point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
          (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
            x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
          ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
            ‖letter j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
        ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3),
        (1 ≤ i.val → site.uses V (site.forcing U U U 0)) →
        (2 ≤ i.val → site.uses Z (site.forcing U V U 1)) →
        ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
        ∀ (o : L) (cell : Fin n → ℤ),
        let ob := site.chart o
        let z := nativeGridCenter (origins o) mesh cell
        let ball₀ := closedBall z (materialGridRadius n mesh)
        let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
        let palette := fourierCellPrimaryPalette site U cover o
          (nativeGridPaletteWindow site origins mesh o cell)
        let level := historyPad (fun j ↦ (idx j).1.val + 1) 0
        ball₀ ⊆ site.obs o →
        ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (site.forcing U V Z i o),
          2 ≤ l.support.card →
          (u : ℝ) ≤ 1 ∧ 2 * materialGridRadius n mesh ≤ (collar.radius : ℝ) ∧
          (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
          (∀ k ∈ l.support, level k ≤ levels ∧
            tune k = (bandWidth par levels h (level k)) ^ 2 ∧ ref ≤ tune k ∧
            ‖historyPad letter 0 k‖ ≤ value ∧
            ∃ y ∈ ball₀, ob.symm y ∈ window (historyPad src o k)) ∧
          ∃ j, let a := idx j
          let own := chart a
          let back := (own : M → X) ∘ (ob.symm : X → M)
          let deriv := fderiv ℝ back z
          let frequency := historyPad (fun k ↦ frozen a (idx k)) 0
          Sum.inl j.val ∈ l.support ∧
          h ^ par.detLoss < |(pencil a (materialSignedReading l ref tune frequency)).det| ∧
          (∀ x ∈ ball₀, ob.symm x ∈ own.source ∧ ob.symm x ∈ base.window (owner a) ∧
            back x ∈ closedBall (center a) (8 * (u : ℝ)) ∧ dist (back x) (point a) ≤ span * reach) ∧
          ∀ k ∈ l.support,
            ‖frequency k‖ ≤ value * B ∧ ‖(frequency k).comp deriv‖ ≤ value * B * T ∧
            dist (fderiv ℝ (site.phase o k) z) ((frequency k).comp deriv) ≤
              historyDriftFee A B T span fee value * (reach / (u : ℝ)) := by
  intro span
  obtain ⟨B, bp, T, tp, hobs_pre⟩ :=
    history_observed_letters_pre_par (stage := stage) atlas window closed inside carried collar
      big ep fnn
  refine ⟨B, bp, T, tp, ?_⟩
  intro par
  obtain ⟨first, observe⟩ := hobs_pre par
  obtain ⟨second, select⟩ := history_selected_fine_pencil (J := J) (L := L) (M := M) par ep big
  refine ⟨⟨min (first : ℝ) (second : ℝ), lt_min first.property second.property⟩, ?_⟩
  intro base same paid small compare h e halo ref reach u scale levels positive family s
    Bank finite slot Key idx width U owner center point active pencil draw zone chart frozen
    room fits scheduled tests src letter offset φ tune site cover held V Z i priorB priorC
    origins mesh wide o cell ob z ball₀ mask palette level seen l selected many
  subst atlas
  subst window
  let d := fun t : Fin levels ↦ (⟨bandWidth par levels h (t.val + 1),
    (band_range par positive base.positive base.small _ t.isLt).1⟩ : Pos)
  have registered := history_installed_phase base collar family s d scheduled
    src (fun j ↦ point (idx j)) letter
  have valid := nativeGridPaletteWindow_spec site origins mesh o cell
  have test := select site (small.trans (min_le_right _ _)) compare u scale positive family s slot
    cover owner center point active pencil frozen room scheduled
    (fun j ↦ ⟨(held j).1, (held j).2.1, (held j).2.2.1⟩) tests
  obtain ⟨y, hy, m, signed, mass, touch, a, ha, det⟩ := test V Z i o palette mask
    (valid.2.2.trans valid.2.1) (fun j ↦ history_pad_read (PhysicalBand.wave family) 1 j)
    priorB priorC l selected many
  obtain ⟨support, _, massWord⟩ := history_register_support m l signed
  have written (j) (hj : j ∈ m.support) : historyRegister _ j ∈ l.support :=
    (support _).mpr ⟨j, hj, rfl⟩
  let dIdx := fun j : Fin (Fintype.card (PhysicalBand.Label family)) ↦
    (⟨width (idx j), (band_range par positive base.positive base.small _ (idx j).1.isLt).1⟩ : Pos)
  have hobs := observe base rfl rfl (small.trans (min_le_left _ _)) compare origins mesh wide
    o cell y hy seen l (historyPad src o) (historyPad (fun j ↦ point (idx j)) 0)
    (historyPad (fun j ↦ center (idx j)) 0) (historyPad dIdx mesh) (historyPad letter 0)
    (historyPad offset 0) (historyPad (fun j ↦ draw (idx j)) 0) (by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := (support k).mp hk
      simp only [history_pad_read]
      have visit := (held j).2.2.1 _ (touch j hj)
      refine ⟨(band_range par positive base.positive base.small _ (idx j).1.isLt).2.2.1.trans_eq
        wide.symm, ?_, ?_, visit.1, ?_, ?_⟩
      · rw [← scale]; exact fits (idx j)
      · rw [← scale]; exact (held j).2.1
      · rw [dist_eq_norm]; exact visit.2
      · rw [← scale]; exact (held j).2.2.2)
  obtain ⟨up, unit, diameter, readings⟩ := hobs
  rw [← scale] at up unit readings
  refine ⟨unit, diameter, massWord.trans_le mass, ?_, a, ?_⟩
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := (support k).mp hk
    simp only [level, history_pad_read]
    have atCenter := (held j).2.2.2 (point (idx j))
      (closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))
        (held j).2.1)
    have top := history_wave_ratio par positive base.positive base.small (idx j).1.isLt le_rfl
    have fastest : ref = (bandWidth par levels h levels) ^ 2 := by
      rw [(band_endpoints (h := h) par positive).2,
        Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)]
    have hwave : tune (Sum.inl j.val) = (width (idx j)) ^ 2 :=
      (history_pad_read (PhysicalBand.wave family) 1 j).trans (scheduled _ _)
    refine ⟨(idx j).1.isLt, hwave,
      fastest.trans_le (((div_le_one top.1).mp top.2.2.2).trans_eq hwave.symm),
      atCenter.1, y, ball_subset_closedBall
        (nativeGridPaletteWindow_subset_receiver site origins mesh o cell (valid.2.2 hy)),
      ((held j).2.2.1 _ (touch j hj)).1⟩
  · have paidAt := readings (Sum.inl a.val) (written a ha)
    simp only [history_pad_read] at paidAt
    have key := (support (Sum.inl a.val)).mpr ⟨a, ha, rfl⟩
    refine ⟨key, det _ (fun j _ ↦ history_pad_read _ _ j), paidAt.1, ?_⟩
    intro k hk
    obtain ⟨j, hj, rfl⟩ := (support k).mp hk
    have price := paidAt.2 (Sum.inl j.val) (written j hj)
    have affine : φ = _ := registered.2.1 o
    have hp1 := price.1
    have hp2 := price.2.1
    have hp3 := price.2.2
    simp only [history_pad_read] at hp1 hp2 hp3
    refine ⟨?_, ?_, ?_⟩
    · simp only [history_pad_read]; exact hp1
    · simp only [history_pad_read]; exact hp2
    · change dist (fderiv ℝ (φ (Sum.inl j.val) ∘ (ob.symm : X → M)) z) _ ≤ _
      rw [affine]
      simp only [history_pad_read]
      exact hp3

/-- **Quantifier-order breakthrough**: pre-`par` visible carrier oracle at a reached physical site.
Chooses `(A, rates, kernel, stable, det)` strictly **BEFORE** `par : PhysicalFeedbackParameters n stage`,
`cost : NativeGridSeedCosts`, and any reached state `p`, completely eliminating the circularity
between `(rates, det)` and `par := pricedGridParameters ... (fun _ ↦ rates) cost`. -/
theorem exists_pre_par_visible_carrier_oracle_at_reached_site
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (positive : 0 < levels) (J : ℕ) (jp : 1 ≤ J)
    {fee value graph row inverse α L_map : ℝ}
    (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∃ rates : MixedInverseRates, ∃ kernel : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
      ∃ limit : Pos,
        ∀ (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
          (blocks : ℕ → TransferBlock)
          (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
          (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
          (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
          (p : PhysicalIterationState (n := n) (M := M))
          (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
          {order Q : ℕ},
          J ≤ order → J ≤ Q →
          PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
          PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
          (blocks stage).ε = blockExponent stage / 2048 →
          p.amplitude ≤ (limit : ℝ) →
          let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
            μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
          let h := base.amplitude
          let e := blockExponent stage
          let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
          let ref := h ^ (e + 2 * par.β)
          ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
          ∀ (family : Fin levels → PhysicalBand n M)
            (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
            (slot : ∀ t, Fin (family t).count ↪ Bank t),
          let Key := Σ t, Bank t
          let idx := historyRetainedIndex family slot
          let width := fun a : Key ↦ bandWidth par levels h (a.1.val + 1)
          let U := PhysicalBand.total family s
          ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
            (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
          let zone := historyVisibleZone base.chart owner point active halo
          let chart := fun a ↦ base.chart (owner a)
          let frozen := fun a b ↦
            let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
            (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
          (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
          (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
            (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
          (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val + 1)) ^ 2) →
          (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
            (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
            ∃ a ∈ full.support,
              let coeff := fun b : Key ↦ (full b : ℝ) * (ref / (width b) ^ 2)
              (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b) ^ 2 ∧
                h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
              h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
          let src := fun j ↦ owner (idx j)
          let letter := fun j ↦ draw (idx j) (point (idx j))
          let offset := fun j ↦ -(letter j (point (idx j)))
          let φ := historyPad (fun j ↦
            (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
          let tune := historyPad (PhysicalBand.wave family) 1
          let site := base.withMaterialPhases φ tune
          ∀ cover : MixedPrimaryCover site U,
          (∀ j, let a := idx j
            point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
            (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
              x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
            ∀ q₀ ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a q₀‖ ≤ value ∧
              ‖letter j - draw a q₀‖ ≤ (fee / (u : ℝ)) * dist (point a) q₀) →
          ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
            (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
          (∀ a, (N a).stress = tensor ∧
            PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
            closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
          (∀ j, let a := idx j
            ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
              |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
                ((N a).row (point a)) old ξ).det|) →
          ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3),
          (1 ≤ i.val → site.uses V (site.forcing U U U 0)) →
          (2 ≤ i.val → site.uses Z (site.forcing U V U 1)) →
          ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
          ∀ (o : L) (cell : Fin n → ℤ),
          let z := nativeGridCenter (origins o) mesh cell
          let ball₀ := closedBall z (materialGridRadius n mesh)
          let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
          let palette := fourierCellPrimaryPalette site U cover o
            (nativeGridPaletteWindow site origins mesh o cell)
          ball₀ ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (site.forcing U V Z i o),
            2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel J o l z
              (materialGridRadius n mesh) (e + 2 * par.β)
              (materialCenterReserve h par.detLoss det)) := by
  obtain ⟨A, ε, hA1, hεpos, htrans⟩ := exists_atlas_window_transition_lipschitz atlas win
  obtain ⟨B, bp, T, tp, hsel_pre⟩ :=
    history_selected_source_pre_par (J := Fin n) (stage := stage)
      atlas win.window win.closed win.inside carried collar hA1 hεpos fnn
  let drift := historyDriftFee A B T (historyCenterSpan n A) fee value
  have cn : 0 ≤ value * B := mul_nonneg vn (zero_le_one.trans bp)
  have kn : 0 ≤ value * B * T := mul_nonneg cn (zero_le_one.trans tp)
  obtain ⟨rates, kernel, stable, det, hdet1, hgrid_pre⟩ :=
    history_grid_carrier (k := k) (stage := stage) (levels := levels)
      tensor dual basis atlas win collar J jp graph (value * B) (value * B * T) value
      row inverse α (max L_map 1) hg cn kn vn rn up ap
  refine ⟨A, hA1, rates, kernel, stable, det, hdet1, ?_⟩
  intro par
  obtain ⟨first, observe⟩ := hsel_pre par
  obtain ⟨second, realize⟩ := hgrid_pre par positive A drift hA1
  obtain ⟨limMap, hmap⟩ := reached_site_carrier_map_prices (M := M) (L := L) par
  refine ⟨⟨min (min (first : ℝ) (second : ℝ)) (limMap : ℝ),
    lt_min (lt_min first.2 second.2) limMap.2⟩, ?_⟩
  intro centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0 order Q hJord hJQ
    hcorr hstd heps hamp base h e halo ref u hu family s Bank _ slot Key idx width U
    owner center point active pencil draw zone chart frozen hact hfits hsched htests
    src letter offset φ tune site cover hheld N metric domain hrows hframes
    V Z i priorB priorC origins mesh hmesh o cell z ball₀ mask palette hseen l hl hcard
  have hamp1 : base.amplitude ≤ (first : ℝ) :=
    hamp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hamp2 : base.amplitude ≤ (second : ℝ) :=
    hamp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hampMap : p.amplitude ≤ (limMap : ℝ) := hamp.trans (min_le_right _ _)
  have hcompare : ∀ (a b : L) (q₁ y : M),
      q₁ ∈ base.window b → q₁ ∈ base.window a → y ∈ (base.chart a).source →
      (base.scale : ℝ) * dist (base.chart a y) (base.chart a q₁) ≤ ε →
      y ∈ (base.chart b).source ∧
        dist (base.chart b y) (base.chart b q₁) ≤ A * dist (base.chart a y) (base.chart a q₁) :=
    fun a b q₁ y hqb hqa hya hdist ↦ htrans centers scale a b q₁ y hqb hqa hya hdist
  have obs := observe base rfl rfl hamp1 hcompare u hu positive family s slot
    owner center point active pencil draw hact hfits hsched htests cover hheld
    V Z i priorB priorC origins mesh hmesh o cell hseen l hl hcard
  obtain ⟨short, diameter, mass, labels, j, _, gap, visits, bounds⟩ := obs
  let a := idx j
  obtain ⟨old, charge⟩ := hframes j
  have hmapPrice := hmap atlas win centers scale hs blocks g Fstar sm μ L_map α ρ
    mp unit ap p phase0 tune0 Q hcorr hstd heps hampMap φ tune o
  have rad : 0 ≤ materialGridRadius n mesh := (materialGridRadius_pos n mesh).le
  exact realize base rfl rfl hamp2 u hu short
    (historyPad src o) (historyPad letter 0) (historyPad offset 0) tune φ
    (history_affine_pad base collar src letter offset o)
    o (owner a) l (historyPad (fun j ↦ (idx j).1.val + 1) 0) z
    (materialGridRadius n mesh) rad diameter hseen mass labels hJord hJQ
    (N a) metric (domain a) (center a) (point a) (hrows a).1 (hrows a).2.1
    (hrows a).2.2.1 (hrows a).2.2.2 (hheld j).2.1 (fun x hx ↦ (visits x hx).2)
    hmapPrice.1 hmapPrice.2 (historyPad (fun k' ↦ frozen a (idx k')) 0)
    bounds old _ gap (charge _)

/-- Required derivative order across all three stages `i : Fin 3` for `history_complete_split`,
depending strictly on `(n, stage, m₀)` (before `rates`, `cost`, `par`, or any state). -/
def threeStageSourceOrderCap (n stage m₀ : ℕ) : ℕ :=
  let d := nativeGridFeedbackDepth n stage
  max 1 (max (quarticFeedbackSourceOrder m₀ d 0)
    (max (quarticFeedbackSourceOrder m₀ d 1) (quarticFeedbackSourceOrder m₀ d 2)))

theorem one_le_threeStageSourceOrderCap (n stage m₀ : ℕ) :
    1 ≤ threeStageSourceOrderCap n stage m₀ :=
  le_max_left _ _

theorem quarticFeedbackSourceOrder_le_threeStageSourceOrderCap
    (n stage m₀ : ℕ) (i : Fin 3) :
    quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n stage) i ≤
      threeStageSourceOrderCap n stage m₀ := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- **Zero-Circularity, Zero-Mismatch 3-Stage Mixed-Blank Producer at `mesh = √(h ^ e)`**.
Chooses `(A, rates, kernel, stable, det)` strictly BEFORE `cost`, `par`, `second`, `third`,
and any reached site; then for ANY `cost` with `∀ i, 2 * det ≤ (cost.det i : ℝ)` and ANY
`second third : ℝ≥0`, sets `rawRates := fun _ ↦ rates`,
`par := pricedGridParameters ... rawRates cost`, `middle := historyFineReturnBook cost 0 second`,
`last := historyFineReturnBook middle 1 third`, and produces ONE pre-state threshold `limit : Pos`
delivering simultaneously:
1. `parₛ middle = par ∧ parₛ last = par`,
2. `mesh := coarseBlockMesh stage site.positive` with `(mesh : ℝ) ≤ 1` and
   `∀ x, x = e ∨ x = e + 2 * par.β → Real.sqrt (h ^ x) ≤ mesh`,
3. canonical `box := standardQuadraticGridBox ...` & `enough := standardQuadraticGridBox_spec ...`,
4. the exact `HistoryCompleteSplit.history_complete_split` mixed-blank disjunction for ALL THREE
   stages `i : Fin 3` and ALL THREE return books `(cost, middle, last)`. -/
theorem exists_visible_mixed_blanks_at_reached_site
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (collar : MaterialPhaseCollar atlas win.window)
    (positive : 0 < levels) (m₀ : ℕ)
    {fee value graph row inverse α L_map : ℝ}
    (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let J := threeStageSourceOrderCap n stage m₀
    ∃ A : ℝ, 1 ≤ A ∧
    ∃ rates : MixedInverseRates,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (cost : NativeGridSeedCosts), (∀ i : Fin 3, 2 * det ≤ (cost.det i : ℝ)) →
    ∀ (second third : ℝ≥0),
      let rawRates : Fin 3 → MixedInverseRates := fun _ ↦ rates
      let middle := RegisteredGridSpectrum.historyFineReturnBook cost 0 second
      let last := RegisteredGridSpectrum.historyFineReturnBook middle 1 third
      let par := pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀
        rawRates cost
      pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀ rawRates middle = par ∧
      pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀ rawRates last = par ∧
      ∃ limit : Pos,
        ∀ (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
          (blocks : ℕ → TransferBlock)
          (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
          (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
          (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
          (p : PhysicalIterationState (n := n) (M := M))
          (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
          {order Q : ℕ},
          J ≤ order → J ≤ Q →
          PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
          PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
          (blocks stage).ε = blockExponent stage / 2048 →
          p.amplitude ≤ (limit : ℝ) →
          let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
            μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
          let h := base.amplitude
          let e := blockExponent stage
          let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
          let ref := h ^ (e + 2 * par.β)
          ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
          ∀ (family : Fin levels → PhysicalBand n M)
            (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
            (slot : ∀ t, Fin (family t).count ↪ Bank t),
          let Key := Σ t, Bank t
          let idx := historyRetainedIndex family slot
          let width := fun a : Key ↦ bandWidth par levels h (a.1.val + 1)
          let U := PhysicalBand.total family s
          ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
            (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
          let zone := historyVisibleZone base.chart owner point active halo
          let chart := fun a ↦ base.chart (owner a)
          let frozen := fun a b ↦
            let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
            (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
          (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
          (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
            (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
          (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val + 1)) ^ 2) →
          (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
            (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
            ∃ a ∈ full.support,
              let coeff := fun b : Key ↦ (full b : ℝ) * (ref / (width b) ^ 2)
              (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b) ^ 2 ∧
                h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
              h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
          let src := fun j ↦ owner (idx j)
          let letter := fun j ↦ draw (idx j) (point (idx j))
          let offset := fun j ↦ -(letter j (point (idx j)))
          let φ := historyPad (fun j ↦
            (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
          let tune := historyPad (PhysicalBand.wave family) 1
          let site := base.withMaterialPhases φ tune
          ∀ cover : MixedPrimaryCover site U,
          (∀ j, let a := idx j
            point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
            (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
              x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
            ∀ q₀ ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a q₀‖ ≤ value ∧
              ‖letter j - draw a q₀‖ ≤ (fee / (u : ℝ)) * dist (point a) q₀) →
          ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
            (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
          (∀ a, (N a).stress = tensor ∧
            PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
            closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
          (∀ j, let a := idx j
            ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
              |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
                ((N a).row (point a)) old ξ).det|) →
          ∀ (origins : L → X),
          let mesh := coarseBlockMesh stage site.positive
          let box := standardQuadraticGridBox site.atlas site.center site.scale origins mesh
          let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origins mesh
          let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
            (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
            (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
          let G := historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let own := fun a ↦ G.origin (cell a)
          let orderₛ := quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n stage) i
          (mesh : ℝ) ≤ 1 ∧
          (∀ x : ℝ, x = e ∨ x = e + 2 * par.β → Real.sqrt (h ^ x) ≤ mesh) ∧
          ((∀ a, (label a).support.card ≤ 1) ∨
            ∃ shape : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S X n k,
              ∀ a, 2 ≤ (label a).support.card →
                let W := mixedGridWord site G.labels G.origin shape a
                rates.buffered.words tensor dual basis
                  ({W.blank with seed := 1} : MixedIntegerWord Reg L S X n k)
                  (site.chart (own a)) site.G site.slope h orderₛ ∧
                W.domain ∩ tsupport (fun y ↦ G.partition (cell a) ((site.chart (own a)).symm y))
                  ⊆ W.outerBody ∧
                G.body (cell a) ⊆ W.domain ∧
                (site.chart (own a)).symm '' W.outerBody ⊆ site.window (own a) ∧
                W.exponent = e + 2 * par.β ∧
                h ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
                h ^ par.detLoss ≤ (middle.buffered.det i : ℝ) * W.determinant ∧
                h ^ par.detLoss ≤ (last.buffered.det i : ℝ) * W.determinant ∧
                W.samples = G.body (cell a)) := by
  intro J
  obtain ⟨A, hA1, rates, kernel, stable, det, hdet1, hcar⟩ :=
    exists_pre_par_visible_carrier_oracle_at_reached_site (k := k) (stage := stage) (levels := levels)
      tensor dual basis atlas win carried collar positive J
      (one_le_threeStageSourceOrderCap n stage m₀) fnn vn hg rn up ap
  refine ⟨A, hA1, rates, stable, det, hdet1, ?_⟩
  intro cost hdet second third rawRates middle last par
  obtain ⟨hmid, hlast, limBlanks, hblanks⟩ :=
    history_mixed_blanks_at_three_return_books (q := k) (stage := stage)
      tensor dual basis atlas win carried m₀ rawRates cost second third
      rates kernel stable hdet1 hdet
  obtain ⟨limCar, hcarAt⟩ := hcar par
  refine ⟨hmid, hlast, ⟨min (limCar : ℝ) (limBlanks : ℝ), lt_min limCar.2 limBlanks.2⟩, ?_⟩
  intro centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0 order Q hJord hJQ
    hcorr hstd heps hamp base h e halo ref u hu family s Bank _ slot Key idx width U
    owner center point active pencil draw zone chart frozen hact hfits hsched htests
    src letter offset φ tune site cover hheld N metric domain hrows hframes
    origins mesh box enough Cut V Z i priorB priorC G label cell own orderₛ
  have hampCar : p.amplitude ≤ (limCar : ℝ) := hamp.trans (min_le_left _ _)
  have hampBlanks : site.amplitude ≤ (limBlanks : ℝ) := hamp.trans (min_le_right _ _)
  have hsrc := hcarAt centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0
    hJord hJQ hcorr hstd heps hampCar u hu family s slot owner center point active pencil draw
    hact hfits hsched htests cover hheld N metric domain hrows hframes V Z i priorB priorC
    origins mesh rfl
  exact hblanks site rfl rfl hampBlanks origins U V Z i cover priorB priorC
    (quarticFeedbackSourceOrder_le_threeStageSourceOrderCap n stage m₀ i) hsrc

/-- **Zero-Mismatch Quadratic Stage Solve at `mesh = √(h ^ blockExponent stage)`**:
wires `exists_visible_mixed_blanks_at_reached_site` (at `i = 0`) and `history_mixed_spectrum`
directly into `quadratic_solve_of_history_complete_split` at `mesh = coarseBlockMesh stage site.positive`
with `rawRates := fun _ ↦ rates`, completely eliminating BOTH the `par ↔ (rates, cost)` circularity
AND the `mesh = √(h ^ e)` vs `physicalGridSpacing` mismatch. -/
theorem quadratic_solve_of_visible_blanks_at_coarse_mesh
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (collar : MaterialPhaseCollar atlas win.window)
    (positive : 0 < levels) (m₀ : ℕ)
    {fee value graph row inverse α L_map : ℝ}
    (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let J := threeStageSourceOrderCap n stage m₀
    ∃ A : ℝ, 1 ≤ A ∧
    ∃ rates : MixedInverseRates,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (cost : NativeGridSeedCosts),
      (∀ i : Fin 3, 2 * det ≤ (cost.det i : ℝ)) →
      (cost.meanMovement 0 : ℝ) ≤ 3 → (cost.meanError 0 : ℝ) ≤ 3 →
      let rawRates : Fin 3 → MixedInverseRates := fun _ ↦ rates
      let par := pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀
        rawRates cost
      ∃ limit : Pos,
        ∀ (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
          (blocks : ℕ → TransferBlock)
          (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
          (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
          (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
          (p : PhysicalIterationState (n := n) (M := M))
          (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
          {order Q : ℕ},
          J ≤ order → J ≤ Q →
          PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
          PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
          (blocks stage).ε = blockExponent stage / 2048 →
          p.amplitude ≤ (limit : ℝ) →
          let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
            μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
          let h := base.amplitude
          let e := blockExponent stage
          let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
          let ref := h ^ (e + 2 * par.β)
          ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
          ∀ (family : Fin levels → PhysicalBand n M)
            (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
            (slot : ∀ t, Fin (family t).count ↪ Bank t),
          let Key := Σ t, Bank t
          let idx := historyRetainedIndex family slot
          let width := fun a : Key ↦ bandWidth par levels h (a.1.val + 1)
          let U := PhysicalBand.total family s
          ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
            (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
          let zone := historyVisibleZone base.chart owner point active halo
          let chart := fun a ↦ base.chart (owner a)
          let frozen := fun a b ↦
            let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
            (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
          (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
          (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
            (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
          (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val + 1)) ^ 2) →
          (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
            (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
            ∃ a ∈ full.support,
              let coeff := fun b : Key ↦ (full b : ℝ) * (ref / (width b) ^ 2)
              (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b) ^ 2 ∧
                h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
              h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
          let src := fun j ↦ owner (idx j)
          let letter := fun j ↦ draw (idx j) (point (idx j))
          let offset := fun j ↦ -(letter j (point (idx j)))
          let φ := historyPad (fun j ↦
            (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
          let tune := historyPad (PhysicalBand.wave family) 1
          let site := base.withMaterialPhases φ tune
          ∀ cover : MixedPrimaryCover site U,
          cover.countRate ≤ cost.primaryCount.coefficient →
          (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * (par.β + par.η) →
          (∀ j, let a := idx j
            point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
            (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
              x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
            ∀ q₀ ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a q₀‖ ≤ value ∧
              ‖letter j - draw a q₀‖ ≤ (fee / (u : ℝ)) * dist (point a) q₀) →
          ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
            (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
          (∀ a, (N a).stress = tensor ∧
            PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
            closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
          (∀ j, let a := idx j
            ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
              |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
                ((N a).row (point a)) old ξ).det|) →
          ∀ (origins : L → X),
          let mesh := coarseBlockMesh stage site.positive
          let box := standardQuadraticGridBox site.atlas site.center site.scale origins mesh
          let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origins mesh
          let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          let G := historyMixedSpectrum site origins mesh box enough U U U 0 cover
            (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0)
          let depth := nativeGridFeedbackDepth n stage
          let grade₀ := quarticFeedbackBase m₀ depth 0
          let order₀ := quarticFeedbackSourceOrder m₀ depth 0
          let prices := cost.physicalAtlasPrices base.atlas base.window base.closed base.inside stage m₀
          let book := prepaidGridBook (κ := Reg) («ι» := L) (q := k) (M := M) tensor dual basis
            m₀ depth (fun t ↦ (rawRates t).buffered) prices (nativeGridCountRate L n)
          ∀ (mean : MaterialGridMeanData (q := k) tensor dual basis base φ tune stage m₀
              rawRates cost U U U 0)
            (harm : QuarticComponentData n L G.count) (pm : Fin G.count → QuarticModeField n M),
          (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
            G.reads harm a ∧ harm.ModeReady base.chart base.obs base.reference base.σ base.δ
              grade₀ a (pm a)) →
          quarticModeBill site (0 : Fin 3).succ grade₀ harm
            (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
          (let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
           ∀ a z, z ∈ base.obs a →
             site.observedVelocityWindow U a order₀ v (book.2 0) (par.β + par.η) 0 z) →
          ∃ sol : RegisteredSplitStage (q := k) tensor dual basis base φ tune stage m₀
              rawRates cost U U U 0 Cut,
            sol.spectrum = G ∧ sol.mean = mean ∧
            QuarticComponentSolve base.chart base.obs 1 (quarticSecondForcing base.demand U.weight)
              base.reference m₀ (Real.sqrt base.amplitude) base.σ base.amplitude base.δ 5 5
              {sol.output.weight} ∧
            sol.output.hasLetterOrder 2 ∧
            ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
                  closure (RegisteredGridSpectrum.localSourceSet base φ tune G a)) →
              site.uses sol.output (site.forcing U U U 0)) ∧
            ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ base.obs b →
                NativePacketBound (base.chart b) z (grade₀ + 2) base.δ (pm a).imagField
                  (harm.packetValue b z a)) →
              Nonempty (sol.output.Native base.chart base.obs (grade₀ + 2) base.δ)) := by
  intro J
  obtain ⟨A, hA1, rates, stable, det, hdet1, hblanks⟩ :=
    exists_visible_mixed_blanks_at_reached_site (k := k) (stage := stage) (levels := levels)
      tensor dual basis atlas win carried collar positive m₀ fnn vn hg rn up ap
  refine ⟨A, hA1, rates, stable, det, hdet1, ?_⟩
  intro cost hdet hmove herr rawRates par
  obtain ⟨_, _, limBlanks, hblanksAt⟩ := hblanks cost hdet 0 0
  let frac : Pos := ⟨1, one_pos⟩
  let capQuad := preChosenPrepaidQuadraticCap (κ := Reg) (q := k)
    tensor dual basis atlas win stage m₀ rawRates cost frac
  have hcapPos : 0 < capQuad :=
    (preChosenPrepaidQuadraticCap_spec (κ := Reg) (q := k)
      tensor dual basis atlas win stage m₀ rawRates cost frac).1
  refine ⟨⟨min (limBlanks : ℝ) capQuad, lt_min limBlanks.2 hcapPos⟩, ?_⟩
  intro centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0 order Q hJord hJQ
    hcorr hstd heps hamp base h e halo ref u hu family s Bank _ slot Key idx width U
    owner center point active pencil draw zone chart frozen hact hfits hsched htests
    src letter offset φ tune site cover hmany hloss hheld N metric domain hrows hframes
    origins mesh box enough Cut G depth grade₀ order₀ prices book mean harm pm hsingle hone hvel
  have hampB : p.amplitude ≤ (limBlanks : ℝ) := hamp.trans (min_le_left _ _)
  have hampQ : base.amplitude ≤ capQuad := hamp.trans (min_le_right _ _)
  obtain ⟨hmesh1, hfitsAll, hevidence⟩ :=
    hblanksAt centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0
      hJord hJQ hcorr hstd heps hampB u hu family s slot owner center point active pencil draw
      hact hfits hsched htests cover hheld N metric domain hrows hframes origins U U 0
      (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0)
  have hspec := history_mixed_spectrum site origins mesh box enough U U U 0 cover
    (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0)
  have hevid0 :
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S X n k,
          ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
            let W := mixedGridWord site G.labels G.origin geometry a
            (rawRates 0).buffered.words tensor dual basis
              ({W.blank with seed := 1} : MixedIntegerWord Reg L S X n k)
              (base.chart W.source) base.G base.slope base.amplitude order₀ ∧
            W.domain ∩ tsupport (fun y ↦ G.partition (mixedGridCell G.labels a)
                ((site.chart (G.origin (mixedGridCell G.labels a))).symm y)) ⊆ W.outerBody ∧
            G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
            (base.chart W.source).symm '' W.outerBody ⊆ base.window W.source ∧
            W.exponent = e + 2 * par.β ∧
            base.amplitude ^ par.detLoss ≤ (cost.buffered.det 0 : ℝ) * W.determinant ∧
            W.samples = G.body (mixedGridCell G.labels a) := by
    rcases hevidence with hpure | ⟨shape, hshape⟩
    · exact Or.inl hpure
    · refine Or.inr ⟨shape, fun a ha2 ↦ ?_⟩
      obtain ⟨w1, w2, w3, w4, w5, w6, _, _, w7⟩ := hshape a ha2
      exact ⟨w1, w2, w3, w4, w5, w6, w7⟩
  obtain ⟨sol, eqG, eqM, hsolve, hord, _, huses, hnat, _, _⟩ :=
    quadratic_solve_of_history_complete_split (q := k)
      tensor dual basis atlas win stage m₀ rawRates cost frac hmove herr
      base φ tune rfl rfl hampQ G mean harm pm hsingle hone cover hmany hloss rfl
      hspec.2.1 origins mesh (fun t ↦ t.val.2)
      (fun t ↦ (hspec.2.2 t).2.1) (fun t ↦ (hspec.2.2 t).2.2.1)
      hmesh1 (hfitsAll (e + 2 * par.β) (Or.inr rfl)) hevid0 hvel
  exact ⟨sol, eqG, eqM, hsolve, hord, huses, hnat⟩

end PreParVisibleBlanks

section RoomOverlapAndPrimaryDraw

variable {n stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Clean wrapper around `HistoryLayerVisibility.history_chart_overlap` + `materialPhysicalBump_one`
discharging the room-overlap count hypothesis of `history_palette_bound` and
`historyMixedSpectrum_roomPaletteBound_at_reached_site` directly from bump multiplicity. -/
theorem chart_overlap_of_material_bump_multiplicity
    {Room : Type*} [Fintype Room]
    (site : MixedPhysicalSite Reg L n M)
    (owner : Room → L) (center : Room → X) (u : Pos) (overlap : ℕ)
    (inside : ∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target)
    (many : ∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) :
    ∀ b : L, ∀ x : X,
      (Finset.univ.filter (fun i : Room ↦ owner i = b ∧ dist x (center i) ≤ (u : ℝ))).card ≤
        overlap := by
  intro b x
  have h := history_chart_overlap site owner center u
    (fun i ↦ materialPhysicalBump (site.chart (owner i)) (center i) u)
    overlap inside (fun _ _ src close ↦ materialPhysicalBump_one _ _ _ src close) many b x
  convert h

/-- Unconditional pre-state quantitative room-overlap partition: produces `∃ overlap : ℕ`
strictly BEFORE charts, owners, centers, `u`, or any reached site, such that every chart-buffered
point selection on `M` admits a finite room cover `I : Finset M` and subordinate smooth partition
of unity whose material bumps have multiplicity `≤ overlap` everywhere on `M` and whose chart
room-overlap count is `≤ overlap` everywhere on `L × X`. -/
theorem exists_quantitative_room_overlap_partition :
    ∃ overlap : ℕ,
      ∀ (site : MixedPhysicalSite Reg L n M) (owner : M → L) (point : M → X),
        (∀ x, point x ∈ (site.chart (owner x)).target) →
        (∀ x, (site.chart (owner x)).symm (point x) = x) →
        ∀ u : Pos,
        (∀ x, closedBall (point x) (4 * (u : ℝ)) ⊆ (site.chart (owner x)).target) →
        ∃ (I : Finset M) (P : SmoothPartitionOfUnity ↥I IM M (univ : Set M)),
          let bump := fun i : ↥I ↦ materialPhysicalBump (site.chart (owner i.val)) (point i.val) u
          (∀ p : M, ∃ x ∈ I, p ∈ (site.chart (owner x)).source ∧
            dist ((site.chart (owner x)) p) (point x) < 2 * (u : ℝ)) ∧
          (∀ i, tsupport (P i : M → ℝ) = tsupport (bump i)) ∧
          (∀ p : M, (Finset.univ.filter (fun i : ↥I ↦ p ∈ tsupport (bump i))).card ≤ overlap) ∧
          (∀ b : L, ∀ x : X,
            (Finset.univ.filter (fun i : ↥I ↦
              owner i.val = b ∧ dist x (point i.val) ≤ (u : ℝ))).card ≤ overlap) := by
  obtain ⟨K, hpart⟩ := exists_quantitative_material_partition (n := n) (M := M) (L₀ := L)
  refine ⟨K, ?_⟩
  intro site owner point htarget hsymm u hbuf
  have hmax : ∀ l : L, site.chart l ∈ IsManifold.maximalAtlas IM ∞ M := fun l ↦
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart l) (site.center l) site.scale
  obtain ⟨I, P, hcov, _, htsupp, hmult, _, _⟩ :=
    hpart site.chart hmax owner point htarget hsymm u hbuf
  refine ⟨I, P, hcov, htsupp, hmult, ?_⟩
  exact chart_overlap_of_material_bump_multiplicity site
    (fun i : ↥I ↦ owner i.val) (fun i : ↥I ↦ point i.val) u K
    (fun i ↦ hbuf i.val) hmult

/-- Unified `primary_draw_cover` + `roomPaletteBound` bridge: from bump multiplicity and the
primary-draw support records, discharges simultaneously:
1. the finite address embedding `slot` and `cover : MixedPrimaryCover site U`,
2. `cover.source`, `cover.primary`, `cover.countRate = count.coefficient`,
   `(cover.loss : ℝ) = (count.loss : ℝ) * (par.β + par.η)`,
3. the band wavelength schedule `(family t).wavelength p = (d t : ℝ) ^ 2`,
4. `point j ∈ (site.chart (src j)).target`, `point j ∈ closedBall (center (room j)) (4 * u)`,
   and support containment/radius `‖site.chart (src j) x - point j‖ ≤ d * (2 / h ^ par.β)`,
5. `RegisteredGridSpectrum.roomPaletteBound` for `historyMixedSpectrum` (all `i : Fin 3`)
   AND for `standardQuadraticGridSpectrum`! -/
theorem exists_primary_draw_cover_and_room_palette
    {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (positive : 0 < levels) (maxSheet maxSlot overlap : ℕ) :
    ∃ limit : Pos,
      ∀ (base : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ),
        base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit : ℝ) →
        let site := base.withMaterialPhases phase wave
        let h := base.amplitude
        let e := blockExponent stage
        let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
        let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
          mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
        ∀ {cnt : ℕ} {Room : Type*} [Fintype Room]
          (index : Fin cnt ≃ Room) (owner : Room → L) (center : Room → X) (u : Pos),
        (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
        (∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
          (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
        ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
        (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
        ∀ (family : Fin levels → PhysicalBand n M) (s atom : Fin levels → ℝ), (∀ t, 0 ≤ s t) →
        let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
        let bank := fun t ↦ HistoryLayerLabels (fun i ↦ K (index i)) (fun i ↦ compact (index i))
          (fun i ↦ sheets (index i)) (fun i ↦ slots (index i)) (step t)
        ∀ keep : ∀ t, label t → ℝ → (M → Y) → (M → Y) → Prop,
        (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
            (body : Fin (family t).count → Set M), ∀ p,
          let y := locate p
          let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
          (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
            tsupport ((family t).primary.realPosition p) ⊆ body p ∧
            tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
            z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
            ∀ x ∈ body p, ‖site.chart (owner y.1) x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
          (family t).wavelength p = (d t : ℝ) ^ 2 ∧
          ∃ (m : ℝ) (f g : M → Y),
            m ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
            (family t).primary.realPosition p = Real.sqrt m • f ∧
            (family t).primary.imagPosition p = Real.sqrt m • g ∧
            tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧ keep t y m f g) →
        ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
        let ix := historyRetainedIndex family slot
        let room := fun i ↦ index (ix i).2.1
        let src := fun i ↦ owner (room i)
        let point := fun i ↦ physicalLatticeSite (step (ix i).1 : ℝ) (ix i).2.2.2.1.val
        let roomCap := normalRegionCount n (Fintype.card L) overlap
        let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
        let U := PhysicalBand.total family s
        (∀ t p, (family t).wavelength p = (d t : ℝ) ^ 2) ∧
        ∃ cover : MixedPrimaryCover site U, cover.source = src ∧
          (∀ i, cover.primary i = Sum.inl i.val) ∧
          cover.countRate = count.coefficient ∧
          (cover.loss : ℝ) = (count.loss : ℝ) * (par.β + par.η) ∧
          (∀ i,
            let y := ix i
            let body := (site.chart (cover.source i)).symm '' cover.body i
            let siteLabel := (⟨room i, y.2.2⟩ : label y.1)
            point i ∈ (site.chart (src i)).target ∧
            point i ∈ closedBall (center (room i)) (4 * (u : ℝ)) ∧
            (∀ x ∈ body, x ∈ site.window (src i) ∧
              ‖site.chart (src i) x - point i‖ ≤ (d y.1 : ℝ) * (2 / h ^ par.β)) ∧
            U.weight.wavelength i = (d y.1 : ℝ) ^ 2 ∧ U.label i = sampledPrimaryLabel i ∧
            ∃ (m : ℝ) (f g : M → Y),
              m ∈ Ioc (0 : ℝ) (((step y.1 : ℝ) / d y.1) ^ n * atom y.1) ∧
              U.weight.realField i = Real.sqrt (s y.1) • Real.sqrt m • f ∧
              U.weight.imagField i = Real.sqrt (s y.1) • Real.sqrt m • g ∧
              tsupport f ⊆ body ∧ tsupport g ⊆ body ∧ keep y.1 siteLabel m f g) ∧
          (∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
            (∀ (box : Finset (Fin n → ℤ))
               (enough : ∀ o x, x ∈ tsupport (site.atlas.part o) →
                 gridCardinalStencil (nativeChart (site.chart o) (origins o) mesh x) ⊆ box)
               (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
               (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
               (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
               RegisteredGridSpectrum.roomPaletteBound base phase wave
                 (historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC)
                 cover) ∧
            RegisteredGridSpectrum.roomPaletteBound base phase wave
              (standardQuadraticGridSpectrum site U cover.hasLetterOrder origins mesh) cover) := by
  obtain ⟨limDraw, hdraw⟩ := primary_draw_cover (M := M) (L := L) par dv power positive
    maxSheet maxSlot overlap
  obtain ⟨limPal, hpal⟩ := historyMixedSpectrum_roomPaletteBound_at_reached_site
    (L := L) (M := M) atlas win carried par positive
  refine ⟨⟨min (limDraw : ℝ) (limPal : ℝ), lt_min limDraw.2 limPal.2⟩, ?_⟩
  intro base phase wave ha hw hamp site h e d step cnt Room _ index owner center u hu
    hinside hmany K compact sheets slots hsh hsl family s atom hs label bank keep hret
  have hampDraw : site.amplitude ≤ (limDraw : ℝ) := hamp.trans (min_le_left _ _)
  have hampPal : base.amplitude ≤ (limPal : ℝ) := hamp.trans (min_le_right _ _)
  obtain ⟨slot, hsched, cover, hsrc, hprim, hrate, hloss, hplaced⟩ :=
    hdraw site hampDraw index owner center u hu hinside hmany K compact sheets slots
      hsh hsl family s atom hs keep hret
  have hovRoom := chart_overlap_of_material_bump_multiplicity site owner center u overlap
    hinside hmany
  have hovFin : ∀ b : L, ∀ x : X,
      (Finset.univ.filter (fun i : Fin cnt ↦
        owner (index i) = b ∧ dist x (center (index i)) ≤ (u : ℝ))).card ≤ overlap := by
    intro b x
    refine le_trans ?_ (hovRoom b x)
    refine Finset.card_le_card_of_injOn index ?_ index.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  refine ⟨slot, hsched, cover, hsrc, hprim, hrate, hloss, ?_, ?_⟩
  · intro i
    obtain ⟨hpt, hnear, hwav, hlab, hrest⟩ := hplaced i
    exact ⟨hinside _ hpt, hpt, hnear, hwav, hlab, hrest⟩
  · intro origins mesh hmesh
    let U := PhysicalBand.total family s
    have hheldPal : ∀ j,
        physicalLatticeSite (step (historyRetainedIndex family slot j).1 : ℝ)
          (historyRetainedIndex family slot j).2.2.2.1.val ∈
          closedBall (center (index (historyRetainedIndex family slot j).2.1)) (4 * (u : ℝ)) ∧
        ∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
          x ∈ site.window (owner (index (historyRetainedIndex family slot j).2.1)) ∧
          ‖site.chart (owner (index (historyRetainedIndex family slot j).2.1)) x -
            physicalLatticeSite (step (historyRetainedIndex family slot j).1 : ℝ)
              (historyRetainedIndex family slot j).2.2.2.1.val‖ ≤
            bandWidth par levels h ((historyRetainedIndex family slot j).1.val + 1) *
              (2 / h ^ par.β) :=
      fun j ↦ ⟨(hplaced j).1, (hplaced j).2.1⟩
    have hhistBound : ∀ (box : Finset (Fin n → ℤ))
        (enough : ∀ o x, x ∈ tsupport (site.atlas.part o) →
          gridCardinalStencil (nativeChart (site.chart o) (origins o) mesh x) ⊆ box)
        (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
        (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
        (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
        RegisteredGridSpectrum.roomPaletteBound base phase wave
          (historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC) cover := by
      intro box enough V Z i priorB priorC
      exact hpal base phase wave ha hw hampPal u hu
        (fun j : Fin cnt ↦ owner (index j)) (fun j : Fin cnt ↦ center (index j)) overlap hovFin
        (fun j : Fin cnt ↦ K (index j)) (fun j : Fin cnt ↦ compact (index j))
        (fun j : Fin cnt ↦ sheets (index j)) (fun j : Fin cnt ↦ slots (index j))
        maxSheet maxSlot (fun j ↦ hsh (index j)) (fun j ↦ hsl (index j))
        step (fun _ ↦ rfl) dv power (PhysicalBand.total family s) cover
        (historyRetainedIndex family slot) hrate hloss hheldPal
        origins mesh hmesh box enough V Z i priorB priorC
    refine ⟨hhistBound, ?_⟩
    let box := standardQuadraticGridBox site.atlas site.center site.scale origins mesh
    let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origins mesh
    exact roomPaletteBound_of_palette_subset
      (G₁ := historyMixedSpectrum site origins mesh box enough U U U 0 cover
        (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0))
      (G₂ := standardQuadraticGridSpectrum site U cover.hasLetterOrder origins mesh)
      (fun _ ↦ Subset.rfl)
      (fun t ↦ occupiedFeedbackPalette_subset_fourierCellPrimaryPalette site origins mesh
        t.1.1 t.1.2 U cover)
      (hhistBound box enough U U 0 (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0))

end RoomOverlapAndPrimaryDraw

section DrawAndNormalRowDischarges

variable {n k stage : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X

/-- Pure parameter-stripped convex mean-value lemma discharging the covector-draw bound and
Lipschitz estimate required by `history_visible_carrier` from a `C¹` derivative bound on
`closedBall c (8 * u)`. -/
theorem draw_bound_and_lipschitz_of_fderiv_bound
    (draw : X → Cov) (c pt : X) (u : Pos) {value fee : ℝ}
    (hpt : pt ∈ closedBall c (4 * (u : ℝ)))
    (hdiff : ∀ q ∈ closedBall c (8 * (u : ℝ)), DifferentiableAt ℝ draw q)
    (hval : ∀ q ∈ closedBall c (8 * (u : ℝ)), ‖draw q‖ ≤ value)
    (hder : ∀ q ∈ closedBall c (8 * (u : ℝ)), ‖fderiv ℝ draw q‖ ≤ fee / (u : ℝ)) :
    ∀ q ∈ closedBall c (8 * (u : ℝ)),
      ‖draw q‖ ≤ value ∧ ‖draw pt - draw q‖ ≤ (fee / (u : ℝ)) * dist pt q := by
  intro q hq
  refine ⟨hval q hq, ?_⟩
  have hpt8 : pt ∈ closedBall c (8 * (u : ℝ)) :=
    closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ)) hpt
  have hmvt := (convex_closedBall c (8 * (u : ℝ))).norm_image_sub_le_of_norm_fderiv_le
    hdiff hder hq hpt8
  simpa only [dist_eq_norm] using hmvt

/-- Zero-fee corollary of `draw_bound_and_lipschitz_of_fderiv_bound` for room-constant (frozen)
covector draws `draw = fun _ ↦ ξ₀`. -/
theorem draw_bound_and_lipschitz_of_constant
    (ξ₀ : Cov) (c pt : X) (u : Pos) {value : ℝ} (hξ : ‖ξ₀‖ ≤ value) :
    ∀ q ∈ closedBall c (8 * (u : ℝ)),
      ‖(fun _ : X ↦ ξ₀) q‖ ≤ value ∧
      ‖(fun _ : X ↦ ξ₀) pt - (fun _ : X ↦ ξ₀) q‖ ≤ ((0 : ℝ) / (u : ℝ)) * dist pt q := by
  intro q _
  simp only [sub_self, norm_zero, zero_div, zero_mul, le_refl, and_true]
  exact hξ

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
/-- Clean scale conversion discharging `PurchasedNormalRowBounds N metric order (ball c (128 * u)) (128 * u)`
and `closedBall c (8 * u) ⊆ ball c (128 * u)` directly from the `min t (1/2)` observation bound
via `MaterialHaarRoom.material_radius_entry` and `MaterialHaarRoom.registered_material_rows`. -/
theorem purchased_normal_rows_at_room_scale
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (order : ℕ) {h : ℝ} (hp : 0 < h)
    (hsmall : h ≤ ((material_radius_entry stage).choose : ℝ))
    (c : X) (u : Pos)
    (hu : (u : ℝ) = 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {row inverse : ℝ}
    (hrows : PurchasedNormalRowBounds N metric order
      (ball c (33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640)))
      (min (33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640)) (1 / 2))
      row inverse) :
    ball c (33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640)) =
      ball c (128 * (u : ℝ)) ∧
    closedBall c (8 * (u : ℝ)) ⊆ ball c (128 * (u : ℝ)) ∧
    PurchasedNormalRowBounds N metric order (ball c (128 * (u : ℝ))) (128 * (u : ℝ))
      row inverse := by
  set t := 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640)
  obtain ⟨_, hcap, hmin, ht128, _, _⟩ := (material_radius_entry stage).choose_spec h hp hsmall
  have h128 : 128 * (u : ℝ) = t := by rw [hu]; ring
  refine ⟨by rw [h128], closedBall_subset_ball (by linarith only [u.property]), ?_⟩
  rw [h128]
  rwa [hmin] at hrows

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
/-- Exact point-matrix pencil comparison (`graph = 1`): when the tested pencil `pencil` equals
`materialGridCenterMatrix tensor dual basis (N.row pt) old`, the comparison inequality required
by `history_visible_carrier` holds identically with `graph = 1`. -/
theorem pencil_det_bound_of_point_matrix
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ) (pt : X)
    (old : (N.row pt).ker ≃ₗᵢ[ℝ] X) (ξ : Cov) :
    |(materialGridCenterMatrix tensor dual basis (N.row pt) old ξ).det| ≤
      (1 : ℝ) * |(materialGridCenterMatrix tensor dual basis (N.row pt) old ξ).det| := by
  rw [one_mul]

/-- Parameter-stripped room-center-to-point pencil drift bound: wires
`HistoryPencilMotion.history_pencil_motion` + `HistoryRowGrades.history_row_grades` + convex MVT
on `closedBall c (8 * u)` to bound the determinant of the room-center matrix at `N.row c` in terms
of the lattice-point matrix at `N.row pt` plus `inverse * (row * (4 * u))`. -/
theorem pencil_det_drift_from_room_center
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (cap : ℝ) :
    ∃ price : ℝ, 1 ≤ price ∧
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
        (N : NormalMeanChart S k F e σ) (metric : S ≃L[ℝ] StrongDual ℝ S)
        {order : ℕ} (domain : Set X) (c pt : X) (u : Pos) {row inverse : ℝ},
        0 ≤ row → 0 ≤ inverse →
        PurchasedNormalRowBounds N metric order domain (128 * (u : ℝ)) row inverse →
        closedBall c (8 * (u : ℝ)) ⊆ domain → domain ⊆ N.domain →
        pt ∈ closedBall c (4 * (u : ℝ)) →
        inverse * (row * (4 * (u : ℝ))) ≤ 1 →
        ∀ (oldCenter : (N.row c).ker ≃ₗᵢ[ℝ] X) (oldPt : (N.row pt).ker ≃ₗᵢ[ℝ] X) (ξ : Cov),
          ‖ξ‖ ≤ cap →
          |(materialGridCenterMatrix tensor dual basis (N.row c) oldCenter ξ).det| ≤
            price * (|(materialGridCenterMatrix tensor dual basis (N.row pt) oldPt ξ).det| +
              inverse * (row * (4 * (u : ℝ)))) := by
  obtain ⟨price, hprice1, hmotion⟩ := history_pencil_motion tensor dual basis cap
  refine ⟨price, hprice1, ?_⟩
  intro F e σ N metric order domain c pt u row inverse hrn hinv hrows hsub hdom hpt hsmall
    oldCenter oldPt ξ hξ
  let ball8 := closedBall c (8 * (u : ℝ))
  have hwithin : ball8 ⊆ N.domain := hsub.trans hdom
  have hu128 : 0 < 128 * (u : ℝ) := by linarith only [u.property]
  obtain ⟨hlow, _, _, hright⟩ := history_row_grades hrows ⟨128 * (u : ℝ), hu128⟩
    (by linarith only [hu128]) (le_refl order) hsub
  have hderiv : ∀ w ∈ ball8, ‖fderiv ℝ N.row w‖ ≤ row := fun w hw ↦ by
    simpa only [one_pow, one_mul, norm_iteratedFDeriv_one] using hlow.2 1 le_rfl w hw
  have hc8 : c ∈ ball8 := mem_closedBall_self (by linarith only [u.property])
  have hpt8 : pt ∈ ball8 :=
    closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ)) hpt
  have hmove : ‖N.row pt - N.row c‖ ≤ row * ‖pt - c‖ :=
    (convex_closedBall c (8 * (u : ℝ))).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (hwithin hw))).differentiableAt
        (by simp))
      hderiv hc8 hpt8
  have hdist : ‖pt - c‖ ≤ 4 * (u : ℝ) := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hpt
  have hrowDiff : ‖N.row pt - N.row c‖ ≤ row * (4 * (u : ℝ)) :=
    hmove.trans (mul_le_mul_of_nonneg_left hdist hrn)
  let sec := metricRowRightInverse metric (N.row pt)
  obtain ⟨hexactRight, hsecBound⟩ := hright pt hpt8
  have hprod : ‖sec‖ * ‖N.row pt - N.row c‖ ≤ inverse * (row * (4 * (u : ℝ))) :=
    mul_le_mul hsecBound hrowDiff (norm_nonneg _) hinv
  have hstep := hmotion (N.row c) (N.row pt) sec hexactRight (hprod.trans hsmall)
    oldCenter oldPt ξ hξ
  exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hprod)
    (zero_le_one.trans hprice1))

/-- Sharp pre-`par` room-center-to-point determinant comparison: combines
`pencil_det_drift_from_room_center` with `HistoryCenterEntry.history_center_gate` to prove that
whenever a room-center pencil satisfies the determinant floor `h ^ par.detLoss < |(M_c ξ).det|`
with `‖ξ‖ ≤ cap`, the lattice-point matrix `M_pt ξ` automatically absorbs the drift cleanly
with multiplicative constant `2 * price` (chosen strictly BEFORE `par` and BEFORE any state!). -/
theorem exists_room_center_pencil_det_upgrade
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (cap : ℝ) {row inverse : ℝ} (hrn : 0 ≤ row) (hinv : 0 ≤ inverse) :
    ∃ price : ℝ, 1 ≤ price ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
      ∃ limit : Pos,
        ∀ {h : ℝ}, 0 < h → h ≤ (limit : ℝ) →
        ∀ u : Pos,
          (u : ℝ) = 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
        ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
          (N : NormalMeanChart S k F e σ) (metric : S ≃L[ℝ] StrongDual ℝ S)
          {order : ℕ} (domain : Set X) (c pt : X),
          PurchasedNormalRowBounds N metric order domain (128 * (u : ℝ)) row inverse →
          closedBall c (8 * (u : ℝ)) ⊆ domain → domain ⊆ N.domain →
          pt ∈ closedBall c (4 * (u : ℝ)) →
          ∀ (oldCenter : (N.row c).ker ≃ₗᵢ[ℝ] X) (oldPt : (N.row pt).ker ≃ₗᵢ[ℝ] X) (ξ : Cov),
            ‖ξ‖ ≤ cap →
            h ^ par.detLoss < |(materialGridCenterMatrix tensor dual basis (N.row c) oldCenter ξ).det| →
            |(materialGridCenterMatrix tensor dual basis (N.row c) oldCenter ξ).det| ≤
              (2 * price) * |(materialGridCenterMatrix tensor dual basis (N.row pt) oldPt ξ).det| := by
  obtain ⟨price, hprice1, hdrift⟩ :=
    pencil_det_drift_from_room_center (k := k) (M := M) tensor dual basis cap
  refine ⟨price, hprice1, ?_⟩
  intro par
  let coeff : ℝ := inverse * row * (33 / 32)
  have hcoeff_nn : 0 ≤ coeff := by positivity
  have hfac_pos : 0 < 1 / price := one_div_pos.mpr (zero_lt_one.trans_le hprice1)
  obtain ⟨entry, hentryPos, hentryLe1, hgate⟩ :=
    history_center_gate par (fee := 1) le_rfl (factor := 1 / price) hfac_pos hcoeff_nn
  refine ⟨⟨entry, hentryPos⟩, ?_⟩
  intro h hp hle u hu F e σ N metric order domain c pt hrows hsub hdom hpt
    oldCenter oldPt ξ hξ hdetFloor
  have hExp : blockExponent stage / 640 - par.β ≤
      blockExponent stage / 2 - blockExponent stage / 640 := by
    have he : 0 < blockExponent stage := blockExponent_pos stage
    have hb : 0 < par.β := par.beta_pos
    linarith only [he, hb]
  have hgateAt := hgate h hp hle (blockExponent stage / 2 - blockExponent stage / 640) hExp
  have hdriftEq : inverse * (row * (4 * (u : ℝ))) =
      coeff * h ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
    rw [hu]
    dsimp only [coeff]
    ring
  have hresEq : (1 / price) * materialCenterReserve h par.detLoss 1 =
      h ^ par.detLoss / (2 * price) := by
    unfold materialCenterReserve
    ring
  have hdriftBound : inverse * (row * (4 * (u : ℝ))) ≤ h ^ par.detLoss / (2 * price) := by
    rw [hdriftEq]
    exact hgateAt.trans_eq hresEq
  have hdetLoss_nn : 0 ≤ par.detLoss :=
    add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have hhpow_le1 : h ^ par.detLoss ≤ 1 := Real.rpow_le_one hp.le (hle.trans hentryLe1) hdetLoss_nn
  have hdriftLe1 : inverse * (row * (4 * (u : ℝ))) ≤ 1 := by
    refine hdriftBound.trans ?_
    have h2p : (1 : ℝ) ≤ 2 * price := by linarith only [hprice1]
    exact (div_le_one (by linarith only [hprice1])).mpr (hhpow_le1.trans h2p)
  have hstep := hdrift N metric domain c pt u hrn hinv hrows hsub hdom hpt hdriftLe1
    oldCenter oldPt ξ hξ
  have hpDrift : price * (inverse * (row * (4 * (u : ℝ)))) ≤ h ^ par.detLoss / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdriftBound (zero_le_one.trans hprice1)
    have hsimp : price * (h ^ par.detLoss / (2 * price)) = h ^ par.detLoss / 2 := by
      have hp0 : price ≠ 0 := (zero_lt_one.trans_le hprice1).ne'
      field_simp [hp0]
    exact hmul.trans_eq hsimp
  linarith only [hstep, hpDrift, hdetFloor]

end DrawAndNormalRowDischarges

section UnifiedPrimaryDrawBlanks

variable {n k stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ ⊕ ℕ)

/-- **Unified Round 4 Master Bridge (Parts A + B)**:
Combines `exists_visible_mixed_blanks_at_reached_site` (zero-circularity, zero-mesh-mismatch
3-stage mixed blanks across `(cost, middle, last)`), `exists_primary_draw_cover_and_room_palette`
(`primary_draw_cover` + `history_chart_overlap` + `roomPaletteBound`),
`purchased_normal_rows_at_room_scale` (`material_radius_entry` + `registered_material_rows`),
`draw_bound_and_lipschitz_of_fderiv_bound`, and `pencil_det_bound_of_point_matrix` into ONE
pre-`par`, pre-`cost`, pre-state master theorem! -/
theorem exists_pre_par_visible_blanks_of_primary_draw_rooms
    {Test : Type*} [Fintype Test]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (collar : MaterialPhaseCollar atlas win.window)
    (dv : Test → ℕ) (power : Test → Pos)
    (positive : 0 < levels) (m₀ maxSheet maxSlot overlap : ℕ)
    {fee value row inverse α L_map : ℝ}
    (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let J := threeStageSourceOrderCap n stage m₀
    ∃ A : ℝ, 1 ≤ A ∧
    ∃ rates : MixedInverseRates,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (cost : NativeGridSeedCosts), (∀ i : Fin 3, 2 * det ≤ (cost.det i : ℝ)) →
    ∀ (second third : ℝ≥0),
      let rawRates : Fin 3 → MixedInverseRates := fun _ ↦ rates
      let middle := RegisteredGridSpectrum.historyFineReturnBook cost 0 second
      let last := RegisteredGridSpectrum.historyFineReturnBook middle 1 third
      let par := pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀
        rawRates cost
      pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀ rawRates middle = par ∧
      pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀ rawRates last = par ∧
      ∃ limit : Pos,
        ∀ (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
          (blocks : ℕ → TransferBlock)
          (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
          (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
          (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
          (p : PhysicalIterationState (n := n) (M := M))
          (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
          {order Q : ℕ},
          J ≤ order → J ≤ Q →
          PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
          PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
          (blocks stage).ε = blockExponent stage / 2048 →
          p.amplitude ≤ (limit : ℝ) →
          let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
            μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
          let h := base.amplitude
          let e := blockExponent stage
          let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
          let ref := h ^ (e + 2 * par.β)
          let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
          let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
            mul_pos (d t).property (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
          let tRad := 33 * h ^ (e / 2 - e / 640)
          ∀ u : Pos, (u : ℝ) = tRad / 128 →
          ∀ {cnt : ℕ} {Room : Type*} [Fintype Room]
            (index : Fin cnt ≃ Room) (owner : Room → L) (center : Room → X)
            (K : Room → Set X) (compact : ∀ r, IsCompact (K r)) (sheets slots : Room → ℕ),
          (∀ r, sheets r ≤ maxSheet) → (∀ r, slots r ≤ maxSlot) →
          (∀ r, closedBall (center r) (8 * (u : ℝ)) ⊆
            (base.chart (owner r)).target ∩ (base.chart (owner r)).symm ⁻¹' base.window (owner r)) →
          (∀ x, (Finset.univ.filter (fun r ↦ x ∈ tsupport
            (materialPhysicalBump (base.chart (owner r)) (center r) u))).card ≤ overlap) →
          ∀ (family : Fin levels → PhysicalBand n M) (s atom : Fin levels → ℝ), (∀ t, 0 ≤ s t) →
          let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
          let bank := fun t ↦ HistoryLayerLabels (fun i ↦ K (index i)) (fun i ↦ compact (index i))
            (fun i ↦ sheets (index i)) (fun i ↦ slots (index i)) (step t)
          let Key := Σ t, bank t
          let roomOf := fun a : Key ↦ index a.2.1
          let ownerOf := fun a : Key ↦ owner (roomOf a)
          let centerOf := fun a : Key ↦ center (roomOf a)
          let pointOf := fun a : Key ↦ physicalLatticeSite (step a.1 : ℝ) a.2.2.2.1.val
          let chartOf := fun a : Key ↦ base.chart (ownerOf a)
          let widthOf := fun a : Key ↦ bandWidth par levels h (a.1.val + 1)
          let U := PhysicalBand.total family s
          ∀ (active : Key → Set X) (draw : Key → X → Cov)
            (N : ∀ r : Room, NormalMeanChart S k base.reference (base.chart (owner r)) base.σ)
            (metric : S ≃L[ℝ] StrongDual ℝ S)
            (old : ∀ a : Key, ((N (roomOf a)).row (pointOf a)).ker ≃ₗᵢ[ℝ] X),
          (∀ a, closedBall (centerOf a) (8 * (u : ℝ)) ⊆ active a) →
          (∀ r, (N r).stress = tensor ∧
            ball (center r) tRad ⊆ (N r).domain ∧
            PurchasedNormalRowBounds (N r) metric order (ball (center r) tRad)
              (min tRad (1 / 2)) row inverse) →
          (∀ a, (∀ q₀ ∈ closedBall (centerOf a) (8 * (u : ℝ)), DifferentiableAt ℝ (draw a) q₀) ∧
            (∀ q₀ ∈ closedBall (centerOf a) (8 * (u : ℝ)), ‖draw a q₀‖ ≤ value) ∧
            (∀ q₀ ∈ closedBall (centerOf a) (8 * (u : ℝ)), ‖fderiv ℝ (draw a) q₀‖ ≤ fee / (u : ℝ))) →
          let zone := historyVisibleZone base.chart ownerOf pointOf active halo
          let frozen := fun a b ↦
            let cross := ((chartOf b) : M → X) ∘ ((chartOf a).symm : X → M)
            (draw b (cross (pointOf a))).comp (fderiv ℝ cross (pointOf a))
          let pencil := fun a ξ ↦
            materialGridCenterMatrix tensor dual basis ((N (roomOf a)).row (pointOf a)) (old a) ξ
          (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
            (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
            ∃ a ∈ full.support,
              let coeff := fun b : Key ↦ (full b : ℝ) * (ref / (widthOf b) ^ 2)
              (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (widthOf b) ^ 2 ∧
                h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
              h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
          (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
              (body : Fin (family t).count → Set M), ∀ j,
            let y := locate j
            let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
            (IsClosed (body j) ∧ body j ⊆ base.window (owner y.1) ∧
              tsupport ((family t).primary.realPosition j) ⊆ body j ∧
              tsupport ((family t).primary.imagPosition j) ⊆ body j ∧
              z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
              ∀ x ∈ body j, ‖base.chart (owner y.1) x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
            (family t).wavelength j = (d t : ℝ) ^ 2 ∧
            ∃ (m : ℝ) (f g : M → Y),
              m ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
              (family t).primary.realPosition j = Real.sqrt m • f ∧
              (family t).primary.imagPosition j = Real.sqrt m • g ∧
              tsupport f ⊆ body j ∧ tsupport g ⊆ body j) →
          ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
          let idx := historyRetainedIndex family slot
          let src := fun j ↦ ownerOf (idx j)
          let letter := fun j ↦ draw (idx j) (pointOf (idx j))
          let offset := fun j ↦ -(letter j (pointOf (idx j)))
          let φ := historyPad (fun j ↦
            (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
          let tune := historyPad (PhysicalBand.wave family) 1
          let site := base.withMaterialPhases φ tune
          let roomCap := normalRegionCount n (Fintype.card L) overlap
          let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
          ∃ cover : MixedPrimaryCover site U,
            cover.source = src ∧
            (∀ j, cover.primary j = Sum.inl j.val) ∧
            cover.countRate = count.coefficient ∧
            (cover.loss : ℝ) = (count.loss : ℝ) * (par.β + par.η) ∧
            ∀ (origins : L → X),
            let mesh := coarseBlockMesh stage site.positive
            let box := standardQuadraticGridBox site.atlas site.center site.scale origins mesh
            let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origins mesh
            let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
            RegisteredGridSpectrum.roomPaletteBound base φ tune
              (standardQuadraticGridSpectrum site U cover.hasLetterOrder origins mesh) cover ∧
            ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
              (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
              (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
            let G := historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC
            let labelG := mixedGridLabel G.labels
            let cellG := mixedGridCell G.labels
            let ownG := fun a ↦ G.origin (cellG a)
            let orderₛ := quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n stage) i
            RegisteredGridSpectrum.roomPaletteBound base φ tune G cover ∧
            (mesh : ℝ) ≤ 1 ∧
            (∀ x : ℝ, x = e ∨ x = e + 2 * par.β → Real.sqrt (h ^ x) ≤ mesh) ∧
            ((∀ a, (labelG a).support.card ≤ 1) ∨
              ∃ shape : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S X n k,
                ∀ a, 2 ≤ (labelG a).support.card →
                  let W := mixedGridWord site G.labels G.origin shape a
                  rates.buffered.words tensor dual basis
                    ({W.blank with seed := 1} : MixedIntegerWord Reg L S X n k)
                    (site.chart (ownG a)) site.G site.slope h orderₛ ∧
                  W.domain ∩ tsupport (fun y ↦ G.partition (cellG a) ((site.chart (ownG a)).symm y))
                    ⊆ W.outerBody ∧
                  G.body (cellG a) ⊆ W.domain ∧
                  (site.chart (ownG a)).symm '' W.outerBody ⊆ site.window (ownG a) ∧
                  W.exponent = e + 2 * par.β ∧
                  h ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
                  h ^ par.detLoss ≤ (middle.buffered.det i : ℝ) * W.determinant ∧
                  h ^ par.detLoss ≤ (last.buffered.det i : ℝ) * W.determinant ∧
                  W.samples = G.body (cellG a)) := by
  intro J
  obtain ⟨A, hA1, rates, stable, det, hdet1, hblanks⟩ :=
    exists_visible_mixed_blanks_at_reached_site (k := k) (stage := stage) (levels := levels)
      tensor dual basis atlas win carried collar positive m₀ fnn vn le_rfl rn up ap
  refine ⟨A, hA1, rates, stable, det, hdet1, ?_⟩
  intro cost hdet second third rawRates middle last par
  obtain ⟨hmid, hlast, limBlanks, hblanksAt⟩ := hblanks cost hdet second third
  obtain ⟨limDraw, hdraw⟩ := primary_draw_cover (M := M) (L := L) par dv power positive
    maxSheet maxSlot overlap
  obtain ⟨limPal, hpal⟩ := historyMixedSpectrum_roomPaletteBound_at_reached_site
    (L := L) (M := M) atlas win carried par positive
  let limRad := (material_radius_entry stage).choose
  refine ⟨hmid, hlast,
    ⟨min (min (limBlanks : ℝ) (limDraw : ℝ)) (min (limPal : ℝ) (limRad : ℝ)),
      lt_min (lt_min limBlanks.2 limDraw.2) (lt_min limPal.2 limRad.2)⟩, ?_⟩
  intro centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0 order Q hJord hJQ
    hcorr hstd heps hamp base h e halo ref d step tRad u hu cnt Room _ index owner center
    K compact sheets slots hsh hsl hbuf8 hmany family s atom hsn label bank Key roomOf
    ownerOf centerOf pointOf chartOf widthOf U active draw N metric old hact hN hdrawSmooth
    zone frozen pencil htests hret
  have hampB : p.amplitude ≤ (limBlanks : ℝ) :=
    hamp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hampD : base.amplitude ≤ (limDraw : ℝ) :=
    hamp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hampP : base.amplitude ≤ (limPal : ℝ) :=
    hamp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hampR : h ≤ (limRad : ℝ) :=
    hamp.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbuf4 : ∀ r : Room, closedBall (center r) (4 * (u : ℝ)) ⊆ (base.chart (owner r)).target :=
    fun r ↦ (closedBall_subset_closedBall
      (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))).trans ((hbuf8 r).trans inter_subset_left)
  obtain ⟨slot, hsched, cover0, hsrc0, hprim0, hrate0, hloss0, hplaced0⟩ :=
    hdraw base hampD index owner center u hu hbuf4 hmany
      K compact sheets slots hsh hsl family s atom hsn (fun _ _ _ _ _ ↦ True) (by
        intro t
        obtain ⟨locate, body, hrec⟩ := hret t
        refine ⟨locate, body, fun j ↦ ?_⟩
        obtain ⟨h1, h2, m, f, g₀, hm, hr, hi, tf, tg⟩ := hrec j
        exact ⟨h1, h2, m, f, g₀, hm, hr, hi, tf, tg, trivial⟩)
  let idx := historyRetainedIndex family slot
  let src := fun j ↦ ownerOf (idx j)
  let letter := fun j ↦ draw (idx j) (pointOf (idx j))
  let offset := fun j ↦ -(letter j (pointOf (idx j)))
  let φ := historyPad (fun j ↦
    (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
  let tune := historyPad (PhysicalBand.wave family) 1
  let site := base.withMaterialPhases φ tune
  let cover : MixedPrimaryCover site U :=
    { source := cover0.source
      body := cover0.body
      primary := cover0.primary
      closed := cover0.closed
      realBody := cover0.realBody
      imagBody := cover0.imagBody
      label := cover0.label
      countRate := cover0.countRate
      loss := cover0.loss
      count := cover0.count }
  have hheld : ∀ j, let a := idx j
      pointOf a ∈ (chartOf a).target ∧ pointOf a ∈ closedBall (centerOf a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
        x ∈ site.window (ownerOf a) ∧ ‖chartOf a x - pointOf a‖ ≤ widthOf a * (2 / h ^ par.β)) ∧
      ∀ q₀ ∈ closedBall (centerOf a) (8 * (u : ℝ)), ‖draw a q₀‖ ≤ value ∧
        ‖letter j - draw a q₀‖ ≤ (fee / (u : ℝ)) * dist (pointOf a) q₀ := by
    intro j a
    obtain ⟨hpt4, hbody, _, _, _⟩ := hplaced0 j
    refine ⟨hbuf4 (roomOf a) hpt4, hpt4, hbody, ?_⟩
    exact draw_bound_and_lipschitz_of_fderiv_bound (draw a) (centerOf a) (pointOf a) u
      hpt4 (hdrawSmooth a).1 (hdrawSmooth a).2.1 (hdrawSmooth a).2.2
  have hrows : ∀ a : Key, (N (roomOf a)).stress = tensor ∧
      PurchasedNormalRowBounds (N (roomOf a)) metric order
        (ball (centerOf a) (128 * (u : ℝ))) (128 * (u : ℝ)) row inverse ∧
      closedBall (centerOf a) (8 * (u : ℝ)) ⊆ ball (centerOf a) (128 * (u : ℝ)) ∧
      ball (centerOf a) (128 * (u : ℝ)) ⊆ (N (roomOf a)).domain := by
    intro a
    obtain ⟨hstress, hdom, hrowMin⟩ := hN (roomOf a)
    obtain ⟨hballEq, hsub8, hrow128⟩ :=
      purchased_normal_rows_at_room_scale (stage := stage) (N (roomOf a)) metric order
        base.positive hampR (centerOf a) u hu hrowMin
    exact ⟨hstress, hrow128, hsub8, by rwa [← hballEq]⟩
  have hovRoom := chart_overlap_of_material_bump_multiplicity site owner center u overlap
    hbuf4 hmany
  have hovFin : ∀ b : L, ∀ x : X,
      (Finset.univ.filter (fun j : Fin cnt ↦
        owner (index j) = b ∧ dist x (center (index j)) ≤ (u : ℝ))).card ≤ overlap := by
    intro b x
    refine le_trans ?_ (hovRoom b x)
    refine Finset.card_le_card_of_injOn index ?_ index.injective.injOn
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  refine ⟨slot, cover, hsrc0, hprim0, hrate0, hloss0, ?_⟩
  intro origins mesh box enough Cut
  have hheldPal : ∀ j,
      pointOf (idx j) ∈ closedBall (centerOf (idx j)) (4 * (u : ℝ)) ∧
      ∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
        x ∈ site.window (ownerOf (idx j)) ∧
        ‖site.chart (ownerOf (idx j)) x - pointOf (idx j)‖ ≤ widthOf (idx j) * (2 / h ^ par.β) :=
    fun j ↦ ⟨(hheld j).2.1, (hheld j).2.2.1⟩
  have hpalAll : ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
      (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
      (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
      RegisteredGridSpectrum.roomPaletteBound base φ tune
        (historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC) cover := by
    intro V Z i priorB priorC
    exact hpal base φ tune rfl rfl hampP u hu
      (fun j : Fin cnt ↦ owner (index j)) (fun j : Fin cnt ↦ center (index j)) overlap hovFin
      (fun j : Fin cnt ↦ K (index j)) (fun j : Fin cnt ↦ compact (index j))
      (fun j : Fin cnt ↦ sheets (index j)) (fun j : Fin cnt ↦ slots (index j))
      maxSheet maxSlot (fun j ↦ hsh (index j)) (fun j ↦ hsl (index j))
      step (fun _ ↦ rfl) dv power U cover idx hrate0 hloss0 hheldPal
      origins mesh rfl box enough V Z i priorB priorC
  refine ⟨roomPaletteBound_of_palette_subset
    (G₁ := historyMixedSpectrum site origins mesh box enough U U U 0 cover
      (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0))
    (G₂ := standardQuadraticGridSpectrum site U cover.hasLetterOrder origins mesh)
    (fun _ ↦ Subset.rfl)
    (fun t ↦ occupiedFeedbackPalette_subset_fourierCellPrimaryPalette site origins mesh
      t.1.1 t.1.2 U cover)
    (hpalAll U U 0 (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0)), ?_⟩
  intro V Z i priorB priorC G labelG cellG ownG orderₛ
  have hbl := hblanksAt centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0
    hJord hJQ hcorr hstd heps hampB u hu family s slot ownerOf centerOf pointOf active
    pencil draw hact (fun a ↦ hbuf8 (roomOf a)) hsched htests cover hheld
    (fun a ↦ N (roomOf a)) metric (fun a ↦ ball (centerOf a) (128 * (u : ℝ))) hrows
    (fun j ↦ ⟨old (idx j), fun ξ ↦ pencil_det_bound_of_point_matrix tensor dual basis
      (N (roomOf (idx j))) (pointOf (idx j)) (old (idx j)) ξ⟩)
    origins V Z i priorB priorC
  exact ⟨hpalAll V Z i priorB priorC, hbl⟩

end UnifiedPrimaryDrawBlanks

end CriticalEmbedding.Convergence
end
