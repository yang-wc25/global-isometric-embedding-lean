import CriticalEmbedding.Feedback.Neon2MainHermiteAdapter
import CriticalEmbedding.Feedback.Neon2WeightedHermiteBookFree
import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
import CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge

/-!
# Unified Stage-0/1/2 Weighted-Hermite Driven Stage Assemblers (`Neon2MainDrivenStages`)

Zero-heavy-`Coefficients/` connector bridging:
- `Neon2WeightedHermiteClosure.raw_driven_weighted_ownerSolve_of_room_and_folded_source`
  (now cleanly quantifying `(rawRates, costBook, hparBook)` **inside** `∃ K_slow entryCap` so
  `fixed₀_hi` and `fixed₁_hi` are 100% non-circular with `K₁p`, `mid₁p`, and `K₂f`!),
- `Neon2HighOrderAttenuationBridge.quarticFoldedSourceRows_attenuated_for_weighted_hermite`,
- `Neon2StageSupportBridge.stage_singleLetter_room_geometry`,
- `Neon2RootGeometryToHermite.hermite_room_balls_of_observed`, and
- `Neon2MainHermiteAdapter` (`exists_weighted_hermite_stage_caps`,
  `enlargedBand0AttenuatedStage_of_weighted_hermite`, `enlargedDrivenStage_of_weighted_hermite`)

into one-call builders for `Neon2UnconditionalMain.lean`:
1. **`singleLetter_mixedGridLabel_decomp`**: extracts `key, k` (`0 < k ≤ 4`, `key ∈ G.palette c`,
   `lab = single key k ∨ lab = -single key k`) for every single-letter mode across all `i : Fin 3`.
2. **`attenuatedStage0RatePre_K1p_eq_cost1`**: proves `P_Y_hi` at `K₁p = twoTierCost₁Padded` equals
   `P_Y_hi` at `cost₁` identically (`rfl`), eliminating any circularity between Stage-0 `P_Y_hi` and
   Stage-1 `fixed₁_hi`!
3. **`KeySlotConditioningWitness`**: compact per-key geometric + conditioning witness supplied by
   `Neon2MainSlotConditioningTrace` + `Neon2RootGeometryToHermite` + `Neon2MainWidePhaseBridge`.
4. **`exists_weighted_stage_package_of_keyWitness`**: constructs the pure pre-state `(K_slow, entryCap)`
   and per-book `(C_err, stageCap)` delivering BOTH:
   - `EnlargedBand0AttenuatedStage` (Stages 0 & 1, `t : Fin 2`), AND
   - `EnlargedDrivenStage` (Stage 2, `i : Fin 3`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainDrivenStages

open CriticalEmbedding.Phase1
open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2StageSupportBridge
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
open CriticalEmbedding.Feedback.Neon2WeightedHermiteBookFree
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
open CriticalEmbedding.Feedback.Neon2MainHermiteAdapter
open CriticalEmbedding.Feedback.Neon2MainStageGlue

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section SingleLetterDecomp

variable {«ι» Cut M : Type*} {n : ℕ} [Fintype «ι»] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "Weight" => MixedPhysicalWeight Reg n M

omit [Fintype «ι»] in
/-- Extract `(key, k)` with `0 < k ≤ 4`, `key ∈ G.palette c`, and signed orientation from any
single-letter mode (`support.card ≤ 1`) of a `RegisteredGridSpectrum` at any stage `i : Fin 3`. -/
theorem singleLetter_mixedGridLabel_decomp
    (site : MixedPhysicalSite Reg «ι» n M) {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (a : Fin G.count) (ha : (mixedGridLabel G.labels a).support.card ≤ 1) :
    ∃ (key : Reg) (k : ℤ), 0 < k ∧ k ≤ 4 ∧
      key ∈ G.palette (mixedGridCell G.labels a) ∧
      (mixedGridLabel G.labels a = Finsupp.single key k ∨
        mixedGridLabel G.labels a = -Finsupp.single key k) := by
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  have hmem : l ∈ G.labels c := (mixedGridIndex G.labels a).2.property
  unfold RegisteredGridSpectrum.labels at hmem
  obtain ⟨hne, hsub, hmass, _⟩ := selectedReturnWordSet_spec hmem
  have hnonempty : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  have hcard1 : l.support.card = 1 := le_antisymm ha (Finset.card_pos.mpr hnonempty)
  obtain ⟨key, hsupp⟩ := Finset.card_eq_one.mp hcard1
  have hkeyMem : key ∈ l.support := by rw [hsupp]; exact Finset.mem_singleton_self key
  have hkeyPal : key ∈ G.palette c := hsub hkeyMem
  have hvalNe : l key ≠ 0 := Finsupp.mem_support_iff.mp hkeyMem
  have hsing : l = Finsupp.single key (l key) := by
    ext x
    by_cases hx : x = key
    · subst hx; simp only [Finsupp.single_eq_same]
    · have hnot : x ∉ l.support := by rw [hsupp]; exact Finset.notMem_singleton.mpr hx
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne (Ne.symm hx)]
  have habsLe : |(l key : ℝ)| ≤ 4 := by
    rw [hsupp, Finset.sum_singleton] at hmass
    have hi4 : ((i.val + 2 : ℕ) : ℝ) ≤ 4 := by
      have : i.val ≤ 2 := by omega
      exact_mod_cast (show i.val + 2 ≤ 4 by omega)
    exact hmass.trans hi4
  have habsInt : |l key| ≤ 4 := by
    have h1 : ((|l key| : ℤ) : ℝ) ≤ 4 := by simpa only [Int.cast_abs] using habsLe
    exact_mod_cast h1
  refine ⟨key, |l key|, abs_pos.mpr hvalNe, habsInt, hkeyPal, ?_⟩
  rcases lt_or_gt_of_ne hvalNe with hneg | hpos
  · right
    rw [abs_of_neg hneg, Finsupp.single_neg, neg_neg]
    exact hsing
  · left
    rw [abs_of_pos hpos]
    exact hsing

end SingleLetterDecomp

section Stage0NonCircularity

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

/-- Exact definitional invariance of Stage-0's `attenuatedStage0RatePre` under `twoTierCost₁Padded`:
`K₁p` differs from `cost₁` ONLY in `mean 1`, which Stage 0 never reads — so Stage-0's `P_Y_hi`
is 100% independent of `extra₁`, `fixed₁_hi`, and `C_P`! -/
theorem attenuatedStage0RatePre_K1p_eq_cost1
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P R_harm : ℝ≥0)
    (N_Y : ℕ) (fixed₀_hi : ℝ≥0) (meanRate₀_hi R_U : ForcingSeedRate) :
    attenuatedStage0RatePre (q := q) j β basis atlas win r m₀ rawRates
      (twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P)
      R_harm N_Y fixed₀_hi meanRate₀_hi R_U =
    attenuatedStage0RatePre (q := q) j β basis atlas win r m₀ rawRates
      cost₁ R_harm N_Y fixed₀_hi meanRate₀_hi R_U := by
  unfold twoTierCost₁Padded
  generalize twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P = M₁
  rfl

end Stage0NonCircularity

section DrivenStageAssemblers

universe uM uI uHost uCut

variable {n q : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "S₀" => StressCoordinateModel n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Compact per-key geometric + conditioning witness matching every room-level hypothesis of
`Neon2WeightedHermiteClosure.raw_driven_weighted_ownerSolve_of_room_and_folded_source` and
`Neon2RootGeometryToHermite.hermite_room_balls_of_observed`. -/
def KeySlotConditioningWitness
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Reg «ι» n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (r : ℕ) (par : PhysicalFeedbackParameters n r)
    (ord : ℕ) (w : Pos)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (key : Reg) : Prop :=
  let o := keyOwner key
  let c := keyCenter key
  let d := keyScale key
  ∃ (x_exp : ℝ),
    (x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β) ∧
    (d : ℝ) = Real.sqrt (site.amplitude ^ x_exp) ∧
    wave key = (d : ℝ) ^ 2 ∧
    site.δ ≤ (d : ℝ) ^ 2 ∧
    ∃ (Host : Type uHost)
      (law : Host → ∀ l, Measure (NativeMarkSource 96 l))
      (body : Host → ∀ l, Set (NativeMarkSource 96 l)) (yc : X)
      (N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ)
      (P : MaterialHaarRoom law body N₁ yc)
      (j_slot : Fin P.count) (hc : c ∈ P.window) (t : body (P.sheet j_slot) (P.arity j_slot))
      (t_row R₀ R_B F₀ E₀ : ℝ),
      N₁.metric = (fun _ => registeredStressCoordinateMetric n) ∧
      N₁.stress = j ∧
      SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left ∧
      ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ) ∧
      ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ ∧
      PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row ∧
      (w : ℝ) ≤ 2 * t_row ∧
      Set.EqOn (phase key)
        (rim.affine site.center site.scale o
          ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
          (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase
        ((site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2)) ∧
      PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
        N₁.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
        (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀ ∧
      P.window ⊆ site.obs o ∧
      Metric.closedBall c ((w : ℝ) / 2) ⊆ P.window

/-- Helper proving `(d : ℝ) ≤ (coarse : ℝ)` and `(d : ℝ) ≤ 1` uniformly for BOTH Band 0
(`x_exp = blockExponent r`) and Band 1 (`x_exp = blockExponent r + 2 * par.β`). -/
private lemma band_scale_le_coarse {n r : ℕ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (par : PhysicalFeedbackParameters n r) {x_exp : ℝ}
    (hband : x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β) :
    Real.sqrt (h ^ x_exp) ≤ Real.sqrt (h ^ blockExponent r) ∧
      Real.sqrt (h ^ x_exp) ≤ 1 := by
  have hePos : 0 < blockExponent r := blockExponent_pos r
  have hxGe : blockExponent r ≤ x_exp := by
    rcases hband with rfl | rfl
    · exact le_rfl
    · linarith only [par.beta_pos]
  have hpowLe : h ^ x_exp ≤ h ^ blockExponent r :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 hxGe
  have hpow1 : h ^ blockExponent r ≤ 1 := Real.rpow_le_one hh.le hh1 hePos.le
  exact ⟨Real.sqrt_le_sqrt hpowLe, (Real.sqrt_le_sqrt (hpowLe.trans hpow1)).trans_eq Real.sqrt_one⟩

private lemma site_atlas_win_congr
    {n q : ℕ} {M : Type uM} {«ι» : Type uI}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [DecidableEq «ι»]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (r m₀ L₂ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (P_U P_V P_Z : ForcingSeedRate) (i : Fin 3) (C_U C_V C_Z : ℝ)
    {A₁ A₂ : BufferedScalarAtlas «ι» n M}
    (w₁ : MixedPriceGeometry A₁) (w₂ : MixedPriceGeometry A₂)
    (hA : A₁ = A₂) (hw : w₁.window = w₂.window) :
    pricedGridParameters (κ := Reg) (q := q) j dual basis A₁ w₁ r m₀ rawRates costBook =
      pricedGridParameters (κ := Reg) (q := q) j dual basis A₂ w₂ r m₀ rawRates costBook ∧
    costBook.physicalAtlasPrices A₁ w₁.window w₁.closed w₁.inside r m₀ =
      costBook.physicalAtlasPrices A₂ w₂.window w₂.closed w₂.inside r m₀ ∧
    weightedHermiteFoldedSourceCoeff j A₁ w₁ L₂ P_U P_V P_Z i C_U C_V C_Z =
      weightedHermiteFoldedSourceCoeff j A₂ w₂ L₂ P_U P_V P_Z i C_U C_V C_Z := by
  subst hA
  cases w₁
  cases w₂
  dsimp only at hw
  subst hw
  exact ⟨rfl, rfl, rfl⟩

/-- **Unified Pre-State Weighted Hermite Stage Constructor (`exists_weighted_stage_solves_of_keyWitness`)**:
Computes ONE book-independent `(K_slow, entryCap)` and, for ANY `(rawRates, costBook)` matching
`par`, ONE `(C_err, stageCap)` simultaneously discharging `hmovGate`, `herrGate`, AND every single-letter
`WeightedRawDrivenOwnerSolve` (with explicit metadata `S.key, S.owner, S.center, S.d, S.room ⊆ ...`)
across ALL stages `i : Fin 3`! -/
theorem exists_weighted_stage_solves_of_keyWitness
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (par : PhysicalFeedbackParameters n r)
    (R_in R_supp : ℝ) (hRsupp1 : 1 ≤ R_supp) (A_cmp : ℝ) (hAcmp : 1 ≤ A_cmp)
    (hLadder1 : R_in + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R_supp)
    (hLadder2 : (Real.sqrt (n : ℝ) + 1) + A_cmp * (R_in + 8 * R_supp) ≤ (twoBandHarmCoeff n A_cmp : ℝ))
    (hRinLeOut : R_in ≤ 8 * R_supp)
    (grade_hi P_out : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (P_U P_V P_Z : ForcingSeedRate) {C_U C_V C_Z : ℝ}
    (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCZ : 0 ≤ C_Z) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let G_ord := max (grade_hi + 3) P_out
    let grid := weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang
    let M_ann := max 1 (historyProfileMoments par)
    let N_ord := max 7 M_ann
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let P_req := max P_out ((rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
    ∃ (K_slow : ℝ≥0) (entryCap : Pos),
      ∀ (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
        (_hparBook : pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m₀ rawRates costBook = par),
        let rates := fun t : Fin 3 ↦ (rawRates t).buffered
        let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
        let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
          j dual basis m₀ depthG rates prices (nativeGridCountRate «ι» n)
        let src := (book.1 i).positiveRate
        let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
          (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
        ∃ (C_err : ℝ≥0) (stageCap : Pos),
          (stageCap : ℝ) ≤ (entryCap : ℝ) ∧ (stageCap : ℝ) ≤ 1 ∧
          ∀ (site : MixedPhysicalSite Reg «ι» n M)
            (_hatlas : site.atlas = atlas) (_hwin : site.window = win.window)
            (_hexp16 : site.exponent ≤ 1 / 16)
            (_hamp : site.amplitude ≤ (stageCap : ℝ)),
            let grade₀ := quarticFeedbackBase m₀ depthG i
            let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
            let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
            let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
            ((3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
             (cntCoeff * C_tr * (C_err : ℝ)) *
               site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
                 ((n : ℝ) + 0) * par.β) ≤ 1) ∧
            ∀ {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
              (rim : MaterialPhaseCollar site.atlas site.window)
              (phase : Reg → M → ℝ) (wave : Reg → ℝ)
              {U V Z : Weight}
              (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
              (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
              (_hmask : ∀ c, (G.partition c : M → ℝ) =
                physicalGridMask site.atlas site.center site.scale origin
                  ⟨Real.sqrt (site.amplitude ^ blockExponent r),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ (G.origin c) (cellIdx c))
              {δ_cmp : ℝ}
              (_hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
              (_hcarry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
              (_hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
              (w : Pos) (_scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
              (_hOutLeW : 8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β) ≤ (w : ℝ) / 2)
              (_hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n
                ⟨Real.sqrt (site.amplitude ^ blockExponent r),
                  Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩) ≤ δ_cmp)
              (_hCollarOut : (site.scale : ℝ) * ((R_in + 8 * R_supp) * Real.sqrt (site.amplitude ^ blockExponent r) *
                site.amplitude ^ (-par.β)) ≤ δ_cmp)
              (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
              {ord : ℕ} (_hord : hgrade 0 + 1 ≤ ord)
              (_hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
                ∃ p₀ ∈ tsupport (G.partition cell),
                  p₀ ∈ (site.chart (keyOwner key)).symm ''
                    Metric.closedBall (keyCenter key)
                      (R_in * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)))
              (_hKeyWit : ∀ key : Reg,
                KeySlotConditioningWitness.{uM, uI, uHost} j site rim phase wave
                  keyOwner keyCenter keyScale r par ord w
                  floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
              (_hLU : P_U.loss ≤ (book.2 0).loss)
              (_hLV : 1 ≤ i.val → P_V.loss ≤ (book.2 1).loss)
              (_hLZ : 2 ≤ i.val → P_Z.loss ≤ (book.2 2).loss)
              (_hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o L₂ P_req
                  (keyScale key) P_U (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (_hVatt : 1 ≤ i.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) V o L₂ P_req
                  (keyScale key) P_V (par.β + par.η) 1 keyOwner keyCenter keyScale key C_V z)
              (_hZatt : 2 ≤ i.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Z o L₂ P_req
                  (keyScale key) P_Z (par.β + par.η) 2 keyOwner keyCenter keyScale key C_Z z),
              let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              ∀ (a : Fin G.count), (mixedGridLabel G.labels a).support.card ≤ 1 →
                ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
                  origin coarse cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a,
                  keyOwner S.key = S.owner ∧ keyCenter S.key = S.center ∧ keyScale S.key = S.d ∧
                  wave S.key = (S.d : ℝ) ^ 2 ∧
                  S.room ⊆ (site.chart S.owner).symm '' Metric.closedBall S.center
                    (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) := by
  intro depthG depth G_ord grid M_ann N_ord hgrade rect P_req L₂ R_harm
  let C_row := weightedHermiteFoldedSourceCoeff j atlas win L₂ P_U P_V P_Z i C_U C_V C_Z
  have hCrow0 : 0 ≤ C_row :=
    weightedHermiteFoldedSourceCoeff_nonneg j atlas win L₂ P_U P_V P_Z i hCU
  obtain ⟨K_slow, entryCap, hMaster⟩ :=
    raw_driven_weighted_ownerSolve_of_room_and_folded_source.{uM, uHost, uI, uCut} (q := q)
      j dual basis atlas win r m₀ i par R_supp hRsupp1 R_harm grade_hi P_out hgrade_ge
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left C_row
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 hCrow0
  refine ⟨K_slow, entryCap, ?_⟩
  intro rawRates costBook hparBook rates prices book src γ_err
  obtain ⟨C_err, hSolveBook⟩ := hMaster rawRates costBook hparBook
  obtain ⟨stageCap, hCapLeEntry, hCapLe1, hGates⟩ :=
    exists_weighted_hermite_stage_caps (q := q) j dual basis atlas win r m₀ i rawRates costBook
      R_harm freq K_slow C_err entryCap
  refine ⟨C_err, stageCap, hCapLeEntry, hCapLe1, ?_⟩
  intro site hatlas hwin hexp16 hamp
  have hGatesSite :
      let grade₀ := quarticFeedbackBase m₀ depthG i
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1 := by
    have hG := hGates site hatlas hwin hamp
    simpa only [hparBook] using hG
  refine ⟨hGatesSite, ?_⟩
  intro Cut _ _ rim phase wave U V Z G origin cellIdx hmask δ_cmp hCmp hcarry hObsWin
    w scaleW hOutLeW hCollarCell hCollarOut keyOwner keyCenter keyScale ord hord
    hPalHit hKeyWit hLU hLV hLZ hUatt hVatt hZatt coarse a ha
  obtain ⟨key, k, hk_pos, hk_le, hkeyPal, horient⟩ :=
    singleLetter_mixedGridLabel_decomp site G a ha
  obtain ⟨x_exp, hband, hdEq, hwaveD, hdeltaD, Host, law, body, yc, N₁, P, j_slot, hc, t,
    t_row, R₀, R_B, F₀, E₀, hmetEq, hstrEq, hcond, hfreq, hbeta, hpaid, hfitW, hreg, hgeo,
    hWinObs, hBallInP⟩ := hKeyWit key
  let o := keyOwner key
  let c := keyCenter key
  let d := keyScale key
  have hd_sub : (⟨Real.sqrt (site.amplitude ^ x_exp),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d :=
    Subtype.ext hdEq.symm
  have hwaveX : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2 := by
    rw [hwaveD, hdEq]
  have hdeltaX : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2 := by
    rw [← hdEq]; exact hdeltaD
  have hcoarse1 : (coarse : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  have hdBds := band_scale_le_coarse site.positive site.small par hband
  have hdMesh : (d : ℝ) ≤ (coarse : ℝ) := hdEq ▸ hdBds.1
  have hd1 : (d : ℝ) ≤ 1 := hdEq ▸ hdBds.2
  have hballs := hermite_room_balls_of_observed site rim o P.window c w
    hWinObs (hObsWin o) hBallInP
  have hSuppLeOut : R_supp ≤ 8 * R_supp := by linarith only [hRsupp1]
  have hGeo5 := stage_singleLetter_room_geometry site G origin coarse cellIdx hmask
    hAcmp hCmp hcarry par.beta_pos.le hLadder1 hLadder2 hRinLeOut hSuppLeOut
    hOutLeW hCollarCell hCollarOut (mixedGridCell G.labels a) o c P.window
    hballs.1 hballs.2.1 hWinObs (hPalHit (mixedGridCell G.labels a) key hkeyPal)
  have hcongr := site_atlas_win_congr (q := q) j dual basis r m₀ L₂ rawRates costBook
    P_U P_V P_Z i C_U C_V C_Z ⟨site.window, site.closed, site.inside⟩ win hatlas hwin
  have hparSite : pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par :=
    hcongr.1.trans hparBook
  have hbookSite : prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
      rates (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n) = book := by
    dsimp only [book, prices]
    rw [hcongr.2.1]
  have hCrowSite : weightedHermiteFoldedSourceCoeff j site.atlas
      ⟨site.window, site.closed, site.inside⟩ L₂ P_U P_V P_Z i C_U C_V C_Z = C_row :=
    hcongr.2.2
  have hFold := quarticFoldedSourceRows_attenuated_for_weighted_hermite (q := q)
    j dual basis site phase wave G r m₀ rawRates costBook origin coarse hcoarse1 cellIdx hmask hcarry
    (mixedGridCell G.labels a) o hGeo5.1 key k hk_pos L₂ P_req d hd1 hdMesh
    P.window P.openWindow c keyOwner keyCenter keyScale rfl rfl rfl
    hGeo5.2.2.2.1 hGeo5.2.2.2.2 P_U P_V P_Z hCU hCV hCZ
    (by rw [hbookSite]; exact hLU)
    (fun h1 => by rw [hbookSite]; exact hLV h1)
    (fun h2 => by rw [hbookSite]; exact hLZ h2)
    (fun x hx => by
      have hxObs := hGeo5.2.2.2.2 x hx
      rw [hparSite]; exact hUatt key o x hxObs)
    (fun h1 x hx => by
      have hxObs := hGeo5.2.2.2.2 x hx
      rw [hparSite]; exact hVatt h1 key o x hxObs)
    (fun h2 x hx => by
      have hxObs := hGeo5.2.2.2.2 x hx
      rw [hparSite]; exact hZatt h2 key o x hxObs)
  rw [hparSite, hbookSite, hCrowSite] at hFold
  obtain ⟨S, hSkey, hSown, hSctr, hSd, hSroom⟩ :=
    hSolveBook site hatlas hwin hexp16 (hamp.trans hCapLeEntry) rim phase wave G origin coarse cellIdx a
      o key k hk_pos hk_le horient x_exp hband hwaveX hdeltaX
      P hmetEq hstrEq j_slot c hc t hcond hfreq hbeta hord hpaid w hfitW scaleW hreg hgeo
      hballs.1 hballs.2.1 hballs.2.2 hGeo5.1 hGeo5.2.1 hGeo5.2.2.1
      hFold.1 hFold.2.1
      (by rw [hd_sub]; exact hFold.2.2.1)
      (by rw [hd_sub]; exact hFold.2.2.2)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSkey, hSown]
  · rw [hSkey, hSctr]
  · rw [hSkey, hSd, hd_sub]
  · rw [hSkey, hSd, hd_sub]; exact hwaveD
  · rw [hSown, hSctr]; exact hSroom

/-- **Stage-0 / Stage-1 (`t : Fin 2`) One-Call `EnlargedBand0AttenuatedStage` Builder**:
Directly returns `Nonempty (EnlargedBand0AttenuatedStage ... G win₀)` with
`fixed_hi = prestateHarmonicFixedOfOrder grade_hi freq K_slow` and
`R_key = 8 * R_supp * √(h ^ blockExponent r) * h ^ (-par.β)`! -/
theorem enlargedBand0AttenuatedStage_of_solves
    {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (R_supp : ℝ) (R_harm : ℝ≥0)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (P_out N_out grade_hi : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc ≤ grade_hi)
    (hNle : N_out ≤ grade_hi + 2)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth t.castSucc
      let rates := fun l : Fin 3 ↦ (rawRates l).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate «ι» n)
      let src := (book.1 t.castSucc).positiveRate
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth t.castSucc
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1)
    (hSolves :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
        ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
          origin coarse cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err b,
          keyOwner S.key = S.owner ∧ keyCenter S.key = S.center ∧ keyScale S.key = S.d ∧
          wave S.key = site.amplitude ^ blockExponent r ∧
          S.room ⊆ (site.chart S.owner).symm '' Metric.closedBall S.center
            (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β))) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) coarse (cellIdx c))
          ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
    Nonempty (EnlargedBand0AttenuatedStage (q := q) j dual basis site phase wave r m₀ rawRates cost
      origin coarse cellIdx R_harm keyOwner keyCenter keyScale P_out
      (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β))
      N_out (prestateHarmonicFixedOfOrder grade_hi freq K_slow) twoBandDrivenGrowth G win₀) := by
  intro win par coarse win₀
  choose solves hOwn hCtr hScl hBand0 hRoom using hSolves
  exact enlargedBand0AttenuatedStage_of_weighted_hermite (q := q) j dual basis site phase wave G
    r m₀ rawRates cost cover rooms origin coarse cellIdx uniqueCell sourceBody charged lossBound
    R_harm keyOwner keyCenter keyScale P_out
    (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β))
    N_out grade_hi hgrade_ge hNle freq K_slow C_err γ_err hmovGate herrGate
    solves hBand0 hOwn hCtr hScl hRoom

/-- **Stage-2 (`i : Fin 3`) One-Call `EnlargedDrivenStage` Builder**:
Directly returns `Nonempty (EnlargedDrivenStage site phase wave r m₀ G win₀)` from
`exists_weighted_stage_solves_of_keyWitness`. -/
theorem enlargedDrivenStage_of_solves
    {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (R_harm : ℝ≥0) (grade_hi P_out : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun l : Fin 3 ↦ (rawRates l).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate «ι» n)
      let src := (book.1 i).positiveRate
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1)
    (hSolves :
      let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
        Nonempty (WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
          origin coarse cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err b)) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) coarse (cellIdx c))
          ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
    Nonempty (EnlargedDrivenStage site phase wave r m₀ G win₀) := by
  intro win par coarse win₀
  exact enlargedDrivenStage_of_weighted_hermite (q := q) j dual basis site phase wave G
    r m₀ rawRates cost cover rooms origin coarse cellIdx uniqueCell sourceBody charged lossBound
    R_harm grade_hi P_out hgrade_ge freq K_slow C_err γ_err hmovGate herrGate
    (fun b hb => (hSolves b hb).some)

end DrivenStageAssemblers

#print axioms singleLetter_mixedGridLabel_decomp
#print axioms attenuatedStage0RatePre_K1p_eq_cost1
#print axioms exists_weighted_stage_solves_of_keyWitness
#print axioms enlargedBand0AttenuatedStage_of_solves
#print axioms enlargedDrivenStage_of_solves

end CriticalEmbedding.Feedback.Neon2MainDrivenStages
