import CriticalEmbedding.Feedback.HistoryProfileOrders
import CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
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
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2StageSupportBridge
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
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
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hx]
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

private lemma attenuatedStage0RatePre_congr_cost
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K₁ K₂ : NativeGridSeedCosts)
    (hDet : (K₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).det 0 =
      (K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).det 0)
    (hCnt : (K₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primaryCount =
      (K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primaryCount)
    (hMask : (K₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).mask 0 =
      (K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).mask 0)
    (hPrim : (K₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primary =
      (K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primary)
    (R_harm : ℝ≥0) (N_Y : ℕ) (fixed₀_hi : ℝ≥0) (meanRate₀_hi R_U : ForcingSeedRate) :
    attenuatedStage0RatePre (q := q) j β basis atlas win r m₀ rawRates
      K₁ R_harm N_Y fixed₀_hi meanRate₀_hi R_U =
    attenuatedStage0RatePre (q := q) j β basis atlas win r m₀ rawRates
      K₂ R_harm N_Y fixed₀_hi meanRate₀_hi R_U := by
  have hBook0 :
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀
        (nativeGridFeedbackDepth n r) (fun s : Fin 3 => (rawRates s).buffered)
        (K₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
        (nativeGridCountRate «ι» n)).1 0 =
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀
        (nativeGridFeedbackDepth n r) (fun s : Fin 3 => (rawRates s).buffered)
        (K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
        (nativeGridCountRate «ι» n)).1 0 := by
    rw [prepaidGridBook_stage, prepaidGridBook_stage]
    unfold foldedPhysicalSeedRate quarticGramSeedRate
    have hSlot0 :
        (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀
          (nativeGridFeedbackDepth n r) (fun s : Fin 3 => (rawRates s).buffered)
          (K₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
          (nativeGridCountRate «ι» n)).2 0 =
        (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀
          (nativeGridFeedbackDepth n r) (fun s : Fin 3 => (rawRates s).buffered)
          (K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
          (nativeGridCountRate «ι» n)).2 0 := hPrim
    simp only [hMask, hSlot0]
  unfold attenuatedStage0RatePre enlargedBand0HighOrderModeRatePre
  dsimp only
  rw [Fin.castSucc_zero, hDet, hCnt, hBook0]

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
      cost₁ R_harm N_Y fixed₀_hi meanRate₀_hi R_U :=
  attenuatedStage0RatePre_congr_cost (q := q) j β basis atlas win r m₀ rawRates
    (twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P)
    cost₁ rfl rfl rfl rfl R_harm N_Y fixed₀_hi meanRate₀_hi R_U

end Stage0NonCircularity

section Stage2LeftSectorOrthogonality

variable {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Reg n M

private lemma ds_realVel_none_zero {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (hm : W.mean = 0) (e : OpenPartialHomeomorph M X) (z u : X) :
    realVelocityCoefficients T e z u none = 0 := by
  have hv0 : weightChartVelocity e (0 : M → Y) z u = 0 := by
    unfold weightChartVelocity
    have hact : actualVelocity (I := 𝓘(ℝ, X)) (0 : M → Y) (e.symm z) = 0 := by
      apply ContinuousLinearMap.ext; intro w
      change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : Y))
        (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) (fun _ : M => (0 : Y)) (e.symm z) w) = 0
      rw [mfderiv_const]; simp
    rw [hact]; rfl
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot, weightRealSlot,
      weightImagSlot, hm, hv0, demodulatedVelocity]

private lemma ds_physicalGram_vanish_of_slot_ne
    (A B : Weight) (φ : Reg → X → ℝ) (wave : Reg → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : Reg →₀ ℤ)
    (hKill : ∀ (p : Option (Fin A.weight.count)) (q : Option (Fin B.weight.count)),
      realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u p = 0 ∨
      realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v q = 0 ∨
      ((A.carriers φ wave).slotLabel p - (B.carriers φ wave).slotLabel q ≠ m ∧
       (A.carriers φ wave).slotLabel p + (B.carriers φ wave).slotLabel q ≠ m)) :
    (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m = 0 ∧
    (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m = 0 := by
  classical
  have hterm (i j : Option (Fin A.weight.count) ⊕ Option (Fin B.weight.count)) :
      let lab := jointVelocityLabels (A.carriers φ wave) (B.carriers φ wave)
      let L := jointLeftVelocity (B := B.weight) (WeightCarrierTable.integer A.weight A.label φ wave) e z u
      let R := jointRightVelocity (A := A.weight) (WeightCarrierTable.integer B.weight B.label φ wave) e z v
      (Finsupp.single (lab i - lab j) ((inner ℝ (L i).1 (R j).1 + inner ℝ (L i).2 (R j).2) / 2) m +
        Finsupp.single (lab i + lab j) ((inner ℝ (L i).1 (R j).1 - inner ℝ (L i).2 (R j).2) / 2) m) = 0 ∧
      (Finsupp.single (lab i - lab j) ((inner ℝ (L i).2 (R j).1 - inner ℝ (L i).1 (R j).2) / 2) m +
        Finsupp.single (lab i + lab j) ((inner ℝ (L i).2 (R j).1 + inner ℝ (L i).1 (R j).2) / 2) m) = 0 := by
    intro lab L R
    cases i with
    | inr q =>
      have hL : L (.inr q) = 0 := rfl
      simp [hL]
    | inl p =>
      cases j with
      | inl p' =>
        have hR : R (.inl p') = 0 := rfl
        simp [hR]
      | inr q =>
        rcases hKill p q with hA0 | hB0 | ⟨hsub, hadd⟩
        · have hL : L (.inl p) = 0 := hA0
          simp [hL]
        · have hR : R (.inr q) = 0 := hB0
          simp [hR]
        · have h1 : lab (.inl p) - lab (.inr q) ≠ m := hsub
          have h2 : lab (.inl p) + lab (.inr q) ≠ m := hadd
          simp only [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, add_zero, and_self]
  constructor
  · unfold physicalGramCoefficients trigGramCoefficients
    simp only [Prod.fst_sum, Finsupp.finsetSum_apply, Finsupp.add_apply]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => (hterm i j).1
  · unfold physicalGramCoefficients trigGramCoefficients
    simp only [Prod.snd_sum, Finsupp.finsetSum_apply, Finsupp.add_apply]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => (hterm i j).2

private lemma ds_physicalGram_vanish_left_right
    (A B : Weight) (hA : HasOnlyLeftLabels A) (hB : HasSomeRightLabel B) (hBmean : B.weight.mean = 0)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (m : Reg →₀ ℤ) (hmR : ∀ r, m (.inr r) = 0) :
    (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m = 0 ∧
    (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m = 0 := by
  refine ds_physicalGram_vanish_of_slot_ne A B φ wave e z u v m fun p q => ?_
  cases q with
  | none => exact Or.inr (Or.inl (ds_realVel_none_zero _ hBmean e z v))
  | some b =>
    right; right
    obtain ⟨r, hr⟩ := hB b
    have hAp : (A.carriers φ wave).slotLabel p (.inr r) = 0 := by
      cases p with
      | none => rfl
      | some a => exact hA a r
    constructor
    · intro hEq
      have h := congrArg (fun f : Reg →₀ ℤ => f (.inr r)) hEq
      simp only [Finsupp.sub_apply, hAp, zero_sub, hmR r] at h
      exact hr (neg_eq_zero.mp h)
    · intro hEq
      have h := congrArg (fun f : Reg →₀ ℤ => f (.inr r)) hEq
      simp only [Finsupp.add_apply, hAp, zero_add, hmR r] at h
      exact hr h

private lemma ds_physicalGram_vanish_right_left
    (A B : Weight) (hA : HasSomeRightLabel A) (hAmean : A.weight.mean = 0) (hB : HasOnlyLeftLabels B)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (m : Reg →₀ ℤ) (hmR : ∀ r, m (.inr r) = 0) :
    (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m = 0 ∧
    (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m = 0 := by
  refine ds_physicalGram_vanish_of_slot_ne A B φ wave e z u v m fun p q => ?_
  cases p with
  | none => exact Or.inl (ds_realVel_none_zero _ hAmean e z u)
  | some a =>
    right; right
    obtain ⟨r, hr⟩ := hA a
    have hBq : (B.carriers φ wave).slotLabel q (.inr r) = 0 := by
      cases q with
      | none => rfl
      | some b => exact hB b r
    constructor
    · intro hEq
      have h := congrArg (fun f : Reg →₀ ℤ => f (.inr r)) hEq
      simp only [Finsupp.sub_apply, hBq, sub_zero, hmR r] at h
      exact hr h
    · intro hEq
      have h := congrArg (fun f : Reg →₀ ℤ => f (.inr r)) hEq
      simp only [Finsupp.add_apply, hBq, add_zero, hmR r] at h
      exact hr h

private lemma ds_physicalGram_vanish_right_right
    (P : Weight) (hP : HasOnlyRightLabels P) (hPmean : P.weight.mean = 0)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (m : Reg →₀ ℤ) (hmL : ∃ l, m (.inl l) ≠ 0) :
    (physicalGramCoefficients (P.carriers φ wave) (P.carriers φ wave) e z u v).1 m = 0 ∧
    (physicalGramCoefficients (P.carriers φ wave) (P.carriers φ wave) e z u v).2 m = 0 := by
  refine ds_physicalGram_vanish_of_slot_ne P P φ wave e z u v m fun p q => ?_
  cases p with
  | none => exact Or.inl (ds_realVel_none_zero _ hPmean e z u)
  | some a =>
    cases q with
    | none => exact Or.inr (Or.inl (ds_realVel_none_zero _ hPmean e z v))
    | some b =>
      right; right
      obtain ⟨l, hl⟩ := hmL
      have haL : (P.carriers φ wave).slotLabel (some a) (.inl l) = 0 := hP a l
      have hbL : (P.carriers φ wave).slotLabel (some b) (.inl l) = 0 := hP b l
      constructor
      · intro hEq
        have h := congrArg (fun f : Reg →₀ ℤ => f (.inl l)) hEq
        simp only [Finsupp.sub_apply, haL, hbL, sub_self] at h
        exact hl h.symm
      · intro hEq
        have h := congrArg (fun f : Reg →₀ ℤ => f (.inl l)) hEq
        simp only [Finsupp.add_apply, haL, hbL, add_zero] at h
        exact hl h.symm

/-- **Stage-2 Left-Sector Orthogonality**:
For any nonzero left-register single-letter word `m = Finsupp.single (.inl u_k) k` (`k ≠ 0`),
all right-sector (`P, R`) binary terms in Stage 2 (`V₂ = Y_w ++ P`, `Z₂ = Z_w ++ R`) vanish
identically, so `quarticFoldedSourceRows` on `(U, V₂, Z₂)` equals `quarticFoldedSourceRows`
on the pure Band-0 triple `(U, Y_w, Z_w)`! -/
theorem quarticFoldedSourceRows_stage2_left_eq
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (U Y_w P Z_w R : Weight)
    (hU : HasOnlyLeftLabels U) (hY : HasOnlyLeftLabels Y_w) (hZ : HasOnlyLeftLabels Z_w)
    (hPonly : HasOnlyRightLabels P) (hPsome : HasSomeRightLabel P) (hPmean : P.weight.mean = 0)
    (hRsome : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ)
    (e ob : OpenPartialHomeomorph M X) (u_k : ℕ) (k : ℤ) (hk : k ≠ 0) (mask : X → ℝ) :
    quarticFoldedSourceRows j (U.carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave)
      ((appendMixedWeight Z_w R).carriers φ wave) e ob (Finsupp.single (.inl u_k) k) 2 mask =
    quarticFoldedSourceRows j (U.carriers φ wave) (Y_w.carriers φ wave)
      (Z_w.carriers φ wave) e ob (Finsupp.single (.inl u_k) k) 2 mask := by
  have hBin (z : X) (m : Reg →₀ ℤ) (hmR : ∀ r, m (.inr r) = 0) (hmL : ∃ l, m (.inl l) ≠ 0) :
      quarticIntegerBinary (U.carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave)
        ((appendMixedWeight Z_w R).carriers φ wave) ob z m 2 =
      quarticIntegerBinary (U.carriers φ wave) (Y_w.carriers φ wave)
        (Z_w.carriers φ wave) ob z m 2 := by
    have hUR (a b : X) := ds_physicalGram_vanish_left_right U R hU hRsome hRmean φ wave ob z a b m hmR
    have hRU (a b : X) := ds_physicalGram_vanish_right_left R U hRsome hRmean hU φ wave ob z a b m hmR
    have hYP (a b : X) := ds_physicalGram_vanish_left_right Y_w P hY hPsome hPmean φ wave ob z a b m hmR
    have hPY (a b : X) := ds_physicalGram_vanish_right_left P Y_w hPsome hPmean hY φ wave ob z a b m hmR
    have hPP (a b : X) := ds_physicalGram_vanish_right_right P hPonly hPmean φ wave ob z a b m hmL
    have hEqC (a b : X) :
        (physicalGramCoefficients (U.carriers φ wave) ((appendMixedWeight Z_w R).carriers φ wave) ob z a b).1 m =
          (physicalGramCoefficients (U.carriers φ wave) (Z_w.carriers φ wave) ob z a b).1 m ∧
        (physicalGramCoefficients (U.carriers φ wave) ((appendMixedWeight Z_w R).carriers φ wave) ob z a b).2 m =
          (physicalGramCoefficients (U.carriers φ wave) (Z_w.carriers φ wave) ob z a b).2 m ∧
        (physicalGramCoefficients ((appendMixedWeight Z_w R).carriers φ wave) (U.carriers φ wave) ob z a b).1 m =
          (physicalGramCoefficients (Z_w.carriers φ wave) (U.carriers φ wave) ob z a b).1 m ∧
        (physicalGramCoefficients ((appendMixedWeight Z_w R).carriers φ wave) (U.carriers φ wave) ob z a b).2 m =
          (physicalGramCoefficients (Z_w.carriers φ wave) (U.carriers φ wave) ob z a b).2 m ∧
        (physicalGramCoefficients ((appendMixedWeight Y_w P).carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave) ob z a b).1 m =
          (physicalGramCoefficients (Y_w.carriers φ wave) (Y_w.carriers φ wave) ob z a b).1 m ∧
        (physicalGramCoefficients ((appendMixedWeight Y_w P).carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave) ob z a b).2 m =
          (physicalGramCoefficients (Y_w.carriers φ wave) (Y_w.carriers φ wave) ob z a b).2 m := by
      rw [physicalGramCoefficients_append_right U Z_w R hRmean,
        physicalGramCoefficients_append_left U Z_w R hRmean,
        physicalGramCoefficients_append_right (appendMixedWeight Y_w P) Y_w P hPmean,
        physicalGramCoefficients_append_left Y_w Y_w P hPmean,
        physicalGramCoefficients_append_left P Y_w P hPmean]
      simp only [Prod.fst_add, Prod.snd_add, Finsupp.add_apply,
        (hUR a b).1, (hUR a b).2, (hRU a b).1, (hRU a b).2,
        (hYP a b).1, (hYP a b).2, (hPY a b).1, (hPY a b).2, (hPP a b).1, (hPP a b).2, add_zero]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    apply Prod.ext <;> ext a b
    · change -(((integerGramBinary (U.carriers φ wave) ((appendMixedWeight Z_w R).carriers φ wave) ob z m).1 a b +
          (integerGramBinary ((appendMixedWeight Z_w R).carriers φ wave) (U.carriers φ wave) ob z m).1 a b) +
          (integerGramBinary ((appendMixedWeight Y_w P).carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave) ob z m).1 a b) =
        -(((integerGramBinary (U.carriers φ wave) (Z_w.carriers φ wave) ob z m).1 a b +
          (integerGramBinary (Z_w.carriers φ wave) (U.carriers φ wave) ob z m).1 a b) +
          (integerGramBinary (Y_w.carriers φ wave) (Y_w.carriers φ wave) ob z m).1 a b)
      rw [(integerGramBinary_apply (U.carriers φ wave) ((appendMixedWeight Z_w R).carriers φ wave) ob z a b m).1,
        (integerGramBinary_apply ((appendMixedWeight Z_w R).carriers φ wave) (U.carriers φ wave) ob z a b m).1,
        (integerGramBinary_apply ((appendMixedWeight Y_w P).carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave) ob z a b m).1,
        (integerGramBinary_apply (U.carriers φ wave) (Z_w.carriers φ wave) ob z a b m).1,
        (integerGramBinary_apply (Z_w.carriers φ wave) (U.carriers φ wave) ob z a b m).1,
        (integerGramBinary_apply (Y_w.carriers φ wave) (Y_w.carriers φ wave) ob z a b m).1,
        (hEqC a b).1, (hEqC a b).2.2.1, (hEqC a b).2.2.2.2.1]
    · change -(((integerGramBinary (U.carriers φ wave) ((appendMixedWeight Z_w R).carriers φ wave) ob z m).2 a b +
          (integerGramBinary ((appendMixedWeight Z_w R).carriers φ wave) (U.carriers φ wave) ob z m).2 a b) +
          (integerGramBinary ((appendMixedWeight Y_w P).carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave) ob z m).2 a b) =
        -(((integerGramBinary (U.carriers φ wave) (Z_w.carriers φ wave) ob z m).2 a b +
          (integerGramBinary (Z_w.carriers φ wave) (U.carriers φ wave) ob z m).2 a b) +
          (integerGramBinary (Y_w.carriers φ wave) (Y_w.carriers φ wave) ob z m).2 a b)
      rw [(integerGramBinary_apply (U.carriers φ wave) ((appendMixedWeight Z_w R).carriers φ wave) ob z a b m).2,
        (integerGramBinary_apply ((appendMixedWeight Z_w R).carriers φ wave) (U.carriers φ wave) ob z a b m).2,
        (integerGramBinary_apply ((appendMixedWeight Y_w P).carriers φ wave) ((appendMixedWeight Y_w P).carriers φ wave) ob z a b m).2,
        (integerGramBinary_apply (U.carriers φ wave) (Z_w.carriers φ wave) ob z a b m).2,
        (integerGramBinary_apply (Z_w.carriers φ wave) (U.carriers φ wave) ob z a b m).2,
        (integerGramBinary_apply (Y_w.carriers φ wave) (Y_w.carriers φ wave) ob z a b m).2,
        (hEqC a b).2.1, (hEqC a b).2.2.2.1, (hEqC a b).2.2.2.2.2]
  have hmR : ∀ r, (Finsupp.single (Sum.inl u_k : Reg) k) (.inr r) = 0 := fun r =>
    Finsupp.single_eq_of_ne (by simp)
  have hmL : ∃ l, (Finsupp.single (Sum.inl u_k : Reg) k) (.inl l) ≠ 0 :=
    ⟨u_k, by simpa only [Finsupp.single_eq_same] using hk⟩
  have hnmR : ∀ r, (-(Finsupp.single (Sum.inl u_k : Reg) k)) (.inr r) = 0 := fun r => by
    simp only [Finsupp.neg_apply, hmR r, neg_zero]
  have hnmL : ∃ l, (-(Finsupp.single (Sum.inl u_k : Reg) k)) (.inl l) ≠ 0 :=
    ⟨u_k, by simp only [Finsupp.neg_apply, Finsupp.single_eq_same, neg_ne_zero]; exact hk⟩
  unfold quarticFoldedSourceRows
  apply Prod.ext <;> funext y <;> simp only [hBin _ _ hmR hmL, hBin _ _ hnmR hnmL]

end Stage2LeftSectorOrthogonality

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
      Nonempty (SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left) ∧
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

private def twoLtTwoDepth (n r : ℕ) : Fin (2 * nativeGridFeedbackDepth n r + 1 + 1) :=
  ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] [Fintype «ι»] [DecidableEq «ι»] in
/-- Closed `Pos` coarse scale `√(site.amplitude ^ blockExponent r)` (zero inline proof terms in types). -/
def drivenCoarsePos (site : MixedPhysicalSite Reg «ι» n M) (r : ℕ) : Pos :=
  ⟨Real.sqrt (site.amplitude ^ blockExponent r),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩

/-- Closed `Prop` wrapper for the per-slot weighted Hermite witness (keeps dependent projections
out of outer `∃` / `∀` theorem headers so Lean 4.35 `letToHave` never drops fvars). -/
omit [BoundarylessManifold 𝓘(ℝ, X) M] in
def HasWeightedKeySolve
    {Cut : Type uCut} [Fintype Cut]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (par : PhysicalFeedbackParameters n r)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
    (R_supp : ℝ) (R_harm : ℝ≥0) (grade_hi P_out : ℕ) (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (a : Fin G.count) : Prop :=
  ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
    origin (drivenCoarsePos site r) cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a,
    keyOwner S.key = S.owner ∧ keyCenter S.key = S.center ∧ keyScale S.key = S.d ∧
    wave S.key = (S.d : ℝ) ^ 2 ∧
    S.room ⊆ (site.chart S.owner).symm '' Metric.closedBall S.center
      (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β))

private theorem weighted_stage_solve_slot_core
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
    (grade_hi P_out : ℕ)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (P_U P_V P_Z : ForcingSeedRate) {C_U C_V C_Z : ℝ}
    (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCZ : 0 ≤ C_Z)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (hparBook : pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m₀ rawRates costBook = par)
    (K_slow C_err : ℝ≥0) (entryCap : Pos)
    (site : MixedPhysicalSite Reg «ι» n M)
    (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
    (hexp16 : site.exponent ≤ 1 / 16)
    (henter : site.amplitude ≤ (entryCap : ℝ))
    {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
    (hmask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin (drivenCoarsePos site r) (G.origin c) (cellIdx c))
    {δ_cmp : ℝ}
    (hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
    (w : Pos) (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
    (hOutLeW : 8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β) ≤ (w : ℝ) / 2)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n (drivenCoarsePos site r)) ≤ δ_cmp)
    (hCollarOut : (site.scale : ℝ) * ((R_in + 8 * R_supp) * Real.sqrt (site.amplitude ^ blockExponent r) *
      site.amplitude ^ (-par.β)) ≤ δ_cmp)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    {ord : ℕ}
    (hord : registeredPrimaryOrder (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
      (registeredPrimarySectionSlots (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang))
      (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
      (2 * nativeGridFeedbackDepth n r + 1 + 1 - 0) + 1 ≤ ord)
    (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
      ∃ p₀ ∈ tsupport (G.partition cell),
        p₀ ∈ (site.chart (keyOwner key)).symm ''
          Metric.closedBall (keyCenter key)
            (R_in * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)))
    (hKeyWit : ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uI, uHost} j site rim phase wave
        keyOwner keyCenter keyScale r par ord w
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
    (hLU : P_U.loss ≤ ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀
      (nativeGridFeedbackDepth n r) (fun t : Fin 3 ↦ (rawRates t).buffered)
      (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
      (nativeGridCountRate «ι» n)).2 0).loss)
    (hLV : 1 ≤ i.val → P_V.loss ≤ ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀
      (nativeGridFeedbackDepth n r) (fun t : Fin 3 ↦ (rawRates t).buffered)
      (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
      (nativeGridCountRate «ι» n)).2 1).loss)
    (hLZ : 2 ≤ i.val → P_Z.loss ≤ ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀
      (nativeGridFeedbackDepth n r) (fun t : Fin 3 ↦ (rawRates t).buffered)
      (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
      (nativeGridCountRate «ι» n)).2 2).loss)
    (hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o
        ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
          (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
          (2 * nativeGridFeedbackDepth n r + 1 + 1) (twoLtTwoDepth n r)).sup Prod.snd)
        (max P_out ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
          (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
          (2 * nativeGridFeedbackDepth n r + 1 + 1) (twoLtTwoDepth n r)).sup Prod.fst))
        (keyScale key) P_U (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
    (hVatt : 1 ≤ i.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) V o
        ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
          (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
          (2 * nativeGridFeedbackDepth n r + 1 + 1) (twoLtTwoDepth n r)).sup Prod.snd)
        (max P_out ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
          (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
          (2 * nativeGridFeedbackDepth n r + 1 + 1) (twoLtTwoDepth n r)).sup Prod.fst))
        (keyScale key) P_V (par.β + par.η) 1 keyOwner keyCenter keyScale key C_V z)
    (hZatt : 2 ≤ i.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Z o
        ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
          (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
          (2 * nativeGridFeedbackDepth n r + 1 + 1) (twoLtTwoDepth n r)).sup Prod.snd)
        (max P_out ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
          (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
          (2 * nativeGridFeedbackDepth n r + 1 + 1) (twoLtTwoDepth n r)).sup Prod.fst))
        (keyScale key) P_Z (par.β + par.η) 2 keyOwner keyCenter keyScale key C_Z z)
    (hSolveBook :
      let depthG := nativeGridFeedbackDepth n r
      let depth := 2 * depthG + 1
      let G_ord := max (grade_hi + 3) P_out
      let grid := weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang
      let M_ann := max 1 (historyProfileMoments par)
      let N_ord := max 7 M_ann
      let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
      let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
      let P_req := max P_out ((rect (twoLtTwoDepth n r)).sup Prod.fst)
      let L₂ := (rect (twoLtTwoDepth n r)).sup Prod.snd
      let C_row := weightedHermiteFoldedSourceCoeff j atlas win L₂ P_U P_V P_Z i C_U C_V C_Z
      ∀ (site' : MixedPhysicalSite Reg «ι» n M),
        site'.atlas = atlas → site'.window = win.window →
        site'.exponent ≤ 1 / 16 → site'.amplitude ≤ (entryCap : ℝ) →
        ∀ {Cut' : Type uCut} [Fintype Cut']
          (rim' : MaterialPhaseCollar site'.atlas site'.window)
          (phase' : Reg → M → ℝ) (wave' : Reg → ℝ)
          {U' V' Z' : Weight}
          (G' : RegisteredGridSpectrum (site'.withMaterialPhases phase' wave') U' V' Z' i Cut')
          (origin' : «ι» → X) (meshGrid : Pos) (cellIdx' : Cut' → Fin n → ℤ)
          (a' : Fin G'.count)
          (o : «ι») (key : Reg) (k : ℤ), 0 < k → k ≤ 4 →
          (mixedGridLabel G'.labels a' = Finsupp.single key k ∨
            mixedGridLabel G'.labels a' = -Finsupp.single key k) →
          ∀ (x_exp : ℝ), (x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β) →
          wave' key = (Real.sqrt (site'.amplitude ^ x_exp)) ^ 2 →
          site'.δ ≤ (Real.sqrt (site'.amplitude ^ x_exp)) ^ 2 →
          ∀ {Host : Type uHost} {law : Host → ∀ l, Measure (NativeMarkSource 96 l)}
            {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
            {N₁ : NormalMeanChart S₀ (criticalDim n - n) site'.reference (site'.chart o) site'.σ}
            (P : MaterialHaarRoom law body N₁ yc),
            N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n) → N₁.stress = j →
            ∀ (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
              (t : body (P.sheet j_slot) (P.arity j_slot)),
              SlotInverseConditioning P j_slot c hc t (site'.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left →
              ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ) →
              ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ →
              ∀ {ord' : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ},
                hgrade 0 + 1 ≤ ord' →
                PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord' P.window t_row B_row I_row →
                ∀ (w' : Pos), (w' : ℝ) ≤ 2 * t_row →
                (w' : ℝ) = 33 * site'.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128 →
                Set.EqOn (phase' key)
                  (rim'.affine site'.center site'.scale o
                    ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
                    (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase
                  ((site'.chart o).symm '' closedBall c ((w' : ℝ) / 2)) →
                PhysicalSourceRowGeometry N₁.stress site'.slope (site'.G ∘ ((site'.chart o).symm : X → M))
                  N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
                  (P.window ∩ (site'.chart o).target) (P.window ∩ (site'.chart o).target) w' 1 ord' cG G₀ R₀ R_B F₀ E₀ →
                closedBall c ((w' : ℝ) / 2) ⊆ P.window ∩ (site'.chart o).target →
                (site'.chart o).symm '' closedBall c ((w' : ℝ) / 2) ⊆ site'.window o →
                (site'.chart o).symm '' closedBall c ((w' : ℝ) / 2) ⊆ rim'.body o →
                tsupport (G'.partition (mixedGridCell G'.labels a')) ⊆ (site'.chart o).source →
                (site'.chart o) '' tsupport (G'.partition (mixedGridCell G'.labels a')) ⊆
                  closedBall c (R_supp * Real.sqrt (site'.amplitude ^ blockExponent r) * site'.amplitude ^ (-par.β)) →
                (∀ y ∈ (site'.chart o).symm '' closedBall c
                    (8 * R_supp * Real.sqrt (site'.amplitude ^ blockExponent r) * site'.amplitude ^ (-par.β)),
                  y ∈ (site'.chart (G'.origin (mixedGridCell G'.labels a'))).source ∧
                  site'.chart (G'.origin (mixedGridCell G'.labels a')) y ∈
                    closedBall (nativeGridCenter (origin' (G'.origin (mixedGridCell G'.labels a'))) meshGrid
                      (cellIdx' (mixedGridCell G'.labels a')))
                      ((twoBandHarmCoeff n A_cmp : ℝ) * (meshGrid : ℝ) * site'.amplitude ^ (-par.β))) →
                ContDiffOn ℝ ∞ (quarticFoldedSourceRows j
                  (U'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                  (V'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                  (Z'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                  (site'.chart o) (site'.chart o) (Finsupp.single key k) i (G'.ownerMask (mixedGridCell G'.labels a') o)).1
                  (P.window ∩ (site'.chart o).target) →
                ContDiffOn ℝ ∞ (quarticFoldedSourceRows j
                  (U'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                  (V'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                  (Z'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                  (site'.chart o) (site'.chart o) (Finsupp.single key k) i (G'.ownerMask (mixedGridCell G'.labels a') o)).2
                  (P.window ∩ (site'.chart o).target) →
                (∀ x ∈ tsupport (G'.ownerMask (mixedGridCell G'.labels a') o),
                  ForcingJet L₂ ⟨Real.sqrt (site'.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site'.positive _)⟩
                    (P.window ∩ (site'.chart o).target) {x}
                    (quarticFoldedSourceRows j
                      (U'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                      (V'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                      (Z'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                      (site'.chart o) (site'.chart o) (Finsupp.single key k) i (G'.ownerMask (mixedGridCell G'.labels a') o)).1
                    (C_row * (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).value site'.amplitude site'.δ (par.β + par.η) i.val /
                      (1 + dist x c / Real.sqrt (site'.amplitude ^ x_exp)) ^ P_req)) →
                (∀ x ∈ tsupport (G'.ownerMask (mixedGridCell G'.labels a') o),
                  ForcingJet L₂ ⟨Real.sqrt (site'.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site'.positive _)⟩
                    (P.window ∩ (site'.chart o).target) {x}
                    (quarticFoldedSourceRows j
                      (U'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                      (V'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                      (Z'.carriers ((site'.withMaterialPhases phase' wave').phase o) ((site'.withMaterialPhases phase' wave').wavelength o))
                      (site'.chart o) (site'.chart o) (Finsupp.single key k) i (G'.ownerMask (mixedGridCell G'.labels a') o)).2
                    (C_row * (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).value site'.amplitude site'.δ (par.β + par.η) i.val /
                      (1 + dist x c / Real.sqrt (site'.amplitude ^ x_exp)) ^ P_req)) →
                ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site' phase' wave' G' r m₀ rawRates costBook
                  origin' meshGrid cellIdx' (twoBandHarmCoeff n A_cmp) grade_hi P_out freq K_slow C_err
                  (weightedGammaErr (q := q) j dual basis atlas win r m₀ i par rawRates costBook) a',
                  S.key = key ∧ S.owner = o ∧ S.center = c ∧
                  S.d = ⟨Real.sqrt (site'.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site'.positive _)⟩ ∧
                  S.room ⊆ (site'.chart o).symm '' closedBall c
                    (8 * R_supp * Real.sqrt (site'.amplitude ^ blockExponent r) * site'.amplitude ^ (-par.β)))
    (a : Fin G.count) (ha : (mixedGridLabel G.labels a).support.card ≤ 1) :
    HasWeightedKeySolve (q := q) j dual basis site phase wave G r m₀ par rawRates costBook
      origin cellIdx R_supp (twoBandHarmCoeff n A_cmp) grade_hi P_out freq K_slow C_err
      (weightedGammaErr (q := q) j dual basis atlas win r m₀ i par rawRates costBook)
      keyOwner keyCenter keyScale a := by
  let depthG := nativeGridFeedbackDepth n r
  let depth := 2 * depthG + 1
  let G_ord := max (grade_hi + 3) P_out
  let grid := weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang
  let M_ann := max 1 (historyProfileMoments par)
  let N_ord := max 7 M_ann
  let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
  let P_req := max P_out ((rect (twoLtTwoDepth n r)).sup Prod.fst)
  let L₂ := (rect (twoLtTwoDepth n r)).sup Prod.snd
  let C_row := weightedHermiteFoldedSourceCoeff j atlas win L₂ P_U P_V P_Z i C_U C_V C_Z
  let coarse := drivenCoarsePos site r
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j dual basis m₀ depthG rates prices (nativeGridCountRate «ι» n)
  obtain ⟨key, k, hk_pos, hk_le, hkeyPal, horient⟩ :=
    singleLetter_mixedGridLabel_decomp site G a ha
  obtain ⟨x_exp, hband, hdEq, hwaveD, hdeltaD, Host, law, body, yc, N₁, P, j_slot, hc, t,
    t_row, R₀, R_B, F₀, E₀, hmetEq, hstrEq, ⟨hcond⟩, hfreq, hbeta, hpaid, hfitW, hreg, hgeo,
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
    hSolveBook site hatlas hwin hexp16 henter rim phase wave G origin coarse cellIdx a
      o key k hk_pos hk_le horient x_exp hband hwaveX hdeltaX
      P hmetEq hstrEq j_slot c hc t hcond hfreq hbeta hord hpaid w hfitW scaleW hreg hgeo
      hballs.1 hballs.2.1 hballs.2.2 hGeo5.1 hGeo5.2.1 hGeo5.2.2.1
      hFold.1 hFold.2.1
      (by rw [hd_sub, ← hdEq]; exact hFold.2.2.1)
      (by rw [hd_sub, ← hdEq]; exact hFold.2.2.2)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSkey, hSown]
  · rw [hSkey, hSctr]
  · rw [hSkey, hSd, hd_sub]
  · rw [hSkey, hSd, hd_sub]; exact hwaveD
  · rw [hSown, hSctr]; exact hSroom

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
    let P_req := max P_out ((rect (twoLtTwoDepth n r)).sup Prod.fst)
    let L₂ := (rect (twoLtTwoDepth n r)).sup Prod.snd
    ∃ (K_slow : ℝ≥0) (entryCap : Pos),
      ∀ (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
        (_hparBook : pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m₀ rawRates costBook = par),
        ∃ (C_err : ℝ≥0) (stageCap : Pos),
          (stageCap : ℝ) ≤ (entryCap : ℝ) ∧ (stageCap : ℝ) ≤ 1 ∧
          ∀ (site : MixedPhysicalSite Reg «ι» n M)
            (_hatlas : site.atlas = atlas) (_hwin : site.window = win.window)
            (_hexp16 : site.exponent ≤ 1 / 16)
            (_hamp : site.amplitude ≤ (stageCap : ℝ)),
            ((3 * (enlargedCellCountCoeff «ι» n (twoBandHarmCoeff n A_cmp)
                (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primaryCount * (1 : ℝ)) *
                (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthG i)
                  (site.transition (quarticFeedbackBase m₀ depthG i)) freq * (K_slow : ℝ)) *
                ((weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).coefficient : ℝ)) *
                site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
             ((enlargedCellCountCoeff «ι» n (twoBandHarmCoeff n A_cmp)
                (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primaryCount * (1 : ℝ)) *
                forcingTransitionPrice (site.transition (quarticFeedbackBase m₀ depthG i)) (quarticFeedbackBase m₀ depthG i) *
                (C_err : ℝ)) *
                site.amplitude ^ (weightedGammaErr (q := q) j dual basis atlas win r m₀ i par rawRates costBook -
                  9 / 8 - ((costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀).primaryCount.loss : ℝ) *
                  (par.β + par.η) - ((n : ℝ) + 0) * par.β) ≤ 1) ∧
            ∀ {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
              (rim : MaterialPhaseCollar site.atlas site.window)
              (phase : Reg → M → ℝ) (wave : Reg → ℝ)
              {U V Z : Weight}
              (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
              (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
              (_hmask : ∀ c, (G.partition c : M → ℝ) =
                physicalGridMask site.atlas site.center site.scale origin (drivenCoarsePos site r) (G.origin c) (cellIdx c))
              {δ_cmp : ℝ}
              (_hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
              (_hcarry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
              (_hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
              (w : Pos) (_scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
              (_hOutLeW : 8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β) ≤ (w : ℝ) / 2)
              (_hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n (drivenCoarsePos site r)) ≤ δ_cmp)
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
              (_hLU : P_U.loss ≤ ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
                (fun t : Fin 3 ↦ (rawRates t).buffered)
                (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
                (nativeGridCountRate «ι» n)).2 0).loss)
              (_hLV : 1 ≤ i.val → P_V.loss ≤ ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
                (fun t : Fin 3 ↦ (rawRates t).buffered)
                (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
                (nativeGridCountRate «ι» n)).2 1).loss)
              (_hLZ : 2 ≤ i.val → P_Z.loss ≤ ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
                (fun t : Fin 3 ↦ (rawRates t).buffered)
                (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
                (nativeGridCountRate «ι» n)).2 2).loss)
              (_hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o L₂ P_req
                  (keyScale key) P_U (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (_hVatt : 1 ≤ i.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) V o L₂ P_req
                  (keyScale key) P_V (par.β + par.η) 1 keyOwner keyCenter keyScale key C_V z)
              (_hZatt : 2 ≤ i.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Z o L₂ P_req
                  (keyScale key) P_Z (par.β + par.η) 2 keyOwner keyCenter keyScale key C_Z z),
              ∀ (a : Fin G.count), (mixedGridLabel G.labels a).support.card ≤ 1 →
                HasWeightedKeySolve (q := q) j dual basis site phase wave G r m₀ par rawRates costBook
                  origin cellIdx R_supp (twoBandHarmCoeff n A_cmp) grade_hi P_out freq K_slow C_err
                  (weightedGammaErr (q := q) j dual basis atlas win r m₀ i par rawRates costBook)
                  keyOwner keyCenter keyScale a := by
  intro depthG depth G_ord grid M_ann N_ord hgrade rect P_req L₂
  let C_row := weightedHermiteFoldedSourceCoeff j atlas win L₂ P_U P_V P_Z i C_U C_V C_Z
  have hCrow0 : 0 ≤ C_row :=
    weightedHermiteFoldedSourceCoeff_nonneg j atlas win L₂ P_U P_V P_Z i hCU
  obtain ⟨K_slow, entryCap, hMaster⟩ :=
    raw_driven_weighted_ownerSolve_of_room_and_folded_source.{uM, uHost, uI, uCut} (q := q)
      j dual basis atlas win r m₀ i par R_supp hRsupp1 (twoBandHarmCoeff n A_cmp) grade_hi P_out hgrade_ge
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left C_row
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 hCrow0
  refine ⟨K_slow, entryCap, ?_⟩
  intro rawRates costBook hparBook
  obtain ⟨C_err, hSolveBook⟩ := hMaster rawRates costBook hparBook
  obtain ⟨stageCap, hCapLeEntry, hCapLe1, hGates⟩ :=
    exists_weighted_hermite_stage_caps (q := q) j dual basis atlas win r m₀ i rawRates costBook
      (twoBandHarmCoeff n A_cmp) freq K_slow C_err entryCap
  refine ⟨C_err, stageCap, hCapLeEntry, hCapLe1, ?_⟩
  intro site hatlas hwin hexp16 hamp
  refine ⟨by have hG := hGates site hatlas hwin hamp; rw [hparBook] at hG; exact hG, ?_⟩
  intro Cut _ _ rim phase wave U V Z G origin cellIdx hmask δ_cmp hCmp hcarry hObsWin
    w scaleW hOutLeW hCollarCell hCollarOut keyOwner keyCenter keyScale ord hord
    hPalHit hKeyWit hLU hLV hLZ hUatt hVatt hZatt a ha
  exact weighted_stage_solve_slot_core.{uM, uI, uHost, uCut} (q := q) j dual basis atlas win r m₀ i par
    R_in R_supp hRsupp1 A_cmp hAcmp hLadder1 hLadder2 hRinLeOut grade_hi P_out
    floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left hfloor hcap_ang
    P_U P_V P_Z hCU hCV hCZ rawRates costBook hparBook K_slow C_err entryCap
    site hatlas hwin hexp16 (hamp.trans hCapLeEntry) rim phase wave G origin cellIdx hmask
    hCmp hcarry hObsWin w scaleW hOutLeW hCollarCell hCollarOut keyOwner keyCenter keyScale
    hord hPalHit hKeyWit hLU hLV hLZ hUatt hVatt hZatt hSolveBook a ha

/-- **Stage-2 Two-Band Left-Sector-Orthogonal Weighted Hermite Constructor**:
Handles BOTH Band-0 (`key = .inl u`, scale `coarse`, via `quarticFoldedSourceRows_stage2_left_eq`
on `(U, Y_w, Z_w)`) AND Band-1 (`key = .inr v`, scale `meshFine`, directly on `(U, V₂, Z₂)`)
with the EXACT same pre-state `(K_slow, entryCap, C_err, stageCap)`! -/
theorem exists_weighted_stage2_twoBand_solves_of_keyWitness
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ)
    (par : PhysicalFeedbackParameters n r)
    (R_in R_supp : ℝ) (hRsupp1 : 1 ≤ R_supp) (A_cmp : ℝ) (hAcmp : 1 ≤ A_cmp)
    (hLadder1 : R_in + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R_supp)
    (hLadder2 : (Real.sqrt (n : ℝ) + 1) + A_cmp * (R_in + 8 * R_supp) ≤ (twoBandHarmCoeff n A_cmp : ℝ))
    (hRinLeOut : R_in ≤ 8 * R_supp)
    (grade_hi P_out : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 2 ≤ grade_hi)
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
        let src := (book.1 2).positiveRate
        let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
          (3 * ((2 : Fin 3).val : ℝ) / 2) * (1 / 16 : ℝ)
        ∃ (C_err : ℝ≥0) (stageCap : Pos),
          (stageCap : ℝ) ≤ (entryCap : ℝ) ∧ (stageCap : ℝ) ≤ 1 ∧
          ∀ (site : MixedPhysicalSite Reg «ι» n M)
            (_hatlas : site.atlas = atlas) (_hwin : site.window = win.window)
            (_hexp16 : site.exponent ≤ 1 / 16)
            (_hamp : site.amplitude ≤ (stageCap : ℝ)),
            let grade₀ := quarticFeedbackBase m₀ depthG 2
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
              {U Y_w P Z_w R_w : Weight}
              (hUord : U.hasLetterOrder 1) (hYord : Y_w.hasLetterOrder 2) (hZord : Z_w.hasLetterOrder 3)
              (hUleft : HasOnlyLeftLabels U) (hYleft : HasOnlyLeftLabels Y_w) (hZleft : HasOnlyLeftLabels Z_w)
              (hPonly : HasOnlyRightLabels P) (hPsome : HasSomeRightLabel P) (hPmean : P.weight.mean = 0)
              (hRsome : HasSomeRightLabel R_w) (hRmean : R_w.weight.mean = 0)
              (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U
                (appendMixedWeight Y_w P) (appendMixedWeight Z_w R_w) 2 Cut)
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
              (_hScaleL : ∀ u : ℕ, (keyScale (.inl u) : ℝ) = Real.sqrt (site.amplitude ^ blockExponent r))
              (_hScaleR : ∀ v : ℕ, (keyScale (.inr v) : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent r + 2 * par.β)))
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
              (_hLV : P_V.loss ≤ (book.2 1).loss)
              (_hLZ : P_Z.loss ≤ (book.2 2).loss)
              (meshFine : Pos) (_hFineEq : (meshFine : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent r + 2 * par.β)))
              (_hUatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o L₂ P_req
                  meshFine P_U (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (_hVatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) (appendMixedWeight Y_w P) o L₂ P_req
                  meshFine P_V (par.β + par.η) 1 keyOwner keyCenter keyScale key C_V z)
              (_hZatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) (appendMixedWeight Z_w R_w) o L₂ P_req
                  meshFine P_Z (par.β + par.η) 2 keyOwner keyCenter keyScale key C_Z z)
              (_hUatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o L₂ P_req
                  ⟨Real.sqrt (site.amplitude ^ blockExponent r), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  P_U (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (_hYatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Y_w o L₂ P_req
                  ⟨Real.sqrt (site.amplitude ^ blockExponent r), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  P_V (par.β + par.η) 1 keyOwner keyCenter keyScale key C_V z)
              (_hZatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Z_w o L₂ P_req
                  ⟨Real.sqrt (site.amplitude ^ blockExponent r), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  P_Z (par.β + par.η) 2 keyOwner keyCenter keyScale key C_Z z),
              let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              ∀ (a : Fin G.count), (mixedGridLabel G.labels a).support.card ≤ 1 →
                Nonempty (WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
                  origin coarse cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a) := by
  intro depthG depth G_ord grid M_ann N_ord hgrade rect P_req L₂ R_harm
  let C_row := weightedHermiteFoldedSourceCoeff j atlas win L₂ P_U P_V P_Z 2 C_U C_V C_Z
  have hCrow0 : 0 ≤ C_row :=
    weightedHermiteFoldedSourceCoeff_nonneg j atlas win L₂ P_U P_V P_Z 2 hCU
  obtain ⟨K_slow, entryCap, hMaster⟩ :=
    raw_driven_weighted_ownerSolve_of_room_and_folded_source.{uM, uHost, uI, uCut} (q := q)
      j dual basis atlas win r m₀ 2 par R_supp hRsupp1 R_harm grade_hi P_out hgrade_ge
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left C_row
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 hCrow0
  refine ⟨K_slow, entryCap, ?_⟩
  intro rawRates costBook hparBook rates prices book src γ_err
  obtain ⟨C_err, hSolveBook⟩ := hMaster rawRates costBook hparBook
  obtain ⟨stageCap, hCapLeEntry, hCapLe1, hGates⟩ :=
    exists_weighted_hermite_stage_caps (q := q) j dual basis atlas win r m₀ 2 rawRates costBook
      R_harm freq K_slow C_err entryCap
  refine ⟨C_err, stageCap, hCapLeEntry, hCapLe1, ?_⟩
  intro site hatlas hwin hexp16 hamp
  have hGatesSite :
      let grade₀ := quarticFeedbackBase m₀ depthG 2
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
  intro Cut _ _ rim phase wave U Y_w P Z_w R_w hUord hYord hZord hUleft hYleft hZleft
    hPonly hPsome hPmean hRsome hRmean G origin cellIdx hmask δ_cmp hCmp hcarry hObsWin
    w scaleW hOutLeW hCollarCell hCollarOut keyOwner keyCenter keyScale hScaleL hScaleR
    ord hord hPalHit hKeyWit hLU hLV hLZ meshFine hFineEq
    hUatt_fine hVatt_fine hZatt_fine hUatt_coarse hYatt_coarse hZatt_coarse coarse a ha
  obtain ⟨key, k, hk_pos, hk_le, hkeyPal, horient⟩ :=
    singleLetter_mixedGridLabel_decomp site G a ha
  obtain ⟨x_exp, hband, hdEq, hwaveD, hdeltaD, Host, law, body, yc, N₁, P_rm, j_slot, hc, t,
    t_row, R₀, R_B, F₀, E₀, hmetEq, hstrEq, ⟨hcond⟩, hfreq, hbeta, hpaid, hfitW, hreg, hgeo,
    hWinObs, hBallInP⟩ := hKeyWit key
  let o := keyOwner key
  let c := keyCenter key
  let d := keyScale key
  have hd_sub : (⟨Real.sqrt (site.amplitude ^ x_exp),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d :=
    Subtype.ext hdEq.symm
  have hwaveX : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2 := by rw [hwaveD, hdEq]
  have hdeltaX : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2 := by rw [← hdEq]; exact hdeltaD
  have hcoarse1 : (coarse : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  have hdBds := band_scale_le_coarse site.positive site.small par hband
  have hdMesh : (d : ℝ) ≤ (coarse : ℝ) := hdEq ▸ hdBds.1
  have hd1 : (d : ℝ) ≤ 1 := hdEq ▸ hdBds.2
  have hballs := hermite_room_balls_of_observed site rim o P_rm.window c w
    hWinObs (hObsWin o) hBallInP
  have hSuppLeOut : R_supp ≤ 8 * R_supp := by linarith only [hRsupp1]
  have hGeo5 := stage_singleLetter_room_geometry site G origin coarse cellIdx hmask
    hAcmp hCmp hcarry par.beta_pos.le hLadder1 hLadder2 hRinLeOut hSuppLeOut
    hOutLeW hCollarCell hCollarOut (mixedGridCell G.labels a) o c P_rm.window
    hballs.1 hballs.2.1 hWinObs (hPalHit (mixedGridCell G.labels a) key hkeyPal)
  have hcongr := site_atlas_win_congr (q := q) j dual basis r m₀ L₂ rawRates costBook
    P_U P_V P_Z 2 C_U C_V C_Z ⟨site.window, site.closed, site.inside⟩ win hatlas hwin
  have hparSite : pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par :=
    hcongr.1.trans hparBook
  have hbookSite : prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
      rates (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n) = book := by
    dsimp only [book, prices]; rw [hcongr.2.1]
  have hCrowSite : weightedHermiteFoldedSourceCoeff j site.atlas
      ⟨site.window, site.closed, site.inside⟩ L₂ P_U P_V P_Z 2 C_U C_V C_Z = C_row :=
    hcongr.2.2
  let live := site.withMaterialPhases phase wave
  let ext2 := quarticFoldedSourceRows j
    (U.carriers (live.phase o) (live.wavelength o))
    ((appendMixedWeight Y_w P).carriers (live.phase o) (live.wavelength o))
    ((appendMixedWeight Z_w R_w).carriers (live.phase o) (live.wavelength o))
    (site.chart o) (site.chart o) (Finsupp.single key k) 2 (G.ownerMask (mixedGridCell G.labels a) o)
  have hFold :
      ContDiffOn ℝ ∞ ext2.1 (P_rm.window ∩ (site.chart o).target) ∧
      ContDiffOn ℝ ∞ ext2.2 (P_rm.window ∩ (site.chart o).target) ∧
      (∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
        ForcingJet L₂ d (P_rm.window ∩ (site.chart o).target) {x} ext2.1
          (C_row * src.value site.amplitude site.δ (par.β + par.η) (2 : Fin 3).val /
            (1 + dist x c / (d : ℝ)) ^ P_req)) ∧
      (∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
        ForcingJet L₂ d (P_rm.window ∩ (site.chart o).target) {x} ext2.2
          (C_row * src.value site.amplitude site.δ (par.β + par.η) (2 : Fin 3).val /
            (1 + dist x c / (d : ℝ)) ^ P_req)) := by
    cases key with
    | inl u_k =>
      have hdCoarse : d = coarse := Subtype.ext (hScaleL u_k)
      have hInChart : ∀ cell : Cut, tsupport (G.partition cell) ⊆ (live.chart (G.origin cell)).source := by
        intro cell y hy
        rw [hmask cell] at hy
        exact (physicalGridMask_window site.atlas site.center site.scale origin coarse (G.origin cell) (cellIdx cell) hy).1
      let G_left : RegisteredGridSpectrum live U Y_w Z_w 2 Cut :=
        RegisteredGridSpectrum.on_rooms live U Y_w Z_w 2 hUord (fun _ => hYord) (fun _ => hZord)
          G.origin G.partition hInChart
      have hFoldL := quarticFoldedSourceRows_attenuated_for_weighted_hermite (q := q)
        j dual basis site phase wave G_left r m₀ rawRates costBook origin coarse hcoarse1 cellIdx hmask hcarry
        (mixedGridCell G.labels a) o hGeo5.1 (.inl u_k) k hk_pos L₂ P_req d hd1 hdMesh
        P_rm.window P_rm.openWindow c keyOwner keyCenter keyScale rfl rfl rfl
        hGeo5.2.2.2.1 hGeo5.2.2.2.2 P_U P_V P_Z hCU hCV hCZ
        (by rw [hbookSite]; exact hLU)
        (fun _ => by rw [hbookSite]; exact hLV)
        (fun _ => by rw [hbookSite]; exact hLZ)
        (fun x hx => by
          have hxObs := hGeo5.2.2.2.2 x hx
          rw [hparSite, hdCoarse]; exact hUatt_coarse (.inl u_k) o x hxObs)
        (fun _ x hx => by
          have hxObs := hGeo5.2.2.2.2 x hx
          rw [hparSite, hdCoarse]; exact hYatt_coarse (.inl u_k) o x hxObs)
        (fun _ x hx => by
          have hxObs := hGeo5.2.2.2.2 x hx
          rw [hparSite, hdCoarse]; exact hZatt_coarse (.inl u_k) o x hxObs)
      rw [hparSite, hbookSite, hCrowSite] at hFoldL
      have hExtEq : ext2 = quarticFoldedSourceRows j
          (U.carriers (live.phase o) (live.wavelength o))
          (Y_w.carriers (live.phase o) (live.wavelength o))
          (Z_w.carriers (live.phase o) (live.wavelength o))
          (site.chart o) (site.chart o) (Finsupp.single (.inl u_k) k) 2
          (G_left.ownerMask (mixedGridCell G.labels a) o) :=
        quarticFoldedSourceRows_stage2_left_eq j U Y_w P Z_w R_w hUleft hYleft hZleft
          hPonly hPsome hPmean hRsome hRmean (live.phase o) (live.wavelength o)
          (site.chart o) (site.chart o) u_k k hk_pos.ne' (G.ownerMask (mixedGridCell G.labels a) o)
      rw [hExtEq]; exact hFoldL
    | inr v_k =>
      have hdFine : d = meshFine := Subtype.ext ((hScaleR v_k).trans hFineEq.symm)
      have hFoldR := quarticFoldedSourceRows_attenuated_for_weighted_hermite (q := q)
        j dual basis site phase wave G r m₀ rawRates costBook origin coarse hcoarse1 cellIdx hmask hcarry
        (mixedGridCell G.labels a) o hGeo5.1 (.inr v_k) k hk_pos L₂ P_req d hd1 hdMesh
        P_rm.window P_rm.openWindow c keyOwner keyCenter keyScale rfl rfl rfl
        hGeo5.2.2.2.1 hGeo5.2.2.2.2 P_U P_V P_Z hCU hCV hCZ
        (by rw [hbookSite]; exact hLU)
        (fun _ => by rw [hbookSite]; exact hLV)
        (fun _ => by rw [hbookSite]; exact hLZ)
        (fun x hx => by
          have hxObs := hGeo5.2.2.2.2 x hx
          rw [hparSite, hdFine]; exact hUatt_fine (.inr v_k) o x hxObs)
        (fun _ x hx => by
          have hxObs := hGeo5.2.2.2.2 x hx
          rw [hparSite, hdFine]; exact hVatt_fine (.inr v_k) o x hxObs)
        (fun _ x hx => by
          have hxObs := hGeo5.2.2.2.2 x hx
          rw [hparSite, hdFine]; exact hZatt_fine (.inr v_k) o x hxObs)
      rw [hparSite, hbookSite, hCrowSite] at hFoldR
      exact hFoldR
  obtain ⟨S, _⟩ :=
    hSolveBook site hatlas hwin hexp16 (hamp.trans hCapLeEntry) rim phase wave G origin coarse cellIdx a
      o key k hk_pos hk_le horient x_exp hband hwaveX hdeltaX
      P_rm hmetEq hstrEq j_slot c hc t hcond hfreq hbeta hord hpaid w hfitW scaleW hreg hgeo
      hballs.1 hballs.2.1 hballs.2.2 hGeo5.1 hGeo5.2.1 hGeo5.2.2.1
      hFold.1 hFold.2.1
      (by rw [hd_sub, ← hdEq]; exact hFold.2.2.1)
      (by rw [hd_sub, ← hdEq]; exact hFold.2.2.2)
  exact ⟨S⟩

omit [BoundarylessManifold 𝓘(ℝ, X) M] in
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

omit [BoundarylessManifold 𝓘(ℝ, X) M] in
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
#print axioms quarticFoldedSourceRows_stage2_left_eq
#print axioms exists_weighted_stage_solves_of_keyWitness
#print axioms exists_weighted_stage2_twoBand_solves_of_keyWitness
#print axioms enlargedBand0AttenuatedStage_of_solves
#print axioms enlargedDrivenStage_of_solves

end CriticalEmbedding.Feedback.Neon2MainDrivenStages
