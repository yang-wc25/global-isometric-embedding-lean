import CriticalEmbedding.Feedback.ChargedAtlasComparison
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly

/-!
# Key-Centered Support Invariant & Exact Stage-0/1/2 W3 Ball Geometry (`Neon2KeySupportGeometry`)

Zero-`Coefficients/` (ZERO `NativeMatchedSheets`, ZERO `MaterialHaarRoom`) geometric bridge closing
the non-circular Stage-0 → Stage-1 → Stage-2 support radius ladder and all three geometric ball
hypotheses (`hpartSrc`, `hpartBall`, `hballGrid`) of W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source` (plus `hsuppInWin`, `hsuppObs` of
`Neon2HighOrderAttenuationBridge.quarticFoldedSourceRows_attenuated_for_weighted_hermite`):

1. **Section 1 — `KeyCenteredSupport` Invariant & Weight Combinators**:
   Tracks `tsupport realField ∪ tsupport imagField ⊆ (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_rad`
   directly around each key's packet center `c = keyCenter key` (completely independent of `R_harm`!),
   breaking the circular `R_harm → R_supp → 9 * A_cmp * R_supp` loop across Stages 0, 1, and 2.
2. **Section 2 — Two-Chart Hit-Point Geometry (`cell_hit_support_and_grid_ball_of_keyCenteredSupport`)**:
   From `ChargedAtlasComparisonNear`, `KeyCenteredSupport`, and `physicalGridSourceBody_ball`, proves
   `hpartSrc`, `hpartBall`, and `hballGrid` simultaneously for any cell hit by `key`.
3. **Section 3 — Unified Pre-State Stage-0/1/2 Radius Ladder & Collar Cap**:
   Fixes explicit non-circular pre-state constants `twoBandSuppCoeff0 ≤ twoBandSuppCoeff1 ≤ twoBandSuppCoeff2`
   and ONE shared `twoBandHarmCoeff n A_cmp : ℝ≥0` valid for ALL three stages, plus ONE pure pre-state
   amplitude cap `exists_keySupport_collar_cap` guaranteeing all collar inequalities AND
   `8 * twoBandSuppCoeff2 * coarse * h^(-par.β) ≤ w / 2`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2KeySupportGeometry

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: `KeyCenteredSupport` Invariant & Weight Combinators -/

section KeyCentered

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Every mode `a` of `W` whose label contains `key` has both real and imaginary topological
supports inside `(site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_rad`. -/
def KeyCenteredSupport
    (site : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_rad : ℝ) (W : Weight) : Prop :=
  ∀ a : Fin W.weight.count, ∀ key ∈ (W.label a).support,
    tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_rad

theorem keyCenteredSupport_mono
    {site : MixedPhysicalSite Reg «ι» n M} {keyOwner : Reg → «ι»} {keyCenter : Reg → X}
    {R₁ R₂ : ℝ} {W : Weight} (hR : R₁ ≤ R₂)
    (h : KeyCenteredSupport site keyOwner keyCenter R₁ W) :
    KeyCenteredSupport site keyOwner keyCenter R₂ W :=
  fun a key hk => (h a key hk).trans (Set.image_mono (Metric.closedBall_subset_closedBall hR))

/-- Any single-letter primary cover whose bodies lie in `closedBall (keyCenter (primary a)) R_rad`
immediately satisfies `KeyCenteredSupport`. -/
theorem keyCenteredSupport_of_primaryCover
    (site : MixedPhysicalSite Reg «ι» n M) (φ : Reg → M → ℝ) (wave : Reg → ℝ)
    (U : Weight) (cover : MixedPrimaryCover (site.withMaterialPhases φ wave) U)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_rad : ℝ)
    (hown : ∀ a, keyOwner (cover.primary a) = cover.source a)
    (hbody : ∀ a, cover.body a ⊆ Metric.closedBall (keyCenter (cover.primary a)) R_rad) :
    KeyCenteredSupport site keyOwner keyCenter R_rad U := by
  intro a key hk
  have hkeyEq : key = cover.primary a := by
    rcases cover.label a with hpos | hneg
    · rw [hpos] at hk
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
    · rw [hneg] at hk
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  rw [hkeyEq, hown a]
  exact Set.union_subset
    ((cover.realBody a).trans (Set.image_mono (hbody a)))
    ((cover.imagBody a).trans (Set.image_mono (hbody a)))

/-- Scaling a `MixedPhysicalWeight` preserves `KeyCenteredSupport` (zero radius change). -/
theorem keyCenteredSupport_scale
    {site : MixedPhysicalSite Reg «ι» n M} {keyOwner : Reg → «ι»} {keyCenter : Reg → X}
    {R_rad : ℝ} {W : Weight} (c : ℝ)
    (h : KeyCenteredSupport site keyOwner keyCenter R_rad W) :
    KeyCenteredSupport site keyOwner keyCenter R_rad (scaleMixedWeight W c) := by
  intro a key hk
  refine Set.Subset.trans ?_ (h a key hk)
  refine Set.union_subset ?_ ?_
  · refine Set.Subset.trans ?_ Set.subset_union_left
    exact tsupport_smul_subset_right (fun _ : M => c) (W.weight.realField a)
  · refine Set.Subset.trans ?_ Set.subset_union_right
    exact tsupport_smul_subset_right (fun _ : M => c) (W.weight.imagField a)

/-- Appending two weights preserves `KeyCenteredSupport` at radius `max R₁ R₂`. -/
theorem keyCenteredSupport_append
    {site : MixedPhysicalSite Reg «ι» n M} {keyOwner : Reg → «ι»} {keyCenter : Reg → X}
    {R₁ R₂ : ℝ} {W₁ W₂ : Weight}
    (h₁ : KeyCenteredSupport site keyOwner keyCenter R₁ W₁)
    (h₂ : KeyCenteredSupport site keyOwner keyCenter R₂ W₂) :
    KeyCenteredSupport site keyOwner keyCenter (max R₁ R₂) (appendMixedWeight W₁ W₂) := by
  intro a key hk
  dsimp only [appendMixedWeight, appendQuarticWeight] at hk ⊢
  cases hj : finSumFinEquiv.symm a with
  | inl i =>
    simp only [hj, Sum.elim_inl] at hk ⊢
    exact (h₁ i key hk).trans (Set.image_mono (Metric.closedBall_subset_closedBall (le_max_left R₁ R₂)))
  | inr j =>
    simp only [hj, Sum.elim_inr] at hk ⊢
    exact (h₂ j key hk).trans (Set.image_mono (Metric.closedBall_subset_closedBall (le_max_right R₁ R₂)))

omit [Fintype «ι»] in
/-- Stage output propagation: if every single-letter mode of `W` is supported in
`closedBall (keyCenter key) R_single` and every multi-letter mode of `W` is carried by a cell `c`
whose support lies in `closedBall (keyCenter key) R_cell`, then `W` satisfies
`KeyCenteredSupport` at radius `max R_single R_cell`. -/
theorem keyCenteredSupport_of_single_and_multi
    {Cut : Type*} (site : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_single R_cell : ℝ) (W : Weight)
    (part : Cut → M → ℝ) (palette : Cut → Finset Reg)
    (hSingle : ∀ a : Fin W.weight.count, (W.label a).support.card ≤ 1 → ∀ key ∈ (W.label a).support,
      tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
        (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_single)
    (hMulti : ∀ a : Fin W.weight.count, 2 ≤ (W.label a).support.card →
      ∃ c : Cut, (W.label a).support ⊆ palette c ∧
        tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆ tsupport (part c))
    (hCell : ∀ c : Cut, ∀ key ∈ palette c,
      tsupport (part c) ⊆ (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_cell) :
    KeyCenteredSupport site keyOwner keyCenter (max R_single R_cell) W := by
  intro a key hk
  by_cases h1 : (W.label a).support.card ≤ 1
  · exact (hSingle a h1 key hk).trans
      (Set.image_mono (Metric.closedBall_subset_closedBall (le_max_left R_single R_cell)))
  · obtain ⟨c, hpal, hsupp⟩ := hMulti a (by omega)
    exact (hsupp.trans (hCell c key (hpal hk))).trans
      (Set.image_mono (Metric.closedBall_subset_closedBall (le_max_right R_single R_cell)))

omit [Fintype «ι»] in
/-- Extracting a hit point `p₀ ∈ B` from `key ∈ W.occupiedLetters B` when `W` has `KeyCenteredSupport`. -/
theorem exists_hit_point_of_mem_occupiedLetters
    {site : MixedPhysicalSite Reg «ι» n M} {keyOwner : Reg → «ι»} {keyCenter : Reg → X}
    {R_rad : ℝ} {W : Weight}
    (hW : KeyCenteredSupport site keyOwner keyCenter R_rad W)
    {B : Set M} {key : Reg} (hmem : key ∈ W.occupiedLetters B) :
    ∃ p₀ ∈ B, p₀ ∈ (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_rad := by
  obtain ⟨a, ha, hkey⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨_, p₀, hp₀B, hp₀Live⟩ := Finset.mem_filter.mp ha
  exact ⟨p₀, hp₀B, hW a key hkey hp₀Live⟩

end KeyCentered

/-! ## Section 2: Two-Chart Hit-Point Geometry (`hpartSrc`, `hpartBall`, `hballGrid`) -/

section TwoChartHitGeometry

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n

omit [BoundarylessManifold 𝓘(ℝ, X) M] in
/-- **Master Two-Chart Cell-Hit Geometry**:
Given a physical grid cell `(o₀, idx)` (`mask := physicalGridMask ... origin coarse o₀ idx`,
`z₀ := nativeGridCenter (origin o₀) coarse idx`, `r_cell := materialGridRadius n coarse`) containing
at least one hit point `p₀ ∈ tsupport mask ∩ (site.chart o).symm '' closedBall c R_in`, together with
`ChargedAtlasComparisonNear site.atlas win δ_cmp A_cmp` (`1 ≤ A_cmp`) and the collar caps:
- `(site.scale : ℝ) * (2 * r_cell) ≤ δ_cmp`,
- `(site.scale : ℝ) * (R_in + R_out) ≤ δ_cmp`,
simultaneously proves all three geometric hypotheses of W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source`:
1. `tsupport mask ⊆ (site.chart o).source` (`hpartSrc`),
2. `(site.chart o) '' tsupport mask ⊆ closedBall c (R_in + 2 * A_cmp * r_cell)` (`hpartBall`),
3. `∀ y ∈ (site.chart o).symm '' closedBall c R_out, y ∈ (site.chart o₀).source ∧ site.chart o₀ y ∈ closedBall z₀ (r_cell + A_cmp * (R_in + R_out))` (`hballGrid`)! -/
theorem cell_hit_support_and_grid_ball
    (site : MixedPhysicalSite Reg «ι» n M)
    (origin : «ι» → X) (coarse : Pos) (o₀ o : «ι») (idx : Fin n → ℤ)
    (c : X) (R_in R_out : ℝ)
    {δ_cmp A_cmp : ℝ} (hAcmp : 1 ≤ A_cmp)
    (hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hRinTgt : Metric.closedBall c R_in ⊆ (site.chart o).target)
    (hRinWin : (site.chart o).symm '' Metric.closedBall c R_in ⊆ site.window o)
    (hRoutTgt : Metric.closedBall c R_out ⊆ (site.chart o).target)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp)
    (hCollarOut : (site.scale : ℝ) * (R_in + R_out) ≤ δ_cmp)
    (hHit : ∃ p₀ ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin coarse o₀ idx),
      p₀ ∈ (site.chart o).symm '' Metric.closedBall c R_in) :
    let mask := physicalGridMask site.atlas site.center site.scale origin coarse o₀ idx
    let z₀ := nativeGridCenter (origin o₀) coarse idx
    let r_cell := materialGridRadius n coarse
    tsupport mask ⊆ (site.chart o).source ∧
    (site.chart o) '' tsupport mask ⊆ Metric.closedBall c (R_in + 2 * A_cmp * r_cell) ∧
    (∀ y ∈ (site.chart o).symm '' Metric.closedBall c R_out,
      y ∈ (site.chart o₀).source ∧
      site.chart o₀ y ∈ Metric.closedBall z₀ (r_cell + A_cmp * (R_in + R_out))) := by
  intro mask z₀ r_cell
  have hAcmpNN : 0 ≤ A_cmp := zero_le_one.trans hAcmp
  obtain ⟨p₀, hp₀Mask, u₀, hu₀Ball, hu₀Eq⟩ := hHit
  have hp₀WinO : p₀ ∈ site.window o := hu₀Eq ▸ hRinWin ⟨u₀, hu₀Ball, rfl⟩
  have hp₀SrcO : p₀ ∈ (site.chart o).source := hu₀Eq ▸ (site.chart o).map_target (hRinTgt hu₀Ball)
  have hp₀ChartO : site.chart o p₀ = u₀ := by
    rw [← hu₀Eq]; exact (site.chart o).right_inv (hRinTgt hu₀Ball)
  have hp₀DistO : dist (site.chart o p₀) c ≤ R_in := by
    rw [hp₀ChartO]; exact Metric.mem_closedBall.mp hu₀Ball
  have hp₀Part : p₀ ∈ tsupport (site.atlas.part o₀) :=
    physicalGridMask_tsupport site.atlas site.center site.scale origin coarse o₀ idx hp₀Mask
  have hp₀WinO0 : p₀ ∈ site.window o₀ := hcarry o₀ hp₀Part
  have hp₀SrcO0 : p₀ ∈ (site.chart o₀).source := site.inside o₀ hp₀WinO0
  have hp₀DistO0 : dist (site.chart o₀ p₀) z₀ ≤ r_cell := by
    have hmem : site.chart o₀ p₀ ∈ physicalGridSourceBody site.atlas site.center site.scale origin coarse o₀ idx :=
      ⟨p₀, hp₀Mask, rfl⟩
    exact (Metric.mem_ball.mp (physicalGridSourceBody_ball site origin coarse o₀ idx hmem)).le
  have hmaskPoint (y : M) (hy : y ∈ tsupport mask) :
      y ∈ (site.chart o).source ∧ dist (site.chart o y) c ≤ R_in + 2 * A_cmp * r_cell := by
    have hyPart : y ∈ tsupport (site.atlas.part o₀) :=
      physicalGridMask_tsupport site.atlas site.center site.scale origin coarse o₀ idx hy
    have hySrcO0 : y ∈ (site.chart o₀).source := site.inside o₀ (hcarry o₀ hyPart)
    have hyDistO0 : dist (site.chart o₀ y) z₀ ≤ r_cell :=
      (Metric.mem_ball.mp (physicalGridSourceBody_ball site origin coarse o₀ idx ⟨y, hy, rfl⟩)).le
    have hdistYO0 : dist (site.chart o₀ y) (site.chart o₀ p₀) ≤ 2 * r_cell := by
      have htri := dist_triangle (site.chart o₀ y) z₀ (site.chart o₀ p₀)
      rw [dist_comm z₀ (site.chart o₀ p₀)] at htri
      linarith only [htri, hyDistO0, hp₀DistO0]
    have hstep := hCmp site.center site.scale o₀ o p₀ p₀ y hp₀WinO hp₀WinO0 hySrcO0 hp₀SrcO0
      (by rw [dist_self, mul_zero]; exact (mul_nonneg site.scale.property.le
        (mul_nonneg zero_le_two (materialGridRadius_pos n coarse).le)).trans hCollarCell)
      ((mul_le_mul_of_nonneg_left hdistYO0 site.scale.property.le).trans hCollarCell)
    refine ⟨hstep.1, ?_⟩
    have htri := dist_triangle (site.chart o y) (site.chart o p₀) c
    have hmul : A_cmp * dist (site.chart o₀ y) (site.chart o₀ p₀) ≤ 2 * A_cmp * r_cell := by
      have h1 := mul_le_mul_of_nonneg_left hdistYO0 hAcmpNN
      linarith only [h1]
    linarith only [htri, hstep.2, hmul, hp₀DistO]
  refine ⟨fun y hy => (hmaskPoint y hy).1, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact Metric.mem_closedBall.mpr (hmaskPoint y hy).2
  · rintro _ ⟨u, huBall, rfl⟩
    set y := (site.chart o).symm u
    have hySrcO : y ∈ (site.chart o).source := (site.chart o).map_target (hRoutTgt huBall)
    have hyChartO : site.chart o y = u := (site.chart o).right_inv (hRoutTgt huBall)
    have hyDistO : dist (site.chart o y) c ≤ R_out := by
      rw [hyChartO]; exact Metric.mem_closedBall.mp huBall
    have hdistYO : dist (site.chart o y) (site.chart o p₀) ≤ R_in + R_out := by
      have htri := dist_triangle (site.chart o y) c (site.chart o p₀)
      rw [dist_comm c (site.chart o p₀)] at htri
      linarith only [htri, hyDistO, hp₀DistO]
    have hRinOutNN : 0 ≤ R_in + R_out := dist_nonneg.trans hdistYO
    have hstep := hCmp site.center site.scale o o₀ p₀ p₀ y hp₀WinO0 hp₀WinO hySrcO hp₀SrcO
      (by rw [dist_self, mul_zero]; exact (mul_nonneg site.scale.property.le hRinOutNN).trans hCollarOut)
      ((mul_le_mul_of_nonneg_left hdistYO site.scale.property.le).trans hCollarOut)
    refine ⟨hstep.1, Metric.mem_closedBall.mpr ?_⟩
    have htri := dist_triangle (site.chart o₀ y) (site.chart o₀ p₀) z₀
    have hmul : A_cmp * dist (site.chart o y) (site.chart o p₀) ≤ A_cmp * (R_in + R_out) :=
      mul_le_mul_of_nonneg_left hdistYO hAcmpNN
    linarith only [htri, hstep.2, hmul, hp₀DistO0]

end TwoChartHitGeometry

/-! ## Section 3: Non-Circular Pre-State Stage-0/1/2 Radius Ladder & Collar Cap -/

section PreStateRadiusLadder

/-- Stage-0 packet-centered support coefficient `R_supp0 ≥ 1` (independent of `R_harm`). -/
def twoBandSuppCoeff0 (n : ℕ) (A_cmp : ℝ) : ℝ :=
  max 1 (2 * Real.sqrt (n : ℝ) + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1))

/-- Stage-1 packet-centered support coefficient `R_supp1 ≥ 1` (consumes `8 * R_supp0`). -/
def twoBandSuppCoeff1 (n : ℕ) (A_cmp : ℝ) : ℝ :=
  max 1 (8 * twoBandSuppCoeff0 n A_cmp + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1))

/-- Stage-2 packet-centered support coefficient `R_supp2 ≥ 1` (consumes `8 * R_supp1`). -/
def twoBandSuppCoeff2 (n : ℕ) (A_cmp : ℝ) : ℝ :=
  max 1 (8 * twoBandSuppCoeff1 n A_cmp + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1))

/-- Single unified pre-state enlarged harmonic cell radius `R_harm : ℝ≥0` covering Stages 0, 1, and 2! -/
def twoBandHarmCoeff (n : ℕ) (A_cmp : ℝ) : ℝ≥0 :=
  ((Real.sqrt (n : ℝ) + 1) +
    A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp)).toNNReal + 1

theorem twoBandSuppCoeff_ge_one (n : ℕ) (A_cmp : ℝ) :
    1 ≤ twoBandSuppCoeff0 n A_cmp ∧
    1 ≤ twoBandSuppCoeff1 n A_cmp ∧
    1 ≤ twoBandSuppCoeff2 n A_cmp :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

theorem twoBandSuppCoeff_mono (n : ℕ) {A_cmp : ℝ} (hA : 1 ≤ A_cmp) :
    2 * Real.sqrt (n : ℝ) ≤ twoBandSuppCoeff0 n A_cmp ∧
    twoBandSuppCoeff0 n A_cmp ≤ 8 * twoBandSuppCoeff0 n A_cmp ∧
    8 * twoBandSuppCoeff0 n A_cmp ≤ twoBandSuppCoeff1 n A_cmp ∧
    twoBandSuppCoeff1 n A_cmp ≤ 8 * twoBandSuppCoeff1 n A_cmp ∧
    8 * twoBandSuppCoeff1 n A_cmp ≤ twoBandSuppCoeff2 n A_cmp := by
  have h01 := (twoBandSuppCoeff_ge_one n A_cmp).1
  have h11 := (twoBandSuppCoeff_ge_one n A_cmp).2.1
  have hA0 : 0 ≤ A_cmp := zero_le_one.trans hA
  have hterm : 0 ≤ 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) := by positivity
  refine ⟨?_, by linarith, ?_, by linarith, ?_⟩
  · exact (le_add_of_nonneg_right hterm).trans (le_max_right _ _)
  · exact (le_add_of_nonneg_right hterm).trans (le_max_right _ _)
  · exact (le_add_of_nonneg_right hterm).trans (le_max_right _ _)

/-- Verifies all three stage radius inequalities (`R_in + 2 * A_cmp * (√n + 1) ≤ R_supp` and
`(√n + 1) + A_cmp * (R_in + 8 * R_supp) ≤ twoBandHarmCoeff`) simultaneously! -/
theorem twoBandRadiusLadder_spec (n : ℕ) {A_cmp : ℝ} (hA : 1 ≤ A_cmp) :
    let R0 := twoBandSuppCoeff0 n A_cmp
    let R1 := twoBandSuppCoeff1 n A_cmp
    let R2 := twoBandSuppCoeff2 n A_cmp
    let Rh : ℝ := (twoBandHarmCoeff n A_cmp : ℝ)
    -- Stage 0 (`R_in = 2 * √n`, `R_supp = R0`)
    (2 * Real.sqrt (n : ℝ) + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R0 ∧
      (Real.sqrt (n : ℝ) + 1) + A_cmp * (2 * Real.sqrt (n : ℝ) + 8 * R0) ≤ Rh) ∧
    -- Stage 1 (`R_in = 8 * R0`, `R_supp = R1`)
    (8 * R0 + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R1 ∧
      (Real.sqrt (n : ℝ) + 1) + A_cmp * (8 * R0 + 8 * R1) ≤ Rh) ∧
    -- Stage 2 (`R_in = 8 * R1`, `R_supp = R2`)
    (8 * R1 + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R2 ∧
      (Real.sqrt (n : ℝ) + 1) + A_cmp * (8 * R1 + 8 * R2) ≤ Rh) := by
  intro R0 R1 R2 Rh
  have hA0 : 0 ≤ A_cmp := zero_le_one.trans hA
  have hm := twoBandSuppCoeff_mono n hA
  have hRh : (Real.sqrt (n : ℝ) + 1) + A_cmp * (8 * R1 + 8 * R2) ≤ Rh := by
    dsimp only [Rh, twoBandHarmCoeff]
    push_cast
    have h1 := Real.le_coe_toNNReal ((Real.sqrt (n : ℝ) + 1) + A_cmp * (8 * R1 + 8 * R2))
    linarith only [h1]
  have hR0leR1 : R0 ≤ R1 := hm.2.1.trans hm.2.2.1
  have hR1leR2 : R1 ≤ R2 := hm.2.2.2.1.trans hm.2.2.2.2
  have h2sq : 2 * Real.sqrt (n : ℝ) ≤ 8 * R1 := hm.1.trans (hR0leR1.trans hm.2.2.2.1)
  refine ⟨⟨le_max_right _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩, ⟨le_max_right _ _, hRh⟩⟩
  · have hmul : A_cmp * (2 * Real.sqrt (n : ℝ) + 8 * R0) ≤ A_cmp * (8 * R1 + 8 * R2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2sq, hR0leR1, hR1leR2]) hA0
    linarith only [hmul, hRh]
  · have hmul : A_cmp * (8 * R0 + 8 * R1) ≤ A_cmp * (8 * R1 + 8 * R2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR0leR1, hR1leR2]) hA0
    linarith only [hmul, hRh]

/-- **Unified Pre-State Collar & Room-Half-Width Cap (`exists_keySupport_collar_cap`)**:
Gives ONE pure pre-state positive cap `cap ≤ 1` such that for every `0 < h ≤ cap`, `0 < s ≤ 1`,
`coarse = √(h ^ blockExponent stage)`, and `w = 33 / 128 * h ^ (e/2 - e/640)`:
1. `s * (2 * materialGridRadius n coarse) ≤ δ_cmp`,
2. `s * ((8 * R1 + 8 * R2) * coarse * h ^ (-par.β)) ≤ δ_cmp` (covering ALL 3 stages' `R_in + R_out`),
3. `8 * R2 * coarse * h ^ (-par.β) ≤ w / 2` (putting ALL 3 stages' `closedBall c (8 * R_supp * ...)`
   and `tsupport (G.ownerMask cell o)` strictly inside `closedBall c (w / 2)`!). -/
theorem exists_keySupport_collar_cap (n stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    {δ_cmp A_cmp : ℝ} (hδ : 0 < δ_cmp) (hA : 1 ≤ A_cmp) :
    let R1 := twoBandSuppCoeff1 n A_cmp
    let R2 := twoBandSuppCoeff2 n A_cmp
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧
      ∀ (h s : ℝ) (hh : 0 < h), h ≤ (cap : ℝ) → 0 < s → s ≤ 1 →
        let e := blockExponent stage
        let coarse : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
        let w : ℝ := 33 * h ^ (e / 2 - e / 640) / 128
        s * (2 * materialGridRadius n coarse) ≤ δ_cmp ∧
        s * ((8 * R1 + 8 * R2) * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
        8 * R2 * (coarse : ℝ) * h ^ (-par.β) ≤ w / 2 := by
  intro R1 R2
  let e := blockExponent stage
  have hePos : 0 < e := blockExponent_pos stage
  have hβSmall : par.β ≤ e / 1280 := by
    have h1 : 2 * par.β ≤ e / 4096 := par.fine_width
    linarith only [h1, hePos]
  -- Exponent `γ := e / 1280 > 0` works for ALL 3 bounds!
  -- Because `e / 2 - β ≥ e / 2 - e / 1280 ≥ e / 1280` AND `(e / 2 - β) - (e / 2 - e / 640) = e / 640 - β ≥ e / 1280`!
  let γ : ℝ := e / 1280
  have hγPos : 0 < γ := by dsimp only [γ]; positivity
  have hR1Pos : 0 < R1 := zero_lt_one.trans_le (twoBandSuppCoeff_ge_one n A_cmp).2.1
  have hR2Pos : 0 < R2 := zero_lt_one.trans_le (twoBandSuppCoeff_ge_one n A_cmp).2.2
  let M : ℝ := max 1 (max ((2 * (Real.sqrt (n : ℝ) + 1)) / δ_cmp)
    (max ((8 * R1 + 8 * R2) / δ_cmp) ((256 * (8 * R2)) / 33)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let cVal : ℝ := M⁻¹ ^ (γ⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hMpos) _
  have hc1 : cVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hMpos.le) (inv_le_one_of_one_le₀ hM1) (inv_nonneg.mpr hγPos.le)
  refine ⟨⟨cVal, hcPos⟩, hc1, fun h s hh hle hs hs1 => ?_⟩
  intro e' coarse w
  have hh1 : h ≤ 1 := hle.trans hc1
  have hMpow : M * h ^ γ ≤ 1 := by
    have hp : h ^ γ ≤ M⁻¹ := by
      calc
        h ^ γ ≤ cVal ^ γ := Real.rpow_le_rpow hh.le hle hγPos.le
        _ = (M⁻¹) ^ (γ⁻¹ * γ) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hMpos.le)]
        _ = M⁻¹ := by rw [inv_mul_cancel₀ hγPos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hp hMpos.le).trans_eq (mul_inv_cancel₀ hMpos.ne')
  have hcoarseEq : (coarse : ℝ) = h ^ (e / 2) := by
    dsimp only [coarse, e']
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hprodEq : (coarse : ℝ) * h ^ (-par.β) = h ^ (e / 2 - par.β) := by
    rw [hcoarseEq, ← Real.rpow_add hh, sub_eq_add_neg]
  have hpow1 : h ^ (e / 2) ≤ h ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by dsimp only [γ]; linarith only [hePos])
  have hpow2 : h ^ (e / 2 - par.β) ≤ h ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by dsimp only [γ]; linarith only [hβSmall, hePos])
  have hpow3 : h ^ (e / 640 - par.β) ≤ h ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by dsimp only [γ]; linarith only [hβSmall])
  have hMcell : (2 * (Real.sqrt (n : ℝ) + 1)) / δ_cmp ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMout : (8 * R1 + 8 * R2) / δ_cmp ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMw : (256 * (8 * R2)) / 33 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * materialGridRadius n coarse ≤ δ_cmp := by
      unfold materialGridRadius
      rw [hcoarseEq]
      have h2 : (2 * (Real.sqrt (n : ℝ) + 1) / δ_cmp) * h ^ γ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hMcell (Real.rpow_nonneg hh.le _)).trans hMpow
      rw [div_mul_eq_mul_div, div_le_one hδ] at h2
      have h3 : 2 * (Real.sqrt (n : ℝ) + 1) * h ^ (e / 2) ≤ 2 * (Real.sqrt (n : ℝ) + 1) * h ^ γ :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
      linarith only [h2, h3]
    have hradNN : 0 ≤ 2 * materialGridRadius n coarse := by
      unfold materialGridRadius; positivity
    exact (mul_le_of_le_one_left hradNN hs1).trans h1
  · have h1 : (8 * R1 + 8 * R2) * (coarse : ℝ) * h ^ (-par.β) ≤ δ_cmp := by
      rw [mul_assoc, hprodEq]
      have h2 : ((8 * R1 + 8 * R2) / δ_cmp) * h ^ γ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hMout (Real.rpow_nonneg hh.le _)).trans hMpow
      rw [div_mul_eq_mul_div, div_le_one hδ] at h2
      exact (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans h2
    have hradNN : 0 ≤ 2 * materialGridRadius n coarse := by
      unfold materialGridRadius; positivity
    exact (mul_le_of_le_one_left hradNN hs1).trans h1
  · rw [mul_assoc, hprodEq]
    have hsplit : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have h2 : ((256 * (8 * R2)) / 33) * h ^ γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hMw (Real.rpow_nonneg hh.le _)).trans hMpow
    have h3 : 8 * R2 * h ^ (e / 640 - par.β) ≤ 33 / 256 := by
      have h4 : (256 * (8 * R2) / 33) * h ^ (e / 640 - par.β) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hpow3 (by positivity)).trans h2
      linarith only [h4]
    rw [hsplit, ← mul_assoc]
    have hwEq : w / 2 = (33 / 256 : ℝ) * h ^ (e / 2 - e / 640) := by
      dsimp only [w, e']; ring
    rw [hwEq]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hh.le _)

end PreStateRadiusLadder

#print axioms keyCenteredSupport_mono
#print axioms keyCenteredSupport_of_primaryCover
#print axioms keyCenteredSupport_scale
#print axioms keyCenteredSupport_append
#print axioms keyCenteredSupport_of_single_and_multi
#print axioms exists_hit_point_of_mem_occupiedLetters
#print axioms cell_hit_support_and_grid_ball
#print axioms twoBandRadiusLadder_spec
#print axioms exists_keySupport_collar_cap

end CriticalEmbedding.Feedback.Neon2KeySupportGeometry
