import CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
import CriticalEmbedding.Feedback.NormalPriceRows

/-!
# Enlarged-Room Palette Assembly & Normal-Row Monotonicity (`Neon2TwoBandPaletteAssembly`)

Ultra-lightweight integration glue (ZERO heavy `Coefficients/` imports) bridging:
1. **`purchasedNormalRowBounds_mono`**:
   Monotonicity of `NormalPriceRows.PurchasedNormalRowBounds` in `(J' ≤ J, room' ⊆ room, t' ≤ t,
   rowCost ≤ rowCost', inverseCost ≤ inverseCost')`, allowing `Neon2TwoBandRootEntrance`'s
   `(J₂ stage, t)` normal row bounds to feed any lower-order or smaller-radius consumer cleanly.
2. **Universal Ball-to-Cluster-Neighbors Pullback (`occupiedLetters_ball_subset_cluster_neighbors`,
   `fourierCellPrimaryPalette_ball_subset_cluster_neighbors`)**:
   Maps ANY `W.occupiedLetters B` (where `B` lies in a chart ball of radius `R_ball` around `x`)
   or 1-hop `fourierCellPrimaryPalette` directly into the exact `Finset.univ.filter` cluster
   neighborhood bounded by `twoBand_enlarged_cluster_grid_count` around the `c₀`-independent
   chart anchor `chartAnchorOrigin site x`.
3. **Exact Stage-0 / Stage-1 / Stage-2 Enlarged-Room Palette & Cell-Center Ball Pullbacks**:
   - `enlarged_stage0_palette_subset_neighbors` (`G₀`),
   - `enlarged_stage1_palette_subset_neighbors` (`G₁`, 1-hop `win₀`),
   - `enlarged_stage2_palette_subset_neighbors` (`G₂`, 2-hop `win₀` for Band-0 `U` + 1-hop
     `nativeGridPaletteWindow` for Band-0 `U` & Band-1 `P` from `R`),
   - `enlarged_stage1_letter_center_ball` and `enlarged_stage2_letter_center_ball`:
     Exact chart-center ball witnesses around `nativeGridCenter` feeding W2's enlarged-radius
     `MaterialGridCarrierSource` directly!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal Manifold

namespace CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-! ## Section 1: Monotonicity of `WeightedJetBound`, `FullMetricRowJetPrice`, and `PurchasedNormalRowBounds` -/

section NormalRowMonotonicity

theorem weightedJetBound_mono {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k k' : ℕ} {r r' : {s : ℝ // 0 < s}} {U U' : Set X} {f : X → V} {B B' : ℝ}
    (h : WeightedJetBound k r U f B)
    (hk : k' ≤ k) (hr : (r' : ℝ) ≤ (r : ℝ)) (hU : U' ⊆ U) (hB : B ≤ B') :
    WeightedJetBound k' r' U' f B' := by
  refine ⟨h.1.trans hB, fun j hj x hx => ?_⟩
  have hpow : (r' : ℝ) ^ j ≤ (r : ℝ) ^ j := pow_le_pow_left₀ r'.property.le hr j
  calc
    (r' : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖
        ≤ (r : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ B := h.2 j (hj.trans hk) x (hU hx)
    _ ≤ B' := hB

theorem fullMetricRowJetPrice_mono {S₁ N₁ : Type*}
    [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁]
    {metric : S₁ ≃L[ℝ] StrongDual ℝ S₁} {J J' : ℕ} {price price' : ℝ} {F : S₁ →L[ℝ] N₁}
    (h : FullMetricRowJetPrice metric J price F)
    (hJ : J' ≤ J) (hp : price ≤ price') :
    FullMetricRowJetPrice metric J' price' F :=
  ⟨h.1, h.2.1, h.2.2.1.trans hp, fun k hk => (h.2.2.2 k (hk.trans hJ)).trans hp⟩

theorem purchasedNormalRowBounds_mono {n qFrame : ℕ} {M : Type*} {Vg : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ} {met : Vg ≃L[ℝ] StrongDual ℝ Vg}
    {J J' : ℕ} {room room' : Set (E n)} {t t' rowCost rowCost' inverseCost inverseCost' : ℝ}
    (h : PurchasedNormalRowBounds N met J room t rowCost inverseCost)
    (hJ : J' ≤ J) (hroom : room' ⊆ room) (ht : t' ≤ t)
    (hrow : rowCost ≤ rowCost') (hinv : inverseCost ≤ inverseCost') :
    PurchasedNormalRowBounds N met J' room' t' rowCost' inverseCost' := by
  refine ⟨fun z hz => fullMetricRowJetPrice_mono (h.1 z (hroom hz)) (Nat.add_le_add_right hJ 513) hinv, ?_⟩
  intro v hv Z hZ
  have hv' : (v : ℝ) ≤ 2 * t := hv.trans (by linarith only [ht])
  obtain ⟨h1, h2, h3⟩ := h.2 v hv' Z (hZ.trans hroom)
  exact ⟨weightedJetBound_mono h1 hJ le_rfl Subset.rfl hrow,
    weightedJetBound_mono h2 hJ le_rfl Subset.rfl hrow,
    weightedJetBound_mono h3 hJ le_rfl Subset.rfl le_rfl⟩

end NormalRowMonotonicity

/-! ## Section 2: Universal Ball-to-Cluster-Neighbors Pullback -/

section BallToClusterNeighbors

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Chart anchor map `chartAnchorOrigin site x : «ι» → E n`, independent of cell index `(o, m)` and `box`. -/
def chartAnchorOrigin (site : MixedPhysicalSite κ «ι» n M) (x : M) : «ι» → E n :=
  fun i => if x ∈ (site.chart i).source then site.chart i x else 0

/-- Every letter in `W.occupiedLetters B` comes from a primary mode `a` whose body hits `B`. -/
theorem occupiedLetters_mem_primary_body
    {site : MixedPhysicalSite κ «ι» n M} {φ : κ → M → ℝ} {tune : κ → ℝ}
    {W : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    {B : Set M} {l : κ} (hl : l ∈ W.occupiedLetters B) :
    ∃ (a : Fin W.weight.count) (y : M) (z : E n),
      l = cover.primary a ∧ y ∈ B ∧ z ∈ cover.body a ∧ (site.chart (cover.source a)).symm z = y := by
  classical
  obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_, y, hyB, hact⟩ := Finset.mem_filter.mp ha
  have hlEq : l = cover.primary a := by
    rcases cover.label a with hpos | hneg
    · rw [hpos] at hmem
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
    · rw [hneg] at hmem
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
  have hyBody : y ∈ (site.chart (cover.source a)).symm '' cover.body a := by
    rcases hact with hre | him
    · exact cover.realBody a hre
    · exact cover.imagBody a him
  obtain ⟨z, hz, hyEq⟩ := hyBody
  exact ⟨a, y, z, hlEq, hyB, hz, hyEq⟩

/-- Every letter in `fourierCellPrimaryPalette` comes from a primary mode `a` whose body hits `(chart o).symm '' O`. -/
theorem fourierCellPrimaryPalette_mem_primary_body
    {site : MixedPhysicalSite κ «ι» n M} {φ : κ → M → ℝ} {tune : κ → ℝ}
    {W : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    {o : «ι»} {O : Set (E n)} {l : κ}
    (hl : l ∈ fourierCellPrimaryPalette (site.withMaterialPhases φ tune) W cover o O) :
    ∃ (a : Fin W.weight.count) (zO z : E n),
      l = cover.primary a ∧ zO ∈ O ∧ z ∈ cover.body a ∧
        (site.chart (cover.source a)).symm z = (site.chart o).symm zO := by
  classical
  unfold fourierCellPrimaryPalette at hl
  obtain ⟨a, ha, hprim⟩ := Finset.mem_image.mp hl
  obtain ⟨_, zO, hzO, hy⟩ := Finset.mem_filter.mp ha
  obtain ⟨z, hz, hyEq⟩ := hy
  exact ⟨a, zO, z, hprim.symm, hzO, hz, hyEq⟩

/-- **Core Geometric Pullback Lemma**:
If primary mode `a` has body inside `closedBall (center a) reach` in chart `cover.source a` and
hits a point `y` within chart distance `R_ball ≤ δ_cmp` of `x` in chart `o₀`, then `center a` lies
within `reach + A_cmp * R_ball` of the `o₀`-independent anchor `chartAnchorOrigin site x (cover.source a)`. -/
theorem primary_body_hit_to_cluster_neighbor
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    {W : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    (center : Fin W.weight.count → E n) {reach : ℝ}
    (hbodyTarget : ∀ a, cover.body a ⊆ (site.chart (cover.source a)).target)
    (hbodyWin : ∀ a, (site.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (hbodyBall : ∀ a, ∀ z ∈ cover.body a, dist z (center a) ≤ reach)
    {o₀ : «ι»} {x y : M} {R_ball : ℝ} (hRδ : R_ball ≤ δ_cmp)
    (hxWin : x ∈ site.window o₀) (hxSrc : x ∈ (site.chart o₀).source)
    (hySrc : y ∈ (site.chart o₀).source)
    (hdist : dist (site.chart o₀ y) (site.chart o₀ x) ≤ R_ball)
    {a : Fin W.weight.count} {z : E n}
    (hz : z ∈ cover.body a) (hyEq : (site.chart (cover.source a)).symm z = y) :
    dist (center a) (chartAnchorOrigin site x (cover.source a)) ≤ reach + A_cmp * R_ball := by
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hyWinA : y ∈ site.window (cover.source a) := hbodyWin a ⟨z, hz, hyEq⟩
  have hdistSymm : dist (site.chart o₀ x) (site.chart o₀ y) ≤ R_ball := by
    rw [dist_comm]; exact hdist
  have hstep : (site.scale : ℝ) * dist (site.chart o₀ x) (site.chart o₀ y) ≤ δ_cmp :=
    (mul_le_of_le_one_left dist_nonneg site.smallScale).trans (hdistSymm.trans hRδ)
  obtain ⟨hxSrcA, hmove⟩ := hcmp site.center site.scale o₀ (cover.source a)
    y x x hyWinA hxWin hxSrc hySrc hstep hstep
  have hyChartA : site.chart (cover.source a) y = z := by
    rw [← hyEq]
    exact (site.chart (cover.source a)).right_inv (hbodyTarget a hz)
  have hdz : dist (center a) (site.chart (cover.source a) y) ≤ reach := by
    rw [hyChartA, dist_comm]
    exact hbodyBall a z hz
  have hdyx : dist (site.chart (cover.source a) y) (site.chart (cover.source a) x) ≤ A_cmp * R_ball := by
    rw [dist_comm]
    exact hmove.trans (mul_le_mul_of_nonneg_left hdistSymm hAnn)
  have hanch : chartAnchorOrigin site x (cover.source a) = site.chart (cover.source a) x := by
    unfold chartAnchorOrigin
    exact if_pos hxSrcA
  rw [hanch]
  calc
    dist (center a) (site.chart (cover.source a) x)
        ≤ dist (center a) (site.chart (cover.source a) y) +
          dist (site.chart (cover.source a) y) (site.chart (cover.source a) x) := dist_triangle _ _ _
    _ ≤ reach + A_cmp * R_ball := add_le_add hdz hdyx

/-- **Universal Ball-to-Cluster-Neighbors Pullback for `occupiedLetters`**:
Every letter in `W.occupiedLetters B` (where `B` lies in the `R_ball`-ball around `x` in chart `o₀`)
lands in the `o₀`-independent cluster neighborhood around `chartAnchorOrigin site x`. -/
theorem occupiedLetters_ball_subset_cluster_neighbors
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    {W : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    (center : Fin W.weight.count → E n) {reach : ℝ}
    (hbodyTarget : ∀ a, cover.body a ⊆ (site.chart (cover.source a)).target)
    (hbodyWin : ∀ a, (site.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (hbodyBall : ∀ a, ∀ z ∈ cover.body a, dist z (center a) ≤ reach)
    {o₀ : «ι»} {x : M} {B : Set M} {R_ball : ℝ} (hRδ : R_ball ≤ δ_cmp)
    (hxWin : x ∈ site.window o₀) (hxSrc : x ∈ (site.chart o₀).source)
    (hBall : ∀ y ∈ B, y ∈ (site.chart o₀).source ∧ dist (site.chart o₀ y) (site.chart o₀ x) ≤ R_ball) :
    W.occupiedLetters B ⊆
      (Finset.univ.filter (fun a : Fin W.weight.count =>
        dist (center a) (chartAnchorOrigin site x (cover.source a)) ≤ reach + A_cmp * R_ball)).image
        cover.primary := by
  classical
  intro l hl
  obtain ⟨a, y, z, rfl, hyB, hz, hyEq⟩ := occupiedLetters_mem_primary_body cover hl
  obtain ⟨hySrc, hdist⟩ := hBall y hyB
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, rfl⟩
  exact primary_body_hit_to_cluster_neighbor site hA hcmp cover center hbodyTarget hbodyWin hbodyBall
    hRδ hxWin hxSrc hySrc hdist hz hyEq

/-- **1-Hop `fourierCellPrimaryPalette` Pullback to Cluster Neighbors**:
If cell `(o₁, m₁)` meets cell `(o₀, m₀)` at `w` and `x ∈ room (o₀, m₀)`, every letter in
`fourierCellPrimaryPalette live W cover o₁ (nativeGridPaletteWindow live gridOrigin coarse o₁ m₁)`
lands in the `(o₀, m₀)`-independent cluster neighborhood of radius
`reach + A_cmp * ((2 * A_cmp + 2) * √n * coarse)`. -/
theorem fourierCellPrimaryPalette_oneHop_subset_cluster_neighbors
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : «ι», tsupport (site.atlas.part o) ⊆ site.window o)
    (gridOrigin : «ι» → E n) (coarse : {a : ℝ // 0 < a})
    (hδ1 : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp)
    {W : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    (center : Fin W.weight.count → E n) {reach : ℝ}
    (hbodyTarget : ∀ a, cover.body a ⊆ (site.chart (cover.source a)).target)
    (hbodyWin : ∀ a, (site.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (hbodyBall : ∀ a, ∀ z ∈ cover.body a, dist z (center a) ≤ reach)
    {o₀ o₁ : «ι»} {m₀ m₁ : Fin n → ℤ} {x w : M}
    (hx : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o₀ m₀))
    (hw₀ : w ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o₀ m₀))
    (hw₁ : w ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o₁ m₁)) :
    fourierCellPrimaryPalette (site.withMaterialPhases φ tune) W cover o₁
        (nativeGridPaletteWindow (site.withMaterialPhases φ tune) gridOrigin coarse o₁ m₁) ⊆
      (Finset.univ.filter (fun a : Fin W.weight.count =>
        dist (center a) (chartAnchorOrigin site x (cover.source a)) ≤
          reach + A_cmp * ((2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ)))).image
        cover.primary := by
  classical
  have h2Rnn : 0 ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) coarse.property.le
  have hδ0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp := by
    have hle : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) := by
      nlinarith only [hA, h2Rnn]
    exact hle.trans hδ1
  have hxWin : x ∈ site.window o₀ :=
    hcarry o₀ (physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse o₀ m₀ hx)
  have hxSrc : x ∈ (site.chart o₀).source :=
    (physicalGridMask_window site.atlas site.center site.scale gridOrigin coarse o₀ m₀ hx).1
  intro l hl
  obtain ⟨a, zO, z, rfl, hzO, hz, hyEq⟩ := fourierCellPrimaryPalette_mem_primary_body cover hl
  have hball := oneHop_paletteWindow_ball site hA hcmp hcarry gridOrigin coarse hδ0 o₀ o₁ m₀ m₁ hx hw₀ hw₁ hzO
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, rfl⟩
  exact primary_body_hit_to_cluster_neighbor site hA hcmp cover center hbodyTarget hbodyWin hbodyBall
    hδ1 hxWin hxSrc hball.1 hball.2 hz hyEq

end BallToClusterNeighbors

/-! ## Section 3: Enlarged Stage-0 / Stage-1 / Stage-2 Palette & Carrier-Ball Witnesses -/

section EnlargedStagePalettes

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- **Stage-0 (`G₀`) Palette Pullback**:
For any `x ∈ room c₀`, `U.occupiedLetters (room c₀)` lies inside the `c₀`-independent Band-0
cluster neighborhood of radius `reach₀ + A_cmp * (2 * √n * coarse)`. -/
theorem enlarged_stage0_palette_subset_neighbors
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : «ι», tsupport (site.atlas.part o) ⊆ site.window o)
    (gridOrigin : «ι» → E n) (coarse : {a : ℝ // 0 < a})
    (hδ0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp)
    {U : MixedPhysicalWeight κ n M} (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (centerU : Fin U.weight.count → E n) {reach₀ : ℝ}
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a, dist z (centerU a) ≤ reach₀)
    {o₀ : «ι»} {m₀ : Fin n → ℤ} {x : M}
    (hx : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o₀ m₀)) :
    U.occupiedLetters (tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o₀ m₀)) ⊆
      (Finset.univ.filter (fun a : Fin U.weight.count =>
        dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤
          reach₀ + A_cmp * (2 * Real.sqrt (n : ℝ) * (coarse : ℝ)))).image
        coverU.primary := by
  have hxWin : x ∈ site.window o₀ :=
    hcarry o₀ (physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse o₀ m₀ hx)
  have hxG := physicalGridMask_window site.atlas site.center site.scale gridOrigin coarse o₀ m₀ hx
  have hxDist := nativeGridWindow_dist_center_le (site.chart o₀) (site.chart o₀).source (gridOrigin o₀) coarse m₀ hxG
  refine occupiedLetters_ball_subset_cluster_neighbors site hA hcmp coverU centerU
    hbodyTargetU hbodyWinU hbodyBallU hδ0 hxWin hxG.1 ?_
  intro y hy
  have hyG := physicalGridMask_window site.atlas site.center site.scale gridOrigin coarse o₀ m₀ hy
  have hyDist := nativeGridWindow_dist_center_le (site.chart o₀) (site.chart o₀).source (gridOrigin o₀) coarse m₀ hyG
  refine ⟨hyG.1, ?_⟩
  calc
    dist (site.chart o₀ y) (site.chart o₀ x)
        ≤ dist (site.chart o₀ y) (nativeGridCenter (gridOrigin o₀) coarse m₀) +
          dist (nativeGridCenter (gridOrigin o₀) coarse m₀) (site.chart o₀ x) := dist_triangle _ _ _
    _ = dist (site.chart o₀ y) (nativeGridCenter (gridOrigin o₀) coarse m₀) +
        dist (site.chart o₀ x) (nativeGridCenter (gridOrigin o₀) coarse m₀) := by rw [dist_comm _ (site.chart o₀ x)]
    _ ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) + Real.sqrt (n : ℝ) * (coarse : ℝ) := add_le_add hyDist hxDist
    _ = 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) := by ring

/-- **Stage-1 (`G₁`) Enlarged 1-Hop Palette Pullback**:
For any `Y` carried by enlarged `win₀` (radius `R_harm * coarse * h^(-β)`) with `G₀.palette`,
every letter in `U.occupiedLetters (room c₀) ∪ Y.occupiedLetters (room c₀)` lies inside the
`c₀`-independent Band-0 cluster neighborhood of radius
`reach₀ + A_cmp * ((2 * A_cmp + 2) * R_harm * coarse * h^(-β))`. -/
theorem enlarged_stage1_palette_subset_neighbors
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : «ι», tsupport (site.atlas.part o) ⊆ site.window o)
    (gridOrigin : «ι» → E n) (coarse : {a : ℝ // 0 < a})
    (orig : Cut → «ι») (cellIdx : Cut → Fin n → ℤ)
    (R_harm β : ℝ) (hR : Real.sqrt (n : ℝ) ≤ R_harm) (hβ : 0 ≤ β)
    (hδ1 : (2 * A_cmp + 2) * (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    {U Y : MixedPhysicalWeight κ n M} (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (centerU : Fin U.weight.count → E n) {reach₀ : ℝ}
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a, dist z (centerU a) ≤ reach₀)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (c₀ : Cut) {x : M}
    (hx : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀))) :
    let room : Cut → Set M := fun c =>
      tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    let R_eff := R_harm * (coarse : ℝ) * site.amplitude ^ (-β)
    U.occupiedLetters (room c₀) ∪ Y.occupiedLetters (room c₀) ⊆
      (Finset.univ.filter (fun a : Fin U.weight.count =>
        dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤
          reach₀ + A_cmp * ((2 * A_cmp + 2) * R_eff))).image
        coverU.primary := by
  classical
  intro room R_eff
  let win₀ : Cut → Set M := fun c =>
    { y : M | y ∈ (site.chart (orig c)).source ∧
      site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff }
  have hRnn : 0 ≤ R_eff :=
    mul_nonneg (mul_nonneg ((Real.sqrt_nonneg _).trans hR) coarse.property.le)
      (Real.rpow_nonneg site.positive.le _)
  have h2Rδ : 2 * R_eff ≤ δ_cmp := by nlinarith only [hδ1, hA, hRnn]
  have hroomWin : ∀ c, room c ⊆ win₀ c := fun c =>
    physicalGridMask_subset_enlarged_win site gridOrigin coarse R_harm β hR hβ (orig c) (cellIdx c)
  have hroomAtlas : ∀ c, room c ⊆ site.window (orig c) := fun c y hy =>
    hcarry (orig c) (physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c) hy)
  have hwinSrc : ∀ c, win₀ c ⊆ (site.chart (orig c)).source := fun _ _ hy => hy.1
  have hwinDiam := enlarged_window_diam_le site orig (fun c => nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff
  have hsubRegion : U.occupiedLetters (room c₀) ∪ Y.occupiedLetters (room c₀) ⊆
      U.occupiedLetters (returnSourceRegion room win₀ (room c₀)) := by
    refine Finset.union_subset ?_ ?_
    · intro l hl
      obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨_, y, hy, hact⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, y, Or.inl hy, hact⟩, hmem⟩
    · refine carriedByRooms_occupiedLetters_subset hYcar (room c₀) _ ?_
      intro c₁ ⟨w, hw0, hw1⟩ l hl
      obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨_, y, hy1, hact⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_biUnion.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, y, Or.inr ⟨c₁, hy1, w, hw0, hw1⟩, hact⟩, hmem⟩
  have hxWin : x ∈ site.window (orig c₀) := hroomAtlas c₀ hx
  have hxSrc : x ∈ (site.chart (orig c₀)).source := hwinSrc c₀ (hroomWin c₀ hx)
  exact hsubRegion.trans (occupiedLetters_ball_subset_cluster_neighbors site hA hcmp coverU centerU
    hbodyTargetU hbodyWinU hbodyBallU hδ1 hxWin hxSrc (fun y hy =>
      oneHop_returnSourceRegion_ball site hA hcmp orig room win₀ hRnn
        hroomWin hroomAtlas hwinSrc hwinDiam h2Rδ c₀ hx hy))

/-- **Stage-2 (`G₂`) Enlarged 2-Hop Band-0 + 1-Hop Band-1 Palette Pullback**:
Pulls `occupiedFeedbackPalette U (Y + P) (Z + R) 2 (room c₀)` directly into `PU x ∪ PP x` where
`PU x` and `PP x` are the `c₀`-independent cluster neighborhoods around `chartAnchorOrigin site x`
with Band-0 radius `reach₀ + A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) * R_harm * coarse * h^(-β))`
and Band-1 radius `reach₁ + A_cmp * ((2 * A_cmp + 2) * √n * coarse)`! -/
theorem enlarged_stage2_palette_subset_neighbors
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : «ι», tsupport (site.atlas.part o) ⊆ site.window o)
    (gridOrigin : «ι» → E n) (coarse : {a : ℝ // 0 < a})
    (orig : Cut → «ι») (cellIdx : Cut → Fin n → ℤ)
    (R_harm β : ℝ) (hR : Real.sqrt (n : ℝ) ≤ R_harm) (hβ : 0 ≤ β)
    (hδ2 : (2 * A_cmp * (A_cmp + 1) + 2) * (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    {U Y P Z R : MixedPhysicalWeight κ n M}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ tune) P)
    (centerU : Fin U.weight.count → E n) {reach₀ : ℝ}
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a, dist z (centerU a) ≤ reach₀)
    (centerP : Fin P.weight.count → E n) {reach₁ : ℝ}
    (hbodyTargetP : ∀ b, coverP.body b ⊆ (site.chart (coverP.source b)).target)
    (hbodyWinP : ∀ b, (site.chart (coverP.source b)).symm '' coverP.body b ⊆ site.window (coverP.source b))
    (hbodyBallP : ∀ b, ∀ z ∈ coverP.body b, dist z (centerP b) ≤ reach₁)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (hZcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Z.carriedByRooms win₀ (fun c => U.occupiedLetters (room c) ∪ Y.occupiedLetters (room c)))
    (hRcar :
      let live := site.withMaterialPhases φ tune
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      R.carriedByRooms room (fun c =>
        fourierCellPrimaryPalette live U coverU (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette live P coverP (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c))))
    (c₀ : Cut) {x : M}
    (hx : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀))) :
    let room : Cut → Set M := fun c =>
      tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    let R_eff := R_harm * (coarse : ℝ) * site.amplitude ^ (-β)
    let PU := (Finset.univ.filter (fun a : Fin U.weight.count =>
      dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤
        reach₀ + A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) * R_eff))).image coverU.primary
    let PP := (Finset.univ.filter (fun b : Fin P.weight.count =>
      dist (centerP b) (chartAnchorOrigin site x (coverP.source b)) ≤
        reach₁ + A_cmp * ((2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ)))).image coverP.primary
    occupiedFeedbackPalette U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 (room c₀) ⊆ PU ∪ PP := by
  classical
  intro room R_eff PU PP
  let live := site.withMaterialPhases φ tune
  let win₀ : Cut → Set M := fun c =>
    { y : M | y ∈ (site.chart (orig c)).source ∧
      site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff }
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hpow : (1 : ℝ) ≤ site.amplitude ^ (-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr hβ)
  have hRbase : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_eff := by
    have h1 : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_harm * (coarse : ℝ) :=
      mul_le_mul_of_nonneg_right hR coarse.property.le
    calc
      Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (R_harm * (coarse : ℝ)) * 1 := by linarith only [h1]
      _ ≤ (R_harm * (coarse : ℝ)) * site.amplitude ^ (-β) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg ((Real.sqrt_nonneg _).trans hR) coarse.property.le)
  have hRnn : 0 ≤ R_eff := (mul_nonneg (Real.sqrt_nonneg _) coarse.property.le).trans hRbase
  have hsqnn : 0 ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) := mul_nonneg (Real.sqrt_nonneg _) coarse.property.le
  have h2hopCap : 2 * (A_cmp + 1) * R_eff ≤ δ_cmp := by
    have hcoeff : 2 * (A_cmp + 1) ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
    exact (mul_le_mul_of_nonneg_right hcoeff hRnn).trans hδ2
  have h1hopLe2hop : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤
      (2 * A_cmp * (A_cmp + 1) + 2) * R_eff := by
    have hcoeff : 2 * A_cmp + 2 ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
    calc
      (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ)
          = (2 * A_cmp + 2) * (Real.sqrt (n : ℝ) * (coarse : ℝ)) := by ring
      _ ≤ (2 * A_cmp * (A_cmp + 1) + 2) * R_eff :=
          mul_le_mul hcoeff hRbase hsqnn (by nlinarith only [hA])
  have hδ1 : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp := h1hopLe2hop.trans hδ2
  have hδ0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp := by nlinarith only [hδ1, hA, hsqnn]
  have hroomWin : ∀ c, room c ⊆ win₀ c := fun c =>
    physicalGridMask_subset_enlarged_win site gridOrigin coarse R_harm β hR hβ (orig c) (cellIdx c)
  have hroomAtlas : ∀ c, room c ⊆ site.window (orig c) := fun c y hy =>
    hcarry (orig c) (physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c) hy)
  have hwinSrc : ∀ c, win₀ c ⊆ (site.chart (orig c)).source := fun _ _ hy => hy.1
  have hwinDiam := enlarged_window_diam_le site orig (fun c => nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff
  have hxWin : x ∈ site.window (orig c₀) := hroomAtlas c₀ hx
  have hxSrc : x ∈ (site.chart (orig c₀)).source := hwinSrc c₀ (hroomWin c₀ hx)
  -- Pull back `occupiedFeedbackPalette` into 3 clean summands: 2-hop `U`, `P`, and `R`.
  have hpull := twoScale_stage2_palette_pullback U Y P Z R room win₀ hYcar hZcar (room c₀)
  refine hpull.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
  · -- 1. 2-hop `win₀` letters of `U` → `PU`
    exact (occupiedLetters_ball_subset_cluster_neighbors site hA hcmp coverU centerU
      hbodyTargetU hbodyWinU hbodyBallU hδ2 hxWin hxSrc (fun y hy =>
        twoHop_returnSourceRegion_ball site hA hcmp orig room win₀ hRnn
          hroomWin hroomAtlas hwinSrc hwinDiam h2hopCap c₀ hx hy)).trans Finset.subset_union_left
  · -- 2. Direct `room c₀` letters of `P` → `PP`
    have hP0 := enlarged_stage0_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse
      hδ0 coverP centerP hbodyTargetP hbodyWinP hbodyBallP hx
    refine hP0.trans (Finset.Subset.trans ?_ Finset.subset_union_right)
    intro l hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨_, hdb⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, rfl⟩
    have h2le : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) := by
      have h1 : (2 : ℝ) ≤ 2 * A_cmp + 2 := by linarith only [hA]
      calc
        2 * Real.sqrt (n : ℝ) * (coarse : ℝ) = 2 * (Real.sqrt (n : ℝ) * (coarse : ℝ)) := by ring
        _ ≤ (2 * A_cmp + 2) * (Real.sqrt (n : ℝ) * (coarse : ℝ)) := mul_le_mul_of_nonneg_right h1 hsqnn
        _ = (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) := by ring
    exact hdb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2le hAnn))
  · -- 3. `R.occupiedLetters (room c₀)` via 1-hop `pal₀ ∪ pal₁` → `PU ∪ PP`
    refine carriedByRooms_occupiedLetters_subset hRcar (room c₀) (PU ∪ PP) ?_
    intro c₁ ⟨w, hw0, hw1⟩
    refine Finset.union_subset ?_ ?_
    · have hU1 := fourierCellPrimaryPalette_oneHop_subset_cluster_neighbors site hA hcmp hcarry
        gridOrigin coarse hδ1 coverU centerU hbodyTargetU hbodyWinU hbodyBallU hx hw0 hw1
      refine hU1.trans (Finset.Subset.trans ?_ Finset.subset_union_left)
      intro l hl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨_, hda⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, rfl⟩
      nlinarith only [hda, hAnn, h1hopLe2hop]
    · exact (fourierCellPrimaryPalette_oneHop_subset_cluster_neighbors site hA hcmp hcarry
        gridOrigin coarse hδ1 coverP centerP hbodyTargetP hbodyWinP hbodyBallP hx hw0 hw1).trans
        Finset.subset_union_right

/-- **Stage-1 (`G₁`) Cell-Center Ball Witness (for W2's Enlarged Carrier Oracle)**:
Every letter `l ∈ U.occupiedLetters (room c₀) ∪ Y.occupiedLetters (room c₀)` (when `room c₀` is
nonempty) is a Band-0 letter `coverU.primary a` whose body hits a point `y ∈ (site.chart (orig c₀)).source`
within `((2 * A_cmp + 2) * R_harm + √n) * coarse * h^(-β)` of `nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)`. -/
theorem enlarged_stage1_letter_center_ball
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : «ι», tsupport (site.atlas.part o) ⊆ site.window o)
    (gridOrigin : «ι» → E n) (coarse : {a : ℝ // 0 < a})
    (orig : Cut → «ι») (cellIdx : Cut → Fin n → ℤ)
    (R_harm β : ℝ) (hR : Real.sqrt (n : ℝ) ≤ R_harm) (hβ : 0 ≤ β)
    (h2Rδ : 2 * (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    {U Y : MixedPhysicalWeight κ n M} (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (c₀ : Cut) {x : M}
    (hx : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀)))
    {l : κ}
    (hl : l ∈ U.occupiedLetters (tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀))) ∪
      Y.occupiedLetters (tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀)))) :
    ∃ (a : Fin U.weight.count) (y : M),
      l = coverU.primary a ∧
      y ∈ (site.chart (coverU.source a)).symm '' coverU.body a ∧
      y ∈ (site.chart (orig c₀)).source ∧
      dist (site.chart (orig c₀) y) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) ≤
        ((2 * A_cmp + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β) := by
  classical
  let room : Cut → Set M := fun c =>
    tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
  let R_eff := R_harm * (coarse : ℝ) * site.amplitude ^ (-β)
  let win₀ : Cut → Set M := fun c =>
    { y : M | y ∈ (site.chart (orig c)).source ∧
      site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff }
  have hRnn : 0 ≤ R_eff :=
    mul_nonneg (mul_nonneg ((Real.sqrt_nonneg _).trans hR) coarse.property.le)
      (Real.rpow_nonneg site.positive.le _)
  have hpow : (1 : ℝ) ≤ site.amplitude ^ (-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr hβ)
  have hroomWin : ∀ c, room c ⊆ win₀ c := fun c =>
    physicalGridMask_subset_enlarged_win site gridOrigin coarse R_harm β hR hβ (orig c) (cellIdx c)
  have hroomAtlas : ∀ c, room c ⊆ site.window (orig c) := fun c y hy =>
    hcarry (orig c) (physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c) hy)
  have hwinSrc : ∀ c, win₀ c ⊆ (site.chart (orig c)).source := fun _ _ hy => hy.1
  have hwinDiam := enlarged_window_diam_le site orig (fun c => nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff
  have hl1 : l ∈ U.occupiedLetters (returnSourceRegion room win₀ (room c₀)) := by
    rcases Finset.mem_union.mp hl with hU | hY
    · obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hU
      obtain ⟨_, y, hy, hact⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, y, Or.inl hy, hact⟩, hmem⟩
    · refine carriedByRooms_occupiedLetters_subset hYcar (room c₀) _ ?_ hY
      intro c₁ ⟨w, hw0, hw1⟩ l' hl'
      obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hl'
      obtain ⟨_, y, hy1, hact⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_biUnion.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, y, Or.inr ⟨c₁, hy1, w, hw0, hw1⟩, hact⟩, hmem⟩
  obtain ⟨a, y, z, rfl, hyReg, hz, hyEq⟩ := occupiedLetters_mem_primary_body coverU hl1
  obtain ⟨hySrc, hyDistX⟩ := oneHop_returnSourceRegion_ball site hA hcmp orig room win₀ hRnn
    hroomWin hroomAtlas hwinSrc hwinDiam h2Rδ c₀ hx hyReg
  have hxG := physicalGridMask_window site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀) hx
  have hxCtr := nativeGridWindow_dist_center_le (site.chart (orig c₀)) (site.chart (orig c₀)).source
    (gridOrigin (orig c₀)) coarse (cellIdx c₀) hxG
  have hsqPow : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β) := by
    calc
      Real.sqrt (n : ℝ) * (coarse : ℝ) = (Real.sqrt (n : ℝ) * (coarse : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt (n : ℝ) * (coarse : ℝ)) * site.amplitude ^ (-β) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.sqrt_nonneg _) coarse.property.le)
  refine ⟨a, y, rfl, ⟨z, hz, hyEq⟩, hySrc, ?_⟩
  calc
    dist (site.chart (orig c₀) y) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀))
        ≤ dist (site.chart (orig c₀) y) (site.chart (orig c₀) x) +
          dist (site.chart (orig c₀) x) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) :=
          dist_triangle _ _ _
    _ ≤ (2 * A_cmp + 2) * R_eff + Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β) :=
          add_le_add hyDistX (hxCtr.trans hsqPow)
    _ = ((2 * A_cmp + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β) := by
          dsimp only [R_eff]; ring

/-- **Stage-2 (`G₂`) Cell-Center Ball Witness (for W2's Enlarged Carrier Oracle)**:
Every letter `l ∈ occupiedFeedbackPalette U (Y + P) (Z + R) 2 (room c₀)` (when `room c₀` is nonempty)
is EITHER:
- a Band-0 letter `coverU.primary a` hitting `(site.chart (orig c₀)).source` within
  `((2 * A_cmp * (A_cmp + 1) + 2) * R_harm + √n) * coarse * h^(-β)` of `nativeGridCenter`, OR
- a Band-1 letter `coverP.primary b` hitting `(site.chart (orig c₀)).source` within
  `(2 * A_cmp + 3) * √n * coarse` of `nativeGridCenter`! -/
theorem enlarged_stage2_letter_center_ball
    (site : MixedPhysicalSite κ «ι» n M) {φ : κ → M → ℝ} {tune : κ → ℝ}
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : «ι», tsupport (site.atlas.part o) ⊆ site.window o)
    (gridOrigin : «ι» → E n) (coarse : {a : ℝ // 0 < a})
    (orig : Cut → «ι») (cellIdx : Cut → Fin n → ℤ)
    (R_harm β : ℝ) (hR : Real.sqrt (n : ℝ) ≤ R_harm) (hβ : 0 ≤ β)
    (h2hopδ : 2 * (A_cmp + 1) * (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    {U Y P Z R : MixedPhysicalWeight κ n M}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ tune) P)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (hZcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Z.carriedByRooms win₀ (fun c => U.occupiedLetters (room c) ∪ Y.occupiedLetters (room c)))
    (hRcar :
      let live := site.withMaterialPhases φ tune
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      R.carriedByRooms room (fun c =>
        fourierCellPrimaryPalette live U coverU (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette live P coverP (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c))))
    (c₀ : Cut) {x : M}
    (hx : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀)))
    {l : κ}
    (hl : l ∈ occupiedFeedbackPalette U (appendMixedWeight Y P) (appendMixedWeight Z R) 2
      (tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀)))) :
    (∃ (a : Fin U.weight.count) (y : M),
      l = coverU.primary a ∧
      y ∈ (site.chart (coverU.source a)).symm '' coverU.body a ∧
      y ∈ (site.chart (orig c₀)).source ∧
      dist (site.chart (orig c₀) y) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) ≤
        ((2 * A_cmp * (A_cmp + 1) + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β)) ∨
    (∃ (b : Fin P.weight.count) (y : M),
      l = coverP.primary b ∧
      y ∈ (site.chart (coverP.source b)).symm '' coverP.body b ∧
      y ∈ (site.chart (orig c₀)).source ∧
      dist (site.chart (orig c₀) y) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) ≤
        (2 * A_cmp + 3) * Real.sqrt (n : ℝ) * (coarse : ℝ)) := by
  classical
  let room : Cut → Set M := fun c =>
    tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
  let R_eff := R_harm * (coarse : ℝ) * site.amplitude ^ (-β)
  let win₀ : Cut → Set M := fun c =>
    { y : M | y ∈ (site.chart (orig c)).source ∧
      site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff }
  have hpow : (1 : ℝ) ≤ site.amplitude ^ (-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr hβ)
  have hsqnn : 0 ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) := mul_nonneg (Real.sqrt_nonneg _) coarse.property.le
  have hRbase : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_eff := by
    have h1 : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_harm * (coarse : ℝ) :=
      mul_le_mul_of_nonneg_right hR coarse.property.le
    calc
      Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (R_harm * (coarse : ℝ)) * 1 := by linarith only [h1]
      _ ≤ (R_harm * (coarse : ℝ)) * site.amplitude ^ (-β) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg ((Real.sqrt_nonneg _).trans hR) coarse.property.le)
  have hRnn : 0 ≤ R_eff := hsqnn.trans hRbase
  have hsqPow : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β) := by
    calc
      Real.sqrt (n : ℝ) * (coarse : ℝ) = (Real.sqrt (n : ℝ) * (coarse : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt (n : ℝ) * (coarse : ℝ)) * site.amplitude ^ (-β) := mul_le_mul_of_nonneg_left hpow hsqnn
  have hδ0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp := by
    have hle : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ 2 * (A_cmp + 1) * R_eff := by
      have h1 : (2 : ℝ) ≤ 2 * (A_cmp + 1) := by linarith only [hA]
      calc
        2 * Real.sqrt (n : ℝ) * (coarse : ℝ) = 2 * (Real.sqrt (n : ℝ) * (coarse : ℝ)) := by ring
        _ ≤ (2 * (A_cmp + 1)) * R_eff := mul_le_mul h1 hRbase hsqnn (by linarith only [hA])
    exact hle.trans h2hopδ
  have hroomWin : ∀ c, room c ⊆ win₀ c := fun c =>
    physicalGridMask_subset_enlarged_win site gridOrigin coarse R_harm β hR hβ (orig c) (cellIdx c)
  have hroomAtlas : ∀ c, room c ⊆ site.window (orig c) := fun c y hy =>
    hcarry (orig c) (physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c) hy)
  have hwinSrc : ∀ c, win₀ c ⊆ (site.chart (orig c)).source := fun _ _ hy => hy.1
  have hwinDiam := enlarged_window_diam_le site orig (fun c => nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c)) R_eff
  have hxG := physicalGridMask_window site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀) hx
  have hxCtr := nativeGridWindow_dist_center_le (site.chart (orig c₀)) (site.chart (orig c₀)).source
    (gridOrigin (orig c₀)) coarse (cellIdx c₀) hxG
  have hpull := twoScale_stage2_palette_pullback U Y P Z R room win₀ hYcar hZcar (room c₀) hl
  rcases Finset.mem_union.mp hpull with hUP | hRmem
  · rcases Finset.mem_union.mp hUP with hU2 | hP0
    · -- 1. 2-hop `win₀` letters of `U`
      obtain ⟨a, y, z, rfl, hyReg, hz, hyEq⟩ := occupiedLetters_mem_primary_body coverU hU2
      obtain ⟨hySrc, hyDistX⟩ := twoHop_returnSourceRegion_ball site hA hcmp orig room win₀ hRnn
        hroomWin hroomAtlas hwinSrc hwinDiam h2hopδ c₀ hx hyReg
      left
      refine ⟨a, y, rfl, ⟨z, hz, hyEq⟩, hySrc, ?_⟩
      calc
        dist (site.chart (orig c₀) y) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀))
            ≤ dist (site.chart (orig c₀) y) (site.chart (orig c₀) x) +
              dist (site.chart (orig c₀) x) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) :=
              dist_triangle _ _ _
        _ ≤ (2 * A_cmp * (A_cmp + 1) + 2) * R_eff + Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β) :=
              add_le_add hyDistX (hxCtr.trans hsqPow)
        _ = ((2 * A_cmp * (A_cmp + 1) + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β) := by
              dsimp only [R_eff]; ring
    · -- 2. Direct `room c₀` letters of `P`
      obtain ⟨b, y, z, rfl, hy0, hz, hyEq⟩ := occupiedLetters_mem_primary_body coverP hP0
      have hyG := physicalGridMask_window site.atlas site.center site.scale gridOrigin coarse (orig c₀) (cellIdx c₀) hy0
      have hyCtr := nativeGridWindow_dist_center_le (site.chart (orig c₀)) (site.chart (orig c₀)).source
        (gridOrigin (orig c₀)) coarse (cellIdx c₀) hyG
      right
      refine ⟨b, y, rfl, ⟨z, hz, hyEq⟩, hyG.1, ?_⟩
      nlinarith only [hyCtr, hA, hsqnn]
  · -- 3. 1-hop `pal₀ ∪ pal₁` letters of `R`
    obtain ⟨aR, haR, hmemR⟩ := Finset.mem_biUnion.mp hRmem
    obtain ⟨_, w, hw0, hactR⟩ := Finset.mem_filter.mp haR
    obtain ⟨c₁, hpal1, hwin1⟩ := hRcar aR
    have hw1 : w ∈ room c₁ := hwin1 hactR
    rcases Finset.mem_union.mp (hpal1 hmemR) with hU1 | hP1
    · obtain ⟨a, zO, z, rfl, hzO, hz, hyEq⟩ := fourierCellPrimaryPalette_mem_primary_body coverU hU1
      obtain ⟨hySrc, hyDistX⟩ := oneHop_paletteWindow_ball site hA hcmp hcarry gridOrigin coarse hδ0
        (orig c₀) (orig c₁) (cellIdx c₀) (cellIdx c₁) hx hw0 hw1 hzO
      have h1le2 : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (2 * A_cmp * (A_cmp + 1) + 2) * R_eff := by
        have hcoeff : 2 * A_cmp + 2 ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
        calc
          (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ)
              = (2 * A_cmp + 2) * (Real.sqrt (n : ℝ) * (coarse : ℝ)) := by ring
          _ ≤ (2 * A_cmp * (A_cmp + 1) + 2) * R_eff :=
              mul_le_mul hcoeff hRbase hsqnn (by nlinarith only [hA])
      left
      refine ⟨a, (site.chart (orig c₁)).symm zO, rfl, ⟨z, hz, hyEq⟩, hySrc, ?_⟩
      calc
        dist (site.chart (orig c₀) ((site.chart (orig c₁)).symm zO))
            (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀))
            ≤ dist (site.chart (orig c₀) ((site.chart (orig c₁)).symm zO)) (site.chart (orig c₀) x) +
              dist (site.chart (orig c₀) x) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) :=
              dist_triangle _ _ _
        _ ≤ (2 * A_cmp * (A_cmp + 1) + 2) * R_eff + Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β) :=
              add_le_add (hyDistX.trans h1le2) (hxCtr.trans hsqPow)
        _ = ((2 * A_cmp * (A_cmp + 1) + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β) := by
              dsimp only [R_eff]; ring
    · obtain ⟨b, zO, z, rfl, hzO, hz, hyEq⟩ := fourierCellPrimaryPalette_mem_primary_body coverP hP1
      obtain ⟨hySrc, hyDistX⟩ := oneHop_paletteWindow_ball site hA hcmp hcarry gridOrigin coarse hδ0
        (orig c₀) (orig c₁) (cellIdx c₀) (cellIdx c₁) hx hw0 hw1 hzO
      right
      refine ⟨b, (site.chart (orig c₁)).symm zO, rfl, ⟨z, hz, hyEq⟩, hySrc, ?_⟩
      calc
        dist (site.chart (orig c₀) ((site.chart (orig c₁)).symm zO))
            (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀))
            ≤ dist (site.chart (orig c₀) ((site.chart (orig c₁)).symm zO)) (site.chart (orig c₀) x) +
              dist (site.chart (orig c₀) x) (nativeGridCenter (gridOrigin (orig c₀)) coarse (cellIdx c₀)) :=
              dist_triangle _ _ _
        _ ≤ (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) + Real.sqrt (n : ℝ) * (coarse : ℝ) :=
              add_le_add hyDistX hxCtr
        _ = (2 * A_cmp + 3) * Real.sqrt (n : ℝ) * (coarse : ℝ) := by ring

end EnlargedStagePalettes

#print axioms weightedJetBound_mono
#print axioms fullMetricRowJetPrice_mono
#print axioms purchasedNormalRowBounds_mono
#print axioms occupiedLetters_mem_primary_body
#print axioms fourierCellPrimaryPalette_mem_primary_body
#print axioms primary_body_hit_to_cluster_neighbor
#print axioms occupiedLetters_ball_subset_cluster_neighbors
#print axioms fourierCellPrimaryPalette_oneHop_subset_cluster_neighbors
#print axioms enlarged_stage0_palette_subset_neighbors
#print axioms enlarged_stage1_palette_subset_neighbors
#print axioms enlarged_stage2_palette_subset_neighbors
#print axioms enlarged_stage1_letter_center_ball
#print axioms enlarged_stage2_letter_center_ball

end CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
