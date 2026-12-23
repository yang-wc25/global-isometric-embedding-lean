import CriticalEmbedding.Coefficients.NativeChargedGridMeanAndCount
import CriticalEmbedding.Feedback.Neon2MainTransportBandSolver

/-!
# Small-Radius Room Partition, Guard Overlap & Transport-Cover Enlargement (`Neon2MainRoomGuardOverlap`)

Layer 3A resolving BOTH remaining seams between Layer 2 (`Neon2MainSingleBandSolver`) and W2's
`Neon2TwoPartitionSubBallBridge` with zero upstream edits and pure Stage-A constants:

1. **`exists_reached_gaussian_partition_with_small_cover`**:
   Constructs `E₀ : ReachedGaussianPartition R` on any room family with `(R x).radius = 32 * w`,
   retaining `E₀.width = fun x => (R x).radius / 2`, `E₀.PhysicalBumps R w`, AND the explicit
   radius-`2 * w` covering witness `∀ p : M, ∃ i : ↥E₀.labels, p ∈ (chart i).source ∧ dist (chart i p) c_i < 2 * w`.
2. **`smallMaterialBump_partition_and_guard_prices`** (**Seam A**):
   Uses `smallMaterialBumpProfile = ⟨2, 3⟩` (nested strictly inside `materialBumpProfile = ⟨2, 4⟩`)
   to build a smooth partition `partSq i` (`tsupport ⊆ closedBall c_i (3 * w)`) paired with a smooth
   rescaled guard `guard i` (`r₁ = 3, r₂ = 7/2`, `tsupport ⊆ ball c_i ((7/2) * w)`), so that
   `Q_cut i = closedBall c_i (4 * w)` (`R_g = 7/2, R_pad_g = 1/2`) lies INSIDE
   `tsupport (materialPhysicalBump ... w) = tsupport (E₀.amplitude R i)`!
   Consequently BOTH `overlap_cut` and `overlap_guard` are literally `physicalMaterialOverlap M L`,
   and `B_p`, `B_g` are pure Stage-A constants.
3. **`enlarge_chargedBufferedCover_for_transport`** (**Seam B**):
   Enlarges W2's `ChargedBufferedLayout` cover `cover_std` by unioning each lattice mode's compact
   transport body `extraBody a ⊆ closedBall c_i (4 * w) ∩ closedBall center cut_rad`, preserving
   `E₀.ChargedBufferedLayout`, the `cut_rad` ball bound, and enabling one-line carrier transfer to
   transport primaries `(U_tr, P_tr)` via `fourierCellPrimaryPalette_subset_of_body_subset`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2MainTransportBandSolver

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section SmallCoverPartition

variable {n : ℕ} {M L : Type*} {Hh : L → Type*} {S : Type} {h : ℕ}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Model" => E n
local notation "IM" => 𝓘(ℝ, E n)

/-- Exact equality `tsupport (materialPhysicalBump chart center scale) = chart.symm '' closedBall center (4 * scale)`
whenever `closedBall center (4 * scale) ⊆ chart.target`. -/
theorem materialPhysicalBump_tsupport_eq
    (chart : OpenPartialHomeomorph M Model) (center : Model) (scale : Pos)
    (buffer : closedBall center (4 * (scale : ℝ)) ⊆ chart.target) :
    tsupport (materialPhysicalBump chart center scale) =
      chart.symm '' closedBall center (4 * (scale : ℝ)) := by
  refine Subset.antisymm (materialPhysicalBump_tsupport chart center scale buffer) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzT : z ∈ chart.target := buffer hz
  have hCont : ContinuousAt chart.symm z :=
    chart.symm.continuousOn.continuousAt (chart.open_target.mem_nhds hzT)
  have hBall : z ∈ closure (ball center (4 * (scale : ℝ))) := by
    rw [closure_ball center (mul_pos (by norm_num : (0 : ℝ) < 4) scale.property).ne']
    exact hz
  change chart.symm z ∈ closure (Function.support (materialPhysicalBump chart center scale))
  rw [mem_closure_iff_nhds] at hBall ⊢
  intro U hU
  obtain ⟨y, hyU, hyB⟩ := hBall (chart.symm ⁻¹' U) (hCont.preimage_mem_nhds hU)
  refine ⟨chart.symm y, hyU, ?_⟩
  have hyT : y ∈ chart.target := buffer (ball_subset_closedBall hyB)
  have hyS : chart.symm y ∈ chart.source := chart.map_target hyT
  change materialPhysicalBump chart center scale (chart.symm y) ≠ 0
  rw [materialPhysicalBump, indicator_of_mem hyS, Function.comp_apply, chart.right_inv hyT]
  have hSupp : y ∈ Function.support (materialScaledBump center scale) := by
    rw [materialScaledBump_support]; exact hyB
  exact hSupp

/-- Exact analogue of `exists_reached_gaussian_partition_on_flight` that ALSO exposes the
radius-`2 * w` covering guarantee from `exists_quantitative_material_partition`. -/
theorem exists_reached_gaussian_partition_with_small_cover
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (w : ℝ) (hw : 0 < w) (small : w ≤ 1) (room : ∀ x : M, (R x).radius = 32 * w) :
    ∃ E₀ : ReachedGaussianPartition R,
      E₀.width = (fun x => (R x).radius / 2) ∧
      E₀.PhysicalBumps R w ∧
      ∀ p : M, ∃ i : ↥E₀.labels,
        p ∈ (site.chart (owner i.val)).source ∧
        dist (site.chart (owner i.val) p) (R i.val).center < 2 * w := by
  classical
  let chartOf (x : M) := site.chart (owner x)
  let coreOf (x : M) := (R x).center
  let activeOf (x : M) := (R x).active
  let scale : Pos := ⟨w, hw⟩
  let width := fun x : M => (R x).radius / 2
  have centerTarget (x : M) : coreOf x ∈ (chartOf x).target := (R x).normal.inside (R x).inside
  have full (x : M) : 0 < width x ∧ closedBall (coreOf x) (width x) ⊆ activeOf x ∩ (chartOf x).target := by
    have positive : 0 < (R x).radius := (R x).positive
    refine ⟨half_pos positive, ?_⟩
    intro z hz
    have here : z ∈ activeOf x := closedBall_subset_ball (half_lt_self positive) hz
    exact ⟨here, (R x).normal.inside ((R x).packet.inDomain ((R x).subset here))⟩
  have buf (x : M) : closedBall (coreOf x) (4 * w) ⊆ activeOf x ∩ (chartOf x).target := by
    apply (closedBall_subset_closedBall ?_).trans (full x).2
    dsimp only [width]; rw [room x]; linarith
  obtain ⟨I, p, cover, sub, support, overlap, _, actual⟩ :=
    (exists_quantitative_material_partition (n := n) (M := M) (L₀ := L)).choose_spec
      site.chart (fun l => original_mixed_chart_maximal (site := site) l)
      owner (fun x => coreOf x) centerTarget (fun x => (R x).material) scale
      (fun x => (buf x).trans inter_subset_right)
  have eight (x : M) : width x / 2 = 8 * w := by dsimp only [width]; rw [room x]; ring
  have covered (x : M) : ∃ y ∈ I, x ∈ (chartOf y).source ∩ (chartOf y) ⁻¹' ball (coreOf y) (width y / 2) := by
    obtain ⟨y, hy, src, hnear⟩ := cover x
    refine ⟨y, hy, src, ?_⟩
    change dist (chartOf y x) (coreOf y) < width y / 2
    rw [eight]
    change dist (chartOf y x) (coreOf y) < 2 * w at hnear
    linarith only [hnear, hw]
  have subp : p.IsSubordinate (fun i : ↥I => (chartOf i.val).source ∩
      (chartOf i.val) ⁻¹' ball (coreOf i.val) (width i.val / 2)) := by
    simpa only [eight] using sub
  let q := materialSquarePartition p
  have subq := materialSquarePartition_subordinate p subp
  have collar (i : ↥I) : closedBall (coreOf i.val) (width i.val) ⊆ (chartOf i.val).target ∩ activeOf i.val :=
    fun _ hz => ⟨((full i.val).2 hz).2, ((full i.val).2 hz).1⟩
  obtain ⟨each, _, prices⟩ := finite_euclidean_material_partition q (fun i : ↥I => chartOf i.val)
    (fun i => original_mixed_chart_maximal (site := site) (owner i.val))
    (fun i => coreOf i.val) (fun i => width i.val) (fun i => activeOf i.val) (fun i => subq i) collar
  let E₀ : ReachedGaussianPartition R :=
    ⟨I, width, 8 * w, by positivity, full, (fun x _ => (eight x).ge), covered, q, subq,
      materialSquareAmplitude_sum_sq p, (fun i => by
        obtain ⟨reg, cc, _, subt, range, jets, supported⟩ := each i
        exact ⟨reg, cc, subt, materialChartPart_on_target (chartOf i.val) (q i), range, jets, supported⟩),
      prices, p, rfl⟩
  refine ⟨E₀, rfl, ⟨hw, small, fun i => buf i.val, ?_, overlap, support, actual⟩, ?_⟩
  · intro x
    obtain ⟨y, hy, src, hnear⟩ := cover x
    exact ⟨⟨y, hy⟩, materialPhysicalBump_one _ _ scale src hnear.le⟩
  · intro x
    obtain ⟨y, hy, src, hnear⟩ := cover x
    exact ⟨⟨y, hy⟩, src, hnear⟩

end SmallCoverPartition

section SmallBumpPartitionAndGuard

variable {n : ℕ} {M L : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L]

local notation "Model" => E n
local notation "IM" => 𝓘(ℝ, E n)

/-- Inner smooth bump profile with radii `2` and `3`, strictly nested inside `materialBumpProfile ⟨2, 4⟩`. -/
def smallMaterialBumpProfile (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨2, 3, by norm_num, by norm_num⟩

def smallMaterialScaledBump (center : Model) (scale : Pos) (z : Model) : ℝ :=
  smallMaterialBumpProfile n ((scale : ℝ)⁻¹ • (z - center))

private theorem smallMaterialScaledBump_contDiff (center : Model) (scale : Pos) :
    ContDiff ℝ ∞ (smallMaterialScaledBump center scale) :=
  (smallMaterialBumpProfile n).contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul (scale : ℝ)⁻¹)

private theorem smallMaterialScaledBump_range (center : Model) (scale : Pos) (z : Model) :
    smallMaterialScaledBump center scale z ∈ Icc (0 : ℝ) 1 :=
  ⟨(smallMaterialBumpProfile n).nonneg, (smallMaterialBumpProfile n).le_one⟩

private theorem smallMaterialScaledBump_one (center : Model) (scale : Pos) {z : Model}
    (close : dist z center ≤ 2 * (scale : ℝ)) : smallMaterialScaledBump center scale z = 1 := by
  apply (smallMaterialBumpProfile n).one_of_mem_closedBall
  change dist ((scale : ℝ)⁻¹ • (z - center)) 0 ≤ 2
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos scale.property,
    ← div_eq_inv_mul]
  exact (div_le_iff₀ scale.property).2 (by simpa only [dist_eq_norm] using close)

private theorem smallMaterialScaledBump_support (center : Model) (scale : Pos) :
    Function.support (smallMaterialScaledBump center scale) = ball center (3 * (scale : ℝ)) := by
  ext z
  change (scale : ℝ)⁻¹ • (z - center) ∈ Function.support (smallMaterialBumpProfile n) ↔
    z ∈ ball center (3 * (scale : ℝ))
  rw [(smallMaterialBumpProfile n).support_eq]
  simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos scale.property]
  change (scale : ℝ)⁻¹ * ‖z - center‖ < 3 ↔ dist z center < 3 * (scale : ℝ)
  rw [← div_eq_inv_mul, div_lt_iff₀ scale.property, dist_eq_norm]

private theorem smallMaterialScaledBump_tsupport (center : Model) (scale : Pos) :
    tsupport (smallMaterialScaledBump center scale) = closedBall center (3 * (scale : ℝ)) := by
  rw [tsupport, smallMaterialScaledBump_support,
    closure_ball center (mul_pos (by norm_num : (0 : ℝ) < 3) scale.property).ne']

private theorem smallMaterialScaledBump_prices (J : ℕ) :
    ∃ B > 0, ∀ center : Model, ∀ scale : Pos,
      WeightedJetBound J scale (univ : Set Model) (smallMaterialScaledBump center scale) B := by
  classical
  have bounded (k : Fin (J + 1)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : Model, ‖iteratedFDeriv ℝ k.val (smallMaterialBumpProfile n : Model → ℝ) z‖ ≤ B := by
    let f := iteratedFDeriv ℝ k.val (smallMaterialBumpProfile n : Model → ℝ)
    have smooth : Continuous f :=
      ((smallMaterialBumpProfile n).contDiff : ContDiff ℝ ∞ (smallMaterialBumpProfile n : Model → ℝ)).continuous_iteratedFDeriv (by simp)
    have compact : HasCompactSupport f :=
      (smallMaterialBumpProfile n).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k.val
    obtain ⟨B, price⟩ := (compact.isCompact_range smooth).bddAbove_image continuous_norm.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun z => (price ⟨f z, ⟨z, rfl⟩, rfl⟩).trans (le_max_left _ _)⟩
  choose bound nonneg paid using bounded
  let B := (∑ k : Fin (J + 1), bound k) + 1
  have positive : 0 < B := by
    have h : 0 ≤ ∑ k : Fin (J + 1), bound k := Finset.sum_nonneg (fun k _ => nonneg k)
    dsimp only [B]; linarith
  refine ⟨B, positive, fun center scale => ⟨positive.le, fun k hk z _ => ?_⟩⟩
  let u := (scale : ℝ)⁻¹ • (z - center)
  have rescaled : (fun t : Model => smallMaterialScaledBump center scale (z + (scale : ℝ) • t)) =
      (fun t : Model => smallMaterialBumpProfile n (u + t)) := by
    funext t
    apply congrArg (smallMaterialBumpProfile n : Model → ℝ)
    change (scale : ℝ)⁻¹ • (z + (scale : ℝ) • t - center) = u + t
    rw [show z + (scale : ℝ) • t - center = (z - center) + (scale : ℝ) • t by abel,
      smul_add, smul_smul, inv_mul_cancel₀ scale.property.ne', one_smul]
  have translate : ‖iteratedFDeriv ℝ k (fun t : Model => smallMaterialBumpProfile n (u + t)) 0‖ =
      ‖iteratedFDeriv ℝ k (smallMaterialBumpProfile n : Model → ℝ) u‖ := by
    simpa only [one_smul, one_pow, one_mul] using
      norm_material_dilated_jet (smallMaterialBumpProfile n : Model → ℝ) u ⟨1, one_pos⟩ k
  rw [← norm_material_dilated_jet (smallMaterialScaledBump center scale) z scale k, rescaled, translate]
  let index : Fin (J + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  exact (paid index u).trans ((Finset.single_le_sum (fun l _ => nonneg l)
    (Finset.mem_univ index)).trans (by dsimp only [B]; linarith))

def smallMaterialPhysicalBump (chart : OpenPartialHomeomorph M Model) (center : Model) (scale : Pos) : M → ℝ :=
  chart.source.indicator (smallMaterialScaledBump center scale ∘ (chart : M → Model))

private theorem smallMaterialPhysicalBump_tsupport
    (chart : OpenPartialHomeomorph M Model) (center : Model) (scale : Pos)
    (buffer : closedBall center (3 * (scale : ℝ)) ⊆ chart.target) :
    tsupport (smallMaterialPhysicalBump chart center scale) ⊆
      chart.symm '' closedBall center (3 * (scale : ℝ)) := by
  have compact : IsCompact (chart.symm '' closedBall center (3 * (scale : ℝ))) :=
    (isCompact_closedBall center (3 * (scale : ℝ))).image_of_continuousOn
      (chart.symm.continuousOn.mono buffer)
  apply closure_minimal _ compact.isClosed
  intro x hx
  have src : x ∈ chart.source := by
    by_contra off; exact hx (indicator_of_notMem off _)
  have live : smallMaterialScaledBump center scale (chart x) ≠ 0 := by
    simpa only [Function.mem_support, smallMaterialPhysicalBump, indicator_of_mem src, Function.comp_apply] using hx
  have inside : chart x ∈ closedBall center (3 * (scale : ℝ)) := by
    rw [← smallMaterialScaledBump_tsupport]; exact subset_tsupport _ live
  exact ⟨chart x, inside, chart.left_inv src⟩

private theorem smallMaterialPhysicalBump_contMDiff
    (chart : OpenPartialHomeomorph M Model) (maximal : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (center : Model) (scale : Pos)
    (buffer : closedBall center (3 * (scale : ℝ)) ⊆ chart.target) :
    ContMDiff IM 𝓘(ℝ, ℝ) ∞ (smallMaterialPhysicalBump chart center scale) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨z, hz, rfl⟩ := smallMaterialPhysicalBump_tsupport chart center scale buffer hx
  have src := chart.map_target (buffer hz)
  have regular := (smallMaterialScaledBump_contDiff center scale).contDiffAt.contMDiffAt.comp
    (chart.symm z) (contMDiffAt_of_mem_maximalAtlas maximal src)
  apply regular.congr_of_eventuallyEq
  filter_upwards [chart.open_source.mem_nhds src] with y hy
  exact indicator_of_mem hy _

private theorem smallMaterialPhysicalBump_range
    (chart : OpenPartialHomeomorph M Model) (center : Model) (scale : Pos) (x : M) :
    smallMaterialPhysicalBump chart center scale x ∈ Icc (0 : ℝ) 1 := by
  by_cases src : x ∈ chart.source
  · simpa only [smallMaterialPhysicalBump, indicator_of_mem src, Function.comp_apply] using
      smallMaterialScaledBump_range center scale (chart x)
  · simp only [smallMaterialPhysicalBump, indicator_of_notMem src]; exact ⟨le_rfl, zero_le_one⟩

private theorem smallMaterialPhysicalBump_one
    (chart : OpenPartialHomeomorph M Model) (center : Model) (scale : Pos) {x : M}
    (src : x ∈ chart.source) (close : dist (chart x) center ≤ 2 * (scale : ℝ)) :
    smallMaterialPhysicalBump chart center scale x = 1 := by
  rw [smallMaterialPhysicalBump, indicator_of_mem src]
  exact smallMaterialScaledBump_one center scale close

private theorem smallMaterialPhysicalBump_support_read
    (chart : OpenPartialHomeomorph M Model) (center : Model) (scale : Pos)
    (buffer : closedBall center (3 * (scale : ℝ)) ⊆ chart.target) {x : M}
    (live : x ∈ tsupport (smallMaterialPhysicalBump chart center scale)) :
    x ∈ chart.source ∧ dist (chart x) center ≤ 3 * (scale : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := smallMaterialPhysicalBump_tsupport chart center scale buffer live
  exact ⟨chart.map_target (buffer hz), by rw [chart.right_inv (buffer hz)]; exact mem_closedBall.mp hz⟩

private theorem smallMaterialPhysicalBump_observer_prices (J : ℕ) (A : ℝ) (one : 1 ≤ A) :
    ∃ B > 0, ∀ (chart observer : OpenPartialHomeomorph M Model),
      chart ∈ IsManifold.maximalAtlas IM ∞ M →
      observer ∈ IsManifold.maximalAtlas IM ∞ M →
      ∀ (center : Model) (scale : Pos), (scale : ℝ) ≤ 1 →
      (closedBall center (3 * (scale : ℝ)) ⊆ chart.target) →
      ∀ Z : Set Model, Z ⊆ observer.target →
      (∀ z ∈ Z, observer.symm z ∈ tsupport (smallMaterialPhysicalBump chart center scale) →
        ∀ k, 1 ≤ k → k ≤ J → ‖iteratedFDeriv ℝ k ((chart : M → Model) ∘ observer.symm) z‖ ≤ A ^ k) →
      WeightedJetBound J scale Z
        ((smallMaterialPhysicalBump chart center scale) ∘ (observer.symm : Model → M)) B := by
  obtain ⟨profileFee, _, profilePrices⟩ := smallMaterialScaledBump_prices (n := n) J
  have profileBound (z : Model) (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k (smallMaterialBumpProfile n : Model → ℝ) z‖ ≤ profileFee := by
    have hfun : smallMaterialScaledBump (0 : Model) ⟨1, one_pos⟩ = (smallMaterialBumpProfile n : Model → ℝ) := by
      funext y; simp [smallMaterialScaledBump]
    simpa only [hfun, one_pow, one_mul] using
      (profilePrices 0 ⟨1, one_pos⟩).2 k hk z (mem_univ z)
  let B := (J.factorial : ℝ) * profileFee * (1 + ((J : ℝ) + 1) * max 4 (A ^ J)) ^ J
  have positive : 0 < B := by
    have four : (0 : ℝ) < max 4 (A ^ J) := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
    dsimp only [B]; positivity
  refine ⟨B, positive, fun chart observer chartMax observerMax center scale small buffer Z inside transitionPrice => ?_⟩
  let primitive := smallMaterialPhysicalBump chart center scale
  let field := primitive ∘ (observer.symm : Model → M)
  refine ⟨positive.le, fun k hk z hz => ?_⟩
  by_cases live : observer.symm z ∈ tsupport primitive
  · have hread := smallMaterialPhysicalBump_support_read chart center scale buffer live
    let Ω := observer.target ∩ observer.symm ⁻¹' chart.source
    have opened : IsOpen Ω := observer.isOpen_inter_preimage_symm chart.open_source
    have atZ : z ∈ Ω := ⟨inside hz, hread.1⟩
    let transition : Model → Model := (chart : M → Model) ∘ observer.symm
    have smooth : ContDiffOn ℝ ∞ transition Ω := maximalTransition_contDiffOn chartMax observerMax
    let host := fun y : Model => (scale : ℝ)⁻¹ • (transition y - center)
    have hostSmooth : ContDiffOn ℝ ∞ host Ω := (smooth.sub contDiffOn_const).const_smul _
    have hclose4 : dist (transition z) center ≤ 4 * (scale : ℝ) := by
      have h3 : dist (transition z) center ≤ 3 * (scale : ℝ) := hread.2
      linarith only [h3, scale.property]
    have hostPrice := scaled_material_transition_host_price transition opened smooth center scale
      small J one z atZ hclose4 (transitionPrice z hz live)
    have same : field =ᶠ[𝓝 z] (smallMaterialBumpProfile n ∘ host) := by
      filter_upwards [opened.mem_nhds atZ] with y hy
      exact indicator_of_mem (show observer.symm y ∈ chart.source from hy.2)
        (smallMaterialScaledBump center scale ∘ (chart : M → Model))
    rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
    exact weighted_spatial_operator_comp_price host (smallMaterialBumpProfile n : Model → ℝ)
      opened isOpen_univ hostSmooth (smallMaterialBumpProfile n).contDiff.contDiffOn z atZ
      (by simp) (mem_univ _) scale J (max 4 (A ^ J)) profileFee hostPrice
      (fun l hl => profileBound _ l hl) k hk
  · have zero := notMem_tsupport_iff_eventuallyEq.mp live
    have hnear : field =ᶠ[𝓝 z] 0 :=
      (observer.symm.continuousOn.continuousAt (observer.open_target.mem_nhds (inside hz))).tendsto.eventually zero
    have jet : iteratedFDeriv ℝ k field z = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · ext; exact hnear.eq_of_nhds
      · rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds,
          show (0 : Model → ℝ) = fun _ => (0 : ℝ) from rfl,
          iteratedFDeriv_const_of_ne hk0, Pi.zero_apply]
    rw [jet, norm_zero, mul_zero]
    exact positive.le

/-- **Seam-A Master Constructor (`smallMaterialBump_partition_and_guard_prices`)**:
Produces pure Stage-A `(B_p, B_g)` depending ONLY on `(atlas, win, J)` and, for ANY reached
room partition `(R, E₀, w)` with `E₀.PhysicalBumps R w` and `hCover2`, builds `(partSq, guard)` with:
- `partSq` supported in `closedBall c_i (3 * w)`, `∑ i, partSq i x = 1`, `WeightedJetBound J w (O i) ... B_p`,
- `guard = 1` on `closedBall c_i (3 * w)`, `tsupport (guard i) ⊆ ball c_i ((7 / 2) * w) = O i`,
- `Q_cut i = closedBall c_i (4 * w)` (`R_g = 7 / 2`, `R_pad_g = 1 / 2`) having BOTH
  `overlap_cut ≤ physicalMaterialOverlap M L` AND `overlap_guard ≤ physicalMaterialOverlap M L`! -/
theorem smallMaterialBump_partition_and_guard_prices
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ B_p B_g : ℝ, 0 ≤ B_p ∧ 0 ≤ B_g ∧
      ∀ {Hh : L → Type*} {S : Type} {h : ℕ}
        [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        {site : MixedPhysicalSite Reg L n M}
        (_hatlas : site.atlas = atlas) (_hwin : site.window = win.window)
        (_scaleSmall : (site.scale : ℝ) ≤ 1)
        {owner : M → L}
        {tensor : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
        {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
        {bodies : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
        (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
          (laws (owner xm)) (bodies (owner xm)) r xm)
        (E₀ : ReachedGaussianPartition R)
        (w : Pos) (bumps : E₀.PhysicalBumps R w)
        (hCover2 : ∀ p : M, ∃ i : ↥E₀.labels,
          p ∈ (site.chart (owner i.val)).source ∧
          dist (site.chart (owner i.val) p) (R i.val).center < 2 * (w : ℝ)),
        ∃ (partSq : ↥E₀.labels → M → ℝ) (guard : ↥E₀.labels → Model → ℝ),
          let O (i : ↥E₀.labels) : Set Model := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
          let Q_cut (i : ↥E₀.labels) : Set Model := closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))
          (∀ x : M, ∑ i : ↥E₀.labels, partSq i x = 1) ∧
          (∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (owner i.val)).symm x)) (O i)) ∧
          (∀ i, ∀ x ∈ O i, partSq i ((site.chart (owner i.val)).symm x) ≠ 0 → guard i x = 1) ∧
          (∀ i (y : M), y ∉ (site.chart (owner i.val)).symm '' tsupport (guard i) → partSq i y = 0) ∧
          (∀ i, WeightedJetBound J w (O i) (fun x => partSq i ((site.chart (owner i.val)).symm x)) B_p) ∧
          (∀ i, ContDiff ℝ ∞ (guard i)) ∧
          (∀ i, tsupport (guard i) ⊆ O i) ∧
          (∀ i, tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
          (∀ i, closure ((site.chart (owner i.val)).symm '' tsupport (guard i)) ⊆ site.window (owner i.val)) ∧
          (∀ i, WeightedJetBound J w (O i) (guard i) B_g) ∧
          (∀ i, closure ((site.chart (owner i.val)).symm '' Q_cut i) ⊆ site.window (owner i.val)) ∧
          (∀ x : M,
            (Finset.univ.filter (fun i : ↥E₀.labels =>
              x ∈ closure ((site.chart (owner i.val)).symm '' (Q_cut i ∪ tsupport (guard i))))).card ≤
              physicalMaterialOverlap (n := n) M L) ∧
          (∀ x : M,
            (Finset.univ.filter (fun i : ↥E₀.labels =>
              x ∈ (site.chart (owner i.val)).symm '' tsupport (guard i))).card ≤
              physicalMaterialOverlap (n := n) M L) := by
  classical
  let trans := compact_material_native_transition_price atlas.chart atlas.smoothChart win.window
    (fun j => (win.closed j).isCompact) win.inside J
  let A_tr := trans.choose
  have hAtr1 : 1 ≤ A_tr := trans.choose_spec.1
  obtain ⟨bumpFee, hbfPos, hBumpPrices⟩ := smallMaterialPhysicalBump_observer_prices (n := n) (M := M) J A_tr hAtr1
  obtain ⟨C_amp, hCampPos, hNormPrice⟩ :=
    normalized_material_amplitude_price J (physicalMaterialOverlap (n := n) M L) bumpFee hbfPos.le
  obtain ⟨B_g, hBg0, hGuardGen⟩ := exists_rescaled_guard_bump n J (r₁ := 3) (r₂ := 7 / 2) (by norm_num) (by norm_num)
  let B_p : ℝ := 2 ^ J * C_amp * C_amp
  have hBp0 : 0 ≤ B_p := by dsimp only [B_p]; positivity
  refine ⟨B_p, B_g, hBp0, hBg0, ?_⟩
  intro Hh S h _ _ _ site hatlas hwin scaleSmall owner tensor metric laws bodies r R E₀ w bumps hCover2
  obtain ⟨hw, hw1, hinner, _, hoverlap, _, _⟩ := bumps
  have hscaleEq : (⟨(w : ℝ), hw⟩ : Pos) = w := Subtype.ext rfl
  let chartOf (i : ↥E₀.labels) := site.chart (owner i.val)
  let cOf (i : ↥E₀.labels) := (R i.val).center
  let O (i : ↥E₀.labels) : Set Model := ball (cOf i) ((7 / 2 : ℝ) * (w : ℝ))
  let Q_cut (i : ↥E₀.labels) : Set Model := closedBall (cOf i) (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))
  have hQ4 (i : ↥E₀.labels) : Q_cut i = closedBall (cOf i) (4 * (w : ℝ)) := by
    dsimp only [Q_cut]; congr 1; ring
  have hBuf4 (i : ↥E₀.labels) : closedBall (cOf i) (4 * (w : ℝ)) ⊆ (chartOf i).target :=
    (hinner i).trans inter_subset_right
  have hBuf3 (i : ↥E₀.labels) : closedBall (cOf i) (3 * (w : ℝ)) ⊆ (chartOf i).target :=
    (closedBall_subset_closedBall (by linarith only [w.property])).trans (hBuf4 i)
  have hMax (o : L) : site.chart o ∈ IsManifold.maximalAtlas IM ∞ M :=
    original_mixed_chart_maximal (site := site) o
  let sb (i : ↥E₀.labels) : M → ℝ := smallMaterialPhysicalBump (chartOf i) (cOf i) w
  have hsbSm (i : ↥E₀.labels) : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sb i) :=
    smallMaterialPhysicalBump_contMDiff (chartOf i) (hMax (owner i.val)) (cOf i) w (hBuf3 i)
  have hsbNN (i : ↥E₀.labels) (x : M) : 0 ≤ sb i x := (smallMaterialPhysicalBump_range (chartOf i) (cOf i) w x).1
  have hsbCov (x : M) : ∃ i : ↥E₀.labels, sb i x = 1 := by
    obtain ⟨i, hsrc, hlt⟩ := hCover2 x
    exact ⟨i, smallMaterialPhysicalBump_one (chartOf i) (cOf i) w hsrc hlt.le⟩
  let P_sm := normalizedMaterialPartition (n := n) sb hsbSm hsbNN hsbCov
  let partSq (i : ↥E₀.labels) : M → ℝ := fun x => (materialSquarePartition P_sm i : M → ℝ) x
  have hAmpEq (i : ↥E₀.labels) (x : M) :
      materialSquareAmplitude P_sm i x = sb i x * (Real.sqrt (∑ j, (sb j x) ^ 2))⁻¹ :=
    normalizedMaterialPartition_amplitude (n := n) sb hsbSm hsbNN hsbCov i x
  have hPartEq (i : ↥E₀.labels) (x : M) :
      partSq i x = (materialSquareAmplitude P_sm i x) ^ 2 := rfl
  have hsbInBig (i : ↥E₀.labels) :
      tsupport (sb i) ⊆ tsupport (materialPhysicalBump (chartOf i) (cOf i) ⟨(w : ℝ), hw⟩) := by
    rw [materialPhysicalBump_tsupport_eq (chartOf i) (cOf i) ⟨(w : ℝ), hw⟩ (hBuf4 i)]
    exact (smallMaterialPhysicalBump_tsupport (chartOf i) (cOf i) w (hBuf3 i)).trans
      (Set.image_mono (closedBall_subset_closedBall (by linarith only [w.property])))
  have hPartTsupp (i : ↥E₀.labels) : tsupport (partSq i) = tsupport (sb i) := by
    change tsupport (materialSquarePartition P_sm i : M → ℝ) = tsupport (sb i)
    rw [materialSquarePartition_tsupport, normalizedMaterialPartition_tsupport]
  -- Choose rescaled guards with `r₁ = 3, r₂ = 7/2`
  choose guard hgSm hgComp hgIcc hgOne hgSuppBallOpen hgJetAll using
    fun i : ↥E₀.labels => hGuardGen (cOf i) w
  have hgSuppBall (i : ↥E₀.labels) : tsupport (guard i) ⊆ closedBall (cOf i) ((7 / 2 : ℝ) * (w : ℝ)) :=
    (hgSuppBallOpen i).trans ball_subset_closedBall
  have hClose4InWin (i : ↥E₀.labels) :
      closure ((chartOf i).symm '' closedBall (cOf i) (4 * (w : ℝ))) ⊆ site.window (owner i.val) := by
    have hComp : IsCompact ((chartOf i).symm '' closedBall (cOf i) (4 * (w : ℝ))) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((chartOf i).symm.continuousOn.mono (hBuf4 i))
    rw [hComp.isClosed.closure_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset ((R i.val).source (subset_closure ((hinner i hz).1)))).2
  have hQsub4 (i : ↥E₀.labels) : Q_cut i ∪ tsupport (guard i) ⊆ closedBall (cOf i) (4 * (w : ℝ)) := by
    rw [hQ4 i]
    exact union_subset Subset.rfl ((hgSuppBall i).trans (closedBall_subset_closedBall (by linarith only [w.property])))
  have hGuardInBig (i : ↥E₀.labels) :
      closure ((chartOf i).symm '' (Q_cut i ∪ tsupport (guard i))) ⊆
        tsupport (materialPhysicalBump (chartOf i) (cOf i) ⟨(w : ℝ), hw⟩) := by
    rw [materialPhysicalBump_tsupport_eq (chartOf i) (cOf i) ⟨(w : ℝ), hw⟩ (hBuf4 i)]
    have hComp : IsCompact ((chartOf i).symm '' closedBall (cOf i) (4 * (w : ℝ))) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((chartOf i).symm.continuousOn.mono (hBuf4 i))
    exact closure_minimal (Set.image_mono (hQsub4 i)) hComp.isClosed
  -- Stage-A `WeightedJetBound J w (O i)` for `partSq i ∘ (chartOf i).symm`
  have hpJetAll (i : ↥E₀.labels) :
      WeightedJetBound J w (O i) (fun x => partSq i ((chartOf i).symm x)) B_p := by
    have hOinSI : O i ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val) := fun z hz => by
      have h4 : z ∈ closedBall (cOf i) (4 * (w : ℝ)) :=
        ball_subset_closedBall (ball_subset_ball (by linarith only [w.property]) hz)
      exact (R i.val).source (subset_closure ((hinner i h4).1))
    have hOinT : O i ⊆ (chartOf i).target := fun z hz => (interior_subset (hOinSI hz)).1
    let localBump (j : ↥E₀.labels) : Model → ℝ := sb j ∘ ((chartOf i).symm : Model → M)
    have hlocSm (j : ↥E₀.labels) : ContDiffOn ℝ ∞ (localBump j) (chartOf i).target := fun z hz =>
      ((hsbSm j ((chartOf i).symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas (hMax _) hz)).contDiffAt.contDiffWithinAt
    have hlocOv (z : Model) (hz : z ∈ O i) :
        (Finset.univ.filter (fun j : ↥E₀.labels => z ∈ tsupport (localBump j))).card ≤
          physicalMaterialOverlap (n := n) M L := by
      have hSub : Finset.univ.filter (fun j : ↥E₀.labels => z ∈ tsupport (localBump j)) ⊆
          Finset.univ.filter (fun j : ↥E₀.labels =>
            (chartOf i).symm z ∈ tsupport (materialPhysicalBump (chartOf j) (cOf j) ⟨(w : ℝ), hw⟩)) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          hsbInBig j (material_observer_tsupport (chartOf i) (sb j) (hOinT hz) (Finset.mem_filter.mp hj).2)⟩
      exact (Finset.card_le_card hSub).trans (hoverlap ((chartOf i).symm z))
    have hTrans (j : ↥E₀.labels) (z : Model) (hz : z ∈ O i) (live : (chartOf i).symm z ∈ tsupport (sb j))
        (k : ℕ) (hk1 : 1 ≤ k) (hkJ : k ≤ J) :
        ‖iteratedFDeriv ℝ k ((chartOf j : M → Model) ∘ (chartOf i).symm) z‖ ≤ A_tr ^ k := by
      have hAtObs := interior_subset (hOinSI hz)
      have hRead := smallMaterialPhysicalBump_support_read (chartOf j) (cOf j) w (hBuf3 j) live
      have hAct : chartOf j ((chartOf i).symm z) ∈ (R j.val).active :=
        (hinner j (closedBall_subset_closedBall (by linarith only [w.property]) (mem_closedBall.mpr hRead.2))).1
      have hWinJ : (chartOf i).symm z ∈ site.window (owner j.val) := by
        have hm := (interior_subset ((R j.val).source (subset_closure hAct))).2
        change (chartOf j).symm (chartOf j ((chartOf i).symm z)) ∈ site.window (owner j.val) at hm
        rwa [(chartOf j).left_inv hRead.1] at hm
      have hSpec := trans.choose_spec.2 (owner j.val) (owner i.val)
        (site.center (owner j.val)) (site.center (owner i.val)) site.scale scaleSmall k hk1 hkJ z
      have hChartEq (o : L) : site.chart o =
          nativeChart (atlas.chart o) (site.center o) site.scale := by
        change nativeChart (site.atlas.chart o) _ _ = _; rw [hatlas]
      have hWinEq : (chartOf i).symm z ∈ win.window (owner j.val) ∧ (chartOf i).symm z ∈ win.window (owner i.val) := by
        rw [← hwin]; exact ⟨hWinJ, hAtObs.2⟩
      have hTgt : z ∈ (nativeChart (atlas.chart (owner i.val)) (site.center (owner i.val)) site.scale).target := by
        rw [← hChartEq]; exact hAtObs.1
      have hRes := hSpec hTgt (by
        rw [← hChartEq]
        exact hWinEq)
      simpa only [chartOf, ← hChartEq] using hRes
    have hEach (j : ↥E₀.labels) : WeightedJetBound J w (O i) (localBump j) bumpFee :=
      hBumpPrices (chartOf j) (chartOf i) (hMax _) (hMax _) (cOf j) w hw1 (hBuf3 j) (O i) hOinT (hTrans j)
    have hAmpJet : WeightedJetBound J w (O i) (fun z => materialSquareAmplitude P_sm i ((chartOf i).symm z)) C_amp := by
      have hEq : (fun z => materialSquareAmplitude P_sm i ((chartOf i).symm z)) =
          (fun z => localBump i z * (Real.sqrt (∑ j, (localBump j z) ^ 2))⁻¹) := funext fun z => hAmpEq i _
      rw [hEq]
      exact hNormPrice localBump (chartOf i).target (O i) (chartOf i).open_target hlocSm hOinT
        (fun z _ => hsbCov _) (fun j z _ => smallMaterialPhysicalBump_range _ _ _ _) hlocOv w hEach i
    have hAmpSm : ContDiffOn ℝ ∞ (fun z => materialSquareAmplitude P_sm i ((chartOf i).symm z)) (chartOf i).target :=
      fun z hz => (((materialSquareAmplitude_contMDiff P_sm i) ((chartOf i).symm z)).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (hMax _) hz)).contDiffAt.contDiffWithinAt
    have hSq := weighted_jet_scalar_product
      (fun z => materialSquareAmplitude P_sm i ((chartOf i).symm z))
      (fun z => materialSquareAmplitude P_sm i ((chartOf i).symm z))
      (chartOf i).open_target hAmpSm hAmpSm hOinT w J hAmpJet hAmpJet
    simpa only [hPartEq, pow_two, smul_eq_mul, B_p] using hSq
  refine ⟨partSq, guard, fun x => ?_, fun i x => ?_, fun i => ?_, fun i x hx hne => ?_,
    fun i y hy => ?_, hpJetAll, hgSm, hgSuppBallOpen, hgSuppBall,
    fun i => (closure_mono (Set.image_mono ((hgSuppBall i).trans
      (closedBall_subset_closedBall (by linarith only [w.property]))))).trans (hClose4InWin i),
    fun i => ⟨(hgJetAll i).1, fun k hk z _ => (hgJetAll i).2 k hk z (mem_univ z)⟩,
    fun i => by
      change closure ((chartOf i).symm '' Q_cut i) ⊆ _
      rw [hQ4 i]
      exact hClose4InWin i,
    fun x => ?_, fun x => ?_⟩
  · exact materialSquareAmplitude_sum_sq P_sm x
  · exact ⟨sq_nonneg _, by
      have h1 := materialSquareAmplitude_nonneg P_sm i x
      have h2 := materialSquareAmplitude_le_one P_sm i x
      rw [hPartEq]
      nlinarith only [h1,h2]⟩
  · have hOinT : O i ⊆ (chartOf i).target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [w.property]))).trans (hBuf4 i)
    intro z hz
    exact ((((materialSquarePartition P_sm i).contMDiff) ((chartOf i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (hMax _) (hOinT hz))).contDiffAt.contDiffWithinAt
  · have hMem : (chartOf i).symm x ∈ tsupport (sb i) := by
      rw [← hPartTsupp i]; exact subset_tsupport _ hne
    have hRead := smallMaterialPhysicalBump_support_read (chartOf i) (cOf i) w (hBuf3 i) hMem
    have hxT : x ∈ (chartOf i).target :=
      hBuf4 i (ball_subset_closedBall (ball_subset_ball (by linarith only [w.property]) hx))
    rw [(chartOf i).right_inv hxT] at hRead
    exact hgOne i x (mem_closedBall.mpr hRead.2)
  · by_contra hne
    have hMem : y ∈ tsupport (sb i) := by rw [← hPartTsupp i]; exact subset_tsupport _ hne
    obtain ⟨z, hz, rfl⟩ := smallMaterialPhysicalBump_tsupport (chartOf i) (cOf i) w (hBuf3 i) hMem
    have hg1 : guard i z = 1 := hgOne i z hz
    exact hy ⟨z, subset_tsupport (guard i) (by simp only [Function.mem_support, hg1, ne_eq, one_ne_zero, not_false_eq_true]), rfl⟩
  · have hSub : Finset.univ.filter (fun i : ↥E₀.labels =>
        x ∈ closure ((chartOf i).symm '' (Q_cut i ∪ tsupport (guard i)))) ⊆
        Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ tsupport (materialPhysicalBump (chartOf i) (cOf i) ⟨(w : ℝ), hw⟩)) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hGuardInBig i (Finset.mem_filter.mp hi).2⟩
    exact (Finset.card_le_card hSub).trans (hoverlap x)
  · have hSub : Finset.univ.filter (fun i : ↥E₀.labels =>
        x ∈ (chartOf i).symm '' tsupport (guard i)) ⊆
        Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ tsupport (materialPhysicalBump (chartOf i) (cOf i) ⟨(w : ℝ), hw⟩)) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        hGuardInBig i (subset_closure (Set.image_mono subset_union_right (Finset.mem_filter.mp hi).2))⟩
    exact (Finset.card_le_card hSub).trans (hoverlap x)

end SmallBumpPartitionAndGuard

/-! ## Section 3: Seam-B `ChargedBufferedLayout` Cover Enlargement for Transport Primaries -/

section TransportCoverEnlargement

variable {n : ℕ} {M L : Type*} {Hh : L → Type*} {S : Type} {h : ℕ}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Model" => E n

/-- **Seam-B Transport Cover Enlargement (`enlarge_chargedBufferedCover_for_transport`)**:
Given a standard W2 cover `cover_std` satisfying `E₀.ChargedBufferedLayout R cover_std src geom room`
and `cover_std.body a ⊆ closedBall (src a).center cut_rad`, unions each mode's body with an extra
compact transport body `extraBody a ⊆ closedBall (R (room a).val).center (4 * w) ∩ closedBall (src a).center cut_rad`
and re-labels to `U_tgt` (`U_tgt.weight = U_std.weight`, `U_tgt.label a = Finsupp.single (prim a) 1`).
Works identically for Band 0 (`prim a = .inl a.val`) and Band 1 (`prim a = .inr a.val`)! -/
theorem enlarge_chargedBufferedCover_for_transport
    {site installed : MixedPhysicalSite Reg L n M}
    (hChartEq : ∀ o, installed.chart o = site.chart o)
    {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hWide : ∀ i : ↥E₀.labels, 4 * (w : ℝ) ≤ E₀.width i.val)
    {U_std U_tgt : MixedPhysicalWeight Reg n M}
    (hWtEq : U_tgt.weight = U_std.weight)
    (prim : Fin U_tgt.weight.count → Reg)
    (hLabTgt : ∀ a, U_tgt.label a = Finsupp.single (prim a) 1)
    (cover_std : MixedPrimaryCover site U_std)
    (src : Fin U_std.weight.count → FixedGaussianMaterial site)
    (geom : Fin U_std.weight.count → L × Model × StrongDual ℝ Model)
    (room : Fin U_std.weight.count → ↥E₀.labels)
    (layout_std : E₀.ChargedBufferedLayout R cover_std src geom room)
    (cut_rad : ℝ)
    (hStdBall : ∀ a, cover_std.body a ⊆ closedBall (src a).center cut_rad)
    (extraBody : Fin U_std.weight.count → Set Model)
    (hExtraComp : ∀ a, IsCompact (extraBody a))
    (hExtraIn4 : ∀ a, extraBody a ⊆ closedBall (R (room a).val).center (4 * (w : ℝ)))
    (hExtraBall : ∀ a, extraBody a ⊆ closedBall (src a).center cut_rad) :
    let eCast : Fin U_tgt.weight.count ≃ Fin U_std.weight.count :=
      finCongr (congrArg (fun wt => wt.count) hWtEq)
    ∃ cover_en : MixedPrimaryCover installed U_tgt,
      E₀.ChargedBufferedLayout R cover_en (fun a => src (eCast a)) (fun a => geom (eCast a)) (fun a => room (eCast a)) ∧
      (∀ a, cover_en.body a ⊆ closedBall (src (eCast a)).center cut_rad) ∧
      (∀ a, cover_en.source a = cover_std.source (eCast a)) ∧
      (∀ a, cover_en.primary a = prim a) ∧
      (∀ a, extraBody (eCast a) ⊆ cover_en.body a) := by
  classical
  cases U_std with | mk wt_std lab_std =>
  cases U_tgt with | mk wt_tgt lab_tgt =>
  dsimp only at hWtEq
  subst wt_tgt
  obtain ⟨hw, _, hinner, _, _, hsupports, _⟩ := bumps
  have hBuf4 (i : ↥E₀.labels) : closedBall (R i.val).center (4 * (w : ℝ)) ⊆ (site.chart (owner i.val)).target :=
    (hinner i).trans inter_subset_right
  have hExtraClosed (a : Fin wt_std.count) :
      IsClosed ((installed.chart (cover_std.source a)).symm '' (cover_std.body a ∪ extraBody a)) := by
    rw [hChartEq (cover_std.source a), Set.image_union]
    refine IsClosed.union (cover_std.closed a) ?_
    have hSrcEq : cover_std.source a = owner (room a).val :=
      ((layout_std.1 a).2.1.symm.trans (layout_std.2 a).1)
    rw [hSrcEq]
    have hComp : IsCompact ((site.chart (owner (room a).val)).symm '' extraBody a) :=
      (hExtraComp a).image_of_continuousOn
        ((site.chart (owner (room a).val)).symm.continuousOn.mono ((hExtraIn4 a).trans (hBuf4 (room a))))
    exact hComp.isClosed
  let cover_en : MixedPrimaryCover installed ⟨wt_std, lab_tgt⟩ :=
    { source := cover_std.source
      body := fun a => cover_std.body a ∪ extraBody a
      primary := prim
      closed := hExtraClosed
      realBody := fun a => by
        rw [hChartEq (cover_std.source a)]
        exact (cover_std.realBody a).trans (Set.image_mono subset_union_left)
      imagBody := fun a => by
        rw [hChartEq (cover_std.source a)]
        exact (cover_std.imagBody a).trans (Set.image_mono subset_union_left)
      label := fun a => Or.inl (hLabTgt a)
      countRate := (wt_std.count : ℝ≥0)
      loss := 0
      count := fun b z _ => by
        simp only [NNReal.coe_zero, neg_zero, Real.rpow_zero, mul_one, NNReal.coe_natCast]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin wt_std.count) }
  refine ⟨cover_en, ⟨fun a => ?_, fun a => ?_⟩, fun a => union_subset (hStdBall a) (hExtraBall a),
    fun _ => rfl, fun _ => rfl, fun _ => subset_union_right⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := layout_std.1 a
    refine ⟨h1, h2, h3, h4, union_subset h5 ?_⟩
    change extraBody a ⊆ (src a).body
    rw [(layout_std.2 a).2.1]
    exact (hExtraIn4 a).trans (closedBall_subset_closedBall (hWide (room a)))
  · obtain ⟨hSrc, hBody, hSupp⟩ := layout_std.2 a
    refine ⟨hSrc, hBody, ?_⟩
    change (src a).chart.symm '' (cover_std.body a ∪ extraBody a) ⊆ tsupport (E₀.amplitude R (room a))
    rw [Set.image_union]
    refine union_subset hSupp ?_
    have hTsuppEq : tsupport (E₀.amplitude R (room a)) =
        (site.chart (owner (room a).val)).symm '' closedBall (R (room a).val).center (4 * (w : ℝ)) := by
      rw [ReachedGaussianPartition.amplitude, materialSquareAmplitude_tsupport, hsupports (room a)]
      exact materialPhysicalBump_tsupport_eq (site.chart (owner (room a).val)) (R (room a).val).center
        ⟨(w : ℝ), hw⟩ (hBuf4 (room a))
    rw [hTsuppEq]
    change (site.chart (src a).source).symm '' extraBody a ⊆ _
    rw [hSrc]
    exact Set.image_mono (hExtraIn4 a)

end TransportCoverEnlargement

#print axioms materialPhysicalBump_tsupport_eq
#print axioms exists_reached_gaussian_partition_with_small_cover
#print axioms smallMaterialBump_partition_and_guard_prices
#print axioms enlarge_chargedBufferedCover_for_transport

end CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
