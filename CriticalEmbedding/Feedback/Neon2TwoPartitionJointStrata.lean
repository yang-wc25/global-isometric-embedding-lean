import CriticalEmbedding.Coefficients.NativeVisibleRadialMomentGrids

/-!
# Two-Partition Band-0 ⊕ Band-1 Joint LLL Packet Selection (`Neon2TwoPartitionJointLLL`)

Generalizes `OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets` from a single
Gaussian partition `(R, E₀, w)` (with `halo ≤ w`) to **TWO INDEPENDENT PARTITIONS**
`(R₀, E₀, w₀)` (Band 0, coarse flight `w₀ = 33 * h^(e/2 - e/640) / 128`, `step₀ = d₀ * h^par.β`)
⊕ `(R₁, E₁, w₁)` (Band 1, fine flight `w₁ = d₀ = √(h^e)`, `step₁ = d₁ * h^par.β = d₀ * h^(2*par.β)`)
sharing ONE `par : PhysicalFeedbackParameters n stage` and ONE `site`, with independent
`(degree₀, slots₀, reserve₀)` and `(degree₁, slots₁, reserve₁)`:

1. **Section 1 — Arbitrary-Halo Room & Lattice Count (`enlarged_cluster_grid_count_any_halo`)**:
   - Removes the `halo ≤ w` restriction of `ReachedGaussianPartition.enlarged_cluster_grid_count`!
   - Covers `closedBall (origin own) (halo + 16 * w)` with a cubic integer box of spacing
     `w / (n + 1)` (`primaryGridIntegerBox`) and applies `PhysicalBumps`'s pointwise overlap and
     `primary_grid_card_of_real_coordinate_bounds` inside each kept room, giving
     `((Fintype.card L * physicalMaterialOverlap M L * sheets * slots : ℕ) : ℝ) * (2 * (n + 1) * (halo / w + 16) + 5)^n * (2 * (16 * w / step) + 5)^n`.
   - At Band 1 (`w₁ = d₀`, `step₁ = d₀ * h^(2*par.β)`, `halo = span * d₀ * h^(-par.β)`), the `d₀`
     factors cancel identically: `O(h^(-n*β)) * O(h^(-2*n*β)) = O(h^(-3*n*β))`, matching the
     exact existing `par` gap `12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`!

2. **Section 2 — Two-Partition Joint Stratum LLL (`twoPartition_registered_visible_radial_moment_grids`)**:
   - Runs ONE joint conditioned-stratum LLL draw on the disjoint union `Key := Bank₀ ⊕ Bank₁`
     using `registered_quartic_test_prices` and `quartic_stratum_joint_avoidance` with
     `reserve := min reserve₀ reserve₁` and `cap := ⌈bound₀ + bound₁⌉₊`.

3. **Section 3 — Self-Contained Material-Center Determinant Conversion & Mixed Test Pricing**:
   - Clean namespace-local versions (`twoPartition_graph_to_material_grid_det_price`,
     `twoPartition_registered_material_moment_word_cost`, `twoPartition_charged_mixed_test_price`)
     directly in the `Coefficients/` cone (zero `CriticalEmbedding.lean` import, zero duplicate
     constants with `CriticalEmbedding.lean`).

4. **Section 4 — Main Two-Partition Packet Election (`exists_twoPartition_charged_mixed_grid_packets`)**:
   - Simultaneously elects `packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀`
     and `packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁` avoiding
     ALL ordinary ratio failures AND ALL Left-Left, Left-Right, and Right-Right mixed determinant
     sublevel events (`gain * h₀^par.detLoss < |det|`).

5. **Section 5 — Pre-State Sampling Entry (`exists_twoPartition_sampling_entry` & `calibrated_twoPartition_cluster_entry`)**:
   - Proves the exact LLL inequality `Real.exp 1 * (cost₁ / reserve + cost₂ / reserve^2) * (4 * 82 * cap^4 + 1) < 1`
     under the exact existing `par` gap, with zero modification to `par`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Arbitrary-Halo Room & Lattice Count (`enlarged_cluster_grid_count_any_halo`) -/

section ArbitraryHaloCount

private theorem active_grid_count_of_rooms {n : ℕ} {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    (closeIndex : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 5) ^ n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    have indexEq : index a.val = index b.val :=
      congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) => p.2) e
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e) indexEq))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => closeIndex a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

/-- **Arbitrary-Halo Cluster Grid Count (NO `halo ≤ w` required!)**:
Generalizes `ReachedGaussianPartition.enlarged_cluster_grid_count` to arbitrary `0 ≤ halo`
(in particular `halo > w₁` when Band 1 has `w₁ = d₀ < halo = span * d₀ * h^(-par.β)`!).
Covers `closedBall (origin own) (halo + 16 * w)` with a cubic integer box of spacing `w / (n + 1)`
and bounds the lattice sites inside each kept room by `active_grid_count_of_rooms` at radius
`16 * w / step`. -/
theorem enlarged_cluster_grid_count_any_halo
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀ x, E₀.width x ≤ 16 * w)
    (sheets slots : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : {s : ℝ // 0 < s}) (origin : L → E n) (halo : ℝ) (haloNN : 0 ≤ halo) :
    let labels := Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step × Fin slots
    let center := fun a : labels => physicalLatticeSite (step : ℝ) a.2.1.2.val
    let neighbors : Finset labels :=
      Finset.univ.filter (fun a => dist (center a) (origin (owner a.1.val)) ≤ halo)
    (neighbors.card : ℝ) ≤
      ((Fintype.card L * physicalMaterialOverlap (n := n) M L * sheets * slots : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / w + 16) + 5) ^ n *
        (2 * (16 * w / (step : ℝ)) + 5) ^ n := by
  classical
  intro labels center neighbors
  obtain ⟨hw, _, body, _, overlap, _, _⟩ := bumps
  let K := physicalMaterialOverlap (n := n) M L
  have hn1Pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let s : ℝ := w / ((n : ℝ) + 1)
  have hsPos : 0 < s := div_pos hw hn1Pos
  let mesh : {t : ℝ // 0 < t} := ⟨s, hsPos⟩
  let Rreal : ℝ := ((n : ℝ) + 1) * (halo / w + 16)
  have hRrealNN : 0 ≤ Rreal := by dsimp only [Rreal]; positivity
  let Rbox : ℕ := ⌈Rreal⌉₊
  let box : Finset (Fin n → ℤ) := primaryGridIntegerBox n Rbox
  let atTile (p : L × ↥box) : M :=
    (site.chart p.1).symm (nativeGridCenter (origin p.1) mesh p.2.val)
  let tiles (p : L × ↥box) : Finset ↥E₀.labels :=
    Finset.univ.filter fun i =>
      atTile p ∈ tsupport (materialPhysicalBump (site.chart (owner i.val)) (R i.val).center ⟨w, hw⟩)
  let kept : Finset ↥E₀.labels := Finset.univ.biUnion tiles
  let roomCapNat : ℕ := Fintype.card L * K * (2 * Rbox + 3) ^ n
  have hKeptCard : kept.card ≤ roomCapNat := by
    have h1 : kept.card ≤ (Finset.univ : Finset (L × ↥box)).card * K :=
      Finset.card_biUnion_le_card_mul _ _ _ fun p _ => overlap (atTile p)
    have h2 : (Finset.univ : Finset (L × ↥box)).card = Fintype.card L * (2 * Rbox + 3) ^ n := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, primaryGridIntegerBox_card]
    rw [h2] at h1
    dsimp only [roomCapNat]
    calc
      kept.card ≤ Fintype.card L * (2 * Rbox + 3) ^ n * K := h1
      _ = Fintype.card L * K * (2 * Rbox + 3) ^ n := by ring
  have hPresent (a : labels) (ha : a ∈ neighbors) : a.1 ∈ kept := by
    let i := a.1
    let own := owner i.val
    let c := (R i.val).center
    let o := origin own
    have hc : center a ∈ Metric.closedBall c (E₀.width i.val) :=
      (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp a.2.1.2.property
    have hDistCO : dist c o ≤ halo + 16 * w := by
      have h1 : dist c (center a) ≤ E₀.width i.val := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hc
      have h2 : dist (center a) o ≤ halo := (Finset.mem_filter.mp ha).2
      have h3 := widths i.val
      linarith only [dist_triangle c (center a) o, h1, h2, h3]
    let m : Fin n → ℤ := fun k => ⌊(c k - o k) / s⌋
    have hmInBox : m ∈ box := by
      apply Fintype.mem_piFinset.mpr
      intro k
      have hCoordAbs : |c k - o k| ≤ halo + 16 * w := by
        have hle := PiLp.norm_apply_le (c - o) k
        rw [Real.norm_eq_abs, ← dist_eq_norm] at hle
        exact hle.trans hDistCO
      have hDivAbs : |(c k - o k) / s| ≤ Rreal := by
        rw [abs_div, abs_of_pos hsPos]
        calc
          |c k - o k| / s ≤ (halo + 16 * w) / s := div_le_div_of_nonneg_right hCoordAbs hsPos.le
          _ = Rreal := by
            dsimp only [s, Rreal]
            field_simp [hw.ne', hn1Pos.ne']
      have hLeRbox : |(c k - o k) / s| ≤ (Rbox : ℝ) := hDivAbs.trans (Nat.le_ceil Rreal)
      have hBounds := abs_le.mp hLeRbox
      have hFl := Int.floor_le ((c k - o k) / s)
      have hCe := Int.lt_floor_add_one ((c k - o k) / s)
      apply Finset.mem_Icc.mpr
      constructor
      · have hReal : -((Rbox : ℝ)) - 1 ≤ (m k : ℝ) := by dsimp only [m]; linarith
        exact_mod_cast hReal
      · have hReal : (m k : ℝ) ≤ (Rbox : ℝ) + 1 := by dsimp only [m]; linarith
        exact_mod_cast hReal
    let z : E n := nativeGridCenter o mesh m
    have hDistZC : dist z c ≤ w := by
      rw [dist_eq_norm]
      have hSq : ‖z - c‖ ^ 2 ≤ w ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hEach (k : Fin n) : ((z - c) k) ^ 2 ≤ s ^ 2 := by
          have hDiff : (z - c) k = s * ((m k : ℝ) - (c k - o k) / s) := by
            change (o k + s * (m k : ℝ)) - c k = _
            field_simp [hsPos.ne']
            ring
          have hFl := Int.floor_le ((c k - o k) / s)
          have hCe := Int.lt_floor_add_one ((c k - o k) / s)
          have hUnit : |(m k : ℝ) - (c k - o k) / s| ≤ 1 :=
            abs_le.mpr ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
          have hAbs : |(z - c) k| ≤ s := by
            rw [hDiff, abs_mul, abs_of_pos hsPos]
            exact mul_le_of_le_one_right hsPos.le hUnit
          exact sq_le_sq.mpr (by rw [abs_of_pos hsPos]; exact hAbs)
        calc
          ∑ k : Fin n, ((z - c) k) ^ 2 ≤ ∑ _k : Fin n, s ^ 2 := Finset.sum_le_sum fun k _ => hEach k
          _ = (n : ℝ) * s ^ 2 := by simp
          _ ≤ ((n : ℝ) + 1) ^ 2 * s ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          _ = w ^ 2 := by
            dsimp only [s]
            field_simp [hn1Pos.ne']
      nlinarith [norm_nonneg (z - c), hw]
    let tile : L × ↥box := (own, ⟨m, hmInBox⟩)
    have hTarget : z ∈ (site.chart own).target :=
      (body i (Metric.mem_closedBall.mpr (by linarith only [hDistZC, hw] : dist z c ≤ 4 * w))).2
    have hOne : materialPhysicalBump (site.chart own) c ⟨w, hw⟩ (atTile tile) = 1 := by
      apply materialPhysicalBump_one _ _ _ ((site.chart own).map_target hTarget)
      change dist ((site.chart own) ((site.chart own).symm z)) c ≤ 2 * w
      rw [(site.chart own).right_inv hTarget]
      linarith only [hDistZC, hw]
    refine Finset.mem_biUnion.mpr ⟨tile, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact subset_tsupport _ (hOne.trans_ne one_ne_zero)
  let idx (a : labels) : Fin n → ℤ := -a.2.1.2.val
  have hInj : Injective (fun a : labels => (a.1, a.2.1.1.val, a.2.2.val, idx a)) := by
    rintro ⟨i, ⟨sh, m⟩, j⟩ ⟨i', ⟨sh', m'⟩, j'⟩ eqn
    have pair : i = i' := congrArg Prod.fst eqn
    subst i'
    have shEq : sh = sh' := Fin.ext (congrArg (fun p => p.2.1) eqn)
    have jEq : j = j' := Fin.ext (congrArg (fun p => p.2.2.1) eqn)
    have mEq : m = m' := Subtype.ext (neg_injective (congrArg (fun p => p.2.2.2) eqn))
    subst sh'; subst m'; subst j'; rfl
  let coord (i : ↥E₀.labels) (k : Fin n) : ℝ :=
    ((step : ℝ)⁻¹ • ((R i.val).center - (0 : E n))) k
  have hCount := active_grid_count_of_rooms neighbors kept Sigma.fst (fun a => a.2.1.1.val)
    (fun a => a.2.2.val) idx hInj roomCapNat sheets slots hKeptCard hPresent
    (fun a _ => a.2.1.1.isLt.trans_le (sheetBound a.1)) (fun a _ => a.2.2.isLt)
    coord (div_nonneg (by positivity : 0 ≤ 16 * w) step.property.le) (by
      intro a _ k
      apply primaryGrid_coordinate_bound (0 : E n) (R a.1.val).center step (idx a) _ k
      intro j
      rw [← show center a = nativeGridCenter (0 : E n) step (idx a) from
        physicalLatticeSite_original step _]
      have hc := (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp a.2.1.2.property
      have hDist : dist (center a) (R a.1.val).center ≤ 16 * w :=
        (Metric.mem_closedBall.mp hc).trans (widths a.1.val)
      have hNorm : ‖(R a.1.val).center - center a‖ ≤ 16 * w := by
        rw [← dist_eq_norm, dist_comm]; exact hDist
      calc
        |((R a.1.val).center - center a) j|
            ≤ ‖(R a.1.val).center - center a‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ((R a.1.val).center - center a) j
        _ ≤ 16 * w := hNorm
        _ = (step : ℝ) * (16 * w / (step : ℝ)) := by field_simp [step.property.ne'])
  have hRboxLe : (2 * (Rbox : ℝ) + 3) ^ n ≤ (2 * Rreal + 5) ^ n := by
    have hCeil : (Rbox : ℝ) ≤ Rreal + 1 := (Nat.ceil_lt_add_one hRrealNN).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hRoomCast : ((roomCapNat * sheets * slots : ℕ) : ℝ) ≤
      ((Fintype.card L * K * sheets * slots : ℕ) : ℝ) * (2 * Rreal + 5) ^ n := by
    dsimp only [roomCapNat]
    have hEq : ((Fintype.card L * K * (2 * Rbox + 3) ^ n * sheets * slots : ℕ) : ℝ) =
        ((Fintype.card L * K * sheets * slots : ℕ) : ℝ) * (2 * (Rbox : ℝ) + 3) ^ n := by
      push_cast; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hRboxLe (Nat.cast_nonneg _)
  have latticeNN : 0 ≤ (2 * (16 * w / (step : ℝ)) + 5) ^ n := by
    have hstep := step.property
    positivity
  simpa only [K, Rreal, mul_assoc] using
    hCount.trans (mul_le_mul_of_nonneg_right hRoomCast latticeNN)

end ArbitraryHaloCount

/-! ## Section 2: Two-Partition Disjoint-Union Joint LLL (`Bank₀ ⊕ Bank₁`) -/

section TwoPartitionJointStrata

/-- **Two-Partition Registered Radial Moment Subzones (Band 0 ⊕ Band 1)**:
Runs ONE joint conditioned-stratum LLL draw on the disjoint union `Key := Bank₀ ⊕ Bank₁`
of TWO INDEPENDENT Gaussian partitions `(R₀, E₀, w₀)` (requiring `halo ≤ w₀`) and
`(R₁, E₁, w₁)` (arbitrary `0 ≤ halo`, NO `halo ≤ w₁` needed!), with independent
`(degree₀, slots₀, sheets₀, reserve₀)` and `(degree₁, slots₁, sheets₁, reserve₁)`,
for ANY local subzone `zone a ⊆ parent a`, using `reserve := min reserve₀ reserve₁` and
`cap := ⌈bound₀ + bound₁⌉₊`. -/
theorem twoPartition_registered_radial_moment_subzones
    {n h₀ h₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type} {I : Type*}
    [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ} {owner₀ owner₁ : M → L}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) (Hh := H₀ (owner₀ xm)) site (owner₀ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₀ xm)
    (E₀ : ReachedGaussianPartition (H := H₀) (owner := owner₀)
      (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) (Hh := H₁ (owner₁ xm)) site (owner₁ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition (H := H₁) (owner := owner₁)
      (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁)
    (w₀ : ℝ) (bumps₀ : ReachedGaussianPartition.PhysicalBumps (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
      (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
    (w₁ : ℝ) (bumps₁ : ReachedGaussianPartition.PhysicalBumps (H := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
      (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (degree₀ slots₀ sheets₀ : ℕ) (reserve₀ : ℝ≥0)
    (degree₁ slots₁ sheets₁ : ℕ) (reserve₁ : ℝ≥0)
    (sheetBound₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (sheetBound₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (pos₀ : 0 < reserve₀) (pos₁ : 0 < reserve₁)
    (strata₀ : ∀ i : ↥E₀.labels, RadialMomentStrata (arity₀ i) degree₀ slots₀ reserve₀)
    (strata₁ : ∀ i : ↥E₁.labels, RadialMomentStrata (arity₁ i) degree₁ slots₁ reserve₁) :
    let grid₀ : ↥E₀.labels → Type := fun i =>
      ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ i step₀
    let grid₁ : ↥E₁.labels → Type := fun i =>
      ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ i step₁
    let Sites₀ := Σ i : ↥E₀.labels, grid₀ i
    let Sites₁ := Σ i : ↥E₁.labels, grid₁ i
    let Bank₀ := Σ i : ↥E₀.labels, grid₀ i × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, grid₁ i × Fin slots₁
    let Key := Bank₀ ⊕ Bank₁
    let arityAt : Key → (Σ k : ℕ, Fin k → ℕ) := Sum.elim
      (fun a : Bank₀ => ⟨_, arity₀ a.1⟩) (fun b : Bank₁ => ⟨_, arity₁ b.1⟩)
    let Θ : Key → Type _ := fun a => ↥(radialMomentBody (arityAt a).2)
    let μ : ∀ a : Key, Measure (Θ a) := fun a => radialMomentHaar (arityAt a).2
    let roomCap₀ := materialClusterRoomPrice (n := n) M L
    let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
    let centers : Key → E n := Sum.elim
      (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
    let owner : Key → L := Sum.elim (fun a => owner₀ a.1.val) (fun b => owner₁ b.1.val)
    let reserve : ℝ≥0 := min reserve₀ reserve₁
    ∀ (origin : Key → L → E n) (halo : ℝ), 0 ≤ halo → halo ≤ w₀ →
    let parent := fun a : Key =>
      Finset.univ.filter (fun b : Key => dist (centers b) (origin a (owner b)) ≤ halo)
    ∀ (zone : Key → Finset Key), (∀ a, zone a ⊆ parent a) →
    let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
    let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
      (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
      (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
    let cap := ⌈bound₀ + bound₁⌉₊
    ∀ (basis : QuarticStratumTest Key → I → StrongDual ℝ (E n))
      (rows : QuarticStratumTest Key → I → S)
      (ratio : ∀ a, Θ a → ℝ)
      (freq : ∀ e : QuarticStratumTest Key, ∀ a, Θ a → StrongDual ℝ (E n))
      (wave : Key → ℝ) (fast : QuarticStratumTest Key → ℝ)
      (ordinary mixed : ℝ) (one two : ℝ≥0),
      (∀ e a, Measurable (freq e a)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ordinary) ≤ one) →
      (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
        let e : QuarticStratumTest Key := (some s, l)
        let m := quarticOccurrenceWord s l
        let c := fun i => (m i : ℝ) * (fast e / wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
          ((μ a).prod (μ b)).real {x : Θ a × Θ b |
            |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (shift + c a • freq e a x.1 + c b • freq e b x.2)).det| ≤ mixed} ≤ two) →
      Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
        ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
      ∃ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
        (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
        let draw : ∀ a : Key, Θ a := Sum.rec (motive := fun k => Θ k)
          (fun a : Bank₀ => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2)
          (fun b : Bank₁ => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2)
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ordinary) ∧
        (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
          let e : QuarticStratumTest Key := (some s, l)
          let m := quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det|) ∧
        ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 →
          (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
          ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key, quarticOccurrenceWord s l = m ∧
            let e : QuarticStratumTest Key := (some s, l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
  classical
  intro grid₀ grid₁ Sites₀ Sites₁ Bank₀ Bank₁ Key arityAt Θ μ roomCap₀ roomBase₁ centers owner reserve
    origin halo haloNN haloSmall₀ parent zone hSub bound₀ bound₁ cap basis rows ratio freq wave fast
    ordinary mixed one two freqMeas ordPaid mixedPaid numeric
  have hResPos : 0 < reserve := lt_min pos₀ pos₁
  choose U₀ lower₀ correct₀ using strata₀
  choose U₁ lower₁ correct₁ using strata₁
  let windows : ∀ a : Key, Set (Θ a) := Sum.rec (motive := fun k => Set (Θ k))
    (fun a : Bank₀ => U₀ a.1 a.2.2)
    (fun b : Bank₁ => U₁ b.1 b.2.2)
  have hWinOpen (a : Key) : IsOpen (windows a) := by
    cases a with
    | inl a => exact (lower₀ a.1 a.2.2).1
    | inr b => exact (lower₁ b.1 b.2.2).1
  have hFloor (a : Key) : (reserve : ℝ≥0∞) ≤ μ a (windows a) := by
    cases a with
    | inl a =>
      have h0 : (reserve₀ : ℝ≥0∞) ≤ μ (.inl a) (windows (.inl a)) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using! (lower₀ a.1 a.2.2).2
      exact (ENNReal.coe_le_coe.mpr (min_le_left reserve₀ reserve₁)).trans h0
    | inr b =>
      have h1 : (reserve₁ : ℝ≥0∞) ≤ μ (.inr b) (windows (.inr b)) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using! (lower₁ b.1 b.2.2).2
      exact (ENNReal.coe_le_coe.mpr (min_le_right reserve₀ reserve₁)).trans h1
  have hPosMass (a : Key) : 0 < μ a (windows a) :=
    (show (0 : ℝ≥0∞) < reserve by exact_mod_cast hResPos).trans_le (hFloor a)
  letI (a : Key) : IsFiniteMeasure (μ a) := by
    letI (k : ℕ) : (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
      nativeMark_volume_haar k
    letI (j : Fin (arityAt a).1) :
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 ((arityAt a).2 j)))).IsAddHaarMeasure :=
      nativeRadialLaw_haar _
    exact (compactMaterialHaar_spec _ _ (radial_moment_body_geometry (arityAt a).2).1).1
  let law (a : Key) : Measure ↥(windows a) :=
    radialMomentStratumLaw (arityAt a).2 (windows a)
  letI (a : Key) : IsProbabilityMeasure (law a) :=
    radialMomentStratumLaw_probability (arityAt a).2 (windows a) (hWinOpen a) (hPosMass a)
  have hCapBound (a : Key) : (parent a).card ≤ cap := by
    let z₀ : Finset Bank₀ := Finset.univ.filter fun b => Sum.inl b ∈ parent a
    let z₁ : Finset Bank₁ := Finset.univ.filter fun b => Sum.inr b ∈ parent a
    let iL : Bank₀ ↪ Key := ⟨Sum.inl, Sum.inl_injective⟩
    let iR : Bank₁ ↪ Key := ⟨Sum.inr, Sum.inr_injective⟩
    have hEq : parent a = z₀.map iL ∪ z₁.map iR := by
      ext x
      cases x with
      | inl b => simp [z₀, iL, iR]
      | inr b => simp [z₁, iL, iR]
    have hDisj : Disjoint (z₀.map iL) (z₁.map iR) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      simp only [Finset.mem_map, iL, iR, Function.Embedding.coeFn_mk] at hxL hxR
      rcases hxL with ⟨b, _, rfl⟩
      rcases hxR with ⟨c, _, hc⟩
      cases hc
    have hCard0 : (z₀.card : ℝ) ≤ bound₀ := by
      have hz0Eq : z₀ = Finset.univ.filter (fun b : Bank₀ =>
          dist (physicalLatticeSite (step₀ : ℝ) b.2.1.2.val) (origin a (owner₀ b.1.val)) ≤ halo) := by
        ext b
        simp [z₀, parent, centers, owner]
      rw [hz0Eq]
      exact ReachedGaussianPartition.enlarged_cluster_grid_count (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ w₀ bumps₀ widths₀ sheets₀ slots₀ sheetBound₀
        step₀ (origin a) halo haloNN haloSmall₀
    have hCard1 : (z₁.card : ℝ) ≤ bound₁ := by
      have hz1Eq : z₁ = Finset.univ.filter (fun b : Bank₁ =>
          dist (physicalLatticeSite (step₁ : ℝ) b.2.1.2.val) (origin a (owner₁ b.1.val)) ≤ halo) := by
        ext b
        simp [z₁, parent, centers, owner]
      rw [hz1Eq]
      exact enlarged_cluster_grid_count_any_halo (Hh := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
        (laws := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (bodies := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ w₁ bumps₁ widths₁ sheets₁ slots₁ sheetBound₁
        step₁ (origin a) halo haloNN
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      ((parent a).card : ℝ) = (z₀.card : ℝ) + (z₁.card : ℝ) := by
        rw [hEq, Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_map, Nat.cast_add]
      _ ≤ bound₀ + bound₁ := add_le_add hCard0 hCard1
      _ ≤ (cap : ℝ) := Nat.le_ceil _
  let tests := registeredClusterTests zone
  let bad := fun e : QuarticStratumTest Key =>
    (fun x : (j : Fin 4) → ↥(windows (e.2 j)) => fun j => (x j).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e
        (fun a => toMeasurable (μ a) (spectralFailure (ratio a) ordinary))
  have hWithin : ∀ e ∈ tests, ∀ j k, e.2 k ∈ parent (e.2 j) := fun e he j k =>
    hSub _ ((Finset.mem_filter.mp he).2.1 j k)
  have prices := registered_quartic_test_prices Θ μ windows (fun a => (hWinOpen a).measurableSet)
    reserve hResPos hFloor tensor basis rows ratio freq wave fast ordinary mixed zone
    freqMeas one two ordPaid mixedPaid
  obtain ⟨pick, avoid⟩ := quartic_stratum_joint_avoidance (fun a : Key => ↥(windows a)) law
    tests parent hWithin cap hCapBound bad (fun e _ => prices.1 e)
    ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) prices.2 numeric
  have hSolve₀ (v : Sites₀) :
      ∃ Q : RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀,
        Q.rule.node = (fun j => (pick (.inl ⟨v.1, v.2, j⟩)).val) :=
    correct₀ v.1 _ (fun j => (pick (.inl ⟨v.1, v.2, j⟩)).property)
  have hSolve₁ (v : Sites₁) :
      ∃ Q : RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁,
        Q.rule.node = (fun j => (pick (.inr ⟨v.1, v.2, j⟩)).val) :=
    correct₁ v.1 _ (fun j => (pick (.inr ⟨v.1, v.2, j⟩)).property)
  choose packets₀ pts₀ using hSolve₀
  choose packets₁ pts₁ using hSolve₁
  refine ⟨packets₀, packets₁, ?_⟩
  intro draw
  have hSame (a : Key) : draw a = (pick a).val := by
    cases a with
    | inl a => exact congrFun (pts₀ ⟨a.1, a.2.1⟩) a.2.2
    | inr b => exact congrFun (pts₁ ⟨b.1, b.2.1⟩) b.2.2
  have hPassed (s : Fin 4 → Fin 3) (l : Fin 4 → Key) (tested : (some s, l) ∈ tests) :
      let e : QuarticStratumTest Key := (some s, l)
      let m := quarticOccurrenceWord s l
      mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
    intro e m
    apply lt_of_not_ge
    intro failure
    apply avoid e tested
    apply (registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ordinary mixed s l
      (fun a => (pick a).val)).mpr
    refine ⟨(Finset.mem_filter.mp tested).2.2, ?_⟩
    simpa only [hSame] using failure
  refine ⟨?_, hPassed, ?_⟩
  · intro a self failure
    let e : QuarticStratumTest Key := (none, fun _ => a)
    have tested : e ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fun _ _ => self), fun _ => rfl⟩
    exact avoid e tested ((subset_toMeasurable _ _) (by simpa only [hSame] using failure))
  · intro m multiple mass nearby
    obtain ⟨s, l, contained, eqn, _⟩ := registeredClusterTests_complete zone m multiple mass nearby
    exact ⟨s, l, eqn, by simpa only [eqn] using hPassed s l contained⟩

/-- **Two-Partition Registered Visible Radial Moment Grids (Band 0 ⊕ Band 1)**:
Specialization of `twoPartition_registered_radial_moment_subzones` to the visible cluster zone
`chargedVisibleClusterZone`. -/
theorem twoPartition_registered_visible_radial_moment_grids
    {n h₀ h₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type} {I : Type*}
    [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ} {owner₀ owner₁ : M → L}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) (Hh := H₀ (owner₀ xm)) site (owner₀ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₀ xm)
    (E₀ : ReachedGaussianPartition (H := H₀) (owner := owner₀)
      (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) (Hh := H₁ (owner₁ xm)) site (owner₁ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition (H := H₁) (owner := owner₁)
      (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁)
    (w₀ : ℝ) (bumps₀ : ReachedGaussianPartition.PhysicalBumps (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
      (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
    (w₁ : ℝ) (bumps₁ : ReachedGaussianPartition.PhysicalBumps (H := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
      (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (degree₀ slots₀ sheets₀ : ℕ) (reserve₀ : ℝ≥0)
    (degree₁ slots₁ sheets₁ : ℕ) (reserve₁ : ℝ≥0)
    (sheetBound₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (sheetBound₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (pos₀ : 0 < reserve₀) (pos₁ : 0 < reserve₁)
    (strata₀ : ∀ i : ↥E₀.labels, RadialMomentStrata (arity₀ i) degree₀ slots₀ reserve₀)
    (strata₁ : ∀ i : ↥E₁.labels, RadialMomentStrata (arity₁ i) degree₁ slots₁ reserve₁) :
    let grid₀ : ↥E₀.labels → Type := fun i =>
      ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ i step₀
    let grid₁ : ↥E₁.labels → Type := fun i =>
      ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ i step₁
    let Sites₀ := Σ i : ↥E₀.labels, grid₀ i
    let Sites₁ := Σ i : ↥E₁.labels, grid₁ i
    let Bank₀ := Σ i : ↥E₀.labels, grid₀ i × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, grid₁ i × Fin slots₁
    let Key := Bank₀ ⊕ Bank₁
    let arityAt : Key → (Σ k : ℕ, Fin k → ℕ) := Sum.elim
      (fun a : Bank₀ => ⟨_, arity₀ a.1⟩) (fun b : Bank₁ => ⟨_, arity₁ b.1⟩)
    let Θ : Key → Type _ := fun a => ↥(radialMomentBody (arityAt a).2)
    let μ : ∀ a : Key, Measure (Θ a) := fun a => radialMomentHaar (arityAt a).2
    let roomCap₀ := materialClusterRoomPrice (n := n) M L
    let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
    let centers : Key → E n := Sum.elim
      (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
    let owner : Key → L := Sum.elim (fun a => owner₀ a.1.val) (fun b => owner₁ b.1.val)
    let window : Key → Set (E n) := Sum.elim
      (fun a => (R₀ a.1.val).packet.window)
      (fun b => (R₁ b.1.val).packet.window)
    let reserve : ℝ≥0 := min reserve₀ reserve₁
    ∀ (halo : ℝ), 0 ≤ halo → halo ≤ w₀ →
    let zone := chargedVisibleClusterZone site.chart owner centers window halo
    let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
    let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
      (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
      (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
    let cap := ⌈bound₀ + bound₁⌉₊
    ∀ (basis : QuarticStratumTest Key → I → StrongDual ℝ (E n))
      (rows : QuarticStratumTest Key → I → S)
      (ratio : ∀ a, Θ a → ℝ)
      (freq : ∀ e : QuarticStratumTest Key, ∀ a, Θ a → StrongDual ℝ (E n))
      (wave : Key → ℝ) (fast : QuarticStratumTest Key → ℝ)
      (ordinary mixed : ℝ) (one two : ℝ≥0),
      (∀ e a, Measurable (freq e a)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ordinary) ≤ one) →
      (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
        let e : QuarticStratumTest Key := (some s, l)
        let m := quarticOccurrenceWord s l
        let c := fun i => (m i : ℝ) * (fast e / wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
          ((μ a).prod (μ b)).real {x : Θ a × Θ b |
            |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (shift + c a • freq e a x.1 + c b • freq e b x.2)).det| ≤ mixed} ≤ two) →
      Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
        ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
      ∃ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
        (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
        let draw : ∀ a : Key, Θ a := Sum.rec (motive := fun k => Θ k)
          (fun a : Bank₀ => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2)
          (fun b : Bank₁ => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2)
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ordinary) ∧
        (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
          let e : QuarticStratumTest Key := (some s, l)
          let m := quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det|) ∧
        ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 →
          (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
          ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key, quarticOccurrenceWord s l = m ∧
            let e : QuarticStratumTest Key := (some s, l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
  classical
  intro grid₀ grid₁ Sites₀ Sites₁ Bank₀ Bank₁ Key arityAt Θ μ roomCap₀ roomBase₁ centers owner window reserve
    halo haloNN haloSmall₀ zone
  let origin (a : Key) (l : L) : E n := site.chart l ((site.chart (owner a)).symm (centers a))
  exact twoPartition_registered_radial_moment_subzones R₀ E₀ R₁ E₁
    w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁
    degree₀ slots₀ sheets₀ reserve₀ degree₁ slots₁ sheets₁ reserve₁
    sheetBound₀ sheetBound₁ arity₀ arity₁ pos₀ pos₁ strata₀ strata₁
    origin halo haloNN haloSmall₀ zone fun a b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩

end TwoPartitionJointStrata


end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
