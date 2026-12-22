import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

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
set_option maxHeartbeats 2400000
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
    (near : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 5) ^ n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e) (congrArg Prod.snd e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => near a.val a.property k)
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
            ≤ ‖(R a.1.val).center - center a‖ := PiLp.norm_apply_le _ _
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
  exact hCount.trans (mul_le_mul_of_nonneg_right hRoomCast (by positivity))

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
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) (Hh := H₁ (owner₁ xm)) site (owner₁ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
    (w₁ : ℝ) (bumps₁ : E₁.PhysicalBumps R₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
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
    let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
    let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
    let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
    let Key := Bank₀ ⊕ Bank₁
    let Θ : Key → Type _ := fun a => match a with
      | .inl a => radialMomentBody (arity₀ a.1)
      | .inr b => radialMomentBody (arity₁ b.1)
    let μ : ∀ a : Key, Measure (Θ a) := fun a => match a with
      | .inl a => radialMomentHaar (arity₀ a.1)
      | .inr b => radialMomentHaar (arity₁ b.1)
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
        let draw : ∀ a : Key, Θ a := fun a => match a with
          | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
          | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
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
  intro Sites₀ Sites₁ Bank₀ Bank₁ Key Θ μ roomCap₀ roomBase₁ centers owner reserve
    origin halo haloNN haloSmall₀ parent zone hSub bound₀ bound₁ cap basis rows ratio freq wave fast
    ordinary mixed one two freqMeas ordPaid mixedPaid numeric
  have hResPos : 0 < reserve := lt_min pos₀ pos₁
  choose U₀ lower₀ correct₀ using strata₀
  choose U₁ lower₁ correct₁ using strata₁
  let windows : ∀ a : Key, Set (Θ a) := fun a => match a with
    | .inl a => U₀ a.1 a.2.2
    | .inr b => U₁ b.1 b.2.2
  have hWinOpen (a : Key) : IsOpen (windows a) := by
    cases a with
    | inl a => exact (lower₀ a.1 a.2.2).1
    | inr b => exact (lower₁ b.1 b.2.2).1
  have hFloor (a : Key) : (reserve : ℝ≥0∞) ≤ μ a (windows a) := by
    cases a with
    | inl a =>
      have h0 : (reserve₀ : ℝ≥0∞) ≤ μ (.inl a) (windows (.inl a)) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using (lower₀ a.1 a.2.2).2
      exact (ENNReal.coe_le_coe.mpr (min_le_left reserve₀ reserve₁)).trans h0
    | inr b =>
      have h1 : (reserve₁ : ℝ≥0∞) ≤ μ (.inr b) (windows (.inr b)) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using (lower₁ b.1 b.2.2).2
      exact (ENNReal.coe_le_coe.mpr (min_le_right reserve₀ reserve₁)).trans h1
  have hPosMass (a : Key) : 0 < μ a (windows a) :=
    (show (0 : ℝ≥0∞) < reserve by exact_mod_cast hResPos).trans_le (hFloor a)
  letI (a : Key) : IsFiniteMeasure (μ a) := by
    cases a with
    | inl a =>
      exact (compactMaterialHaar_spec _ _
        (isCompact_univ_pi fun j =>
          nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity₀ a.1 j)))).1
    | inr b =>
      exact (compactMaterialHaar_spec _ _
        (isCompact_univ_pi fun j =>
          nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity₁ b.1 j)))).1
  let law (a : Key) : Measure ↥(windows a) :=
    samplingProbability ((μ a).comap ((↑) : windows a → Θ a))
  letI (a : Key) : IsProbabilityMeasure (law a) := by
    cases a with
    | inl a =>
      exact radialMomentStratumLaw_probability (arity₀ a.1) (U₀ a.1 a.2.2)
        (hWinOpen (.inl a)) (hPosMass (.inl a))
    | inr b =>
      exact radialMomentStratumLaw_probability (arity₁ b.1) (U₁ b.1 b.2.2)
        (hWinOpen (.inr b)) (hPosMass (.inr b))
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
      exact E₀.enlarged_cluster_grid_count R₀ w₀ bumps₀ widths₀ sheets₀ slots₀ sheetBound₀
        step₀ (origin a) halo haloNN haloSmall₀
    have hCard1 : (z₁.card : ℝ) ≤ bound₁ := by
      have hz1Eq : z₁ = Finset.univ.filter (fun b : Bank₁ =>
          dist (physicalLatticeSite (step₁ : ℝ) b.2.1.2.val) (origin a (owner₁ b.1.val)) ≤ halo) := by
        ext b
        simp [z₁, parent, centers, owner]
      rw [hz1Eq]
      exact enlarged_cluster_grid_count_any_halo R₁ E₁ w₁ bumps₁ widths₁ sheets₁ slots₁ sheetBound₁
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
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) (Hh := H₁ (owner₁ xm)) site (owner₁ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
    (w₁ : ℝ) (bumps₁ : E₁.PhysicalBumps R₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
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
    let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
    let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
    let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
    let Key := Bank₀ ⊕ Bank₁
    let Θ : Key → Type _ := fun a => match a with
      | .inl a => radialMomentBody (arity₀ a.1)
      | .inr b => radialMomentBody (arity₁ b.1)
    let μ : ∀ a : Key, Measure (Θ a) := fun a => match a with
      | .inl a => radialMomentHaar (arity₀ a.1)
      | .inr b => radialMomentHaar (arity₁ b.1)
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
        let draw : ∀ a : Key, Θ a := fun a => match a with
          | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
          | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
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
  intro Sites₀ Sites₁ Bank₀ Bank₁ Key Θ μ roomCap₀ roomBase₁ centers owner window reserve
    halo haloNN haloSmall₀ zone
  let origin (a : Key) (l : L) : E n := site.chart l ((site.chart (owner a)).symm (centers a))
  exact twoPartition_registered_radial_moment_subzones R₀ E₀ R₁ E₁
    w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁
    degree₀ slots₀ sheets₀ reserve₀ degree₁ slots₁ sheets₁ reserve₁
    sheetBound₀ sheetBound₁ arity₀ arity₁ pos₀ pos₁ strata₀ strata₁
    origin halo haloNN haloSmall₀ zone fun a b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩

end TwoPartitionJointStrata

/-! ## Section 3: Self-Contained Material-Center Determinant Conversion & Mixed Test Pricing -/

section MaterialCenterPricing

private theorem twoPartition_graph_to_material_grid_det_price
    {n q : ℕ} {S : Type} {F Idx : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker) (window : Set (S →L[ℝ] CriticalEmbedding.E q))
    (compact : IsCompact window) (pivots : ∀ B ∈ window, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ B ∈ window, ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l => rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let rows := fun (B : S →L[ℝ] CriticalEmbedding.E q) (i : Idx) =>
    rankQKernelGraph base B (registeredRows i)
  have reg : ContinuousOn (fun B => ‖rows B‖) window := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro l B hB
    have inv := ((pivots B hB).contDiffAt_map_inverse (n := ∞)).comp B
      (rankQBlockA_contDiff base).contDiffAt
    have smooth : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (smooth.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound, hbound⟩ := compact.bddAbove_image reg
  let bound₊ := max 0 bound
  let A := fun (v : Idx → F) =>
    (fun i k => (basis.coord k).toContinuousLinearMap (v i) : Matrix Idx Idx ℝ)
  let T : Matrix Idx Idx ℝ := fun k l => dual.repr (registeredDual l) k
  have continuousPrice : Continuous (fun v : Idx → F => |(A v).det * T.det|) := by
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    simp only [A, Matrix.det_apply']
    fun_prop
  obtain ⟨price, cap⟩ := (isCompact_closedBall (0 : Idx → F) bound₊).bddAbove_image
    continuousPrice.continuousOn
  refine ⟨max 1 price, le_max_left _ _, ?_⟩
  intro B hB frame ξ
  have orth : base.rangeᗮ = ⊥ := by simp [show base.range = ⊤ from LinearMap.range_eq_top.mpr onto]
  have inKernel (l : Idx) : rows B l ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B (pivots B hB) (registeredRows l)).mpr
    apply Subtype.ext
    have vanishes := orth.le (rankQSchur base B (registeredRows l)).property
    simpa using vanishes
  let coords := fun l => frame ⟨rows B l, inKernel l⟩
  have actualNorm : ‖rows B‖ ≤ bound₊ := (hbound ⟨B, hB, rfl⟩).trans (le_max_right _ _)
  have close : coords ∈ Metric.closedBall (0 : Idx → F) bound₊ := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 bound)]
    intro l
    change ‖frame ⟨rows B l, inKernel l⟩‖ ≤ _
    rw [frame.norm_map]
    exact (norm_le_pi_norm (rows B) l).trans actualNorm
  let cols := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have repr (l : Idx) : rows B l = ∑ k, A coords l k • (frame.symm (basis k) : S) := by
    have exp := congrArg cols (basis.sum_repr (coords l)).symm
    have ret : cols (coords l) = rows B l :=
      congrArg (fun x : B.ker => (x : S)) (frame.symm_apply_apply ⟨rows B l, inKernel l⟩)
    rw [ret, map_sum] at exp
    simpa only [A, map_smul] using exp
  have dualRepr (l : Idx) : registeredDual l = ∑ k, T k l • dual k := (dual.sum_repr _).symm
  have det := nativeRegisteredPencilMatrix_change j dual registeredDual
    (fun l => (frame.symm (basis l) : S)) (rows B) (A coords) T repr dualRepr ξ
  rw [materialGridCenterMatrix_registered]
  change |(nativeRegisteredPencilMatrix j registeredDual (rows B) ξ).det| ≤ _
  rw [det, abs_mul]
  exact mul_le_mul_of_nonneg_right ((cap ⟨coords, close, rfl⟩).trans (le_max_right _ _)) (abs_nonneg _)

private theorem twoPartition_graph_tube_det_price
    {n q : ℕ} {S : Type} {F Idx : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker)
    (nominal shell : Set (S →L[ℝ] CriticalEmbedding.E q)) (small : nominal ⊆ shell)
    (compact : IsCompact shell) (radius : ℝ) (positive : 0 < radius)
    (pivots : ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a radius, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a (radius / 2),
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l => rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  have compactNominal : IsCompact (closure nominal) :=
    compact.of_isClosed_subset isClosed_closure (closure_minimal small compact.isClosed)
  let balls := fun a : nominal => Metric.ball a.val (radius / 2)
  have covers : closure nominal ⊆ ⋃ a : nominal, balls a := by
    intro y hy
    obtain ⟨a, ha, nearby⟩ := Metric.mem_closure_iff.mp hy (radius / 2) (half_pos positive)
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, by simpa only [balls, Metric.mem_ball, dist_comm] using nearby⟩
  obtain ⟨centers, covered⟩ := compactNominal.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) covers
  have pay (a : nominal) := twoPartition_graph_to_material_grid_det_price j dual registeredDual basis
    base onto registeredRows (Metric.closedBall a.val radius) (isCompact_closedBall _ _)
    (pivots a.val a.property)
  choose cost one convertRows using pay
  let fee := 1 + ∑ a ∈ centers, cost a
  have nonnegative : 0 ≤ ∑ a ∈ centers, cost a := Finset.sum_nonneg fun a _ => zero_le_one.trans (one a)
  refine ⟨fee, by dsimp only [fee]; linarith only [nonnegative], ?_⟩
  intro a ha B hB frame ξ
  obtain ⟨c, hc, ac⟩ := mem_iUnion₂.mp (covered (subset_closure ha))
  have full : B ∈ Metric.closedBall c.val radius := by
    change dist B c.val ≤ radius
    have d₁ : dist B a ≤ radius / 2 := hB
    have d₂ : dist a c.val < radius / 2 := ac
    linarith only [dist_triangle B a c.val, d₁, d₂]
  have cap : cost c ≤ fee := by
    have sub := Finset.single_le_sum (s := centers) (f := cost) (fun p _ => zero_le_one.trans (one p)) hc
    dsimp only [fee]
    linarith only [sub]
  exact (convertRows c B full frame ξ).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

private theorem twoPartition_registered_material_center_price
    {n : ℕ} {M : Type u} {S : Type} {A F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p - n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ (E n)}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k + 1) × CriticalEmbedding.E p)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k + 1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B - outputOrbitShape (i.shape packet) z‖ ≤ r / 2 →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l => rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z => C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N := CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a r) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z, hz, rfl⟩ := ha
    obtain ⟨_, _, _, _, _, _, pivot⟩ := windows cell
    exact (pivot (z.val, (B, jet z.val)) ⟨z, hz, by simp [T.positive.le],
      by simpa only [Metric.mem_closedBall, dist_eq_norm, C] using close, by simp [T.positive.le]⟩).1
  obtain ⟨fee, one, bound⟩ := twoPartition_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact r T.positive guards
  exact ⟨fee, one, fun z hz B close => bound (C z.val) ⟨z, hz, rfl⟩ B
    (by simpa only [Metric.mem_closedBall, dist_eq_norm, C] using close)⟩

private theorem twoPartition_nominal_onto_of_live_kernel
    {S : Type} {F Idx : Type*} {h : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype Idx]
    {base B : S →L[ℝ] CriticalEmbedding.E h}
    (nominal : Basis Idx ℝ base.ker) (fixed : Basis Idx ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (onto : Function.Surjective B) : Function.Surjective base := by
  have nullity : Module.finrank ℝ base.ker = Module.finrank ℝ B.ker :=
    (Module.finrank_eq_card_basis nominal).trans
      ((Module.finrank_eq_card_basis fixed).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have nominalRank := base.toLinearMap.finrank_range_add_finrank_ker
  have liveRank := B.toLinearMap.finrank_range_add_finrank_ker
  have full : B.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full, finrank_top] at liveRank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

private theorem twoPartition_four_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) =>
    if letters i = a then (quarticOccurrenceSign (sign i) : ℝ) else 0
  have evaluate (a : Letter) : (word a : ℝ) = ∑ i : Fin 4, term a i := by
    simp only [word, quarticOccurrenceWord, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Int.cast_sum, term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑ a ∈ word.support, |term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i) : ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) : |term a i| =
        if letters i = a then |(quarticOccurrenceSign (sign i) : ℝ)| else 0 := by
      by_cases same : letters i = a <;> simp [term, same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a ∈ word.support, ∑ i : Fin 4, |term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4, ∑ a ∈ word.support, |term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => each i
    _ = 4 := by norm_num

/-- Half-radius restriction of `OriginalTerminalTemplates` (namespace-local copy avoiding duplicate
declaration conflicts with `CriticalEmbedding.lean`). -/
def twoPartitionHalfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (positive : 0 < r) :
    OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) (r / 2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room => (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room =>
    (book.template i side room).smaller (r / 2) (half_pos positive) (half_le_self positive.le)

/-- Physical sheet frequency reading from the full cubature node (namespace-local copy). -/
def twoPartitionMomentFrequency
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    {i : L} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) radius xm}
    {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : E n)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1)
    (node : radialMomentBody arity) : StrongDual ℝ (E n) :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark, reading.frozen.action) z₀
  (1 + radius * (u.2 + 1 / 2)) • reading.live.directionAt (book := cbk) jet radius u.1

theorem twoPartitionMomentFrequency_measurable
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    {i : L} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) radius xm}
    {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : E n) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1) :
    Measurable (twoPartitionMomentFrequency reading z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

/-- Isometric trivialization of the live kernel at a window point (namespace-local copy). -/
def twoPartitionActualKernelCoords
    {n h : ℕ} {M : Type u} {S : Type} {K : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F₁ : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ₁ : ℝ}
    {N₁ : NormalMeanChart S h F₁ e σ₁} {y : E n}
    {ν : K → ∀ k, Measure (NativeMarkSource 96 k)}
    {sets : K → ∀ k, Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom ν sets N₁ y) (z₀ : E n) (hz : z₀ ∈ P.window) :
    (N₁.row z₀).ker ≃ₗᵢ[ℝ] E n :=
  let dim : Module.finrank ℝ (N₁.row z₀).ker = n :=
    (P.menu z₀ hz).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  ((stdOrthonormalBasis ℝ (N₁.row z₀).ker).reindex (finCongr dim)).repr

/-- Material-center determinant sublevel bound on a pair of original Haar sheets (namespace-local
replica of `registered_material_moment_word_cost`, avoiding importing `CriticalEmbedding.lean`). -/
theorem twoPartition_registered_material_moment_word_cost
    {n : ℕ} {M : Type u} {L : Type v} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ,
        0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := (r / 2) * h ^ par.β
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => nativeSamplingUnitBall k)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => nativeSamplingUnitBall k)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (fine : Letter → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ (E n),
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, openThreshold, order, dimension, po, pd, positive, registeredDual, rows, charged⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost
      (book := twoPartitionHalfRadius cbk rp) (anchors := bank)
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r / 2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _)
      (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (fun p =>
            nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
              B parameter (fun a x => (fields.2.1 a x).2) (chart u.1) j₀ (Prod.fst p))) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee, hfee, works⟩ := twoPartition_registered_material_center_price (templ u)
        (windows _ _ _) u.2.2.2 full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz => hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee, hfee, fun w hw B₁ close _ => works w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1 + ∑ u : Idx, cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s := Finset.univ) (f := cost)
      (fun v _ => zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => zero_le_one.trans (one u))
  refine ⟨ε₀, openThreshold, order, dimension, po, pd, positive, ?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee, hfee, paid⟩ := charged inverseBound (conversion * gain) hi (mul_nonneg nn hg)
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine _mass a ha b hb _distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Letter) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le hs (by linarith only [par.beta_pos])).trans hml
  have paidPair := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  let event : Set ((nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
      (originalCutoffBody atlas chart i₁)) a => nativeSamplingUnitBall a) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
    (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
      (originalCutoffBody atlas chart i₂)) a => nativeSamplingUnitBall a) (R₂.packet.sheet k) (R₂.packet.arity k))) :=
    {u |
      let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + ((1 + radius * (u₁.2 + 1 / 2)) * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
          ((1 + radius * (u₂.2 + 1 / 2)) * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1))).det| ≤
        (conversion * gain) * ρ₀ ^ n * h ^ par.η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have hPowEq : (conversion * gain) * ρ₀ ^ n * h ^ par.η = (conversion * gain) * h ^ par.detLoss := by
    dsimp only [ρ₀, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have sameEv : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event, Set.mem_preimage, Set.mem_setOf_eq, Prod.map_apply, f₁, f₂, smul_smul,
      mul_comm (coeff a), mul_comm (coeff b), hPowEq, key₁, key₂, Function.comp_apply]
  have original : ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
      {x | |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} ≤
      ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
        (fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)) := by
    rw [sameEv]
    exact proj.trans (mul_le_mul_of_nonneg_left paidPair
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark, A.live.action), A.live.inCore, A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ - (A.live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow
    (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi fun i =>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i)))).1
  letI : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  letI : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain * h ^ par.detLoss at bad
  calc
    _ ≤ cost idx * |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion * (gain * h ^ par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

/-- Pairwise mixed-test pricing for arbitrary letter type `Letter` (namespace-local replica of
`OriginalTerminalTemplates.Anchors.charged_mixed_test_price`). -/
theorem twoPartition_charged_mixed_test_price
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ par.β) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  obtain ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, purchase⟩ :=
    twoPartition_registered_material_moment_word_cost rp bank dual basis windows smoothShape spatial
  refine ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, ?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee, costPos, paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee, costPos, ?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq, if_pos va, if_pos vb, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
      twoPartitionMomentFrequency, map_smul] using raw

/-- Half-`β` feedback parameter sharing the same `η` and `stage` (`β' = par.β / 2`), used to
purchase radial rooms at sampling radius `(r / 2) * h ^ (par.β / 2)` so Band-1's transport ratio
`(d₁ / w₁) / gap ≈ h ^ (par.β / 2) → 0` while every ordinary and mixed LLL failure bound stays
strictly tighter than at `par.β`. -/
def halfBetaFeedbackPar {n stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    PhysicalFeedbackParameters n stage where
  β := par.β / 2
  η := par.η
  beta_pos := half_pos par.beta_pos
  eta_pos := par.eta_pos
  fine_width := by have := par.fine_width; linarith only [this, par.beta_pos]
  determinant_loss := by
    have := par.determinant_loss
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [this, hn, par.beta_pos]

/-- Half-`β` sampling-radius (`(r / 2) * h ^ (par.β / 2)`) companion to
`twoPartition_registered_material_moment_word_cost`, keeping the exact two-band determinant
threshold `gain * h ^ par.detLoss` and the same (or tighter) LLL pair cost. -/
theorem twoPartition_registered_material_moment_word_cost_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ,
        0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := (r / 2) * h ^ (par.β / 2)
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => nativeSamplingUnitBall k)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => nativeSamplingUnitBall k)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (fine : Letter → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ (E n),
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, openThreshold, order, dimension, po, pd, positive, registeredDual, rows, charged⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost
      (book := twoPartitionHalfRadius cbk rp) (anchors := bank)
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r / 2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _)
      (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (fun p =>
            nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
              B parameter (fun a x => (fields.2.1 a x).2) (chart u.1) j₀ (Prod.fst p))) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee, hfee, works⟩ := twoPartition_registered_material_center_price (templ u)
        (windows _ _ _) u.2.2.2 full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz => hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee, hfee, fun w hw B₁ close _ => works w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1 + ∑ u : Idx, cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s := Finset.univ) (f := cost)
      (fun v _ => zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => zero_le_one.trans (one u))
  refine ⟨ε₀, openThreshold, order, dimension, po, pd, positive, ?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee, hfee, paid⟩ := charged inverseBound (conversion * gain) hi (mul_nonneg nn hg)
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine _mass a ha b hb _distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Letter) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le hs (by linarith only [par.beta_pos])).trans hml
  have paidPair := paid stage (halfBetaFeedbackPar par) h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂
    transport hTransport shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  have hPaidMono : fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * (halfBetaFeedbackPar par).η -
      2 * (dimension : ℝ) * (halfBetaFeedbackPar par).β) ≤
      fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β) := by
    apply mul_le_mul_of_nonneg_left _ hfee.le
    apply Real.rpow_le_rpow_of_exponent_ge hp hs
    have hdimNN : (0 : ℝ) ≤ (dimension : ℝ) := Nat.cast_nonneg dimension
    change min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β ≤
      min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * (par.β / 2)
    nlinarith only [hdimNN, par.beta_pos]
  let event : Set ((nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
      (originalCutoffBody atlas chart i₁)) a => nativeSamplingUnitBall a) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
    (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
      (originalCutoffBody atlas chart i₂)) a => nativeSamplingUnitBall a) (R₂.packet.sheet k) (R₂.packet.arity k))) :=
    {u |
      let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + ((1 + radius * (u₁.2 + 1 / 2)) * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
          ((1 + radius * (u₂.2 + 1 / 2)) * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1))).det| ≤
        (conversion * gain) * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have hPowEq : (conversion * gain) * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η =
      (conversion * gain) * h ^ par.detLoss := by
    dsimp only [ρ₀, halfBetaFeedbackPar, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have sameEv : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event, Set.mem_preimage, Set.mem_setOf_eq, Prod.map_apply, f₁, f₂, smul_smul,
      mul_comm (coeff a), mul_comm (coeff b), hPowEq, key₁, key₂, Function.comp_apply]
  have original : ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
      {x | |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} ≤
      ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
        (fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)) := by
    rw [sameEv]
    exact proj.trans (mul_le_mul_of_nonneg_left (paidPair.trans hPaidMono)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark, A.live.action), A.live.inCore, A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ - (A.live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow
    (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi fun i =>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i)))).1
  letI : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  letI : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain * h ^ par.detLoss at bad
  calc
    _ ≤ cost idx * |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion * (gain * h ^ par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

/-- Half-`β` sampling-radius (`(r / 2) * h₀ ^ (par.β / 2)`) companion to
`twoPartition_charged_mixed_test_price`. -/
theorem twoPartition_charged_mixed_test_price_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ (par.β / 2)) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  obtain ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, purchase⟩ :=
    twoPartition_registered_material_moment_word_cost_halfRadius rp bank dual basis windows smoothShape spatial
  refine ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, ?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee, costPos, paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee, costPos, ?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq, if_pos va, if_pos vb, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
      twoPartitionMomentFrequency, map_smul] using raw

end MaterialCenterPricing

/-! ## Section 4: Main Two-Partition Band-0 ⊕ Band-1 Joint-LLL Packet Election -/

section TwoPartitionPacketElection

/-- **Main Two-Partition Band-0 ⊕ Band-1 Joint-LLL Packet Election Theorem**:
Generalizes `OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets` to TWO
INDEPENDENT Gaussian partitions `(R₀, E₀, w₀)` (Band 0, requiring `halo ≤ w₀`) and
`(R₁, E₁, w₁)` (Band 1, arbitrary `0 ≤ halo`, NO `halo ≤ w₁` needed!), with independent
`(degree₀, slots₀, reserve₀)` and `(degree₁, slots₁, reserve₁)`, jointly electing
`packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀` AND
`packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁` avoiding ALL
ordinary ratio failures AND ALL Left-Left, Left-Right, and Right-Right mixed determinant
sublevel events (`gain * h₀ ^ par.detLoss < |det|`)! -/
theorem exists_twoPartition_charged_mixed_grid_packets
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n)
    (sheets₀ sheets₁ arityCap : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
    ∀ (inverseBound gain : ℝ) (_boundOne : 1 ≤ inverseBound) (_gainNN : 0 ≤ gain),
      ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}, site.amplitude ^ (par.η / 2) < ε₀ →
      ∀ (own₀ own₁ : M → L)
        (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
            (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
            (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ par.β) p)
        (E₀ : ReachedGaussianPartition R₀)
        (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
        (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
            (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
            (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ par.β) p)
        (E₁ : ReachedGaussianPartition R₁)
        (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
        (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
        (w₁ : ℝ) (bumps₁ : E₁.PhysicalBumps R₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
        (step₀ step₁ : {s : ℝ // 0 < s})
        (degree₀ slots₀ : ℕ) (reserve₀ : ℝ≥0)
        (degree₁ slots₁ : ℕ) (reserve₁ : ℝ≥0),
        0 < reserve₀ → 0 < reserve₁ →
        (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀) →
        (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          (∀ i j, arity₀ i j ≤ arityCap) → (∀ i j, arity₁ i j ≤ arityCap) →
          (∀ i, RadialMomentStrata (arity₀ i) degree₀ slots₀ reserve₀) →
          (∀ i, RadialMomentStrata (arity₁ i) degree₁ slots₁ reserve₁) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w₀ →
        let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
        let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
        let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
        let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
        let Node := Bank₀ ⊕ Bank₁
        let centers : Node → E n := Sum.elim
          (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
          (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
        let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val)
        let anchor : Node → M := Sum.elim (fun a => a.1.val) (fun b => b.1.val)
        let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
            (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
            (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ par.β) (anchor a) :=
          fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
        let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
          fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
        let ticket : ∀ a : Node, Fin (roomOf a).packet.count :=
          fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
        let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
          fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
        let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
          fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
        let zone := chargedVisibleClusterZone site.chart owner centers
          (fun a => (roomOf a).packet.window) halo
        let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticket a)
        let ratio := fun a : Node => (roomOf a).packet.fieldRatio (ticket a) (centers a) ∘
          (roomOf a).packet.key (ticket a) ∘ radialMomentCommonRead (roomOf a).packet.sheet
            (roomOf a).packet.arity (arityOf a) (shapeOf a)
        let roomCap₀ := materialClusterRoomPrice (n := n) M L
        let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
        let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
        let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
          (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
        let cap := ⌈bound₀ + bound₁⌉₊
        let reserve : ℝ≥0 := min reserve₀ reserve₁
        let h₀ := site.amplitude
        let cost₁ := (single : ℝ) * h₀ ^ (par.η - par.β)
        let cost₂ := (pair : ℝ) * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)
        Real.exp 1 * (cost₁ / reserve + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
        let chartRead := fun a k => if a = k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
          fun t : radialMomentBody (arityOf k) => chartRead a k
            (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
          else fun _ => 0
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        ∃ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
          (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
          let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
            | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
            | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
          (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (h₀ ^ par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg, letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
              let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
              gain * h₀ ^ par.detLoss <
                |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                  (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀, thinPos, order, dimension, orderPos, dimPos, positive, price⟩ :=
    twoPartition_charged_mixed_test_price rp bank dual basis windows smoothShape spatial
  obtain ⟨sheetMass, massOne, upper⟩ := finite_radial_sheet_masses (max sheets₀ sheets₁) arityCap
  refine ⟨ε₀, thinPos, order, dimension, orderPos, dimPos, positive, ?_⟩
  intro inverseBound gain boundOne gainNN
  obtain ⟨fee, feePos, mixedPrice⟩ := price inverseBound gain boundOne gainNN
  let single : ℝ≥0 := (sheetMass * (bank.ordinaryRatioBudget / (r / 2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass * sheetMass) * fee).toNNReal
  refine ⟨single, pair, ?_⟩
  intro stage par site thin own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁
    w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁ degree₀ slots₀ reserve₀ degree₁ slots₁ reserve₁
    pos₀ pos₁ count₀ count₁ arity₀ shape₀ arity₁ shape₁ within₀ within₁ strata₀ strata₁
    halo nonnegative inside₀ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchor roomOf traceOf
    ticket arityOf shapeOf zone ref reading ratio roomCap₀ roomBase₁ bound₀ bound₁ cap reserve
    h₀ cost₁ cost₂ dependency coord fine idv chartRead rf wave
  let pow₁ := h₀ ^ (par.η - par.β)
  let pow₂ := h₀ ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁, c₁⟩
  let two : ℝ≥0 := ⟨cost₂, c₂⟩
  have hCountAll (a : Node) : (roomOf a).packet.count ≤ max sheets₀ sheets₁ := by
    cases a with
    | inl a => exact (count₀ a.1).trans (le_max_left _ _)
    | inr b => exact (count₁ b.1).trans (le_max_right _ _)
  have hWithinAll (a : Node) (j : Fin (roomOf a).packet.count) : arityOf a j ≤ arityCap := by
    cases a with
    | inl a => exact within₀ a.1 j
    | inr b => exact within₁ b.1 j
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner anchor roomOf traceOf
      ticket arityOf shapeOf fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node => match e.1 with
    | none => e.2 0
    | some s => if ok : (some s, e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) =>
    if ok : ref (first e) (first e) ∈ (roomOf (first e)).packet.window then
      ((twoPartitionActualKernelCoords (roomOf (first e)).packet (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun _ : QuarticStratumTest Node => wave true
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (roomOf k).packet.window
    · simpa only [rf, vis, ↓reduceIte] using (chartRead (first e) k).continuous.measurable.comp
        (twoPartitionMomentFrequency_measurable (reading k) (ref (first e) k) vis (arityOf k) (shapeOf k))
    · simp only [rf, vis, ↓reduceIte]
      exact measurable_const
  let μOf : ∀ a : Node, Measure (radialMomentBody (arityOf a)) := fun a => radialMomentHaar (arityOf a)
  have singles (a : Node) : (μOf a).real (spectralFailure (ratio a) (h₀ ^ par.η)) ≤ one := by
    have centerIn : centers a ∈ (roomOf a).packet.window := by
      cases a with
      | inl a =>
        apply (R₀ a.1.val).subset
        apply ((E₀.buffer a.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp a.2.1.2.property
      | inr b =>
        apply (R₁ b.1.val).subset
        apply ((E₁.buffer b.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp b.2.1.2.property
    have paid := (traceOf a).ordinary_moment_word_cost (bank := bank) par site.positive site.small
      (half_pos rp) (ticket a) (arityOf a) (shapeOf a) (centers a) centerIn
    have sheetBound := (upper (arityOf a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget / (r / 2) :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) (half_pos rp).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg, letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k => (word k : ℝ) * (fastest e / wave (fine k))
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
        ((μOf a).prod (μOf b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift + coeff a • rf (first e) a z.1 + coeff b • rf (first e) b z.2)).det| ≤
          gain * h₀ ^ par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b, hb, diff, visible, _, costed⟩ := ha.2
    have fixed : first e = a := by
      show (if ok' : (some sg, letters) ∈ registeredClusterTests zone then
        (original sg letters ok').choose else letters 0) = a
      split_ifs with h'
      · rfl
      · exact absurd ok h'
    refine ⟨a, ha.1, b, hb, diff, ?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arityOf a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have bCap := (upper (arityOf b) (hCountAll b) (hWithinAll b) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arityOf a) (ticket a)).toReal *
      (radialOtherSheetMass (arityOf b) (ticket b)).toReal) * (fee * pow₂)
    · have hStress : stress e = fun j =>
          ((twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible).symm (basis j) : S) := by
        funext j
        dsimp only [stress]
        rw [fixed]
        simp only [visible, ↓reduceDIte]
      simpa only [coeff, fastest, e, hStress, fixed, Prod.fst, Prod.snd] using sold
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  let ΘMatch : Node → Type _ := fun a => match a with
    | .inl a => radialMomentBody (arity₀ a.1)
    | .inr b => radialMomentBody (arity₁ b.1)
  let μMatch : ∀ a : Node, Measure (ΘMatch a) := fun a => match a with
    | .inl a => radialMomentHaar (arity₀ a.1)
    | .inr b => radialMomentHaar (arity₁ b.1)
  let fromMatch : ∀ a : Node, ΘMatch a → radialMomentBody (arityOf a) := fun a => match a with
    | .inl _ => id
    | .inr _ => id
  let ratioMatch : ∀ a : Node, ΘMatch a → ℝ := fun a t => ratio a (fromMatch a t)
  let freqMatch : ∀ e : QuarticStratumTest Node, ∀ a : Node, ΘMatch a → StrongDual ℝ (E n) :=
    fun e a t => rf (first e) a (fromMatch a t)
  have hMeasMatch (e : QuarticStratumTest Node) (k : Node) : Measurable (freqMatch e k) := by
    cases k with
    | inl a => exact measures e (.inl a)
    | inr b => exact measures e (.inr b)
  have hSinglesMatch (a : Node) : (μMatch a).real (spectralFailure (ratioMatch a) (h₀ ^ par.η)) ≤ one := by
    cases a with
    | inl a => exact singles (.inl a)
    | inr b => exact singles (.inr b)
  have hPairsMatch (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg, letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k => (word k : ℝ) * (fastest e / wave (fine k))
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
        ((μMatch a).prod (μMatch b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift + coeff a • freqMatch e a z.1 + coeff b • freqMatch e b z.2)).det| ≤
          gain * h₀ ^ par.detLoss} ≤ two := by
    intro e word coeff
    obtain ⟨a, ha, b, hb, hne, hbd⟩ := pairs sg letters ok
    refine ⟨a, ha, b, hb, hne, fun shift => ?_⟩
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hbd shift
      | inr b => exact hbd shift
    | inr a =>
      cases b with
      | inl b => exact hbd shift
      | inr b => exact hbd shift
  let origin (a : Node) (l : L) : E n := site.chart l ((site.chart (owner a)).symm (centers a))
  have hSub (a : Node) : zone a ⊆ Finset.univ.filter
      (fun b : Node => dist (centers b) (origin a (owner b)) ≤ halo) := fun b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩
  have hDep : Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := dependency
  obtain ⟨packets₀, packets₁, ordinaryPassed, allPassed, _⟩ :=
    twoPartition_registered_radial_moment_subzones R₀ E₀ R₁ E₁
      w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁
      degree₀ slots₀ sheets₀ reserve₀ degree₁ slots₁ sheets₁ reserve₁
      count₀ count₁ arity₀ arity₁ pos₀ pos₁ strata₀ strata₁
      origin halo nonnegative inside₀ zone hSub (fun _ => dual) stress ratioMatch freqMatch
      (fun a => wave (fine a)) fastest (h₀ ^ par.η) (gain * h₀ ^ par.detLoss) one two
      hMeasMatch hSinglesMatch hPairsMatch hDep
  refine ⟨packets₀, packets₁, ?_, ?_⟩
  · intro a ha
    cases a with
    | inl a => exact ordinaryPassed (.inl a) ha
    | inr b => exact ordinaryPassed (.inr b) ha
  · intro sg letters tested word
    let a := (original sg letters tested).choose
    have ha := (original sg letters tested).choose_spec
    obtain ⟨b, _, _, visible, _, _⟩ := ha.2
    refine ⟨a, ha.1, visible, ?_⟩
    intro frame
    rw [materialGridCenterMatrix_registered]
    have fixed : first (some sg, letters) = a := by
      show (if ok' : (some sg, letters) ∈ registeredClusterTests zone then
        (original sg letters ok').choose else letters 0) = a
      split_ifs with h'
      · rfl
      · exact absurd tested h'
    have hStress : stress (some sg, letters) = fun j => (frame.symm (basis j) : S) := by
      funext j
      dsimp only [stress]
      rw [fixed]
      simp only [visible, ↓reduceDIte, frame]
    let drawMatch : ∀ k : Node, ΘMatch k := fun k => match k with
      | .inl k => (packets₀ ⟨k.1, k.2.1⟩).rule.node k.2.2
      | .inr k => (packets₁ ⟨k.1, k.2.1⟩).rule.node k.2.2
    let drawGoal : ∀ k : Node, radialMomentBody (arityOf k) := fun k => match k with
      | .inl k => (packets₀ ⟨k.1, k.2.1⟩).rule.node k.2.2
      | .inr k => (packets₁ ⟨k.1, k.2.1⟩).rule.node k.2.2
    have hTermEq (k : Node) : freqMatch (some sg, letters) k (drawMatch k) = rf a k (drawGoal k) := by
      cases k with
      | inl k => simp only [freqMatch, fromMatch, id_eq, fixed, drawMatch, drawGoal]
      | inr k => simp only [freqMatch, fromMatch, id_eq, fixed, drawMatch, drawGoal]
    have hSumEq :
        (∑ k ∈ word.support, ((word k : ℝ) * (fastest (some sg, letters) / wave (fine k))) •
          freqMatch (some sg, letters) k (drawMatch k)) =
        (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) •
          rf a k (drawGoal k)) :=
      Finset.sum_congr rfl fun k _ => by
        rw [hTermEq k]
        rfl
    have hPass := allPassed sg letters tested
    change gain * h₀ ^ par.detLoss <
      |(nativeRegisteredPencilMatrix j₀ dual (stress (some sg, letters))
        (∑ k ∈ word.support, ((word k : ℝ) * (fastest (some sg, letters) / wave (fine k))) •
          freqMatch (some sg, letters) k (drawMatch k))).det| at hPass
    rw [hStress, hSumEq] at hPass
    exact hPass

end TwoPartitionPacketElection

/-! ## Section 5: Pre-State Two-Partition Sampling Entry (`exists_twoPartition_sampling_entry`) -/

section TwoPartitionSamplingEntry

/-- **Two-Partition Band-0 ⊕ Band-1 Sampling Entry**:
Pays `Real.exp 1 * p * (4 * 82 * cap^4 + 1) < 1` for Band 0 (`w₀ = 33 * h^(e/2 - e/640) / 128`,
`step₀ = d₀ * h^par.β`) ⊕ Band 1 (`w₁ = d₀ = √(h^e)`, `step₁ = d₁ * h^par.β = d₀ * h^(2*par.β)`)
under the **EXACT EXISTING `par` GAP** `12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`!
Notice how `halo / d₀ = span * h^(-par.β)` and `16 * d₀ / step₁ = 16 * h^(-2*par.β)` multiply to
`O(h^(-3*n*par.β))` with exact cancellation of `d₀`. -/
theorem exists_twoPartition_sampling_entry {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (c : ℝ) (dv roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ : ℕ)
    (span ordinary mixed : ℝ≥0)
    (gap : 12 * (n : ℝ) * (par.β + par.β + par.β) <
      min (par.η - par.β) (c * par.η - 2 * (dv : ℝ) * par.β)) :
    let e := blockExponent stage
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w₀ := 33 * h ^ (e / 2 - e / 640) / 128
      let d₀ := Real.sqrt (h ^ e)
      let d₁ := Real.sqrt (h ^ (e + 2 * par.β))
      let step₀ := d₀ * h ^ par.β
      let step₁ := d₁ * h ^ par.β
      let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
      let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
        (2 * (16 * d₀ / step₁) + 5) ^ n
      let cap := ⌈bound₀ + bound₁⌉₊
      let p := (ordinary : ℝ) * h ^ (par.η - par.β) +
        (mixed : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)
      0 ≤ halo ∧ halo ≤ w₀ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < step₀ ∧ 0 < step₁ ∧
        Real.exp 1 * p *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro e
  let tags₀ : ℕ := roomCap₀ * sheets₀ * slots₀
  let tags₁ : ℕ := roomBase₁ * sheets₁ * slots₁
  let shapes : ℕ := Fintype.card (Option (Fin 4 → Fin 3))
  let C₀ : ℝ≥0 := (tags₀ : ℝ≥0) * (2 * span + 5) ^ n
  let C₁ : ℝ≥0 := (tags₁ : ℝ≥0) * (2 * ((n : ℝ≥0) + 1) * (span + 16) + 5) ^ n * 37 ^ n
  let C : ℝ≥0 := C₀ + C₁ + 1
  let dep : ℝ≥0 := 4 * (shapes : ℝ≥0) * C ^ 4
  let weight : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos _).le⟩
  obtain ⟨cap₀, pos, small, paid⟩ :=
    exists_sampling_power_cap par c dv gap (weight * ordinary) (weight * mixed) dep
  have gain : 0 < e / 640 - par.β := by
    have bounds := par.fine_width
    have ep := blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds, ep]
  let flight := fixedSourceThreshold (128 * (span : ℝ)) (e / 640 - par.β) 33
  have bought := fixedSourceThreshold_spec (show 0 ≤ 128 * (span : ℝ) by positivity)
    gain (by norm_num : (0 : ℝ) < 33)
  refine ⟨min cap₀ flight, lt_min pos bought.1, (min_le_left _ _).trans small.le, ?_⟩
  intro h hp under halo w₀ d₀ d₁ step₀ step₁ bound₀ bound₁ cap p
  have h1 : h ≤ 1 := (under.trans (min_le_left _ _)).trans small.le
  have first := bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128 * (span : ℝ)) (by positivity) le_rfl
  have absorb : h ^ (e / 640 - par.β) * (128 * (span : ℝ)) ≤ 33 := by
    simpa only [mul_one, one_mul, pow_one] using first
  have partialPow : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have haloSmall : halo ≤ w₀ := by
    dsimp only [halo, w₀]
    rw [partialPow]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e / 2 - e / 640))]
  have hHaloNN : 0 ≤ halo := mul_nonneg span.property (Real.rpow_nonneg hp.le _)
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
  have hd₁Eq : d₁ = h ^ (e / 2 + par.β) := by
    dsimp only [d₁]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
  have hd₀Pos : 0 < d₀ := hd₀Eq ▸ Real.rpow_pos_of_pos hp _
  have hd₁Pos : 0 < d₁ := hd₁Eq ▸ Real.rpow_pos_of_pos hp _
  have hStep₀Eq : step₀ = h ^ (e / 2 + par.β) := by
    dsimp only [step₀]
    rw [hd₀Eq, ← Real.rpow_add hp]
  have hStep₁Eq : step₁ = h ^ (e / 2 + 2 * par.β) := by
    dsimp only [step₁]
    rw [hd₁Eq, ← Real.rpow_add hp]; congr 1; ring
  have hStep₀Pos : 0 < step₀ := mul_pos hd₀Pos (Real.rpow_pos_of_pos hp _)
  have hStep₁Pos : 0 < step₁ := mul_pos hd₁Pos (Real.rpow_pos_of_pos hp _)
  let A₁ : ℝ := h ^ (-par.β)
  let A₂ : ℝ := h ^ (-(2 * par.β))
  let A : ℝ := h ^ (-(par.β + par.β + par.β))
  have hA₁One : 1 ≤ A₁ := by
    simpa only [A₁, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -par.β ≤ 0 by linarith only [par.beta_pos])
  have hA₂One : 1 ≤ A₂ := by
    simpa only [A₂, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(2 * par.β) ≤ 0 by linarith only [par.beta_pos])
  have hAOne : 1 ≤ A := by
    simpa only [A, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β + par.β + par.β) ≤ 0 by linarith only [par.beta_pos])
  have hA₂LeA : A₂ ≤ A := Real.rpow_le_rpow_of_exponent_ge hp h1
    (by linarith only [par.beta_pos])
  have hAMul : A₁ * A₂ = A := by
    dsimp only [A₁, A₂, A]
    rw [← Real.rpow_add hp]; congr 1; ring
  have hRatio₀ : halo / step₀ = (span : ℝ) * A₂ := by
    dsimp only [halo, A₂]
    rw [hStep₀Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hBound₀ : bound₀ ≤ (C₀ : ℝ) * A ^ n := by
    have hBase : 2 * (halo / step₀) + 5 ≤ (2 * (span : ℝ) + 5) * A := by
      rw [hRatio₀]
      nlinarith only [hA₂LeA, hAOne, span.property]
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (halo / step₀) + 5) hBase n
    rw [mul_pow] at hPow
    dsimp only [bound₀, C₀, tags₀]
    push_cast
    calc
      (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * (2 * (halo / step₀) + 5) ^ n
          ≤ (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * ((2 * (span : ℝ) + 5) ^ n * A ^ n) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * (2 * (span : ℝ) + 5) ^ n * A ^ n := by ring
  have hRatio₁a : halo / d₀ = (span : ℝ) * A₁ := by
    dsimp only [halo, A₁]
    rw [hd₀Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hRatio₁b : 16 * d₀ / step₁ = 16 * A₂ := by
    dsimp only [A₂]
    rw [hd₀Eq, hStep₁Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hBound₁ : bound₁ ≤ (C₁ : ℝ) * A ^ n := by
    have hF1 : 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5 ≤
        (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) * A₁ := by
      rw [hRatio₁a]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      nlinarith only [hA₁One, hn1, span.property]
    have hF2 : 2 * (16 * d₀ / step₁) + 5 ≤ 37 * A₂ := by
      rw [hRatio₁b]
      nlinarith only [hA₂One]
    have hP1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) hF1 n
    have hP2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (16 * d₀ / step₁) + 5) hF2 n
    rw [mul_pow] at hP1 hP2
    have hProd := mul_le_mul hP1 hP2 (by positivity) (by positivity)
    have hApow : A₁ ^ n * A₂ ^ n = A ^ n := by rw [← mul_pow, hAMul]
    dsimp only [bound₁, C₁, tags₁]
    push_cast
    calc
      (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n
          = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
              ((2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n) := by ring
      _ ≤ (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (((2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * A₁ ^ n) * (37 ^ n * A₂ ^ n)) :=
          mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * 37 ^ n * (A₁ ^ n * A₂ ^ n) := by ring
      _ = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * 37 ^ n * A ^ n := by rw [hApow]
  have hSumNN : 0 ≤ bound₀ + bound₁ := by dsimp only [bound₀, bound₁]; positivity
  have hAn : 1 ≤ A ^ n := one_le_pow₀ hAOne
  have hCapLe : (cap : ℝ) ≤ (C : ℝ) * A ^ n := by
    have hCeil : (cap : ℝ) ≤ bound₀ + bound₁ + 1 := (Nat.ceil_lt_add_one hSumNN).le
    have hCcast : (C : ℝ) = (C₀ : ℝ) + (C₁ : ℝ) + 1 := by dsimp only [C]; push_cast; ring
    rw [hCcast]
    linarith only [hCeil, hBound₀, hBound₁, hAn]
  have coarse : (A ^ n) ^ 4 ≤ (A ^ n) ^ 12 := pow_le_pow_right₀ hAn (by norm_num)
  have power : (A ^ n) ^ 12 = h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have neighbor : ((4 * (shapes * cap ^ 4) : ℕ) : ℝ) ≤
      (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    have lift := pow_le_pow_left₀ (Nat.cast_nonneg cap) hCapLe 4
    rw [mul_pow] at lift
    have lift12 := lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _))
    rw [power] at lift12
    have hmul := mul_le_mul_of_nonneg_left lift12 (show (0 : ℝ) ≤ 4 * (shapes : ℝ) by positivity)
    dsimp only [dep]
    push_cast at hmul ⊢
    linarith only [hmul]
  refine ⟨hHaloNN, haloSmall, hd₀Pos, hd₁Pos, hStep₀Pos, hStep₁Pos, ?_⟩
  have pNN : 0 ≤ p := add_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _))
    (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _))
  have reserve := paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1 * p *
      (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) ≤ 1 / 4 := by
    calc
      _ = (((weight * ordinary : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
          ((weight * mixed : ℝ≥0) : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)) *
          (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) := by
        have hw : (weight : ℝ) = Real.exp 1 := rfl
        dsimp only [p]
        rw [NNReal.coe_mul weight ordinary, NNReal.coe_mul weight mixed, hw]
        ring
      _ ≤ 1 / 4 := reserve
  apply lt_of_le_of_lt _ (by norm_num : (1 / 4 : ℝ) < 1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le pNN)).trans spend
  simpa only [add_comm] using add_le_add neighbor (le_refl (1 : ℝ))

/-- **Calibrated Two-Partition Cluster Entry (matching `calibrated_quartic_cluster_entry`)**:
Combines `calibratedSpatialMomentGaussianSeedCosts` parameter invariance, `h ^ (par.η / 2) < ε₀`,
and `exists_twoPartition_sampling_entry` with `reserve := min reserve₀ reserve₁`, ready to plug
directly into `exists_twoPartition_charged_mixed_grid_packets`! -/
theorem calibrated_twoPartition_cluster_entry
    {n codim₁ : ℕ} {M : Type u} {L : Type v} {S : Type} {JIdx F₁ : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [Fintype JIdx] [DecidableEq JIdx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis JIdx ℝ (StrongDual ℝ (E n))) (normal : Basis JIdx ℝ F₁)
    (atlas : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry atlas)
    (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates)
    (costs : NativeGridSeedCosts) (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v})
    (ε₀ : ℝ) (thin : 0 < ε₀)
    (roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ : ℕ)
    (span single pair reserve₀ reserve₁ : ℝ≥0) (pos₀ : 0 < reserve₀) (pos₁ : 0 < reserve₁) :
    let dim := fun _ : Unit => dᵥ
    let power := fun _ : Unit => exponent
    let start := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade 1 1 dim power 1 1 1 1
    let par := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates start
    let reserve : ℝ≥0 := min reserve₀ reserve₁
    (∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade N nodes
        dim power mass intensity shape frequency
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates actual = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w₀ := 33 * h ^ (e / 2 - e / 640) / 128
      let d₀ := Real.sqrt (h ^ e)
      let d₁ := Real.sqrt (h ^ (e + 2 * par.β))
      let step₀ := d₀ * h ^ par.β
      let step₁ := d₁ * h ^ par.β
      let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
      let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
        (2 * (16 * d₀ / step₁) + 5) ^ n
      let cap := ⌈bound₀ + bound₁⌉₊
      let cost₁ := (single : ℝ) * h ^ (par.η - par.β)
      let cost₂ := (pair : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β)
      h ^ (par.η / 2) < ε₀ ∧ 0 < reserve ∧ 0 ≤ halo ∧ halo ≤ w₀ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < step₀ ∧ 0 < step₁ ∧
        Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro dim power start par reserve
  have calibrated := original_calibrated_spatial_moment_window (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap := calibrated.2.2.2.2 ()
  obtain ⟨cluster, pos, unit, buy⟩ := exists_twoPartition_sampling_entry par exponent dᵥ
    roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ span (single / reserve) (pair / reserve ^ 2) gap
  obtain ⟨tube, good, _, atTube⟩ := exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_, min cluster tube, lt_min pos good, (min_le_left _ _).trans unit, ?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _ => rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w₀ d₀ d₁ step₀ step₁ bound₀ bound₁ cap cost₁ cost₂
    obtain ⟨nonneg, width, hd₀, hd₁, hs₀, hs₁, ok⟩ := buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1, lt_min pos₀ pos₁,
      nonneg, width, hd₀, hd₁, hs₀, hs₁, ?_⟩
    have hEq : cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2 =
        ((single / reserve : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
        ((pair / reserve ^ 2 : ℝ≥0) : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β) := by
      dsimp only [cost₁, cost₂]
      rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_pow]
      ring
    rw [hEq]
    exact ok

end TwoPartitionSamplingEntry

#print axioms enlarged_cluster_grid_count_any_halo
#print axioms twoPartition_registered_radial_moment_subzones
#print axioms twoPartition_registered_visible_radial_moment_grids
#print axioms twoPartitionMomentFrequency_measurable
#print axioms twoPartition_registered_material_moment_word_cost
#print axioms twoPartition_charged_mixed_test_price
#print axioms twoPartition_registered_material_moment_word_cost_halfRadius
#print axioms twoPartition_charged_mixed_test_price_halfRadius
#print axioms exists_twoPartition_charged_mixed_grid_packets
#print axioms exists_twoPartition_sampling_entry
#print axioms calibrated_twoPartition_cluster_entry

end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
