import CriticalEmbedding.Coefficients.NativeMaterialWindowLoss
import CriticalEmbedding.Coefficients.NativeChargedPhaseObservation
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Feedback.Neon2PrimaryMarginAndSplitGlue
import CriticalEmbedding.Convergence.PhysicalPrimaryPaletteCounts

/-!
# Two-Band Margin, Palette & Pre-State Cap Bridge (`Neon2TwoBandMarginPaletteBridge`)

Delivers the exact glue theorems connecting Band-0 `U₀` (`Neon2Band0Stage0Closure`, wavelength
`d₀^2 = h^e`, `Sum.inl`) and Band-1 `P₀` (`Neon2TwoBandStage2Bridge`, wavelength `d₁^2 = site.δ =
h^(e + 2β)`, `relabelPrimaryToRight` on `Sum.inr`) into
`Neon2DrivenPhaseClosure.physicalQuarticPacketSolve_of_unscaled_driven_twoTier`:

1. **Section 1 — Generalized Room-Net Grid Count & Unconditional Box-Independent `roomPaletteBound`
   for BOTH Band-0 `U₀` and Band-1 `P₀`**:
   - `exists_cluster_room_net` & `materialClusterRoomPriceAt`: compact finite net covering
     `closedBall 0 (16 + max 0 R_rad)` by unit balls, giving a pure pre-state local room cap.
   - `twoBand_enlarged_cluster_grid_count`: generalizes `ReachedGaussianPartition.enlarged_cluster_grid_count`
     to arbitrary `halo ≤ R_rad * w` directly on `Fin (Fintype.card Layout)` (matching `U.weight.count`).
   - `visible_room_palette_bound_of_charged_cover`: register-agnostic box-independent `fourierCellPrimaryPalette`
     bound from `ChargedAtlasComparison` + `PhysicalBumps` + room-buffer cover bodies (works identically
     for BOTH left-register `U₀` and right-relabeled `P₀`!).
   - `band0_roomPaletteBound` (`R_rad = 1`, `LU = 2 * n * par.β`) and `band1_roomPaletteBound`
     (`R_rad = twoBandPaletteRadius n A_cmp`, `LP = 2 * n * par.β`, ZERO extra halo cap because
     `d₁ / h^par.β = d₀` cancels `h^par.β` identically!), plus `twoBand_palette_rate_budget` verifying
     all seven inequalities `coverU.countRate ≤ C`, `coverU.loss ≤ L'`, `CU + CP ≤ C`, `LU ≤ L'`,
     `LP ≤ L'`, `C ≤ C_cnt`, `(L' : ℝ) ≤ (L_cnt : ℝ) * τ`.

2. **Section 2 — Unconditional `NativePacketBound` & `degree` Margin at `site.δ` for BOTH Band-0
   `U₀` and Band-1 `P₀`**:
   - `physicalFeedback_three_halves_beta_bounds`: proves unconditionally from `par.determinant_loss`
     and `blockExponent_div_32_le` that `(3 / 2) * n * par.β + 1 / 100 ≤ 1 / 80 < 1 / 40` and
     `(3 / 2) * n * par.β + 1 / 4 ≤ 3 / 8` (universal absorption exponents independent of `par`!).
   - `sampledGaussianMaterial_observed_native_body` & `charged_lattice_native_packet_bounds`:
     proves unconditional `NativePacketBound (site.chart b) z g site.δ` on every real and imaginary
     mode of `originalSiteLatticeWeight` (for BOTH Band 0 with `site.δ ≤ d₀^2` and Band 1 with
     `site.δ = d₁^2`), with active price sum `≤ C_nat * h ^ (-((3 / 2) * n * par.β))`.
   - `band0_native_degree_margin` (`K = 1` at `1/2 - 1/40`) and `band1_native_degree_margin`
     (`K_P0 = 1`, `ε₀ = 1/80`).

3. **Section 3 — `QuarticWeightPrices 0 0` (`1, 1`) and `Stage0MarginPrices` (`1, 1, 1/80`)
   Assemblers from `NativePacketBound` + Per-Mode `linearStrain` Jets**:
   - Note: bare degree-0 `MaterialHaarRoom.groundPacket` modes carry `Θ(d) ≫ h^(13/8)` linear strain
     and therefore require `S`-order polynomial transport reconstruction (`PositiveForwardMaterial`)
     for the `QuarticWeightSlot` error bound.
   - `quarticWeightPrices_stage0_of_native_and_strain` (`QuarticWeightPrices 0 0 ... 1 1`),
     `stage0MarginPrices_of_native_and_strain` (`Stage0MarginPrices ... 1 1 (1/80)`), and
     `twoBand_active_strain_sum_of_mode_bound` provide the exact zero-weakening assembly ready to
     consume `spatialPrimary_projection_row` from the `PositiveForwardMaterial` transport upgrade.

4. **Section 4 — Unified Pre-State Amplitude Cap (`exists_twoBand_margin_palette_cap`)**:
   - Single pure pre-state positive cap `≤ 1` simultaneously paying the chart-comparison collar,
     the Band-0 halo-to-bump-width bound `halo₀ ≤ w₀`, and all Band-0/Band-1 velocity and strain
     constant absorptions, ready for `Neon2TwoBandRootEntrance`'s `request 0` and `extraCap (k + 1)`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold IsManifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PrimarySplitGlue

universe u v

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Generalized Room-Net Grid Count & Unconditional Box-Independent `roomPaletteBound` -/

section RoomPaletteBounds

/-- Generalized compact finite unit-ball net covering `closedBall (0 : E n) (16 + max 0 R_rad)`.
For `R_rad = 1` this matches `fixed_cluster_room_net` (`17 * w`); for Band 1 on `E₀c` (`w = d₀`),
`R_rad = 2 * √n + 2 * (n + 1) * A_cmp` is a fixed pre-state constant independent of `h`. -/
theorem exists_cluster_room_net (n : ℕ) (R_rad : ℝ) :
    ∃ net : Finset (E n), ∀ origin x : E n, ∀ w : ℝ, 0 < w →
      dist x origin ≤ (16 + max 0 R_rad) * w →
      ∃ b ∈ net, dist (origin + w • b) x ≤ w := by
  classical
  let rad : ℝ := 16 + max 0 R_rad
  obtain ⟨net, cover⟩ := (isCompact_closedBall (0 : E n) rad).elim_finite_subcover
    (fun x : E n => Metric.ball x 1) (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨net, ?_⟩
  intro origin x w positive close
  let u : E n := w⁻¹ • (x - origin)
  have unit : u ∈ Metric.closedBall (0 : E n) rad := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos positive, ← dist_eq_norm]
    calc
      w⁻¹ * dist x origin ≤ w⁻¹ * (rad * w) :=
        mul_le_mul_of_nonneg_left close (inv_nonneg.mpr positive.le)
      _ = rad := by field_simp [positive.ne']
  obtain ⟨b, hb, inside⟩ := Set.mem_iUnion₂.mp (cover unit)
  have restore : w • u = x - origin := by simp [u, smul_smul, positive.ne']
  have diff : (origin + w • b) - x = w • (b - u) := by rw [smul_sub, restore]; abel
  refine ⟨b, hb, ?_⟩
  rw [dist_eq_norm, diff, norm_smul, Real.norm_eq_abs, abs_of_pos positive, ← dist_eq_norm,
    dist_comm b u]
  exact mul_le_of_le_one_right positive.le (Metric.mem_ball.mp inside).le

/-- Pure pre-state local room overlap cap for clusters of radius `R_rad * w`, depending ONLY on
dimension `n`, the manifold `M₀`, the finite atlas index `L₀`, and `R_rad`. -/
def materialClusterRoomPriceAt {n : ℕ} (M₀ : Type*) [TopologicalSpace M₀] [ChartedSpace (E n) M₀]
    [T2Space M₀] [IsManifold 𝓘(ℝ, E n) ∞ M₀] [BoundarylessManifold 𝓘(ℝ, E n) M₀] [CompactSpace M₀]
    (L₀ : Type*) [Fintype L₀] (R_rad : ℝ) : ℕ :=
  (Fintype.card L₀ * (exists_cluster_room_net n R_rad).choose.card) *
    physicalMaterialOverlap (n := n) M₀ L₀

private theorem twoBand_active_grid_count {n : ℕ} {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    (hnear : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 5) ^ n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    have idxEq : index a.val = index b.val :=
      congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) => p.2) e
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e) idxEq))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => hnear a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

private theorem twoBand_site_register_injective {n : ℕ} {Room : Type*}
    (sheets : Room → ℕ) (sites : Room → Finset (Fin n → ℤ))
    (angles : ∀ i, Fin (Fintype.card (Fin (sheets i) × ↥(sites i))) → ℕ) :
    let layout := Σ j : (Σ i : Room, Fin (Fintype.card (Fin (sheets i) × ↥(sites i)))),
      Fin 1 × Fin (angles j.1 j.2)
    let dec := fun (i : Room) => (Fintype.equivFin (Fin (sheets i) × ↥(sites i))).symm
    Injective (fun a : layout =>
      (a.1.1, (dec a.1.1 a.1.2).1.val, a.2.2.val, -(dec a.1.1 a.1.2).2.val)) := by
  classical
  intro layout dec
  rintro ⟨⟨i, l⟩, u, j⟩ ⟨⟨i', l'⟩, u', j'⟩ e
  have iEq : i = i' := congrArg Prod.fst e
  subst i'
  have sh : (dec i l).1.val = (dec i l').1.val := congrArg (fun p => p.2.1) e
  have atEq : j.val = j'.val := congrArg (fun p => p.2.2.1) e
  have st : -(dec i l).2.val = -(dec i l').2.val := congrArg (fun p => p.2.2.2) e
  have lEq : l = l' := (dec i).injective (Prod.ext (Fin.ext sh) (Subtype.ext (neg_injective st)))
  subst l'
  have jEq : j = j' := Fin.ext atEq
  have uEq : u = u' := Subsingleton.elim _ _
  subst j'
  subst u'
  rfl

/-- Generalized enlarged-cluster lattice count directly on the flattened `originalSiteLatticeWeight`
index `Fin (Fintype.card Layout)` for ANY radius ratio `R_rad ≥ 0` (`halo ≤ R_rad * w`). -/
theorem twoBand_enlarged_cluster_grid_count {n h : ℕ} {M : Type u} {L : Type v}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare (E n)} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order : ℕ)
    (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀ x, E₀.width x ≤ 16 * w)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    (origin : L → E n) (R_rad halo : ℝ) (hR : 0 ≤ R_rad) (haloNN : 0 ≤ halo)
    (haloSmall : halo ≤ R_rad * w) :
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin (Fintype.card layout) ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a : Fin (Fintype.card layout) => (enum a).1.1
    let pick := fun a : Fin (Fintype.card layout) =>
      (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a : Fin (Fintype.card layout) => physicalLatticeSite (step : ℝ) (pick a).2.val
    let neighbors : Finset (Fin (Fintype.card layout)) :=
      Finset.univ.filter (fun a => dist (center a) (origin (owner (room a).val)) ≤ halo)
    (neighbors.card : ℝ) ≤
      ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
        (2 * (halo / (step : ℝ)) + 5) ^ n := by
  classical
  intro layout enum room pick center neighbors
  let net : Finset (E n) := (exists_cluster_room_net n R_rad).choose
  have netCover := (exists_cluster_room_net n R_rad).choose_spec
  let K := physicalMaterialOverlap (n := n) M L
  obtain ⟨hw, _, body, _, overlap, _, _⟩ := bumps
  let atTile (a : L × ↥net) : M := (site.chart a.1).symm (origin a.1 + w • a.2.val)
  let tiles (a : L × ↥net) : Finset ↥E₀.labels := Finset.univ.filter (fun i =>
    atTile a ∈ tsupport (materialPhysicalBump (site.chart (owner i.val)) (R i.val).center ⟨w, hw⟩))
  let kept : Finset ↥E₀.labels := Finset.univ.biUnion tiles
  have cap : kept.card ≤ materialClusterRoomPriceAt (n := n) M L R_rad := by
    have bound : kept.card ≤ (Finset.univ : Finset (L × ↥net)).card * K := by
      apply Finset.card_biUnion_le_card_mul
      intro a _
      exact overlap (atTile a)
    simpa only [kept, materialClusterRoomPriceAt, net, K, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe] using bound
  have present (a : Fin (Fintype.card layout)) (ha : a ∈ neighbors) : room a ∈ kept := by
    let i := room a
    let own := owner i.val
    have hc := (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    have range : dist (R i.val).center (origin own) ≤ (16 + max 0 R_rad) * w := by
      have c : dist (center a) (R i.val).center ≤ E₀.width i.val := Metric.mem_closedBall.mp hc
      have aClose : dist (center a) (origin own) ≤ halo := (Finset.mem_filter.mp ha).2
      have hmax : max 0 R_rad = R_rad := max_eq_right hR
      rw [hmax]
      calc
        dist (R i.val).center (origin own)
            ≤ dist (R i.val).center (center a) + dist (center a) (origin own) := dist_triangle _ _ _
        _ = dist (center a) (R i.val).center + dist (center a) (origin own) := by rw [dist_comm]
        _ ≤ E₀.width i.val + halo := add_le_add c aClose
        _ ≤ 16 * w + R_rad * w := add_le_add (widths i.val) haloSmall
        _ = (16 + R_rad) * w := by ring
    obtain ⟨b, hb, close⟩ := netCover (origin own) (R i.val).center w hw range
    let tile : L × ↥net := (own, ⟨b, hb⟩)
    let z : E n := origin own + w • b
    have target : z ∈ (site.chart own).target :=
      (body i (Metric.mem_closedBall.mpr (by linarith only [close, hw] :
        dist z (R i.val).center ≤ 4 * w))).2
    have one : materialPhysicalBump (site.chart own) (R i.val).center ⟨w, hw⟩ (atTile tile) = 1 := by
      apply materialPhysicalBump_one _ _ _ ((site.chart own).map_target target)
      change dist ((site.chart own) ((site.chart own).symm z)) (R i.val).center ≤ 2 * w
      rw [(site.chart own).right_inv target]
      linarith only [close, hw]
    refine Finset.mem_biUnion.mpr ⟨tile, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact subset_tsupport _ (one.trans_ne one_ne_zero)
  let idx (a : Fin (Fintype.card layout)) : Fin n → ℤ := -(pick a).2.val
  let sites (i : ↥E₀.labels) := physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin (Fintype.card layout) =>
      (room a, (pick a).1.val, (enum a).2.2.val, idx a)) :=
    (twoBand_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  let coord (i : ↥E₀.labels) : Fin n → ℝ :=
    fun k => ((step : ℝ)⁻¹ • (origin (owner i.val) - (0 : E n))) k
  apply twoBand_active_grid_count neighbors kept room (fun a => (pick a).1.val)
    (fun a => (enum a).2.2.val) idx inj (materialClusterRoomPriceAt (n := n) M L R_rad)
    sheets angles cap present (fun a _ => (pick a).1.isLt.trans_le (sheetBound (room a)))
    (fun a _ => (enum a).2.2.isLt.trans_le (angleBound (room a) (enum a).1.2))
    coord (div_nonneg haloNN step.property.le)
  intro a ha k
  apply primaryGrid_coordinate_bound (0 : E n) (origin (owner (room a).val)) step (idx a) _ k
  intro j
  rw [← show center a = nativeGridCenter (0 : E n) step (idx a) from
    physicalLatticeSite_original step _]
  have close : dist (center a) (origin (owner (room a).val)) ≤ halo := (Finset.mem_filter.mp ha).2
  have normB : ‖origin (owner (room a).val) - center a‖ ≤ halo := by
    rw [← dist_eq_norm, dist_comm]; exact close
  calc
    |(origin (owner (room a).val) - center a) j|
        ≤ ‖origin (owner (room a).val) - center a‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (origin (owner (room a).val) - center a) j
    _ ≤ halo := normB
    _ = (step : ℝ) * (halo / (step : ℝ)) := by field_simp [step.property.ne']

/-- Fixed pre-state geometric radius multiplier `2 * √n + 2 * (n + 1) * A_cmp` controlling BOTH
Band-0 and Band-1 visible-room palette halos. -/
def twoBandPaletteRadius (n : ℕ) (A_cmp : ℝ) : ℝ :=
  2 * Real.sqrt (n : ℝ) + 2 * ((n : ℝ) + 1) * A_cmp

theorem twoBandPaletteRadius_nonneg (n : ℕ) {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ twoBandPaletteRadius n A_cmp := by
  unfold twoBandPaletteRadius
  positivity

/-- Pure pre-state box-independent visible-room palette coefficient for Band 0 (`R_rad = 1`). -/
def band0RoomPaletteCoeff {n : ℕ} (M₀ : Type*) [TopologicalSpace M₀] [ChartedSpace (E n) M₀]
    [T2Space M₀] [IsManifold 𝓘(ℝ, E n) ∞ M₀] [BoundarylessManifold 𝓘(ℝ, E n) M₀] [CompactSpace M₀]
    (L₀ : Type*) [Fintype L₀] (A_cmp : ℝ) (hA : 0 ≤ A_cmp) (sheets angles : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M₀ L₀ 1 * sheets * angles : ℕ) : ℝ) *
      (2 * twoBandPaletteRadius n A_cmp + 5) ^ n, by
    have hR := twoBandPaletteRadius_nonneg n hA
    positivity⟩

/-- Pure pre-state box-independent visible-room palette coefficient for Band 1
(`R_rad = twoBandPaletteRadius n A_cmp`). -/
def band1RoomPaletteCoeff {n : ℕ} (M₀ : Type*) [TopologicalSpace M₀] [ChartedSpace (E n) M₀]
    [T2Space M₀] [IsManifold 𝓘(ℝ, E n) ∞ M₀] [BoundarylessManifold 𝓘(ℝ, E n) M₀] [CompactSpace M₀]
    (L₀ : Type*) [Fintype L₀] (A_cmp : ℝ) (hA : 0 ≤ A_cmp) (sheets angles : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M₀ L₀ (twoBandPaletteRadius n A_cmp) * sheets * angles : ℕ) : ℝ) *
      (2 * twoBandPaletteRadius n A_cmp + 5) ^ n, by
    have hR := twoBandPaletteRadius_nonneg n hA
    positivity⟩

/-- **Register-Agnostic Box-Independent Visible-Room Palette Bound**:
Works identically for BOTH left-register Band-0 `U₀` and right-relabeled Band-1 `P₀`, producing a
single `Finset (ℕ ⊕ ℕ)` per point `x : M` independent of `(o, idx)`, `gridOrigin`, and `box`. -/
theorem visible_room_palette_bound_of_charged_cover {n h : ℕ} {M : Type u} {L : Type v}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare (E n)} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀ x, E₀.width x ≤ 16 * w)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (d step coarse : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (U : MixedPhysicalWeight Reg n M)
    (hCountEq : U.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms j.1 j.2).count))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (δ_cmp A_cmp : ℝ) (hA : 1 ≤ A_cmp)
    (compare : ChargedAtlasComparison site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hCollar : (2 * ((n : ℝ) + 1)) * (coarse : ℝ) ≤ δ_cmp)
    (R_rad M_rad : ℝ) (hR : 0 ≤ R_rad) (hM : 0 ≤ M_rad)
    (hHaloW : Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)) +
      A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) ≤ R_rad * w)
    (hHaloRatio : (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)) +
      A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))) / (step : ℝ) ≤
        M_rad * site.amplitude ^ (-(2 : ℝ) * par.β))
    (hSource : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let a' : Fin (Fintype.card layout) := Fin.cast hCountEq a
      cover.source a = owner ((Fintype.equivFin layout).symm a').1.1.val)
    (hTarget : ∀ a : Fin U.weight.count, cover.body a ⊆ (site.chart (cover.source a)).target)
    (hReach : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let a' : Fin (Fintype.card layout) := Fin.cast hCountEq a
      let node := (Fintype.equivFin layout).symm a'
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2
      cover.body a ⊆ Metric.closedBall (physicalLatticeSite (step : ℝ) pick.2.val)
        (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β))))
    (hInAmp : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let a' : Fin (Fintype.card layout) := Fin.cast hCountEq a
      (site.chart (cover.source a)).symm '' cover.body a ⊆
        tsupport (E₀.amplitude R ((Fintype.equivFin layout).symm a').1.1))
    (gridOrigin : L → E n) :
    let live := site.withMaterialPhases phase wave
    ∀ x : M, ∃ P : Finset Reg,
      (P.card : ℝ) ≤
        ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          (2 * M_rad + 5) ^ n * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) ∧
      ∀ (o : L) (idx : Fin n → ℤ),
        x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o idx) →
        fourierCellPrimaryPalette live U cover o
          (nativeGridPaletteWindow live gridOrigin coarse o idx) ⊆ P := by
  classical
  intro live x
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin (Fintype.card layout) ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a : Fin (Fintype.card layout) => (enum a).1.1
  let pick := fun a : Fin (Fintype.card layout) =>
    (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a : Fin (Fintype.card layout) => physicalLatticeSite (step : ℝ) (pick a).2.val
  let reach : ℝ := Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β))
  let halo : ℝ := reach + A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hReachNN : 0 ≤ reach := by
    dsimp only [reach]
    have hpow := (Real.rpow_pos_of_pos site.positive par.β).le
    have hd := d.property.le
    positivity
  have hHaloNN : 0 ≤ halo := by
    dsimp only [halo]
    have hc := coarse.property.le
    positivity
  let originX : L → E n := fun l => if x ∈ (site.chart l).source then site.chart l x else 0
  let neighbors : Finset (Fin (Fintype.card layout)) :=
    Finset.univ.filter (fun a => dist (center a) (originX (owner (room a).val)) ≤ halo)
  let P : Finset Reg := neighbors.image (fun a => cover.primary (Fin.cast hCountEq.symm a))
  refine ⟨P, ?_, ?_⟩
  · have hCardP : (P.card : ℝ) ≤ (neighbors.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hCnt := twoBand_enlarged_cluster_grid_count E₀ order w bumps widths sheets angles
      sheetBound step atoms angleBound originX R_rad halo hR hHaloNN hHaloW
    have hPowGe1 : 1 ≤ site.amplitude ^ (-(2 : ℝ) * par.β) := by
      have hle := Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (show -(2 : ℝ) * par.β ≤ (0 : ℝ) by linarith only [par.beta_pos])
      simpa only [Real.rpow_zero] using hle
    have hInner : 2 * (halo / (step : ℝ)) + 5 ≤
        (2 * M_rad + 5) * site.amplitude ^ (-(2 : ℝ) * par.β) := by
      have h1 : 2 * (halo / (step : ℝ)) ≤ 2 * (M_rad * site.amplitude ^ (-(2 : ℝ) * par.β)) :=
        mul_le_mul_of_nonneg_left hHaloRatio (by norm_num)
      nlinarith only [h1, hPowGe1]
    have hPowN : (site.amplitude ^ (-(2 : ℝ) * par.β)) ^ n =
        site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
      rw [← Real.rpow_mul_natCast site.positive.le]
      congr 1
      ring
    calc
      (P.card : ℝ) ≤ (neighbors.card : ℝ) := hCardP
      _ ≤ ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
            (2 * (halo / (step : ℝ)) + 5) ^ n := hCnt
      _ ≤ ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
            ((2 * M_rad + 5) * site.amplitude ^ (-(2 : ℝ) * par.β)) ^ n := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (by have hs := step.property; positivity) hInner n
      _ = ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
            (2 * M_rad + 5) ^ n * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
          rw [mul_pow, hPowN]; ring
  · intro o idx hx l hl
    change l ∈ ((Finset.univ : Finset (Fin U.weight.count)).filter (fun a =>
      ∃ y ∈ nativeGridPaletteWindow live gridOrigin coarse o idx,
        (live.chart o).symm y ∈ (live.chart (cover.source a)).symm '' cover.body a)).image
      cover.primary at hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y, hyWin, q, hqBody, hqEq⟩ := (Finset.mem_filter.mp ha).2
    let a' : Fin (Fintype.card layout) := Fin.cast hCountEq a
    have hCastBack : Fin.cast hCountEq.symm a' = a := by
      ext; rfl
    refine Finset.mem_image.mpr ⟨a', ?_, by rw [hCastBack]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    -- Geometry: connect `x` and `y` inside `nativeGridPaletteWindow` via `ChargedAtlasComparison`.
    have hxPart : x ∈ tsupport (site.atlas.part o) :=
      physicalGridMask_tsupport site.atlas site.center site.scale gridOrigin coarse o idx hx
    have hxObsWin : x ∈ site.window o := carried o hxPart
    let z₀ : E n := site.chart o x
    have hz₀Body : z₀ ∈ physicalGridSourceBody site.atlas site.center site.scale gridOrigin coarse o idx :=
      ⟨x, hx, rfl⟩
    have hz₀Win : z₀ ∈ nativeGridPaletteWindow live gridOrigin coarse o idx :=
      (nativeGridPaletteWindow_spec (L := live) (o := gridOrigin) (b := coarse) o idx).2.2 hz₀Body
    have hDistZY : dist z₀ y ≤ (2 * ((n : ℝ) + 1)) * (coarse : ℝ) :=
      original_charged_palette_diameter live gridOrigin coarse o idx hz₀Win hyWin
    -- Show `p₁ := (site.chart o).symm y` lies in `site.window (owner (room a').val)`.
    let i := room a'
    let own := site.chart (owner i.val)
    have hSrcA : cover.source a = owner i.val := hSource a
    have hHitAmp : (site.chart o).symm y ∈ tsupport (E₀.amplitude R i) := by
      apply hInAmp a
      exact ⟨q, hqBody, hqEq⟩
    obtain ⟨hw, _, inside, _, _, supports, _⟩ := bumps
    have hJetHit : (site.chart o).symm y ∈
        tsupport (materialPhysicalBump own (R i.val).center ⟨w, hw⟩) := by
      rw [← supports i, ← materialSquareAmplitude_tsupport E₀.amplitudeBase i]
      exact hHitAmp
    obtain ⟨hOwnSrc, hInFour⟩ := materialPhysicalBump_support_read own (R i.val).center ⟨w, hw⟩
      ((inside i).trans inter_subset_right) hJetHit
    have hInRoom : own ((site.chart o).symm y) ∈ (R i.val).active :=
      (inside i (Metric.mem_closedBall.mpr hInFour)).1
    have hInOwnWin : (site.chart o).symm y ∈ site.window (owner i.val) := by
      have hcore : own.symm (own ((site.chart o).symm y)) ∈ site.window (owner i.val) :=
        (interior_subset ((R i.val).source (subset_closure hInRoom))).2
      rwa [own.left_inv hOwnSrc] at hcore
    have hStep : (site.scale : ℝ) * dist (site.chart o x) (site.chart o ((site.chart o).symm y)) ≤ δ_cmp := by
      rw [(site.chart o).right_inv hyWin.1]
      exact (mul_le_of_le_one_left dist_nonneg site.smallScale).trans (hDistZY.trans hCollar)
    obtain ⟨hxOwnSrc, hJump⟩ := compare site.center site.scale o (owner i.val)
      ((site.chart o).symm y) x hInOwnWin hxObsWin ((site.chart o).map_target hyWin.1) hStep
    have hJumpBound : dist (own x) (own ((site.chart o).symm y)) ≤
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) := by
      have hEqDist : dist (site.chart o x) (site.chart o ((site.chart o).symm y)) = dist z₀ y := by
        rw [(site.chart o).right_inv hyWin.1]
      rw [hEqDist] at hJump
      exact hJump.trans (mul_le_mul_of_nonneg_left hDistZY hAnn)
    have hOwnEqQ : own ((site.chart o).symm y) = q := by
      have hTargetQ : q ∈ own.target := by
        have t := hTarget a hqBody
        rw [hSrcA] at t
        exact t
      have hEqSymm : own.symm q = (site.chart o).symm y := by
        change (site.chart (cover.source a)).symm q = (site.chart o).symm y at hqEq
        rw [hSrcA] at hqEq
        exact hqEq
      rw [← hEqSymm, own.right_inv hTargetQ]
    have hDistQCenter : dist (center a') q ≤ reach := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (hReach a hqBody)
    have hOrigEq : originX (owner i.val) = own x := dif_pos hxOwnSrc
    rw [hOrigEq]
    calc
      dist (center a') (own x)
          ≤ dist (center a') q + dist q (own x) := dist_triangle _ _ _
      _ = dist (center a') q + dist (own x) (own ((site.chart o).symm y)) := by
          rw [hOwnEqQ, dist_comm q (own x)]
      _ ≤ reach + A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) :=
          add_le_add hDistQCenter hJumpBound

/-- **Obligation 3 (Band-0 `U₀` `hroomU`)**:
Box-independent visible-room palette bound for Band-0 `U₀` (`d₀ = coarse = √(h^e)`,
`step₀ = coarse * h^par.β`, `w₀ = 33/128 * h^(e/2 - e/640)`), with exact loss `LU = 2 * n * par.β`. -/
theorem band0_roomPaletteBound {n h : ℕ} {M : Type u} {L : Type v}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare (E n)} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (hBumps : E₀.PhysicalBumps R
      (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128))
    (hWidths : ∀ x, E₀.width x ≤
      16 * (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128))
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (coarse step₀ : Pos)
    (hCoarse : (coarse : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hStep₀ : (step₀ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (U₀ : MixedPhysicalWeight Reg n M)
    (hCountEq : U₀.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count))
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U₀)
    (δ_cmp A_cmp : ℝ) (hA : 1 ≤ A_cmp)
    (compare : ChargedAtlasComparison site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hCollar : (2 * ((n : ℝ) + 1)) * (coarse : ℝ) ≤ δ_cmp)
    (hHaloCap : ((128 / 33 : ℝ) * twoBandPaletteRadius n A_cmp) * site.amplitude ^ par.η ≤ 1)
    (hSource : ∀ a : Fin U₀.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (hTarget : ∀ a : Fin U₀.weight.count, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hReach : ∀ a : Fin U₀.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step₀)).symm node.1.2
      coverU.body a ⊆ Metric.closedBall (physicalLatticeSite (step₀ : ℝ) pick.2.val)
        (Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β))))
    (hInAmp : ∀ a : Fin U₀.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      (site.chart (coverU.source a)).symm '' coverU.body a ⊆
        tsupport (E₀.amplitude R ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1))
    (gridOrigin : L → E n) :
    let live := site.withMaterialPhases phase wave
    let CU := band0RoomPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ (o : L) (idx : Fin n → ℤ),
        x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o idx) →
        fourierCellPrimaryPalette live U₀ coverU o
          (nativeGridPaletteWindow live gridOrigin coarse o idx) ⊆ PU := by
  intro live CU LU
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hMnn : 0 ≤ twoBandPaletteRadius n A_cmp := twoBandPaletteRadius_nonneg n hAnn
  have hPos := site.positive
  have hSmall := site.small
  have hBetaPos : 0 < site.amplitude ^ par.β := Real.rpow_pos_of_pos hPos par.β
  have hCoarsePow : (coarse : ℝ) = site.amplitude ^ (blockExponent stage / 2) := by
    rw [hCoarse, Real.sqrt_eq_rpow, ← Real.rpow_mul hPos.le]
    congr 1; ring
  have hHaloExpr :
      Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) ≤
      twoBandPaletteRadius n A_cmp * site.amplitude ^ (blockExponent stage / 2 - par.β) := by
    have hDiv : (coarse : ℝ) * (2 / site.amplitude ^ par.β) =
        2 * site.amplitude ^ (blockExponent stage / 2 - par.β) := by
      rw [hCoarsePow, div_eq_mul_inv (2:ℝ) (site.amplitude ^ par.β), ← Real.rpow_neg hPos.le]
      have hAdd : site.amplitude ^ (blockExponent stage / 2) * site.amplitude ^ (-par.β) =
          site.amplitude ^ (blockExponent stage / 2 - par.β) := by
        rw [← Real.rpow_add hPos, sub_eq_add_neg]
      calc
        site.amplitude ^ (blockExponent stage / 2) * (2 * site.amplitude ^ (-par.β))
            = 2 * (site.amplitude ^ (blockExponent stage / 2) * site.amplitude ^ (-par.β)) := by ring
        _ = 2 * site.amplitude ^ (blockExponent stage / 2 - par.β) := by rw [hAdd]
    have hTerm2 : (coarse : ℝ) ≤ site.amplitude ^ (blockExponent stage / 2 - par.β) := by
      rw [hCoarsePow]
      exact Real.rpow_le_rpow_of_exponent_ge hPos hSmall (by linarith only [par.beta_pos])
    rw [hDiv]
    unfold twoBandPaletteRadius
    have hCoeff2NN : 0 ≤ A_cmp * (2 * ((n : ℝ) + 1)) := by positivity
    calc
      Real.sqrt (n : ℝ) * (2 * site.amplitude ^ (blockExponent stage / 2 - par.β)) +
          A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))
          = (2 * Real.sqrt (n : ℝ)) * site.amplitude ^ (blockExponent stage / 2 - par.β) +
              (A_cmp * (2 * ((n : ℝ) + 1))) * (coarse : ℝ) := by ring
      _ ≤ (2 * Real.sqrt (n : ℝ)) * site.amplitude ^ (blockExponent stage / 2 - par.β) +
            (A_cmp * (2 * ((n : ℝ) + 1))) * site.amplitude ^ (blockExponent stage / 2 - par.β) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hTerm2 hCoeff2NN)
      _ = (2 * Real.sqrt (n : ℝ) + 2 * ((n : ℝ) + 1) * A_cmp) *
            site.amplitude ^ (blockExponent stage / 2 - par.β) := by ring
  have hHaloW :
      Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) ≤
      1 * (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128) := by
    have hLoss : par.η ≤ blockExponent stage / 640 - par.β := (physical_fixed_flight_loss par).1
    have hExpSplit :
        site.amplitude ^ (blockExponent stage / 2 - par.β) ≤
          site.amplitude ^ par.η *
            site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
      rw [← Real.rpow_add hPos]
      apply Real.rpow_le_rpow_of_exponent_ge hPos hSmall
      linarith only [hLoss]
    have hScalePos : 0 ≤ site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) :=
      Real.rpow_nonneg hPos.le _
    calc
      Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
          A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))
          ≤ twoBandPaletteRadius n A_cmp * site.amplitude ^ (blockExponent stage / 2 - par.β) := hHaloExpr
      _ ≤ twoBandPaletteRadius n A_cmp * (site.amplitude ^ par.η *
            site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) :=
          mul_le_mul_of_nonneg_left hExpSplit hMnn
      _ = ((33 / 128 : ℝ) * (((128 / 33 : ℝ) * twoBandPaletteRadius n A_cmp) *
            site.amplitude ^ par.η)) *
            site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) := by ring
      _ ≤ ((33 / 128 : ℝ) * 1) *
            site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
          apply mul_le_mul_of_nonneg_right _ hScalePos
          exact mul_le_mul_of_nonneg_left hHaloCap (by norm_num)
      _ = 1 * (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128) := by ring
  have hHaloRatio :
      (Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))) / (step₀ : ℝ) ≤
      twoBandPaletteRadius n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    have hNum :
        Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
          A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) ≤
        (coarse : ℝ) * (twoBandPaletteRadius n A_cmp * site.amplitude ^ (-par.β)) := by
      have h1 : site.amplitude ^ (blockExponent stage / 2 - par.β) =
          (coarse : ℝ) * site.amplitude ^ (-par.β) := by
        rw [hCoarsePow, ← Real.rpow_add hPos, sub_eq_add_neg]
      calc
        Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
            A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))
            ≤ twoBandPaletteRadius n A_cmp * site.amplitude ^ (blockExponent stage / 2 - par.β) := hHaloExpr
        _ = (coarse : ℝ) * (twoBandPaletteRadius n A_cmp * site.amplitude ^ (-par.β)) := by rw [h1]; ring
    have hDivEq : ((coarse : ℝ) * (twoBandPaletteRadius n A_cmp * site.amplitude ^ (-par.β))) /
        ((coarse : ℝ) * site.amplitude ^ par.β) =
        twoBandPaletteRadius n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
      have h2b : site.amplitude ^ (-par.β) / site.amplitude ^ par.β =
          site.amplitude ^ (-(2 : ℝ) * par.β) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hPos.le, ← Real.rpow_add hPos]
        congr 1; ring
      rw [mul_div_mul_left _ _ coarse.property.ne', mul_div_assoc, h2b]
    rw [hStep₀]
    exact (div_le_div_of_nonneg_right hNum (mul_pos coarse.property hBetaPos).le).trans_eq hDivEq
  have hMain := visible_room_palette_bound_of_charged_cover E₀ order stage par
    (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    hBumps hWidths sheets angles sheetBound coarse step₀ coarse atoms angleBound
    phase wave U₀ hCountEq coverU δ_cmp A_cmp hA compare carried hCollar
    1 (twoBandPaletteRadius n A_cmp) zero_le_one hMnn hHaloW hHaloRatio
    hSource hTarget hReach hInAmp gridOrigin
  intro x
  obtain ⟨PU, hCard, hSub⟩ := hMain x
  refine ⟨PU, ?_, hSub⟩
  have hExpEq : -(2 * (n : ℝ) * par.β) = -(LU : ℝ) := by
    change -(2 * (n : ℝ) * par.β) = -((((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * par.β)
    push_cast
    ring
  rw [← hExpEq]
  exact hCard

/-- **Obligation 3 (Band-1 `P₀` `hroomP₀`)**:
Box-independent visible-room palette bound for Band-1 `P₀` (`d₁ = √site.δ = coarse * h^par.β`,
`step₁ = d₁ * h^par.β`, `w₁ = coarse = d₀`), with exact loss `LP = 2 * n * par.β` and
**ZERO extra halo-to-width amplitude cap** (`h^par.β` cancels algebraically in `d₁ / h^par.β = d₀`!). -/
theorem band1_roomPaletteBound {n h : ℕ} {M : Type u} {L : Type v}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare (E n)} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀₂ : ReachedGaussianPartition R₂) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (coarse d₁ step₁ : Pos)
    (hCoarse : (coarse : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hFine : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (hStep₁ : (step₁ : ℝ) = (d₁ : ℝ) * site.amplitude ^ par.β)
    (hBumps : E₀₂.PhysicalBumps R₂ (coarse : ℝ))
    (hWidths : ∀ x, E₀₂.width x ≤ 16 * (coarse : ℝ))
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.count ≤ sheets)
    (atoms : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      OriginalAngularAtoms (E₀₂.gaussian R₂ order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (P₀ : MixedPhysicalWeight Reg n M)
    (hCountEq : P₀.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀₂.labels,
      Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))), Fin 1 × Fin (atoms j.1 j.2).count))
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P₀)
    (δ_cmp A_cmp : ℝ) (hA : 1 ≤ A_cmp)
    (compare : ChargedAtlasComparison site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hCollar : (2 * ((n : ℝ) + 1)) * (coarse : ℝ) ≤ δ_cmp)
    (hSource : ∀ a : Fin P₀.weight.count,
      let layout := Σ j : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverP.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (hTarget : ∀ a : Fin P₀.weight.count, coverP.body a ⊆ (site.chart (coverP.source a)).target)
    (hReach : ∀ a : Fin P₀.weight.count,
      let layout := Σ j : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀₂.chargedGridIndex R₂ node.1.1 step₁)).symm node.1.2
      coverP.body a ⊆ Metric.closedBall (physicalLatticeSite (step₁ : ℝ) pick.2.val)
        (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β))))
    (hInAmp : ∀ a : Fin P₀.weight.count,
      let layout := Σ j : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      (site.chart (coverP.source a)).symm '' coverP.body a ⊆
        tsupport (E₀₂.amplitude R₂ ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1))
    (gridOrigin : L → E n) :
    let live := site.withMaterialPhases phase wave
    let CP := band1RoomPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles
    let LP : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ (o : L) (idx : Fin n → ℤ),
        x ∈ tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse o idx) →
        fourierCellPrimaryPalette live P₀ coverP o
          (nativeGridPaletteWindow live gridOrigin coarse o idx) ⊆ PP := by
  intro live CP LP
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hMnn : 0 ≤ twoBandPaletteRadius n A_cmp := twoBandPaletteRadius_nonneg n hAnn
  have hPos := site.positive
  have hBetaPos : 0 < site.amplitude ^ par.β := Real.rpow_pos_of_pos hPos par.β
  have hd₁Eq : (d₁ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β := by
    rw [hFine, hCoarse, Real.rpow_add hPos,
      Real.sqrt_mul (Real.rpow_nonneg hPos.le _)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPos.le]
    congr 1; ring
  have hStep₁Eq : (step₁ : ℝ) = (coarse : ℝ) * site.amplitude ^ ((2 : ℝ) * par.β) := by
    rw [hStep₁, hd₁Eq, mul_assoc, ← Real.rpow_add hPos]
    congr 2; ring
  have hHaloExact :
      Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)) +
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) =
      twoBandPaletteRadius n A_cmp * (coarse : ℝ) := by
    rw [hd₁Eq]
    unfold twoBandPaletteRadius
    have hCancel : ((coarse : ℝ) * site.amplitude ^ par.β) * (2 / site.amplitude ^ par.β) =
        2 * (coarse : ℝ) := by
      field_simp [hBetaPos.ne']
    rw [hCancel]
    ring
  have hHaloW :
      Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)) +
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ)) ≤
      twoBandPaletteRadius n A_cmp * (coarse : ℝ) := hHaloExact.le
  have hHaloRatio :
      (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)) +
        A_cmp * ((2 * ((n : ℝ) + 1)) * (coarse : ℝ))) / (step₁ : ℝ) ≤
      twoBandPaletteRadius n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    rw [hHaloExact, hStep₁Eq]
    apply le_of_eq
    have hNeg : (site.amplitude ^ ((2 : ℝ) * par.β))⁻¹ = site.amplitude ^ (-(2 : ℝ) * par.β) := by
      rw [← Real.rpow_neg hPos.le]; congr 1; ring
    rw [mul_comm (twoBandPaletteRadius n A_cmp) (coarse : ℝ),
      mul_div_mul_left _ _ coarse.property.ne', div_eq_mul_inv, hNeg]
  have hMain := visible_room_palette_bound_of_charged_cover E₀₂ order stage par
    (coarse : ℝ) hBumps hWidths sheets angles sheetBound d₁ step₁ coarse atoms angleBound
    phase wave P₀ hCountEq coverP δ_cmp A_cmp hA compare carried hCollar
    (twoBandPaletteRadius n A_cmp) (twoBandPaletteRadius n A_cmp) hMnn hMnn hHaloW hHaloRatio
    hSource hTarget hReach hInAmp gridOrigin
  intro x
  obtain ⟨PP, hCard, hSub⟩ := hMain x
  refine ⟨PP, ?_, hSub⟩
  have hExpEq : -(2 * (n : ℝ) * par.β) = -(LP : ℝ) := by
    change -(2 * (n : ℝ) * par.β) = -((((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * par.β)
    push_cast
    ring
  rw [← hExpEq]
  exact hCard

/-- **Obligation 3 (Combined Rate Inequalities)**:
Packages `(CU, CP, LU, LP, C, L')` matching EVERY single inequality required by
`Neon2DrivenPhaseClosure.physicalQuarticPacketSolve_of_unscaled_driven_twoTier` lines 1590–1594. -/
theorem twoBand_palette_rate_budget {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (coverCountRate coverLoss CU CP C_cnt L_cnt : ℝ≥0)
    (hCoverLoss : coverLoss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩)
    (hCcnt : max coverCountRate (CU + CP) ≤ C_cnt)
    (hLcnt : (n : ℝ≥0) * 2 ≤ L_cnt) :
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let LP : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let C : ℝ≥0 := max coverCountRate (CU + CP)
    let L' : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    coverCountRate ≤ C ∧ coverLoss ≤ L' ∧
      CU + CP ≤ C ∧ LU ≤ L' ∧ LP ≤ L' ∧
      C ≤ C_cnt ∧ (L' : ℝ) ≤ (L_cnt : ℝ) * (par.β + par.η) := by
  intro LU LP C L'
  refine ⟨le_max_left _ _, hCoverLoss.le, le_max_right _ _, le_rfl, le_rfl, hCcnt, ?_⟩
  have h1 : (L' : ℝ) = ((n : ℝ≥0) * 2 : ℝ≥0) * par.β := by
    rfl
  have h2 : (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) ≤ (L_cnt : ℝ) := hLcnt
  rw [h1]
  calc
    (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * par.β
        ≤ (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * (par.β + par.η) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right par.eta_pos.le) (NNReal.coe_nonneg _)
    _ ≤ (L_cnt : ℝ) * (par.β + par.η) :=
          mul_le_mul_of_nonneg_right h2 (add_nonneg par.beta_pos.le par.eta_pos.le)

end RoomPaletteBounds

/-! ## Section 2: Unconditional `NativePacketBound` & `degree` Margin for Band-0 `U₀` and Band-1 `P₀` -/

section NativeVelocityMargins

/-- Universal spare exponent margins for ANY `par : PhysicalFeedbackParameters n stage`:
since `2 * n * par.β ≤ (32 / 10000) * blockExponent stage / 4 ≤ 1 / 3125`, the active velocity loss
`(3 / 2) * n * par.β` leaves universal positive spare margins `≥ 1 / 100` below `1 / 80 < 1 / 40`
and `≥ 1 / 4` below `3 / 8`! -/
theorem physicalFeedback_three_halves_beta_bounds {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) :
    (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100 ≤ 1 / 80 ∧
    (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100 ≤ 1 / 40 ∧
    (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4 ≤ 3 / 8 := by
  have hdet := par.determinant_loss
  unfold physicalFeedbackMargin at hdet
  have hblk : blockExponent stage / 32 ≤ 1 / 80 := blockExponent_div_32_le stage
  have hsmall : (3 / 2 : ℝ) * (n : ℝ) * par.β ≤ 1 / 1000 := by
    linarith only [hdet, hblk, par.eta_pos, par.beta_pos]
  exact ⟨by linarith only [hsmall], by linarith only [hsmall], by linarith only [hsmall]⟩

/-- Scale a `NativePacketBound` by any nonnegative scalar `c ≥ 0` on a smooth manifold field. -/
theorem nativePacketBound_const_smul {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {e : OpenPartialHomeomorph M (E n)} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    {z : E n} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ} {f : M → E (criticalDim n)}
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ f)
    {c P : ℝ} (hc : 0 ≤ c) (hP : NativePacketBound e z m δ f P) :
    NativePacketBound e z m δ (c • f) (c * P) := by
  refine ⟨?_, ?_⟩
  · change ‖c • f (e.symm z)‖ ≤ c * P
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hP.1 hc
  · intro j hj
    have hsm : ContDiffAt ℝ ∞ (f ∘ (e.symm : E n → M)) z :=
      ((hf (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt
    have hEq : (c • f) ∘ (e.symm : E n → M) = (fun v => c • (f ∘ (e.symm : E n → M)) v) := rfl
    rw [hEq, iteratedFDerivWithin_of_isOpen _ e.open_target hz,
      iteratedFDeriv_const_smul_apply' (hsm.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have hBase := hP.2 j hj
    rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz] at hBase
    calc
      δ ^ j * (c * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : E n → M)) z‖)
          = c * (δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : E n → M)) z‖) := by ring
      _ ≤ c * P := mul_le_mul_of_nonneg_left hBase hc

/-- Transfer a `SampledGaussianMaterial` native bound on ANY compact body `K ⊆ e.target` (with
`e.symm '' K ⊆ site.window srcIdx` and `tsupport R, tsupport I ⊆ e.symm '' K`) to ANY observer
chart `(site.chart b, z)` at scale `site.δ ≤ wave`. -/
theorem sampledGaussianMaterial_observed_native_body {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (site : MixedPhysicalSite Reg «ι» n M) (srcIdx : «ι») (K : Set (E n))
    (R I : M → E (criticalDim n))
    (hRsmooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ R)
    (hIsmooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ I)
    (hTarget : K ⊆ (site.chart srcIdx).target)
    (hWindow : (site.chart srcIdx).symm '' K ⊆ site.window srcIdx)
    (hRsupp : tsupport R ⊆ (site.chart srcIdx).symm '' K)
    (hIsupp : tsupport I ⊆ (site.chart srcIdx).symm '' K)
    {φ : E n → ℝ} {wave : ℝ} {g : ℕ}
    (raw : SampledGaussianMaterial (site.chart srcIdx) K R I φ wave g)
    (hSmall : (raw.spatial : ℝ) ≤ 1) (hBand : site.δ ≤ wave)
    (b : «ι») (z : E n) (hz : z ∈ site.obs b) :
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside g
    let P := spatialPrimaryNativePrice g ‖raw.frequency‖ raw.profile
    let budget := if (site.chart b).symm z ∈ (site.chart srcIdx).symm '' K then
      packetTransitionPrice T g * P else 0
    NativePacketBound (site.chart b) z g site.δ R budget ∧
      NativePacketBound (site.chart b) z g site.δ I budget := by
  classical
  intro T P budget
  have obs := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart srcIdx) (site.center srcIdx) site.scale
  have hd := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hδ : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
  have smallWave : wave ≤ 1 := by
    rw [raw.width]
    exact pow_le_one₀ raw.spatial.property.le hSmall
  by_cases active : (site.chart b).symm z ∈ (site.chart srcIdx).symm '' K
  · have mem := hWindow active
    obtain ⟨y, hy, eq⟩ := active
    have src := eq ▸ (site.chart srcIdx).map_target (hTarget hy)
    have atY : (site.chart srcIdx) ((site.chart b).symm z) = y := by
      rw [← eq, (site.chart srcIdx).right_inv (hTarget hy)]
    have localJets := raw.native_pair hSmall hδ hBand y hy
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g
    have moved (f : M → E (criticalDim n))
        (sm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ f)
        (bound : NativePacketBound (site.chart srcIdx) y g site.δ f P) :=
      nativePacketBound_chart_transition (site.chart srcIdx) (site.chart b) he hd f sm z obs src
        g site.δ hδ (hBand.trans smallWave) T P tr.1
        (fun p hp hpg => tr.2 site.center site.scale site.smallScale srcIdx b z hz mem p hp (by omega))
        (atY.symm ▸ bound)
    have present : (site.chart b).symm z ∈ (site.chart srcIdx).symm '' K := ⟨y, hy, eq⟩
    simpa only [budget, if_pos present] using
      And.intro (moved R hRsmooth localJets.1) (moved I hIsmooth localJets.2)
  · simpa only [budget, if_neg active] using And.intro
      (nativePacketBound_off_support R (site.chart b) z obs (fun h => active (hRsupp h)) g site.δ)
      (nativePacketBound_off_support I (site.chart b) z obs (fun h => active (hIsupp h)) g site.δ)

/-- Pure pre-state velocity sum coefficient for `charged_lattice_native_packet_bounds`, independent
of the failed state `(r, p)` and `h`. -/
def twoBandNativeVelocityCoeff {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [Fintype L]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (g : ℕ) (rate value : ℝ) (hRatePos : 0 < rate) (sheets angles : ℕ)
    (mass strengthCap : ℝ) : ℝ :=
  let countRate := (primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * angles) 2 2).coefficient
  let T := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g
  let fee := (2 : ℝ) ^ (g + 1) * materialNativeAmplitudePrice atlas geometry (g + 1) *
    ((groundParameterMenu n rate value hRatePos).positionPrice (g + 1) : ℝ)
  let P_tr := packetTransitionPrice T g * spatialPrimaryNativePrice g value fee
  let M_mag := Real.sqrt (max 0 mass) * Real.sqrt (max 0 mass * max 0 strengthCap)
  (countRate : ℝ) * (M_mag * P_tr)

theorem twoBandNativeVelocityCoeff_nonneg {n : ℕ} {M : Type u} {L : Type v} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [Fintype L]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (g : ℕ) (rate value : ℝ) (hRatePos : 0 < rate) (sheets angles : ℕ)
    (mass strengthCap : ℝ) :
    0 ≤ twoBandNativeVelocityCoeff atlas geometry g rate value hRatePos sheets angles mass strengthCap := by
  unfold twoBandNativeVelocityCoeff
  have hT : 0 ≤ atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g :=
    zero_le_one.trans (atlas.integerPacketTransitionCost_spec geometry.window geometry.closed geometry.inside g).1
  have hTr : 0 ≤ packetTransitionPrice
      (atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g) g := by
    unfold packetTransitionPrice; positivity
  have hAmp : 0 ≤ materialNativeAmplitudePrice atlas geometry (g + 1) := by
    let transitions := compact_material_native_transition_price atlas.chart atlas.smoothChart geometry.window
      (fun j => (geometry.closed j).isCompact) geometry.inside (g + 1)
    exact (quantitative_material_amplitude_observer_prices.{u, u} (n := n) (M := M) (g + 1)
      (physicalMaterialOverlap (n := n) M L) transitions.choose transitions.choose_spec.1).choose_spec.1.le
  have hFee : 0 ≤ (2 : ℝ) ^ (g + 1) * materialNativeAmplitudePrice atlas geometry (g + 1) *
      ((groundParameterMenu n rate value hRatePos).positionPrice (g + 1) : ℝ) := by positivity
  have hP : 0 ≤ spatialPrimaryNativePrice g value
      ((2 : ℝ) ^ (g + 1) * materialNativeAmplitudePrice atlas geometry (g + 1) *
        ((groundParameterMenu n rate value hRatePos).positionPrice (g + 1) : ℝ)) := by
    unfold spatialPrimaryNativePrice; positivity
  positivity

/-- **Obligations 1a & 2a (Unified Band-0 & Band-1 Unconditional `NativePacketBound` + Active Sum)**:
Applies identically to BOTH Band-0 `U₀` (`x = blockExponent stage`, `site.δ ≤ d₀^2`) and Band-1 `P₀`
(`x = blockExponent stage + 2 * par.β`, `site.δ = d₁^2`, arbitrary label `lbl`), proving
unconditional `NativePacketBound` at `site.δ` with active sum `≤ C_nat * h ^ (-((3 / 2) * n * par.β))`. -/
theorem charged_lattice_native_packet_bounds {n h : ℕ} {M : Type u} {L : Type v}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare (E n)} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order p g stage : ℕ) (C : ℝ)
    (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (step : Pos) (hStep : (step : ℝ) = Real.sqrt (site.amplitude ^ x) * site.amplitude ^ par.β)
    (w : Pos) (hWithin : Real.sqrt (site.amplitude ^ x) ≤ (w : ℝ)) (hBumps : E₀.PhysicalBumps R w)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (hRatePos : 0 < rate)
    (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    (mass strengthCap : ℝ)
    (hWeight : ∀ i l j, (atoms i l).weight j ≤ mass)
    (hDensity : ∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (hStrength : ∀ (i : ↥E₀.labels) a c, c ∈ (E₀.equation R i).domain →
      E₀.actualStrength R order p C i a
        (Real.sqrt (site.amplitude ^ x)) c ≤
        strengthCap) :
    let d : Pos := ⟨Real.sqrt (site.amplitude ^ x),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let W : QuarticWeight n M := originalSiteLatticeWeight atoms prim (fun _ => (d : ℝ) ^ 2)
    let C_nat := twoBandNativeVelocityCoeff site.atlas ⟨site.window, site.closed, site.inside⟩
      g rate value hRatePos sheets angles mass strengthCap
    ∀ (b : L) (z : E n), z ∈ site.obs b →
      ∃ packetPrice : Fin W.count → ℝ,
        (∀ a, NativePacketBound (site.chart b) z g site.δ (W.realField a) (packetPrice a) ∧
          NativePacketBound (site.chart b) z g site.δ (W.imagField a) (packetPrice a)) ∧
        ∑ a, packetPrice a ≤ C_nat * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
  classical
  intro d prim W C_nat b z hz
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin W.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a : Fin W.count => (enum a).1.1
  let pick := fun a : Fin W.count =>
    (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let angle := fun a : Fin W.count => (enum a).2.2
  let center := fun a : Fin W.count => physicalLatticeSite (step : ℝ) (pick a).2.val
  let Kbody := fun a : Fin W.count => E₀.chargedGridBody R order par (x := x) site.positive
    (room a) (pick a).1 (center a)
  let srcIdx := fun a : Fin W.count => owner (room a).val
  have hc (a : Fin W.count) : center a ∈ (E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let jac : ℝ := ((step : ℝ) / (d : ℝ)) ^ n
  let mag := fun a : Fin W.count =>
    Real.sqrt ((atoms (room a) (enum a).1.2).weight (angle a)) *
      Real.sqrt (jac * ((R (room a).val).packet.density (pick a).1 : ℝ) *
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside g
  let fee := (2 : ℝ) ^ (g + 1) *
    materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (g + 1) *
    ((groundParameterMenu n rate value hRatePos).positionPrice (g + 1) : ℝ)
  let P_tr := packetTransitionPrice T g * spatialPrimaryNativePrice g value fee
  have hT0 : 0 ≤ T :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g).1
  have hTr0 : 0 ≤ packetTransitionPrice T g := by unfold packetTransitionPrice; positivity
  have hAmp0 : 0 ≤ materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (g + 1) := by
    let geom : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let transitions := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart geom.window
      (fun j => (geom.closed j).isCompact) geom.inside (g + 1)
    exact (quantitative_material_amplitude_observer_prices.{u, u} (n := n) (M := M) (g + 1)
      (physicalMaterialOverlap (n := n) M L) transitions.choose transitions.choose_spec.1).choose_spec.1.le
  have hFee0 : 0 ≤ fee := by dsimp only [fee]; positivity
  have hP0 : 0 ≤ spatialPrimaryNativePrice g value fee := by
    unfold spatialPrimaryNativePrice; positivity
  have hPtr0 : 0 ≤ P_tr := mul_nonneg hTr0 hP0
  have hBandWave : site.δ ≤ (d : ℝ) ^ 2 := by
    change site.amplitude ^ site.exponent ≤ (Real.sqrt (site.amplitude ^ x)) ^ 2
    rw [Real.sq_sqrt (Real.rpow_nonneg site.positive.le _), hSiteExp]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases band with rfl | rfl
    · linarith only [par.beta_pos]
    · exact le_rfl
  -- Active mode finset using `Kbody` (identical to `cover.body`!).
  let occ : Finset (Fin W.count) := activeIntegerPacketModes site.chart srcIdx Kbody b z
  -- Bound `occ.card` using `E₀.grid_cover_with_data` or directly the exact same active count!
  have hOccCard : (occ.card : ℝ) ≤
      ((primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * angles) 2 2).coefficient : ℝ) *
        site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
    -- We construct the exact cover via `twoBand_active_grid_count` just like `grid_cover_with_data`!
    obtain ⟨hw, _, _, _, overlap, supportEq, _⟩ := hBumps
    let patch := fun i : ↥E₀.labels =>
      materialPhysicalBump (site.chart (owner i.val)) (R i.val).center ⟨(w : ℝ), hw⟩
    let point : M := (site.chart b).symm z
    let kept : Finset ↥E₀.labels := Finset.univ.filter (fun i => point ∈ tsupport (patch i))
    have hBodies (a : Fin W.count) := E₀.charged_grid_position_body R order p C par band
      site.positive (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac
      (atoms (room a) (enum a).1.2) (angle a)
    have hKeeps (a : Fin W.count) (ha : a ∈ occ) : room a ∈ kept := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hSuppEq : tsupport (E₀.amplitude R (room a)) = tsupport (patch (room a)) :=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
      rw [← hSuppEq]
      exact (hBodies a).2.2.2.2.1 (Finset.mem_filter.mp ha).2
    let idx := fun a : Fin W.count => -(pick a).2.val
    let sites (i : ↥E₀.labels) := physicalLatticeSites
      (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
    have inj : Injective (fun a : Fin W.count => (room a, (pick a).1.val, (angle a).val, idx a)) :=
      (twoBand_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
        sites (fun i l => (atoms i l).count)).comp enum.injective
    let radius : ℝ := 2 * site.amplitude ^ (-(2 : ℝ) * par.β)
    let coord (i : ↥E₀.labels) : Fin n → ℝ :=
      fun k => ((step : ℝ)⁻¹ • ((site.chart (owner i.val)) point - (0 : E n))) k
    have hNear (a : Fin W.count) (ha : a ∈ occ) : ∀ k, |coord (room a) k - (idx a k : ℝ)| ≤ radius := by
      obtain ⟨y, hy, back⟩ := (Finset.mem_filter.mp ha).2
      have chartEq : (site.chart (srcIdx a)) point = y := by
        unfold point
        rw [← back]
        exact (site.chart (srcIdx a)).right_inv ((hBodies a).2.1 hy)
      have cutB : ∀ y ∈ tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,
          ∀ k : Fin n, |y k| ≤ ((2 : ℝ≥0) : ℝ) := by
        intro v hv k
        have inside : v ∈ Metric.closedBall (0 : E n) 2 := (R (room a).val).ground.cutSupport hv
        have close : ‖v‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using inside
        exact (PiLp.norm_apply_le v k).trans close
      have scaled : (d : ℝ) * (2 / site.amplitude ^ par.β) = (step : ℝ) * radius := by
        rw [hStep]
        change (d : ℝ) * (2 / site.amplitude ^ par.β) =
          ((d : ℝ) * site.amplitude ^ par.β) * (2 * site.amplitude ^ (-(2 : ℝ) * par.β))
        rw [show -(2 : ℝ) * par.β = (-par.β) + (-par.β) by ring,
          Real.rpow_add site.positive, Real.rpow_neg site.positive.le]
        field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne']
      intro k
      change |((step : ℝ)⁻¹ • ((site.chart (srcIdx a)) point - (0 : E n))) k - (idx a k : ℝ)| ≤ radius
      rw [chartEq]
      refine primaryGrid_coordinate_bound (0 : E n) y step (idx a) ?_ k
      intro j
      rw [← show center a = nativeGridCenter (0 : E n) step (idx a) from
        physicalLatticeSite_original step _]
      exact ((hBodies a).2.2.2.2.2 (2 : ℝ≥0) cutB y hy j).trans_eq scaled
    have hRaw : (occ.card : ℝ) ≤
        ((physicalMaterialOverlap (n := n) M L * sheets * angles : ℕ) : ℝ) * (2 * radius + 5) ^ n :=
      twoBand_active_grid_count occ kept room (fun a => (pick a).1.val) (fun a => (angle a).val)
        idx inj (physicalMaterialOverlap (n := n) M L) sheets angles (overlap point) hKeeps
        (fun a _ => (pick a).1.isLt.trans_le (sheetBound (room a)))
        (fun a _ => (angle a).isLt.trans_le (angleBound (room a) (enum a).1.2))
        coord (mul_nonneg (by norm_num) (Real.rpow_nonneg site.positive.le _)) hNear
    have hPaid := primaryGridCountRate_pays occ (physicalMaterialOverlap (n := n) M L * sheets * angles)
      (2 : ℝ≥0) 2 (δ := site.δ) site.positive site.small par.beta_pos.le hRaw
    have hBound := hPaid.bound
    have hExpEq : -(((primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * angles) 2 2).loss : ℝ)) *
        par.β = -(2 * (n : ℝ) * par.β) := by
      simp only [primaryGridCountRate, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]; ring
    simpa only [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one,
      hExpEq] using hBound
  -- Per-mode `NativePacketBound` price.
  let price : Fin W.count → ℝ := fun a => if a ∈ occ then mag a * P_tr else 0
  refine ⟨price, ?_, ?_⟩
  · intro a
    have hRec := E₀.charged_site_sampled_material_with_buffer R order p g C
      (room a) (pick a).1 (cut _) rate value hRatePos (early _) par band site.positive site.small
      (admitted _ _) w hWithin hBumps site.smallScale (center a) (hc a) jac
      (atoms (room a) (enum a).1.2) (angle a)
    obtain ⟨_, _, _, _, _, _, _, hCarried, data, _, hDataWidth, _, hFreqCap, hProfEq, hRealEq, hImagEq⟩ := hRec
    have hBodies := E₀.charged_grid_position_body R order p C par band site.positive
      (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
    let G_room := E₀.gaussian R order (room a)
    let Q := powerGaussianFamily G_room (2 * par.β / x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let field := materialAmplitudePrimary ((Q.plan (pick a).1).family d (center a))
      (E₀.amplitude R (room a)) ((E₀.amplitude_data R).1 (room a)).1
    let θ := (atoms (room a) (enum a).1.2).point (angle a)
    have hWReal : W.realField a = mag a • field.realPosition θ := hRealEq
    have hWImag : W.imagField a = mag a • field.imagPosition θ := hImagEq
    have hSmR : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (field.realPosition θ) :=
      field.realSmooth θ
    have hSmI : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (field.imagPosition θ) :=
      field.imagSmooth θ
    have hMagNN : 0 ≤ mag a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hObsChart := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    by_cases ha : a ∈ occ
    · have hMemK : (site.chart b).symm z ∈ (site.chart (srcIdx a)).symm '' Kbody a :=
        (Finset.mem_filter.mp ha).2
      have hSmallD : (data.spatial : ℝ) ≤ 1 := by
        rw [hDataWidth]; exact (admitted (room a) (pick a).1).1
      -- Apply `data.native_pair` + `nativePacketBound_chart_transition` directly on `field.realPosition/imagPosition`!
      have hMemWin : (site.chart b).symm z ∈ site.window (srcIdx a) := hCarried hMemK
      obtain ⟨y, hy, hyeq⟩ := hMemK
      have hInSrc := hyeq ▸ (site.chart (srcIdx a)).map_target (hBodies.2.1 hy)
      have hAtY : (site.chart (srcIdx a)) ((site.chart b).symm z) = y := by
        rw [← hyeq, (site.chart (srcIdx a)).right_inv (hBodies.2.1 hy)]
      have hLocal := data.native_pair hSmallD (Real.rpow_pos_of_pos site.positive _).le hBandWave y hy
      have hTr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g
      have hHe := nativeChart_mem_maximalAtlas (site.atlas.smoothChart (srcIdx a)) (site.center (srcIdx a)) site.scale
      have hHd := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
      have hSmallWave : (d : ℝ) ^ 2 ≤ 1 :=
        pow_le_one₀ d.property.le (admitted (room a) (pick a).1).1
      have hCapP : spatialPrimaryNativePrice g ‖data.frequency‖ data.profile ≤
          spatialPrimaryNativePrice g value fee := by
        unfold spatialPrimaryNativePrice
        have hf : (max 1 ‖data.frequency‖) ^ (g + 1) ≤ (max 1 value) ^ (g + 1) :=
          pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hFreqCap) (g + 1)
        rw [hProfEq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) hFee0)
          (by norm_num)
      have hMoved (f : M → E (criticalDim n))
          (sm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ f)
          (bound : NativePacketBound (site.chart (srcIdx a)) y g site.δ f
            (spatialPrimaryNativePrice g ‖data.frequency‖ data.profile)) :
          NativePacketBound (site.chart b) z g site.δ f P_tr := by
        have hM := nativePacketBound_chart_transition (site.chart (srcIdx a)) (site.chart b)
          hHe hHd f sm z hObsChart hInSrc g site.δ (Real.rpow_pos_of_pos site.positive _).le
          (hBandWave.trans hSmallWave) T _ hTr.1
          (fun p' hp' hpg' => hTr.2 site.center site.scale site.smallScale (srcIdx a) b z hz hMemWin p' hp' (by omega))
          (hAtY.symm ▸ bound)
        have hLe : packetTransitionPrice T g * spatialPrimaryNativePrice g ‖data.frequency‖ data.profile ≤ P_tr :=
          mul_le_mul_of_nonneg_left hCapP hTr0
        exact ⟨hM.1.trans hLe, fun j hj => (hM.2 j hj).trans hLe⟩
      rw [show price a = mag a * P_tr from if_pos ha, hWReal, hWImag]
      exact ⟨nativePacketBound_const_smul hHd hObsChart hSmR hMagNN (hMoved _ hSmR hLocal.1),
        nativePacketBound_const_smul hHd hObsChart hSmI hMagNN (hMoved _ hSmI hLocal.2)⟩
    · have hNotMem : (site.chart b).symm z ∉ (site.chart (srcIdx a)).symm '' Kbody a := by
        intro hmem
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      rw [show price a = 0 from if_neg ha]
      exact ⟨nativePacketBound_off_support (W.realField a) (site.chart b) z hObsChart
          (fun h => hNotMem (hBodies.2.2.1 h)) g site.δ,
        nativePacketBound_off_support (W.imagField a) (site.chart b) z hObsChart
          (fun h => hNotMem (hBodies.2.2.2.1 h)) g site.δ⟩
  · -- Sum `∑ a, price a = ∑ a ∈ occ, mag a * P_tr ≤ C_nat * h ^ (-((3 / 2) * n * par.β))`.
    have hJac : jac = site.amplitude ^ ((n : ℝ) * par.β) := by
      dsimp only [jac]
      have hRatio : (step : ℝ) / (d : ℝ) = site.amplitude ^ par.β := by
        rw [hStep]
        exact mul_div_cancel_left₀ _ d.property.ne'
      rw [hRatio, ← Real.rpow_mul_natCast site.positive.le]
      congr 1; ring
    have hSqrtJac : Real.sqrt jac = site.amplitude ^ ((n : ℝ) * par.β / 2) := by
      rw [hJac, Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
      congr 1; ring
    let M_mag : ℝ := Real.sqrt (max 0 mass) * Real.sqrt (max 0 mass * max 0 strengthCap)
    have hMagLe (a : Fin W.count) : mag a ≤ M_mag * site.amplitude ^ ((n : ℝ) * par.β / 2) := by
      dsimp only [mag, M_mag]
      have hw1 : (atoms (room a) (enum a).1.2).weight (angle a) ≤ max 0 mass :=
        (hWeight _ _ _).trans (le_max_right 0 mass)
      have hd1 : ((R (room a).val).packet.density (pick a).1 : ℝ) ≤ max 0 mass :=
        (hDensity _ _).trans (le_max_right 0 mass)
      have hs1 : max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)) ≤ max 0 strengthCap :=
        max_le_max_left 0 (hStrength _ _ _ (hc a))
      have hJacNN : 0 ≤ jac := by rw [hJac]; exact Real.rpow_nonneg site.positive.le _
      have hProd : jac * ((R (room a).val).packet.density (pick a).1 : ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)) ≤
          jac * (max 0 mass * max 0 strengthCap) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hJacNN
        exact mul_le_mul hd1 hs1 (le_max_left _ _) (le_max_left _ _)
      calc
        Real.sqrt ((atoms (room a) (enum a).1.2).weight (angle a)) *
            Real.sqrt (jac * ((R (room a).val).packet.density (pick a).1 : ℝ) *
              max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
            ≤ Real.sqrt (max 0 mass) * Real.sqrt (jac * (max 0 mass * max 0 strengthCap)) :=
              mul_le_mul (Real.sqrt_le_sqrt hw1) (Real.sqrt_le_sqrt hProd)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (max 0 mass) * (Real.sqrt jac * Real.sqrt (max 0 mass * max 0 strengthCap)) := by
              rw [Real.sqrt_mul hJacNN]
        _ = (Real.sqrt (max 0 mass) * Real.sqrt (max 0 mass * max 0 strengthCap)) *
              site.amplitude ^ ((n : ℝ) * par.β / 2) := by
              rw [hSqrtJac]; ring
    have hSumEq : (∑ a : Fin W.count, price a) = ∑ a ∈ occ, mag a * P_tr := by
      dsimp only [price]
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp
    have hMmagNN : 0 ≤ M_mag := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hCombinePow : site.amplitude ^ (-(2 * (n : ℝ) * par.β)) *
        site.amplitude ^ ((n : ℝ) * par.β / 2) =
        site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
      rw [← Real.rpow_add site.positive]
      congr 1; ring
    rw [hSumEq]
    calc
      ∑ a ∈ occ, mag a * P_tr
          ≤ ∑ _a ∈ occ, (M_mag * site.amplitude ^ ((n : ℝ) * par.β / 2)) * P_tr :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hMagLe a) hPtr0
      _ = (occ.card : ℝ) * ((M_mag * P_tr) * site.amplitude ^ ((n : ℝ) * par.β / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (((primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * angles) 2 2).coefficient : ℝ) *
            site.amplitude ^ (-(2 * (n : ℝ) * par.β))) *
            ((M_mag * P_tr) * site.amplitude ^ ((n : ℝ) * par.β / 2)) :=
            mul_le_mul_of_nonneg_right hOccCard (mul_nonneg (mul_nonneg hMmagNN hPtr0)
              (Real.rpow_nonneg site.positive.le _))
      _ = C_nat * (site.amplitude ^ (-(2 * (n : ℝ) * par.β)) *
            site.amplitude ^ ((n : ℝ) * par.β / 2)) := by
            dsimp only [C_nat, twoBandNativeVelocityCoeff, T, fee, P_tr, M_mag]
            ring
      _ = C_nat * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by rw [hCombinePow]

/-- **Obligation 1a (`degree` margin for Band-0 `U₀`, `K = 1` at `1/2 - 1/40`)**. -/
theorem band0_native_degree_margin {n stage : ℕ} {h δ C_nat S_sum : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h) (h1 : h ≤ 1)
    (hSum : S_sum ≤ C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hAbsorb : C_nat * h ^ (1 / 100 : ℝ) ≤ 1) :
    |Real.sqrt h| ^ (0 + 1) * (0 + S_sum) ≤
      1 * (h ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (0 : ℝ) / 2)) := by
  have hExp := (physicalFeedback_three_halves_beta_bounds par).2.1
  rw [zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg h), zero_add, mul_zero, zero_div,
    Real.rpow_zero, mul_one, one_mul]
  simp only [zero_add]
  have hPowGe : h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) ≤
      h ^ ((1 : ℝ) / 2 - 1 / 40) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hExp])
  calc
    Real.sqrt h * S_sum
        ≤ Real.sqrt h * (C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β))) :=
          mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg h)
    _ = (C_nat * h ^ (1 / 100 : ℝ)) *
          h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := by
          rw [Real.sqrt_eq_rpow]
          have hAdd : h ^ (1 / 2 : ℝ) * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) =
              h ^ (1 / 100 : ℝ) * h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := by
            rw [← Real.rpow_add hh, ← Real.rpow_add hh]
            congr 1; ring
          calc
            h ^ (1 / 2 : ℝ) * (C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
                = C_nat * (h ^ (1 / 2 : ℝ) * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β))) := by ring
            _ = C_nat * (h ^ (1 / 100 : ℝ) *
                  h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100))) := by rw [hAdd]
            _ = _ := by ring
    _ ≤ 1 * h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) :=
          mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hh.le _)
    _ = h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := one_mul _
    _ ≤ h ^ ((1 : ℝ) / 2 - 1 / 40) := hPowGe

/-- **Obligation 2a (`degree` margin for Band-1 `P₀`, `K_P0 = 1`, `ε₀ = 1/80`)**. -/
theorem band1_native_degree_margin {n stage : ℕ} {h C_nat S_sum : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h) (h1 : h ≤ 1)
    (hSum : S_sum ≤ C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hAbsorb : C_nat * h ^ (1 / 100 : ℝ) ≤ 1) :
    Real.sqrt h * (0 + S_sum) ≤ 1 * h ^ ((1 : ℝ) / 2 - (1 / 80 : ℝ)) := by
  have hExp := (physicalFeedback_three_halves_beta_bounds par).1
  rw [zero_add, one_mul]
  have hPowGe : h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) ≤
      h ^ ((1 : ℝ) / 2 - 1 / 80) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hExp])
  calc
    Real.sqrt h * S_sum
        ≤ Real.sqrt h * (C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β))) :=
          mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg h)
    _ = (C_nat * h ^ (1 / 100 : ℝ)) *
          h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := by
          rw [Real.sqrt_eq_rpow]
          have hAdd : h ^ (1 / 2 : ℝ) * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) =
              h ^ (1 / 100 : ℝ) * h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := by
            rw [← Real.rpow_add hh, ← Real.rpow_add hh]
            congr 1; ring
          calc
            h ^ (1 / 2 : ℝ) * (C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
                = C_nat * (h ^ (1 / 2 : ℝ) * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β))) := by ring
            _ = C_nat * (h ^ (1 / 100 : ℝ) *
                  h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100))) := by rw [hAdd]
            _ = _ := by ring
    _ ≤ 1 * h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) :=
          mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hh.le _)
    _ = h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := one_mul _
    _ ≤ h ^ ((1 : ℝ) / 2 - 1 / 80) := hPowGe

end NativeVelocityMargins

/-! ## Section 3: `QuarticWeightPrices 0 0` (`1, 1`) & `Stage0MarginPrices` (`1, 1, 1/80`) Assemblers -/

section StrainPriceAssemblers

private theorem twoBand_zero_native {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (e : OpenPartialHomeomorph M (E n)) (z : E n) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → E (criticalDim n)) 0 := by
  refine ⟨by simp, ?_⟩
  intro j _
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (fun _ : E n => (0 : E (criticalDim n))) e.target z‖ ≤ 0
  simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

private theorem twoBand_zero_strain {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (F : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F) (σ : ℝ) :
    linearStrain (I := 𝓘(ℝ, E n)) σ F (0 : M → E (criticalDim n)) = 0 := by
  funext x; ext u v
  change σ⁻¹ * metricCrossTerm (I := 𝓘(ℝ, E n)) F (fun _ : M => (0 : E (criticalDim n))) x u v = 0
  rw [← deriv_actual_metric_path F _ hF contMDiff_const]
  simp

private theorem twoBand_zero_jet {n : ℕ} (z : E n) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : E n => (0 : ℝ)) z k δ 0) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, contDiffWithinAt_const, ?_⟩⟩
  cases k with
  | zero => simp
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

private theorem twoBand_strain_error_absorb {n stage : ℕ} {h C_err E_sum : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h) (h1 : h ≤ 1)
    (hSum : E_sum ≤ C_err * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
    (hAbsorb : C_err * h ^ (1 / 4 : ℝ) ≤ 1) :
    Real.sqrt h * E_sum ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  have hExp := (physicalFeedback_three_halves_beta_bounds par).2.2
  rw [one_mul]
  have hPowGe : h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) ≤ h ^ (2 + 1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hExp])
  calc
    Real.sqrt h * E_sum
        ≤ Real.sqrt h * (C_err * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β)) :=
          mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg h)
    _ = (C_err * h ^ (1 / 4 : ℝ)) *
          h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) := by
          rw [Real.sqrt_eq_rpow]
          have hAdd : h ^ (1 / 2 : ℝ) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) =
              h ^ (1 / 4 : ℝ) * h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) := by
            rw [← Real.rpow_add hh, ← Real.rpow_add hh]
            congr 1; ring
          calc
            h ^ (1 / 2 : ℝ) * (C_err * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
                = C_err * (h ^ (1 / 2 : ℝ) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β)) := by ring
            _ = C_err * (h ^ (1 / 4 : ℝ) *
                  h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4))) := by rw [hAdd]
            _ = _ := by ring
    _ ≤ 1 * h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) :=
          mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hh.le _)
    _ = h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) := one_mul _
    _ ≤ h ^ (2 + 1 / 8 : ℝ) := hPowGe

private def twoBand_homogeneous_slot {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (site : MixedPhysicalSite Reg «ι» n M) (W : QuarticWeight n M)
    (hMean : W.mean = 0) (hWaveNe : ∀ a, W.wavelength a ≠ 0)
    (b : «ι») (z : E n) (k : ℕ) (err : Fin W.count → ℝ)
    (hStrain : ∀ a u v, Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (W.realField a)) y)
      z k site.δ (err a * (‖u‖ * ‖v‖))))
    (u v : E n) :
    QuarticWeightSlot W (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M))
      site.reference site.σ site.δ (site.chart b) u v z k (∑ a, err a) := by
  let P : QuarticMeanField n M := ⟨W.mean, W.meanSmooth⟩
  let V : Fin W.count → QuarticModeField n M := fun a =>
    ⟨W.realField a, W.imagField a, W.realSmooth a⟩
  let componentData : QuarticComponentData n «ι» W.count :=
    { wavelength := W.wavelength
      carrier := fun _ _ _ => (1 : ℂ)
      principal := fun _ _ _ _ _ => 0
      meanValue := fun _ _ => 0
      packetValue := fun _ _ _ => 0
      meanError := fun _ _ _ => 0
      packetError := fun _ _ _ a => err a }
  have hFromEq : QuarticWeight.fromComponents componentData.wavelength P V = W := by
    cases W; rfl
  have hMeanJet : QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) y -
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference P.field) y -
      ∑ a, (componentData.carrier b a y * componentData.principal b a u v y).re) z k site.δ (componentData.meanError b z k * (‖u‖ * ‖v‖)) := by
    have hEq : (fun y =>
        quarticPacketComponent (site.chart b) u v (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) y -
        quarticPacketComponent (site.chart b) u v
          (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference P.field) y -
        ∑ a, (componentData.carrier b a y * componentData.principal b a u v y).re) = fun _ : E n => (0 : ℝ) := by
      funext y
      change quarticPacketComponent (site.chart b) u v 0 y -
        quarticPacketComponent (site.chart b) u v
          (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference W.mean) y -
        ∑ _a : Fin W.count, ((1 : ℂ) * 0).re = 0
      rw [hMean, twoBand_zero_strain site.reference site.smooth site.σ]
      simp [quarticPacketComponent]
    rw [hEq]
    simpa only [componentData, zero_mul] using (twoBand_zero_jet z k site.δ).some
  have hσNe : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hModes (a : Fin W.count) :
      QuarticModeGerm (V a) site.reference (site.chart b) u v z k site.σ site.δ (componentData.wavelength a)
        (componentData.packetError b z k a * (‖u‖ * ‖v‖)) (componentData.carrier b a) (componentData.principal b a u v) :=
    (primaryModeGerm_of_homogeneous_strain (V a) site.reference site.smooth (site.chart b) u v z k
      site.σ site.δ (W.wavelength a) (err a * (‖u‖ * ‖v‖)) hσNe (hWaveNe a)
      (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) (hStrain a u v).some).some
  have hSlot := quarticWeightSlot_of_componentGerms componentData b (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M))
    site.reference (site.chart b) site.σ site.δ u v z k P V hMeanJet hModes
  rw [hFromEq] at hSlot
  simpa only [componentData, zero_add] using hSlot

/-- **Obligation 1b (Band-0 `U₀` `QuarticWeightPrices 0 0 ... 1 1` Assembler)**:
Builds exact `QuarticWeightPrices 0 0 W site.reference (site.chart b) z m (√h) site.σ h site.δ 1 1`
from `NativePacketBound` prices (Section 2) + per-mode `linearStrain` `h^2` jets + pre-state caps. -/
def quarticWeightPrices_stage0_of_native_and_strain {n stage : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (site : MixedPhysicalSite Reg «ι» n M) (par : PhysicalFeedbackParameters n stage)
    (W : QuarticWeight n M) (m : ℕ) (b : «ι») (z : E n)
    (hMean : W.mean = 0) (hWaveNe : ∀ a, W.wavelength a ≠ 0)
    (packetPrice : Fin W.count → ℝ)
    (hNative : ∀ a, NativePacketBound (site.chart b) z (m + 2) site.δ (W.realField a) (packetPrice a))
    (C_nat : ℝ) (hVelSum : ∑ a, packetPrice a ≤ C_nat * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hVelAbsorb : C_nat * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (err : ℕ → Fin W.count → ℝ)
    (hStrain : ∀ k ≤ m, ∀ a u v, Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (W.realField a)) y)
      z k site.δ (err k a * (‖u‖ * ‖v‖))))
    (C_err : ℝ) (hErrSum : ∀ k ≤ m, ∑ a, err k a ≤ C_err * site.amplitude ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
    (hErrAbsorb : C_err * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) W site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1 where
  meanPrice := 0
  packetPrice := packetPrice
  errorPrice := fun k => ∑ a, err k a
  mean := by rw [hMean]; exact twoBand_zero_native (site.chart b) z (m + 2) site.δ
  packet := hNative
  degree := by
    simpa only [Fin.val_zero, Nat.cast_zero] using
      (band0_native_degree_margin (δ:=site.δ) par site.positive site.small hVelSum hVelAbsorb)
  error := fun k hk => by
    simp only [Fin.val_zero, zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact twoBand_strain_error_absorb par site.positive site.small (hErrSum k hk) hErrAbsorb
  slot := fun k hk u v => ⟨twoBand_homogeneous_slot site W hMean hWaveNe b z k (err k) (hStrain k hk) u v⟩

/-- **Obligation 2b (Band-1 `P₀` `Stage0MarginPrices ... 1 1 (1/80)` Assembler)**:
Builds exact `Stage0MarginPrices W site.reference (site.chart b) z m site.σ h site.δ 1 1 (1/80)`
(satisfying `0 ≤ 1 ≤ 11`, `0 ≤ 1 ≤ 11`, `1/80 ≤ 1/80`) from `NativePacketBound` prices (Section 2) +
per-mode `linearStrain` `h^2` jets + pre-state caps. -/
def stage0MarginPrices_of_native_and_strain {n stage : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (site : MixedPhysicalSite Reg «ι» n M) (par : PhysicalFeedbackParameters n stage)
    (W : QuarticWeight n M) (m : ℕ) (b : «ι») (z : E n)
    (hMean : W.mean = 0) (hWaveNe : ∀ a, W.wavelength a ≠ 0)
    (packetPrice : Fin W.count → ℝ)
    (hNative : ∀ a, NativePacketBound (site.chart b) z (m + 2) site.δ (W.realField a) (packetPrice a))
    (C_nat : ℝ) (hVelSum : ∑ a, packetPrice a ≤ C_nat * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hVelAbsorb : C_nat * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (err : ℕ → Fin W.count → ℝ)
    (hStrain : ∀ k ≤ m, ∀ a u v, Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (W.realField a)) y)
      z k site.δ (err k a * (‖u‖ * ‖v‖))))
    (C_err : ℝ) (hErrSum : ∀ k ≤ m, ∑ a, err k a ≤ C_err * site.amplitude ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
    (hErrAbsorb : C_err * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    Stage0MarginPrices W site.reference (site.chart b) z m site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ) where
  meanPrice := 0
  packetPrice := packetPrice
  errorPrice := fun k => ∑ a, err k a
  mean := by rw [hMean]; exact twoBand_zero_native (site.chart b) z (m + 2) site.δ
  packet := hNative
  degree := band1_native_degree_margin par site.positive site.small hVelSum hVelAbsorb
  error := fun k hk => twoBand_strain_error_absorb par site.positive site.small (hErrSum k hk) hErrAbsorb
  slot := fun k hk u v => ⟨twoBand_homogeneous_slot site W hMean hWaveNe b z k (err k) (hStrain k hk) u v⟩

/-- Active-mode sum helper converting a per-mode `h^2` strain bound (such as
`spatialPrimary_projection_row` on `PositiveForwardMaterial`) into the exact `hErrSum` bound
`∑ a, err a ≤ (C_cov * M_mag * Q) * h ^ (2 - (3 / 2) * n * par.β)`. -/
theorem twoBand_active_strain_sum_of_mode_bound {n stage N : ℕ} {h C_cov M_mag Q : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h)
    (hM : 0 ≤ M_mag) (hQ : 0 ≤ Q)
    (occ : Finset (Fin N))
    (hCard : (occ.card : ℝ) ≤ C_cov * h ^ (-(2 * (n : ℝ) * par.β)))
    (mag : Fin N → ℝ) (hMag : ∀ a, mag a ≤ M_mag * h ^ ((n : ℝ) * par.β / 2)) :
    (∑ a : Fin N, if a ∈ occ then mag a * (Q * h ^ (2 : ℝ)) else 0) ≤
      (C_cov * M_mag * Q) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) := by
  have hQ2 : 0 ≤ Q * h ^ (2 : ℝ) := mul_nonneg hQ (Real.rpow_nonneg hh.le _)
  have hSumEq : (∑ a : Fin N, if a ∈ occ then mag a * (Q * h ^ (2 : ℝ)) else 0) =
      ∑ a ∈ occ, mag a * (Q * h ^ (2 : ℝ)) := by
    rw [← Finset.sum_filter]
    congr 1; ext a; simp
  have hPow : h ^ (-(2 * (n : ℝ) * par.β)) * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ)) =
      h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]
    congr 1; ring
  rw [hSumEq]
  calc
    ∑ a ∈ occ, mag a * (Q * h ^ (2 : ℝ))
        ≤ ∑ _a ∈ occ, (M_mag * h ^ ((n : ℝ) * par.β / 2)) * (Q * h ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hMag a) hQ2
    _ = (occ.card : ℝ) * (M_mag * Q * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_cov * h ^ (-(2 * (n : ℝ) * par.β))) *
          (M_mag * Q * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = (C_cov * M_mag * Q) *
          (h ^ (-(2 * (n : ℝ) * par.β)) * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ))) := by ring
    _ = (C_cov * M_mag * Q) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) := by rw [hPow]

end StrainPriceAssemblers

/-! ## Section 4: Unified Pre-State Amplitude Cap (`exists_twoBand_margin_palette_cap`) -/

section PreStateAmplitudeCap

private theorem exists_rpow_le_one_cap (C α : ℝ) (hα : 0 < α) :
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ α ≤ 1 := by
  let B : ℝ := max 1 C
  have hB1 : 1 ≤ B := le_max_left 1 C
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let capVal : ℝ := B⁻¹ ^ (α⁻¹)
  have hCapPos : 0 < capVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hCapLe1 : capVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hα.le)
  refine ⟨⟨capVal, hCapPos⟩, hCapLe1, ?_⟩
  intro h hh hle
  have hPow : h ^ α ≤ B⁻¹ := by
    calc
      h ^ α ≤ capVal ^ α := Real.rpow_le_rpow hh.le hle hα.le
      _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [capVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
      _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc
    C * h ^ α ≤ B * h ^ α := mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)
    _ ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hPow hBpos.le
    _ = 1 := mul_inv_cancel₀ hBpos.ne'

open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint CriticalEmbedding.Reference
section FiniteWindowAtlas

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]

private theorem bufferedAtlasSeparation (A : BufferedScalarAtlas L n M) : T2Space M := by
  classical
  constructor
  intro x y hxy
  obtain ⟨i,hpos⟩ := A.part.exists_pos_of_mem (Set.mem_univ x)
  have live : x ∈ tsupport (A.part i) := subset_tsupport _ hpos.ne'
  have hx := A.subordinate i live
  let e := A.chart i
  by_cases hy : y ∈ e.source
  · obtain ⟨U,V,hu,hv,ux,vy,disj⟩ := t2_separation (mt (e.injOn hx hy) hxy)
    exact ⟨_,_, e.isOpen_inter_preimage hu, e.isOpen_inter_preimage hv,
      ⟨hx,ux⟩, ⟨hy,vy⟩, Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp disj a.2 b.2⟩
  · have co : y ∉ tsupport (A.part i) := fun h => hy (A.subordinate i h)
    refine ⟨Function.support (A.part i), (tsupport (A.part i))ᶜ, ?_,
      (isClosed_tsupport _).isOpen_compl, hpos.ne', co, ?_⟩
    · exact isOpen_ne_fun (A.part i).property.continuous continuous_const
    · exact Set.disjoint_left.mpr fun _ a b => b (subset_tsupport _ a)

private theorem bufferedAtlasCompact [T2Space M] (A : BufferedScalarAtlas L n M) :
    CompactSpace M := by
  constructor
  apply (isCompact_iUnion (fun i => A.compact_observationBody i)).of_isClosed_subset isClosed_univ
  intro x _
  obtain ⟨i,hpos⟩ := A.part.exists_pos_of_mem (Set.mem_univ x)
  have live : x ∈ tsupport (A.part i) := subset_tsupport _ hpos.ne'
  have atX : A.cutoff i (A.chart i x) = 1 :=
    A.plateau i x live (Metric.mem_ball_self A.radius_pos)
  exact Set.mem_iUnion.mpr ⟨i, A.chart i x, subset_tsupport _ (atX.trans_ne one_ne_zero),
    (A.chart i).left_inv (A.subordinate i live)⟩

end FiniteWindowAtlas

/-- **Obligation 4 (Unified Pre-State Amplitude Cap)**:
Produces ONE positive pre-state amplitude cap `cap ≤ 1` (depending ONLY on `atlas, geometry, stage,
par, C_nat0, C_err0, C_nat1, C_err1` — ZERO failed-state dependence!) simultaneously paying:
1. The chart-comparison collar `(2 * (n + 1)) * √(h ^ blockExponent stage) ≤ δ_cmp` (for BOTH Band 0
   and Band 1 `roomPaletteBound`),
2. The Band-0 halo-to-bump-width gate `((128 / 33) * twoBandPaletteRadius n A_cmp) * h ^ par.η ≤ 1`,
3. Band-0 `U₀` velocity (`C_nat0 * h^(1/100) ≤ 1`) and strain (`C_err0 * h^(1/4) ≤ 1`) absorption,
4. Band-1 `P₀` velocity (`C_nat1 * h^(1/100) ≤ 1`) and strain (`C_err1 * h^(1/4) ≤ 1`) absorption!
Plugs directly into `Neon2TwoBandRootEntrance`'s `request 0` (at `stage = 0`) and `extraCap (k + 1)`
(at `stage ≥ 1`). -/
theorem exists_twoBand_margin_palette_cap {n : ℕ} {M L : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (C_nat0 C_err0 C_nat1 C_err1 : ℝ) :
    letI : T2Space M := bufferedAtlasSeparation atlas
    letI : CompactSpace M := bufferedAtlasCompact atlas
    let cmp := original_charged_chart_displacement atlas geometry
    let δ_cmp := cmp.choose
    let A_cmp := cmp.choose_spec.2.choose
    0 < δ_cmp ∧ 1 ≤ A_cmp ∧ ChargedAtlasComparison atlas geometry δ_cmp A_cmp ∧
      ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        (2 * ((n : ℝ) + 1)) * Real.sqrt (h ^ blockExponent stage) ≤ δ_cmp ∧
        ((128 / 33 : ℝ) * twoBandPaletteRadius n A_cmp) * h ^ par.η ≤ 1 ∧
        C_nat0 * h ^ (1 / 100 : ℝ) ≤ 1 ∧
        C_err0 * h ^ (1 / 4 : ℝ) ≤ 1 ∧
        C_nat1 * h ^ (1 / 100 : ℝ) ≤ 1 ∧
        C_err1 * h ^ (1 / 4 : ℝ) ≤ 1 := by
  letI : T2Space M := bufferedAtlasSeparation atlas
  letI : CompactSpace M := bufferedAtlasCompact atlas
  intro cmp δ_cmp A_cmp
  have hCmp := originalChargedMeshCap_spec atlas geometry stage
  have hδPos : 0 < δ_cmp := cmp.choose_spec.1
  have hAGe1 : 1 ≤ A_cmp := cmp.choose_spec.2.choose_spec.1
  have hComp : ChargedAtlasComparison atlas geometry δ_cmp A_cmp := cmp.choose_spec.2.choose_spec.2
  obtain ⟨cHalo, _, hHalo⟩ := exists_rpow_le_one_cap ((128 / 33 : ℝ) * twoBandPaletteRadius n A_cmp)
    par.η par.eta_pos
  obtain ⟨cN0, _, hN0⟩ := exists_rpow_le_one_cap C_nat0 (1 / 100 : ℝ) (by norm_num)
  obtain ⟨cE0, _, hE0⟩ := exists_rpow_le_one_cap C_err0 (1 / 4 : ℝ) (by norm_num)
  obtain ⟨cN1, _, hN1⟩ := exists_rpow_le_one_cap C_nat1 (1 / 100 : ℝ) (by norm_num)
  obtain ⟨cE1, _, hE1⟩ := exists_rpow_le_one_cap C_err1 (1 / 4 : ℝ) (by norm_num)
  let meshCap := originalChargedMeshCap atlas geometry stage
  let capVal : ℝ := min meshCap (min (cHalo : ℝ) (min (cN0 : ℝ) (min (cE0 : ℝ) (min (cN1 : ℝ) (cE1 : ℝ)))))
  have hCapPos : 0 < capVal :=
    lt_min hCmp.1 (lt_min cHalo.property (lt_min cN0.property (lt_min cE0.property
      (lt_min cN1.property cE1.property))))
  have hCapLe1 : capVal ≤ 1 := (min_le_left _ _).trans hCmp.2.1
  refine ⟨hδPos, hAGe1, hComp, ⟨capVal, hCapPos⟩, hCapLe1, ?_⟩
  intro h hh hle
  have hMesh : h ≤ meshCap := hle.trans (min_le_left _ _)
  have hR1 : h ≤ (cHalo : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR2 : h ≤ (cN0 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hR3 : h ≤ (cE0 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hR4 : h ≤ (cN1 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hR5 : h ≤ (cE1 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  exact ⟨(hCmp.2.2.2 h hh hMesh).1, hHalo h hh hR1, hN0 h hh hR2, hE0 h hh hR3, hN1 h hh hR4, hE1 h hh hR5⟩

end PreStateAmplitudeCap

#print axioms exists_cluster_room_net
#print axioms twoBand_enlarged_cluster_grid_count
#print axioms visible_room_palette_bound_of_charged_cover
#print axioms band0_roomPaletteBound
#print axioms band1_roomPaletteBound
#print axioms twoBand_palette_rate_budget
#print axioms physicalFeedback_three_halves_beta_bounds
#print axioms nativePacketBound_const_smul
#print axioms sampledGaussianMaterial_observed_native_body
#print axioms twoBandNativeVelocityCoeff_nonneg
#print axioms charged_lattice_native_packet_bounds
#print axioms band0_native_degree_margin
#print axioms band1_native_degree_margin
#print axioms quarticWeightPrices_stage0_of_native_and_strain
#print axioms stage0MarginPrices_of_native_and_strain
#print axioms twoBand_active_strain_sum_of_mode_bound
#print axioms exists_twoBand_margin_palette_cap

end CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
