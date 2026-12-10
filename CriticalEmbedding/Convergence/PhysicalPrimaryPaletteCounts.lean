import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.PhysicalSelectedLetterWindows
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Counts on the entire actual Fourier search cell

A bound on the bodies meeting one point does not bound the alphabet of a
whole solving cell. Here the source-chart motion across that cell is paid
using the fixed physical collars. The resulting integer-box count retains
the original spatial indices and every angular label. No late global
cardinality occurs in the coefficient of the bound.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold MeasureTheory
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ}
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The literal list used by the Fourier palette before its label image. -/
def primaryCellSlots {M «ι» : Type*} [TopologicalSpace M] {N : ℕ}
    (chart : «ι» → OpenPartialHomeomorph M X) (source : Fin N → «ι»)
    (body : Fin N → Set X) (b : «ι») (O : Set X) : Finset (Fin N) :=
  Finset.univ.filter (fun a ↦ ∃ z ∈ O,
    (chart b).symm z ∈ (chart (source a)).symm '' body a)

theorem primaryCellSlots_mem {M «ι» : Type*} [TopologicalSpace M] {N : ℕ}
    (chart : «ι» → OpenPartialHomeomorph M X) (source : Fin N → «ι»)
    (body : Fin N → Set X) (b : «ι») (O : Set X) (a : Fin N) :
    a ∈ primaryCellSlots chart source body b O ↔
      ∃ z ∈ O, (chart b).symm z ∈ (chart (source a)).symm '' body a := by
  simp only [primaryCellSlots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A geometric cell count before taking the image of the registered
labels. Source motion and the original body radius have separate fees. -/
theorem primary_cell_grid_count {M «ι» J : Type*} [TopologicalSpace M] [Fintype J]
    {N : ℕ} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin N → «ι») (body : Fin N → Set X)
    (tag : Fin N → J) (chartOf : J → «ι») (sourceEq : ∀ a, source a = chartOf (tag a))
    (origin : J → X) (mesh : J → Pos) (index : Fin N → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (target : ∀ a, body a ⊆ (chart (source a)).target)
    (b : «ι») (O : Set X) (center : X) {R move : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ move)
    (halo : ∀ a, ∀ y ∈ body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤ (mesh (tag a) : ℝ) * R)
    (motion : ∀ a ∈ primaryCellSlots chart source body b O, ∀ z ∈ O,
      ‖chart (source a) ((chart b).symm z) - chart (source a) ((chart b).symm center)‖ ≤
        (mesh (tag a) : ℝ) * move) :
    ((primaryCellSlots chart source body b O).card : ℝ) ≤
      Fintype.card J * (2 * (R + move) + 5) ^ n := by
  let coordinate (a : J) : Fin n → ℝ :=
    (mesh a : ℝ)⁻¹ • (chart (chartOf a) ((chart b).symm center) - origin a)
  apply primary_grid_card_of_real_coordinate_bounds
    (primaryCellSlots chart source body b O) tag index unique coordinate (add_nonneg hR hm)
  intro a ha j
  obtain ⟨z, hz, y, hy, same⟩ := (primaryCellSlots_mem chart source body b O a).mp ha
  have value : chart (source a) ((chart b).symm z) = y := by
    rw [← same]
    exact (chart (source a)).right_inv (target a hy)
  have «near» := motion a ha z hz
  rw [value] at «near»
  have one (k : Fin n) :
      |(chart (source a) ((chart b).symm center) - y) k| ≤ (mesh (tag a) : ℝ) * move := by
    have coord := PiLp.norm_apply_le (chart (source a) ((chart b).symm center) - y) k
    have reverse : ‖chart (source a) ((chart b).symm center) - y‖ ≤ (mesh (tag a) : ℝ) * move := by
      rwa [norm_sub_rev]
    have component : |(chart (source a) ((chart b).symm center) - y) k| ≤
        ‖chart (source a) ((chart b).symm center) - y‖ := by
      simpa only [Real.norm_eq_abs] using coord
    exact component.trans reverse
  have total (k : Fin n) :
      |(chart (source a) ((chart b).symm center) -
        nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) k| ≤
          (mesh (tag a) : ℝ) * (R + move) := by
    have split : (chart (source a) ((chart b).symm center) -
        nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) k =
        (chart (source a) ((chart b).symm center) - y) k +
          (y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) k := by
      simp only [PiLp.sub_apply]
      ring
    rw [split]
    exact (abs_add_le _ _).trans ((add_le_add (one k) (halo a y hy k)).trans_eq (by ring))
  have normalized := primaryGrid_coordinate_bound (origin (tag a))
    (chart (source a) ((chart b).symm center)) (mesh (tag a)) (index a) total j
  simp only [coordinate, ← sourceEq a]
  exact normalized

section Collar

variable {κ «ι» M : Type*} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M] [T2Space M] [Fintype «ι»]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- One early first-derivative price controls every later receiver ball.
Only a single genuine support witness is needed for each source chart. -/
theorem MaterialPhaseCollar.exists_cell_transition_motion
    {A : BufferedScalarAtlas «ι» n M} {window : «ι» → Set M} (P : MaterialPhaseCollar A window) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (c : «ι» → X) (s : Pos), (s : ℝ) ≤ 1 →
      ∀ (a b : «ι») (center : X) (r : ℝ), 0 ≤ r → 2 * r ≤ P.radius →
      closedBall center r ⊆ A.observationSet c s b →
      (∃ y ∈ closedBall center r, (A.nativeCharts c s b).symm y ∈ window a) →
      ∀ z ∈ closedBall center r,
        ‖A.nativeCharts c s a ((A.nativeCharts c s b).symm z) -
          A.nativeCharts c s a ((A.nativeCharts c s b).symm center)‖ ≤ T * r := by
  obtain ⟨T, hT, prices⟩ := P.exists_transition_prices 0
  refine ⟨T, hT, ?_⟩
  intro c s hs a b center r hr fit obs witness z hz
  obtain ⟨y, hy, hit⟩ := witness
  let tr := (A.nativeCharts c s a : M → X) ∘ ((A.nativeCharts c s b).symm : X → M)
  have safe (x : X) (hx : x ∈ closedBall center r) :
      x ∈ (A.nativeCharts c s b).target ∧
        (A.nativeCharts c s b).symm x ∈ interior (P.body a) := by
    apply P.reach c s hs a b y (obs hy) hit x
    calc
      dist x y ≤ dist x center + dist center y := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hx)
        (by simpa only [dist_comm] using Metric.mem_closedBall.mp hy)
      _ ≤ P.radius := by linarith only [fit]
  have regular (x : X) (hx : x ∈ closedBall center r) : DifferentiableAt ℝ tr x := by
    have inside : (A.nativeCharts c s b).symm x ∈ (A.nativeCharts c s a).source :=
      P.inChart a (interior_subset (safe x hx).2)
    have smooth : ContDiffAt ℝ ∞ tr x :=
      (maximalTransition_contDiffOn
        (nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s)
        (nativeChart_mem_maximalAtlas (A.smoothChart b) (c b) s)).contDiffAt
        (((A.nativeCharts c s b).isOpen_inter_preimage_symm
          (A.nativeCharts c s a).open_source).mem_nhds ⟨(safe x hx).1, inside⟩)
    exact smooth.differentiableAt (by simp)
  have derivative (x : X) (hx : x ∈ closedBall center r) : ‖fderiv ℝ tr x‖ ≤ T := by
    simpa only [tr, norm_iteratedFDeriv_one, pow_one] using
      prices c s hs a b x (obs hx) (interior_subset (safe x hx).2) 1 le_rfl (by omega)
  have meanValue := (convex_closedBall center r).norm_image_sub_le_of_norm_fderiv_le
    regular derivative (mem_closedBall_self hr) hz
  exact meanValue.trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz) (zero_le_one.trans hT))

theorem fourierCellPrimaryPalette_card_le (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (b : «ι») (O : Set X) :
    (fourierCellPrimaryPalette L U cover b O).card ≤
      (primaryCellSlots L.chart cover.source cover.body b O).card :=
  Finset.card_image_le

/-- This count is for the complete Fourier search alphabet. Every body
in the definition has its own original witness and its own native mesh. -/
theorem MaterialPhaseCollar.exists_cell_palette_prices (L : Site)
    (P : MaterialPhaseCollar L.atlas L.window) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (U : Weight) (cover : MixedPrimaryCover L U),
      (∀ a, (L.chart (cover.source a)).symm '' cover.body a ⊆ L.window (cover.source a)) →
      ∀ {J : Type*} [Fintype J] (tag : Fin U.weight.count → J) (chartOf : J → «ι»),
      (∀ a, cover.source a = chartOf (tag a)) →
      ∀ (origin : J → X) (mesh : J → Pos) (index : Fin U.weight.count → Fin n → ℤ),
      Injective (fun a ↦ (tag a, index a)) →
      (∀ a, cover.body a ⊆ (L.chart (cover.source a)).target) →
      ∀ (b : «ι») (center : X) (r R move : ℝ), 0 ≤ r → 0 ≤ R → 0 ≤ move →
      2 * r ≤ P.radius → closedBall center r ⊆ L.obs b →
      ∀ O : Set X, O ⊆ closedBall center r →
      (∀ a, ∀ y ∈ cover.body a, ∀ j,
        |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤ (mesh (tag a) : ℝ) * R) →
      (∀ a, T * r ≤ (mesh a : ℝ) * move) →
      ((fourierCellPrimaryPalette L U cover b O).card : ℝ) ≤
        Fintype.card J * (2 * (R + move) + 5) ^ n := by
  obtain ⟨T, hT, travel⟩ := P.exists_cell_transition_motion
  refine ⟨T, hT, ?_⟩
  intro U cover carried J _ tag chartOf sourceEq origin mesh index unique target
    b center r R move hr hR hm fit obs O ball halo ratio
  have motion : ∀ a ∈ primaryCellSlots L.chart cover.source cover.body b O, ∀ z ∈ O,
      ‖L.chart (cover.source a) ((L.chart b).symm z) -
        L.chart (cover.source a) ((L.chart b).symm center)‖ ≤ (mesh (tag a) : ℝ) * move := by
    intro a ha z hz
    obtain ⟨y, hy, hit⟩ := (primaryCellSlots_mem L.chart cover.source cover.body b O a).mp ha
    exact (travel L.center L.scale L.smallScale (cover.source a) b center r hr fit obs
      ⟨y, ball hy, carried a hit⟩ z (ball hz)).trans (ratio (tag a))
  have count := primary_cell_grid_count L.chart cover.source cover.body tag chartOf sourceEq
    origin mesh index unique target b O center hR hm halo motion
  have labels : ((fourierCellPrimaryPalette L U cover b O).card : ℝ) ≤
      ((primaryCellSlots L.chart cover.source cover.body b O).card : ℝ) := by
    exact_mod_cast fourierCellPrimaryPalette_card_le L U cover b O
  exact labels.trans count

end Collar

/-- Two different geometric losses can be paid by one preselected loss.
The larger exponent is fixed before the amplitude is supplied. -/
theorem primary_cell_radius_join (C «D» a b loss : ℝ≥0)
    (ha : a ≤ loss) (hb : b ≤ loss) {h τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (ht : 0 ≤ τ) :
    (C : ℝ) * h ^ (-(a : ℝ) * τ) + («D» : ℝ) * h ^ (-(b : ℝ) * τ) ≤
      ((C + «D» : ℝ≥0) : ℝ) * h ^ (-(loss : ℝ) * τ) := by
  have a' : (a : ℝ) ≤ loss := ha
  have b' : (b : ℝ) ≤ loss := hb
  have pa : h ^ (-(a : ℝ) * τ) ≤ h ^ (-(loss : ℝ) * τ) :=
    Real.rpow_le_rpow_of_exponent_ge hh small (by nlinarith)
  have pb : h ^ (-(b : ℝ) * τ) ≤ h ^ (-(loss : ℝ) * τ) :=
    Real.rpow_le_rpow_of_exponent_ge hh small (by nlinarith)
  rw [NNReal.coe_add, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left pa C.property) (mul_le_mul_of_nonneg_left pb «D».property)

/-- The receiver radius and the source packet may use different bands.
Their real width ratio is retained in the cluster price. -/
theorem primary_cell_mesh_ratio (T K aspect grid : ℝ≥0)
    {h τ r d₀ : ℝ} (hh : 0 < h) (d mesh : Pos)
    (radius : r ≤ (K : ℝ) * d₀)
    (band : d₀ ≤ (d : ℝ) * h ^ (-(aspect : ℝ) * τ))
    (spacing : (mesh : ℝ) = (d : ℝ) * h ^ ((grid : ℝ) * τ)) :
    (T : ℝ) * r ≤ (mesh : ℝ) *
      (((T * K : ℝ≥0) : ℝ) * h ^ (-((aspect + grid : ℝ≥0) : ℝ) * τ)) := by
  have reduced : (T : ℝ) * r ≤ ((T : ℝ) * (K : ℝ)) *
      ((d : ℝ) * h ^ (-(aspect : ℝ) * τ)) := by
    calc
      (T : ℝ) * r ≤ (T : ℝ) * ((K : ℝ) * d₀) := mul_le_mul_of_nonneg_left radius T.property
      _ ≤ (T : ℝ) * ((K : ℝ) * ((d : ℝ) * h ^ (-(aspect : ℝ) * τ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left band K.property) T.property
      _ = _ := by ring
  apply reduced.trans_eq
  rw [spacing]
  have product : h ^ ((grid : ℝ) * τ) * h ^ (-((aspect : ℝ) + (grid : ℝ)) * τ) =
      h ^ (-(aspect : ℝ) * τ) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  simp only [NNReal.coe_mul, NNReal.coe_add]
  calc
    _ = (d : ℝ) * ((T : ℝ) * (K : ℝ)) * h ^ (-(aspect : ℝ) * τ) := by ring
    _ = (d : ℝ) * ((T : ℝ) * (K : ℝ)) *
        (h ^ ((grid : ℝ) * τ) * h ^ (-((aspect : ℝ) + (grid : ℝ)) * τ)) := by rw [product]
    _ = _ := by ring

section Powers

variable {κ «ι» M : Type*} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Convert the actual whole-cell count to the same early power rate
used by the finite returns. Neither this rate nor its coefficient counts
the total number of spatial centers. -/
theorem primary_cell_palette_power (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (b : «ι») (O : Set X) (tags : ℕ) (C «D» a loss₁ loss : ℝ≥0)
    (ha : a ≤ loss) (hb : loss₁ ≤ loss) {τ : ℝ} (ht : 0 ≤ τ)
    (geometric : ((fourierCellPrimaryPalette L U cover b O).card : ℝ) ≤
      tags * (2 * ((C : ℝ) * L.amplitude ^ (-(a : ℝ) * τ) +
        («D» : ℝ) * L.amplitude ^ (-(loss₁ : ℝ) * τ)) + 5) ^ n) :
    (primaryGridCountRate n tags (C + «D») loss).Pays L.amplitude L.δ τ 0
      ((fourierCellPrimaryPalette L U cover b O).card : ℝ) := by
  apply primaryGridCountRate_pays _ tags (C + «D») loss L.positive L.small ht
  apply geometric.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg tags)
  have hpos : 0 < L.amplitude := L.positive
  apply pow_le_pow_left₀ (by positivity)
  linarith [primary_cell_radius_join C «D» a loss₁ loss ha hb L.positive L.small ht]

/-- The actual signed search words cost one copy of the primary cell
loss per degree. This controls the quadratic, cubic and quartic inventories. -/
theorem primary_cell_integer_word_count (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (b : «ι») (O : Set X) (rate : ForcingSeedRate) {τ : ℝ} (ht : 0 ≤ τ)
    (paid : rate.Pays L.amplitude L.δ τ 0 ((fourierCellPrimaryPalette L U cover b O).card : ℝ))
    (degree : ℕ) :
    ((integerPrimaryWords (fourierCellPrimaryPalette L U cover b O) degree).card : ℝ) ≤
      (1 + 2 * (rate.coefficient : ℝ)) ^ degree *
        L.amplitude ^ (-((degree : ℝ) * (rate.loss : ℝ) * τ)) := by
  have source : ((fourierCellPrimaryPalette L U cover b O).card : ℝ) ≤
      (rate.coefficient : ℝ) * L.amplitude ^ (-((rate.loss : ℝ) * τ)) := by
    simpa [ForcingSeedRate.value, neg_mul] using paid.bound
  have finite := integerWords_count_of_overlap (fourierCellPrimaryPalette L U cover b O) degree
    L.positive L.small rate.coefficient.property (mul_nonneg rate.loss.property ht) source
  rw [mul_assoc (degree : ℝ)]
  exact finite

end Powers

section ActualGrid

variable {κ «ι» M : Type*} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M] [T2Space M] [Fintype «ι»]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- For a nonempty original cutoff cell, the Fourier search window and
all its source-chart motion are charged before any integer word is picked. -/
theorem MaterialPhaseCollar.exists_grid_palette_count (L : Site)
    (P : MaterialPhaseCollar L.atlas L.window) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (U : Weight) (cover : MixedPrimaryCover L U),
      (∀ a, (L.chart (cover.source a)).symm '' cover.body a ⊆ L.window (cover.source a)) →
      ∀ {J : Type*} [Fintype J] (tag : Fin U.weight.count → J) (chartOf : J → «ι»),
      (∀ a, cover.source a = chartOf (tag a)) →
      ∀ (origin : J → X) (mesh : J → Pos) (index : Fin U.weight.count → Fin n → ℤ),
      Injective (fun a ↦ (tag a, index a)) →
      (∀ a, cover.body a ⊆ (L.chart (cover.source a)).target) →
      ∀ (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ),
      (physicalGridSourceBody L.atlas L.center L.scale o b i m).Nonempty →
      2 * materialGridRadius n b ≤ L.atlas.radius →
      2 * materialGridRadius n b ≤ P.radius →
      ∀ (R move : ℝ), 0 ≤ R → 0 ≤ move →
      (∀ a, ∀ y ∈ cover.body a, ∀ j,
        |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤ (mesh (tag a) : ℝ) * R) →
      (∀ a, T * materialGridRadius n b ≤ (mesh a : ℝ) * move) →
      ((fourierCellPrimaryPalette L U cover i (nativeGridPaletteWindow L o b i m)).card : ℝ) ≤
        Fintype.card J * (2 * (R + move) + 5) ^ n := by
  obtain ⟨T, hT, count⟩ := MaterialPhaseCollar.exists_cell_palette_prices L P
  refine ⟨T, hT, ?_⟩
  intro U cover carried J _ tag chartOf sourceEq origin mesh index unique target
    o b i m active atlas collar R move hR hm halo ratio
  exact count U cover carried tag chartOf sourceEq origin mesh index unique target i
    (nativeGridCenter (o i) b m) (materialGridRadius n b) R move (materialGridRadius_pos n b).le
    hR hm collar (physicalGrid_closedBall_observed L o b i m active atlas)
    (nativeGridPaletteWindow L o b i m)
    (fun _ hz ↦ ball_subset_closedBall (nativeGridPaletteWindow_subset_receiver L o b i m hz)) halo ratio

/-- An actually selected nonzero Fourier row supplies nonemptiness of
its original compact cell, so the previous theorem never asks for data
on unused or empty cells. -/
theorem selected_grid_cell_nonempty (L : Site) (U V W : Weight) (stage : Fin 3)
    (cover : MixedPrimaryCover L U) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ)
    (l : κ →₀ ℤ)
    (selected : l ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette L U cover i (nativeGridPaletteWindow L o b i m)) (stage.val + 2)
      (physicalGridSourceBody L.atlas L.center L.scale o b i m) (L.forcing U V W stage i)) :
    (physicalGridSourceBody L.atlas L.center L.scale o b i m).Nonempty := by
  obtain ⟨y, hy, _, _, _⟩ := (selectedReturnWordSet_spec selected).2.2.2
  exact ⟨y, hy⟩

end ActualGrid

#print axioms primary_cell_grid_count
#print axioms MaterialPhaseCollar.exists_cell_transition_motion
#print axioms MaterialPhaseCollar.exists_cell_palette_prices
#print axioms primary_cell_mesh_ratio
#print axioms primary_cell_palette_power
#print axioms primary_cell_integer_word_count
#print axioms MaterialPhaseCollar.exists_grid_palette_count

end CriticalEmbedding.Convergence
end
