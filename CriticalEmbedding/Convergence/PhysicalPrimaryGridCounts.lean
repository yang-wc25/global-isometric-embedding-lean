import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables
import CriticalEmbedding.Convergence.Smoothing.NativeGridOverlap
import Mathlib.Data.Int.Interval

/-!
# Counts for the actual spatial primary lattice

An angular rule has a fixed finite number of nodes at one spatial center.
Its cardinality is not the number of spatial centers meeting an observation.
Here the original chart, width, window and angular slot form a fixed finite
tag. The spatial lattice index is retained separately. Translating that
index by the floor of the observation coordinate gives an injective map
into a finite integer box. All estimates count the actual closed bodies.

The last construction replaces the coarse, late total-cardinality bound
of a primary cover by the resulting early coefficient and power loss.
It preserves every field, phase label, source chart and support body.
-/

noncomputable section
open Set Function Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Topology ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ}
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The extra endpoint covers closed support boundaries as well as open
support points. Its radius is independent of the observation's integer part. -/
def primaryGridIntegerWindow (R : ℕ) : Finset ℤ :=
  Finset.Icc (-(R : ℤ) - 1) ((R : ℤ) + 1)

theorem primaryGridIntegerWindow_card (R : ℕ) :
    (primaryGridIntegerWindow R).card = 2 * R + 3 := by
  simp only [primaryGridIntegerWindow, Int.card_Icc]
  omega

theorem primaryGrid_integer_shift {t : ℝ} {m : ℤ} {R : ℕ}
    («near» : |t - (m : ℝ)| ≤ R) :
    m - ⌊t⌋ ∈ primaryGridIntegerWindow R := by
  have low := (abs_le.mp «near»).1
  have high := (abs_le.mp «near»).2
  have floored := Int.floor_le t
  have ceiling := Int.lt_floor_add_one t
  apply Finset.mem_Icc.mpr
  constructor
  · have real : -((R : ℝ)) - 1 ≤ (m : ℝ) - (⌊t⌋ : ℝ) := by linarith
    exact_mod_cast real
  · have real : (m : ℝ) - (⌊t⌋ : ℝ) ≤ (R : ℝ) + 1 := by linarith
    exact_mod_cast real

def primaryGridIntegerBox (n R : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n ↦ primaryGridIntegerWindow R)

theorem primaryGridIntegerBox_card (n R : ℕ) :
    (primaryGridIntegerBox n R).card = (2 * R + 3) ^ n := by
  simp [primaryGridIntegerBox, Fintype.card_piFinset, primaryGridIntegerWindow_card]

/-- Distinct original slots are counted separately, including two angular
strata with the same center. Only an injective full tag/index is used. -/
theorem primary_grid_card_of_coordinate_bounds {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) (R : ℕ)
    («near» : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    I.card ≤ Fintype.card J * (2 * R + 3) ^ n := by
  classical
  let shift (a : A) : J × (Fin n → ℤ) :=
    (tag a, fun j ↦ index a j - ⌊coordinate (tag a) j⌋)
  have injective : Injective shift := by
    intro a b equal
    have tagEq : tag a = tag b := congrArg Prod.fst equal
    apply unique
    apply Prod.ext tagEq
    funext j
    have h := congrArg (fun p : J × (Fin n → ℤ) ↦ p.2 j) equal
    change index a j - ⌊coordinate (tag a) j⌋ =
      index b j - ⌊coordinate (tag b) j⌋ at h
    rw [tagEq] at h
    change index a j = index b j
    omega
  have contains : I.image shift ⊆ Finset.univ ×ˢ primaryGridIntegerBox n R := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    exact primaryGrid_integer_shift («near» b hb j)
  calc
    I.card = (I.image shift).card := (Finset.card_image_of_injective I injective).symm
    _ ≤ (Finset.univ ×ˢ primaryGridIntegerBox n R).card := Finset.card_le_card contains
    _ = Fintype.card J * (2 * R + 3) ^ n := by
      rw [Finset.card_product, Finset.card_univ, primaryGridIntegerBox_card]

/-- A real radius only costs the fixed endpoint allowance in each coordinate.
No global bound on the number of lattice centers is selected. -/
theorem primary_grid_card_of_real_coordinate_bounds {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    («near» : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    (I.card : ℝ) ≤ Fintype.card J * (2 * R + 5) ^ n := by
  have natural := primary_grid_card_of_coordinate_bounds I tag index unique coordinate ⌈R⌉₊
    (fun a ha j ↦ («near» a ha j).trans (Nat.le_ceil R))
  have casted : (I.card : ℝ) ≤ (Fintype.card J : ℝ) * (2 * (⌈R⌉₊ : ℝ) + 3) ^ n := by
    exact_mod_cast natural
  have ceiling : (⌈R⌉₊ : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
  apply casted.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by linarith : 2 * (⌈R⌉₊ : ℝ) + 3 ≤ 2 * R + 5) n

/-- The same material center and mesh used by the actual native lattice. -/
theorem primaryGrid_displacement_coordinate (o x : X) (mesh : Pos)
    (m : Fin n → ℤ) (j : Fin n) :
    ((mesh : ℝ)⁻¹ • (x - o)) j - (m j : ℝ) =
      (x - nativeGridCenter o mesh m) j / (mesh : ℝ) := by
  change (mesh : ℝ)⁻¹ * (x j - o j) - (m j : ℝ) =
    (x j - (o j + (mesh : ℝ) * (m j : ℝ))) / (mesh : ℝ)
  field_simp [mesh.property.ne'] <;> ring

theorem primaryGrid_coordinate_bound (o x : X) (mesh : Pos)
    (m : Fin n → ℤ) {R : ℝ}
    («near» : ∀ j, |(x - nativeGridCenter o mesh m) j| ≤ (mesh : ℝ) * R) :
    ∀ j, |((mesh : ℝ)⁻¹ • (x - o)) j - (m j : ℝ)| ≤ R := by
  intro j
  rw [primaryGrid_displacement_coordinate, abs_div, abs_of_pos mesh.property]
  apply (div_le_iff₀ mesh.property).mpr
  simpa only [mul_comm] using! «near» j

/-- A genuine cutoff body satisfies the native center estimate, including
its boundary. No localization property of the Gaussian is asserted. -/
theorem primaryCutoffBody_coordinate_bound (χ : X → ℝ) (center : X) (d : Pos)
    {R : ℝ} (radius : ∀ y ∈ tsupport χ, ∀ j, |y j| ≤ R) :
    ∀ x ∈ primaryCutoffBody χ center d, ∀ j, |(x - center) j| ≤ (d : ℝ) * R := by
  rintro x ⟨y, hy, rfl⟩ j
  have same : center + (d : ℝ) • y - center = (d : ℝ) • y := by abel
  rw [same, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos d.property]
  exact mul_le_mul_of_nonneg_left (radius y hy j) d.property.le

/-- A fixed finite family of actual compact cutoffs has one radius before
the lattice mesh or amplitude is chosen. Empty tags require no point. -/
theorem exists_fixed_primary_cutoff_radius {J : Type*} [Fintype J]
    (χ : J → X → ℝ) (compact : ∀ a, HasCompactSupport (χ a)) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ a y, y ∈ tsupport (χ a) → ∀ j, |y j| ≤ C := by
  classical
  have bounded (a : J) : ∃ R : ℝ, ∀ y ∈ tsupport (χ a), ‖y‖ ≤ R :=
    (compact a).exists_bound_of_continuousOn continuous_id.continuousOn
  choose R bound using bounded
  let C : ℝ := 1 + ∑ a, max 0 (R a)
  have positive : 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg (fun a _ ↦ le_max_left _ _))
  refine ⟨⟨C, positive⟩, ?_, ?_⟩
  · change (1 : ℝ) ≤ C
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun a _ ↦ le_max_left _ _))
  · intro a y hy j
    have single : max 0 (R a) ≤ ∑ a, max 0 (R a) :=
      Finset.single_le_sum (fun a _ ↦ le_max_left _ _) (Finset.mem_univ a)
    have total : R a ≤ C := by dsimp [C]; linarith [le_max_right (0 : ℝ) (R a)]
    simpa only [Real.norm_eq_abs] using! ((PiLp.norm_apply_le y j).trans (bound a y hy)).trans total

/-- A growing cutoff is the same fixed profile evaluated at a smaller
argument. Its support radius follows from that identity on the closure. -/
theorem scaled_primary_cutoff_radius (χ : X → ℝ) {C t : ℝ}
    (ht : 0 < t) (radius : ∀ y ∈ tsupport χ, ∀ j, |y j| ≤ C) :
    ∀ y ∈ tsupport (fun y : X ↦ χ (t • y)), ∀ j, |y j| ≤ C / t := by
  have closed : IsClosed {y : X | ∀ j, |y j| ≤ C / t} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le (PiLp.continuous_apply 2 _ j).abs continuous_const
  have contains : tsupport (fun y : X ↦ χ (t • y)) ⊆ {y : X | ∀ j, |y j| ≤ C / t} := by
    apply closure_minimal _ closed
    intro y hy j
    have native := radius (t • y) (subset_tsupport χ hy) j
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht] at native
    exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using native)
  exact contains

theorem growing_primary_cutoff_radius (χ : X → ℝ) (C loss : ℝ≥0)
    (radius : ∀ y ∈ tsupport χ, ∀ j, |y j| ≤ C)
    {h τ : ℝ} (hh : 0 < h) :
    ∀ y ∈ tsupport (fun y : X ↦ χ (h ^ ((loss : ℝ) * τ) • y)),
      ∀ j, |y j| ≤ (C : ℝ) * h ^ (-(loss : ℝ) * τ) := by
  have paid := scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos hh ((loss : ℝ) * τ)) radius
  have equal : (C : ℝ) / h ^ ((loss : ℝ) * τ) =
      (C : ℝ) * h ^ (-(loss : ℝ) * τ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hh.le, neg_mul]
  simpa only [equal] using paid

/-- Width, angular slot, material window and source chart are all permitted
in J. The support count is independent of the late finite truncation. -/
theorem actual_primary_grid_count {M «ι» J : Type*} [TopologicalSpace M] [Fintype J]
    {N : ℕ} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin N → «ι») (body : Fin N → Set X)
    (tag : Fin N → J) (chartOf : J → «ι») (sourceEq : ∀ a, source a = chartOf (tag a))
    (origin : J → X) (mesh : J → Pos) (index : Fin N → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (target : ∀ a, body a ⊆ (chart (source a)).target)
    {R : ℝ} (hR : 0 ≤ R)
    (halo : ∀ a, ∀ y ∈ body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * R)
    (b : «ι») (z : X) :
    ((activeIntegerPacketModes chart source body b z).card : ℝ) ≤
      Fintype.card J * (2 * R + 5) ^ n := by
  classical
  let coordinate (a : J) : Fin n → ℝ :=
    ((mesh a : ℝ)⁻¹ • (chart (chartOf a) ((chart b).symm z) - origin a))
  apply primary_grid_card_of_real_coordinate_bounds
    (activeIntegerPacketModes chart source body b z) tag index unique coordinate hR
  intro a ha j
  have active : (chart b).symm z ∈ (chart (source a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  obtain ⟨y, hy, same⟩ := active
  have chartEq : chart (chartOf (tag a)) ((chart b).symm z) = y := by
    rw [← sourceEq a, ← same]
    exact (chart (source a)).right_inv (target a hy)
  change |((mesh (tag a) : ℝ)⁻¹ •
    (chart (chartOf (tag a)) ((chart b).symm z) - origin (tag a))) j -
      (index a j : ℝ)| ≤ R
  rw [chartEq]
  exact primaryGrid_coordinate_bound _ _ _ _ (halo a y hy) j

/-- An early power budget for the original spatial lattice. Its coefficient
knows the fixed angular inventory and compact cutoff price, not the amplitude. -/
def primaryGridCountRate (n tags : ℕ) (C loss : ℝ≥0) : ForcingSeedRate :=
  ⟨(tags : ℝ≥0) * (2 * C + 5) ^ n, (n : ℝ≥0) * loss⟩

theorem primaryGridCountRate_pays {I : Type*} (S : Finset I) (tags : ℕ)
    (C loss : ℝ≥0) {h δ τ : ℝ} (hh : 0 < h) (hsmall : h ≤ 1) (hτ : 0 ≤ τ)
    (count : (S.card : ℝ) ≤ tags * (2 * ((C : ℝ) * h ^ (-(loss : ℝ) * τ)) + 5) ^ n) :
    (primaryGridCountRate n tags C loss).Pays h δ τ 0 (S.card : ℝ) := by
  have powerOne : 1 ≤ h ^ (-(loss : ℝ) * τ) := by
    have comparison := Real.rpow_le_rpow_of_exponent_ge hh hsmall
      (show -(loss : ℝ) * τ ≤ (0 : ℝ) by nlinarith [loss.property])
    simpa only [Real.rpow_zero] using comparison
  have widen : 2 * ((C : ℝ) * h ^ (-(loss : ℝ) * τ)) + 5 ≤
      (2 * (C : ℝ) + 5) * h ^ (-(loss : ℝ) * τ) := by nlinarith
  have powered : (h ^ (-(loss : ℝ) * τ)) ^ n =
      h ^ (-((n : ℝ) * (loss : ℝ)) * τ) := by
    rw [← Real.rpow_mul_natCast hh.le]
    congr 1
    ring
  refine ⟨Nat.cast_nonneg _, count.trans ?_⟩
  calc
    (tags : ℝ) * (2 * ((C : ℝ) * h ^ (-(loss : ℝ) * τ)) + 5) ^ n
        ≤ (tags : ℝ) * ((2 * (C : ℝ) + 5) * h ^ (-(loss : ℝ) * τ)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) widen n) (Nat.cast_nonneg _)
    _ = ((tags : ℝ) * (2 * (C : ℝ) + 5) ^ n) *
        h ^ (-((n : ℝ) * (loss : ℝ)) * τ) := by rw [mul_pow, powered]; ring
    _ = (primaryGridCountRate n tags C loss).value h δ τ 0 := by
      simp [primaryGridCountRate, ForcingSeedRate.value]

/-- The fine mesh d h^(gridLoss τ) and a true cutoff of radius
C h^(-tailLoss τ) give the sum of the two losses, with d cancelling. -/
theorem primaryGrid_mesh_cutoff_budget (C gridLoss tailLoss : ℝ≥0)
    {h τ : ℝ} (hh : 0 < h) (d : Pos) :
    (d : ℝ) * ((C : ℝ) * h ^ (-(tailLoss : ℝ) * τ)) =
      ((d : ℝ) * h ^ ((gridLoss : ℝ) * τ)) *
        ((C : ℝ) * h ^ (-((gridLoss : ℝ) + (tailLoss : ℝ)) * τ)) := by
  rw [show ((d : ℝ) * h ^ ((gridLoss : ℝ) * τ)) *
      ((C : ℝ) * h ^ (-((gridLoss : ℝ) + (tailLoss : ℝ)) * τ)) =
      ((d : ℝ) * (C : ℝ)) *
        (h ^ ((gridLoss : ℝ) * τ) * h ^ (-((gridLoss : ℝ) + (tailLoss : ℝ)) * τ)) by ring]
  rw [← Real.rpow_add hh]
  rw [show (gridLoss : ℝ) * τ + -((gridLoss : ℝ) + (tailLoss : ℝ)) * τ =
    -(tailLoss : ℝ) * τ by ring]
  ring

/-- This supplies the geometric halo directly from the cutoff actually
used by the same placed primary, rather than stipulating an active count. -/
theorem primaryCutoffBody_fine_grid_halo (χ : X → ℝ) (o : X)
    (d mesh : Pos) (m : Fin n → ℤ) (C gridLoss tailLoss : ℝ≥0)
    {h τ : ℝ} (hh : 0 < h)
    (spacing : (mesh : ℝ) = (d : ℝ) * h ^ ((gridLoss : ℝ) * τ))
    (cutoff : ∀ y ∈ tsupport χ, ∀ j,
      |y j| ≤ (C : ℝ) * h ^ (-(tailLoss : ℝ) * τ)) :
    ∀ y ∈ primaryCutoffBody χ (nativeGridCenter o mesh m) d, ∀ j,
      |(y - nativeGridCenter o mesh m) j| ≤
        (mesh : ℝ) * ((C : ℝ) * h ^ (-((gridLoss : ℝ) + (tailLoss : ℝ)) * τ)) := by
  intro y hy j
  have paid := primaryCutoffBody_coordinate_bound χ (nativeGridCenter o mesh m) d cutoff y hy j
  rw [primaryGrid_mesh_cutoff_budget C gridLoss tailLoss hh d, ← spacing] at paid
  exact paid

/-- Different positive widths may share one geometric support radius.
Their real ratio is paid before replacing that radius by a common halo. -/
theorem primaryGrid_halo_of_width_ratio {radius width mesh C A B : ℝ}
    (hw : 0 ≤ width) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cutoff : radius ≤ width * (C * A)) (ratio : width ≤ mesh * B) :
    radius ≤ mesh * (C * (B * A)) := by
  calc
    radius ≤ width * (C * A) := cutoff
    _ ≤ (mesh * B) * (C * A) := mul_le_mul_of_nonneg_right ratio (mul_nonneg hC hA)
    _ = mesh * (C * (B * A)) := by ring

/-- Elect the spatial count coefficient from the fixed cutoffs first.
The amplitude, all positive widths, chart origins, finite truncation and
chosen angular nodes then vary without changing this coefficient. -/
theorem exists_early_primary_grid_prices {M «ι» J : Type*}
    [TopologicalSpace M] [Fintype J]
    (chart : «ι» → OpenPartialHomeomorph M X) (chartOf : J → «ι»)
    (χ : J → X → ℝ) (compact : ∀ a, HasCompactSupport (χ a))
    (gridLoss tailLoss : ℝ≥0) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (h δ τ : ℝ), 0 < h → h ≤ 1 → 0 ≤ τ →
      ∀ (N : ℕ) (tag : Fin N → J) (origin : J → X) (spatial mesh : J → Pos)
        (index : Fin N → Fin n → ℤ),
      Injective (fun a ↦ (tag a, index a)) →
      (∀ a, (mesh a : ℝ) = (spatial a : ℝ) * h ^ ((gridLoss : ℝ) * τ)) →
      let body (a : Fin N) : Set X := primaryCutoffBody
        (fun y : X ↦ χ (tag a) (h ^ ((tailLoss : ℝ) * τ) • y))
        (nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) (spatial (tag a))
      (∀ a, body a ⊆ (chart (chartOf (tag a))).target) → ∀ b z,
      (primaryGridCountRate n (Fintype.card J) C (gridLoss + tailLoss)).Pays h δ τ 0
        ((activeIntegerPacketModes chart (fun a ↦ chartOf (tag a)) body b z).card : ℝ) := by
  obtain ⟨C, positiveC, radius⟩ := exists_fixed_primary_cutoff_radius χ compact
  refine ⟨C, positiveC, ?_⟩
  intro h δ τ hh small hτ N tag origin spatial mesh index unique spacing body target b z
  have cutoff (a : J) := growing_primary_cutoff_radius (χ a) C tailLoss (radius a) (τ := τ) hh
  have halo : ∀ a, ∀ y ∈ body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) *
          ((C : ℝ) * h ^ (-((gridLoss : ℝ) + (tailLoss : ℝ)) * τ)) := by
    intro a y hy j
    exact primaryCutoffBody_fine_grid_halo
      (fun y : X ↦ χ (tag a) (h ^ ((tailLoss : ℝ) * τ) • y))
      (origin (tag a)) (spatial (tag a)) (mesh (tag a)) (index a)
      C gridLoss tailLoss hh (spacing (tag a)) (cutoff (tag a)) y hy j
  have count := actual_primary_grid_count chart (fun a ↦ chartOf (tag a)) body
    tag chartOf (fun _ ↦ rfl) origin mesh index unique target
    (mul_nonneg C.property (Real.rpow_nonneg hh.le _)) halo b z
  apply primaryGridCountRate_pays _ (Fintype.card J) C (gridLoss + tailLoss) hh small hτ
  simpa only [NNReal.coe_add] using! count

/-- Compare active atoms with the full dependent grid of rooms,
sites and angular slots. Only the center must belong to its room grid.
The body itself may cross the support of the center partition. -/
theorem primary_active_card_of_grid_neighbors {M «ι» Room : Type*}
    [TopologicalSpace M] [Fintype Room] {N slots : ℕ}
    (chart : «ι» → OpenPartialHomeomorph M X) (source : Fin N → «ι»)
    (body : Fin N → Set X) (owner : Room → «ι»)
    (Grid : Room → Type*) [∀ i, Fintype (Grid i)]
    (sheet : ∀ i, Grid i → ℕ) (index : ∀ i, Grid i → Fin n → ℤ)
    (center : ∀ i, Grid i → X)
    (room : Fin N → Room) (pick : ∀ a, Grid (room a))
    (angle : Fin N → ℕ) (bound : ∀ a, angle a < slots)
    (unique : Injective (fun a ↦ (room a, sheet (room a) (pick a),
      angle a, index (room a) (pick a))))
    (same : ∀ a, source a = owner (room a))
    (target : ∀ a, body a ⊆ (chart (source a)).target)
    (radius : ℝ) (halo : ∀ a, ∀ y ∈ body a, dist (center (room a) (pick a)) y ≤ radius)
    (b : «ι») (z : X) :
    let origin := fun i ↦ chart i ((chart b).symm z)
    let labels := Σ i, Grid i × Fin slots
    let neighbors : Finset labels := Finset.univ.filter (fun a ↦
      dist (center a.1 a.2.1) (origin (owner a.1)) ≤ radius)
    (activeIntegerPacketModes chart source body b z).card ≤ neighbors.card := by
  classical
  intro origin labels neighbors
  let pack : Fin N → labels := fun a ↦ ⟨room a,pick a,⟨angle a,bound a⟩⟩
  let unpack := fun a : labels ↦
    (a.1, sheet a.1 a.2.1, a.2.2.val, index a.1 a.2.1)
  have one : Injective pack := fun _ _ h ↦ unique (congrArg unpack h)
  refine Finset.card_le_card_of_injOn pack ?_ one.injOn
  intro a ha
  obtain ⟨y,hy,eq⟩ := show (chart b).symm z ∈ (chart (source a)).symm '' body a from
    (Finset.mem_filter.mp ha).2
  have read : origin (owner (room a)) = y := by
    change chart (owner (room a)) ((chart b).symm z) = y
    rw [← same a, ← eq]
    exact (chart (source a)).right_inv (target a hy)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change dist (center (room a) (pick a)) (origin (owner (room a))) ≤ radius
  rw [read]
  exact halo a y hy

#print axioms primary_active_card_of_grid_neighbors

section PhysicalCover

variable {κ «ι» M : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Reprice the actual primary cover using its full spatial/angle labels.
The old count may be the finite total number of placed samples; it is not
used by this construction. Every geometric field is definitionally retained. -/
def MixedPrimaryCover.withPrimaryGridPrices
    {L : MixedPhysicalSite κ «ι» n M} {U : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (tag : Fin U.weight.count → J) (chartOf : J → «ι»)
    (sourceEq : ∀ a, cover.source a = chartOf (tag a))
    (origin : J → X) (mesh : J → Pos) (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (target : ∀ a, cover.body a ⊆ (L.chart (cover.source a)).target)
    (C loss τ : ℝ≥0) (positive : 0 < L.amplitude) (small : L.amplitude ≤ 1)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * ((C : ℝ) * L.amplitude ^ (-(loss : ℝ) * (τ : ℝ)))) :
    MixedPrimaryCover L U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := (primaryGridCountRate n (Fintype.card J) C loss).coefficient
  loss := (primaryGridCountRate n (Fintype.card J) C loss).loss * τ
  count := by
    intro b z _
    have count := actual_primary_grid_count L.chart cover.source cover.body tag chartOf sourceEq
      origin mesh index unique target
      (mul_nonneg C.property (Real.rpow_nonneg positive.le _)) halo b z
    have paid := primaryGridCountRate_pays
      (activeIntegerPacketModes L.chart cover.source cover.body b z)
      (Fintype.card J) C loss (δ := L.δ) positive small τ.property count
    simpa only [ForcingSeedRate.value, NNReal.coe_mul, Nat.cast_zero, mul_zero,
      zero_div, Real.rpow_zero, mul_one, neg_mul, neg_zero] using! paid.bound

/-- The velocity source may consume the repriced cover with exactly the
original fields and labels. This equality also covers the empty family. -/
theorem MixedPrimaryCover.withPrimaryGridPrices_fields
    {L : MixedPhysicalSite κ «ι» n M} {U : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (tag : Fin U.weight.count → J) (chartOf : J → «ι»)
    (sourceEq : ∀ a, cover.source a = chartOf (tag a))
    (origin : J → X) (mesh : J → Pos) (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (target : ∀ a, cover.body a ⊆ (L.chart (cover.source a)).target)
    (C loss τ : ℝ≥0) (positive : 0 < L.amplitude) (small : L.amplitude ≤ 1)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * ((C : ℝ) * L.amplitude ^ (-(loss : ℝ) * (τ : ℝ)))) :
    let newCover := cover.withPrimaryGridPrices tag chartOf sourceEq origin mesh index unique target
      C loss τ positive small halo
    newCover.source = cover.source ∧ newCover.body = cover.body ∧
      newCover.primary = cover.primary ∧
      newCover.countRate = (primaryGridCountRate n (Fintype.card J) C loss).coefficient ∧
      newCover.loss = (primaryGridCountRate n (Fintype.card J) C loss).loss * τ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end PhysicalCover

#print axioms primary_grid_card_of_coordinate_bounds
#print axioms primary_grid_card_of_real_coordinate_bounds
#print axioms actual_primary_grid_count
#print axioms primaryGridCountRate_pays
#print axioms exists_fixed_primary_cutoff_radius
#print axioms growing_primary_cutoff_radius
#print axioms primaryCutoffBody_fine_grid_halo
#print axioms exists_early_primary_grid_prices
#print axioms MixedPrimaryCover.withPrimaryGridPrices

end CriticalEmbedding.Convergence
end
