import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts

/-!
# One physical primary over all spatial centers

The angular rule has a fixed number of nodes. The spatial truncation can
depend on the amplitude. Its lattice mass is retained in both positions
and in their Hermitian diagonal; it is never divided by the number of
centers. Singleton cells encode these finite masses in the existing
sampled-primary constructor, which only needs a finite measure.
-/

noncomputable section
open Set Function Filter Metric MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {n N : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
@[reducible] private local instance spatialChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance spatialChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance spatialFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- A finite positive atomic law need not have total mass one. -/
def primaryAtomicLaw {K : ℕ} (mass : Fin K → ℝ) : Measure (Fin K) :=
  Measure.sum (fun i ↦ ENNReal.ofReal (mass i) • Measure.dirac i)

instance primaryAtomicLaw_finite {K : ℕ} (mass : Fin K → ℝ) :
    IsFiniteMeasure (primaryAtomicLaw mass) := by
  constructor
  rw [primaryAtomicLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun i _ ↦ ENNReal.ofReal_lt_top)

@[simp] theorem primaryAtomicLaw_singleton {K : ℕ} (mass : Fin K → ℝ) (i : Fin K) :
    primaryAtomicLaw mass {i} = ENNReal.ofReal (mass i) := by
  rw [primaryAtomicLaw, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
  rw [Finset.sum_eq_single i]
  · simp [Measure.smul_apply, Measure.dirac_apply]
  · intro j _ ne
    simp [Measure.smul_apply, Measure.dirac_apply, ne]
  · simp

theorem primaryAtomicLaw_univ {K : ℕ} (mass : Fin K → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) :
    primaryAtomicLaw mass univ = ENNReal.ofReal (∑ i, mass i) := by
  rw [primaryAtomicLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  exact (ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ nonneg i)).symm

@[simp] theorem primaryAtomicLaw_cell_weight {K : ℕ} (mass : Fin K → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) (i : Fin K) :
    (fixedLabelCells K).weight (primaryAtomicLaw mass) i = mass i := by
  change (primaryAtomicLaw mass {i}).toReal = mass i
  rw [primaryAtomicLaw_singleton, ENNReal.toReal_ofReal (nonneg i)]

/-- The angular label is retained even when two chosen marks coincide.
The spatial type is allowed to be empty. -/
def spatialPrimaryIndex (C : Type*) [Fintype C] (N : ℕ) :
    Fin (Fintype.card (C × Fin N)) ≃ C × Fin N :=
  (Fintype.equivFin (C × Fin N)).symm

theorem spatialPrimary_sum {C A : Type*} [Fintype C] [AddCommMonoid A]
    (f : C × Fin N → A) :
    (∑ i, f (spatialPrimaryIndex C N i)) = ∑ c, ∑ j, f (c, j) := by
  rw [(spatialPrimaryIndex C N).sum_comp]
  exact Fintype.sum_prod_type f

/-- Only the fixed source/window/width tag and the angular index enter
the early inventory. The late spatial coordinate stays a lattice index. -/
theorem spatialPrimary_tag_unique {C J : Type*} [Fintype C]
    (tag : C → J) (index : C → Fin n → ℤ)
    (unique : Injective (fun c ↦ (tag c, index c))) :
    Injective (fun a : Fin (Fintype.card (C × Fin N)) ↦
      ((tag (spatialPrimaryIndex C N a).1, (spatialPrimaryIndex C N a).2),
        index (spatialPrimaryIndex C N a).1)) := by
  intro a b equal
  have tags := congrArg (fun p : (J × Fin N) × (Fin n → ℤ) ↦ p.1.1) equal
  have angles := congrArg (fun p : (J × Fin N) × (Fin n → ℤ) ↦ p.1.2) equal
  have indices := congrArg (fun p : (J × Fin N) × (Fin n → ℤ) ↦ p.2) equal
  have centers := unique (Prod.ext tags indices)
  exact (spatialPrimaryIndex C N).injective (Prod.ext centers angles)

/-- Insert the already chosen global scalar phases in the original
integer register. Unused and future letters keep their old phases. -/
def spatialPrimaryPhases {C : Type*} [Fintype C]
    (selected : C → Fin N → M → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ) :
    (ℕ ⊕ ℕ) → M → ℝ
  | .inl i => if hi : i < Fintype.card (C × Fin N) then
      selected (spatialPrimaryIndex C N ⟨i, hi⟩).1 (spatialPrimaryIndex C N ⟨i, hi⟩).2
    else other (.inl i)
  | .inr i => other (.inr i)

def spatialPrimaryWaves {C : Type*} [Fintype C]
    (selected : C → Fin N → ℝ) (other : (ℕ ⊕ ℕ) → ℝ) : (ℕ ⊕ ℕ) → ℝ
  | .inl i => if hi : i < Fintype.card (C × Fin N) then
      selected (spatialPrimaryIndex C N ⟨i, hi⟩).1 (spatialPrimaryIndex C N ⟨i, hi⟩).2
    else other (.inl i)
  | .inr i => other (.inr i)

@[simp] theorem spatialPrimary_phase_node {C : Type*} [Fintype C]
    (selected : C → Fin N → M → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ)
    (i : Fin (Fintype.card (C × Fin N))) :
    spatialPrimaryPhases selected other (.inl i.val) =
      selected (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2 := by
  rw [spatialPrimaryPhases, dif_pos i.isLt]

@[simp] theorem spatialPrimary_wave_node {C : Type*} [Fintype C]
    (selected : C → Fin N → ℝ) (other : (ℕ ⊕ ℕ) → ℝ)
    (i : Fin (Fintype.card (C × Fin N))) :
    spatialPrimaryWaves selected other (.inl i.val) =
      selected (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2 := by
  rw [spatialPrimaryWaves, dif_pos i.isLt]

theorem spatialPrimary_phases_smooth {C : Type*} [Fintype C]
    (selected : C → Fin N → M → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ)
    (smooth : ∀ c j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (selected c j))
    (old : ∀ l, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (other l)) :
    ∀ l, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (spatialPrimaryPhases selected other l) := by
  intro l
  cases l with
  | inl i =>
    by_cases hi : i < Fintype.card (C × Fin N)
    · simpa only [spatialPrimaryPhases, dif_pos hi] using
        smooth (spatialPrimaryIndex C N ⟨i, hi⟩).1 (spatialPrimaryIndex C N ⟨i, hi⟩).2
    · simpa only [spatialPrimaryPhases, dif_neg hi] using old (.inl i)
  | inr i => exact old (.inr i)

section AngularRules

variable {C Θ V : Type*} [Fintype C] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : C → Measure Θ} {φ : C → Θ → V}
variable (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)

def spatialPrimaryMass (space : C → ℝ) (i : Fin (Fintype.card (C × Fin N))) : ℝ :=
  space (spatialPrimaryIndex C N i).1 *
    (R (spatialPrimaryIndex C N i).1).weight (spatialPrimaryIndex C N i).2

theorem spatialPrimaryMass_nonneg (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (i : Fin (Fintype.card (C × Fin N))) : 0 ≤ spatialPrimaryMass R space i :=
  mul_nonneg (nonneg _) ((R _).positive _).le

theorem spatialPrimaryMass_total (space : C → ℝ) :
    (∑ i, spatialPrimaryMass R space i) = ∑ c, space c := by
  change (∑ i, (fun p : C × Fin N ↦ space p.1 * (R p.1).weight p.2)
    (spatialPrimaryIndex C N i)) = _
  refine (spatialPrimary_sum (fun p : C × Fin N ↦ space p.1 * (R p.1).weight p.2)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  change (∑ j : Fin N, space c * (R c).weight j) = space c
  rw [← Finset.mul_sum, (R c).total, mul_one]

def spatialPrimaryLaw (space : C → ℝ) : Measure (Fin (Fintype.card (C × Fin N))) :=
  primaryAtomicLaw (spatialPrimaryMass R space)

instance spatialPrimaryLaw_finite (space : C → ℝ) : IsFiniteMeasure (spatialPrimaryLaw R space) :=
  primaryAtomicLaw_finite _

theorem spatialPrimaryLaw_total (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c) :
    spatialPrimaryLaw R space univ = ENNReal.ofReal (∑ c, space c) := by
  rw [spatialPrimaryLaw, primaryAtomicLaw_univ _ (spatialPrimaryMass_nonneg R space nonneg),
    spatialPrimaryMass_total]

@[simp] theorem spatialPrimary_cell_weight (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (i : Fin (Fintype.card (C × Fin N))) :
    (fixedLabelCells (Fintype.card (C × Fin N))).weight (spatialPrimaryLaw R space) i =
      spatialPrimaryMass R space i :=
  primaryAtomicLaw_cell_weight _ (spatialPrimaryMass_nonneg R space nonneg) i

/-- These are the original material fields at the original angular nodes.
No new representative or new Gaussian is selected by this assembly. -/
def spatialPrimaryRaw (G : C → GlobalSamplingPrimary Θ n M) :
    GlobalSamplingPrimary (Fin (Fintype.card (C × Fin N))) n M where
  realPosition i := (G (spatialPrimaryIndex C N i).1).realPosition
    ((R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2)
  imagPosition i := (G (spatialPrimaryIndex C N i).1).imagPosition
    ((R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2)
  realSmooth i := (G _).realSmooth _
  imagSmooth i := (G _).imagSmooth _

def spatialPrimaryPositions (space : C → ℝ) (G : C → GlobalSamplingPrimary Θ n M) :
    GlobalSamplingPrimary (Fin (Fintype.card (C × Fin N))) n M :=
  (spatialPrimaryRaw R G).reweight (spatialPrimaryMass R space)

theorem spatialPrimary_indexed_positions (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) :
    (fixedLabelCells (Fintype.card (C × Fin N))).positions (spatialPrimaryLaw R space)
      id (spatialPrimaryRaw R G) = spatialPrimaryPositions R space G := by
  have weights : (fixedLabelCells (Fintype.card (C × Fin N))).weight (spatialPrimaryLaw R space) =
      spatialPrimaryMass R space := funext (spatialPrimary_cell_weight R space nonneg)
  unfold MeanSamplingCells.positions spatialPrimaryPositions
  rw [weights]
  rfl

def spatialPrimaryWeight (space : C → ℝ) (G : C → GlobalSamplingPrimary Θ n M)
    (wave : C → Fin N → ℝ) : QuarticWeight n M :=
  (fixedLabelCells (Fintype.card (C × Fin N))).weightField (spatialPrimaryLaw R space)
    id (spatialPrimaryRaw R G)
    (fun i ↦ wave (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2)

theorem spatialPrimary_real_position (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) (i : Fin (Fintype.card (C × Fin N))) :
    (spatialPrimaryPositions R space G).realPosition i =
      Real.sqrt (space (spatialPrimaryIndex C N i).1) •
        ((R (spatialPrimaryIndex C N i).1).positions (G (spatialPrimaryIndex C N i).1)).realPosition
          (spatialPrimaryIndex C N i).2 := by
  change Real.sqrt (space _ * (R _).weight _) • (G _).realPosition _ =
    Real.sqrt (space _) • (Real.sqrt ((R _).weight _) • (G _).realPosition _)
  rw [Real.sqrt_mul (nonneg _), mul_smul]

theorem spatialPrimary_imag_position (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) (i : Fin (Fintype.card (C × Fin N))) :
    (spatialPrimaryPositions R space G).imagPosition i =
      Real.sqrt (space (spatialPrimaryIndex C N i).1) •
        ((R (spatialPrimaryIndex C N i).1).positions (G (spatialPrimaryIndex C N i).1)).imagPosition
          (spatialPrimaryIndex C N i).2 := by
  change Real.sqrt (space _ * (R _).weight _) • (G _).imagPosition _ =
    Real.sqrt (space _) • (Real.sqrt ((R _).weight _) • (G _).imagPosition _)
  rw [Real.sqrt_mul (nonneg _), mul_smul]

/-- The physical displacement is the spatially weighted sum of the
already chosen angular packets. This equality holds as global maps. -/
theorem spatialPrimaryWeight_field (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) (wave : C → Fin N → ℝ) :
    (spatialPrimaryWeight R space G wave).field =
      ∑ c, Real.sqrt (space c) • ((R c).weightField (G c) (wave c)).field := by
  change (0 : M → Y) + ∑ i,
    ((fixedLabelCells (Fintype.card (C × Fin N))).positions (spatialPrimaryLaw R space)
      id (spatialPrimaryRaw R G)).realPosition i = _
  rw [zero_add, spatialPrimary_indexed_positions R space nonneg]
  simp_rw [spatialPrimary_real_position R space nonneg]
  refine (spatialPrimary_sum (fun p : C × Fin N ↦
    Real.sqrt (space p.1) • ((R p.1).positions (G p.1)).realPosition p.2)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  change (∑ j, Real.sqrt (space c) • ((R c).positions (G c)).realPosition j) =
    Real.sqrt (space c) • ((0 : M → Y) + ∑ j,
      ((fixedLabelCells N).positions (R c).indexMass id ((G c).select (R c).node)).realPosition j)
  rw [zero_add, (R c).indexed_positions, Finset.smul_sum] <;> rfl

/-- The same spatial masses multiply the Hermitian means, with both
quadratures retained. Angular means still refer to their original laws. -/
theorem spatialPrimary_hermitian_diagonal (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M X) (z : X) :
    (∑ i, (spatialPrimaryPositions R space G).chartMean e i z) =
      ∑ c, space c • (∑ j, (R c).weight j • (G c).chartMean e ((R c).node j) z) := by
  have each (i : Fin (Fintype.card (C × Fin N))) :
      (spatialPrimaryPositions R space G).chartMean e i z =
        space (spatialPrimaryIndex C N i).1 •
          ((R (spatialPrimaryIndex C N i).1).weight (spatialPrimaryIndex C N i).2 •
            (G (spatialPrimaryIndex C N i).1).chartMean e
              ((R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2) z) := by
    rw [spatialPrimaryPositions, GlobalSamplingPrimary.chartMean_reweight _ _
      (spatialPrimaryMass_nonneg R space nonneg)]
    change (space _ * (R _).weight _) • (G _).chartMean e _ z = _
    exact mul_smul _ _ _
  simp_rw [each]
  refine (spatialPrimary_sum (fun p : C × Fin N ↦
    space p.1 • ((R p.1).weight p.2 • (G p.1).chartMean e ((R p.1).node p.2) z))).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.smul_sum] <;> rfl

/-- Integer phase averaging sees this exact diagonal. Its label is the
flattened original center and angular slot, not the selected mark value. -/
theorem spatialPrimary_registered_zero (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) (wave : C → Fin N → ℝ)
    (phase : (ℕ ⊕ ℕ) → X → ℝ) («λ» : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let lift := LiftedWeightCarriers.integer (spatialPrimaryWeight R space G wave)
      sampledPrimaryLabel phase «λ»
    formalTrigMean (physicalGramCoefficients lift lift e z u v) =
      (∑ c, space c • (∑ j, (R c).weight j • (G c).chartMean e ((R c).node j) z)) u v := by
  intro lift
  rw [← spatialPrimary_hermitian_diagonal R space nonneg G,
    ← spatialPrimary_indexed_positions R space nonneg G]
  simpa only [ContinuousLinearMap.sum_apply] using!
    sampled_registered_zero_coefficient (fixedLabelCells (Fintype.card (C × Fin N)))
      (spatialPrimaryLaw R space) id (spatialPrimaryRaw R G)
      (fun i ↦ wave (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2) phase «λ» e z u v

/-- The lattice scaling appears literally in the reconstructed position.
Its mass is not turned into a probability on the spatial truncation. -/
theorem spatialPrimary_lattice_mass {h δ : ℝ} (hh : 0 < h)
    (i : Fin (Fintype.card (C × Fin N))) :
    Real.sqrt (spatialPrimaryMass R (fun _ ↦ h ^ ((n : ℝ) * δ)) i) =
      h ^ ((n : ℝ) * δ / 2) *
        Real.sqrt ((R (spatialPrimaryIndex C N i).1).weight (spatialPrimaryIndex C N i).2) := by
  rw [spatialPrimaryMass, Real.sqrt_mul (Real.rpow_nonneg hh.le _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hh.le]
  congr 2
  ring

section Supports

variable {«ι» : Type*} [Fintype «ι»]

variable (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
  (G : C → GlobalSamplingPrimary Θ n M) (wave : C → Fin N → ℝ)
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (m depth : ℕ) (K fee : ℝ)
local notation "cells" => fixedLabelCells (Fintype.card (C × Fin N))
local notation "raw" => spatialPrimaryRaw R G
local notation "law" => spatialPrimaryLaw R space
local notation "waves" => fun i ↦ wave (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2

variable (cost : SampledPrimaryCosts (fixedLabelCells (Fintype.card (C × Fin N)))
    (spatialPrimaryLaw R space) id (spatialPrimaryRaw R G)
    (fun i ↦ wave (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2) site m depth K fee)

theorem spatialPrimary_selected_weight :
    (cost.components cells law id raw waves).selected.weight = spatialPrimaryWeight R space G wave := rfl

/-- Construct the global support cover from the actual source supports.
The count comes from the geometric halo on the fixed tag inventory. -/
def spatialPrimary_gridCover {J : Type*} [Fintype J]
    (source : C → «ι») (body : C → Set X) (tag : C → J) (chartOf : J → «ι»)
    (sourceEq : ∀ c, source c = chartOf (tag c))
    (origin : J → X) (mesh : J → Pos) (index : C → Fin n → ℤ)
    (unique : Injective (fun c ↦ (tag c, index c)))
    (target : ∀ c, body c ⊆ (site.chart (source c)).target)
    (closed : ∀ c, IsClosed ((site.chart (source c)).symm '' body c))
    (off : ∀ c j x, x ∉ (site.chart (source c)).symm '' body c →
      (G c).realPosition ((R c).node j) x = 0 ∧ (G c).imagPosition ((R c).node j) x = 0)
    (radius loss τ : ℝ≥0) (positive : 0 < site.amplitude) (small : site.amplitude ≤ 1)
    (halo : ∀ c, ∀ y ∈ body c, ∀ j,
      |(y - nativeGridCenter (origin (tag c)) (mesh (tag c)) (index c)) j| ≤
        (mesh (tag c) : ℝ) * ((radius : ℝ) * site.amplitude ^ (-(loss : ℝ) * (τ : ℝ)))) :
    MixedPrimaryCover site (cost.components cells law id raw waves).selected := by
  let source' := fun i : Fin (Fintype.card (C × Fin N)) ↦ source (spatialPrimaryIndex C N i).1
  let body' := fun i : Fin (Fintype.card (C × Fin N)) ↦ body (spatialPrimaryIndex C N i).1
  let tag' := fun i : Fin (Fintype.card (C × Fin N)) ↦
    (tag (spatialPrimaryIndex C N i).1, (spatialPrimaryIndex C N i).2)
  let rate := primaryGridCountRate n (Fintype.card (J × Fin N)) radius loss
  refine cost.cover cells law id raw waves source' body' (fun i ↦ closed _) ?_ ?_
    rate.coefficient (rate.loss * τ) ?_
  · intro i
    rw [spatialPrimary_indexed_positions R space nonneg G]
    apply closure_minimal _ (closed _)
    intro x hx
    by_contra outside
    apply hx
    change Real.sqrt (spatialPrimaryMass R space i) •
      (G (spatialPrimaryIndex C N i).1).realPosition
        ((R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2) x = 0
    rw [(off _ _ x outside).1, smul_zero]
  · intro i
    rw [spatialPrimary_indexed_positions R space nonneg G]
    apply closure_minimal _ (closed _)
    intro x hx
    by_contra outside
    apply hx
    change Real.sqrt (spatialPrimaryMass R space i) •
      (G (spatialPrimaryIndex C N i).1).imagPosition
        ((R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2) x = 0
    rw [(off _ _ x outside).2, smul_zero]
  · intro b z _
    have count := actual_primary_grid_count site.chart source' body' tag'
      (fun a : J × Fin N ↦ chartOf a.1) (fun i ↦ sourceEq _)
      (fun a : J × Fin N ↦ origin a.1) (fun a : J × Fin N ↦ mesh a.1)
      (fun i ↦ index (spatialPrimaryIndex C N i).1)
      (spatialPrimary_tag_unique tag index unique) (fun i ↦ target _)
      (mul_nonneg radius.property (Real.rpow_nonneg positive.le _)) (fun i ↦ halo _) b z
    have paid := primaryGridCountRate_pays
      (activeIntegerPacketModes site.chart source' body' b z)
      (Fintype.card (J × Fin N)) radius loss (δ := site.δ) positive small τ.property count
    simpa [rate, ForcingSeedRate.value, NNReal.coe_mul, neg_mul] using paid.bound

end Supports
end AngularRules

section OriginalGaussianFamily

variable {C Θ «ι» : Type*} [Fintype C] [Fintype «ι»] [T2Space M]
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}

/-- The multicenter raw family can be made from the existing literal
chart indicators; the extension and the Gaussian are not rebuilt. -/
def spatialGaussianOriginal («D» : C → Θ → FixedGaussianMaterial site) :
    C → GlobalSamplingPrimary Θ n M := fun c ↦ FixedGaussianMaterial.family («D» c)

theorem spatialGaussianOriginal_fields («D» : C → Θ → FixedGaussianMaterial site)
    (c : C) (θ : Θ) :
    (spatialGaussianOriginal «D» c).realPosition θ = («D» c θ).onManifold («D» c θ).nativeReal ∧
    (spatialGaussianOriginal «D» c).imagPosition θ = («D» c θ).onManifold («D» c θ).nativeImag :=
  ⟨rfl, rfl⟩

theorem spatialGaussianOriginal_supports («D» : C → Θ → FixedGaussianMaterial site)
    (c : C) (θ : Θ) :
    tsupport ((spatialGaussianOriginal «D» c).realPosition θ) ⊆
        («D» c θ).chart.symm '' («D» c θ).body ∧
    tsupport ((spatialGaussianOriginal «D» c).imagPosition θ) ⊆
        («D» c θ).chart.symm '' («D» c θ).body :=
  ⟨(«D» c θ).real_spec.2.1, («D» c θ).imag_spec.2.1⟩

/-- A common spatial body may contain the angle-dependent original
cutoff bodies. Exterior zero follows from those actual placements. -/
theorem spatialGaussianOriginal_off («D» : C → Θ → FixedGaussianMaterial site)
    (source : C → «ι») (body : C → Set X)
    (same : ∀ c θ, («D» c θ).source = source c)
    (inside : ∀ c θ, («D» c θ).body ⊆ body c)
    (c : C) (θ : Θ) (x : M)
    (outside : x ∉ (site.chart (source c)).symm '' body c) :
    (spatialGaussianOriginal «D» c).realPosition θ x = 0 ∧
      (spatialGaussianOriginal «D» c).imagPosition θ x = 0 := by
  have original : x ∉ («D» c θ).chart.symm '' («D» c θ).body := by
    intro hit
    apply outside
    obtain ⟨y, hy, equal⟩ := hit
    refine ⟨y, inside c θ hy, ?_⟩
    change (site.chart («D» c θ).source).symm y = x at equal
    simpa only [same c θ] using equal
  exact ⟨image_eq_zero_of_notMem_tsupport (fun seen ↦ original ((«D» c θ).real_spec.2.1 seen)),
    image_eq_zero_of_notMem_tsupport (fun seen ↦ original ((«D» c θ).imag_spec.2.1 seen))⟩

end OriginalGaussianFamily

#print axioms primaryAtomicLaw_finite
#print axioms spatialPrimaryMass_total
#print axioms spatialPrimary_indexed_positions
#print axioms spatialPrimaryWeight_field
#print axioms spatialPrimary_hermitian_diagonal
#print axioms spatialPrimary_registered_zero
#print axioms spatialPrimary_lattice_mass
#print axioms spatialPrimary_gridCover

end CriticalEmbedding.Convergence
end
