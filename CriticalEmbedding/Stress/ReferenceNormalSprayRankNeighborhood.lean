import CriticalEmbedding.Stress.ReferenceNormalSprayUniformSubmersion
import CriticalEmbedding.Stress.Phase1.FiberInterface
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

open Manifold GlobalEmbedding.Paper Filter
open scoped Topology ContDiff BigOperators

namespace CriticalEmbedding.Stress

variable {E H M Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace Y] [Fintype ι] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- One ball in the full parameter space preserves the rank-three condition
for every label on a compact slow set. Restricting the target to the actual
normal space preserves the rank at every parameter and slow point. -/
theorem referenceNormalSprayGlobalFamily_exists_rank_ball
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := fun y ↦ normalSpace (I := I) f (π y)
    Continuous (fun p : (ι → Cols N) × Y ↦ Ω p.1 p.2) →
    ∀ (hzero : ∀ y i, Ω 0 y i = A i y)
      (hΩ : ∀ q y i u, Ω q y i u ∈ S y) (K : Set Y), IsCompact K →
      (∀ y ∈ K, ∀ i, 3 ≤ Module.finrank ℝ
        ((A i y).codRestrict (S y) (fun u ↦ by rw [← hzero y i]; exact hΩ 0 y i u)).toLinearMap.range) →
      (∀ q y i, Module.finrank ℝ ((Ω q y i).codRestrict (S y) (hΩ q y i)).toLinearMap.range =
        Module.finrank ℝ (Ω q y i).toLinearMap.range) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ι → Cols N, ‖q‖ < ε → ∀ y ∈ K, ∀ i,
        3 ≤ Module.finrank ℝ ((Ω q y i).codRestrict (S y) (hΩ q y i)).toLinearMap.range := by
  classical
  intro Ω S hcont hzero hΩ K hK hseed
  have hrange (L : Cols N) (V : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
      (h : ∀ u, L u ∈ V) :
      Module.finrank ℝ (L.codRestrict V h).toLinearMap.range = Module.finrank ℝ L.toLinearMap.range := by
    let B := (L.codRestrict V h).toLinearMap
    change Module.finrank ℝ B.range = Module.finrank ℝ (V.subtype.comp B).range
    rw [LinearMap.range_comp, Submodule.finrank_map_subtype_eq]
  refine ⟨fun q y i ↦ hrange (Ω q y i) (S y) (hΩ q y i), ?_⟩
  have hopen : IsOpen {L : Cols N | 3 ≤ Module.finrank ℝ L.toLinearMap.range} := by
    convert isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := D₄)
      (F := EuclideanSpace ℝ (Fin N)) 3 using 1
    ext L
    change 3 ≤ Module.finrank ℝ L.toLinearMap.range ↔ (3 : Cardinal) ≤ Module.rank ℝ L.toLinearMap.range
    rw [← Module.finrank_eq_rank]
    norm_cast
  have hall : ∀ᶠ q : ι → Cols N in 𝓝 0, ∀ y ∈ K, ∀ i,
      3 ≤ Module.finrank ℝ (Ω q y i).toLinearMap.range := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    apply eventually_all.mpr
    intro i
    have hbase : 3 ≤ Module.finrank ℝ (Ω 0 y i).toLinearMap.range := by
      rw [hzero y i]
      exact (hseed y hy i).trans_eq (hrange (A i y) (S y) (fun u ↦ by
        rw [← hzero y i]
        exact hΩ 0 y i u))
    have hi : Continuous (fun p : (ι → Cols N) × Y ↦ Ω p.1 p.2 i) :=
      (continuous_apply i).comp hcont
    have hloc : IsOpen {p : (ι → Cols N) × Y |
        3 ≤ Module.finrank ℝ (Ω p.1 p.2 i).toLinearMap.range} := hopen.preimage hi
    exact hloc.mem_nhds (x := ((0 : ι → Cols N), y)) hbase
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ε, hε, fun q hq y hy i ↦ ?_⟩
  rw [hrange (Ω q y i) (S y) (hΩ q y i)]
  exact hball (by simpa only [dist_zero_right] using hq) y hy i

variable {EY HY Z : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y]
  [IsManifold IY 1 Y] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [TopologicalSpace Z] [CompactSpace Z]

/-- The same normal-valued slow coefficient field supplies the energy and
rank predicates for the held compression, and submersive double readings
at every complete mark, on a single ball of the original parameters. -/
theorem referenceNormalSprayGlobalFamily_exists_admissible_ball
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x))
    (hπ : ContMDiff IY I ∞ π)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hAs : ∀ i, ContMDiff IY 𝓘(ℝ, Cols N) ∞ (A i))
    (hn : ∀ y i u, A i y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    (slow : Z → Y) (r : Z → ι → Fin 2 → D₄)
    (hslow : Continuous slow) (hrc : ∀ i j, Continuous (fun z ↦ r z i j))
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z i, χ i (slow z) = 1)
    (hrank : ∀ z i, 3 ≤ Module.finrank ℝ
      (((A i (slow z)).codRestrict (normalSpace (I := I) f (π (slow z)))
        (hn (slow z) i)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := fun y ↦ normalSpace (I := I) f (π y)
    ∃ hΩ : ∀ q y i u, Ω q y i u ∈ S y,
      let B := fun q y i ↦ ((Ω q y i).codRestrict (S y) (hΩ q y i)).toLinearMap
      ContMDiff (𝓘(ℝ, ι → Cols N).prod IY) 𝓘(ℝ, ι → Cols N) ∞
          (fun p : (ι → Cols N) × Y ↦ Ω p.1 p.2) ∧
        (∀ y i, Ω 0 y i = A i y) ∧
        (∀ q y i, Phase1.energySq (B q) y i = R i y ^ 2) ∧
        ∃ ε > 0, ∀ q ∈ Metric.ball (0 : ι → Cols N) ε,
          (∀ y ∈ Set.range slow, ∀ i, Phase1.rankAtLeastThree (B q) y i) ∧
          ∀ z,
            let G : (ι → Cols N) → ι → Fin 2 → S (slow z) :=
              fun b i j ↦ B b (slow z) i (r z i j)
            HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q) := by
  classical
  intro Ω S
  obtain ⟨hsmooth, hzero, henergyΩ, _, _⟩ := referenceNormalSprayGlobalFamily_spec
    (I := I) (IY := IY) f π R χ A hf hinj hπ hR hRs hχs hAs hn henergy
    slow r hlin hplateau hrank
  obtain ⟨hΩ, δ, hδ, hread⟩ := referenceNormalSprayGlobalFamily_exists_ball_surjective_doubleReadings
    (I := I) (IY := IY) f π R χ A hf hinj hπ hR hRs hχs hAs hn henergy
    slow r hslow hrc hlin hplateau hrank
  obtain ⟨_, η, hη, hr⟩ := referenceNormalSprayGlobalFamily_exists_rank_ball
    (I := I) f π R χ A hsmooth.continuous hzero hΩ (Set.range slow) (isCompact_range hslow)
    (by rintro _ ⟨z, rfl⟩ i; exact hrank z i)
  refine ⟨hΩ, ?_⟩
  intro B
  refine ⟨hsmooth, hzero, ?_, min η δ, lt_min hη hδ, ?_⟩
  · intro q y i
    exact henergyΩ q y i
  · intro q hq
    have hqη : ‖q‖ < η := by
      have h := Metric.ball_subset_ball (min_le_left η δ) hq
      simpa only [Metric.mem_ball, dist_zero_right] using h
    exact ⟨hr q hqη, hread q (Metric.ball_subset_ball (min_le_right η δ) hq)⟩

end CriticalEmbedding.Stress
