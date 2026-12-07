import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

open Manifold GlobalEmbedding.Paper Filter
open scoped Topology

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

end CriticalEmbedding.Stress
