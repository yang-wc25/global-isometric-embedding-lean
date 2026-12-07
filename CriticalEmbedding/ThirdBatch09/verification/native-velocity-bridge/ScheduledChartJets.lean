import CriticalEmbedding.ThirdBatch09.NativeVelocityJets
import CriticalEmbedding.Endpoint.ChartBuffer
import GlobalEmbedding.Offline.FiniteBlockSchedule

open Set Manifold IsManifold GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09

open Convergence Correction.Phase1

variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]

local notation "IM" => 𝓘(ℝ, X)

theorem scheduled_chartJets_of_nativeVelocityTables
    (x : M) (material : OpenPartialHomeomorph M X)
    (hmaterial : material ∈ maximalAtlas IM ∞ M) (hx : x ∈ material.source)
    (U : ℕ → M → Y) (native : ℕ → X → Y) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (c : X) {P O : Set X} (hP : IsOpen P) (hPx : material x ∈ P) (hO : IsOpen O)
    (hscale : MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) P O)
    (hnative : ∀ j, ContDiffOn ℝ ∞ (native j) O)
    (hid : ∀ j, EqOn (U j ∘ material.symm)
      (fun z ↦ ((s : ℝ) * μ) • native j ((s : ℝ)⁻¹ • (z - c))) P)
    (entry : ℕ → ℕ) (hz : entry 0 = 0) (he : StrictMono entry)
    (h C β : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hβ0 : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (hvalue : ∀ j, ∀ z ∈ O,
      ‖native j z‖ ≤ C (stageIndex entry j) * h j ^ (2 / 5 : ℝ))
    (hvelocity : ∀ j, ∀ z ∈ O,
      let r := stageIndex entry j
      NativeVelocityTable (Checks.outputGrade (blockExponent (r + 1)) + 2)
        O z (h j ^ (blockExponent r + 2 * β r)) (native j) (C r * h j ^ (2 / 5 : ℝ))) :
    ∃ W : Set X, IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      ∀ k : ℕ, ∃ A : ℝ, ∀ r, k ≤ Checks.observedGrade (blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r + 1)), ∀ y ∈ W,
          ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤
            A * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)) := by
  let grade := fun r => Checks.observedGrade (blockExponent r)
  let t := fun j => C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
  have hh (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h0 hnext j]
    exact Real.rpow_pos_of_pos h0 _
  have hh1 (j : ℕ) : h j ≤ 1 := by
    rw [amplitude_closed_form h h0 hnext j]
    exact (Real.rpow_lt_one h0.le h1 (by positivity)).le
  have ht (j : ℕ) : 0 ≤ t j := mul_nonneg (hC _) (Real.rpow_nonneg (hh j).le _)
  apply Endpoint.chartJets_of_material_atlas x material hmaterial hx U native s μ hμ c hP hPx
    hO hscale hnative hid t ht (fun r => Finset.Ico (entry r) (entry (r + 1))) grade
  intro k
  refine ⟨1, ?_⟩
  intro r hkr j hj z hzO
  have hidx : stageIndex entry j = r :=
    (stageIndex_eq_iff entry he hz j r).mpr (Finset.mem_Ico.mp hj)
  have hplace := hvalue j z hzO
  have hvel := hvelocity j z hzO
  dsimp only at hvel
  rw [hidx] at hplace hvel
  have hprice := nativePlacementJet_le_of_velocityTable r k hkr (hh j) (hh1 j)
    (hβ0 r) (hβ r) (hC r) hO hzO (native j) hplace hvel
  simpa only [t, hidx, one_mul] using hprice

end CriticalEmbedding.ThirdBatch09
