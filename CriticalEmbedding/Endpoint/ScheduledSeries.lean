import CriticalEmbedding.Endpoint.SeriesEndpoint
import CriticalEmbedding.Convergence.BlockSchedule

/-!
# The same scheduled physical operations at the endpoint

The scheduler is the actual finite-block constructor published by window 9 at
`b35920652df7a16868f84d9b1f358a2be19795d9`. The finite block-cost calculation
below exposes the interval estimate used inside its `summable_scheduled_control`.
The endpoint then uses these exact intervals and the positions and increments
of that same history (fixed manuscript 3636–3676).
-/

noncomputable section

open Filter Manifold Bundle Topology GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

/-- The actual successive entrance indices give a disjoint finite partition
of the operation indices. -/
theorem scheduled_block_cover (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0) :
    ∀ j, ∃! r, j ∈ Finset.Ico (entry r) (entry (r + 1)) := by
  intro j
  refine ⟨stageIndex entry j, ?_, ?_⟩
  · exact Finset.mem_Ico.mpr ⟨stageIndex_entered entry hz _, stageIndex_before_next entry he _⟩
  · intro r hr
    exact ((stageIndex_eq_iff entry he hz j r).mpr (Finset.mem_Ico.mp hr)).symm

/-- The entrance quota bounds each actual finite block of the very same scalar
control later used for every derivative order. Arbitrary finite block lengths
are allowed. -/
theorem scheduled_control_bounds (entry : ℕ → ℕ) (he : StrictMono entry)
    (hz : entry 0 = 0) (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (next : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) (hC : ∀ r, 0 ≤ C r)
    (budget : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r) :
    (0 ≤ fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)) ∧
    ∀ r, ∑ j ∈ Finset.Ico (entry r) (entry (r + 1)),
      C (stageIndex entry j) * h j ^ (1 / 3 : ℝ) ≤ quota r := by
  have hp (j : ℕ) : 0 < h j := by
    rw [Convergence.amplitude_closed_form h h0 next j]
    exact Real.rpow_pos_of_pos h0 _
  have hlt (j : ℕ) : h j < 1 := by
    rw [Convergence.amplitude_closed_form h h0 next j]
    exact Real.rpow_lt_one h0.le h1 (by positivity)
  refine ⟨fun j ↦ mul_nonneg (hC _) (Real.rpow_nonneg (hp j).le _), ?_⟩
  intro r
  let e := entry r
  let N := entry (r + 1) - e
  have hrec (l : ℕ) : h (e + l) = h e ^ ((65 / 32 : ℝ) ^ l) := by
    exact Convergence.amplitude_closed_form (fun n ↦ h (e + n)) (hp e)
      (fun n ↦ by simpa only [← Nat.add_assoc] using next (e + n)) l
  rw [Finset.sum_Ico_eq_sum_range]
  calc
    _ = ∑ l ∈ Finset.range N, C r * (h e) ^ ((1 / 3 : ℝ) * (65 / 32 : ℝ) ^ l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlen : l < entry (r + 1) - e := Finset.mem_range.mp hl
      have hidx : stageIndex entry (e + l) = r :=
        (stageIndex_eq_iff entry he hz _ _).mpr ⟨by dsimp [e]; omega, by omega⟩
      change C (stageIndex entry (e + l)) * h (e + l) ^ (1 / 3 : ℝ) = _
      rw [hidx, hrec, ← Real.rpow_mul (hp e).le, mul_comm ((65 / 32 : ℝ) ^ l)]
    _ ≤ quota r := (Convergence.Checks.finite_prefix_quota (h e) (1 / 3) (65 / 32) (C r)
      (hp e) (hlt e) (by norm_num) (by norm_num) (hC r) N).trans (budget r)

/-- The actual finite-exit scheduler retains both the state history and the
physical displacement attached to each legal transition. -/
theorem exists_scheduled_physical_history {S X V : Type*} [Add V]
    (step : ℕ → S → S → Prop) (test admissible : ℕ → S → Prop)
    (start : S) (hstart : admissible 0 start)
    (advance : ∀ r start, admissible r start → ∀ {m x},
      Convergence.Checks.Continuing (step r) (test r) start m x → ∃ y, step r x y)
    (forced : ∀ r start, admissible r start → ∃ K : ℕ, ∀ {x y},
      Convergence.Checks.Continuing (step r) (test r) start K x → step r x y → test r y)
    (next : ∀ r start, admissible r start → ∀ {m x y},
      Convergence.Checks.Continuing (step r) (test r) start m x →
      step r x y → test r y → admissible (r + 1) y)
    (position : S → X → V) (move : ℕ → S → S → X → V)
    (hmove : ∀ r s t, step r s t → ∀ x, position t x = position s x + move r s t x) :
    ∃ (entry : ℕ → ℕ) (state : ℕ → S), entry 0 = 0 ∧ StrictMono entry ∧ state 0 = start ∧
      (∀ r, admissible r (state (entry r))) ∧
      (∀ j, step (stageIndex entry j) (state j) (state (j + 1))) ∧
      (∀ j x, position (state (j + 1)) x = position (state j) x +
        move (stageIndex entry j) (state j) (state (j + 1)) x) ∧
      (∀ j, test (stageIndex entry j) (state (j + 1)) ↔
        j + 1 = entry (stageIndex entry j + 1)) ∧
      Tendsto (fun j ↦ Convergence.Checks.observedGrade
        (Convergence.blockExponent (stageIndex entry j))) atTop atTop := by
  obtain ⟨entry, state, hz, he, hs, ha, hl, ht, hg⟩ :=
    Convergence.exists_scheduled_history step test admissible start hstart advance forced next
  exact ⟨entry, state, hz, he, hs, ha, hl,
    fun j x ↦ hmove _ _ _ (hl j) x, ht, hg⟩

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- Physical estimates on one scheduled history enter the existing endpoint
without a separate choice of iterates, increments, blocks or amplitude. -/
theorem scheduled_physicalSeries_embedding {S : Type v}
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0) (state : ℕ → S)
    (position : S → M → V) (move : ℕ → S → S → M → V)
    (hstep : ∀ j x, position (state (j + 1)) x = position (state j) x +
      move (stageIndex entry j) (state j) (state (j + 1)) x)
    (hF0 : ContMDiff IM IV ∞ (position (state 0)))
    (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hquota : Summable quota)
    (budget : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r)
    (hgraded : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞
        (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ A : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (Convergence.blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r + 1)), ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k
          (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (extChartAt IM x).symm) O y‖ ≤
          A * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))))
    (μ : ℝ) (hμ : 0 < μ)
    (hres : ∀ x : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace IM x),
      ∀ i k, ∃ A : ℝ, ∀ᶠ j in atTop,
      ‖Installation.originalResidual g (position (state j)) x (e i) (e k)‖ ≤ (μ ^ 2 * h j) * A)
    {a : ℕ} (project : V → E a) (hproject : Continuous project) (b : M → E a)
    (d : M → M → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x → ∀ᶠ j in atTop,
      ‖(project (position (state j) x) - b x) -
        (project (position (state j) y) - b y)‖ ≤ L * d x y)
    (hval : ∀ x, ∀ᶠ j in atTop, ‖project (position (state j) x) - b x‖ ≤ η) :
    let P := fun x ↦ position (state 0) x +
      ∑' j, move (stageIndex entry j) (state j) (state (j + 1)) x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂) := by
  obtain ⟨ht, hblock⟩ := scheduled_control_bounds entry he hz h C quota h0 h1 hnext hC budget
  exact physicalSeries_embedding g (fun j ↦ position (state j))
    (fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))) hstep hF0
    (fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)) quota
    (fun r ↦ Finset.Ico (entry r) (entry (r + 1))) Convergence.blockExponent
    Convergence.blockExponent_zero Convergence.blockExponent_succ ht hquota
    (scheduled_block_cover entry he hz) hblock hgraded μ hμ h h0 h1 hnext hres
    project hproject b d hb hL hη hLip hval

#print axioms scheduled_block_cover
#print axioms scheduled_control_bounds
#print axioms exists_scheduled_physical_history
#print axioms scheduled_physicalSeries_embedding

end CriticalEmbedding.Endpoint
