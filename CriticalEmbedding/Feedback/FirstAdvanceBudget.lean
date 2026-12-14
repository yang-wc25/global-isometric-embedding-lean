import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-!
# Purchase the first transition before installing the map

Only the zero-th analytic allowance is reduced. Every positive-stage
allowance, and hence every positive-stage endpoint cap, is unchanged.
The actual installed amplitude then pays the next cap even before its
power 65/32 is taken. This construction precedes the reference map,
chart centers, and any recorded correction state.
-/

noncomputable section

open Set Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

/-- The next entry is paid by the initial request, before choosing an
installation. No later entry is replaced by a different budget. -/
def firstAdvanceBudget (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : ℕ → ℝ :=
  fun r => if r = 0 then min (initial 0) (finiteExitCap A B initial ρ hρ 1) else initial r

theorem firstAdvanceBudget_positive
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ r, 0 < firstAdvanceBudget A B initial ρ hρ r := by
  intro r
  by_cases zero : r = 0
  · simp only [firstAdvanceBudget, if_pos zero]
    exact lt_min (positive 0)
      (finiteExitCap_spec A B (fun _ => 0) ⟨1, zero_lt_one⟩ le_rfl
        initial positive ρ hρ 1).1
  · simpa only [firstAdvanceBudget, if_neg zero] using positive r

theorem firstAdvanceBudget_le
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    firstAdvanceBudget A B initial ρ hρ r ≤ initial r := by
  by_cases zero : r = 0
  · subst r
    exact min_le_left _ _
  · simp only [firstAdvanceBudget, if_neg zero, le_refl]

theorem firstAdvanceBudget_succ
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    firstAdvanceBudget A B initial ρ hρ (r+1) = initial (r+1) := by
  simp only [firstAdvanceBudget, Nat.add_one_ne_zero, if_false]

theorem firstAdvanceBudget_cap_succ
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    finiteExitCap A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ (r+1) =
      finiteExitCap A B initial ρ hρ (r+1) :=
  finiteExitCap_congr_at A B _ initial ρ hρ (r+1)
    (firstAdvanceBudget_succ A B initial ρ hρ r)

/-- Both the installed amplitude and its actual first successor pay
the next cap of this very budget. -/
theorem firstAdvanceBudget_next
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ) :
    let paid := firstAdvanceBudget A B initial ρ hρ
    let h := installedQuarticAmplitude A B paid ρ hρ
    h ≤ finiteExitCap A B paid ρ hρ 1 ∧
      h^(65/32:ℝ) ≤ finiteExitCap A B paid ρ hρ 1 := by
  intro paid h
  have valid := firstAdvanceBudget_positive A B initial positive ρ hρ
  have capPositive (r : ℕ) : 0 < finiteExitCap A B paid ρ hρ r :=
    (finiteExitCap_spec A B (fun _ => 0) ⟨1, zero_lt_one⟩ le_rfl
      paid valid ρ hρ r).1
  have amplitude := physicalInitialAmplitude_spec A B.block
    (finiteExitCap A B paid ρ hρ) ρ hρ capPositive
  have seed : 0 < h ∧ h < 1 ∧ h ≤ finiteExitCap A B paid ρ hρ 0 :=
    ⟨amplitude.1, amplitude.2.1.trans_lt (by norm_num),
      amplitude.2.2.trans (min_le_left _ _)⟩
  have below : h ≤ paid 0 := seed.2.2.trans
    (finiteExitCap_spec A B (fun _ => 0) ⟨1, zero_lt_one⟩ le_rfl
      paid valid ρ hρ 0).2.1
  have cap : h ≤ finiteExitCap A B paid ρ hρ 1 := by
    rw [firstAdvanceBudget_cap_succ A B initial ρ hρ 0]
    exact below.trans (min_le_right _ _)
  have decrease : h^(65/32:ℝ) ≤ h := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge seed.1 seed.2.1.le
        (by norm_num : (1:ℝ) ≤ 65/32)
  exact ⟨cap, decrease.trans cap⟩

/-- Read the amplitude of the actual first physical edge. The frame,
reference, centers, state and analytic cap in the edge are retained. -/
theorem first_advance_cap
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : {a : ℝ // 0 < a}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    {σ ρ : ℝ} {hρ : 0 < ρ} {β initial : ℕ → ℝ}
    (positive : ∀ r, 0 < initial r)
    {p q : PhysicalIterationState (n:=n) (M:=M)}
    (step : PhysicalFiniteStep A c s hs B.block g Fstar σ β
      (finiteExitCap A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ) ρ 0 p q)
    (installed : p.amplitude =
      installedQuarticAmplitude A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ) :
    q.amplitude ≤ finiteExitCap A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ 1 := by
  rw [step.amplitude, installed]
  exact (firstAdvanceBudget_next A B initial positive ρ hρ).2

/-- Once the two genuine tensor/position tests have been proved for
that edge, its next-stage test has no remaining amplitude hypothesis. -/
theorem first_advance_passes
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : {a : ℝ // 0 < a}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    {σ ρ : ℝ} {hρ : 0 < ρ} {β initial : ℕ → ℝ}
    (positive : ∀ r, 0 < initial r)
    {p q : PhysicalIterationState (n:=n) (M:=M)}
    (step : PhysicalFiniteStep A c s hs B.block g Fstar σ β
      (finiteExitCap A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ) ρ 0 p q)
    (installed : p.amplitude =
      installedQuarticAmplitude A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ)
    (residual : physicalIterationResidual A c s hs B.block g Fstar σ 0 q ≤ 1)
    (placement : physicalIterationPlacement A c s hs B.block 0 q ≤ 1) :
    passesNextGrade (physicalIterationResidual A c s hs B.block g Fstar σ 0)
      (physicalIterationPlacement A c s hs B.block 0) PhysicalIterationState.amplitude
      (finiteExitCap A B (firstAdvanceBudget A B initial ρ hρ) ρ hρ 1) q :=
  ⟨residual, placement, first_advance_cap positive step installed⟩

#print axioms firstAdvanceBudget_positive
#print axioms firstAdvanceBudget_cap_succ
#print axioms firstAdvanceBudget_next
#print axioms first_advance_cap
#print axioms first_advance_passes

end CriticalEmbedding.Endpoint
end
