import CriticalEmbedding.Feedback.RecordedEntranceBudget
import CriticalEmbedding.Feedback.ProtectedTailBudget

/-!
# A common budget for the radial readings and the recorded advance

Restore the requested initial slot of the executed system. Its charged
first exit still fits the radial budget. Take the minimum of the radial
and later integral allowances only from stage two onwards. This retains
the actual first operation, including its record, through any repeats.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Pos" => {w:ℝ // 0<w}

/-- Combine the recorded advance with a positive-cost radial reading.
The reference table is taken from the actual advance. No lower bound
on the later integral allowances at zero or one is needed. -/
theorem EndpointReferenceTable.buy_recorded_radial_tail
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : Pos} {F : M → CriticalEmbedding.E (criticalDim n)}
    {used : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    (table : EndpointReferenceTable A B c s F used ρ hρ)
    (request radial late : ℕ → ℝ)
    (bounded : ∀ j, 0 < used j ∧ used j ≤ request j)
    (first : finiteExitCap A B used ρ hρ 0 = installedQuarticAmplitude A B request ρ hρ)
    (one : used 1 = installedQuarticAmplitude A B request ρ hρ)
    (exit : finiteExitCap A B used ρ hρ 1 = installedQuarticAmplitude A B request ρ hρ)
    (room : ∀ j, 0 < radial j)
    (zero : radial 0 = request 0)
    (next : installedQuarticAmplitude A B request ρ hρ ≤ radial 1)
    (paid : ∀ j, 2 ≤ j → 0 < late j) :
    let h := installedQuarticAmplitude A B request ρ hρ
    ∃ caps : ℕ → ℝ,
      (∀ j, 0 < caps j ∧ caps j ≤ request j) ∧ caps 0 = request 0 ∧ caps 1 = h ∧
      (∀ j, caps j ≤ radial j) ∧ (∀ j, 2 ≤ j → caps j ≤ late j) ∧
      installedQuarticAmplitude A B caps ρ hρ = h ∧
      EndpointReferenceTable A B c s F caps ρ hρ ∧
      let cap := finiteExitCap A B caps ρ hρ
      let prior := finiteExitCap A B used ρ hρ
      cap 1 = h ∧
      (∀ j, cap j ≤ finiteExitCap A B radial ρ hρ j) ∧
      (∀ j t, t ≤ h → t ≤ cap j → t ≤ prior j) ∧
      ∀ (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (σ : ℝ) (β : ℕ → ℝ),
        let sys := finiteExitSystem A c s hs B.block g F σ β cap ρ
        let original := finiteExitSystem A c s hs B.block g F σ β prior ρ
        (∀ j, j ≤ 1 → ∀ p q : State, p.amplitude ≤ h → (sys.raw j p q ↔ original.raw j p q)) ∧
        ∀ (record : ℕ → State → State → Prop) (start : State), start.amplitude ≤ h →
          ∀ (j : ℕ) (p : State),
            (sys.Reached record start j p → original.Reached record start j p) ∧
            (j ≤ 1 → original.Reached record start j p → sys.Reached record start j p) := by
  intro h
  obtain ⟨initial,bounds,initial₀,positive,initialHeight,reference,agree,read,transport⟩ :=
    table.restore_requested_entrance request
      (fun j => (bounded j).1.trans_le (bounded j).2) bounded first
  let price := fun j => min (radial j) (late j)
  obtain ⟨caps,under,early,later,height,charges,unchanged,smaller,_,records⟩ :=
    reference.buy_after_first_advance (fun j => (bounds j).1) price
      (fun j hj => lt_min (room j) (paid j hj))
  have entrance := (early 0 (by decide)).trans initial₀
  have firstSlot : caps 1 = h := (early 1 le_rfl).trans ((positive 1 Nat.zero_lt_one).trans one)
  have radialBound (j : ℕ) : caps j ≤ radial j := by
    by_cases hj : 2 ≤ j
    · exact (later j hj).trans (min_le_left _ _)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (entrance.trans zero.symm).le
    · exact firstSlot.trans_le next
  refine ⟨caps,fun j => ⟨(under j).1,(under j).2.trans (bounds j).2⟩,entrance,firstSlot,
    radialBound,fun j hj => (later j hj).trans (min_le_right _ _),
    height.trans initialHeight,charges,?_⟩
  intro cap prior
  refine ⟨(unchanged 1 le_rfl).trans ((agree 1 Nat.zero_lt_one).trans exit),
    finiteExitCap_mono A B caps radial ρ hρ radialBound,
    fun j t ht hcap => (read j t ht).mp (hcap.trans (smaller j)),?_⟩
  intro hs g σ β sys original
  obtain ⟨raw,trace⟩ := records hs g σ β
  constructor
  · intro j hj p q hp
    refine (raw j hj p q).trans ?_
    change PhysicalFiniteStep A c s hs B.block g F σ β (finiteExitCap A B initial ρ hρ) ρ j p q ↔
      PhysicalFiniteStep A c s hs B.block g F σ β prior ρ j p q
    constructor
    · intro step
      exact ⟨step.input,(read j _ hp).mp step.entry,step.low,step.amplitude,step.exponent,
        step.value,step.correction⟩
    · intro step
      exact ⟨step.input,(read j _ hp).mpr step.entry,step.low,step.amplitude,step.exponent,
        step.value,step.correction⟩
  intro record start small j p
  have same := transport hs g σ β record start small j p
  exact ⟨fun path => same.mp ((trace record start j p).1 path),
    fun hj path => (trace record start j p).2 hj (same.mpr path)⟩

end CriticalEmbedding.Endpoint
end
