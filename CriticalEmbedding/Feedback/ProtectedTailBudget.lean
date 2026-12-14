import CriticalEmbedding.Endpoint.ReferencePriceEndpoint
import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# A later installation purchase that preserves the first two stages

An extra cap may be chosen from the attained reference, but is only
charged at indices two and above. Every actual record on the first two
stages can therefore be read in either system, including arbitrarily many
repeats. At later stages only the direction from the smaller budget to
the larger budget is used.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Pos" => {w:ℝ // 0<w}

private theorem trace_at_larger_caps
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (F : M → Y)
    (σ : ℝ) (β cap targetCap : ℕ → ℝ) (ρ : ℝ)
    (record : ℕ → State → State → Prop) (start : State) (r : ℕ) (p : State)
    (trace : (finiteExitSystem A c s hs B.block g F σ β cap ρ).Reached record start r p)
    (le : ∀ j, j ≤ r → cap j ≤ targetCap j) :
    (finiteExitSystem A c s hs B.block g F σ β targetCap ρ).Reached record start r p := by
  have lift {j : ℕ} {u v : State}
      (edge : PhysicalFiniteStep A c s hs B.block g F σ β cap ρ j u v)
      (under : cap j ≤ targetCap j) : PhysicalFiniteStep A c s hs B.block g F σ β targetCap ρ j u v :=
    ⟨edge.input,edge.entry.trans under,edge.low,edge.amplitude,edge.exponent,edge.value,edge.correction⟩
  induction trace with
  | initial => exact .initial
  | step _ edge used ih => exact .step (ih le) (lift edge (le _ le_rfl)) used
  | exit _ edge used residual placement ih =>
    exact .exit (ih (fun j hj => le j (Nat.le_succ_of_le hj)))
      (lift edge (le _ (Nat.le_succ _))) used residual placement

/-- Tightening the physical cap leaves every earlier execution record
intact whenever it is unchanged through that stage. -/
theorem same_recorded_prefix
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (F : M → Y)
    (σ : ℝ) (β cap targetCap : ℕ → ℝ) (ρ : ℝ)
    (record : ℕ → State → State → Prop) (start : State) (r : ℕ) (p : State)
    (same : ∀ j, j ≤ r → cap j = targetCap j) :
    (finiteExitSystem A c s hs B.block g F σ β cap ρ).Reached record start r p ↔
    (finiteExitSystem A c s hs B.block g F σ β targetCap ρ).Reached record start r p := by
  constructor
  · intro trace
    exact trace_at_larger_caps A B c s hs g F σ β cap targetCap ρ record start r p trace
      (fun j hj => (same j hj).le)
  · intro trace
    exact trace_at_larger_caps A B c s hs g F σ β targetCap cap ρ record start r p trace
      (fun j hj => (same j hj).ge)

/-- The booked first exit, the installed amplitude and the reference
table survive the late purchase. The late entry need only be positive
at the stages where it is used. -/
theorem EndpointReferenceTable.buy_after_first_advance
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : Pos} {F : M → Y}
    {old : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    (table : EndpointReferenceTable A B c s F old ρ hρ)
    (paid : ∀ r, 0 < old r) (entry : ℕ → ℝ) (pos : ∀ r, 2 ≤ r → 0 < entry r) :
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ old r) ∧
      (∀ r, r ≤ 1 → tail r = old r) ∧ (∀ r, 2 ≤ r → tail r ≤ entry r) ∧
      installedQuarticAmplitude A B tail ρ hρ = installedQuarticAmplitude A B old ρ hρ ∧
      EndpointReferenceTable A B c s F tail ρ hρ ∧
      let oldCap := finiteExitCap A B old ρ hρ
      let cap := finiteExitCap A B tail ρ hρ
      (∀ r, r ≤ 1 → cap r = oldCap r) ∧
      (∀ r, cap r ≤ oldCap r) ∧ (∀ r, 2 ≤ r → cap r ≤ entry r) ∧
      ∀ (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (σ : ℝ) (β : ℕ → ℝ),
        let sys := finiteExitSystem A c s hs B.block g F σ β cap ρ
        let before := finiteExitSystem A c s hs B.block g F σ β oldCap ρ
        (∀ r, r ≤ 1 → ∀ p q, sys.raw r p q ↔ before.raw r p q) ∧
        ∀ (record : ℕ → State → State → Prop) (start : State) (r : ℕ) (p : State),
          (sys.Reached record start r p → before.Reached record start r p) ∧
          (r ≤ 1 → before.Reached record start r p → sys.Reached record start r p) := by
  let tail := fun r => if r ≤ 1 then old r else min (old r) (entry r)
  have first (r : ℕ) (hr : r ≤ 1) : tail r = old r := by
    simp only [tail,hr,ite_true]
  have later (r : ℕ) (hr : 2 ≤ r) : tail r = min (old r) (entry r) := by
    have notFirst : ¬r ≤ 1 := by omega
    simp only [tail,notFirst,ite_false]
  have bounds (r : ℕ) : 0 < tail r ∧ tail r ≤ old r := by
    by_cases hr : r ≤ 1
    · rw [first r hr]
      exact ⟨paid r,le_rfl⟩
    · have high : 2 ≤ r := by omega
      rw [later r high]
      exact ⟨lt_min (paid r) (pos r high),min_le_left _ _⟩
  have late (r : ℕ) (hr : 2 ≤ r) : tail r ≤ entry r :=
    (later r hr).le.trans (min_le_right _ _)
  have below := finiteExitCap_mono A B tail old ρ hρ (fun r => (bounds r).2)
  refine ⟨tail,bounds,first,late,
    installedQuarticAmplitude_initial_congr A B tail old ρ hρ (first 0 (by decide)),?_,?_⟩
  · intro r h u hh under
    exact table r h u hh (under.trans (below (r+1)))
  intro oldCap cap
  have same (r : ℕ) (hr : r ≤ 1) : cap r = oldCap r :=
    finiteExitCap_congr_at A B tail old ρ hρ r (first r hr)
  refine ⟨same,below,?_,?_⟩
  · intro r hr
    exact (finiteExitCap_le_uniform A B tail ρ hρ r).trans
      ((min_le_left _ _).trans (late r hr))
  intro hs g σ β sys before
  constructor
  · intro r hr p q
    change PhysicalFiniteStep A c s hs B.block g F σ β cap ρ r p q ↔
      PhysicalFiniteStep A c s hs B.block g F σ β oldCap ρ r p q
    constructor
    · intro op
      exact ⟨op.input,op.entry.trans (same r hr).le,op.low,op.amplitude,op.exponent,
        op.value,op.correction⟩
    · intro op
      exact ⟨op.input,op.entry.trans (same r hr).ge,op.low,op.amplitude,op.exponent,
        op.value,op.correction⟩
  intro record start r p
  refine ⟨fun trace => trace_at_larger_caps A B c s hs g F σ β cap oldCap ρ record start r p trace
    (fun j _ => below j),?_⟩
  intro hr
  exact (same_recorded_prefix A B c s hs g F σ β cap oldCap ρ record start r p
    (fun j hj => same j (hj.trans hr))).mpr

end CriticalEmbedding.Endpoint
end
