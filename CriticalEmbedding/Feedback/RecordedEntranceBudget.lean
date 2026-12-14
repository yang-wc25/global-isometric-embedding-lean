import CriticalEmbedding.Endpoint.ReferencePriceEndpoint
import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Restore the original requested zeroth slot on the attained run

The public material reader retains the requested budget at zero. An
installed run can be charged using its smaller attained amplitude there.
Once the first state is fixed, these presentations have the same recorded
states, even when a trace repeats at zero. All positive caps and the
reference table are literally unchanged.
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

private theorem trace_under_entrance
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
    (σ : ℝ) (β source target : ℕ → ℝ) (ρ h : ℝ)
    (canRead : ∀ (j : ℕ) (t : ℝ), t ≤ h → t ≤ source j → t ≤ target j)
    (record : ℕ → State → State → Prop) (start : State) (small : start.amplitude ≤ h)
    (r : ℕ) (p : State)
    (trace : (finiteExitSystem A c s hs B.block g F σ β source ρ).Reached record start r p) :
    (finiteExitSystem A c s hs B.block g F σ β target ρ).Reached record start r p ∧
    p.amplitude ≤ h := by
  have lift {j : ℕ} {x y : State} (paid : x.amplitude ≤ h)
      (step : PhysicalFiniteStep A c s hs B.block g F σ β source ρ j x y) :
      PhysicalFiniteStep A c s hs B.block g F σ β target ρ j x y ∧ y.amplitude ≤ h := by
    refine ⟨⟨step.input,canRead j _ paid step.entry,step.low,step.amplitude,step.exponent,
      step.value,step.correction⟩,?_⟩
    rw [step.amplitude]
    exact (Real.rpow_le_rpow_of_exponent_ge x.positive x.small.le
      (show (1:ℝ) ≤ 65/32 by norm_num)).trans ((Real.rpow_one _).le.trans paid)
  induction trace with
  | initial => exact ⟨.initial,small⟩
  | step _ edge used ih =>
    obtain ⟨same,below⟩ := lift ih.2 edge
    exact ⟨.step ih.1 same used,below⟩
  | exit _ edge used residual placement ih =>
    obtain ⟨same,below⟩ := lift ih.2 edge
    exact ⟨.exit ih.1 same used residual placement,below⟩

/-- Reconcile the exact public budget equation with the actual trace.
Both directions of record transport work for an arbitrary predicate on
operations, with the same initial state, witnesses and terminal state. -/
theorem EndpointReferenceTable.restore_requested_entrance
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : Pos} {F : M → CriticalEmbedding.E (criticalDim n)}
    {old : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    (table : EndpointReferenceTable A B c s F old ρ hρ)
    (request : ℕ → ℝ) (positive : ∀ j, 0 < request j)
    (bought : ∀ j, 0 < old j ∧ old j ≤ request j)
    (first : finiteExitCap A B old ρ hρ 0 = installedQuarticAmplitude A B request ρ hρ) :
    let h := installedQuarticAmplitude A B request ρ hρ
    ∃ budget : ℕ → ℝ, (∀ j, 0 < budget j ∧ budget j ≤ request j) ∧ budget 0 = request 0 ∧
      (∀ j, 0 < j → budget j = old j) ∧
      installedQuarticAmplitude A B budget ρ hρ = h ∧
      EndpointReferenceTable A B c s F budget ρ hρ ∧
      let cap := finiteExitCap A B budget ρ hρ
      let prior := finiteExitCap A B old ρ hρ
      (∀ j, 0 < j → cap j = prior j) ∧
      (∀ (j : ℕ) (t : ℝ), t ≤ h → (t ≤ cap j ↔ t ≤ prior j)) ∧
      ∀ (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (σ : ℝ) (β : ℕ → ℝ)
        (record : ℕ → State → State → Prop) (start : State), start.amplitude ≤ h →
        ∀ (r : ℕ) (p : State),
        (finiteExitSystem A c s hs B.block g F σ β cap ρ).Reached record start r p ↔
        (finiteExitSystem A c s hs B.block g F σ β prior ρ).Reached record start r p := by
  intro h
  let budget := fun j : ℕ => if j = 0 then request j else old j
  have zero : budget 0 = request 0 := if_pos rfl
  have later (j : ℕ) (hj : 0 < j) : budget j = old j := if_neg hj.ne'
  have valid (j : ℕ) : 0 < budget j ∧ budget j ≤ request j := by
    cases j with
    | zero => rw [zero]; exact ⟨positive _,le_rfl⟩
    | succ j => rw [later _ (Nat.succ_pos _)]; exact bought _
  let cap := finiteExitCap A B budget ρ hρ
  let prior := finiteExitCap A B old ρ hρ
  have tail (j : ℕ) (hj : 0 < j) : cap j = prior j :=
    finiteExitCap_congr_at A B budget old ρ hρ j (later j hj)
  have rises (j : ℕ) : old j ≤ budget j := by
    cases j with
    | zero => exact (bought 0).2.trans_eq zero.symm
    | succ j => exact (later _ (Nat.succ_pos j)).symm.le
  have under : h ≤ cap 0 :=
    first.symm.le.trans (finiteExitCap_mono A B old budget ρ hρ rises 0)
  have same (j : ℕ) (t : ℝ) (ht : t ≤ h) : t ≤ cap j ↔ t ≤ prior j := by
    cases j with
    | zero => exact ⟨fun _ => ht.trans_eq first.symm,fun _ => ht.trans under⟩
    | succ j => rw [tail _ (Nat.succ_pos _)]
  refine ⟨budget,valid,zero,later,installedQuarticAmplitude_initial_congr A B budget request ρ hρ zero,
    ?_,tail,same,?_⟩
  · intro r a u ha cutoff
    exact table r a u ha (cutoff.trans_eq (tail _ (Nat.succ_pos _)))
  intro hs g σ β record start small r p
  constructor
  · intro trace
    exact (trace_under_entrance A B c s hs g F σ β cap prior ρ h (fun j t ht => (same j t ht).mp)
      record start small r p trace).1
  · intro trace
    exact (trace_under_entrance A B c s hs g F σ β prior cap ρ h (fun j t ht => (same j t ht).mpr)
      record start small r p trace).1

end CriticalEmbedding.Endpoint
end
