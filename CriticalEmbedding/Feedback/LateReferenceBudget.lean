import CriticalEmbedding.Feedback.FixedSourceWeightedReference
import CriticalEmbedding.Feedback.ProtectedTailBudget

/-!
# Apply the later derivative prices to the original recorded system

The cap for each later positive jet is computed from the actual smooth
reference and its terminal multiplier. It is common to all chart centers.
On a booked state the entire smoothing width fits the chosen row cap,
and the normalized positive reference jets are paid on every observation
subwindow. The separately paid zeroth and first rows can be retained at
unit scale.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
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

/-- The smaller cap is selected before any incoming state. Both
analytic slots numbered zero and one stay exactly as installed.
The later cover can be spent on the physical buffer itself or on any
smaller sampling width. -/
theorem exists_late_weighted_reference_budget
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (μ : ℝ) (hμ : 0 < μ) (orders : ℕ → ℕ)
    (rowWidth : ℕ → ℝ) (widthPos : ∀ r, 0 < rowWidth r)
    (entry : ℕ → ℝ) (pos : ∀ r, 2 ≤ r → 0 < entry r) :
    ∃ limit : ℕ → ℝ, (∀ r, 2 ≤ r → 0 < limit r ∧ limit r ≤ entry r) ∧
    ∀ (c : idx → X) (s : Pos), (s:ℝ) ≤ 1 → ∀ (ρ : ℝ) (hρ : 0 < ρ)
      (old : ℕ → ℝ), (∀ r, 0 < old r) → EndpointReferenceTable A B c s F old ρ hρ →
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ old r) ∧
      (∀ r, r ≤ 1 → tail r = old r) ∧ (∀ r, 2 ≤ r → tail r ≤ limit r) ∧
      installedQuarticAmplitude A B tail ρ hρ = installedQuarticAmplitude A B old ρ hρ ∧
      EndpointReferenceTable A B c s F tail ρ hρ ∧
      let cap := finiteExitCap A B tail ρ hρ
      let original := finiteExitCap A B old ρ hρ
      (∀ r, r ≤ 1 → cap r = original r) ∧ (∀ r, cap r ≤ original r) ∧
      (∀ r, 2 ≤ r → ∀ p : State, p.amplitude ≤ cap r →
        let β := p.width * p.amplitude^(B.block r).ε
        p.amplitude ≤ entry r ∧ β ≤ rowWidth r ∧
        ∀ (i : idx) (K : Set X), K ⊆ A.observationSet c s i →
        let prior := nativePosition (F ∘ ((A.chart i).symm:X→M)) (c i) s
        ∀ k, 0 < k → k ≤ orders r → ∀ z ∈ K,
          β^k * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖ ≤ 1) ∧
      ∀ (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (β : ℕ → ℝ),
        let sys := finiteExitSystem A c s hs B.block g F ((s:ℝ)*μ) β cap ρ
        let before := finiteExitSystem A c s hs B.block g F ((s:ℝ)*μ) β original ρ
        (∀ r, r ≤ 1 → ∀ p q, sys.raw r p q ↔ before.raw r p q) ∧
        ∀ (record : ℕ → State → State → Prop) (start : State) (r : ℕ) (p : State),
          (sys.Reached record start r p → before.Reached record start r p) ∧
          (r ≤ 1 → before.Reached record start r p → sys.Reached record start r p) := by
  obtain ⟨width,bounds,_,cover⟩ :=
    exists_late_weighted_reference_widths A F smooth orders μ hμ rowWidth widthPos
  let gate := fun r => fixedSourceThreshold 1 (B.block r).ε (width r)
  let fees := fun r : ℕ =>
    fixedSourceThreshold_spec (K:=1) zero_le_one (B.block r).ε_pos (bounds r).1
  let limit := fun r => min (entry r) (gate r)
  have limits (r : ℕ) (hr : 2 ≤ r) : 0 < limit r ∧ limit r ≤ entry r :=
    ⟨lt_min (pos r hr) (fees r).1,min_le_left _ _⟩
  refine ⟨limit,limits,?_⟩
  intro c s small ρ hρ old paid table
  obtain ⟨tail,tight,first,later,same,charges,early,below,fits,trace⟩ :=
    table.buy_after_first_advance paid limit (fun r hr => (limits r hr).1)
  refine ⟨tail,tight,first,later,same,charges,?_⟩
  intro cap original
  refine ⟨early,below,?_,fun hs g β => trace hs g ((s:ℝ)*μ) β⟩
  intro r hr p under β
  have smallAmp : p.amplitude ≤ limit r := under.trans (fits r hr)
  have fit : β ≤ width r := by
    have b := (fees r).2.2 p.amplitude p.width p.positive
      (smallAmp.trans (min_le_right _ _)) p.width_pos p.width_le_one 1 le_rfl 1 zero_le_one le_rfl
    rw [pow_one,mul_one] at b
    exact b
  refine ⟨smallAmp.trans (limits r hr).2,fit.trans (bounds r).2,?_⟩
  intro i K inside
  have positive : 0 < β := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  exact (cover r hr).2 c s small i K ⟨β,positive⟩ inside fit

end CriticalEmbedding.Endpoint
end
