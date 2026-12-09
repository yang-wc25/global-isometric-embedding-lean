import CriticalEmbedding.Convergence.PhysicalConstructedEndpoint
import CriticalEmbedding.Convergence.PhysicalQuarticComponents
import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint

/-!
# Four successive finite weight selections on the attained installation

A local successor is assembled from one primary weight and three corrections.
Each selection sees its predecessors' physical fields and its own forcing.
On a finite continuation we retain the actual four selected weights and the
identity between their displacement and the change of state. The finite
solver is needed on prefixes issuing from the given zero-correction state.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

variable (A : BufferedScalarAtlas ι n M) (c : ι → CriticalEmbedding.E n) (s : {r : ℝ // 0 < r})
  (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
  (Fstar : M → CriticalEmbedding.E (criticalDim n)) (σ : ℝ)
local notation "G" => TransferAtlas.ofBufferedScalarAtlas A c s hs

/-- Measurements of the *chosen* weights, retaining their separate fees
at all native observations. The tensor in the second forcing is the native
smoothed original demand at multiplier `σ`; the other forcings use the
fields selected for the same prefix. -/
def PricedQuarticWeights (r : ℕ) (β : ℝ) (p : State) (K L : Fin 4 → ℝ≥0)
    (W : Fin 4 → QuarticWeight n M) : Prop :=
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    (G).part (G).chart (G).cutoff p.position d
  ∀ i a, ∀ z ∈ A.observationSet c s a,
    Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing pair.2 i)
      (W i) (installedPosition Fstar pair.1 σ) ((G).chart a) z (b (r + 1)).grade
      (Real.sqrt p.amplitude) σ p.amplitude v (K i) (L i))

/-- Actual finite sums of mode fees may be charged to the total block
prices while keeping exactly these means, real modes and imaginary modes. -/
theorem PricedQuarticWeights.packet {r : ℕ} {β : ℝ} {p : State} {K L : Fin 4 → ℝ≥0}
    {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights A c s hs b g Fstar σ r β p K L W)
    (velocity : quarticBlockVelocityPrice K ≤ (b r).velocityPrice)
    (comparison : quarticBlockComparisonPrice (b (r + 1)).grade K L ≤ (b r).comparisonPrice) :
    let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
      (G).part (G).chart (G).cutoff p.position d
    let v := p.amplitude ^ (blockExponent r + 2 * β)
    ∀ a, ∀ z ∈ A.observationSet c s a, Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights W)
      pair.2 (installedPosition Fstar pair.1 σ) ((G).chart a) z (b r) (b (r + 1)).grade
      (Real.sqrt p.amplitude) σ p.amplitude v) := by
  intro d pair v a z hz
  have part (f : Fin 4 → ℝ≥0) (i : Fin 4) : (f i : ℝ) ≤ ((∑ j, f j : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := f) (fun j _ ↦ by positivity) (Finset.mem_univ i)
  unfold quarticBlockVelocityPrice at velocity
  unfold quarticBlockComparisonPrice at comparison
  refine ⟨quarticPacketPrices_of_weightPrices W pair.2 (installedPosition Fstar pair.1 σ)
    ((G).chart a) z (b r) (b (r + 1)).grade (Real.sqrt p.amplitude) σ p.amplitude v
    (∑ i, K i : ℝ≥0) (∑ i, L i : ℝ≥0) (∑ i, K i : ℝ≥0).property
    (by exact_mod_cast velocity) (by exact_mod_cast comparison) ?_⟩
  intro i
  exact (paid i a z hz).some.enlarge p.positive.le (Real.rpow_nonneg p.positive.le _)
    (part K i) (part L i)

/-- An executed step remembers the selected weights, their individual
slots/fees and their common global displacement. This ties the iteration
to the same finite packets used for the local analytic estimates. -/
def ExecutedQuarticWeights (K L : ℕ → Fin 4 → ℝ≥0) (β : ℕ → ℝ) (r : ℕ) (p q : State) : Prop :=
  ∃ W : Fin 4 → QuarticWeight n M, PricedQuarticWeights A c s hs b g Fstar σ r (β r) p (K r) (L r) W ∧
    p.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude)

/-- Use the estimates of the returned weights without replacing their
common `Q.displacement` by an existentially chosen unrelated increment. -/
theorem exists_step_of_priced_quartic_weights
    (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0) (β cap : ℕ → ℝ) (ρ : ℝ)
    (K L : ℕ → Fin 4 → ℝ≥0) (r : ℕ) (p : State)
    (hβ₀ : 0 ≤ β r) (hβ : 2 * β r ≤ blockExponent r / 4096)
    (hm : (b r).grade ≤ (b (r + 1)).grade)
    (velocity : quarticBlockVelocityPrice (K r) ≤ (b r).velocityPrice)
    (comparison : quarticBlockComparisonPrice (b (r + 1)).grade (K r) (L r) ≤ (b r).comparisonPrice)
    (std : PhysicalIterationStandard A c s hs b g Fstar σ r p) (small : p.amplitude ≤ cap r)
    (low : ‖p.low A c s‖ < ρ) {W : Fin 4 → QuarticWeight n M}
    (fees : PricedQuarticWeights A c s hs b g Fstar σ r (β r) p (K r) (L r) W) :
    ∃ q, PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ r p q ∧
      p.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) := by
  let t := Real.sqrt p.amplitude
  let v := p.amplitude ^ (blockExponent r + 2 * β r)
  let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    (G).part (G).chart (G).cutoff p.position d
  let Q := QuarticPacketFamily.ofWeights W
  have raw := PricedQuarticWeights.packet A c s hs b g Fstar σ fees velocity comparison
  have regular : ContMDiff IM IV ∞ (installedPosition Fstar p.position σ) :=
    hstar.add (contMDiff_const_rescale p.position p.smooth σ)
  have hd := incoming_tensor_total_contMDiff g (installedPosition Fstar p.position σ) regular
    p.positive.ne' d (originalTransferDemand_spec g (installedPosition Fstar p.position σ) σ p.amplitude p.positive)
  have hp := smoothedCorrectionPair_spec (b r).grade (p.width * p.amplitude ^ (b r).ε)
    (G).part (G).chart (G).maximal (G).subordinate (G).cutoff (fun i ↦ ((G).regular i).1)
    (fun i ↦ ((G).regular i).2.1) (fun i ↦ ((G).regular i).2.2) p.position p.smooth d hd
  have hF : ContMDiff IM IV ∞ (installedPosition Fstar pair.1 σ) :=
    hstar.add (contMDiff_const_rescale _ hp.2.2.1 σ)
  have hv : 0 ≤ v := Real.rpow_nonneg p.positive.le _
  have localStep (a : ι) (z : X) (hz : z ∈ A.observationSet c s a) :
      ‖Q.displacement t (((G).chart a).symm z)‖ ≤ (b r).velocityPrice * p.amplitude ^ (2/5 : ℝ) ∧
      ExitCorrectionAt G (b r) (b (r + 1)).grade g Fstar p.position (Q.displacement t)
        σ p.amplitude p.width v ((G).chart a) z := by
    obtain ⟨q⟩ := raw a z hz
    have hz' : z ∈ ((G).chart a).target := ((G).regular a).2.2 hz
    let P := fun i ↦ q.meanPrice i + ∑ j, q.packetPrice i j
    have atom (i : Fin 4) := Q.native_bound i ((G).chart a) ((G).maximal a) z hz'
      ((b (r + 1)).grade + 2) v hv (q.meanPrice i) (q.packetPrice i) (q.mean i) (q.packet i)
    have hP (i : Fin 4) : 0 ≤ P i := (norm_nonneg _).trans (atom i).1
    have step := quartic_operation_of_finite_errors G (b r) r (b (r + 1)).grade hm g Fstar p.position
      hstar p.smooth Q.field Q.field_smooth ((G).chart a) ((G).maximal a) z hz' (Real.sq_sqrt p.positive.le)
      p.positive p.small.le hβ q.nonnegative P hP q.errorPrice q.velocityPrice q.comparisonPrice q.degree
      (fun i ↦ (atom i).1) (fun i ↦ (atom i).2) q.error
      (fun k hk i u w ↦ (q.slot k hk i u w).some.bound hF hσ hv hz')
    exact ⟨step.1, step.2.1⟩
  let q := p.next r (β r) hβ₀ (Q.displacement t) (Q.displacement_smooth t)
  have move : p.move q = Q.displacement t := p.next_move r (β r) hβ₀ _ _
  have out : q.width = v := p.next_width r (β r) hβ₀ _ _
  refine ⟨q, ⟨std, small, low, rfl, rfl, ?_, ?_⟩, move⟩
  · intro x
    obtain ⟨a, hx, hw⟩ := A.native_windows_cover c s x
    have h := (localStep a ((G).chart a x) (A.native_window_subset_cutoff c s hs a (subset_closure hw))).1
    rwa [((G).chart a).left_inv hx, ← move] at h
  · intro a z hz
    rw [move, out]
    exact (localStep a z hz).2

theorem exists_step_of_successive_weight_solves
    (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0) (β cap : ℕ → ℝ) (ρ : ℝ)
    (K L : ℕ → Fin 4 → ℝ≥0) (r : ℕ) (p : State)
    (hβ₀ : 0 ≤ β r) (hβ : 2 * β r ≤ blockExponent r / 4096)
    (hm : (b r).grade ≤ (b (r + 1)).grade)
    (velocity : quarticBlockVelocityPrice (K r) ≤ (b r).velocityPrice)
    (comparison : quarticBlockComparisonPrice (b (r + 1)).grade (K r) (L r) ≤ (b r).comparisonPrice)
    (std : PhysicalIterationStandard A c s hs b g Fstar σ r p) (small : p.amplitude ≤ cap r)
    (low : ‖p.low A c s‖ < ρ) {selected : QuarticWeightSelections (QuarticWeight n M)}
    (supply : PhysicalIndividualQuarticSolves A c s hs b g Fstar σ r (β r) p (K r) (L r) selected) :
    ∃ q, PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ r p q ∧
      ExecutedQuarticWeights A c s hs b g Fstar σ K L β r p q := by
  obtain ⟨W, fees⟩ := SuccessiveQuarticWeightSolvers.exists_weights supply
  obtain ⟨q, step, move⟩ := exists_step_of_priced_quartic_weights A c s hs b g Fstar σ hstar hσ
    β cap ρ K L r p hβ₀ hβ hm velocity comparison std small low (W := W) fees
  exact ⟨q, step, W, fees, move⟩

section Prefix

variable {S : Type*} {L : Type*} [PseudoMetricSpace L]

/-- A finite chain starting at the installed first state. Each link retains
both the physical raw relation and the record of the weights used there. -/
inductive LocalCorrectionSystem.Reached (D : LocalCorrectionSystem S L) (record : ℕ → S → S → Prop)
    (start : S) : ℕ → S → Prop where
  | initial : LocalCorrectionSystem.Reached D record start 0 start
  | step {r p q} : LocalCorrectionSystem.Reached D record start r p → D.raw r p q → record r p q →
      LocalCorrectionSystem.Reached D record start r q
  | exit {r p q} : LocalCorrectionSystem.Reached D record start r p → D.raw r p q → record r p q →
      D.residual r q ≤ 1 → D.placement r q ≤ 1 → LocalCorrectionSystem.Reached D record start (r + 1) q

/-- Restrict the protected class to states actually reachable by recorded
operations. The position, reference, costs and exit measurements all stay
those of the physical system. -/
def LocalCorrectionSystem.withRecordedSteps (D : LocalCorrectionSystem S L)
    (record : ℕ → S → S → Prop) (start : S) : LocalCorrectionSystem S L :=
  { D with
    raw := fun r p q ↦ D.raw r p q ∧ record r p q
    standard := fun r p ↦ D.standard r p ∧ D.Reached record start r p }

/-- Forget the local execution record on the very same attained run.
This preserves the first exit indices as well as its physical states. -/
def AttainedLocalRun.forgetStepRecords {D : LocalCorrectionSystem S L}
    {record : ℕ → S → S → Prop} {start : S} {cap : ℕ → ℝ} {ρ : ℝ}
    (H : AttainedLocalRun (D.withRecordedSteps record start) cap ρ start) : AttainedLocalRun D cap ρ start where
  entry := H.entry
  state := H.state
  zero := H.zero
  strict := H.strict
  initial := H.initial
  entrance := fun r ↦ ⟨(H.entrance r).1.1, (H.entrance r).2⟩
  edge := fun j ↦ (H.edge j).1
  standard := fun j ↦ (H.standard j).1
  next := H.next
  low := H.low
  exit_test := H.exit_test
  increasing_grade := H.increasing_grade

end Prefix

/-- At a reachable incoming position the source chooses one mean and each
finite nonzero mode at each of the four successive weights. The admissible
outputs and their local component prices can depend on that prefix. -/
def ReachableQuarticComponentSupply (K L : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ)
    (ρ : ℝ) (start : State) : Prop :=
  let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs b g Fstar σ K L β
  ∀ r p, D.Reached record start r p → D.standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    ∃ selected, PhysicalQuarticComponentSolves A c s hs b g Fstar σ r (β r) p (K r) (L r) selected


/-- The four global weights and their native prices can be supplied directly
on each attained prefix. The record of earlier physical moves remains available. -/
def ReachablePricedQuarticWeights (K L : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ)
    (ρ : ℝ) (start : State) : Prop :=
  let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs b g Fstar σ K L β
  ∀ r p, D.Reached record start r p → D.standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    ∃ W, PricedQuarticWeights A c s hs b g Fstar σ r (β r) p (K r) (L r) W

theorem ReachableQuarticComponentSupply.priced {K L : ℕ → Fin 4 → ℝ≥0} {β cap : ℕ → ℝ}
    {ρ : ℝ} {start : State}
    (supply : ReachableQuarticComponentSupply A c s hs b g Fstar σ K L β cap ρ start) :
    ReachablePricedQuarticWeights A c s hs b g Fstar σ K L β cap ρ start := by
  refine fun r p reached standard entry low ↦ ?_
  obtain ⟨selected, components⟩ := supply r p reached standard entry low
  exact SuccessiveQuarticWeightSolvers.exists_weights
    (physicalIndividualQuarticSolves_of_components A c s hs b g Fstar σ r (β r) p (K r) (L r) components)

private theorem reachable_weight_priced_steps
    (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0)
    (K L : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ) (ρ : ℝ) (start : State)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (hv : ∀ r, quarticBlockVelocityPrice (K r) ≤ (b r).velocityPrice)
    (hc : ∀ r, quarticBlockComparisonPrice (b (r + 1)).grade (K r) (L r) ≤ (b r).comparisonPrice)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (cls : ∀ r, cap r ≤ classPropagationThreshold G (b r))
    (observe : ∀ r i z, z ∈ A.observationSet c s i →
      ExitObservation G (b r) (b (r + 1)).grade ((G).chart i) z)
    (supply : ReachablePricedQuarticWeights A c s hs b g Fstar σ K L β cap ρ start) :
    let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs b g Fstar σ K L β
    let W := D.withRecordedSteps record start
    ∀ r p, W.standard r p → 0 < W.amplitude p → W.amplitude p < 1 →
      W.amplitude p ≤ cap r → dist W.reference (W.position p) < ρ →
      ∃ q, PricedBlockStep W.raw W.standard W.amplitude W.position W.cost r p q := by
  intro D record W r p standard _ _ entry near
  change dist 0 (p.low A c s) < ρ at near
  have low : ‖p.low A c s‖ < ρ := (dist_zero_left (p.low A c s)) ▸ near
  obtain ⟨weights, fees⟩ := supply r p standard.2 standard.1 entry low
  have hm : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  obtain ⟨q, raw, move⟩ := exists_step_of_priced_quartic_weights A c s hs b g Fstar σ hstar hσ
    β cap ρ K L r p (hβ₀ r) (hβ r) hm (hv r) (hc r) standard.1 entry low fees
  have actual : record r p q := ⟨weights, fees, move⟩
  obtain ⟨_, _, next, amp, cost⟩ :=
    raw.priced hstar hσ grades (heps r) (hβ₀ r) (hβ r) (cls r) (observe r)
  exact ⟨q, ⟨raw, actual⟩, standard,
    ⟨next, LocalCorrectionSystem.Reached.step standard.2 raw actual⟩, amp, cost⟩

/-- Continue on finite reachable paths. The low displacement estimate is
for the actual returned packet. Finite high estimates are uniform over
prolongations of the protected start by these same recorded edges. -/
theorem weightContinuation_of_reachable_prices
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0)
    (K L : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (start : State)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (hv : ∀ r, quarticBlockVelocityPrice (K r) ≤ (b r).velocityPrice)
    (hc : ∀ r, quarticBlockComparisonPrice (b (r + 1)).grade (K r) (L r) ≤ (b r).comparisonPrice)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (cls : ∀ r, cap r ≤ classPropagationThreshold G (b r))
    (ex : ∀ r, cap r ≤ physicalExitThreshold G (b r))
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation G (b r) (b (r + 1)).grade ((G).chart i) z)
    (supply : ReachablePricedQuarticWeights A c s hs b g Fstar σ K L β cap ρ start) :
    let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs b g Fstar σ K L β
    (D.withRecordedSteps record start).Continuation cap ρ := by
  intro D record
  let W := D.withRecordedSteps record start
  have hm (r : ℕ) : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades, grades]
    exact physicalOutputGrade_mono r
  refine ⟨?_, ?_, ?_⟩
  · exact reachable_weight_priced_steps A c s hs b g Fstar σ hstar hσ K L β cap ρ start
      grades heps hv hc hβ₀ hβ cls observe supply
  · intro r p entrance
    let test := passesNextGrade (D.residual r) (D.placement r) D.amplitude (cap (r + 1))
    have high : 10000 ≤ blockExponent r * ((b r).grade : ℝ) := by
      rw [grades r]
      exact physicalOutputGrade_price r
    exact physicalExitMeasurements_higher G (b r) (A.observationSet c s)
      (fun i ↦ ((G).regular i).2.1) (fun i ↦ ((G).regular i).2.2)
      (TransferAtlas.ofBufferedScalarAtlas_cutoff_le_one A hA c s hs)
      r (b (r + 1)).grade (hm r) (heps r) high g Fstar hstar hσ (hβ₀ r) (hβ r) hρ.le
      PhysicalIterationState.position PhysicalIterationState.move PhysicalIterationState.amplitude
      PhysicalIterationState.width (PricedBlockStep W.raw W.standard W.amplitude W.position W.cost r)
      test p p.smooth p.positive p.small (entrance.2.2.2.1.trans (ex r))
      p.nonnegativeExponent entrance.1.1.2 rfl (fun _ _ hop ↦
        (show PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ r _ _ from hop.1.1).exitOperation hρ.le (observe r))
  · intro r p q paid residual placement
    have op : PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ r p q := paid.1.1
    refine ⟨⟨standardPhysicalClass_of_cutoff_measurements G (b (r + 1)) g Fstar q.position
      hstar q.smooth σ q.amplitude q.width q.positive residual placement, ?_⟩,
      LocalCorrectionSystem.Reached.exit paid.2.1.2 op paid.1.2 residual placement⟩
    rw [op.exponent]
    exact previousExponentBound (Or.inr rfl) (hβ r)

theorem weightContinuation_of_reachable_solves
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0)
    (K L : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (start : State)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (hv : ∀ r, quarticBlockVelocityPrice (K r) ≤ (b r).velocityPrice)
    (hc : ∀ r, quarticBlockComparisonPrice (b (r + 1)).grade (K r) (L r) ≤ (b r).comparisonPrice)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (cls : ∀ r, cap r ≤ classPropagationThreshold G (b r))
    (ex : ∀ r, cap r ≤ physicalExitThreshold G (b r))
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation G (b r) (b (r + 1)).grade ((G).chart i) z)
    (supply : ReachableQuarticComponentSupply A c s hs b g Fstar σ K L β cap ρ start) :
    let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs b g Fstar σ K L β
    (D.withRecordedSteps record start).Continuation cap ρ := by
  exact weightContinuation_of_reachable_prices A c s hs b g Fstar σ hA hstar hσ
    K L β cap ρ hρ start grades heps hv hc hβ₀ hβ cls ex observe
    (ReachableQuarticComponentSupply.priced A c s hs b g Fstar σ supply)

/-- The witness keeps the same attained run, physical series and per-edge
weights. In particular the increment in each summand is the displacement
of its one four-weight family at the actual square-root amplitude. -/
def RecordedWeightResult (K L : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ) (ρ μ h : ℝ)
    (hp : 0 < h) (hsmall : h < 1) : Prop :=
  let D := finiteExitSystem A c s hs b g Fstar ((s : ℝ) * μ) β cap ρ
  let first := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
  let record := ExecutedQuarticWeights A c s hs b g Fstar ((s : ℝ) * μ) K L β
  ∃ H : AttainedLocalRun D cap ρ first, (∀ j, record (stageIndex H.entry j) (H.state j) (H.state (j + 1))) ∧
    PrescribedMetricWitness g (installedQuarticSeries Fstar H.state s μ)

theorem RecordedWeightResult.fixedScale {K L : ℕ → Fin 4 → ℝ≥0} {β cap : ℕ → ℝ} {ρ μ h : ℝ}
    {hp : 0 < h} {hsmall : h < 1}
    (result : RecordedWeightResult A c s hs b g Fstar K L β cap ρ μ h hp hsmall) :
    FixedScaleQuarticResult A b g Fstar c s hs μ β cap ρ h hp hsmall := by
  obtain ⟨H, _, metric⟩ := result
  exact ⟨H, metric⟩

/-- The displayed embedded map is also the series obtained by summing
these actual four-weight displacements. The finite modes in its j-th term
are the same ones whose individual prices were retained at step j. -/
theorem RecordedWeightResult.packetSeries {K L : ℕ → Fin 4 → ℝ≥0} {β cap : ℕ → ℝ} {ρ μ h : ℝ}
    {hp : 0 < h} {hsmall : h < 1}
    (result : RecordedWeightResult A c s hs b g Fstar K L β cap ρ μ h hp hsmall) :
    let σ := (s : ℝ) * μ
    let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
    ∃ (H : AttainedLocalRun D cap ρ (PhysicalIterationState.first h hp hsmall))
      (W : ℕ → Fin 4 → QuarticWeight n M),
      (∀ j, let r := stageIndex H.entry j
            PricedQuarticWeights A c s hs b g Fstar σ r (β r) (H.state j) (K r) (L r) (W j)) ∧
      (∀ j, (H.state j).move (H.state (j + 1)) =
        (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
      PrescribedMetricWitness g (fun x ↦ Fstar x + ∑' j, σ •
        (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude) x) := by
  intro σ D
  obtain ⟨H, records, metric⟩ := result
  have one (j : ℕ) : ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights A c s hs b g Fstar σ (stageIndex H.entry j) (β (stageIndex H.entry j))
        (H.state j) (K (stageIndex H.entry j)) (L (stageIndex H.entry j)) W ∧
      (H.state j).move (H.state (j + 1)) = (QuarticPacketFamily.ofWeights W).displacement
        (Real.sqrt (H.state j).amplitude) := records j
  choose W fees move using one
  refine ⟨H, W, fees, move, ?_⟩
  have same : installedQuarticSeries Fstar H.state s μ = fun x ↦ Fstar x + ∑' j, σ •
      (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude) x := by
    funext x
    apply congrArg (Fstar x + ·)
    exact tsum_congr fun j ↦ congrArg (fun U : M → V ↦ σ • U x) (move j)
  exact same ▸ metric

/-- The physical installation and the weight-labelled run issue from the
same terminal map. The common material scale is a field of the installation. -/
def InstalledWeightResult (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (P : V →L[ℝ] E a) (raw : M → V) (cb db : ℝ)
    (K L : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r)
    (ρ : ℝ) (hρ : 0 < ρ) (allowance : ℝ)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B analytic ρ hρ)
      allowance) : Prop :=
  let h := installedQuarticAmplitude A B analytic ρ hρ
  let cap := finiteExitCap A B analytic ρ hρ
  let caps : ∀ r,0<cap r := fun r =>
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl analytic hα ρ hρ r).1
  let seed := physicalInitialAmplitude_spec A B.block cap ρ hρ caps
  ∃ I : FiniteInstallationTo auxiliary (P ∘ T.F 0) P (T.F T.m) (cb / 2) (db / 4),
    I.K = T.m ∧ I.F = T.F ∧ I.U = (fun j ↦ T.F (j + 1) - T.F j) ∧
    RecordedWeightResult A T.c T.s T.scale_le_one B.block g (T.F T.m) K L β cap ρ T.μ h seed.1 (seed.2.1.trans_lt (by norm_num))

variable [CompactSpace M] [T2Space M]

theorem InstalledWeightResult.installedQuartic {g auxiliary : MetricData} {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ}
    {K L : ℕ → Fin 4 → ℝ≥0} {analytic β : ℕ → ℝ} {hα : ∀ r, 0 < analytic r}
    {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    {T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B analytic ρ hρ) allowance}
    (run : InstalledWeightResult g auxiliary A B P raw cb db K L analytic β hα ρ hρ allowance T) :
    InstalledQuarticResult g auxiliary A B P raw cb db analytic β hα ρ hρ allowance T := by
  obtain ⟨I, count, maps, moves, result⟩ := run
  exact ⟨I, count, maps, moves, RecordedWeightResult.fixedScale A T.c T.s T.scale_le_one B.block g (T.F T.m) result⟩

/-- Choose all four individual fees per grade before the reference
installation. Each later selector is asked only at a reachable physical
prefix, then along the actual earlier weight selections at that prefix.
The result records the selected four fields at every step of the attained
run. Its projection is the installed quartic endpoint. -/
def InstalledWeightEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
    ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧
      2 * ((‖P‖ * price) * reserve) < db / 2 ∧
      ∀ K L : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade
          (blockExponent (r + 1))) (K r) (L r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r),
        (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
        let h := installedQuarticAmplitude A B analytic ρ hρ
        let seed := installedQuarticAmplitude_spec A B analytic hα ρ hρ
        let cap := finiteExitCap A B analytic ρ hρ
        ∃ allowance : ℝ, 0 < allowance ∧ ∀ T : QuarticInstallationPath A g raw (B.block 0).grade h allowance,
          ReachableQuarticComponentSupply A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ) * T.μ)
            K L β cap ρ (PhysicalIterationState.first h seed.1 seed.2.1) →
          InstalledWeightResult g auxiliary A B P raw cb db K L analytic β hα ρ hρ allowance T

/-- A concrete installation supplies its terminal map and its material scale.
The four weights at every subsequent state carry individual prices. -/
def InstalledPricedWeightEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
    ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧
      2 * ((‖P‖ * price) * reserve) < db / 2 ∧
      ∀ K L : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade
          (blockExponent (r + 1))) (K r) (L r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r),
        (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
        let h := installedQuarticAmplitude A B analytic ρ hρ
        let seed := installedQuarticAmplitude_spec A B analytic hα ρ hρ
        let cap := finiteExitCap A B analytic ρ hρ
        ∃ allowance : ℝ, 0 < allowance ∧ ∀ T : QuarticInstallationPath A g raw (B.block 0).grade h allowance,
          ReachablePricedQuarticWeights A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ) * T.μ)
            K L β cap ρ (PhysicalIterationState.first h seed.1 seed.2.1) →
          InstalledWeightResult g auxiliary A B P raw cb db K L analytic β hα ρ hρ allowance T

/-- A fixed installation can be evaluated with any subsequently chosen analytic
caps that still contain its first state. The atlas price, reserve and the blocks
are fixed before the starting map, its scale, or its individual weight solves. -/
def FixedWeightEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb ∧
      2 * ((‖P‖ * price) * reserve) < db ∧
      ∀ K L : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade
          (blockExponent (r + 1))) (K r) (L r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ),
          (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
          ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar → ∀ (c : ι → X) (s : {r : ℝ // 0 < r})
            (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
            let σ := (s : ℝ) * μ
            let cap := finiteExitCap A B analytic ρ hρ
            let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
            PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start → h ≤ cap 0 →
            ReachableQuarticComponentSupply A c s hs B.block g Fstar σ K L β cap ρ start →
            Reference.Draft.heightMargins (P ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
            RecordedWeightResult A c s hs B.block g Fstar K L β cap ρ μ h hp hsmall

/-- The fixed-scale series with an individual price for every weight
selected at a reached prefix. Each recorded edge retains the displacement
of those four fields on the installed reference. -/
def FixedPricedWeightEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb ∧
      2 * ((‖P‖ * price) * reserve) < db ∧
      ∀ K L : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade
          (blockExponent (r + 1))) (K r) (L r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ),
          (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
          ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar → ∀ (c : ι → X) (s : {r : ℝ // 0 < r})
            (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
            let σ := (s : ℝ) * μ
            let cap := finiteExitCap A B analytic ρ hρ
            let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
            PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start → h ≤ cap 0 →
            ReachablePricedQuarticWeights A c s hs B.block g Fstar σ K L β cap ρ start →
            Reference.Draft.heightMargins (P ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
            RecordedWeightResult A c s hs B.block g Fstar K L β cap ρ μ h hp hsmall

theorem exists_fixed_priced_weight_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ FixedPricedWeightEndpoint g auxiliary A price := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨price, hprice, uniform⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price, hprice, ?_⟩
  intro a P cb db hcb hdb
  obtain ⟨reserve, hr, hchord, hvalue, use⟩ := uniform P hcb hdb
  refine ⟨reserve, hr, hchord, hvalue, ?_⟩
  intro K L
  obtain ⟨b, shape, blockUse⟩ := exists_physicalBlockFamily_of_weightPrices A K L
  have grades := fun r ↦ (shape r).1
  have eps := fun r ↦ (shape r).2.1
  let B := physicalTransferBlocksOfExitFamily A b grades (fun c s hs ↦ (blockUse c s hs).1)
  refine ⟨B, shape, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ Fstar smooth c s hs μ hμ hμ1 h hp hsmall
    σ cap start initial paid weights height
  let D := finiteExitSystem A c s hs b g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs b g Fstar σ K L β
  let E := D.withRecordedSteps record start
  have capBounds := finiteExitCap_spec A B c s hs analytic hα ρ hρ
  have comp (r : ℕ) : quarticBlockComparisonPrice (b (r + 1)).grade (K r) (L r) ≤ (b r).comparisonPrice := by
    exact le_of_eq (by rw [grades (r + 1), (shape r).2.2.1])
  have cont : E.Continuation cap ρ := weightContinuation_of_reachable_prices A c s hs
    b g Fstar σ hA smooth (mul_pos s.property hμ).ne' K L β cap ρ hρ start grades eps
    (fun r ↦ (shape r).2.2.2.symm.le) comp hβ₀ hβ (fun r ↦ (capBounds r).2.2.1)
    (fun r ↦ (capBounds r).2.2.2) (blockUse c s hs).1 weights
  have startClass : E.standard 0 start := ⟨initial, LocalCorrectionSystem.Reached.initial⟩
  have zero : E.position start = E.reference := PhysicalIterationState.first_low A c s h hp hsmall
  have startReg : ContMDiff IM IV ∞ ((s : ℝ) • start.position) := by
    change ContMDiff IM IV ∞ ((s : ℝ) • (0 : M → V))
    rw [smul_zero]
    exact contMDiff_const
  have firstHeight : Reference.Draft.heightMargins
      (fun x ↦ P (installedPosition Fstar ((s : ℝ) • start.position) μ x))
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by
    have projected : (fun x : M ↦ P (installedPosition Fstar ((s : ℝ) • start.position) μ x)) =
        (P : V → CriticalEmbedding.E a) ∘ Fstar := by
      funext x
      simp only [start, PhysicalIterationState.first, Pi.smul_apply, Pi.zero_apply,
        smul_zero, installedPosition, add_zero, Function.comp_apply]
    rw [projected]
    exact height
  have edges (r : ℕ) (p q : State) (hop : E.raw r p q) :
      Nonempty (LocalPhysicalPairEdge A (b r) g Fstar ((s : ℝ) • p.position) ((s : ℝ) • q.position)
        ((s : ℝ) • p.move q) r c s hs μ p.amplitude (b r).velocityPrice (β r)) :=
    ⟨PhysicalFiniteStep.localPhysicalPairEdge hop.1 hμ.ne' grades (eps r) (hβ₀ r) (hβ r)⟩
  let α := physicalUniformThreshold A b analytic ρ hρ
  obtain ⟨H, metric⟩ := use B State (A.JetSpace c s 0 3 V) ρ hρ hreserve E α β
    (fun r ↦ (physicalUniformThreshold_spec A b analytic ρ hρ hα r).1) hβ₀ hβ c s hs
    μ hμ hμ1 start startClass hp hsmall paid zero cont Fstar
    (fun p ↦ (s : ℝ) • p.position) (fun _ p q ↦ (s : ℝ) • p.move q) smooth startReg edges firstHeight
  refine ⟨H.forgetStepRecords, fun j ↦ (H.edge j).2, ?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries H Fstar s μ] at metric

theorem exists_fixed_weight_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ FixedWeightEndpoint g auxiliary A price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨price, hprice, fixed⟩ := exists_fixed_priced_weight_endpoint g auxiliary A hA
  refine ⟨price, hprice, ?_⟩
  intro a P cb db hcb hdb
  obtain ⟨reserve, hr, chord, value, family⟩ := fixed P hcb hdb
  refine ⟨reserve, hr, chord, value, ?_⟩
  intro K L
  obtain ⟨B, shape, use⟩ := family K L
  refine ⟨B, shape, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ Fstar smooth c s hs μ hμ hμ1 h hp hsmall
    σ cap start initial paid components height
  exact use ρ hρ hreserve analytic β hα hβ₀ hβ Fstar smooth c s hs μ hμ hμ1 h hp hsmall initial paid
    (ReachableQuarticComponentSupply.priced A c s hs B.block g Fstar σ components) height

/-- The high observations, normalized map, prices, native tensor, height
and chosen packet displacement all refer to the actual selected installation.
The protected physical sequence is constructed from locally attainable steps. -/
theorem exists_installed_priced_weight_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ InstalledPricedWeightEndpoint g auxiliary A price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨price, hprice, fixed⟩ := exists_fixed_priced_weight_endpoint g auxiliary A hA
  refine ⟨price, hprice, ?_⟩
  intro a P raw hraw cb db height
  obtain ⟨reserve, hr, hc, hv, family⟩ := fixed P (half_pos height.1) (half_pos height.2.1)
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro K L
  obtain ⟨B, shape, use⟩ := family K L
  refine ⟨B, shape, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ h seed cap
  have hcap (r : ℕ) : 0 < cap r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl analytic hα ρ hρ r).1
  obtain ⟨_, _, installer⟩ := exists_finite_installation_height_and_entry_at_scale g auxiliary A B.block cap ρ hρ hcap a
  obtain ⟨allowance, ha, _, _, install⟩ := installer P cb db height.1 height.2.1
  refine ⟨allowance, ha, ?_⟩
  intro T weights
  have rawReg : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact hraw
  have rawHeight : Reference.Draft.heightMargins (P ∘ T.F 0)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by rw [T.first]; exact height
  obtain ⟨I, hK, hF, hU, smooth, installedHeight, initial⟩ := install T.F T.debit T.width T.slope T.cost
    T.m T.μ T.c T.s T.scale_le_one rawReg rawHeight T.μ_pos T.slope_pos T.debit_smooth T.steps
    T.derivative T.value T.remainder T.stage
  have terminal : Reference.Draft.heightMargins (P ∘ T.F T.m)
      (fun x y ↦ (riemannianEDist IM x y).toReal) (cb / 2) (db / 2) := by
    have sameMap : installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) = T.F T.m := by
      funext x
      simp [installedPosition]
    have projected :
        (fun x : M ↦ P (installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) x)) =
          (P : V → CriticalEmbedding.E a) ∘ T.F T.m := by
      funext x
      exact congrArg P (congrFun sameMap x)
    rw [← projected]
    exact installedHeight
  exact ⟨I, hK, hF, hU, use ρ hρ hreserve analytic β hα hβ₀ hβ (T.F T.m) smooth T.c T.s
    T.scale_le_one T.μ T.μ_pos T.μ_le_one h seed.1 seed.2.1 initial.1 seed.2.2 weights terminal⟩

theorem exists_installed_weight_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ InstalledWeightEndpoint g auxiliary A price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨price, hprice, installed⟩ := exists_installed_priced_weight_endpoint g auxiliary A hA
  refine ⟨price, hprice, ?_⟩
  intro a P raw hraw cb db height
  obtain ⟨reserve, hr, chord, value, family⟩ := installed P raw hraw cb db height
  refine ⟨reserve, hr, chord, value, ?_⟩
  intro K L
  obtain ⟨B, shape, use⟩ := family K L
  refine ⟨B, shape, ?_⟩
  intro ρ hρ hreserve analytic β hα hβ₀ hβ h seed cap
  obtain ⟨allowance, positive, run⟩ := use ρ hρ hreserve analytic β hα hβ₀ hβ
  refine ⟨allowance, positive, ?_⟩
  intro T components
  exact run T (ReachableQuarticComponentSupply.priced A T.c T.s T.scale_le_one B.block g
    (T.F T.m) ((T.s : ℝ) * T.μ) components)

end CriticalEmbedding.Endpoint
