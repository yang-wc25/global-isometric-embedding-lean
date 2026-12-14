import CriticalEmbedding.Feedback.FirstComponentFailure
import CriticalEmbedding.Feedback.ExecutedComponentWeights

/-!
# An actual obstruction at a reached physical state

A potential extension uses the displacement of its own paid components.
On the first deficient state there is no record at all. On all strictly
earlier eligible states the same block prices buy an actual extension.
The four tests on the deficient state come from the original installation.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v} {κ : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq κ] [T2Space M] [CompactSpace M]

local notation "Scale" => {s : ℝ // 0 < s}
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
  {depth : ℕ → ℕ} {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ : ℝ} {c : idx → CriticalEmbedding.E n} {s : Scale} {hs : (s:ℝ) ≤ 1}
  {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ}
  {sampling : (i : ℕ) → PhysicalFeedbackParameters n i}
  {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1}

/-- Extend by the specified four weights. The same displacement appears in
the new state and in the record of the new edge. -/
theorem PricedQuarticWeights.recorded_extension
    (prices : QuarticBlockPrices B
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r))) (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ)
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    {cap : ℕ → ℝ} {r : ℕ} {p : State} {W : Fin 4 → QuarticWeight n M}
    (standard : PhysicalIterationStandard A c s hs B.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ cap r) (low : ‖p.low A c s‖ < ρ)
    (paid : PricedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) r (sampling r).β p (K r) (fee r) W) :
    let β := fun i ↦ (sampling i).β
    let σ := (s:ℝ)*μ
    ∃ q, PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ r p q ∧
      ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β r p q ∧
      p.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) := by
  intro β σ
  have grade : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [(prices r).1,(prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have comparison : quarticBlockComparisonPrice (B.block (r+1)).grade (K r) (fee r) ≤
      (B.block r).comparisonPrice := by
    rw [(prices (r+1)).1]
    exact (prices r).2.2.1.symm.le
  obtain ⟨q,raw,move⟩ := exists_step_of_priced_quartic_weights A c s hs B.block g Fstar σ
    smooth (mul_pos s.property hμ).ne' β cap ρ K fee r p (sampling r).beta_pos.le
    (sampling r).fine_width grade (prices r).2.2.2.symm.le comparison standard entry low paid
  exact ⟨q,raw,⟨W,paid,move⟩,move⟩

/-- With the elected block prices, failure of reachable prices is exactly
the existence of an eligible reached state with no recorded raw successor. -/
theorem not_reachable_prices_iff_recorded_blockage
    (prices : QuarticBlockPrices B
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r))) (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ)
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (cap : ℕ → ℝ) (start : State) :
    let β := fun i ↦ (sampling i).β
    let σ := (s:ℝ)*μ
    let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
    (¬ ReachablePricedQuarticWeights A c s hs B.block g Fstar σ K fee β cap ρ start) ↔
      ∃ r p, sys.Reached record start r p ∧ sys.standard r p ∧ p.amplitude ≤ cap r ∧
        ‖p.low A c s‖ < ρ ∧ ¬ ∃ q, sys.raw r p q ∧ record r p q := by
  classical
  intro β σ sys record
  constructor
  · intro failure
    by_contra none
    apply failure
    refine fun r p reached std entry low ↦ ?_
    by_contra missing
    apply none
    refine ⟨r,p,reached,std,entry,low,?_⟩
    rintro ⟨q,_,W,paid,_⟩
    exact missing ⟨W,paid⟩
  · rintro ⟨r,p,reached,std,entry,low,blocked⟩ available
    obtain ⟨W,paid⟩ := available r p reached std entry low
    obtain ⟨q,raw,executed,_⟩ := PricedQuarticWeights.recorded_extension
      (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (cap:=cap) (ρ:=ρ)
      prices smooth hμ sampling std entry low paid
    exact blocked ⟨q,raw,executed⟩

/-- Every earlier eligible state admits a real continuation. Its payment
can be read on the same material windows fixed before the failed state
was selected. The continuation returns to the very same block. -/
def EarlierRecordedExtensions
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (g : Reference.Draft.Metric n M) (Fstar : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (c : idx → CriticalEmbedding.E n) (s : Scale) (hs : (s:ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic : ℕ → ℝ)
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1)
    (fixed : FeedbackMaterialWindows A κ) (r : ℕ) (p : State) : Prop :=
  let β := fun i ↦ (sampling i).β
  let σ := (s:ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  let start : State := PhysicalIterationState.first h hp hsmall
  ∀ i (q : State), (i < r ∨ i = r ∧ p.amplitude < q.amplitude) →
    sys.Reached record start i q → sys.standard i q → q.amplitude ≤ cap i → ‖q.low A c s‖ < ρ →
    ∃ next, sys.raw i q next ∧ record i q next ∧ sys.Reached record start i next ∧
      ∃ parts : FeedbackComponentWeights
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ i (sampling i) q fixed)
        (B.block (i+1)).grade (K i) (fee i),
        q.move next = (QuarticPacketFamily.ofWeights parts.weights).displacement (Real.sqrt q.amplitude)

/-- Buy an earlier extension from one set of components and read those
very weights on the caller's windows. No determinism of the edge is used. -/
theorem EarlierFeedbackComponents.recorded
    {smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar}
    {hμ : 0 < μ} {hμ₁ : μ ≤ 1}
    (prices : QuarticBlockPrices B
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r))) (fixed : FeedbackMaterialWindows A κ) {r : ℕ} {p : State}
    (earlier : EarlierFeedbackComponents (κ:=κ) A B depth g Fstar smooth μ hμ hμ₁ c s hs
      K fee analytic sampling ρ hρ h hp hsmall r p) :
    EarlierRecordedExtensions A B g Fstar smooth μ hμ hμ₁ c s hs K fee analytic sampling
      ρ hρ h hp hsmall fixed r p := by
  unfold EarlierRecordedExtensions
  intro β σ cap sys record start i q before reached std entry low
  obtain ⟨windows,⟨actual⟩⟩ := earlier i q before reached std entry low
  have paid := reached_priced_quartic_weights_of_components
    A B c s hs g Fstar smooth μ hμ hμ₁ i (sampling i) q (K i) (fee i) windows actual
  obtain ⟨next,raw,executed,move⟩ := PricedQuarticWeights.recorded_extension
    (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (cap:=cap) (ρ:=ρ)
    prices smooth hμ sampling std entry low paid
  obtain ⟨parts,same⟩ := PricedQuarticWeights.feedback_components
    (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (p:=q) smooth hμ hμ₁ (sampling i) fixed paid
  exact ⟨next,raw,executed,LocalCorrectionSystem.Reached.step reached raw executed,
    parts,by rw [same]; exact move⟩


/-- Restrict attention to inputs strictly before the terminal state
while retaining each original edge, including exits to the next block. -/
theorem LocalCorrectionSystem.Reached.read_earlier_edges
    {S Z : Type*} [PseudoMetricSpace Z] {localSys : LocalCorrectionSystem S Z}
    {record checked : ℕ → S → S → Prop} {start : S} {last : ℕ} {terminal : S}
    (decreases : ∀ i q t, localSys.raw i q t → localSys.amplitude t < localSys.amplitude q)
    (read : ∀ i q t, (i < last ∨ i = last ∧ localSys.amplitude terminal < localSys.amplitude q) →
      localSys.Reached record start i q → localSys.raw i q t → record i q t → checked i q t)
    {r : ℕ} {p : S} (path : localSys.Reached record start r p)
    (blocks : r ≤ last) (scale : localSys.amplitude terminal ≤ localSys.amplitude p) :
    localSys.Reached checked start r p := by
  induction path with
  | initial => exact .initial
  | step prev raw executed ih =>
    have less := scale.trans_lt (decreases _ _ _ raw)
    refine .step (ih blocks less.le) raw (read _ _ _ ?_ prev raw executed)
    rcases lt_or_eq_of_le blocks with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,less⟩
  | exit prev raw executed residual placement ih =>
    have less := scale.trans_lt (decreases _ _ _ raw)
    have prior := Nat.lt_of_succ_le blocks
    exact .exit (ih prior.le less.le) raw
      (read _ _ _ (Or.inl prior) prev raw executed) residual placement

/-- Each edge already executed before the obstruction can be checked on
the windows fixed at installation. Every witness of its original record
has matching components with exactly those weights. -/
def CheckedComponentEdge
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A) (depth : ℕ → ℕ)
    (g : Reference.Draft.Metric n M) (Fstar : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (c : idx → CriticalEmbedding.E n) (s : Scale) (hs : (s:ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (ρ L α rowPrice : ℝ) (fixed : FeedbackMaterialWindows A κ)
    (r : ℕ) (p : State) (i : ℕ) (q t : State) : Prop :=
  let β := fun j ↦ (sampling j).β
  let σ := (s:ℝ)*μ
  (i < r ∨ i = r ∧ p.amplitude < q.amplitude) ∧
  ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β i q t ∧
  PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ i (allQuarticOrders B depth i) q ∧
  QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ i q ∧
  IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) i q ∧
  FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar i q ∧
  ∀ W, PricedQuarticWeights A c s hs B.block g Fstar σ i (β i) q (K i) (fee i) W →
    q.move t = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt q.amplitude) →
    ∃ parts : FeedbackComponentWeights
      (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ i (sampling i) q fixed)
      (B.block (i+1)).grade (K i) (fee i),
      parts.weights = W ∧
      q.move t = (QuarticPacketFamily.ofWeights parts.weights).displacement (Real.sqrt q.amplitude)

/-- Re-read a reached chain using the original tables and the incoming
amplitude at each step. Its original record is retained in the check. -/
theorem checked_component_path
    {smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar}
    {hμ : 0 < μ} {hμ₁ : μ ≤ 1}
    {L α rowPrice : ℝ} (fixed : FeedbackMaterialWindows A κ)
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (measured : InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice))
    (reader : EndpointCorrectionOrderReader A B (allQuarticOrders B depth) c s hs g Fstar μ L α h analytic ρ hρ)
    (hessian : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0))
    {r : ℕ} {p : State} :
    let β := fun i ↦ (sampling i).β
    let σ := (s:ℝ)*μ
    let cap := finiteExitCap A B analytic ρ hρ
    let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
    let start : State := PhysicalIterationState.first h hp hsmall
    sys.Reached record start r p →
    sys.Reached (CheckedComponentEdge A B depth g Fstar smooth μ hμ hμ₁ c s hs
      K fee sampling ρ L α rowPrice fixed r p) start r p := by
  intro β σ cap sys record start path
  refine LocalCorrectionSystem.Reached.read_earlier_edges (localSys:=sys) (start:=start)
    (last:=r) (terminal:=p) (record:=record) ?_ ?_ path le_rfl le_rfl
  · intro i q t edge
    have raw : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ i q t := edge
    change t.amplitude < q.amplitude
    rw [raw.amplitude]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt q.positive q.small (by norm_num : (1:ℝ) < 65/32)
  · intro i q t prior past edge executed
    have raw : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ i q t := edge
    have initial : q.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=A) (B:=B)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ)
      (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=analytic) (β:=β)
      (record:=record) (r:=i) (p:=q) past
    have source := reader i q raw.input initial raw.entry raw.low.le
    refine ⟨prior,executed,source,
      quarticFeedbackPassRows_of_source (B:=B) (depth:=depth) hs source,
      table.at_amplitude (r:=i) (p:=q) measured initial raw.entry,
      firstBlockFeedbackHessianAt_of_table (B:=B) (orders:=allQuarticOrders B depth) hessian i q initial,?_⟩
    intro W paid move
    obtain ⟨parts,same⟩ := PricedQuarticWeights.feedback_components
      (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (p:=q) smooth hμ hμ₁ (sampling i) fixed paid
    exact ⟨parts,same,by rw [same]; exact move⟩

/-- Select the earliest genuinely obstructed incoming correction. The
four tests are paid on its original metric, exact installed reference,
and actual incoming scale. The absence of a record follows already
from the prices and does not require comparing two outgoing maps. -/
theorem first_recorded_blockage
    {smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar}
    {hμ : 0 < μ} {hμ₁ : μ ≤ 1}
    {L α rowPrice : ℝ} (prices : QuarticBlockPrices B
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r))) (fixed : FeedbackMaterialWindows A κ)
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (measured : InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice))
    (reader : EndpointCorrectionOrderReader A B (allQuarticOrders B depth) c s hs g Fstar μ L α h analytic ρ hρ)
    (hessian : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0))
    (failure : ¬ ReachedFeedbackComponents (κ:=κ) A B depth g Fstar smooth μ hμ hμ₁ c s hs
      K fee analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    let β := fun i ↦ (sampling i).β
    let σ := (s:ℝ)*μ
    let cap := finiteExitCap A B analytic ρ hρ
    let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
    ∃ r p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p ∧
      sys.standard r p ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧ ‖p.low A c s‖ < ρ ∧
      PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (allQuarticOrders B depth r) p ∧
      QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r p ∧
      IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p ∧
      FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p ∧
      (¬ ∃ windows : FeedbackMaterialWindows A κ,
        Nonempty (FeedbackComponentWeights
          (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
          (B.block (r+1)).grade (K r) (fee r))) ∧
      (¬ ∃ W, PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) W) ∧
      (∀ q, ¬ record r p q) ∧
      sys.Reached (CheckedComponentEdge A B depth g Fstar smooth μ hμ hμ₁ c s hs
        K fee sampling ρ L α rowPrice fixed r p) (PhysicalIterationState.first h hp hsmall) r p ∧
      EarlierRecordedExtensions A B g Fstar smooth μ hμ hμ₁ c s hs K fee analytic sampling
        ρ hρ h hp hsmall fixed r p := by
  intro β σ cap sys record
  obtain ⟨r,p,reached,std,initial,entry,low,missing,earlier⟩ :=
    first_missing_feedback_components (κ:=κ) (sampling:=sampling) failure
  have source := reader r p std initial entry low.le
  have noPrice : ¬ ∃ W, PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) W := by
    rintro ⟨W,paid⟩
    obtain ⟨parts,_⟩ := PricedQuarticWeights.feedback_components
      (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (p:=p) smooth hμ hμ₁ (sampling r) fixed paid
    exact missing ⟨fixed,⟨parts⟩⟩
  have noRecord : ∀ q, ¬ record r p q := by
    rintro q ⟨W,paid,_⟩
    exact noPrice ⟨W,paid⟩
  exact ⟨r,p,reached,std,initial,entry,low,source,
    quarticFeedbackPassRows_of_source (B:=B) (depth:=depth) hs source,
    table.at_amplitude (r:=r) (p:=p) measured initial entry,
    firstBlockFeedbackHessianAt_of_table (B:=B) (orders:=allQuarticOrders B depth) hessian r p initial,
    missing,noPrice,noRecord,
    checked_component_path (smooth:=smooth) (hμ:=hμ) (hμ₁:=hμ₁) (sampling:=sampling) (hp:=hp)
      (hsmall:=hsmall) (K:=K) (fee:=fee) (depth:=depth) (r:=r) (p:=p) fixed table measured reader hessian reached,
    EarlierFeedbackComponents.recorded prices fixed earlier⟩

#print axioms PricedQuarticWeights.recorded_extension
#print axioms not_reachable_prices_iff_recorded_blockage
#print axioms EarlierRecordedExtensions
#print axioms EarlierFeedbackComponents.recorded
#print axioms LocalCorrectionSystem.Reached.read_earlier_edges
#print axioms CheckedComponentEdge
#print axioms checked_component_path
#print axioms first_recorded_blockage

end CriticalEmbedding.Endpoint
end
