import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Execute the packet solves on the installed path

The raw packet problem prices the whole family on each chart, using
the aggregate comparison and movement budgets. Keep each chosen
family together with its displacement and require a new solve only at
states reached from the installed first state by these recorded moves.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {idx : Type v} [Fintype idx]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

variable (A : BufferedScalarAtlas idx n M) (c : idx → CriticalEmbedding.E n) (s : {r : ℝ // 0 < r})
  (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
  (Fstar : M → CriticalEmbedding.E (criticalDim n)) (σ : ℝ)
local notation "G" => TransferAtlas.ofBufferedScalarAtlas A c s hs

/-- The chartwise receipts of one specific global packet family. -/
def PricedPacketFamily (r : ℕ) (β : ℝ) (p : State) (Q : QuarticPacketFamily n M) : Prop :=
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    (G).part (G).chart (G).cutoff p.position d
  ∀ a, ∀ z ∈ A.observationSet c s a,
    Nonempty (QuarticPacketPrices Q pair.2 (installedPosition Fstar pair.1 σ) ((G).chart a) z
      (b r) (b (r+1)).grade (Real.sqrt p.amplitude) σ p.amplitude v)

/-- A recorded operation remembers the family actually used in the move. -/
def ExecutedPacketFamily (β : ℕ → ℝ) (r : ℕ) (p q : State) : Prop :=
  ∃ Q : QuarticPacketFamily n M, PricedPacketFamily A c s hs b g Fstar σ r (β r) p Q ∧
    p.move q = Q.displacement (Real.sqrt p.amplitude)

/-- The prescribed family produces a step with exactly its displacement. -/
theorem exists_step_of_priced_packet
    (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0) (β cap : ℕ → ℝ) (ρ : ℝ)
    (r : ℕ) (p : State)
    (hβ₀ : 0 ≤ β r) (hβ : 2 * β r ≤ blockExponent r / 4096)
    (hm : (b r).grade ≤ (b (r + 1)).grade)
    (std : PhysicalIterationStandard A c s hs b g Fstar σ r p) (small : p.amplitude ≤ cap r)
    (low : ‖p.low A c s‖ < ρ)
    {Q : QuarticPacketFamily n M}
    (raw : PricedPacketFamily A c s hs b g Fstar σ r (β r) p Q) :
    ∃ q, PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ r p q ∧
      p.move q = Q.displacement (Real.sqrt p.amplitude) := by
  let t := Real.sqrt p.amplitude
  let v := p.amplitude ^ (blockExponent r + 2 * β r)
  let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    (G).part (G).chart (G).cutoff p.position d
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
  have localStep (a : idx) (z : X) (hz : z ∈ A.observationSet c s a) :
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

/-- Only incoming states reached by previously executed families require a solve. -/
def ReachablePacketSolves (β cap : ℕ → ℝ) (ρ : ℝ) (start : State) : Prop :=
  let system := finiteExitSystem A c s hs b g Fstar σ β cap ρ
  let record := ExecutedPacketFamily A c s hs b g Fstar σ β
  ∀ r p, system.Reached record start r p → system.standard r p →
    p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalQuarticPacketSolve A c s hs b g Fstar σ r (β r) p

private theorem reachable_packet_steps
    (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0)
    (β cap : ℕ → ℝ) (ρ : ℝ) (start : State)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (cls : ∀ r, cap r ≤ classPropagationThreshold G (b r))
    (observe : ∀ r i z, z ∈ A.observationSet c s i →
      ExitObservation G (b r) (b (r + 1)).grade ((G).chart i) z)
    (supply : ReachablePacketSolves A c s hs b g Fstar σ β cap ρ start) :
    let system := finiteExitSystem A c s hs b g Fstar σ β cap ρ
    let record := ExecutedPacketFamily A c s hs b g Fstar σ β
    let W := system.withRecordedSteps record start
    ∀ r p, W.standard r p → 0 < W.amplitude p → W.amplitude p < 1 →
      W.amplitude p ≤ cap r → dist W.reference (W.position p) < ρ →
      ∃ q, PricedBlockStep W.raw W.standard W.amplitude W.position W.cost r p q := by
  intro system record W r p standard _ _ entry near
  change dist 0 (p.low A c s) < ρ at near
  have low : ‖p.low A c s‖ < ρ := (dist_zero_left (p.low A c s)) ▸ near
  obtain ⟨Q, fees⟩ := supply r p standard.2 standard.1 entry low
  have hm : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  obtain ⟨q, raw, move⟩ := exists_step_of_priced_packet A c s hs b g Fstar σ hstar hσ
    β cap ρ r p (hβ₀ r) (hβ r) hm standard.1 entry low (Q:=Q) fees
  have actual : record r p q := ⟨Q, fees, move⟩
  obtain ⟨_, _, next, amp, cost⟩ :=
    raw.priced hstar hσ grades (heps r) (hβ₀ r) (hβ r) (cls r) (observe r)
  exact ⟨q, ⟨raw, actual⟩, standard,
    ⟨next, LocalCorrectionSystem.Reached.step standard.2 raw actual⟩, amp, cost⟩

/-- Continue on finite reachable paths. The low displacement estimate is
for the actual returned packet. Finite high estimates are uniform over
prolongations of the protected start by these same recorded edges. -/
theorem packetContinuation_of_reachable_solves
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (hstar : ContMDiff IM IV ∞ Fstar) (hσ : σ ≠ 0)
    (β cap : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (start : State)
    (grades : ∀ r, (b r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (cls : ∀ r, cap r ≤ classPropagationThreshold G (b r))
    (ex : ∀ r, cap r ≤ physicalExitThreshold G (b r))
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation G (b r) (b (r + 1)).grade ((G).chart i) z)
    (supply : ReachablePacketSolves A c s hs b g Fstar σ β cap ρ start) :
    let system := finiteExitSystem A c s hs b g Fstar σ β cap ρ
    let record := ExecutedPacketFamily A c s hs b g Fstar σ β
    (system.withRecordedSteps record start).Continuation cap ρ := by
  intro system record
  let W := system.withRecordedSteps record start
  have hm (r : ℕ) : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades, grades]
    exact physicalOutputGrade_mono r
  refine ⟨?_, ?_, ?_⟩
  · exact reachable_packet_steps A c s hs b g Fstar σ hstar hσ β cap ρ start
      grades heps hβ₀ hβ cls observe supply
  · intro r p entrance
    let test := passesNextGrade (system.residual r) (system.placement r) system.amplitude (cap (r + 1))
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

/-- The limit and every recorded finite displacement use the same run. -/
def RecordedPacketRun (β cap : ℕ → ℝ) (ρ μ h : ℝ) (hp : 0 < h) (hsmall : h < 1) : Prop :=
  let system := finiteExitSystem A c s hs b g Fstar ((s:ℝ)*μ) β cap ρ
  let first := PhysicalIterationState.first (n:=n) (M:=M) h hp hsmall
  let record := ExecutedPacketFamily A c s hs b g Fstar ((s:ℝ)*μ) β
  ∃ H : AttainedLocalRun system cap ρ first,
    (∀ j, record (stageIndex H.entry j) (H.state j) (H.state (j+1))) ∧
    PrescribedMetricWitness g (installedQuarticSeries Fstar H.state s μ)

variable [CompactSpace M] [T2Space M]

/-- The projected height margins are fixed before the transfer blocks.
The physical series uses the selected family of blocks and the chosen
installation, including the supplied centers and exit tests. -/
def FixedReachedPacketEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas idx n M) (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb ∧
      2 * ((‖P‖ * price) * reserve) < db ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∀ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B comparison velocity →
        (∀ (centers : idx → X) (s : {r : ℝ // 0 < r}) (small : (s:ℝ) ≤ 1) r i y,
          y ∈ A.observationSet centers s i →
            ExitObservation (TransferAtlas.ofBufferedScalarAtlas A centers s small)
              (B.block r) (B.block (r+1)).grade (A.nativeCharts centers s i) y) →
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ),
          (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
          ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar → ∀ (c : idx → X) (s : {r : ℝ // 0 < r})
            (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
            let σ := (s : ℝ) * μ
            let cap := finiteExitCap A B analytic ρ hρ
            let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
            PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start → h ≤ cap 0 →
            ReachablePacketSolves A c s hs B.block g Fstar σ β cap ρ start →
            Reference.Draft.heightMargins (P ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
            RecordedPacketRun A c s hs B.block g Fstar β cap ρ μ h hp hsmall

theorem exists_fixed_reached_packet_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas idx n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ FixedReachedPacketEndpoint g auxiliary A price := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨price, hprice, uniform⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price, hprice, ?_⟩
  intro a P cb db hcb hdb
  obtain ⟨reserve, hr, hchord, hvalue, use⟩ := uniform P hcb hdb
  refine ⟨reserve, hr, hchord, hvalue, ?_⟩
  intro comparison velocity B shape observe
  let blocks := B.block
  have grades := fun r ↦ (shape r).1
  have eps := fun r ↦ (shape r).2.1
  intro ρ hρ hreserve analytic β hα hβ₀ hβ Fstar smooth c s hs μ hμ hμ1 h hp hsmall
    σ cap start initial paid solves height
  let system := finiteExitSystem A c s hs blocks g Fstar σ β cap ρ
  let record := ExecutedPacketFamily A c s hs blocks g Fstar σ β
  let tracked := system.withRecordedSteps record start
  have capBounds := finiteExitCap_spec A B c s hs analytic hα ρ hρ
  have cont : tracked.Continuation cap ρ := packetContinuation_of_reachable_solves A c s hs
    blocks g Fstar σ hA smooth (mul_pos s.property hμ).ne' β cap ρ hρ start grades eps
    hβ₀ hβ (fun r ↦ (capBounds r).2.2.1) (fun r ↦ (capBounds r).2.2.2)
    (observe c s hs) solves
  have startClass : tracked.standard 0 start := ⟨initial, LocalCorrectionSystem.Reached.initial⟩
  have zero : tracked.position start = tracked.reference := PhysicalIterationState.first_low A c s h hp hsmall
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
  have edges (r : ℕ) (p q : State) (hop : tracked.raw r p q) :
      Nonempty (LocalPhysicalPairEdge A (blocks r) g Fstar ((s : ℝ) • p.position) ((s : ℝ) • q.position)
        ((s : ℝ) • p.move q) r c s hs μ p.amplitude (blocks r).velocityPrice (β r)) :=
    ⟨PhysicalFiniteStep.localPhysicalPairEdge hop.1 hμ.ne' grades (eps r) (hβ₀ r) (hβ r)⟩
  let α := physicalUniformThreshold A blocks analytic ρ hρ
  obtain ⟨H, metric⟩ := use B State (A.JetSpace c s 0 3 V) ρ hρ hreserve tracked α β
    (fun r ↦ (physicalUniformThreshold_spec A blocks analytic ρ hρ hα r).1) hβ₀ hβ c s hs
    μ hμ hμ1 start startClass hp hsmall paid zero cont Fstar
    (fun p ↦ (s : ℝ) • p.position) (fun _ p q ↦ (s : ℝ) • p.move q) smooth startReg edges firstHeight
  refine ⟨H.forgetStepRecords, fun j ↦ (H.edge j).2, ?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries H Fstar s μ] at metric

#print axioms exists_step_of_priced_packet
#print axioms packetContinuation_of_reachable_solves
#print axioms exists_fixed_reached_packet_endpoint

end CriticalEmbedding.Endpoint
end
