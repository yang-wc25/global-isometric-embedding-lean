import CriticalEmbedding.Feedback.MeasuredInitialExecution
import CriticalEmbedding.Endpoint.NativeFirstPassRun

/-!
# A least positive failed packet on the original installed series

The price for the attained metric and the first activation costs are
fixed before installation. The same true tensor is read at two accuracies.
Executing the resulting family supplies the first edge and both of its
tests. A failure of the original metric can then occur only at a positive
recorded block on the clipped grid. Every earlier eligible positive
source has a packet solve. No decomposition of a later packet into the
four initially chosen component prices is used.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance observedInputFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance observedInputFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

@[reducible] private local instance (priority := 2500) measuredPositiveRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

private theorem least_packet_obstruction {S : Type*} (eligible solve : ℕ → S → Prop)
    (blocked : ¬ ∀ r, 0 < r → ∀ p, eligible r p → solve r p) :
    ∃ r p, 0 < r ∧ eligible r p ∧ ¬ solve r p ∧
      ∀ i, 0 < i → i < r → ∀ x, eligible i x → solve i x := by
  classical
  have witnesses : ∃ r, 0 < r ∧ ∃ p, eligible r p ∧ ¬ solve r p := by
    by_contra none
    apply blocked
    intro r positive p real
    by_contra missing
    exact none ⟨r,positive,p,real,missing⟩
  obtain ⟨pos,p,real,missing⟩ := Nat.find_spec witnesses
  refine ⟨Nat.find witnesses,p,pos,real,missing,?_⟩
  intro i hi prior x admissible
  by_contra bad
  exact Nat.find_min witnesses prior ⟨hi,x,admissible,bad⟩

/-- The same physical demand is tested in ordinary derivatives at the
second grade and at the finer accuracy in order zero alone. -/
theorem measured_original_packet_failure (g auxiliary : Reference.Draft.Metric n M)
    (ag : BufferedScalarAtlas idx n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
    ∀ {a : ℕ} (project : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E a)
      {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖*price)*reserve < cb ∧
      2*((‖project‖*price)*reserve) < db ∧
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag),
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      request 0 ≤ measuredExitCap ag blocks 0 →
      (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
    ∀ (G : ℕ), (blocks.block 1).grade ≤ G →
    ∀ (ε : Pos), (ε:ℝ) ≤ (fee 0 1:ℝ) →
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM IY ∞ Fstar →
    ∀ (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1),
      (∀ r i z, z ∈ ag.observationSet c s i → ExitObservation
        (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (ag.nativeCharts c s i) z) →
    ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
    let σ := (s:ℝ)*μ
    (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ h) →
    (∀ i, ∀ z ∈ ag.observationSet c s i,
      ‖chartHistoryTensor g σ Fstar (ag.nativeCharts c s i) z‖ ≤
        (firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)*h) →
    ∀ (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)) (tail : ℕ → ℝ),
      (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    let cap := finiteExitCap ag blocks clipped guard hg
    let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
    let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (project ∘ Fstar)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    (¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      sys.raw 0 start first ∧
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
      sys.Reached weights start 1 first ∧
      let trace := prescribedFirstEdge packet start first
      let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦ sys.Reached trace start r p ∧ sys.standard r p ∧
        p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low ag c s‖ < guard
      ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
        (finiteExitSystem ag c s hs blocks.block g Fstar σ β
          (finiteExitCap ag blocks tail guard hg) guard).Reached packet start r p ∧
        p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
        ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x) := by
  classical
  obtain ⟨price,live,buy⟩ := exists_native_first_pass_run g auxiliary ag cut
  refine ⟨price,live,?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve,gain,chord,gap,use⟩ := buy project hcb hdb
  refine ⟨reserve,gain,chord,gap,?_⟩
  intro K fee blocks prices guard hg inside request common β req pos early nonneg fine G high
    ε slot paid h spec start Fstar smooth c s hs observe μ hμ hμ₁ σ rows zeroth windows tail
    bounds firstSlot secondSlot clipped cap sys packet weights
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height hard
  let input := fun r ↦ min (request r) (common r)
  have valid (r : ℕ) : 0 < input r := lt_min (req r) (pos r)
  have limited : input 0 ≤ measuredExitCap ag blocks 0 := (min_le_left _ _).trans early
  have zero (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i) :
      ‖chartTensorField (ag.nativeCharts c s i)
        (originalTransferDemand g Fstar σ h).val z‖ ≤
        (firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ) := by
    exact (measured_initial_demand_iff (ag:=ag) (s:=s) (c:=c) (g:=g)
      smooth σ ⟨h,spec.1⟩ (firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)
      i z hz hs).mpr (zeroth i z hz)
  obtain ⟨first,W,step,separate,joined,move,passed,_,_⟩ :=
    first_execution_of_installed_rows (blocks:=blocks) (budget:=input) (hg:=hg)
      (g:=g) (hs:=hs) cut K fee prices smooth hμ hμ₁ ⟨h,spec.1⟩ spec.2.1 valid
      limited le_rfl β (nonneg 0) (fine 0) (observe 0) windows high rows ε slot zero
  obtain ⟨admissible,_,_,_,_,_,advance⟩ :=
    nativeFirstGridBudget_clip ag blocks request common req pos guard hg tail bounds firstSlot secondSlot
  obtain ⟨actual,below⟩ := first_physical_step_on_native_grid (A:=ag) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=Fstar) (μ:=σ) (β:=β)
    (previous:=finiteExitCap ag blocks paid guard hg)
    request common req pos guard hg tail bounds firstSlot secondSlot step rfl
  have saved : packet 0 start first := ⟨_,joined,move⟩
  have edge : weights 0 start first := ⟨_,separate,move⟩
  have priced : passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first :=
    ⟨passed.1,passed.2.1,below⟩
  refine ⟨first,W,actual,separate,joined,move,priced,
    LocalCorrectionSystem.Reached.exit .initial actual edge priced.1 priced.2.1,?_⟩
  intro trace eligible
  let solve := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p
  have blocked : ¬ ∀ r, 0 < r → ∀ p, eligible r p → solve r p := by
    intro supply
    obtain ⟨H,_,_,_,metric⟩ :=
      use blocks (fun r ↦ (prices r).1) (fun r ↦ (prices r).2.1) guard hg inside
        clipped β (fun r ↦ (admissible r).1) nonneg fine Fstar smooth c s hs observe μ hμ hμ₁
        h spec.1 spec.2.1 first actual priced.1 priced.2.1 advance
        (fun r hi p path standard short small low ↦
          supply r hi p ⟨path,standard,short,small,low⟩) height
    exact hard ⟨_,metric⟩
  obtain ⟨r,p,strict,real,missing,earlier⟩ := least_packet_obstruction eligible solve blocked
  have reached := LocalCorrectionSystem.Reached.original_records real.1 saved
  have tighter (i : ℕ) : clipped i ≤ tail i := (min_le_left _ _).trans (min_le_left _ _)
  have transferred := LocalCorrectionSystem.Reached.lift_physical_cap
    (A:=ag) (c:=c) (s:=s) (hs:=hs) (b:=blocks.block) (g:=g) (Fstar:=Fstar) (σ:=σ)
    (ρ:=guard) (β:=β) (cap:=cap) (upper:=finiteExitCap ag blocks tail guard hg)
    (record:=packet) (start:=start) (p:=p) (r:=r) reached
    (finiteExitCap_mono ag blocks clipped tail guard hg tighter)
  have amount : p.amplitude ≤ clipped r := real.2.2.2.1.trans
    ((finiteExitCap_le_uniform ag blocks clipped guard hg r).trans (min_le_left _ _))
  exact ⟨r,p,strict,real,reached,transferred,amount.trans (admissible r).2.1,
    amount.trans (admissible r).2.2.1,amount.trans (admissible r).2.2.2,missing,earlier⟩

#print axioms measured_original_packet_failure

end CriticalEmbedding.Endpoint
end
