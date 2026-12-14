import CriticalEmbedding.Endpoint.NativeFirstPassRun

/-!
# Original-metric failure after a fixed first physical packet

The first state and its actual packet record precede the final budget.
Every later use retains this prescribed edge. An arbitrary positive
budget is admissible when that same edge satisfies its entry and exit
tests. The final cap need not be a newly elected clipped table.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

@[reducible] private local instance (priority := 2500) prescribedFirstRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

private theorem least_prescribed_packet_obstruction {S : Type*}
    (eligible solve : ℕ → S → Prop)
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

/-- Prices precede the installation. The actual first packet then
precedes every final budget. Its two exit tests and physical amplitude
law supply the first positive entry without electing another edge. -/
theorem exists_prescribed_first_packet_failure
    (g auxiliary : Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas idx n M) (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
    ∀ {a : ℕ} (project : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E a)
      {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖*price)*reserve < cb ∧
      2*((‖project‖*price)*reserve) < db ∧
    ∀ (blocks : PhysicalTransferBlocks atlas),
      (∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r)) →
      (∀ r, (blocks.block r).ε = blockExponent r/2048) →
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (β : ℕ → ℝ), (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM IY ∞ Fstar →
    ∀ (c : idx → CriticalEmbedding.E n) (s : {x : ℝ // 0 < x}) (hs : (s:ℝ) ≤ 1),
      (∀ r i z, z ∈ atlas.observationSet c s i → ExitObservation
        (TransferAtlas.ofBufferedScalarAtlas atlas c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (atlas.nativeCharts c s i) z) →
    ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
    ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1)
      (first : PhysicalIterationState (n:=n) (M:=M)),
    let σ := (s:ℝ)*μ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h hp hsmall
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
    packet 0 start first →
    ∀ (budget : ℕ → ℝ), (∀ r, 0 < budget r) →
    let cap := finiteExitCap atlas blocks budget guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
    sys.raw 0 start first →
    passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first →
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (project ∘ Fstar)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    (¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
    let trace := prescribedFirstEdge packet start first
    let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦
      sys.Reached trace start r p ∧ sys.standard r p ∧
      p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
    ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
      ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
      (∀ i, 0 < i → i < r → ∀ x, eligible i x →
        PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) := by
  classical
  obtain ⟨price,positive,buy⟩ := exists_native_first_pass_run g auxiliary atlas cut
  refine ⟨price,positive,?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve,live,chord,gap,use⟩ := buy project hcb hdb
  refine ⟨reserve,live,chord,gap,?_⟩
  intro blocks grades exps guard hg inside β nonneg fine Fstar smooth c s hs observe μ hμ unit
    h hp hsmall first σ start packet saved budget valid cap sys raw passed
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height hard trace eligible
  have edge : PhysicalFiniteStep atlas c s hs blocks.block g Fstar σ β cap guard 0 start first := raw
  have nextCap : h^(65/32:ℝ) ≤ cap 1 := by
    have entry := passed.2.2
    change first.amplitude ≤ cap 1 at entry
    rw [edge.amplitude] at entry
    exact entry
  let solve := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦
    PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p
  have blocked : ¬ ∀ r, 0 < r → ∀ p, eligible r p → solve r p := by
    intro supply
    obtain ⟨H,_,_,_,metric⟩ :=
      use blocks grades exps guard hg inside budget β valid nonneg fine
        Fstar smooth c s hs observe μ hμ unit h hp hsmall first raw
        passed.1 passed.2.1 nextCap
        (fun r hi p path standard short small low ↦
          supply r hi p ⟨path,standard,short,small,low⟩) height
    exact hard ⟨_,metric⟩
  obtain ⟨r,p,strict,real,missing,earlier⟩ :=
    least_prescribed_packet_obstruction eligible solve blocked
  exact ⟨r,p,strict,real,real.1.original_records saved,missing,earlier⟩

#print axioms exists_prescribed_first_packet_failure

end CriticalEmbedding.Endpoint
end
