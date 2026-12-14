import CriticalEmbedding.Feedback.ProtectedFirstRows
import CriticalEmbedding.Feedback.FirstDemandExecution
import CriticalEmbedding.Feedback.RecordedPacketContinuation

/-!
# Executed first packet with protected early analytic budgets

The same raw edge, paid weights, accepted exit and reference charges
are retained together. This producer does not require a second choice
of block family, of installed amplitude, or of the terminal map.
-/

noncomputable section
open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] {idx : Type v} [Fintype idx]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Pos" => {a : ℝ // 0 < a}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) firstPacketFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The two high orders are paid before installing the reference.
Both kinds of receipts identify the same family on the first edge.
The measured exit gives an actual recorded state at stage one. -/
theorem exists_protected_first_packet
    (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas idx n M)
    (unit : ∀ i y, |A.cutoff i y| ≤ 1) :
    ∃ L₀ α reserve : ℝ, 0 < L₀ ∧ 0 < α ∧ 0 < reserve ∧ reserve ≤ 1 ∧
    ∀ (B : PhysicalTransferBlocks A) (comparison velocity : ℕ → ℝ≥0),
      QuarticBlockPrices B comparison velocity →
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
    ∀ (orders : ℕ → ℕ), (∀ r, (B.block (r+1)).grade ≤ orders r) →
      (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) →
      ∃ limit : ℝ, 0 < limit ∧ limit ≤ 1 ∧
      ∀ (initial β : ℕ → ℝ), ∀ (valid : ∀ r, 0 < initial r), (∀ r, initial r ≤ limit) →
      (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
      ∀ (G : ℕ), (∀ r, r ≤ 1 → orders r ≤ G) → ∀ (ε : Pos) (K L : ℕ → Fin 4 → ℝ≥0),
        (ε:ℝ) ≤ (L 0 1:ℝ) → 4*(ε:ℝ) ≤ ((B.block 0).comparisonPrice:ℝ) →
      let front := firstAdvanceBudget A B initial ρ hρ
      let validFront := firstAdvanceBudget_positive A B initial valid ρ hρ
      let amp := installedQuarticAmplitude A B front ρ hρ
      let spec := installedQuarticAmplitude_spec A B front validFront ρ hρ
      let start := PhysicalIterationState.first (n:=n) (M:=M) amp spec.1 spec.2.1
      ∀ (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
      let σ := (s:ℝ)*μ
      CurrentPhysicalEllipticity g Fstar →
      NativeReferenceSecondThird A c s (1/2) Fstar →
      PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start →
      (∀ i j, 2 ≤ j → j ≤ G → ∀ y ∈ A.observationSet c s i,
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) y‖ ≤ 1/2) →
      (∀ i, ∀ z ∈ A.observationSet c s i, ∀ k ≤ (B.block 1).grade, ‖iteratedFDeriv ℝ k
        (chartTensorField (A.nativeCharts c s i) (originalTransferDemand g Fstar σ amp).val) z‖ ≤
        min (firstDemandPrice A (B.block 1).grade ε ⟨amp,spec.1⟩:ℝ) (amp^(33/32:ℝ))) →
      ∀ windows : FeedbackMaterialWindows A (ℕ ⊕ ℕ),
      ∃ base : ℕ → ℝ, (∀ r, 0 < base r ∧ base r ≤ initial r) ∧
        (∀ r, r ≤ 1 → base r = initial r) ∧
        let budget := firstAdvanceBudget A B base ρ hρ
        let cap := finiteExitCap A B budget ρ hρ
        let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
        let packet := ExecutedPacketFamily A c s hs B.block g Fstar σ β
        (∀ r, 0 < budget r ∧ budget r ≤ front r) ∧ budget 0 = front 0 ∧ budget 1 = front 1 ∧
        installedQuarticAmplitude A B budget ρ hρ = amp ∧
        EndpointReferenceTable A B c s Fstar budget ρ hρ ∧
        (∀ r (p : State), sys.standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ ≤ ρ →
          ∀ N, (B.block (r+1)).grade ≤ N → N ≤ orders r →
            PhysicalCorrectionOrderAt A c s B.block g Fstar μ L₀ α ρ r N p) ∧
      ∃ (first : State) (W : Fin 4 → QuarticWeight n M),
        sys.raw 0 start first ∧ first.position = 0 ∧ first.amplitude = amp^(65/32:ℝ) ∧
        PricedQuarticWeights A c s hs B.block g Fstar σ 0 (β 0) start (K 0) (L 0) W ∧
        PricedPacketFamily A c s hs B.block g Fstar σ 0 (β 0) start (QuarticPacketFamily.ofWeights W) ∧
        start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt start.amplitude) ∧
        passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
        sys.standard 1 first ∧
        let trace := fun r p q => packet r p q ∧ (r = 0 → p = start ∧ q = first)
        sys.Reached trace start 1 first ∧
        sys.Reached (ExecutedQuarticWeights A c s hs B.block g Fstar σ K L β) start 1 first := by
  obtain ⟨L₀,α,radius,hL,hα,hr,one,book⟩ := exists_protected_advance_tables A unit g
  refine ⟨L₀,α,radius,hL,hα,hr,one,?_⟩
  intro B comparison velocity rates ρ hρ safe orders enough source
  have increase (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [(rates r).1,(rates (r+1)).1]
    exact physicalOutputGrade_mono r
  obtain ⟨limit,paidLimit,unitLimit,serve⟩ :=
    book ρ hρ safe B orders increase enough source
  refine ⟨limit,paidLimit,unitLimit,?_⟩
  intro initial β valid within beta fine G covers ε K L second paid front validFront amp spec start
    c s hs μ hμ hμ₁ Fstar smooth σ reference low std rows raw windows
  obtain ⟨base,bounds,early,bought,zeroBudget,firstBudget,same,_,table,classAt⟩ :=
    serve initial valid within Fstar c s hs μ hμ hμ₁ smooth reference low
      (fun r hr i j hj hi => rows i j hj (hi.trans (covers r hr)))
  refine ⟨base,bounds,early,?_⟩
  intro budget cap sys packet
  refine ⟨bought,zeroBudget,firstBudget,same,table,classAt,?_⟩
  have basePos := fun r => (bounds r).1
  obtain ⟨first,edge,⟨W,separate,whole,move⟩,zero,ratio,passed,next,_,record⟩ :=
    first_execution_of_installed_demand (hs:=hs) (g:=g) (hg:=hρ)
      unit rates smooth hμ hμ₁ ⟨amp,spec.1⟩ spec.2.1 basePos same.symm β (beta 0) (fine 0)
      windows (B.block 1).grade le_rfl ε raw K L second paid std
  refine ⟨first,W,edge,zero,ratio,separate,whole,move,passed,next,?_⟩
  intro trace
  have executed : packet 0 start first := ⟨_,whole,move⟩
  have actual : trace 0 start first := ⟨executed,fun _ => ⟨rfl,rfl⟩⟩
  exact ⟨LocalCorrectionSystem.Reached.exit .initial edge actual passed.1 passed.2.1,record⟩

end CriticalEmbedding.Endpoint
end
