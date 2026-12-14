import CriticalEmbedding.Coefficients.NativeInstalledBlockRun

/-!
# Material readings on the actual tightened tails

A material supplier needs the corrected reference at every admissible
state, including states outside the reached set of a recorded run.
The first jet, Hessian and order estimates below are uniform over these
states and over every further tail containing the measured amplitude.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {«ι» : Type*} [Fintype «ι»]

/-- Return the readings on every state of an admissible smaller tail.
The same budget is chosen before the caller supplies the material grid.
For the zeroth slot it suffices to cover the installed amplitude. -/
theorem OriginalFeedbackRefinement.installed_material_tables
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {g : Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)}
    {c : «ι» → CriticalEmbedding.E n} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {h₇ : 7 ≤ n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {cb db μ L α guard : ℝ} {hg : 0 < guard} {initial : ℕ → ℝ} {G : ℕ}
    (refinement : OriginalFeedbackRefinement A B g F c s hs μ L α guard hg initial G)
    (positive : ∀ k, 0 < initial k)
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial)
      (hα:=positive) (guard:=guard) (hg:=hg) height cb db F s μ)
    (extra : allQuarticOrders B (nativeGridFeedbackDepth n) 0+1 ≤ G)
    (rows : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M))
        (c i) s) y‖ ≤ 1/2) :
    let h := installedQuarticAmplitude A B initial guard hg
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    let price := nativeInstalledReferencePrice g A
    ∃ budget : ℕ → ℝ, (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude A B budget guard hg = h ∧
      ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → h ≤ tail 0 →
        installedQuarticAmplitude A B tail guard hg = h ∧ h ≤ finiteExitCap A B tail guard hg 0 ∧
        EndpointReferenceTable A B c s F tail guard hg ∧
        ∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
          PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ) r p →
          p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B tail guard hg r →
          ‖p.low A c s‖ < guard →
          PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r (orders r) p ∧
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
          FirstBlockFeedbackHessianAt A B orders c s F r p := by
  intro h orders price
  have spec := installedQuarticAmplitude_spec A B initial positive guard hg
  have full : quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0) ≤ G :=
    (Nat.le_succ _).trans extra
  have cover : max 1 (B.block 1).grade ≤ G := by
    unfold quarticFeedbackOrder at full
    omega
  obtain ⟨_,_,_,elliptic,_⟩ := installed.2.2.2.2 c
  have measured := (nativeInstalledReferencePrice_spec g A).2 F installed.1 elliptic.relative
    B.block c s G cover rows h spec.1.le spec.2.1.le
  have hessian : FeedbackReferenceTables A c s F h (B.block 0).ε (orders 0) :=
    native_feedback_hessian_of_position A c s F installed.1 spec.2.1.le (B.block 0).ε_pos.le extra rows
  obtain ⟨budget,under,atZero,same,reference,read⟩ := refinement.at_quartic_order full
  refine ⟨budget,under,atZero,same,?_⟩
  intro tail smaller first
  have amount : installedQuarticAmplitude A B tail guard hg = h :=
    (installedQuarticAmplitude_tighter_iff A B tail initial guard hg
      ((smaller 0).2.trans (under 0).2)).mpr first
  have start := installedQuarticAmplitude_spec A B tail (fun r ↦ (smaller r).1) guard hg
  have mono := finiteExitCap_mono A B tail budget guard hg (fun r ↦ (smaller r).2)
  have refTail : EndpointReferenceTable A B c s F tail guard hg := by
    intro r t u hp limit
    exact reference r t u hp (limit.trans (mono (r+1)))
  refine ⟨amount,amount.ge.trans start.2.2,refTail,?_⟩
  intro r p standard within bound low
  exact ⟨read r p standard within (bound.trans (mono r)) low.le,
    refTail.at_amplitude (r:=r) (p:=p) measured within bound,
    firstBlockFeedbackHessianAt_of_table hessian r p within⟩

#print axioms OriginalFeedbackRefinement.installed_material_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
