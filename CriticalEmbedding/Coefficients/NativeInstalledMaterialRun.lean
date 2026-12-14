import CriticalEmbedding.Coefficients.NativeInstalledMaterialTables
import CriticalEmbedding.Coefficients.NativeTerminalGrid
import CriticalEmbedding.Convergence.NativeRadialGridPurchase

/-!
# Continuing the measured installation by the terminal material grid

The order, windows and material costs determine the block prices and
the common cap.  Every admissible state for the evaluator lies below
three bounds, including the installed amplitude at every index.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 Convergence.TerminalMaterialBlockPrices

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» J S V M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The two possible material suppliers operate on the actual purchased
site and sampling parameters. The fourth-source branch sees the same
cap, epsilon and width used to form its grid. -/
def NativeTerminalMaterialAt
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ V)
    {A : BufferedScalarAtlas «ι» n M} (windows : MixedPriceGeometry A)
    (carry : ∀ i, tsupport (A.part i) ⊆ windows.window i)
    (r : ℕ) (T : TerminalMaterialBlockPrices) {B : PhysicalTransferBlocks A}
    (exp : (B.block r).ε = blockExponent r/2048)
    {g : Draft.Metric n M} {F : M → Y} (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    {μ : ℝ} (hμ : 0 < μ) (unit : μ ≤ 1)
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ) r p)
    (small : p.amplitude ≤ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r T) : Prop :=
  let par := nativeSampling (κ:=κ) (q:=q) j β u A windows r T
  let base := physicalMixedSite A windows c s hs (B.block r) g F smooth μ hμ unit
    r par.β par.beta_pos.le par.fine_width p
    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
  PhysicalIterationStandard.TerminalFourthSourceSupply (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
    (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
    (base:=base) (m:=T.nativeOrder r) std rfl exp small rfl carry
    (Convergence.Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError ∨
  PhysicalIterationStandard.MaterialFactorySupply (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
    (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
    (base:=base) (m:=T.nativeOrder r) std
    (Convergence.Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError

/-- The radial branch reads the same measured site on its own stencil.
The order and both sets of row prices are fixed by the block plan. -/
abbrev NativeRadialMaterialAt
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ V)
    {A : BufferedScalarAtlas «ι» n M} (windows : MixedPriceGeometry A)
    (r : ℕ) (T : TerminalMaterialBlockPrices) (c : «ι» → X) (s : {t : ℝ // 0 < t})
    (hs : (s : ℝ) ≤ 1) (block : TransferBlock) (g : Draft.Metric n M) (F : M → Y)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (p : PhysicalIterationState (n:=n) (M:=M)) : Prop :=
  let par := nativeSampling (κ:=κ) (q:=q) j β u A windows r T
  let base : MixedPhysicalSite κ «ι» n M :=
    physicalMixedSite A windows c s hs block g F smooth μ hμ unit
      r par.β par.beta_pos.le par.fine_width p (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)
  ∃ (phase : κ → M → ℝ) (wave : κ → ℝ) (origin : «ι» → X),
    let b := base.nativeRadialMesh r
    let box := (exists_gridStencil_truncation base.atlas base.center base.scale origin b).choose
    MaterialFactoryRunReadings (q:=q) j β u (fun i ↦ (T.nativeRows i).1)
      (fun i ↦ (T.nativeRows i).2) T.bills base phase wave r
      (T.nativeOrder r) origin b box (Convergence.Checks.outputGrade (blockExponent (r+1)))
      T.primaryMove T.primaryError

/-- Both productions share the preordered feedback grade, the installed
height, and the clipped entrance. Only the construction of the physical
packet on a state within this entrance depends on the selected mesh. -/
private theorem native_installed_grid_run (radial : Bool)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ V)
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (carry : ∀ i, tsupport (A.part i) ⊆ windows.window i)
    (plan : ℕ → TerminalMaterialBlockPrices)
    (order : ∀ r, (plan r).demand ≤ Convergence.Checks.outputGrade (blockExponent (r+1)))
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius)
    (requestedJ : ℕ) (L α : ℝ) :
    let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
    let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
    let commonPos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
    let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
    let guard := nativeCommonHeightGuard g A cut h₇ hcb hdb radius
    let hg := (nativeCommonHeightGuard_spec g A cut h₇ hcb hdb hr).1
    let price := nativeInstalledReferencePrice g A
    let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
    let asked := max 1 (max requestedJ (need+1))
    ∀ (B : PhysicalTransferBlocks A)
      (observed : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total)),
      (∀ r, CorrectionSourceObservation A (B.block r)
        (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) →
    ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ r, 0 < request r),
    let initial := weightInitialAllowance (nativeGridRequest request (common 0)) metric
    let positive := weightInitialAllowance_pos (nativeGridRequest_pos req (commonPos 0)) mpos
    let h := installedQuarticAmplitude A B initial guard hg
    let spec := installedQuarticAmplitude_spec A B initial positive guard hg
    let G := max (asked+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    ∀ (F : M → Y) (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
      (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
      (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial)
        (hα:=positive) (guard:=guard) (hg:=hg) height cb db F s μ),
      OriginalFeedbackRefinement A B g F c s hs μ L α guard hg initial G →
      (∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
        ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2) →
    ∃ budget : ℕ → ℝ, (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude A B budget guard hg = h ∧
      ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → h ≤ tail 0 →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      installedQuarticAmplitude A B clipped guard hg = h ∧
      EndpointReferenceTable A B c s F clipped guard hg ∧
      ((∀ r (p : PhysicalIterationState (n:=n) (M:=M))
          (std : PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ) r p),
          p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B tail guard hg r →
          ∀ small : p.amplitude ≤ common r, ‖p.low A c s‖ < guard →
          PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r (orders r) p →
          QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p →
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p →
          FirstBlockFeedbackHessianAt A B orders c s F r p →
          if radial then
            NativeRadialMaterialAt (κ:=κ) (q:=q) j β u windows r (plan r) c s hs
              (B.block r) g F installed.1 μ hμ unit p
          else
            NativeTerminalMaterialAt (κ:=κ) (q:=q) (B:=B) j β u windows carry r (plan r)
              (observed.prices r).2.1 installed.1 hμ unit std small) →
        FixedScaleQuarticResult A B.block g F c s hs μ (fun r ↦ (par r).β)
          (finiteExitCap A B clipped guard hg) guard h spec.1 spec.2.1) := by
  intro par common commonPos total guard hg price need asked B observed higher metric mpos request req
    initial positive h spec G orders F c s hs μ hμ unit installed refinement rows
  obtain ⟨shape,source,move,comparison⟩ := nativeMaterialSourcePrices total plan order observed higher
  have first : h ≤ common 0 := installedAmplitude_le_preordered_grid A B guard hg request (common 0) metric
  obtain ⟨budget,paid,zero,same,read⟩ :=
    refinement.installed_material_tables (h₇:=h₇) (height:=height) positive installed
      (observed.preordered_feedback_grade requestedJ) rows
  refine ⟨budget,paid,zero,same,?_⟩
  intro tail smaller head clipped
  obtain ⟨amount,entered,table,readings⟩ := read tail smaller head
  have tight := table.restrict_common_grid common (fun r ↦ (smaller r).1) commonPos
    (amount.le.trans first)
  rw [amount] at tight
  obtain ⟨valid,_,installedAmount,entry,installedTable,split⟩ := tight
  refine ⟨installedAmount,installedTable,?_⟩
  intro factory
  have returns : QuarticReturnAvailable A c s hs B.block g F ((s:ℝ)*μ) (fun r ↦ (par r).β)
      (finiteExitCap A B clipped guard hg) guard := by
    cases radial with
    | false =>
        have supply := quarticReturnAvailable_of_terminal_material_on_blocks (κ:=κ) (q:=q)
          j β u A windows carry B plan shape source c s hs g F installed.1 μ hμ unit tail
          (fun r ↦ (smaller r).1) guard hg h spec.1 entered
        refine (supply move comparison first ?_).2.2.1
        intro r p std initialBound cap small low
        obtain ⟨correction,incoming,hessian⟩ := readings r p std initialBound cap low
        have passes := quarticFeedbackPassRows_of_source (B:=B) (depth:=nativeGridFeedbackDepth n)
          hs correction
        exact factory r p std initialBound cap small low correction passes incoming hessian
    | true =>
        obtain ⟨_,_,produce⟩ := reserved_prepaid_grid_packets_and_steps_on_blocks (κ:=κ) (q:=q)
          j β u A windows B.block (fun r ↦ (plan r).demand) (fun r i ↦ (nativeRates u (plan r) i).buffered)
          (fun r ↦ (plan r).bills.physicalAtlasPrices A windows.window windows.closed windows.inside r
            ((plan r).nativeOrder r)) (fun _ ↦ nativeGridCountRate «ι» n)
          (fun r ↦ (plan r).bills.primaryCount.coefficient) (fun r ↦ (plan r).primaryMove)
          (fun r ↦ (plan r).primaryError) shape move comparison source
        intro r p std fits low
        obtain ⟨cap,small,initialBound⟩ := (split r p.amplitude).mp fits
        obtain ⟨correction,incoming,hessian⟩ := readings r p std initialBound cap low
        have passes := quarticFeedbackPassRows_of_source (B:=B) (depth:=nativeGridFeedbackDepth n)
          hs correction
        let base := physicalMixedSite A windows c s hs (B.block r) g F installed.1 μ hμ unit
          r (par r).β (par r).beta_pos.le (par r).fine_width p
          (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
        obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
          PhysicalIterationStandard.native_radial_paid (κ:=κ) (q:=q)
            (j:=j) (β:=β) (u:=u) (inverse:=fun i ↦ ((plan r).nativeRows i).1)
            (kernel:=fun i ↦ ((plan r).nativeRows i).2) (cost:=(plan r).bills)
            (base:=base) (m:=(plan r).nativeOrder r)
            (out:=Convergence.Checks.outputGrade (blockExponent (r+1)))
            (K:=(plan r).primaryMove) (E₀:=(plan r).primaryError)
            std rfl (shape r).2 small rfl carry
            (factory r p std initialBound cap small low correction passes incoming hessian)
        exact (produce c s hs g F installed.1 μ hμ unit (finiteExitCap A B clipped guard hg) guard r p
          (fun a k z ↦ phase k ((base.chart a).symm z)) (fun _ ↦ wave)
          U second third fourth primary std fits low).1
  exact installed.prescribed_block_result (h₇:=h₇) (positive:=positive) (height:=height)
    cut hcb hdb (nativeCommonHeightGuard_spec g A cut h₇ hcb hdb hr).2.2.2
    observed c hs hμ unit clipped (fun r ↦ (par r).β) (fun r ↦ (valid r).1)
    (fun r ↦ (par r).beta_pos.le) (fun r ↦ (par r).fine_width) entry returns

/-- Continue on the blocks priced before installation. No recorded
four-weight provider is inferred from a material return. The actual
position series is obtained directly from the prescribed-block run. -/
theorem native_installed_material_run
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ V)
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (carry : ∀ i, tsupport (A.part i) ⊆ windows.window i)
    (plan : ℕ → TerminalMaterialBlockPrices)
    (order : ∀ r, (plan r).demand ≤ Convergence.Checks.outputGrade (blockExponent (r+1)))
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius)
    (requestedJ : ℕ) (L α : ℝ) :
    let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
    let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
    let commonPos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
    let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
    let guard := nativeCommonHeightGuard g A cut h₇ hcb hdb radius
    let hg := (nativeCommonHeightGuard_spec g A cut h₇ hcb hdb hr).1
    let price := nativeInstalledReferencePrice g A
    let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
    let asked := max 1 (max requestedJ (need+1))
    ∀ (B : PhysicalTransferBlocks A)
      (observed : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total)),
      (∀ r, CorrectionSourceObservation A (B.block r)
        (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) →
    ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ r, 0 < request r),
    let initial := weightInitialAllowance (nativeGridRequest request (common 0)) metric
    let positive := weightInitialAllowance_pos (nativeGridRequest_pos req (commonPos 0)) mpos
    let h := installedQuarticAmplitude A B initial guard hg
    let spec := installedQuarticAmplitude_spec A B initial positive guard hg
    let G := max (asked+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    ∀ (F : M → Y) (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
      (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
      (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial)
        (hα:=positive) (guard:=guard) (hg:=hg) height cb db F s μ),
      OriginalFeedbackRefinement A B g F c s hs μ L α guard hg initial G →
      (∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
        ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2) →
    ∃ budget : ℕ → ℝ, (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude A B budget guard hg = h ∧
      ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → h ≤ tail 0 →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      installedQuarticAmplitude A B clipped guard hg = h ∧
      EndpointReferenceTable A B c s F clipped guard hg ∧
      ((∀ r (p : PhysicalIterationState (n:=n) (M:=M))
          (std : PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ) r p),
          p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B tail guard hg r →
          ∀ small : p.amplitude ≤ common r, ‖p.low A c s‖ < guard →
          PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r (orders r) p →
          QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p →
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p →
          FirstBlockFeedbackHessianAt A B orders c s F r p →
          NativeTerminalMaterialAt (κ:=κ) (q:=q) (B:=B) j β u windows carry r (plan r)
            (observed.prices r).2.1 installed.1 hμ unit std small) →
        FixedScaleQuarticResult A B.block g F c s hs μ (fun r ↦ (par r).β)
          (finiteExitCap A B clipped guard hg) guard h spec.1 spec.2.1) :=
  native_installed_grid_run (κ:=κ) (q:=q) false j β u A windows carry plan order g cut h₇ height
    hcb hdb hr requestedJ L α

/-- Continue from the installed primary and the material readings on the
Gaussian receiver radius.  The truncation, all three purchases and all
successive weights refer to the same elected phase register and mesh. -/
theorem native_installed_radial_run
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ V)
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (carry : ∀ i, tsupport (A.part i) ⊆ windows.window i)
    (plan : ℕ → TerminalMaterialBlockPrices)
    (order : ∀ r, (plan r).demand ≤ Convergence.Checks.outputGrade (blockExponent (r+1)))
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius)
    (requestedJ : ℕ) (L α : ℝ) :
    let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
    let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
    let commonPos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
    let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
    let guard := nativeCommonHeightGuard g A cut h₇ hcb hdb radius
    let hg := (nativeCommonHeightGuard_spec g A cut h₇ hcb hdb hr).1
    let price := nativeInstalledReferencePrice g A
    let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
    let asked := max 1 (max requestedJ (need+1))
    ∀ (B : PhysicalTransferBlocks A)
      (observed : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total)),
      (∀ r, CorrectionSourceObservation A (B.block r)
        (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) →
    ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ r, 0 < request r),
    let initial := weightInitialAllowance (nativeGridRequest request (common 0)) metric
    let positive := weightInitialAllowance_pos (nativeGridRequest_pos req (commonPos 0)) mpos
    let h := installedQuarticAmplitude A B initial guard hg
    let spec := installedQuarticAmplitude_spec A B initial positive guard hg
    let G := max (asked+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    ∀ (F : M → Y) (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
      (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
      (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial)
        (hα:=positive) (guard:=guard) (hg:=hg) height cb db F s μ),
      OriginalFeedbackRefinement A B g F c s hs μ L α guard hg initial G →
      (∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
        ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2) →
    ∃ budget : ℕ → ℝ, (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude A B budget guard hg = h ∧
      ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → h ≤ tail 0 →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      installedQuarticAmplitude A B clipped guard hg = h ∧
      EndpointReferenceTable A B c s F clipped guard hg ∧
      ((∀ r (p : PhysicalIterationState (n:=n) (M:=M))
          (std : PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ) r p),
          p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B tail guard hg r →
          ∀ small : p.amplitude ≤ common r, ‖p.low A c s‖ < guard →
          PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r (orders r) p →
          QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p →
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p →
          FirstBlockFeedbackHessianAt A B orders c s F r p →
          NativeRadialMaterialAt (κ:=κ) (q:=q) j β u windows r (plan r) c s hs
            (B.block r) g F installed.1 μ hμ unit p) →
        FixedScaleQuarticResult A B.block g F c s hs μ (fun r ↦ (par r).β)
          (finiteExitCap A B clipped guard hg) guard h spec.1 spec.2.1) :=
  native_installed_grid_run (κ:=κ) (q:=q) true j β u A windows carry plan order g cut h₇ height
    hcb hdb hr requestedJ L α

#print axioms native_installed_material_run
#print axioms native_installed_radial_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
