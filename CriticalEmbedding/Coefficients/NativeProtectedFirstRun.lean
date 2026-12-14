import CriticalEmbedding.Endpoint.NativeReachedWidth
import CriticalEmbedding.Coefficients.NativeFirstMaterialRun
import CriticalEmbedding.Coefficients.NativeProtectedMaterialTables

/-!
# Two protected entrances on the originally installed map

The first two tables are bought using their physical grades. Their
perturbation limit enters the request before selecting the graph. The
graph chosen at the finer accuracy supplies the original installation,
all normalized first jets and both protected rows of the analytic tail.
The first physical edge and its actual paid weights remain explicit.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 Convergence.TerminalMaterialBlockPrices

variable {κ «ι» J S V M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (u : Module.Basis J ℝ V) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) protectedFirstRunFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- Read the charge for the first feedback correction on the actual
transfer block, with the same terminal row books and the same demand
order as the four weights of the run. -/
theorem native_first_feedback_comparison
    (plan : ℕ → TerminalMaterialBlockPrices) (B : PhysicalTransferBlocks A) :
    let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
    let K := nativeWeightMove (κ:=κ) (q:=q) j β u A windows 0 (plan 0)
    let fee := nativeWeightError (κ:=κ) (q:=q) j β u A windows 0 (plan 0)
    ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total) →
      let charge := quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent 1)) K fee
      (4:ℝ)*(fee 1:ℝ) ≤ (charge:ℝ) ∧ (B.block 0).comparisonPrice = charge := by
  intro total K fee ticket charge
  have single : fee 1 ≤ ∑ i, fee i :=
    Finset.single_le_sum (f:=fee) (fun _ _ ↦ bot_le) (Finset.mem_univ _)
  have covered : (4:ℝ≥0)*fee 1 ≤ charge := by
    unfold charge quarticBlockComparisonPrice
    exact (mul_le_mul_of_nonneg_left single (by positivity)).trans (le_add_of_nonneg_right bot_le)
  have book := nativeWeightBlockPrices (κ:=κ) (q:=q) j β u A windows plan B ticket
  exact ⟨by exact_mod_cast covered, (book 0).2.2.1⟩

/-- Keep the two protected rows unchanged. The remaining allowances
pay for independent amplitude and width tests. The two existing tables
are restricted using the actual construction caps at their respective
indices. -/
private theorem refineProtectedTail
    (B : PhysicalTransferBlocks A) (c : «ι» → CriticalEmbedding.E n) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
    (g : Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n)) (μ L α h guard : ℝ) (hg : 0 < guard)
    (paid base : ℕ → ℝ) (below : ∀ r, 0 < base r ∧ base r ≤ paid r)
    (z : base 0 = paid 0) (o : base 1 = paid 1) (head : h ≤ base 0) (succ : h ≤ base 1)
    (ref : EndpointReferenceTable A B c s F base guard hg)
    (readBase : EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n))
      c s hs g F μ L α h base guard hg)
    (lateCap lateWidth : ℕ → ℝ) (quota : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r) :
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
      tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
      EndpointReferenceTable A B c s F tail guard hg ∧
      EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n))
        c s hs g F μ L α h tail guard hg ∧
      ∀ r, 2 ≤ r → tail r ≤ lateCap r ∧
        tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹) := by
  let reserve (r : ℕ) := lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹)
  let tail (r : ℕ) := if r < 2 then base r else min (base r) (min (lateCap r) (reserve r))
  have narrow (r : ℕ) : 0 < tail r ∧ tail r ≤ base r := by
    unfold tail
    split
    · exact ⟨(below r).1,le_rfl⟩
    · rename_i hr
      obtain ⟨hp,hw⟩ := quota r (Nat.not_lt.mp hr)
      exact ⟨lt_min (below r).1 (lt_min hp (Real.rpow_pos_of_pos hw _)),min_le_left _ _⟩
  have zero : tail 0 = base 0 := rfl
  have one : tail 1 = base 1 := rfl
  have mono := finiteExitCap_mono A B tail base guard hg (fun r ↦ (narrow r).2)
  refine ⟨tail,fun r ↦ ⟨(narrow r).1,(narrow r).2.trans (below r).2⟩,zero.trans z,one.trans o,
    head.trans zero.ge,succ.trans one.ge,?_,?_,?_⟩
  · intro r t v ht bound
    exact ref r t v ht (bound.trans (mono (r+1)))
  · intro r p std underH bound low
    exact readBase r p std underH (bound.trans (mono r)) low
  · intro r late
    have saved : tail r ≤ min (lateCap r) (reserve r) := by
      unfold tail
      rw [if_neg (Nat.not_lt.mpr late)]
      exact min_le_right _ _
    exact ⟨saved.trans (min_le_left _ _),saved.trans (min_le_right _ _)⟩

/-- The common part of a failure has only the smooth map and the actual
exponent as inputs from the installation and the book. In particular its
type does not carry the fine request, its transport or the initial proof. -/
private abbrev protectedRunFailureRows
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (plan : ℕ → TerminalMaterialBlockPrices) (B : PhysicalTransferBlocks A)
    (g : Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (c : «ι» → CriticalEmbedding.E n) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (L α guard : ℝ) (hg : 0 < guard)
    (h metric price : ℝ) (accepted tail cap : ℕ → ℝ) (r : ℕ)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (exp : (B.block r).ε = blockExponent r / 2048)
    (std : PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p)
    (small : p.amplitude ≤ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)) : Prop :=
  let par := fun k ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows k (plan k)
  let K := fun k ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows k (plan k)
  let fee := fun k ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows k (plan k)
  let σ := (s:ℝ)*μ
  let width := fun k ↦ (par k).β
  p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
  p.amplitude ≤ finiteExitCap A B tail guard hg r ∧ p.amplitude ≤ accepted r ∧
  p.amplitude ≤ metric ∧ ‖p.low A c s‖ < guard ∧
  PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r
    (allQuarticOrders B (nativeGridFeedbackDepth n) r) p ∧
  QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p ∧
  IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
  FirstBlockFeedbackHessianAt A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s F r p ∧
  (¬ ∃ W, PricedQuarticWeights A c s hs B.block g F σ r (width r) p (K r) (fee r) W) ∧
  (¬ ∃ actual : FeedbackMaterialWindows A κ, Nonempty (FeedbackComponentWeights
    (reachedMixedPhysicalSite A B c s hs g F smooth μ hμ unit r (par r) p actual)
    (B.block (r+1)).grade (K r) (fee r))) ∧
  ¬ FirstRunMaterialReadings (κ:=κ) (q:=q) j β u A windows (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p)
    carry r (plan r) exp smooth hμ unit std small

/-- Elect the allowance and width for each later block on this same
installed graph, before choosing the tail or any failing state.
The initial step and both tables are retained. Every failure is reached
on an actual positive block and has an incoming width bounded by its
own amplitude. From block two onward both width tests also meet the
elected allowance. -/
theorem exists_native_protected_first_run_with_width
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (requested : ℕ) {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius) :
    let order := nativeProtectedOrder n requested
    let price := nativeInstalledReferencePrice g A
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius ∧
      ∀ plan : ℕ → TerminalMaterialBlockPrices,
      let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
      let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
      let pos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
      let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
      let K := fun r ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows r (plan r)
      let fee := fun r ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows r (plan r)
      (1 ≤ ((plan 0).bills.meanError 0 : ℝ) → 1 ≤ (fee 0 1 : ℝ)) ∧
      ∀ (B : PhysicalTransferBlocks A)
        (ticket : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total))
        (observe : ∀ r, CorrectionSourceObservation A (B.block r)
          (allQuarticOrders B (nativeGridFeedbackDepth n) r)),
      let G : ℕ := max (order+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
      (1 ≤ ((plan 0).bills.meanError 0 : ℝ) →
        (4:ℝ)*1 ≤ (quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent 1))
          (K 0) (fee 0):ℝ) ∧
        (4:ℝ)*1 ≤ ((B.block 0).comparisonPrice:ℝ)) ∧
      max 1 (B.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ k, 0 < request k),
      let accepted := weightInitialAllowance request limit
      let acceptPos : ∀ k, 0 < accepted k := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive : ∀ k, 0 < ask k := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget A B ask common guard hg
      let paidPos : ∀ k, 0 < paid k := fun k ↦ (nativeFirstGridBudget_bounds A B ask common positive pos guard hg k).1
      let h := installedQuarticAmplitude A B paid guard hg
      let spec := nativeFirstGridBudget_entrance A B ask common positive pos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      ∀ δ : {a : ℝ // 0 < a}, ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let t := installedQuarticAmplitude A B fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ t ≤ h ∧ t/h ≤ (δ:ℝ) ∧
      ∀ (F : M → CriticalEmbedding.E (criticalDim n)) (s : {a : ℝ // 0 < a}) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
        (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B)
          (analytic:=weightInitialAllowance fine metric) (hα:=weightInitialAllowance_pos finePos mpos)
          (guard:=guard) (hg:=hg) height cb db F s μ),
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid)
        (hα:=paidPos) (guard:=guard) (hg:=hg) height cb db F s μ ∧
      ∀ (c : «ι» → CriticalEmbedding.E n) (hs : (s:ℝ) ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ (B.block 0).grade,
        ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
          (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ (δ:ℝ)) ∧
      ∀ (rows : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
          ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) y‖ ≤ 1/2),
      ∀ (lateCap lateWidth : ℕ → ℝ), (∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r) →
      FeedbackReferenceTables A c s F h (B.block 0).ε (allQuarticOrders B (nativeGridFeedbackDepth n) 0) ∧
      ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
        tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
        EndpointReferenceTable A B c s F tail guard hg ∧
        EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s hs
          g F μ L α h tail guard hg ∧
        (∀ r, 2 ≤ r → tail r ≤ lateCap r ∧
          tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹)) ∧
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap A B clipped guard hg
      let σ := (s:ℝ)*μ
      let width := fun r ↦ (par r).β
      let «D» := finiteExitSystem A c s hs B.block g F σ width cap guard
      let record := ExecutedQuarticWeights A c s hs B.block g F σ K fee width
      installedQuarticAmplitude A B tail guard hg = h ∧
      installedQuarticAmplitude A B clipped guard hg = h ∧ cap 0 = h ∧ cap 1 = h ∧
      (∀ k, finiteExitCap A B tail guard hg k ≤ accepted k ∧
        finiteExitCap A B tail guard hg k ≤ common k) ∧
      ∀ (previous : ℕ → ℝ) (first : PhysicalIterationState (n:=n) (M:=M)),
        PhysicalFiniteStep A c s hs B.block g F σ width previous guard 0 start first →
        record 0 start first → «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 →
        (∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
        ∃ (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M)) (std : «D».standard r p) (small : p.amplitude ≤ common r),
          0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
          «D».Reached record start r p ∧
          (finiteExitSystem A c s hs B.block g F σ width (finiteExitCap A B tail guard hg) guard).Reached
            record start r p ∧
          p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) ∧
          (2 ≤ r → p.amplitude ≤ lateCap r ∧ p.width ≤ lateWidth r ∧
            p.width * p.amplitude ^ (B.block r).ε ≤ lateWidth r) ∧
          protectedRunFailureRows (κ:=κ) (q:=q) j β u A windows carry plan B g F
            installed.1 c s hs μ hμ unit L α guard hg h metric price accepted tail cap
            r p (ticket.prices r).2.1 std small := by
  intro order price
  obtain ⟨L,α,room,hL,hα,hroom,_,tables⟩ :=
    exists_native_protected_material_tables A cut g requested
  have both : 0 < min radius room := lt_min hr hroom
  obtain ⟨guard,hg,within,execute⟩ :=
    exists_native_first_material_run (κ:=κ) (q:=q) j β u A windows carry g cut h₇ height hcb hdb both
  have size : guard ≤ min radius room :=
    within.trans (nativeCommonHeightGuard_spec g A cut h₇ hcb hdb both).2.1
  have outer : guard ≤ radius := size.trans (min_le_left _ _)
  have fits : guard ≤ room := size.trans (min_le_right _ _)
  have original : guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius := by
    unfold nativeCommonHeightGuard at within ⊢
    exact le_min outer (within.trans (min_le_right _ _))
  refine ⟨L,α,guard,hg,hL,hα,outer,original,?_⟩
  intro plan par common pos total K fee
  obtain ⟨firstFee,run⟩ := execute plan
  refine ⟨firstFee,?_⟩
  intro B ticket observe G
  obtain ⟨covered,exactPrice⟩ :=
    native_first_feedback_comparison (κ:=κ) (q:=q) j β u A windows plan B ticket
  refine ⟨?_,?_⟩
  · intro initial
    have paid := (mul_le_mul_of_nonneg_left (firstFee initial) (by norm_num : (0:ℝ) ≤ 4)).trans covered
    exact ⟨paid,by rw [exactPrice]; exact paid⟩
  obtain ⟨coverage,limit,hlim,one,buy⟩ :=
    tables guard hg fits B (nativeMaterialComparison total) (nativeMaterialVelocity total) ticket observe
  refine ⟨coverage,limit,hlim,one,?_⟩
  intro metric mpos request req accepted acceptPos ask positive paid paidPos h spec start
  obtain ⟨keep,elect⟩ := run B ticket metric mpos accepted acceptPos
  refine ⟨keep,?_⟩
  intro δ
  obtain ⟨fine,finePos,under,later,same,closer,ratio,read⟩ := elect δ
  refine ⟨fine,finePos,under,later,same,closer,ratio,?_⟩
  intro F s μ hμ unit installed
  have received := EmbeddedMetricStart.transport_request (finePos:=finePos) installed same
  obtain ⟨replay,atCenters⟩ := read F s μ hμ unit received
  refine ⟨replay,?_⟩
  intro c hs
  obtain ⟨normalized,advance⟩ := atCenters c hs
  refine ⟨normalized,?_⟩
  intro rows lateCap lateWidth quota
  obtain ⟨hessian,base,underBase,z,o,head,succ,_,ref,readBase⟩ :=
    buy metric mpos request common req pos h₇ height cb db F s μ hμ unit replay c hs rows
  obtain ⟨tail,below,zero,one',first,second,reference,reader,limits⟩ :=
    refineProtectedTail A B c s hs g F μ L α h guard hg paid base underBase z o head succ
      ref readBase lateCap lateWidth quota
  refine ⟨hessian,tail,below,zero,one',first,second,reference,reader,limits,?_⟩
  intro clipped cap σ width «D» record
  obtain ⟨sameTail,sameClip,cz,co,bounds,go⟩ :=
    advance G coverage rows L α tail below first second reference reader
  refine ⟨sameTail,sameClip,cz,co,bounds,?_⟩
  intro previous firstState edge entry residual placement
  rcases go previous firstState edge entry residual placement with result | failure
  · exact Or.inl result
  obtain ⟨r,p,std,small,strict,path,seen,originalPath,advanced,initial,atCap,atTail,rest⟩ := failure
  have nonneg (k : ℕ) : 0 ≤ width k := (par k).beta_pos.le
  refine Or.inr ⟨r,p,std,small,strict,path,seen,originalPath,seen.width_le_power nonneg strict,
    ?_,advanced,initial,atCap,atTail,rest⟩
  intro late
  have stamp : p.amplitude ≤ tail r :=
    atTail.trans ((finiteExitCap_le_uniform A B tail guard hg r).trans (min_le_left _ _))
  exact ⟨stamp.trans (limits r late).1,
    seen.width_le_of_budget nonneg strict (quota r late).2 (stamp.trans (limits r late).2)⟩

/-- Buy the two high reference rows before asking for the terminal
graph. Its receipt retains the metric clamp as elected. Replaying it
at the paid amplitude produces the same physical correction reader and
the attained series or the obstruction on a later recorded state. -/
theorem exists_native_protected_first_run
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (requested : ℕ) {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius) :
    let order := nativeProtectedOrder n requested
    let price := nativeInstalledReferencePrice g A
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius ∧
      ∀ plan : ℕ → TerminalMaterialBlockPrices,
      let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
      let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
      let pos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
      let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
      let K := fun r ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows r (plan r)
      let fee := fun r ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows r (plan r)
      (1 ≤ ((plan 0).bills.meanError 0 : ℝ) → 1 ≤ (fee 0 1 : ℝ)) ∧
      ∀ (B : PhysicalTransferBlocks A)
        (ticket : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total))
        (observe : ∀ r, CorrectionSourceObservation A (B.block r)
          (allQuarticOrders B (nativeGridFeedbackDepth n) r)),
      let G : ℕ := max (order+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
      (1 ≤ ((plan 0).bills.meanError 0 : ℝ) →
        (4:ℝ)*1 ≤ (quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent 1))
          (K 0) (fee 0):ℝ) ∧
        (4:ℝ)*1 ≤ ((B.block 0).comparisonPrice:ℝ)) ∧
      max 1 (B.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ k, 0 < request k),
      let accepted := weightInitialAllowance request limit
      let acceptPos : ∀ k, 0 < accepted k := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive : ∀ k, 0 < ask k := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget A B ask common guard hg
      let paidPos : ∀ k, 0 < paid k := fun k ↦ (nativeFirstGridBudget_bounds A B ask common positive pos guard hg k).1
      let h := installedQuarticAmplitude A B paid guard hg
      let spec := nativeFirstGridBudget_entrance A B ask common positive pos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      ∀ δ : {a : ℝ // 0 < a}, ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let t := installedQuarticAmplitude A B fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ t ≤ h ∧ t/h ≤ (δ:ℝ) ∧
      ∀ (F : M → CriticalEmbedding.E (criticalDim n)) (s : {a : ℝ // 0 < a}) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
        (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B)
          (analytic:=weightInitialAllowance fine metric) (hα:=weightInitialAllowance_pos finePos mpos)
          (guard:=guard) (hg:=hg) height cb db F s μ),
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid)
        (hα:=paidPos) (guard:=guard) (hg:=hg) height cb db F s μ ∧
      ∀ (c : «ι» → CriticalEmbedding.E n) (hs : (s:ℝ) ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ (B.block 0).grade,
        ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
          (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ (δ:ℝ)) ∧
      ∀ (rows : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
          ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) y‖ ≤ 1/2),
      FeedbackReferenceTables A c s F h (B.block 0).ε (allQuarticOrders B (nativeGridFeedbackDepth n) 0) ∧
      ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
        tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
        EndpointReferenceTable A B c s F tail guard hg ∧
        EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s hs
          g F μ L α h tail guard hg ∧
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap A B clipped guard hg
      let σ := (s:ℝ)*μ
      let width := fun r ↦ (par r).β
      let «D» := finiteExitSystem A c s hs B.block g F σ width cap guard
      let record := ExecutedQuarticWeights A c s hs B.block g F σ K fee width
      installedQuarticAmplitude A B tail guard hg = h ∧
      installedQuarticAmplitude A B clipped guard hg = h ∧ cap 0 = h ∧ cap 1 = h ∧
      (∀ k, finiteExitCap A B tail guard hg k ≤ accepted k ∧
        finiteExitCap A B tail guard hg k ≤ common k) ∧
      ∀ (previous : ℕ → ℝ) (first : PhysicalIterationState (n:=n) (M:=M)),
        PhysicalFiniteStep A c s hs B.block g F σ width previous guard 0 start first →
        record 0 start first → «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 →
        (∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
        ∃ (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M)) (std : «D».standard r p) (small : p.amplitude ≤ common r),
          0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
          «D».Reached record start r p ∧
          (finiteExitSystem A c s hs B.block g F σ width (finiteExitCap A B tail guard hg) guard).Reached
            record start r p ∧
          protectedRunFailureRows (κ:=κ) (q:=q) j β u A windows carry plan B g F
            installed.1 c s hs μ hμ unit L α guard hg h metric price accepted tail cap
            r p (ticket.prices r).2.1 std small := by
  intro order price
  obtain ⟨L,α,guard,hg,hL,hα,outer,original,execute⟩ :=
    exists_native_protected_first_run_with_width (κ:=κ) (q:=q) j β u A windows
      carry g cut h₇ height requested hcb hdb hr
  refine ⟨L,α,guard,hg,hL,hα,outer,original,?_⟩
  intro plan par common pos total K fee
  obtain ⟨firstFee,run⟩ := execute plan
  refine ⟨firstFee,?_⟩
  intro B ticket observe G
  obtain ⟨comparison,coverage,limit,hlim,one,buy⟩ := run B ticket observe
  refine ⟨comparison,coverage,limit,hlim,one,?_⟩
  intro metric mpos request req accepted acceptPos ask positive paid paidPos h spec start
  obtain ⟨keep,elect⟩ := buy metric mpos request req
  refine ⟨keep,?_⟩
  intro δ
  obtain ⟨fine,finePos,under,later,same,closer,ratio,read⟩ := elect δ
  refine ⟨fine,finePos,under,later,same,closer,ratio,?_⟩
  intro F s μ hμ unit installed
  obtain ⟨replay,atCenters⟩ := read F s μ hμ unit installed
  refine ⟨replay,?_⟩
  intro c hs
  obtain ⟨normalized,advance⟩ := atCenters c hs
  refine ⟨normalized,?_⟩
  intro rows
  obtain ⟨hessian,tail,below,z,o,first,second,reference,reader,_,sameTail,sameClip,cz,co,bounds,go⟩ :=
    advance rows (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ ⟨zero_lt_one,zero_lt_one⟩)
  refine ⟨hessian,tail,below,z,o,first,second,reference,reader,sameTail,sameClip,cz,co,bounds,?_⟩
  intro previous firstState edge entry residual placement
  rcases go previous firstState edge entry residual placement with result | failure
  · exact Or.inl result
  obtain ⟨r,p,std,small,strict,path,seen,originalPath,_,_,rest⟩ := failure
  exact Or.inr ⟨r,p,std,small,strict,path,seen,originalPath,rest⟩

#print axioms exists_native_protected_first_run_with_width
#print axioms native_first_feedback_comparison
#print axioms exists_native_protected_first_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
