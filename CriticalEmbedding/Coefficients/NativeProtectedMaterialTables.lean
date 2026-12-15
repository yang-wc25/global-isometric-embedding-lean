import CriticalEmbedding.Coefficients.NativeInstalledEndpointData
import CriticalEmbedding.Endpoint.NativeFirstGridBudget
import CriticalEmbedding.Endpoint.QuarticFeedbackEndpoint
import CriticalEmbedding.Feedback.ProtectedFirstRows

/-!
# The first two prices of the same installed material grid

Order the positive position rows before electing the blocks. The first
correction also needs the extra position row for its feedback Hessian.
The early perturbation caps enter the request, so the metric allowance
and the later choice of an accurate first installation are unchanged.
Only stages after the first advance use the price of the actual smooth map.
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
  {idx : Type*} [Fintype idx]

/-- The unobserved next grade is known from the physical exponent.
Include it in the request passed to the original installation. -/
def nativeProtectedOrder (n requested : ℕ) : ℕ :=
  let next := physicalQuarticFeedbackOrder 1 (nativeGridFeedbackDepth n 1)
  let first := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  max 1 (max (max requested next) (first + 1))

theorem ObservedQuarticBlockPrices.protected_order
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {comparison velocity : ℕ → ℝ≥0}
    (book : ObservedQuarticBlockPrices B comparison velocity) (requested : ℕ) :
    let j := nativeProtectedOrder n requested
    let G := max (j+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    max 1 (B.block 1).grade ≤ G ∧ 2 ≤ G ∧ orders 0 + 1 ≤ G ∧
      ∀ r, r ≤ 1 → orders r ≤ G := by
  intro j G orders
  let next := physicalQuarticFeedbackOrder 1 (nativeGridFeedbackDepth n 1)
  have zero : orders 0 + 1 ≤ G := book.preordered_feedback_grade (max requested next)
  have one : orders 1 ≤ G := by
    change quarticFeedbackOrder (B.block 2).grade (nativeGridFeedbackDepth n 1) ≤ G
    rw [(book.prices 2).1]
    have before : next ≤ j :=
      (le_max_right requested next).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (before.trans (Nat.le_succ _)).trans (le_max_left _ _)
  have two : 2 ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have grade : (B.block 1).grade ≤ G :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max_le ((Nat.le_succ 1).trans two) grade,two,zero,?_⟩
  intro r early
  rcases Nat.eq_zero_or_pos r with e | pos
  · subst r
    exact (Nat.le_succ _).trans zero
  · have e : r = 1 := by omega
    rw [e]
    exact one

/-- The metric cap is the one used to buy the installation. The two
perturbation limits are taken inside its request. The same smooth map,
centers, slope and widths supply the correction reader and the reference
table after the actual first entrance has been replayed. -/
theorem exists_native_protected_material_tables
    (A : BufferedScalarAtlas idx n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (g : Draft.Metric n M) (requested : ℕ) :
    let j := nativeProtectedOrder n requested
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ guard : ℝ, ∀ hg : 0 < guard, guard ≤ radius →
    ∀ (B : PhysicalTransferBlocks A) (comparison velocity : ℕ → ℝ≥0),
      ObservedQuarticBlockPrices B comparison velocity →
      let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
      (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) →
      let G := max (j+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
      max 1 (B.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (metric : ℝ) (mpos : 0 < metric) (request common : ℕ → ℝ)
        (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      let ask := weightInitialAllowance (weightInitialAllowance request limit) metric
      let askPos := weightInitialAllowance_pos (weightInitialAllowance_pos req hlim) mpos
      let paid := nativeFirstGridBudget A B ask common guard hg
      let positive := fun r ↦ (nativeFirstGridBudget_bounds A B ask common askPos pos guard hg r).1
      let h := installedQuarticAmplitude A B paid guard hg
      ∀ (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
        (cb db : ℝ) (F : M → CriticalEmbedding.E (criticalDim n))
        (s : {a : ℝ // 0 < a}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid) (hα:=positive)
        (guard:=guard) (hg:=hg) height cb db F s μ →
      ∀ (c : idx → CriticalEmbedding.E n) (hs : (s:ℝ) ≤ 1),
        (∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
          ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M))
            (c i) s) y‖ ≤ 1/2) →
        FeedbackReferenceTables A c s F h (B.block 0).ε (orders 0) ∧
        ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
          tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
          installedQuarticAmplitude A B tail guard hg = h ∧
          EndpointReferenceTable A B c s F tail guard hg ∧
          EndpointCorrectionOrderReader A B orders c s hs g F μ L α h tail guard hg := by
  intro j
  obtain ⟨L,α,radius,hL,hα,hr,small,buy⟩ := exists_protected_advance_tables A cut g
  refine ⟨L,α,radius,hL,hα,hr,small,?_⟩
  intro guard hg safe B comparison velocity book orders observe G
  obtain ⟨grade,two,extra,early⟩ := book.protected_order requested
  have increase (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [(book.prices r).1,(book.prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have enough (r : ℕ) : (B.block (r+1)).grade ≤ orders r := by
    dsimp only [orders,allQuarticOrders,quarticFeedbackOrder]
    omega
  obtain ⟨limit,hlim,one,tables⟩ := buy guard hg safe B orders increase enough observe
  refine ⟨grade,limit,hlim,one,?_⟩
  intro metric mpos request common req pos ask askPos paid positive h h₇ height cb db F s μ hμ unit
    installed c hs rows
  let initial := fun r ↦ min (ask r) (common r)
  have valid (r : ℕ) : 0 < initial r := lt_min (askPos r) (pos r)
  have cap (r : ℕ) : initial r ≤ limit :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  obtain ⟨_,_,_,elliptic,_⟩ := installed.2.2.2.2 c
  have source : NativeReferenceSecondThird A c s (1/2) F := by
    intro i y hy
    exact ⟨rows i y hy 1 le_rfl ((Nat.le_succ 1).trans two),
      rows i y hy 2 (Nat.le_succ 1) two⟩
  have raw (r : ℕ) (hr : r ≤ 1) (i : idx) (k : ℕ) (hk : 2 ≤ k) (upper : k ≤ orders r)
      (y : CriticalEmbedding.E n) (hy : y ∈ A.observationSet c s i) :
      ‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s F i)) y‖ ≤ 1/2 := by
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet A c s F installed.1 i y hy (k+1) (Nat.succ_ne_zero k)]
    exact rows i y hy k ((Nat.le_succ 1).trans hk) (upper.trans (early r hr))
  obtain ⟨base,_,_,under,zero,first,same,_,reference,read⟩ :=
    tables initial valid cap F c s hs μ hμ unit installed.1 elliptic source raw
  let tail := firstAdvanceBudget A B base guard hg
  obtain ⟨_,smallH,entered,advanced,_⟩ :=
    nativeFirstGridBudget_entrance A B ask common askPos pos guard hg
  have head : h ≤ tail 0 :=
    (entered.trans ((finiteExitCap_le_uniform A B paid guard hg 0).trans (min_le_left _ _))).trans zero.ge
  have next : h ≤ tail 1 :=
    (advanced.trans ((finiteExitCap_le_uniform A B paid guard hg 1).trans (min_le_left _ _))).trans first.ge
  refine ⟨native_feedback_hessian_of_position A c s F installed.1 smallH.le (B.block 0).ε_pos.le
    extra rows,tail,under,zero,first,head,next,same,reference,?_⟩
  intro r p standard _ entry low
  exact read r p standard entry low (orders r) (enough r) le_rfl

#print axioms ObservedQuarticBlockPrices.protected_order
#print axioms exists_native_protected_material_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
