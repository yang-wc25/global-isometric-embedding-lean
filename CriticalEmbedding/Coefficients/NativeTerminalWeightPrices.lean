import CriticalEmbedding.Coefficients.NativeTerminalGrid

/-!
# The four prices of the elected terminal grid

Split the early totals at the primary and the three returned weights.
Keep the order, count, transition windows and buffered rates of the
purchased rows when the actual phases and material fields are read.
-/

noncomputable section

open Set Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Convergence.TerminalMaterialBlockPrices

open Endpoint Installation Correction.Phase1 Smoothing

variable {κ «ι» J S V M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (u : Module.Basis J ℝ V) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

def nativeStageRates (r : ℕ) (T : TerminalMaterialBlockPrices) : Fin 3 → MixedStageRates :=
  prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β u r (T.nativeOrder r)
    (nativeGridFeedbackDepth n r) (fun i ↦ (nativeRates u T i).buffered)
    (T.bills.physicalAtlasPrices A windows.window windows.closed windows.inside r (T.nativeOrder r))
    (nativeGridCountRate «ι» n) (nativeSampling (κ:=κ) (q:=q) j β u A windows r T)

def nativeStageCharges (r : ℕ) (T : TerminalMaterialBlockPrices) : Fin 3 → ℝ × ℝ :=
  earlyMixedWeightPrices (κ:=κ) (q:=q) j β u A windows (T.nativeOrder r)
    (nativeGridFeedbackDepth n r) (fun i ↦ (nativeRates u T i).buffered)
    (nativeStageRates (κ:=κ) (q:=q) j β u A windows r T) T.bills.primaryCount.coefficient

private theorem nativeStageCharges_nonneg (r : ℕ) (T : TerminalMaterialBlockPrices) (i : Fin 3) :
    let table := nativeStageCharges (κ:=κ) (q:=q) j β u A windows r T
    0 ≤ (table i).1 ∧ 0 ≤ (table i).2 :=
  earlyMixedPrice_nonneg (κ:=κ) (q:=q) j β u A windows (nativeRates u T i).buffered
    (nativeStageRates (κ:=κ) (q:=q) j β u A windows r T i)
    (quarticFeedbackBase (T.nativeOrder r) (nativeGridFeedbackDepth n r) i)
    (nativeGridFeedbackDepth n r) (i.val+2) T.bills.primaryCount.coefficient.property

def nativeWeightMove (r : ℕ) (T : TerminalMaterialBlockPrices) : Fin 4 → ℝ≥0 :=
  Fin.cases (⟨max 0 T.primaryMove, le_max_left _ _⟩ : ℝ≥0) (fun i ↦
    ⟨(nativeStageCharges (κ:=κ) (q:=q) j β u A windows r T i).1,
      (nativeStageCharges_nonneg (κ:=κ) (q:=q) j β u A windows r T i).1⟩)

def nativeWeightError (r : ℕ) (T : TerminalMaterialBlockPrices) : Fin 4 → ℝ≥0 :=
  Fin.cases (⟨max 0 T.primaryError, le_max_left _ _⟩ : ℝ≥0) (fun i ↦
    ⟨(nativeStageCharges (κ:=κ) (q:=q) j β u A windows r T i).2,
      (nativeStageCharges_nonneg (κ:=κ) (q:=q) j β u A windows r T i).2⟩)

/-- Every part of the original velocity and error bills is used exactly once. -/
theorem nativeWeightSums (r : ℕ) (T : TerminalMaterialBlockPrices) :
    let K := nativeWeightMove (κ:=κ) (q:=q) j β u A windows r T
    let fee := nativeWeightError (κ:=κ) (q:=q) j β u A windows r T
    let total := nativeTotals (κ:=κ) (q:=q) j β u A windows r T
    (∑ i, (K i : ℝ)) = total.1 ∧ (∑ i, (fee i : ℝ)) = total.2 := by
  intro K fee total
  exact ⟨Fin.sum_univ_succ (fun i : Fin 4 ↦ (K i : ℝ)),
    Fin.sum_univ_succ (fun i : Fin 4 ↦ (fee i : ℝ))⟩

private theorem split_total_charges (m : ℕ) (K fee : Fin 4 → ℝ≥0) (total : ℝ × ℝ)
    (movement : (∑ i, (K i : ℝ)) = total.1) (error : (∑ i, (fee i : ℝ)) = total.2) :
    (4 * total.2 + 2^m * (10 * total.1^2)).toNNReal = quarticBlockComparisonPrice m K fee ∧
    (4 * total.1).toNNReal = quarticBlockVelocityPrice K := by
  have moveNN : 0 ≤ total.1 := by
    rw [← movement]
    exact Finset.sum_nonneg (fun i _ ↦ (K i).property)
  have errorNN : 0 ≤ total.2 := by
    rw [← error]
    exact Finset.sum_nonneg (fun i _ ↦ (fee i).property)
  constructor
  · apply Subtype.ext
    change ((4 * total.2 + 2^m * (10 * total.1^2)).toNNReal : ℝ) =
      (↑(4 * (∑ i, fee i) + 2^m * (10 * (∑ i, K i)^2) : ℝ≥0) : ℝ)
    have nn : 0 ≤ 4 * total.2 + 2^m * (10 * total.1^2) := by positivity
    rw [Real.coe_toNNReal _ nn]
    push_cast
    rw [movement,error]
  · apply Subtype.ext
    change ((4 * total.1).toNNReal : ℝ) = (↑(4 * ∑ i, K i : ℝ≥0) : ℝ)
    have nn : 0 ≤ 4 * total.1 := by positivity
    rw [Real.coe_toNNReal _ nn]
    push_cast
    rw [movement]

/-- Retain the observed blocks. The four fees realize their exact prices
before any center, physical position or failed state is selected. -/
theorem nativeWeightBlockPrices (plan : ℕ → TerminalMaterialBlockPrices)
    (B : PhysicalTransferBlocks A) :
    let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
    let K := fun r ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows r (plan r)
    let fee := fun r ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows r (plan r)
    CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ObservedQuarticBlockPrices B
      (nativeMaterialComparison total) (nativeMaterialVelocity total) →
    QuarticBlockPrices B
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) := by
  intro total K fee ticket r
  obtain ⟨move, err⟩ := nativeWeightSums (κ:=κ) (q:=q) j β u A windows r (plan r)
  obtain ⟨comparison, speed⟩ := split_total_charges (Checks.outputGrade (blockExponent (r+1)))
    (K r) (fee r) (total r) move err
  exact ⟨(ticket.prices r).1, (ticket.prices r).2.1, (ticket.prices r).2.2.1.trans comparison,
    (ticket.prices r).2.2.2.trans speed⟩

/-- Each later forcing uses the preceding returned weights, in order.
No bound on the sum of the packet prices is used in extracting a slot. -/
private theorem prices_of_paid_stages (site : Site) (m : ℕ) (grade : Fin 3 → ℕ)
    (amount : Fin 3 → ℝ × ℝ) (K fee : Fin 4 → ℝ≥0) (K₀ fee₀ : ℝ)
    (order : ∀ i, m ≤ grade i)
    (initial : K₀ ≤ (K 0 : ℝ) ∧ fee₀ ≤ (fee 0 : ℝ))
    (slot : ∀ i : Fin 3, (amount i).1 ≤ (K i.succ : ℝ) ∧ (amount i).2 ≤ (fee i.succ : ℝ))
    (U : Weight)
    (second : PaidQuarticStage site (grade 0) U U U 0 (amount 0))
    (third : PaidQuarticStage site (grade 1) U second.output U 1 (amount 1))
    (fourth : PaidQuarticStage site (grade 2) U second.output third.output 2 (amount 2))
    (primary : ∀ a z, z ∈ site.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight
      site.reference (site.chart a) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₀ fee₀)) :
    let W : Fin 4 → QuarticWeight n M :=
      ![U.weight, second.output.weight, third.output.weight, fourth.output.weight]
    ∀ i a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing site.demand i)
        (W i) site.reference (site.chart a) z m (Real.sqrt site.amplitude)
        site.σ site.amplitude site.δ (K i) (fee i)) := by
  intro W i a z hz
  have hv : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  fin_cases i
  · exact (primary a z hz).map (fun w ↦ w.enlarge site.positive.le hv initial.1 initial.2)
  · have w := (second.weightPrices (fun no ↦ by omega) (fun no ↦ by omega) a z hz).some
    exact ⟨(w.lower_order (order 0)).enlarge site.positive.le hv (slot 0).1 (slot 0).2⟩
  · have w := (third.weightPrices (fun _ ↦ second.usesSource) (fun no ↦ by omega) a z hz).some
    exact ⟨(w.lower_order (order 1)).enlarge site.positive.le hv (slot 1).1 (slot 1).2⟩
  · have w := (fourth.weightPrices (fun _ ↦ second.usesSource) (fun _ ↦ third.usesSource) a z hz).some
    exact ⟨(w.lower_order (order 2)).enlarge site.positive.le hv (slot 2).1 (slot 2).2⟩

def nativeMaterialCharges (r : ℕ) (T : TerminalMaterialBlockPrices) (site : Site) (i : Fin 3) : ℝ × ℝ :=
  mixedChainPrices (q:=q) j β u site (nativeRates u T i).buffered
    (nativeStageRates (κ:=κ) (q:=q) j β u A windows r T i)
    (quarticFeedbackBase (T.nativeOrder r) (nativeGridFeedbackDepth n r) i)
    (nativeGridFeedbackDepth n r) (i.val+2) T.bills.primaryCount.coefficient

/-- The late windows induce exactly the entries bought for the three
stage outputs. This comparison uses only the given atlas and windows. -/
theorem nativeMaterialCharges_eq (r : ℕ) (T : TerminalMaterialBlockPrices)
    (site : Site) (atlas : site.atlas = A) (window : site.window = windows.window) (i : Fin 3) :
    let late := nativeMaterialCharges (κ:=κ) (q:=q) j β u A windows r T site i
    let K := nativeWeightMove (κ:=κ) (q:=q) j β u A windows r T
    let fee := nativeWeightError (κ:=κ) (q:=q) j β u A windows r T
    late.1 = (K i.succ : ℝ) ∧ late.2 = (fee i.succ : ℝ) := by
  intro late K fee
  have agreed : late = nativeStageCharges (κ:=κ) (q:=q) j β u A windows r T i :=
    mixedChainPrices_eq_early (q:=q) j β u A windows site atlas window (nativeRates u T i).buffered
      (nativeStageRates (κ:=κ) (q:=q) j β u A windows r T i)
      (quarticFeedbackBase (T.nativeOrder r) (nativeGridFeedbackDepth n r) i)
      (nativeGridFeedbackDepth n r) (i.val+2) T.bills.primaryCount.coefficient
  exact ⟨congrArg Prod.fst agreed, congrArg Prod.snd agreed⟩

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {B : PhysicalTransferBlocks A} {c : «ι» → CriticalEmbedding.E n} {s : {t : ℝ // 0 < t}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)} {μ : ℝ}
  {p : PhysicalIterationState (n:=n) (M:=M)}

/-- The original primary and the actual three priced stages give
individual prices for their four weights on the installed smoothed pair. -/
theorem nativeStageWeightPrices (r : ℕ) (T : TerminalMaterialBlockPrices)
    (gradeNext : (B.block (r+1)).grade = Checks.outputGrade (blockExponent (r+1)))
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (unit : μ ≤ 1)
    (phase : κ → M → ℝ) (wave : κ → ℝ) :
    let par := nativeSampling (κ:=κ) (q:=q) j β u A windows r T
    let base := physicalMixedSite A windows c s hs (B.block r) g F smooth μ hμ unit
      r par.β par.beta_pos.le par.fine_width p
      (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
    let site := base.withMaterialPhases phase wave
    let grade := quarticFeedbackBase (T.nativeOrder r) (nativeGridFeedbackDepth n r)
    let amount := nativeMaterialCharges (κ:=κ) (q:=q) j β u A windows r T site
    ∀ (U : Weight)
      (second : PaidQuarticStage site (grade 0) U U U 0 (amount 0))
      (third : PaidQuarticStage site (grade 1) U second.output U 1 (amount 1))
      (fourth : PaidQuarticStage site (grade 2) U second.output third.output 2 (amount 2)),
      (∀ a z, z ∈ site.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight site.reference
        (site.chart a) z (Checks.outputGrade (blockExponent (r+1))) (Real.sqrt p.amplitude)
        site.σ p.amplitude site.δ T.primaryMove T.primaryError)) →
      PricedQuarticWeights A c s hs B.block g F ((s:ℝ)*μ) r par.β p
        (nativeWeightMove (κ:=κ) (q:=q) j β u A windows r T)
        (nativeWeightError (κ:=κ) (q:=q) j β u A windows r T)
        ![U.weight,second.output.weight,third.output.weight,fourth.output.weight] := by
  intro par base site grade amount U second third fourth primary
  let K := nativeWeightMove (κ:=κ) (q:=q) j β u A windows r T
  let fee := nativeWeightError (κ:=κ) (q:=q) j β u A windows r T
  let output := Checks.outputGrade (blockExponent (r+1))
  have order (i : Fin 3) : output ≤ grade i :=
    (Nat.le_max_left output T.demand).trans (quarticFeedbackBase_ge _ _ _)
  have initial : T.primaryMove ≤ (K 0 : ℝ) ∧ T.primaryError ≤ (fee 0 : ℝ) :=
    ⟨le_max_right _ _, le_max_right _ _⟩
  have slots (i : Fin 3) : (amount i).1 ≤ (K i.succ : ℝ) ∧ (amount i).2 ≤ (fee i.succ : ℝ) := by
    have same := nativeMaterialCharges_eq (κ:=κ) (q:=q) j β u A windows r T site rfl rfl i
    exact ⟨same.1.le, same.2.le⟩
  have paid := prices_of_paid_stages site output grade amount K fee T.primaryMove T.primaryError
    order initial slots U second third fourth primary
  intro i a z hz
  rw [gradeNext]
  exact paid i a z hz

/-- Use either geometry on the selected fourth source or the actual
material factory. Both yield the three stages before the weight tuple
is formed. The amplitude, width, smoothing pair and block are unchanged. -/
theorem nativeWeightsOfTerminalMaterial
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (r : ℕ) (T : TerminalMaterialBlockPrices)
    (exp : (B.block r).ε = blockExponent r / 2048)
    (gradeNext : (B.block (r+1)).grade = Checks.outputGrade (blockExponent (r+1)))
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (unit : μ ≤ 1)
    (std : PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p)
    (small : p.amplitude ≤ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r T) :
    let par := nativeSampling (κ:=κ) (q:=q) j β u A windows r T
    let base := physicalMixedSite A windows c s hs (B.block r) g F smooth μ hμ unit
      r par.β par.beta_pos.le par.fine_width p
      (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
    (PhysicalIterationStandard.TerminalFourthSourceSupply (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
      (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
      (base:=base) (m:=T.nativeOrder r) std rfl exp small rfl carry
      (Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError ∨
    PhysicalIterationStandard.MaterialFactorySupply (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
      (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
      (base:=base) (m:=T.nativeOrder r) std
      (Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError) →
    ∃ W, PricedQuarticWeights A c s hs B.block g F ((s:ℝ)*μ) r par.β p
      (nativeWeightMove (κ:=κ) (q:=q) j β u A windows r T)
      (nativeWeightError (κ:=κ) (q:=q) j β u A windows r T) W := by
  intro par base supply
  have use := nativeStageWeightPrices (κ:=κ) (q:=q) j β u A windows
    (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p)
    r T gradeNext smooth hμ unit
  rcases supply with geometry | material
  · have ready := PhysicalIterationStandard.TerminalRunSupply.of_fourth_source_geometry
      (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
      (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
      (base:=base) (m:=T.nativeOrder r) (std:=std)
      (same:=rfl) (exp:=exp) (cap:=small) (width:=rfl) (carry:=carry) geometry
    obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
      PhysicalIterationStandard.TerminalRunSupply.paid (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
        (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
        (base:=base) (m:=T.nativeOrder r) (std:=std)
        (same:=rfl) (exp:=exp) (cap:=small) (width:=rfl) (carry:=carry) ready
    exact ⟨![U.weight,second.output.weight,third.output.weight,fourth.output.weight],
      use phase wave U second third fourth primary⟩
  · obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
      PhysicalIterationStandard.MaterialFactorySupply.paid (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
        (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
        (base:=base) (m:=T.nativeOrder r) (std:=std) rfl exp small rfl carry material
    exact ⟨![U.weight,second.output.weight,third.output.weight,fourth.output.weight],
      use phase wave U second third fourth primary⟩

#print axioms nativeWeightSums
#print axioms nativeWeightBlockPrices
#print axioms nativeMaterialCharges_eq
#print axioms nativeStageWeightPrices
#print axioms nativeWeightsOfTerminalMaterial

end CriticalEmbedding.Convergence.TerminalMaterialBlockPrices
end
