import CriticalEmbedding.Feedback.MeasuredGain
import CriticalEmbedding.Feedback.HistoryFreezing
import CriticalEmbedding.Feedback.AngularFreezing
import CriticalEmbedding.Feedback.CombinedReturn

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section RegisteredIntegralDepth
open Metric Installation.NativeAccelerationJets
open Filter
section RegisteredCombinedReturn
open Metric Filter Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms

section RegisteredPaidRetune

/-- The old tail costs at most a quarter of the final unit. The other
three quarters are available at the same entry threshold. -/
theorem registered_retune_reserve {stage : ℕ} {h₁ : ℝ}
    (hp : 0 < h₁) (one : h₁ ≤ 1) (smallEta : h₁^(blockExponent stage/2) < 1/2)
    (d : Pos) (smallD : (d:ℝ) ≤ 1) (trunc : ℕ) (ticket charge : ℕ → ℝ) :
    ((∑ k ∈ Finset.range trunc, (((d:ℝ)^2)^k * ticket k) * charge k) + h₁^(9/8:ℝ)) +
      1/2 + 1/4 ≤ (∑ k ∈ Finset.range trunc, |ticket k * charge k|) + 1 := by
  have tail : h₁^(9/8:ℝ) ≤ (1/2:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) smallEta.le 2)
    rw [← Real.rpow_mul_natCast hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp one
    push_cast
    linarith only [blockExponent_le stage]
  have head : (∑ k ∈ Finset.range trunc, (((d:ℝ)^2)^k * ticket k) * charge k) ≤
      ∑ k ∈ Finset.range trunc, |ticket k * charge k| := by
    apply Finset.sum_le_sum
    intro k _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (sq_nonneg _) k)).trans
      (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ d.property.le smallD)))
  linarith only [head,tail]

#print axioms registered_retune_reserve

set_option maxHeartbeats 20000000 in
/-- Recover the unrounded first receipt for the very same old solution.
The old iterates, live sets and entry test determine the tail price. -/
theorem ReachedGaussianPartition.registered_tight_old_aggregate
    (J q trunc : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w width : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (narrow : (d:ℝ) ≤ width) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀
      {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (cost : ℝ) (nn : 0 ≤ cost) (ticket charge : ℕ → ℝ) :
    let I₀ := E₀.registeredSheetIndex R step
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let a := (h₁^par.β)^2
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*h₁^(-(blockExponent stage/1024)))
    let loss := registeredTailLoss stage J par.β
    let bill := fun k : ℕ => (((d:ℝ)^2)^k * ticket k) * charge k
    let output := fun k : ℕ => if k = trunc then J else
      registeredIntegralDepth n q J (trunc-(k+1)) + q
    η < 1/2 →
    (∀ j i, WeightedJetBound J d (O i) (a • (seed j).chartRead i) cost) →
    ((width:ℝ)/(d:ℝ))^J * (active*(cost/a)) ≤ h₁^(-loss) →
    (∀ price : ℝ, price ≤ h₁^(-loss) → (η^trunc*2)*price ≤ h₁^(9/8:ℝ)) →
    ∀ (B : I₀ → ℝ) (response : I₀ → I₀ → ℝ) (u : I₀ → ℝ), (∀ i, 0 < B i) →
    (∀ i, ∑ j, |response i j| ≤ η*B i) →
    (∀ i, u i*B i = B i - ∑ j, u j*response i j) →
    let term := fun k : ℕ => ((registeredNeumannRow B response)^k) (fun _ => 1)
    (∀ k ≤ trunc, ∀ i, WeightedJetBound (output k) width (O i)
      (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) →
    ∀ i, WeightedJetBound J width (O i) ((E₀.registeredAggregateTarget R seed u).chartRead i)
      ((∑ k ∈ Finset.range trunc, bill k) + h₁^(9/8:ℝ)) := by
  intro I₀ O h₁ η a active loss bill output smallEta each limit spend B response u floor rows solve term iters
  have ep : 0 ≤ η := Real.rpow_nonneg site.positive.le _
  have lower (k : ℕ) (hk : k < trunc) : J ≤ output k := by
    dsimp only [output]
    rw [if_neg hk.ne]
    exact (registered_tail_depth n q J _).trans (Nat.le_add_right _ _)
  have head (k : ℕ) (hk : k < trunc) (i) : WeightedJetBound J width (O i)
      (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k) := by
    have bought := iters k hk.le i
    exact ⟨bought.1,fun l hl => bought.2 l (hl.trans (lower k hk))⟩
  have tail : ((width:ℝ)/(d:ℝ))^J * ((η^trunc*2)*(active*(cost/a))) ≤ h₁^(9/8:ℝ) := by
    rw [mul_left_comm _ (η^trunc*2)]
    exact spend _ limit
  obtain ⟨v,_,_,balanced,paid⟩ := E₀.registered_tail_read R J trunc par step d w width
    spacing narrow bumps count sheets seed off cost η nn ep smallEta each B response floor rows bill head tail
  have same : v = u := by
    have unique := registered_gain_displacement B floor response response u v
      (θ:=η) (by linarith only [smallEta]) rows solve balanced 0 (by intro i; simp)
    funext j
    apply sub_eq_zero.mp
    exact abs_nonpos_iff.mp (by simpa only [zero_div] using unique j)
  rw [same] at paid
  exact paid

#print axioms ReachedGaussianPartition.registered_tight_old_aggregate

/-- The width loss in the replacement is the one already tested by
the original tail threshold. -/
theorem registered_retune_tail_limit (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (J count : ℕ) (d width : Pos)
    (fine : (d:ℝ) = (width:ℝ)*site.amplitude^par.β)
    (K cost : ℝ) (kn : 0 ≤ K) (nn : 0 ≤ cost) :
    let C := (registeredReturnCount n M L count:ℝ)*9^n
    let cn : 0 ≤ C := by dsimp only [C]; positivity
    let h₁ := site.amplitude
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*h₁^(-(blockExponent stage/1024)))
    h₁ ≤ ((registered_tail_threshold stage J par.β C K cost cn kn nn).choose:ℝ) →
      ((width:ℝ)/(d:ℝ))^J * (active*(cost/(h₁^par.β)^2)) ≤ h₁^(-registeredTailLoss stage J par.β) := by
  intro C cn h₁ active entered
  obtain ⟨_,_,_,paid⟩ := (registered_tail_threshold stage J par.β C K cost cn kn nn).choose_spec
    h₁ site.positive site.small entered
  have ratio : (width:ℝ)/(d:ℝ) = 1/(h₁^par.β) := by
    have hp : 0 < h₁^par.β := Real.rpow_pos_of_pos site.positive _
    rw [fine]
    change (width:ℝ)/((width:ℝ)*h₁^par.β) = 1/(h₁^par.β)
    field_simp [width.property.ne',hp.ne']
  rw [ratio]
  simpa only [C,active,mul_assoc] using paid

#print axioms registered_retune_tail_limit

set_option maxHeartbeats 26000000 in
/-- Recover the live-set and normalized column prices directly from
the masked grid and the table entry bound at the old degree. -/
theorem ReachedGaussianPartition.registered_masked_retune_columns
    (order p J : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (signal : ℕ → ℝ) (value right mass entry : ℝ) (mp : 0 ≤ mass)
    (law : ∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass)
    (masses : ∀ (i : ↥E₀.labels) l, ((R i.val).packet.density l:ℝ) ≤ mass) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := registeredGaugeNodePrice J 1 (signal (J+1)) value right
    let cost := ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice * registeredNodeObserverPrice site J))
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let seed := fun j : I₀ => E₀.registeredNormalizedColumn R d (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    E₀.RegisteredMaskedGrid R order p C step atoms par band prim F →
    (step:ℝ) = (d:ℝ)*τ → (d:ℝ) ≤ 1 →
    (∀ i : I₀, |E₀.actualStrength R order p C i.1 (loc i).1 d (c i)| ≤ entry) →
    (∀ j, (seed j).registeredVanish R E₀ {x₀ | ¬ E₀.registeredFeedbackLive R step d par.β x₀ j}) ∧
    (∀ j i, WeightedJetBound J d (E₀.equation R i).domain (τ^2 • (seed j).chartRead i) cost) := by
  intro d τ F unitPrice cost I₀ loc c frozen seed masked spacing smallD bound
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have one : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have narrow : (step:ℝ) ≤ d := spacing.le.trans (mul_le_of_le_one_right d.property.le one)
  have price : τ^2 * F J ≤ unitPrice := by
    dsimp only [F,unitPrice,registeredGaugeNodePrice]
    rw [one_pow,div_one,mul_div_cancel₀ _ (pow_ne_zero _ tp.ne')] <;> exact le_rfl
  refine ⟨E₀.registered_room_masked_off R order p C step atoms par band prim F masked,?_⟩
  intro j i
  exact E₀.registered_tail_column R order p C step atoms par band prim F masked J (τ^2)
    unitPrice mass entry (pow_pos tp _) (registeredGaugeNodePrice_nonneg _ _ _ _ _)
    mp law masses (registeredGaugeNodePrice_nonneg _ _ _ _ _) price j narrow smallD (bound j) i

#print axioms ReachedGaussianPartition.registered_masked_retune_columns

set_option maxHeartbeats 42000000 in
/-- Both angular elections already paid the same fine-grid column and tail
tests. Use the purchased gains and iterates to retain the unused part of
the last unit, independently of the demand for additional spatial rows. -/
theorem ReachedGaussianPartition.registered_masked_old_reserve
    (order p J q trunc : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (signal : ℕ → ℝ) (value right mass entry : ℝ) (ticket charge : ℕ → ℝ)
    (mp : 0 ≤ mass) (law : ∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass)
    (masses : ∀ (i : ↥E₀.labels) l, ((R i.val).packet.density l:ℝ) ≤ mass)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (K : ℝ) (kn : 0 ≤ K) :
    let h₁ := site.amplitude
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let d : Pos := ⟨Real.sqrt (h₁^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let width : Pos := ⟨Real.sqrt (h₁^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := h₁^par.β
    let η := h₁^(blockExponent stage/2)
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let cost := ‖integerFeedbackStressRead tensor‖ * (mass * (mass * |entry| *
      registeredGaugeNodePrice J 1 (signal (J+1)) value right * registeredNodeObserverPrice site J))
    let C := (registeredReturnCount n M L count:ℝ)*9^n
    let cn : 0 ≤ C := by dsimp only [C]; positivity
    let cp : 0 ≤ cost := mul_nonneg (norm_nonneg _) (mul_nonneg mp
      (mul_nonneg (mul_nonneg (mul_nonneg mp (abs_nonneg _))
        (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (registered_node_observer_nonneg site J)))
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 d (c i)
    let seed := fun j : I₀ => E₀.registeredNormalizedColumn R d (atoms j.1 j.2)
      (E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2) (prim j.1 j.2)
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let output := fun k : ℕ => if k = trunc then J else
      registeredIntegralDepth n q J (trunc-(k+1)) + q
    let bill := fun k : ℕ => (((d:ℝ)^2)^k * ticket k) * charge k
    let total := (∑ k ∈ Finset.range trunc, |ticket k * charge k|) + 1
    E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F →
    (step:ℝ) = (d:ℝ)*τ → (width:ℝ) ≤ 1 →
    h₁ ≤ ((registered_tail_threshold stage J par.β C K cost cn kn cp).choose:ℝ) →
    (∀ price : ℝ, price ≤ h₁^(-registeredTailLoss stage J par.β) →
      (η^trunc*2)*price ≤ h₁^(9/8:ℝ)) →
    η < 1/2 → (∀ j, 1/2 ≤ B j ∧ |B j| ≤ entry) →
    ∀ (response : I₀ → I₀ → ℝ) (u : I₀ → ℝ),
    (∀ i, ∑ j, |response i j| ≤ η*B i) →
    (∀ i, u i*B i = B i - ∑ j, u j*response i j) →
    let term := fun k : ℕ => ((registeredNeumannRow B response)^k) (fun _ => 1)
    (∀ k ≤ trunc, ∀ i, WeightedJetBound (output k) width (O i)
      (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) →
    ∀ i, WeightedJetBound J width (O i) ((E₀.registeredAggregateTarget R seed u).chartRead i)
      (total - 3/4) := by
  intro h₁ x band d width τ η F cost C cn cp I₀ loc c B seed O output bill total
    masked spacing one entered collectTail es bounds response u rows solve term iters
  have ratio : (d:ℝ) = (width:ℝ)*τ := by
    dsimp only [d,width,x,τ,h₁]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
    congr 1
    ring
  have fine : (d:ℝ) ≤ width := by
    rw [ratio]
    exact mul_le_of_le_one_right width.property.le
      (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
  have smallD := fine.trans one
  have limit := registered_retune_tail_limit site par J count d width ratio K cost kn cp entered
  have cols := E₀.registered_masked_retune_columns R order p J scalar step atoms par band
    prim signal value right mass entry mp law masses masked spacing smallD (fun j => (bounds j).2)
  have raw := E₀.registered_tight_old_aggregate R J q trunc par step d w width spacing fine
    bumps count sheets seed cols.1 cost cp ticket charge es cols.2 limit collectTail B response u
    (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (bounds j).1) rows solve iters
  have margin := registered_retune_reserve (stage:=stage) site.positive site.small es d smallD
    trunc ticket charge
  have splitMargin (a b : ℝ) (bound : a+1/2+1/4 ≤ b) : a ≤ b-3/4 := by
    linarith only [bound]
  have fit : (∑ k ∈ Finset.range trunc, bill k) + h₁^(9/8:ℝ) ≤ total - 3/4 :=
    splitMargin _ _ margin
  intro i
  exact ⟨(raw i).1.trans fit,fun j hj y hy => ((raw i).2 j hj y hy).trans fit⟩

#print axioms ReachedGaussianPartition.registered_masked_old_reserve

end RegisteredPaidRetune

section RegisteredSignedShift

set_option maxHeartbeats 26000000 in
/-- Apply the same observer history table to the single signed change.
There is no separate assumption on the response, its derivatives, or
the number of changed labels. The input jet is the actual aggregate
jet used in the mean estimate. -/
theorem ReachedGaussianPartition.registered_rebalance_history
    (T : ReachedGaussianTarget R E₀) (order q J : ℕ) (fit : q ≤ J)
    (initial factor target : ℝ) (factorNN : 0 ≤ factor) (charge : factor*target ≤ initial)
    (d w v : Pos) (narrow : (d:ℝ) ≤ v) (within : (v:ℝ) ≤ w) (one : (v:ℝ) ≤ 1)
    (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun k => (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
      site.window (fun l => (site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price := materialFeedbackPrice initial mass reader sheet tensorFee 0 J
    let fee := fun m : Fin (q+1) => sheet (J-m.val)*max ‖(0:ℝ)‖ (price m.val)
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ M₀) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let p := (R i.val).packet.templateRaw (slots i) z a
      ∃ t, γ ≤ inner ℝ (p.2.1 (p.1 t)) u) →
    (∀ i, WeightedJetBound J v (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) K, K ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice J v K joint) →
    (∀ i, WeightedJetBound J v (O i) (T.chartRead i) target) →
    ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) z, z ∈ O i →
      factor * | -((d:ℝ)^2 * ∑ m : Fin (q+1), (T.registeredWeightedStage R E₀ order d m.val).densityRead
        R E₀ order 1 0 i a z)| ≤
        (d:ℝ)^2 * ∑ m : Fin (q+1), |fee m| := by
  intro O A ampFee sheet tensorFee reader price fee angular masses full «hull» ordinary gaussian paid
  let seed := fun _ : Fin 1 => T
  let unit := fun _ : Fin 1 => factor
  have start (i) : WeightedJetBound J v (O i)
      (fun z => ∑ j, unit j • (seed j).chartRead i z) initial := by
    have raw : ForcingJet J v (O i) (O i) (T.chartRead i) target :=
      ⟨(T.smooth i).contDiffOn,(T.smooth i).contDiffOn.of_le (by simp),paid i⟩
    have scaled := ForcingJet.scale (E₀.equation R i).openDomain Subset.rfl factor raw
    rw [abs_of_nonneg factorNN] at scaled
    simpa only [unit,seed,Fin.sum_univ_one] using (scaled.increase charge).budget.2
  have jets := E₀.registered_history_price R seed unit order J initial w v within one bumps
    site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number
    cut damping angular masses full «hull» ordinary gaussian start
  intro i a z hz
  rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm factor]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← abs_of_nonneg factorNN,← abs_mul,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _
  let x := (T.registeredSignedStage R E₀ order m.val).densityRead R E₀ order 1 0 i a z
  have raw := ((jets m.val ((Nat.le_of_lt_succ m.isLt).trans fit) i).2 a).budget.2.2
    0 (Nat.zero_le _) z hz
  have term : |(v:ℝ)^m.val*(factor*x)| ≤ fee m := by
    simpa only [unit,seed,x,fee,pow_zero,one_mul,Fin.sum_univ_one,norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] using raw
  rw [T.registered_weighted_density R E₀,mul_left_comm factor]
  change |(d:ℝ)^m.val * (factor*x)| ≤ _
  refine le_trans ?_ (term.trans (le_abs_self _))
  simp only [abs_mul,abs_of_nonneg (pow_nonneg d.property.le _),
    abs_of_nonneg (pow_nonneg v.property.le _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le narrow _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

#print axioms ReachedGaussianPartition.registered_rebalance_history

/-- This is the direct reserve test, before replacing the actual
amplification by a negative power of h. No factor h⁻¹ is introduced. -/
theorem registered_rebalance_quarter {I : Type*} (B signed : I → ℝ)
    (floor : ∀ i, 1/2 ≤ B i) (d : Pos) (fee : ℝ) (feeNN : 0 ≤ fee)
    (signedPrice : ∀ i, |signed i| ≤ (d:ℝ)^2 * fee)
    {wide base θ : ℝ} (small : θ < 1/2) (positive : 0 ≤ wide * base)
    (test : ((d:ℝ)^2 * fee) * (wide * base) ≤ 1/16) :
    ∃ ε : ℝ, 0 ≤ ε ∧ (∀ i, |signed i| ≤ ε * B i) ∧
      wide * ((ε / (1-θ)) * base) ≤ 1/4 := by
  let P := (d:ℝ)^2 * fee
  have nn : 0 ≤ P := mul_nonneg (sq_nonneg _) feeNN
  refine ⟨2*P,mul_nonneg (by norm_num) nn,?_,?_⟩
  · intro i
    exact (signedPrice i).trans (by
      calc
        P = 2*P*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (floor i) (by positivity))
  have amount : 2*P/(1-θ) ≤ 4*P := by
    rw [div_le_iff₀ (by linarith only [small] : 0 < 1-θ)]
    calc
      2*P = 4*P*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [small]) (by positivity)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_right amount positive).trans ?_
  change P * (wide * base) ≤ 1/16 at test
  rw [mul_assoc]
  linarith only [test]

#print axioms registered_rebalance_quarter

end RegisteredSignedShift

section RegisteredSignedReserve

/-- The old threshold uses column q as its table input and column
last for the movement. These two prices need not agree. -/
theorem registered_rebalance_allowance {η wide input cost : ℝ}
    (ep : 0 < η) (wp : 0 < wide) (ni : 0 ≤ input) (nn : 0 ≤ cost) :
    let factor := 8*η*wide*cost
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (input/factor)
    0 ≤ target ∧ target ≤ 1/2 ∧ factor*target ≤ input := by
  intro factor target
  have fn : 0 ≤ factor := by dsimp only [factor]; positivity
  by_cases h : factor = 0
  · dsimp only [target]
    rw [if_pos h,h,zero_mul]
    exact ⟨by norm_num,le_rfl,ni⟩
  have pos := lt_of_le_of_ne fn (Ne.symm h)
  dsimp only [target]
  rw [if_neg h]
  refine ⟨le_min (by norm_num) (div_nonneg ni fn),min_le_left _ _,?_⟩
  rw [mul_comm factor]
  exact (le_div_iff₀ pos).mp (min_le_right _ _)

/-- The tail table is used at its original input cost, order q and
coarser width v. Its entry test is evaluated at B = 1/2. This suffices
even if the cost is zero or the grid is empty. -/
theorem registered_rebalance_spend {I : Type*} [Fintype I] (B signed : I → ℝ)
    (floor : ∀ i, 1/2 ≤ B i) (d v : Pos) {τ active cost η wide K θ : ℝ}
    (fine : (d:ℝ) = (v:ℝ)*τ) (tp : 0 < τ)
    (ac : 0 ≤ active) (nn : 0 ≤ cost) (ep : 0 < η) (wp : 0 < wide)
    (small : θ < 1/2)
    (entry : active * ((v:ℝ)^2 * K) ≤ η * (1/2))
    (history : ∀ i, (8*η*wide*cost)*|signed i| ≤ (d:ℝ)^2 * K) :
    ∃ ε : ℝ, 0 ≤ ε ∧ (∀ i, |signed i| ≤ ε * B i) ∧
      wide * ((ε / (1-θ)) * (active*(cost/τ^2))) ≤ 1/4 := by
  classical
  by_cases live : Nonempty I
  · obtain ⟨k⟩ := live
    obtain ⟨p,_,upper⟩ := Finset.exists_max_image (Finset.univ : Finset I)
      (fun i => |signed i|) ⟨k,Finset.mem_univ k⟩
    let one : Pos := ⟨1,one_pos⟩
    have nonneg : 0 ≤ wide * (active*(cost/τ^2)) := by positivity
    have priced (i : I) : |signed i| ≤ (one:ℝ)^2 * |signed p| := by
      change |signed i| ≤ (1:ℝ)^2 * |signed p|
      rw [one_pow,one_mul]
      exact upper i (Finset.mem_univ i)
    refine registered_rebalance_quarter B signed floor one |signed p| (abs_nonneg _) priced small nonneg ?_
    · change (1:ℝ)^2 * |signed p| * (wide * (active * (cost/τ^2))) ≤ 1/16
      rw [one_pow,one_mul]
      have hp : 0 < 16*η*τ^2 := by positivity
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        _ = (2*active)*((8*η*wide*cost)*|signed p|) := by field_simp [tp.ne'] <;> ring
        _ ≤ (2*active)*((d:ℝ)^2*K) := mul_le_mul_of_nonneg_left (history p) (by positivity)
        _ = (2*τ^2)*(active*((v:ℝ)^2*K)) := by rw [fine]; ring
        _ ≤ (2*τ^2)*(η*(1/2)) := mul_le_mul_of_nonneg_left entry (by positivity)
        _ = _ := by ring
  · refine ⟨0,le_rfl,fun i => (live ⟨i⟩).elim,?_⟩
    norm_num

#print axioms registered_rebalance_allowance
#print axioms registered_rebalance_spend

end RegisteredSignedReserve

section RegisteredMeasuredShift

set_option maxHeartbeats 11000000 in
/-- The actual room reading may be differentiated at every order in the
open room. Its extension is only used to bound the supremum from above. -/
theorem ReachedGaussianPartition.registered_shift_window_iff
    (T : ReachedGaussianTarget R E₀) (i : ↥E₀.labels) (d v : Pos) (m : ℕ)
    (F : X → StrongDual ℝ S) (fee : ℝ) :
    let O := (E₀.equation R i).domain
    EqOn F ((d:ℝ)^2 • T.chartRead i) O →
    (registeredWindowCost m v O F ≤ (d:ℝ)^2 * fee ↔
      WeightedJetBound m v O (T.chartRead i) fee) := by
  intro O eq
  have pos := pow_pos d.property 2
  have read (k : ℕ) (z : X) (hz : z ∈ O) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k F z‖ =
        (d:ℝ)^2*((v:ℝ)^k*‖iteratedFDeriv ℝ k (T.chartRead i) z‖) := by
    have reg : ContDiffAt ℝ k (T.chartRead i) z :=
      (T.smooth i).contDiffAt.of_le (by simp)
    have germ := eq.eventuallyEq_of_mem ((E₀.equation R i).openDomain.mem_nhds hz)
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_smul_apply' reg,
      norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_left_comm]
  let prices := insert 0 {t : ℝ | ∃ k ≤ m, ∃ z ∈ O, t = (v:ℝ)^k*‖iteratedFDeriv ℝ k F z‖}
  have zero : (0:ℝ) ∈ prices := Set.mem_insert _ _
  have upper (K : ℝ) (paid : WeightedJetBound m v O (T.chartRead i) K) :
      ∀ t ∈ prices, t ≤ (d:ℝ)^2*K := by
    intro t ht
    rcases ht with rfl | ⟨k,hk,z,hz,rfl⟩
    · exact mul_nonneg pos.le paid.1
    rw [read k z hz]
    exact mul_le_mul_of_nonneg_left (paid.2 k hk z hz) pos.le
  change sSup prices ≤ (d:ℝ)^2*fee ↔ _
  refine ⟨?_,fun paid => csSup_le ⟨0,zero⟩ (upper fee paid)⟩
  intro bound
  have compact : IsCompact (closure O) := by
    change IsCompact (closure (Metric.ball (R i.val).center (R i.val).radius))
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have raw := (registered_window_jet m v (closure O) univ (T.chartRead i)
    compact isOpen_univ (subset_univ _) (T.smooth i).contDiffOn).1.budget.2
  have paid : WeightedJetBound m v O (T.chartRead i)
      (registeredWindowCost m v (closure O) (T.chartRead i)) :=
    ⟨raw.1,fun k hk z hz => raw.2 k hk z (subset_closure hz)⟩
  have bdd : BddAbove prices := by
    refine ⟨(d:ℝ)^2 * registeredWindowCost m v (closure O) (T.chartRead i),?_⟩
    intro t ht
    exact upper _ paid t ht
  refine ⟨?_,?_⟩
  · apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_zero]
    exact (le_csSup bdd zero).trans bound
  intro k hk z hz
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← read k z hz]
  exact (le_csSup bdd (show (v:ℝ)^k*‖iteratedFDeriv ℝ k F z‖ ∈ prices from
    Or.inr ⟨k,hk,z,hz,rfl⟩)).trans bound

#print axioms ReachedGaussianPartition.registered_shift_window_iff

/-- First sum the physical differences at the old gains. Apply the
receiving stress functional only after summing, with no frozen primary
and no inverse width in this definition. -/
def ReachedGaussianPartition.registeredShiftRead
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (i : ↥E₀.labels) (z : X) : StrongDual ℝ S :=
  let e := site.chart (owner i.val)
  integerFeedbackStressRead (E₀.equation R i).stress
    (∑ j : E₀.registeredSheetIndex R step, u j •
      ((atoms j.1 j.2).diagonal (F j.1 j.2) e z - (atoms j.1 j.2).diagonal (G j.1 j.2) e z))

set_option maxHeartbeats 18000000 in
/-- This criterion is exact for every derivative order, including q
and the actual last order. No off-room equality is asserted. -/
theorem ReachedGaussianPartition.registered_shift_read_iff
    (order : ℕ) (step d v : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (i : ↥E₀.labels) (m : ℕ) (fee : ℝ) :
    let O := (E₀.equation R i).domain
    let seed := fun j : E₀.registeredSheetIndex R step => E₀.registeredNormalizedColumn R d
      (atoms j.1 j.2) (F j.1 j.2) (G j.1 j.2)
    let T := E₀.registeredAggregateTarget R seed u
    registeredWindowCost m v O (E₀.registeredShiftRead R order step atoms F G u i)
      ≤ (d:ℝ)^2*fee ↔ WeightedJetBound m v O (T.chartRead i) fee := by
  intro O seed T
  apply E₀.registered_shift_window_iff R T i d v m _ fee
  intro z hz
  let e := site.chart (owner i.val)
  let read := integerFeedbackStressRead (E₀.equation R i).stress
  let gram := fun j : E₀.registeredSheetIndex R step =>
    (atoms j.1 j.2).diagonal (F j.1 j.2) e z - (atoms j.1 j.2).diagonal (G j.1 j.2) e z
  have each (j) : (d:ℝ)^2 • (seed j).chartRead i z = read (gram j) := by
    rw [(seed j).same i hz,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,
      Function.comp_apply]
    dsimp only [seed]
    rw [E₀.registered_normalized_read R,Pi.smul_apply,Pi.sub_apply,map_smul,
      smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 d.property.ne'),one_smul]
    <;> rfl
  change read (∑ j, u j • gram j) = (d:ℝ)^2 • ∑ j, u j • (seed j).chartRead i z
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_comm ((d:ℝ)^2) (u j),each]

#print axioms ReachedGaussianPartition.registered_shift_read_iff

end RegisteredMeasuredShift

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_tail_row_live
    (order q : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d v : Pos) (fine : (d:ℝ) = (v:ℝ)*site.amplitude^par.β)
    (Live : E₀.registeredSheetIndex R step → Set M)
    (closed : ∀ j, IsClosed (Live j)) (active : ℝ)
    (counted : ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤ active)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ (Live j)ᶜ)
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun l : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R l.1 step)).symm l.2
    let c := fun l : I₀ => physicalLatticeSite (step:ℝ) (loc l).2.val
    let den := fun j m (i : I₀) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    let a := (site.amplitude^par.β)^2
    (∀ j (m : Fin (q+1)) (i : I₀), (d:ℝ)^m.val * |a * den j m.val i| ≤ K m) →
    ∀ i, ∑ j, |response i j| ≤ active * ((v:ℝ)^2 * ∑ m, K m) := by
  classical
  intro I₀ loc c den response a bound i
  let point := (site.chart (owner i.1.val)).symm (c i)
  let live := fun j => point ∈ Live j
  let fee := (v:ℝ)^2 * ∑ m, K m
  have room : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  have each (j : I₀) : |response i j| ≤ if live j then fee else 0 := by
    by_cases hit : live j
    · rw [if_pos hit]
      dsimp only [response,registeredSignedResponse,fee]
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_neg]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound j m i) (sq_nonneg _))
      rw [abs_mul,abs_of_nonneg (pow_nonneg d.property.le _),abs_mul,
        abs_of_nonneg (show 0 ≤ a from sq_nonneg _),show (d:ℝ)^2 = (v:ℝ)^2*a by
          rw [fine,mul_pow] <;> rfl]
      exact le_of_eq (by ring)
    · let Z := Live j
      have dead (m : ℕ) : den j m i = 0 :=
        ((seed j).registeredSignedStage R E₀ order m).registered_density_off R E₀ order Zᶜ
          ((seed j).registered_stage_off R E₀ order Zᶜ
            (closed j).isOpen_compl (off j) m) i.1 (loc i).1 room hit
      simp only [if_neg hit,response,registeredSignedResponse,dead,mul_zero,Finset.sum_const_zero,
        neg_zero,abs_zero,le_refl]
  refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (counted point)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun m _ => nn m))

#print axioms ReachedGaussianPartition.registered_tail_row_live

set_option maxHeartbeats 40000000 in
theorem ReachedGaussianPartition.registered_tail_history_live

    (order q budget : ℕ) (enough : q ≤ budget) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d : Pos) (cost : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)

    let price := materialFeedbackPrice cost mass reader sheet tensorFee 0 q
    let K := fun m : Fin (q+1) => |sheet (q-m.val)*max ‖(0:ℝ)‖ (price m.val)|
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    let field := fun j m (i : I₀) => row j m i.1 (loc i).1
    let den := fun j m i => field j m i (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →

    (d:ℝ) = (v:ℝ)*site.amplitude^par.β →
    ∀ Live : E₀.registeredSheetIndex R step → Set M, (∀ j, IsClosed (Live j)) →
    ∀ active : ℝ, (∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤ active) →
    (∀ j, (seed j).registeredVanish R E₀ (Live j)ᶜ) →
    (∀ j i, WeightedJetBound q d (O i) ((site.amplitude^par.β)^2 • (seed j).chartRead i) cost) →
    ∀ i, ∑ j, |response i j| ≤
      active *
        ((v:ℝ)^2 * ∑ m, K m) := by
  classical
  intro O A ampFee sheet tensorFee reader price K I₀ loc c row field den response narrow angular masses
    full «hull» ordinary gaussian fine Live closed active counted off each
  apply E₀.registered_tail_row_live R order q par step d v fine Live closed active counted seed off K
    (fun _ => abs_nonneg _)
  intro j m i
  let a := (site.amplitude^par.β)^2
  let coeff := fun l : I₀ => if l = j then a else 0
  have input (u) : WeightedJetBound q d (O u)
      (fun z => ∑ l, coeff l • (seed l).chartRead u z) cost := by
    have eq : (fun z => ∑ l, coeff l • (seed l).chartRead u z) = a • (seed j).chartRead u := by
      funext z
      rw [Finset.sum_eq_single j]
      · simp only [coeff,if_true,Pi.smul_apply]
      · intro l _ h
        rw [show coeff l = 0 from if_neg h,zero_smul]
      · simp
    rw [eq]
    exact each j u
  have ordinary' (u) : WeightedJetBound q d (O u) ((R u.val).packet.templateRaw (slots u)) slow :=
    registered_integral_reduce enough (narrow.trans within) (ordinary u)
  have gaussian' (u : ↥E₀.labels) (Z) (hz : Z ⊆ (R u.val).packet.window) :
      (R u.val).packet.JointCoefficientPrice q d Z joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ W k l coeff₀ germ b
    exact registered_integral_reduce enough (narrow.trans within) (gaussian u Z hz k l coeff₀ germ b)
  have jets := E₀.registered_history_price R seed coeff order q cost w d (narrow.trans within)
    (narrow.trans one) bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping angular masses full «hull» ordinary' gaussian' input
  have mem : c i ∈ O i.1 :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  have h := ((jets m.val (Nat.le_of_lt_succ m.isLt) i.1).2 (loc i).1).budget.2.2
    0 (Nat.zero_le _) (c i) mem
  dsimp only [K]
  refine le_trans ?_ (le_abs_self _)
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  rw [Finset.sum_eq_single j] at h
  · rw [show coeff j = a from if_pos rfl,abs_mul,abs_of_nonneg (pow_nonneg d.property.le _)] at h
    exact h
  · intro l _ hl
    rw [show coeff l = 0 from if_neg hl,zero_mul]
  · simp

#print axioms ReachedGaussianPartition.registered_tail_history_live

set_option maxHeartbeats 28000000 in
/-- The normalized fine columns are purchased at width d after
multiplication by the square of the mesh ratio. Count only the active
new columns. The width loss and the division by the mesh square apply
only to the displaced gains. -/
theorem ReachedGaussianPartition.registered_aggregate_retune_live
    (J : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d width : Pos) (narrow : (d:ℝ) ≤ width)
    (Live : E₀.registeredSheetIndex R step → Set M)
    (closed : ∀ j, IsClosed (Live j)) (active : ℝ)
    (counted : ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤ active)
    (seed fresh : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (u v : E₀.registeredSheetIndex R step → ℝ)
    (off : ∀ j, (fresh j).registeredVanish R E₀
      (Live j)ᶜ)
    {total changeFee gap cost : ℝ} (gp : 0 ≤ gap) (nn : 0 ≤ cost)
    (smallGain : ∀ j, |v j-u j| ≤ gap) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := E₀.registeredAggregateTarget R seed u
    let B := E₀.registeredAggregateTarget R fresh v
    let a := (site.amplitude^par.β)^2
    let gainFee := ((width:ℝ)/(d:ℝ))^J * (gap*(active*(cost/a)))
    (∀ i, WeightedJetBound J width (O i) (A.chartRead i) total) →
    (∀ i, WeightedJetBound J width (O i)
      (fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) changeFee) →
    (∀ j i, WeightedJetBound J d (O i) (a • (fresh j).chartRead i) cost) →
    ∀ i, WeightedJetBound J width (O i) (B.chartRead i - A.chartRead i) (changeFee+gainFee) ∧
      WeightedJetBound J width (O i) (B.chartRead i) (total+changeFee+gainFee) := by
  classical
  intro O A B a gainFee paid changed each i
  refine E₀.registered_aggregate_shift R seed fresh u v J width i (gainFee:=gainFee) (paid i) (changed i) ?_
  let ob := site.chart (owner i.val)
  let f := fun j => (fresh j).chartRead i
  let live := fun (z : X) j => ob.symm z ∈ Live j
  have op : IsOpen (O i) := (E₀.equation R i).openDomain
  have ap : 0 < a := pow_pos (Real.rpow_pos_of_pos site.positive _) _
  have an : 0 ≤ active := (Nat.cast_nonneg _).trans (counted i.val)
  have fine := registered_tail_sum f (fun j => (fresh j).smooth i) live J d (O i) a cost active
    ap nn an (fun j => each j i)
    (fun z _ => counted (ob.symm z))
    (by
      intro z hz j dead
      have mem : z ∈ ob.target := (E₀.equation R i).inside hz
      let Z := Live j
      have gone : ∀ᶠ y in 𝓝 z, ob.symm y ∈ Zᶜ :=
        (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds mem)).preimage_mem_nhds
          ((closed j).isOpen_compl.mem_nhds dead)
      filter_upwards [gone,op.mem_nhds hz] with y hy hy'
      have eq := (fresh j).same i hy'
      rw [(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,
        off j (owner i.val) y ((E₀.equation R i).inside hy') hy,map_zero] at eq
      exact eq)
    (fun j => v j-u j) gap gp smallGain
  exact weighted_jet_scale_comparison _ (O i) d width J fine
    ((one_le_div d.property).mpr narrow) (by rw [div_mul_cancel₀ _ d.property.ne'])

#print axioms ReachedGaussianPartition.registered_aggregate_retune_live

section RegisteredMeasuredColumns

/-- Read the true column, with no Gaussian gauge data required for the new fields. -/
def ReachedGaussianPartition.RegisteredMeasuredColumnsOn
    (order : ℕ) (step width : Pos) (β : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (Live : E₀.registeredSheetIndex R step → Set M)
    (m : ℕ) (C : ℝ) : Prop :=
  let τ := site.amplitude^β
  ∀ j : E₀.registeredSheetIndex R step,
    let Q := atoms j.1 j.2
    let D := fun o => Q.diagonal (F j.1 j.2) (site.chart o) - Q.diagonal (G j.1 j.2) (site.chart o)
    (∀ o z, z ∈ (site.chart o).target →
      (site.chart o).symm z ∉ Live j → D o z = 0) ∧
    ∀ i : ↥E₀.labels,
      registeredWindowCost m width (E₀.equation R i).domain
        (fun z => integerFeedbackStressRead (E₀.equation R i).stress (D (owner i.val) z)) ≤
          (width:ℝ)^2*(C/τ^2)

def ReachedGaussianPartition.RegisteredMeasuredColumns
    (order : ℕ) (step width : Pos) (β : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (m : ℕ) (C : ℝ) : Prop :=
  E₀.RegisteredMeasuredColumnsOn R order step width β atoms F G
    (fun j => {z | E₀.registeredFeedbackLive R step width β z j}) m C

set_option maxHeartbeats 26000000 in
theorem ReachedGaussianPartition.registered_measured_columns_on
    (order : ℕ) (step width : Pos) (β : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (Live : E₀.registeredSheetIndex R step → Set M)
    (m : ℕ) (C : ℝ)
    (tests : E₀.RegisteredMeasuredColumnsOn R order step width β atoms F G Live m C) :
    let τ := site.amplitude^β
    let seed := fun j : E₀.registeredSheetIndex R step =>
      E₀.registeredNormalizedColumn R width (atoms j.1 j.2) (F j.1 j.2) (G j.1 j.2)
    (∀ j, (seed j).registeredVanish R E₀ (Live j)ᶜ) ∧
    (∀ j i, WeightedJetBound m width (E₀.equation R i).domain (τ^2 • (seed j).chartRead i) C) := by
  intro τ seed
  have tp : 0 < τ^2 := pow_pos (Real.rpow_pos_of_pos site.positive β) _
  refine ⟨?_,?_⟩
  · intro j o z hz off
    dsimp only [seed]
    rw [E₀.registered_normalized_read R,Pi.smul_apply,(tests j).1 o z hz off,smul_zero]
  intro j i
  let O := (E₀.equation R i).domain
  let e := site.chart (owner i.val)
  let D := (atoms j.1 j.2).diagonal (F j.1 j.2) e - (atoms j.1 j.2).diagonal (G j.1 j.2) e
  let read := integerFeedbackStressRead (E₀.equation R i).stress
  have eq : EqOn (fun z => read (D z)) ((width:ℝ)^2 • (seed j).chartRead i) O := by
    intro z hz
    rw [Pi.smul_apply,(seed j).same i hz,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,
      Function.comp_apply]
    dsimp only [seed]
    rw [E₀.registered_normalized_read R,Pi.smul_apply,map_smul,smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 width.property.ne'),one_smul] <;> rfl
  have paid := (E₀.registered_shift_window_iff R (seed j) i width width m _ (C/τ^2) eq).mp
    ((tests j).2 i)
  have raw : ForcingJet m width O O ((seed j).chartRead i) (C/τ^2) :=
    ⟨((seed j).smooth i).contDiffOn,((seed j).smooth i).contDiffOn.of_le (by simp),paid⟩
  have scaled := ForcingJet.scale (E₀.equation R i).openDomain Subset.rfl (τ^2) raw
  rw [abs_of_pos tp,mul_div_cancel₀ _ tp.ne'] at scaled
  exact scaled.budget.2

#print axioms ReachedGaussianPartition.registered_measured_columns_on

set_option maxHeartbeats 26000000 in
theorem ReachedGaussianPartition.registered_measured_columns
    (order : ℕ) (step width : Pos) (β : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (m : ℕ) (C : ℝ)
    (tests : E₀.RegisteredMeasuredColumns R order step width β atoms F G m C) :
    let τ := site.amplitude^β
    let seed := fun j : E₀.registeredSheetIndex R step =>
      E₀.registeredNormalizedColumn R width (atoms j.1 j.2) (F j.1 j.2) (G j.1 j.2)
    (∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step width β x j}) ∧
    (∀ j i, WeightedJetBound m width (E₀.equation R i).domain (τ^2 • (seed j).chartRead i) C) := by
  exact E₀.registered_measured_columns_on R order step width β atoms F G
    (fun j => {z | E₀.registeredFeedbackLive R step width β z j}) m C tests

#print axioms ReachedGaussianPartition.registered_measured_columns


/-- A fixed reserve for the true coarse palette. No mesh, column count,
amplitude or pointwise occupancy enters the threshold. -/
theorem registered_spatial_union_loss {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    (n:ℝ)*2*par.β < blockExponent stage/1024 := by
  have det := par.determinant_loss
  unfold physicalFeedbackMargin at det
  linarith only [det,par.eta_pos,blockExponent_pos stage]

#print axioms registered_spatial_union_loss

set_option maxHeartbeats 8000000 in
theorem registered_union_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (B σ : ℝ) (bn : 0 ≤ B) (room : σ < blockExponent stage/1024) :
    ∃ cap : Pos, ∀ a : ℝ, 0 < a → a ≤ 1 → a ≤ (cap:ℝ) →
      ∀ N : ℝ, 1 ≤ N → ∀ cost loss : ℝ, 0 ≤ cost → cost ≤ B → loss ≤ σ →
        N*(2*((2:ℝ≥0):ℝ)*a^(-(par.β+par.β))+5)^n + cost*a^(-loss) ≤
          N*(9^n*a^(-(blockExponent stage/1024))) := by
  let e := blockExponent stage/1024
  let μ := max ((n:ℝ)*2*par.β) σ
  let gap := e-μ
  have gp : 0 < gap := sub_pos.mpr (max_lt (registered_spatial_union_loss par) room)
  have pn : 0 ≤ 1+B := by positivity
  have gate := fixedSourceThreshold_spec pn gp (by norm_num : (0:ℝ) < 1)
  refine ⟨⟨_,gate.1⟩,?_⟩
  intro a hp small entered N one cost loss cn fee paidLoss
  have buy : a^gap*(1+B) ≤ 1 := by
    simpa only [one_mul,pow_one] using
      gate.2.2 a 1 hp entered zero_lt_one le_rfl 1 le_rfl (1+B) pn le_rfl
  have large : 1 ≤ a^(-(par.β+par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small
      (show -(par.β+par.β) ≤ (0:ℝ) by linarith only [par.beta_pos])
  have spatial : (2*((2:ℝ≥0):ℝ)*a^(-(par.β+par.β))+5)^n ≤ 9^n*a^(-μ) := by
    calc
      _ ≤ (9*a^(-(par.β+par.β)))^n := by
        rw [NNReal.coe_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [large]) n
      _ = 9^n*a^(-((n:ℝ)*2*par.β)) := by
        rw [mul_pow,← Real.rpow_mul_natCast hp.le,
          show -(par.β+par.β)*(n:ℝ) = -((n:ℝ)*2*par.β) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small
        (neg_le_neg (le_max_left _ _))) (by positivity)
  have aux : cost*a^(-loss) ≤ B*a^(-μ) :=
    mul_le_mul fee (Real.rpow_le_rpow_of_exponent_ge hp small
      (neg_le_neg (paidLoss.trans (le_max_right _ _)))) (Real.rpow_nonneg hp.le _) bn
  have n0 := zero_le_one.trans one
  have top : 1 ≤ N*9^n :=
    one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9))
  calc
    _ ≤ N*(9^n*a^(-μ))+B*a^(-μ) := add_le_add (mul_le_mul_of_nonneg_left spatial n0) aux
    _ = (N*9^n+B)*a^(-μ) := by ring
    _ ≤ N*9^n*(1+B)*a^(-μ) := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right top bn]) (Real.rpow_nonneg hp.le _)
    _ = N*(9^n*((a^gap*(1+B))*a^(-e))) := by
      rw [show -μ = gap + -e by dsimp only [gap]; ring,Real.rpow_add hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) buy) (by positivity)) n0

#print axioms registered_union_entry

set_option maxHeartbeats 10000000 in
/-- Absorb the true extra occupancy under the old active coefficient.
When the sheet index is empty, the new live family is empty as well. -/
theorem ReachedGaussianPartition.registered_union_count
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (step w : Pos)
    (bumps : E₀.PhysicalBumps R w)
    (Live : E₀.registeredSheetIndex R step → Set M)
    (B σ : ℝ) (bn : 0 ≤ B) (room : σ < blockExponent stage/1024)
    (entered : site.amplitude ≤ ((registered_union_entry par B σ bn room).choose:ℝ))
    (cost loss : ℝ) (cn : 0 ≤ cost) (fee : cost ≤ B) (small : loss ≤ σ)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (sharp : ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
      (registeredReturnCount n M L count:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(par.β+par.β))+5)^n
        + cost*site.amplitude^(-loss)) :
    ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
      (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024))) := by
  classical
  intro b
  by_cases ne : Nonempty (E₀.registeredSheetIndex R step)
  · obtain ⟨j⟩ := ne
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
    have sc : 0 < count := (Nat.zero_le _).trans_lt (loc.1.isLt.trans_le (sheets j.1))
    obtain ⟨_,_,_,cover,overlap,_⟩ := bumps
    obtain ⟨i,hi⟩ := cover b
    have pos : 0 < physicalMaterialOverlap (n:=n) M L := by
      refine lt_of_lt_of_le (Finset.card_pos.mpr ?_) (overlap b)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset_tsupport _ (hi.trans_ne one_ne_zero)⟩⟩
    have amt : 1 ≤ registeredReturnCount n M L count :=
      Nat.succ_le_of_lt ((Nat.mul_pos (by positivity : 0 < (2:ℕ)^n)
        (Nat.mul_pos pos sc)).trans_le (registeredReturnCount_bounds n M L count).1)
    exact (sharp b).trans ((registered_union_entry par B σ bn room).choose_spec
      site.amplitude site.positive site.small entered _ (by exact_mod_cast amt)
      cost loss cn fee small)
  have zero : Finset.univ.filter (fun j => b ∈ Live j) = ∅ := by
    ext j
    exact (ne ⟨j⟩).elim
  rw [zero,Finset.card_empty,Nat.cast_zero]
  have hp := site.positive
  positivity

#print axioms ReachedGaussianPartition.registered_union_count

end RegisteredMeasuredColumns

section RegisteredLiveColumns

section OwnerFreezing
open CriticalEmbedding.Feedback Metric

/-- The estimate on the actual reached charts. The constant is chosen
simultaneously over the rooms and their original sheets. The spatial
weight is the square of the original owner amplitude and the sites are
those of chargedGridIndex, without a change of mesh. -/
theorem ReachedGaussianTarget.registered_owner_freezing
    (T : ReachedGaussianTarget R E₀) (order j : ℕ) (C : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    ∃ fee ≥ (0:ℝ), ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count),
      let center := (R i.val).center
      let window := E₀.width i.val
      let χ := SpatialGaussianFamily.ownerPacketWindow center window (E₀.buffer i.val).1
      let A₀ := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      let weight := fun y => A₀ y ^ 2
      let G := E₀.gaussian R order i
      let source := fun f => G.windowedOriginalTensor (E₀.energy R order i) a
        (T.intensities R E₀ j C i) 0 f
      ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ 1 →
        ∀ (step d v : Pos), (step:ℝ) = (d:ℝ) * h₁^par.β →
        (d:ℝ) = Real.sqrt (h₁^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (h₁^(blockExponent stage)) →
          let S₀ := physicalLatticeSites (closedBall center window) (isCompact_closedBall _ _) step
          ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • (fun z =>
            weight z • packetLattice S₀ step d (source χ) z -
              packetLattice S₀ step d (source weight) z)) fee := by
  classical
  let weight := fun i : ↥E₀.labels =>
    materialChartPart (site.chart (owner i.val)) (E₀.part i)
  have support (i : ↥E₀.labels) : tsupport (weight i) ⊆
      closedBall (R i.val).center (E₀.width i.val/2) := by
    have src : tsupport (E₀.part i : M → ℝ) ⊆ (site.chart (owner i.val)).source :=
      (E₀.subordinate i).trans inter_subset_left
    unfold weight
    rw [materialChartPart_tsupport _ _ src]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall.mpr (mem_ball.mp (E₀.subordinate i hx).2).le
  have available (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) :=
    (E₀.gaussian R order i).windowedOriginalTensor_owner (E₀.energy R order i) a
      (T.intensities R E₀ j C i) (T.coefficient R E₀ order j C i a)
      (R i.val).center (E₀.width i.val) (E₀.buffer i.val).1
      ((E₀.buffer i.val).2.trans inter_subset_left) (weight i)
      (E₀.charts i).1 (support i) par J q high
  choose price nonneg paid using available
  let total := ∑ i : ↥E₀.labels, ∑ a, price i a
  have nn (i : ↥E₀.labels) : 0 ≤ ∑ a, price i a :=
    Finset.sum_nonneg fun a _ => nonneg i a
  refine ⟨total,Finset.sum_nonneg fun i _ => nn i,?_⟩
  intro i a center window χ A₀ W G source h₁ hpos hle step d v spacing fd fv S₀
  have same : weight i = W := ((E₀.amplitude_data R).2.2.1 i).2.2.2
  have lower : price i a ≤ total :=
    (Finset.single_le_sum (f := price i) (fun l _ => nonneg i l) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun b => ∑ l, price b l) (fun b _ => nn b) (Finset.mem_univ i))
  rw [← same]
  exact (paid i a h₁ hpos hle step d v spacing fd fv).increase lower

#print axioms ReachedGaussianTarget.registered_owner_freezing

/-- Uniform over every occupied owner of the actual Taylor history.
The order-zero density and all later signed densities are the shared
targets of the same installed object. -/
theorem ReachedGaussianPartition.registered_history_freezing
    (order p : ℕ) (C : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    ∃ fee ≥ (0:ℝ), ∀ i : ↥E₀.labels,
      let center := (R i.val).center
      let window := E₀.width i.val
      let χ := SpatialGaussianFamily.ownerPacketWindow center window (E₀.buffer i.val).1
      let W := fun z => (materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i) z)^2
      let T := Σ j : Fin (p+1), Fin (p-j.val+1) × Fin (R i.val).packet.count
      let hist := fun j : Fin (p+1) =>
        (E₀.sharedTargets R order C j.val).intensities R E₀ j.val C i
      let H := fun (f : X → ℝ) (u : T) => (E₀.gaussian R order i).windowedOriginalTensor
        (E₀.energy R order i) u.2.2 (hist u.1) u.2.1.val f
      ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ 1 →
        ∀ (step d v : Pos), (step:ℝ) = (d:ℝ)*h₁^par.β →
        (d:ℝ) = Real.sqrt (h₁^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (h₁^(blockExponent stage)) →
          let S₀ := physicalLatticeSites (closedBall center window) (isCompact_closedBall _ _) step
          let table := fun (f : X → ℝ) z => ∑ u : T,
            (d:ℝ)^(u.1.val+u.2.1.val) • packetLattice S₀ step d (H f u) z
          ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • (fun z => W z • table χ z - table W z)) fee := by
  classical
  let weight := fun i : ↥E₀.labels =>
    materialChartPart (site.chart (owner i.val)) (E₀.part i)
  have supported (i : ↥E₀.labels) : tsupport (weight i) ⊆
      closedBall (R i.val).center (E₀.width i.val/2) := by
    have src : tsupport (E₀.part i : M → ℝ) ⊆ (site.chart (owner i.val)).source :=
      (E₀.subordinate i).trans inter_subset_left
    unfold weight
    rw [materialChartPart_tsupport _ _ src]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall.mpr (mem_ball.mp (E₀.subordinate i hx).2).le
  have price (i : ↥E₀.labels) :=
    (E₀.gaussian R order i).history_freezing_owner (E₀.energy R order i) p
      (fun j => (E₀.sharedTargets R order C j.val).intensities R E₀ j.val C i)
      (fun j a => (E₀.sharedTargets R order C j.val).coefficient R E₀ order j.val C i a)
      (R i.val).center (E₀.width i.val) (E₀.buffer i.val).1
      ((E₀.buffer i.val).2.trans inter_subset_left) (weight i) (E₀.charts i).1
      (supported i) par J q high
  choose fee nonneg paid using price
  refine ⟨∑ i, fee i,Finset.sum_nonneg (fun i _ => nonneg i),?_⟩
  intro i center window χ W T hist H h₁ hp hs step d v spacing fd fv S₀ table
  have same : weight i = W := ((E₀.amplitude_data R).2.2.1 i).2.2.2
  rw [← same]
  exact (paid i h₁ hp hs step d v spacing fd fv).increase
    (Finset.single_le_sum (f:=fee) (fun a _ => nonneg a) (Finset.mem_univ i))

#print axioms ReachedGaussianPartition.registered_history_freezing

/-- The owner result on the actual reached zero coefficient with its
original polarization and its actual chart partition. -/
theorem ReachedGaussianTarget.registered_smooth_owner_gain
    (T : ReachedGaussianTarget R E₀) (order j : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J q : ℕ)
    (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    ∃ depth : ℕ, 0 < depth ∧
    let N := registeredIntegralDepth n J J depth
    ∀ fees : Fin (J+1) → ℝ, (∀ k, 0 ≤ fees k) →
    let z₀ := (R i.val).center
    let w := E₀.width i.val
    let χ := SpatialGaussianFamily.ownerPacketWindow z₀ w (E₀.buffer i.val).1
    let H := (E₀.gaussian R order i).windowedOriginalTensor
      (E₀.energy R order i) a (T.intensities R E₀ j C i) 0 χ
    let W := materialChartPart (site.chart (owner i.val)) (E₀.part i)
    ∃ amount ≥ (0:ℝ), ∃ cap : Pos, ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ (cap:ℝ) →
      ∀ step d v : Pos, (step:ℝ) = (d:ℝ)*h₁^par.β →
        (d:ℝ) = Real.sqrt (h₁^(blockExponent stage+2*par.β)) →
        (v:ℝ) = Real.sqrt (h₁^blockExponent stage) →
      let S₀ := physicalLatticeSites (closedBall z₀ w) (isCompact_closedBall _ _) step
      ∀ B : ↥S₀ → ℝ, (∀ i, 0 < B i) →
      ∀ L : ∀ k : Fin (J+1), X → (X [×k.val]→L[ℝ] (StrongDual ℝ S)) →L[ℝ] ℝ,
        (∀ k, SpatialGaussianFamily.responseSlotPrice (Y:=(StrongDual ℝ S)) N v k.val (L k) (fees k)) →
        let x := fun i : ↥S₀ => physicalLatticeSite (step:ℝ) i.val
        let profile := fun (i : Fin n → ℤ) y => H (physicalLatticeSite (step:ℝ) i,y)
        let adjusted := physicalResponse W step d S₀ profile x (fun i k => B i • L k (x i))
        let column := fun i : ↥S₀ => ((d:ℝ)^2)⁻¹ • physicalColumn W step d i.val (profile i.val)
        ∃ u : ↥S₀ → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
          (∀ i, u i * B i = B i - ∑ j, u j * adjusted i j) ∧
          WeightedJetBound J v univ (fun y => ∑ i : ↥S₀, u i • column i y) amount := by
  obtain ⟨depth,dp,solve⟩ :=
    (E₀.gaussian R order i).solve_owner_freezing (E₀.energy R order i) par J q high
  refine ⟨depth,dp,?_⟩
  intro N fees nn z₀ w χ field W
  have support : tsupport W ⊆ closedBall z₀ (w/2) := by
    have src : tsupport (E₀.part i : M → ℝ) ⊆ (site.chart (owner i.val)).source :=
      (E₀.subordinate i).trans inter_subset_left
    unfold W
    rw [materialChartPart_tsupport _ _ src]
    rintro _ ⟨p,hp,rfl⟩
    exact mem_closedBall.mpr (mem_ball.mp (E₀.subordinate i hp).2).le
  exact solve a (T.intensities R E₀ j C i) (T.coefficient R E₀ order j C i a)
    z₀ w (E₀.buffer i.val).1 ((E₀.buffer i.val).2.trans inter_subset_left)
    W (E₀.charts i).1 support fees nn

#print axioms ReachedGaussianTarget.registered_smooth_owner_gain

end OwnerFreezing

/-- The actual owner amplitude and the original growing cutoff, in
manifold coordinates. No observer window or new radius enters. -/
def ReachedGaussianPartition.registeredColumnMask
    (step d : Pos) (β : ℝ) (j : E₀.registeredSheetIndex R step) (p : M) : ℝ :=
  let i := j.1
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  E₀.amplitude R i p * (R i.val).ground.cut
    (site.amplitude^β • GaussianPrimary.offset c (d:ℝ) (site.chart (owner i.val) p))

set_option maxHeartbeats 9000000 in
theorem ReachedGaussianPartition.registered_column_mask_smooth
    (step d : Pos) (β : ℝ) (j : E₀.registeredSheetIndex R step) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (E₀.registeredColumnMask R step d β j) := by
  let i := j.1
  let e := site.chart (owner i.val)
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  let α := E₀.amplitude R i
  let f := fun y => (R i.val).ground.cut
    (site.amplitude^β • GaussianPrimary.offset c (d:ℝ) y)
  have reg : ContDiff ℝ ∞ (fun y => site.amplitude^β • GaussianPrimary.offset c (d:ℝ) y) :=
    ((contDiff_id.sub contDiff_const).const_smul ((d:ℝ)⁻¹)).const_smul _
  have sf : ContDiff ℝ ∞ f := (R i.val).ground.smoothCut.comp reg
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
      (site.center (owner i.val)) site.scale
  intro p
  change ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun q => α q * f (e q)) p
  by_cases active : p ∈ tsupport α
  · have hp : p ∈ e.source := by
      have live : p ∈ tsupport (E₀.part i : M → ℝ) := by
        rw [← ((E₀.amplitude_data R).1 i).2.2.1]
        exact active
      exact (E₀.subordinate i live).1
    have se : ContMDiffAt IM 𝓘(ℝ,X) ∞ (e : M → X) p := contMDiffAt_of_mem_maximalAtlas atlas hp
    exact ((E₀.amplitude_data R).1 i).1.contMDiffAt.mul (sf.contMDiff.contMDiffAt.comp p se)
  have gone : α =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp active
  refine (show ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => 0) p from
    contMDiffAt_const).congr_of_eventuallyEq ?_
  filter_upwards [gone] with q hq
  change α q = 0 at hq
  exact (congrArg (fun a : ℝ => a * f (e q)) hq).trans (zero_mul _)

#print axioms ReachedGaussianPartition.registered_column_mask_smooth

/-- On the actual source chart the mask is precisely the function
specified in the original masked grid, in its normalized coordinates. -/
theorem ReachedGaussianPartition.registered_column_mask_offset
    (step d : Pos) (β : ℝ) (j : E₀.registeredSheetIndex R step) (y : X) :
    let i := j.1
    let e := site.chart (owner i.val)
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    c+(d:ℝ) • y ∈ e.target →
    E₀.registeredColumnMask R step d β j (e.symm (c+(d:ℝ) • y)) =
      materialChartPart e (E₀.amplitude R i) (c+(d:ℝ) • y) *
        (R i.val).ground.cut (site.amplitude^β • y) := by
  intro i e loc c hy
  change E₀.amplitude R i (e.symm (c+(d:ℝ) • y)) *
    (R i.val).ground.cut (site.amplitude^β • GaussianPrimary.offset c (d:ℝ)
      (e (e.symm (c+(d:ℝ) • y)))) = _
  rw [e.right_inv hy,GaussianPrimary.offset_centered d.property.ne',
    materialChartPart_on_target e _ hy]
  <;> rfl

#print axioms ReachedGaussianPartition.registered_column_mask_offset

/-- Use the physical support with both the growing cutoff and the
partition already present. It is independent of the angular draw. -/
def ReachedGaussianPartition.registeredColumnBody
    (order : ℕ) (step : Pos) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (x : ℝ) (j : E₀.registeredSheetIndex R step) :
    Set M :=
  let i := j.1
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  (site.chart (owner i.val)).symm ''
    E₀.chargedGridBody R order par (x:=x) site.positive i loc.1 c

set_option maxHeartbeats 20000000 in
/-- At an actual angular slot, admission already provides both frozen
positions in this body. The same mask localizes any smooth primary to
it. The exact radius is two, so the previously paid three suffices. -/
theorem ReachedGaussianPartition.registered_column_body_live
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (j : E₀.registeredSheetIndex R step) (a : Fin (atoms j.1 j.2).count) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let i := j.1
    let e := site.chart (owner i.val)
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let B := E₀.registeredColumnBody R order step par x j
    let α := E₀.registeredColumnMask R step d par.β j
    let old := (atoms i j.2).positions (E₀.chargedGridPrimary R order p C par band i d step j.2)
    (tsupport (old.realPosition a) ∪ tsupport (old.imagPosition a)) ⊆ B ∧
    tsupport α ⊆ B ∧
    (∀ b ∈ B, ∀ k, |(e b-c) k| ≤ (d:ℝ)*(2/site.amplitude^par.β)) ∧
    B ⊆ {b | E₀.registeredFeedbackLive R step d par.β b j} := by
  intro d i e loc c B α old
  let jac := ((step:ℝ)/(d:ℝ))^n
  have hc : c ∈ (E₀.equation R i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp loc.2.property
  obtain ⟨closed,target,re,im,amp,coord⟩ :=
    E₀.charged_grid_position_body R order p C par band site.positive i loc.1
      (admitted i loc.1) c hc jac (atoms i j.2) a
  have tight (b) (hb : b ∈ B) (k : Fin n) :
      |(e b-c) k| ≤ (d:ℝ)*(2/site.amplitude^par.β) := by
    obtain ⟨y,hy,rfl⟩ := hb
    rw [e.right_inv (target hy)]
    refine coord (2:ℝ≥0) ?_ y hy k
    intro t ht l
    have ball : t ∈ Metric.closedBall (0:X) 2 := (R i.val).ground.cutSupport ht
    exact (PiLp.norm_apply_le t l).trans (by
      simpa only [Metric.mem_closedBall,dist_zero_right,NNReal.coe_ofNat] using ball)
  refine ⟨union_subset re im,?_,tight,?_⟩
  · refine closure_minimal ?_ closed
    intro b hb
    change E₀.amplitude R i b * (R i.val).ground.cut
      (site.amplitude^par.β • GaussianPrimary.offset c (d:ℝ) (e b)) ≠ 0 at hb
    obtain ⟨left,right⟩ := mul_ne_zero_iff.mp hb
    have active : b ∈ tsupport (E₀.amplitude R i) := subset_tsupport _ left
    have here : b ∈ e.source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1] at active
      exact (E₀.subordinate i active).1
    refine ⟨e b,⟨?_,?_⟩,e.left_inv here⟩
    · change e b ∈ primaryCutoffBody (fun y => (R i.val).ground.cut
        (site.amplitude^par.β • y)) c d
      rw [primaryCutoffBody_offset]
      exact subset_tsupport (fun y : X => (R i.val).ground.cut (site.amplitude^par.β • y)) right
    · change e.symm (e b) ∈ tsupport (E₀.amplitude R i)
      rwa [e.left_inv here]
  intro b hb
  refine ⟨amp hb,?_⟩
  intro k
  exact (tight b hb k).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) (Real.rpow_nonneg site.positive.le _))
    d.property.le)

#print axioms ReachedGaussianPartition.registered_column_body_live

set_option maxHeartbeats 25000000 in
/-- The observer proof needs only a closed set containing the support
of each of the two physical pairs. -/
theorem ReachedGaussianPartition.registered_measured_exterior
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let A := fun (j : E₀.registeredSheetIndex R step) =>
      (atoms j.1 j.2).positions (nextGrid j.1 j.2)
    let D := fun (j : E₀.registeredSheetIndex R step) (o : L) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
        (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
    ∀ Z : E₀.registeredSheetIndex R step → Set M, (∀ j, IsClosed (Z j)) →
    (∀ j, {b | E₀.registeredFeedbackLive R step d par.β b j} ⊆ Z j) →
    (∀ j a, tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a) ⊆
      Z j) →
    ∀ j o z, z ∈ (site.chart o).target → (site.chart o).symm z ∉ Z j → D j o z = 0 := by
  intro d frozen A D Z closed incl supp
  have outside (j : E₀.registeredSheetIndex R step) (o : L) (z : X)
      (hz : z ∈ (site.chart o).target)
      (dead : (site.chart o).symm z ∉ Z j) :
      D j o z = 0 := by
    let e := site.chart o
    let Q := atoms j.1 j.2
    let old := Q.positions (frozen j.1 j.2)
    have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have zero (P : GlobalSamplingPrimary (Fin Q.count) n M)
        (live : ∀ a, tsupport (P.realPosition a) ∪ tsupport (P.imagPosition a) ⊆ Z j) :
        (∑ a, P.chartMean e a z) = 0 := by
      have held : ∀ a, tsupport (P.realPosition a) ⊆ Z j ∧ tsupport (P.imagPosition a) ⊆ Z j :=
        fun a => ⟨subset_union_left.trans (live a),subset_union_right.trans (live a)⟩
      have all := P.chartMean_eventually_zero_off e atlas (Z j)
        (closed j) held hz dead
      exact Finset.sum_eq_zero (fun a _ => all.self_of_nhds a)
    have left (a : Fin Q.count) :
        tsupport (old.realPosition a) ∪ tsupport (old.imagPosition a) ⊆ Z j := by
      obtain ⟨b,_,_,inLive⟩ := E₀.registered_column_body_live R order p C step atoms
        par band admitted j a
      exact b.trans (inLive.trans (incl j))
    change (∑ a, old.chartMean e a z) - (∑ a, (A j).chartMean e a z) = 0
    rw [zero old left,zero (A j) (supp j),sub_zero]
  exact outside

#print axioms ReachedGaussianPartition.registered_measured_exterior

set_option maxHeartbeats 25000000 in
/-- Convert the two actual support tests on the new positions into the
full exterior clause of RegisteredMeasuredColumns. Admission supplies
the frozen side, also when the angular index is empty. -/
theorem ReachedGaussianPartition.registered_measured_columns_of_support
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let A := fun (j : E₀.registeredSheetIndex R step) =>
      (atoms j.1 j.2).positions (nextGrid j.1 j.2)
    let D := fun (j : E₀.registeredSheetIndex R step) (o : L) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
        (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
    (∀ j a, tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a) ⊆
      {b | E₀.registeredFeedbackLive R step d par.β b j}) →
    (∀ j o z, z ∈ (site.chart o).target →
      ¬ E₀.registeredFeedbackLive R step d par.β ((site.chart o).symm z) j → D j o z = 0) ∧
    ∀ (m : ℕ) (fee : ℝ),
      E₀.RegisteredMeasuredColumns R order step d par.β atoms frozen nextGrid m fee ↔
      ∀ j (i : ↥E₀.labels), registeredWindowCost m d (E₀.equation R i).domain
        (fun z => integerFeedbackStressRead (E₀.equation R i).stress (D j (owner i.val) z)) ≤
          (d:ℝ)^2*(fee/τ^2) := by
  intro d τ frozen A D supp
  have outside := E₀.registered_measured_exterior R order p C step atoms par band admitted nextGrid
    (fun j => {b | E₀.registeredFeedbackLive R step d par.β b j})
    (E₀.registered_live_closed R step d par.β) (fun _ => Subset.rfl) supp
  exact ⟨outside,fun _ _ => ⟨fun h j => (h j).2,fun h j => ⟨outside j,h j⟩⟩⟩

#print axioms ReachedGaussianPartition.registered_measured_columns_of_support

/-- Localize the same two raw angular positions before applying the
positive sheet and quadrature weights. This is a new physical pair.
The derivative of the mask is retained in materialAmplitudePrimary_mean. -/
def ReachedGaussianPartition.registeredLocatedGrid
    (step d : Pos) (β : ℝ)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (scale : E₀.registeredSheetIndex R step → ℝ)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
    GlobalSamplingPrimary ((R i.val).packet.commonBody) n M :=
  (materialAmplitudePrimary (raw i l) (E₀.registeredColumnMask R step d β ⟨i,l⟩)
    (E₀.registered_column_mask_smooth R step d β ⟨i,l⟩)).reweight (fun _ => scale ⟨i,l⟩)

set_option maxHeartbeats 22000000 in
/-- No extra overlap payment is needed for this choice of positions.
The unscaled receipt may include cell sums and repeated angular points. -/
theorem ReachedGaussianPartition.registered_located_grid_live
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (scale : E₀.registeredSheetIndex R step → ℝ) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let G := E₀.registeredLocatedGrid R step d par.β raw scale
    ∀ (j : E₀.registeredSheetIndex R step) (a : Fin (atoms j.1 j.2).count),
      let T := (atoms j.1 j.2).positions (G j.1 j.2)
      tsupport (T.realPosition a) ∪ tsupport (T.imagPosition a) ⊆
        {b | E₀.registeredFeedbackLive R step d par.β b j} := by
  intro d G j a T
  let Q := atoms j.1 j.2
  let α := E₀.registeredColumnMask R step d par.β j
  obtain ⟨_,mask,_,inLive⟩ :=
    E₀.registered_column_body_live R order p C step atoms par band admitted j a
  have held (f : M → Y) :
      tsupport (Real.sqrt (Q.weight a) • (Real.sqrt (scale j) • (α • f))) ⊆ tsupport α :=
    (tsupport_smul_subset_right (fun _ : M => Real.sqrt (Q.weight a)) _).trans
      ((tsupport_smul_subset_right (fun _ : M => Real.sqrt (scale j)) _).trans
        (tsupport_smul_subset_left α f))
  exact (union_subset (held ((raw j.1 j.2).realPosition (Q.point a)))
    (held ((raw j.1 j.2).imagPosition (Q.point a)))).trans (mask.trans inLive)

#print axioms ReachedGaussianPartition.registered_located_grid_live

end RegisteredLiveColumns

end RegisteredCombinedReturn
end RegisteredIntegralDepth
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
