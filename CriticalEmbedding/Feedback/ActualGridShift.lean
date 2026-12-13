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

section RegisteredMeasuredColumns

/-- Read the true column, with no Gaussian gauge data required for the new fields. -/
def ReachedGaussianPartition.RegisteredMeasuredColumns
    (order : ℕ) (step width : Pos) (β : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (m : ℕ) (C : ℝ) : Prop :=
  let τ := site.amplitude^β
  ∀ j : E₀.registeredSheetIndex R step,
    let Q := atoms j.1 j.2
    let D := fun o => Q.diagonal (F j.1 j.2) (site.chart o) - Q.diagonal (G j.1 j.2) (site.chart o)
    (∀ o z, z ∈ (site.chart o).target →
      ¬ E₀.registeredFeedbackLive R step width β ((site.chart o).symm z) j → D o z = 0) ∧
    ∀ i : ↥E₀.labels,
      registeredWindowCost m width (E₀.equation R i).domain
        (fun z => integerFeedbackStressRead (E₀.equation R i).stress (D (owner i.val) z)) ≤
          (width:ℝ)^2*(C/τ^2)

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

#print axioms ReachedGaussianPartition.registered_measured_columns

end RegisteredMeasuredColumns

section RegisteredPaidShift

set_option maxHeartbeats 15000000 in
/-- The two remaining measured Gram tests on the installed grid. A
window proof may be supplied directly by the same reserved election. -/
abbrev ReachedGaussianPartition.RegisteredPaidShiftWindow
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (last : ℕ) (v : Pos) (signal : ℕ → ℝ) (value right mass entry total : ℝ) : Prop :=
    ∀ window : E₀.RegisteredReplacementWindow R order step atoms prim p q C par band
      (site.amplitude^(blockExponent stage/2)) u,
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    ∀ nextGrid : Family,
    (E₀.RegisteredMaskedGrid R order p C step atoms par band nextGrid F ∨
      (E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid q (column q) ∧
       E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid last (column last))) →
    let Δ := response prim nextGrid
    let physical := E₀.registeredShiftRead R order step atoms prim nextGrid u
    (∀ i, registeredWindowCost q v (O i) (physical i) ≤ a*target) →
    (∀ i, registeredWindowCost last v (O i) (physical i) ≤ a*(1/2)) →
    let new := response frozen nextGrid
    let balanced := fun fresh : I₀ → ℝ => ∀ i, fresh i*B i = B i - ∑ j, fresh j*new i j
    let result := fun fresh : I₀ → ℝ =>
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total
    (∀ i, ∑ j, |new i j| ≤ η*B i) ∧
    (∃ fresh : I₀ → ℝ, (∀ i, 0 < fresh i) ∧ (∀ i, fresh i ≤ 2) ∧
      (∀ i, |fresh i-1| ≤ η/(1-η)) ∧ balanced fresh ∧ result fresh ∧
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      let W := fun m => T.registeredWeightedStage R E₀ order d m
      ∃ P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j, E₀.PlacedMaterialGerms R order 1 0
          (T.registeredSignedStage R E₀ order j.val).tensorField (P j)) ∧
        let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
          registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j)))
        let applied := fun i l => (nextGrid i l).reweight (fun _ => fresh ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms applied).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
            (registeredSignedMeanScale a normal).field)
          let residual := fun z => a • ∑ m : Fin (q+1), ∑ i : ↥E₀.labels,
            (W m.val).registeredOwnerDifference R E₀ order p (q-m.val) C par band step i (atoms i) ob z
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
    ∀ (γ : ℝ) (small : η+γ < 1/2) (rows : ∀ i, ∑ j, |Δ i j| ≤ γ*B i),
    let purchase := (window nextGrid).2.2 γ small rows
    let fresh := purchase.2.choose
    let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
    ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total

#print axioms ReachedGaussianPartition.RegisteredPaidShiftWindow

set_option maxHeartbeats 130000000 in
/-- Use the threshold of the original table once, at its actual q-grade
input. The old aggregate has the reserved three quarters. The two
physical tests involve the same change in measured diagonal Grams,
with the old weights. The new absolute row and the signed response are
both deduced. The last clause also covers a separately purchased window. -/
theorem ReachedGaussianPartition.registered_paid_shift
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (window : E₀.RegisteredReplacementWindow R order step atoms prim p q C par band
      (site.amplitude^(blockExponent stage/2)) u)
    (last count : ℕ) (w v : Pos) (within : (v:ℝ) ≤ w)
    (baseEq : (v:ℝ) = Real.sqrt (site.amplitude^blockExponent stage))
    (bumps : E₀.PhysicalBumps R w)
    (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (rate value mass joint bound margin slow : ℝ)
    (rp : 0 < rate) (mp : 1 ≤ mass) (mg : 0 < margin) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (right entry total : ℝ) :
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let signal := registeredNodeSignalPrice site rate value rp
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let A := fun k => registeredNodeTransition site k
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count bound margin mg k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value rp
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let hist := materialFeedbackPrice (column q) mass reader sheet tensorFee 0 q
    let K := ∑ m : Fin (q+1), |sheet (q-m.val)*max ‖(0:ℝ)‖ (hist m.val)|
    let countPrice := (registeredReturnCount n M L count:ℝ)*9^n
    let cn : 0 ≤ countPrice := by dsimp only [countPrice]; positivity
    let kn : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let columnNN : ∀ k, 0 ≤ column k := fun k =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (zero_le_one.trans mp)
        (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans mp) (abs_nonneg _))
          (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (registered_node_observer_nonneg site k)))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    let prior := E₀.registeredAggregateTarget R (seed frozen prim) u
    (step:ℝ) = d*τ → d = (v:ℝ)*τ →
    h₁ ≤ ((registered_tail_threshold stage last par.β countPrice K (column last)
      cn kn (columnNN last)).choose:ℝ) →
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ bound) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ l : Fin (m₀ i), ∀ y : X, ‖y‖ = 1 →
      let z₀ := (R i.val).packet.templateRaw (slots i) z l
      ∃ t, margin ≤ inner ℝ (z₀.2.1 (z₀.1 t)) y) →
    (∀ i, WeightedJetBound q w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) Z, Z ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice q w Z joint) →
    (∀ i, 1/2 ≤ B i ∧ |B i| ≤ entry) →
    (∀ i, u i*B i = B i - ∑ j, u j*response frozen prim i j) →
    (∀ i, WeightedJetBound last v (O i) (prior.chartRead i) (total-3/4)) →
    ∀ nextGrid : Family,
    (E₀.RegisteredMaskedGrid R order p C step atoms par band nextGrid F ∨
      (E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid q (column q) ∧
       E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid last (column last))) →
    let Δ := response prim nextGrid
    let physical := E₀.registeredShiftRead R order step atoms prim nextGrid u
    (∀ i, registeredWindowCost q v (O i) (physical i) ≤ a*target) →
    (∀ i, registeredWindowCost last v (O i) (physical i) ≤ a*(1/2)) →
    let new := response frozen nextGrid
    let balanced := fun fresh : I₀ → ℝ => ∀ i, fresh i*B i = B i - ∑ j, fresh j*new i j
    let result := fun fresh : I₀ → ℝ =>
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total
    (∀ i, ∑ j, |new i j| ≤ η*B i) ∧
    (∃ fresh : I₀ → ℝ, (∀ i, 0 < fresh i) ∧ (∀ i, fresh i ≤ 2) ∧
      (∀ i, |fresh i-1| ≤ η/(1-η)) ∧ balanced fresh ∧ result fresh ∧
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      let W := fun m => T.registeredWeightedStage R E₀ order d m
      ∃ P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j, E₀.PlacedMaterialGerms R order 1 0
          (T.registeredSignedStage R E₀ order j.val).tensorField (P j)) ∧
        let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
          registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j)))
        let applied := fun i l => (nextGrid i l).reweight (fun _ => fresh ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms applied).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
            (registeredSignedMeanScale a normal).field)
          let residual := fun z => a • ∑ m : Fin (q+1), ∑ i : ↥E₀.labels,
            (W m.val).registeredOwnerDifference R E₀ order p (q-m.val) C par band step i (atoms i) ob z
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
    ∀ (γ : ℝ) (small : η+γ < 1/2) (rows : ∀ i, ∑ j, |Δ i j| ≤ γ*B i),
    let purchase := (window nextGrid).2.2 γ small rows
    let fresh := purchase.2.choose
    let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
    ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total := by
  classical
  intro width d a frozen I₀ loc c B Family seed Hⱼ density response h₁ η τ O
    signal F unitPrice column A ampFee sheet tensorFee reader hist K countPrice cn kn columnNN
    wide factor target prior spacing fine entered law masses full «hull» ordinary gaussian
    bounds solve tight nextGrid masked Δ physical paidQ paidLast new balanced result
  have hp : 0 < h₁ := site.positive
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  have dp : 0 < d := width.property
  have wp : 0 < wide := pow_pos (div_pos v.property dp) _
  have narrow : d ≤ v := by
    rw [fine]
    exact mul_le_of_le_one_right v.property.le (Real.rpow_le_one hp.le site.small par.beta_pos.le)
  have one : (v:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  obtain ⟨ep,smallEta,rowCap,_⟩ := (registered_tail_threshold stage last par.β countPrice K (column last)
    cn kn (columnNN last)).choose_spec h₁ hp site.small entered
  let active := (registeredReturnCount n M L count:ℝ)*(9^n*h₁^(-(blockExponent stage/1024)))
  have ac : 0 ≤ active := by dsimp only [active]; positivity
  have cash : active * ((v:ℝ)^2*K) ≤ η*(1/2) := by
    rw [baseEq]
    simpa only [active,countPrice,h₁,η,mul_assoc] using rowCap (1/2) le_rfl
  let expected := fun k =>
    (∀ j, (seed frozen nextGrid j).registeredVanish R E₀
      {z | ¬ E₀.registeredFeedbackLive R step width par.β z j}) ∧
    ∀ j i, WeightedJetBound k width (O i) (τ^2 • (seed frozen nextGrid j).chartRead i) (column k)
  have tested : expected last ∧ expected q := by
    rcases masked with grid | ⟨testQ,testLast⟩
    · have atOrder (k) : expected k :=
        E₀.registered_masked_retune_columns R order p k C step atoms
          par band nextGrid signal value right mass entry (zero_le_one.trans mp) law masses
          grid spacing (narrow.trans one) (fun j => (bounds j).2)
      exact ⟨atOrder last,atOrder q⟩
    exact ⟨E₀.registered_measured_columns R order step width par.β atoms frozen nextGrid last
      (column last) testLast,E₀.registered_measured_columns R order step width par.β atoms
      frozen nextGrid q (column q) testQ⟩
  obtain ⟨nextBought,nextQ⟩ := tested
  have newRow := E₀.registered_tail_history R order q q le_rfl par step width (column q)
    (seed frozen nextGrid) w v within one bumps count rate value mass joint bound margin slow
    rp mp mg oneSlow m₀ slots number cut damping narrow law masses full «hull» ordinary gaussian
    spacing fine sheets nextQ.1 nextQ.2
  have rows (i) : ∑ j, |new i j| ≤ η * B i := by
    refine (newRow i).trans ?_
    rw [baseEq]
    simpa only [countPrice,h₁,η,mul_assoc] using rowCap (B i) (bounds i).1
  have ordinaryV (i) : WeightedJetBound q v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    ⟨(ordinary i).1,fun k hk z hz =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within k)
        (norm_nonneg _)).trans ((ordinary i).2 k hk z hz)⟩
  have gaussianV (i : ↥E₀.labels) (Z) (sub : Z ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice q v Z joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ «marks» j l coeff germ b
    have paid := gaussian i Z sub j l coeff germ b
    exact ⟨paid.1,fun k hk z hz => (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ v.property.le within k) (norm_nonneg _)).trans (paid.2 k hk z hz)⟩
  let shift := E₀.registeredAggregateTarget R (seed prim nextGrid) u
  have qJet (i) : WeightedJetBound q v (O i) (shift.chartRead i) target :=
    (E₀.registered_shift_read_iff R order step width v atoms prim nextGrid u i q target).mp (paidQ i)
  have lastJet (i) : WeightedJetBound last v (O i) (shift.chartRead i) (1/2) :=
    (E₀.registered_shift_read_iff R order step width v atoms prim nextGrid u i last (1/2)).mp
      (paidLast i)
  have fn : 0 ≤ factor := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ep.le) wp.le)
    (columnNN last)
  have charge : factor*target ≤ column q :=
    (registered_rebalance_allowance ep wp (columnNN q) (columnNN last)).2.2
  have paid := E₀.registered_rebalance_history R shift order q q le_rfl
    (column q) factor target fn charge width w v narrow within one bumps
    count rate value mass joint bound margin slow rp mp mg oneSlow m₀ slots number cut damping
    law masses full «hull» ordinaryV gaussianV qJet
  let signed := fun i : I₀ => -(a * ∑ m : Fin (q+1),
    (shift.registeredWeightedStage R E₀ order d m.val).densityRead
      R E₀ order 1 0 i.1 (loc i).1 (c i))
  have history (i : I₀) : factor*|signed i| ≤ a*K := by
    have room : c i ∈ O i.1 :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    exact paid i.1 (loc i).1 (c i) room
  obtain ⟨ε,en,estimate,quarter⟩ := registered_rebalance_spend B signed (fun i => (bounds i).1)
    width v (τ:=τ) (active:=active) (cost:=column last) (η:=η) (wide:=wide) (K:=K)
    fine tp ac (columnNN last) ep wp smallEta cash history
  let gap := ε/(1-η)
  have gp : 0 ≤ gap := div_nonneg en (by linarith only [smallEta])
  have floor (i) : 0 < B i := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (bounds i).1
  have diff (i j) : new i j - response frozen prim i j = Δ i j := (window nextGrid).1 i j
  have defect (i) : (∑ j, u j*Δ i j) = signed i := (window nextGrid).2.1 i
  have estimate' (i) : |∑ j, u j*(new i j-response frozen prim i j)| ≤ ε * B i := by
    simp only [diff,defect]
    exact estimate i
  have changed := E₀.registered_aggregate_change_read R (seed frozen prim) (seed frozen nextGrid)
    (seed prim nextGrid) u (fun j i z hz => E₀.registered_column_change R width
      (atoms j.1 j.2) (frozen j.1 j.2) (prim j.1 j.2) (nextGrid j.1 j.2) i z hz)
    last v lastJet
  have bill : total-3/4 + 1/2 + wide * (gap * (active*(column last/τ^2))) ≤ total := by
    refine (add_le_add le_rfl quarter).trans ?_
    exact le_of_eq (by ring)
  have paidFresh (fresh : I₀ → ℝ) (bal : balanced fresh) : result fresh := by
    have moved : ∀ j, |fresh j-u j| ≤ gap :=
      registered_gain_displacement B floor (response frozen prim) new u fresh
        (θ:=η) (by linarith only [smallEta]) rows solve bal ε estimate'
    have repriced := E₀.registered_aggregate_retune_active R last par step width w v
      spacing narrow bumps count sheets (seed frozen prim) (seed frozen nextGrid)
      u fresh nextBought.1 gp (columnNN last) moved tight changed nextBought.2
    change ∀ i, WeightedJetBound last v (O i)
      ((E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh).chartRead i) total
    intro i
    have actual := (repriced i).2
    exact ⟨actual.1.trans bill,fun k hk y hy => (actual.2 k hk y hy).trans bill⟩
  refine ⟨rows,?_,?_⟩
  · obtain ⟨fresh,pos,close,bal,_⟩ := registered_slot_feedback B floor new smallEta rows
    refine ⟨fresh,pos,?_,close,bal,paidFresh fresh bal,
      E₀.registered_aggregate_correction R order step atoms nextGrid p q C par band
        fresh floor pos bal⟩
    intro i
    have cap : η/(1-η) ≤ 1 := by
      rw [div_le_iff₀ (by linarith only [smallEta] : 0 < 1-η)]
      linarith only [smallEta]
    linarith only [(le_abs_self _).trans ((close i).trans cap)]
  intro γ small deltaRows purchase fresh T
  exact paidFresh fresh purchase.2.choose_spec.2.2.2.1

#print axioms ReachedGaussianPartition.registered_paid_shift

end RegisteredPaidShift

end RegisteredCombinedReturn

end RegisteredIntegralDepth

end UniformCore


end RegisteredCoreCost
end TransitionPrice


end FailedRadialRoom

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
