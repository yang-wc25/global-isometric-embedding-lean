import CriticalEmbedding.Feedback.RegisteredRollResponse
import CriticalEmbedding.Feedback.RadialSignedTrial
import CriticalEmbedding.Feedback.RadialAggregateReturn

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
variable (H₁ : ReachedGaussianTarget R E₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)
variable (Hᵣ : ReachedGaussianTarget Rᵣ Eᵣ)
open scoped NNReal

set_option maxHeartbeats 6000000 in
/-- All fourth thresholds at the six-coordinate entry of the integral
room. No physical state, site, slope or chosen partition occurs here.
The original gate may contain the entire integral split purchase. -/
theorem registered_roll_fourth_advance (frame : ℕ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (A : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry A)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (N deg sheets slots : ℕ) (mass rate value rawCap γ weightL α : ℝ)
    (hr : 0 < rate) (hγ : 0 < γ) (mpos : 1 ≤ mass)
    (radius cost coord B K slow joint : ℝ) (old : Pos) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let J := N+p+5
    let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
      depth (0:Fin 2).castSucc+3
    let prices := registeredFourthPrices tensor A geo J sheets mass joint rate value
      rawCap (γ/2) slow hr (half_pos hγ)
    let H₀ := quarticFeedbackOrder N depth
    let tariff := fun k : ℕ => (2:ℝ)^(k+1)*materialNativeAmplitudePrice A geo (k+1)*
      ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let budget := registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J
      (compact_material_native_transition_price A.chart A.smoothChart geo.window
        (fun i => (geo.closed i).isCompact) geo.inside (J+1)).choose
    let initial := ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * unitRoom))
    let fee := registeredRollUnitBill tensor A geo J p sheets rate value mass joint rawCap
      (γ/2) slow hr (half_pos hγ) initial
    let tags₁ := registeredReturnCount n M L sheets*slots
    let native₁ := packetTransitionPrice
      (A.integerPacketTransitionCost geo.window geo.closed geo.inside H₀) H₀ *
      spatialPrimaryNativePrice H₀ value.toNNReal shape.toNNReal
    let proj₁ := gaussianProjectionFactor A geo.window geo.closed geo.inside N
    let exit₁ := registered_joint_exit_threshold (n:=n) stage p tags₁ mass prices
      (zero_le_one.trans mpos) native₁ proj₁ 1
    let motion := registeredJointMotionThreshold frame tensor A geo stage J p N sheets
      rate value mass joint rawCap (γ/2) slow hr (half_pos hγ) B K initial
    let mesh := exists_registered_fourth_threshold frame tensor A geo p N (deg+1) sheets par
      mass joint rate value rawCap γ slow hr hγ B K
    let angle := exists_registered_fourth_angular_threshold tensor A geo p N deg sheets par
      mass joint rate value rawCap γ slow radius cost coord hr hγ
    ∃ t : Pos, (t:ℝ) ≤ (old:ℝ) ∧ ∀ a : ℝ, a ≤ (t:ℝ) →
      a ≤ ((registered_roll_threshold stage fee).choose:ℝ) ∧ a ≤ (exit₁.choose:ℝ) ∧ J ≤ J₀ ∧ a ≤ (motion:ℝ) ∧ a ≤ mesh.choose ∧ a ≤ angle.choose := by
  intro depth p J J₀ prices H₀ tariff V₁ repair shape budget unitRoom pull initial fee
    tags₁ native₁ proj₁ exit₁ motion mesh angle
  have rank : J ≤ J₀ := by
    change N+p+5 ≤ N+p+3+2*(depth+1)+3
    omega
  let roll₁ := (registered_roll_threshold stage fee).choose
  refine ⟨⟨min (old:ℝ) (min (roll₁:ℝ) (min (exit₁.choose:ℝ) (min (motion:ℝ) (min mesh.choose angle.choose)))),
    lt_min old.property (lt_min roll₁.property (lt_min exit₁.choose.property
      (lt_min motion.property (lt_min mesh.choose_spec.1 angle.choose_spec.1))))⟩,min_le_left _ _,?_⟩
  intro a entry
  have rest := (le_min_iff.mp entry).2
  obtain ⟨ro,rest⟩ := le_min_iff.mp rest
  obtain ⟨ex,rest⟩ := le_min_iff.mp rest
  obtain ⟨mo,rest⟩ := le_min_iff.mp rest
  exact ⟨ro,ex,rank,mo,le_min_iff.mp rest⟩

#print axioms registered_roll_fourth_advance

/-- The fourth mesh has s = a^(4097 e/8192), whereas w = a^(4096 e/8192).
The number of iterations needed to change widths is independent of a. -/
theorem registered_roll_mesh_power {a : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (stage J : ℕ) :
    let s := Real.sqrt (secondaryAmplitude a ^ blockExponent stage)
    let w := Real.sqrt (a ^ blockExponent stage)
    ∀ {η : ℝ} (nn : 0 ≤ η) {r : ℕ}, η^r ≤ s →
      η^(r*(J/4097+1)) * (w/s)^J ≤ 1 := by
  intro s w η nn r taken
  let β := blockExponent stage/8192
  have hp : 0 < β := div_pos (blockExponent_pos stage) (by norm_num)
  have eq : s = a^(4097*β) := by
    unfold s secondaryAmplitude β
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ha.le,← Real.rpow_mul ha.le]
    congr 1
    ring
  have wide : w = a^(4096*β) := by
    unfold w β
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ha.le]
    congr 1
    ring
  have ratio : w/s = a^(-β) := by
    rw [wide,eq,← Real.rpow_sub ha]
    congr 1
    ring
  have le : (J:ℝ) ≤ 4097*((J/4097:ℕ)+1:ℝ) := by
    exact_mod_cast (by omega : J ≤ 4097*(J/4097+1))
  rw [pow_mul,ratio]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg nn r) taken (J/4097+1)) (pow_nonneg (Real.rpow_nonneg ha.le _) J))
  rw [eq,← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast ha.le,← Real.rpow_add ha]
  apply Real.rpow_le_one ha.le small
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right le hp.le]

/-- The signed error of any finite trial is charged only at the width
where the columns were bought. The geometric factor absorbs the entire
change of width, without bounds on derivatives of the trial coefficients. -/
theorem registered_roll_trial_error {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (s w : Pos) (narrow : (s:ℝ) ≤ w)
    (O : Set X) (op : IsOpen O) (f : I → X → V)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (f j) O)
    {C : ℝ} (unit : ∀ t : I → ℝ, (∀ j, |t j| ≤ 1) →
      WeightedJetBound J s O (fun z => ∑ j, t j • f j z) C)
    (u v : I → ℝ) {ε : ℝ} (pe : 0 < ε) (close : ∀ j, |u j-v j| ≤ ε)
    (scale : ε*((w:ℝ)/(s:ℝ))^J ≤ 1) :
    ForcingJet J w O O (fun z => ∑ j, (u j-v j) • f j z) C := by
  let t := fun j => (u j-v j)/ε
  have one (j : I) : |t j| ≤ 1 := by
    unfold t
    rw [abs_div,abs_of_pos pe]
    exact (div_le_one pe).mpr (close j)
  let total := fun z => ∑ j, t j • f j z
  have ht := unit t one
  have sm : ContDiffOn ℝ ∞ total O :=
    ContDiffOn.sum fun j _ => (smooth j).const_smul _
  have wide : ForcingJet J w O O total (((w:ℝ)/(s:ℝ))^J*C) :=
    ⟨sm,sm.of_le (by simp),weighted_jet_scale_comparison total O s w J ht
      ((one_le_div s.property).mpr narrow) (by rw [div_mul_cancel₀ _ s.property.ne'])⟩
  have equal : (fun z => ∑ j, (u j-v j) • f j z) = ε • total := by
    funext z
    simp only [Pi.smul_apply,total,Finset.smul_sum,smul_smul,t,mul_div_cancel₀ _ pe.ne']
  rw [equal]
  apply (ForcingJet.scale op Subset.rfl ε wide).increase
  rw [abs_of_pos pe,← mul_assoc]
  exact mul_le_of_le_one_left ht.1 scale

theorem registered_roll_trial_buy {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (w : Pos) (O : Set X) (op : IsOpen O)
    (f : I → X → V) (smooth : ∀ j, ContDiffOn ℝ ∞ (f j) O)
    (u v : I → ℝ) {gain C A : ℝ}
    (tail : ForcingJet J w O O (fun z => ∑ j, (u j-v j) • f j z) (gain*C))
    (trial : WeightedJetBound J w O (fun z => ∑ j, v j • f j z) (gain*A)) :
    WeightedJetBound J w O (fun z => ∑ j, u j • f j z) (gain*(A+C)) := by
  let base := fun z => ∑ j, v j • f j z
  let diff := fun z => ∑ j, (u j-v j) • f j z
  have sm : ContDiffOn ℝ ∞ base O := ContDiffOn.sum fun j _ => (smooth j).const_smul _
  have initial : ForcingJet J w O O base (gain*A) := ⟨sm,sm.of_le (by simp),trial⟩
  have equal : (fun z => ∑ j, u j • f j z) = base + diff := by
    funext z
    simp only [Pi.add_apply,base,diff,sub_smul,Finset.sum_sub_distrib]
    abel
  rw [equal,mul_add]
  exact (ForcingJet.add op Subset.rfl initial tail).budget.2

#print axioms registered_roll_mesh_power
#print axioms registered_roll_trial_error
#print axioms registered_roll_trial_buy

/-- All divisions by the actual strength disappear after multiplying
the next trial by the frozen mass. This is a pointwise identity on the
original lattice, including every signed feedback order. -/
theorem ReachedGaussianPartition.registered_roll_mass_step
    (order p : ℕ) (s step : Pos) (gain : ℝ) (gp : 0 < gain)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (B : E₀.registeredSheetIndex R step → ℝ) (floor : ∀ i, 0 < B i) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let field := fun j m (i : I₀) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p s field
    ∀ (t : I₀ → ℝ) (i : I₀),
      registeredSignedStep B response t i * B i =
        B i + gain * E₀.registeredRollMass R seed t order p s gain i.1 (loc i).1 (c i) := by
  intro I₀ loc c field response t i
  rw [registeredSignedStep,sub_mul,one_mul,div_mul_cancel₀ _ (floor i).ne']
  simp only [response,registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  unfold ReachedGaussianPartition.registeredRollMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [← mul_assoc,mul_inv_cancel₀ gp.ne',one_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

#print axioms ReachedGaussianPartition.registered_roll_mass_step

set_option maxHeartbeats 25000000 in
/-- Iterate at a fixed pair of derivative orders. The original source
polynomial is used in every step. The feedback only adds a single
degree-zero smooth mass. -/
theorem ReachedGaussianPartition.registered_roll_iterate
    (order J p : ℕ) (step w s : Pos) (gain : ℝ) (gp : 0 < gain)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ))
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let scalar := gain * prices.1
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 (s:ℝ) (c i)
    let field := fun j m (i : I₀) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p s field
    let price := registeredRollMassPrice tensor site.atlas geo J p count rate value mass joint
      M₀ γ slow positive hγ
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ M₀) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let q := (R i.val).packet.templateRaw (slots i) z a
      ∃ j, γ ≤ inner ℝ (q.2.1 (q.1 j)) u) →
    (∀ i, WeightedJetBound (J+p) w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) Z, Z ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice (J+p) w Z joint) →
    (∀ (i : ↥E₀.labels) j k, k ≤ p →
      WeightedJetBound (J-k) w (O i) (fun z => (w:ℝ)^k •
        (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z)
        (registeredJointSignedFees gain prices k).2) →
    (∀ i, 0 < B i) →
    ∀ charge : ℕ → ℝ → ℝ, E₀.RegisteredRollSampling R step w s J p gain seed B charge →
    let base := ∑ k : Fin (p+1), charge k.val (prices.2.2 k.val)
    let cost := registeredRollIterationCost base (fun C => charge 0 (price C))
    ∀ l : ℕ, E₀.RegisteredRollBand R seed (registeredSignedTrial B response l)
      J p w s gain (cost l) := by
  intro O geo scalar I₀ loc c B field response price angular masses full «hull»
    ordinary gaussian jets floor charge sample base cost
  obtain ⟨f,paid,exactB⟩ := E₀.registered_roll_base_mass R order J p w s gain scalar gp prices jets
  let coeff := fun (k : Fin (p+1)) (i : I₀) =>
    gain * (((s:ℝ)/(w:ℝ))^k.val * f i.1 (loc i).1 k (c i)) / B i
  have sum (i : I₀) : (∑ k, coeff k i) = 1 := by
    dsimp only [coeff]
    rw [← Finset.sum_div,← Finset.mul_sum,← exactB]
    exact div_self (floor i).ne'
  have initial : E₀.RegisteredRollBand R seed (fun _ => 1) J p w s gain base := by
    rw [show (fun _ : I₀ => (1:ℝ)) = fun i => ∑ k, coeff k i from funext fun i => (sum i).symm]
    refine E₀.registered_roll_band_sum R seed J p w s gain coeff
      (fun k => charge k.val (prices.2.2 k.val)) ?_
    intro k
    exact sample k.val (Nat.le_of_lt_succ k.isLt) (prices.2.2 k.val)
      (fun i a => f i a k) (fun i a => paid i a k)
  intro l
  induction l with
  | zero => exact initial
  | succ l ih =>
    let t := registeredSignedTrial B response l
    let g := E₀.registeredRollMass R seed t order p s gain
    have extra : ∀ i a, ForcingJet J w (O i) (O i) (g i a) (price (cost l)) :=
      E₀.registered_roll_mass_price R seed t order J p w s gain (cost l) gp bumps count
        rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number cut damping
        angular masses full «hull» ordinary gaussian ih
    let b := fun i : I₀ => gain * (((s:ℝ)/(w:ℝ))^0 * g i.1 (loc i).1 (c i)) / B i
    have more : E₀.RegisteredRollBand R seed b J p w s gain (charge 0 (price (cost l))) :=
      sample 0 (Nat.zero_le _) _ g extra
    have next : registeredSignedTrial B response (l+1) = fun i => 1+b i := by
      funext i
      apply mul_right_cancel₀ (floor i).ne'
      change registeredSignedStep B response t i * B i = (1+b i) * B i
      have eq := E₀.registered_roll_mass_step R order p s step gain gp seed B floor t i
      rw [add_mul,one_mul]
      dsimp only [b]
      rw [div_mul_cancel₀ _ (floor i).ne',pow_zero,one_mul]
      exact eq
    rw [next]
    exact E₀.registered_roll_band_add R seed J p w s gain _ _ _ _ initial more

#print axioms ReachedGaussianPartition.registered_roll_iterate

set_option maxHeartbeats 180000000 in
/-- On the purchased grid the signed equations have a positive simultaneous
solution, with a quantitative error at every finite iteration. The mean
uses only the residual window of that solution. Its two physical charges are
independent of the residual window. -/
theorem RegisteredFailedStage.radial_roll_fourth_iterated_aggregate
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ) (B K : ℝ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    (deg J₀ : ℕ) (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*P.β)
    (mass joint rate value rawCap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (oneCoord : 1 ≤ coord)
    (span : ℝ) (ht : 0 < span/128)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (uLabel : U.label = sampledPrimaryLabel) :
    let stage := failed.stage
    let N := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let a := site.amplitude
    let expo := blockExponent stage
    let p := depth-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^expo),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^expo)^(-3:ℝ)*a^(-(expo/32))
    let d := Real.sqrt (secondaryAmplitude a ^ expo)
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geo J sheets mass joint rate value
      rawCap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^P.β,(registered_fourth_charges P site.positive site.small degree).2.2.1⟩
    let base := site.fourthExit stage
    let H₀ := quarticFeedbackOrder N depth
    let tariff := fun k : ℕ => (2:ℝ)^(k+1)*materialNativeAmplitudePrice site.atlas geo (k+1)*
      ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max N 2) shape value (max 1 weightL) μ
    let budget := registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition base J)
    let initial := ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * unitRoom))
    let fee := registeredRollUnitBill tensor site.atlas geo J p sheets rate value mass joint rawCap
      (γ/2) slow hr (half_pos hγ) initial
    let tags₁ := registeredReturnCount n M L sheets*slots
    let native₁ := packetTransitionPrice (site.transition H₀) H₀ *
      spatialPrimaryNativePrice H₀ value.toNNReal shape.toNNReal
    let proj₁ := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let threshold₁ := registered_joint_exit_threshold (n:=n) stage p tags₁ mass prices
      (zero_le_one.trans mpos) native₁ proj₁ 1
    a ≤ ((registered_roll_threshold stage fee).choose:ℝ) →
    a ≤ (threshold₁.choose:ℝ) →
    J ≤ J₀ → r = radius*a^P.β → (w:ℝ) ≤ span/128 →
    (∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) →
    a ≤ (registeredJointMotionThreshold h tensor site.atlas geo stage J p N sheets
      rate value mass joint rawCap (γ/2) slow hr (half_pos hγ) B K initial : ℝ) →
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geo p N (deg+1) sheets P
      mass joint rate value rawCap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geo p N deg sheets P
      mass joint rate value rawCap γ slow radius cost coord hr hγ).choose →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    let v : Pos := ⟨span/128,ht⟩
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window span B K) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets v span rawCap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Y₀ ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ v Y₀ joint) →
    (∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost) →
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let exit : Site := {base with demand := T}
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N depth 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots,
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar P.secondary
      (x:=expo) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∃ repaired : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let W₀ := secondarySiteLatticeWeight atoms repaired (fun _ => base.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let fine : Pos := ⟨Real.sqrt base.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    let address := E₀.chargedGridPhaseData F order step fine atoms
    ∃ (src : Fin W₀.weight.count → FixedGaussianMaterial exit) (t : Fin W₀.weight.count → ℝ),
    (∀ a, (src a).width = fine) ∧
    (∀ i, (src i).source = (address i).1 ∧
      (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude F (roomAt i)) ∧
      ∀ y ∈ (src i).body, ∀ j, |(y-(address i).2.1) j| ≤ (fine:ℝ)*(3/a^P.β)) ∧
    (∀ i, (src i).center = (address i).2.1 ∧ (src i).frequency = (address i).2.2) ∧
    (∀ i, 0 ≤ t i) ∧
    let ρ := fun i => Real.sqrt (a^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, W₀.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) ∧
    (∀ i, W₀.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) ∧
    let η := d
    let I₀ := E₀.registeredSheetIndex F step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex F i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength F order p scalar i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn F (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage F E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let density := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p d density
    let rem := fun (j : I₀) (o : L) (y : X) =>
      let ob := base.chart o
      ∑ m : Fin (p+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (p-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution F E₀ order 1 l 0 i).val y)
    let δ : Pos := ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
    (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
    ∃ u : I₀ → ℝ, (∀ j, 0 < u j) ∧ (∀ j, |u j - 1| ≤ η/(1-η)) ∧ (∀ j, u j ≤ 2) ∧
      (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
      (∀ k : ℕ, ∀ j, |u j - registeredSignedTrial strength response k j| ≤ d^k) ∧
    let v₀ := registeredSignedTrial strength response (J/4097+1)
    (∀ charge : ℕ → ℝ → ℝ, J+p ≤ J₀ →
      E₀.RegisteredRollSampling F step w
        ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
        J p gain column strength charge →
      let price₀ := registeredRollMassPrice tensor site.atlas geo J p sheets rate value mass joint
        rawCap (γ/2) slow hr (half_pos hγ)
      let rootCost := ∑ k : Fin (p+1), charge k.val (prices.2.2 k.val)
      let recursion := registeredRollIterationCost rootCost (fun C => charge 0 (price₀ C))
      (∀ l : ℕ, E₀.RegisteredRollBand F column (registeredSignedTrial strength response l)
        J p w ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
        gain (recursion l)) ∧
      ∀ i, WeightedJetBound J w (E₀.equation F i).domain
        (fun z => ∑ j, v₀ j • (column j).chartRead i z) (gain*recursion (J/4097+1))) ∧
    (∀ i, ForcingJet J w (E₀.equation F i).domain (E₀.equation F i).domain
      (fun z => ∑ j, (u j-v₀ j) • (column j).chartRead i z) (gain*|initial|)) ∧
    (∀ C : ℝ, ∀ hc : 0 ≤ C, registeredFourthResidualDemand n stage < ((deg+1:ℕ):ℝ)*P.β →
      a ≤ ((registered_fourth_residual_exit_threshold tensor site.atlas geo P N (deg+1) sheets
        rate value mass joint hr rawCap (γ/2) slow (C+|initial|) (half_pos hγ)
        (add_nonneg hc (abs_nonneg initial)) deg cost coord radius).choose:ℝ) →
      (∀ i, WeightedJetBound J w (E₀.equation F i).domain
        (fun z => ∑ j, v₀ j • (column j).chartRead i z) (gain*C)) →
      ∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) ∧
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let W := secondarySiteLatticeWeight atoms fresh (fun _ => base.δ)
    let index := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
    let key := fun i : Fin W₀.weight.count => ((Fintype.equivFin index).symm i).1
    let t₁ := fun i => u (key i) * t i
    let ρ₁ := fun i => Real.sqrt (a^((n:ℝ)*P.β)) * Real.sqrt (t₁ i)
    ((∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) →
     ∀ (H₁ : Weight), H₁.weight.mean = 0 →
      (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
        H₁.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
      Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U
        (V.appendModes W) (Z.appendModes H₁))) ∧
    ((∀ i, W.weight.realField i = ρ₁ i • (src i).onManifold (src i).nativeReal) ∧
     (∀ i, W.weight.imagField i = ρ₁ i • (src i).onManifold (src i).nativeImag) ∧
     (∀ o z, z ∈ site.obs o → (∑ j, registeredPrimaryPositionPrice base W N o z j) ≤
        11*a^(-1/40:ℝ)) ∧
     let v₁ := registeredSignedTrial strength response (radialTrialDepth n stage)
     let active := activeIntegerPacketModes exit.chart (fun i => (src i).source) (fun i => (src i).body)
     a ≤ ((radial_net_trial_gate n stage N μ (max 1 weightL) 22
       (zero_le_one.trans (le_max_left _ _)) (by norm_num)).choose:ℝ) →
     (∀ o z, z ∈ site.obs o → ∀ v w : X, ∀ k ≤ N,
       base.δ^k * ‖∑ i ∈ active o z, (Real.sqrt (v₁ (key i))*ρ i) •
         iteratedFDeriv ℝ k (radialSlotRead (src i) o v w) z‖ ≤
         (10*a^(13/8:ℝ))*(‖v‖*‖w‖)) →
     W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
     ∀ o z, z ∈ site.obs o → Nonempty (QuarticWeightPrices 0 0 W.weight site.reference
       (site.chart o) z N (Real.sqrt a) site.σ a base.δ 11 11)) ∧
    (((∀ i, W.weight.realField i = ρ₁ i • (src i).onManifold (src i).nativeReal) ∧
     (∀ i, W.weight.imagField i = ρ₁ i • (src i).onManifold (src i).nativeImag) ∧
     W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
     ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
       site.reference (site.chart b) z N (Real.sqrt a) site.σ a base.δ 11 11)) ∨
    ∃ i, RegisteredJointExcess (src i) N δ cap₀ (a^(199/100:ℝ)) ∧
      RegisteredProjectionWitness (src i) (registeredProjectionLevel N (N+(depth-520+1))
        (registeredKPrice (N+(depth-520+1)) shape value (max 1 weightL) μ)
        (a^(199/100:ℝ)))) := by
  classical
  intro stage N depth site a expo p J w gain d geo prices scalar step base H₀
    tariff V₁ repair shape cap₀ budget unitRoom pull initial fee tags₁ native₁ proj₁ threshold₁ reserve entry₁ enough radiusEq thin inside gate entry early
    R v rows raw rooms frozen live T exit bill cheap paid smoothT prior
  have hg : 1 ≤ gain := (registered_fourth_charges P site.positive site.small degree).1
  have gp : 0 < gain := one_pos.trans_le hg
  have reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target := by
    intro ob ho
    have back : ContDiffOn ℝ ∞ (gain • (gain⁻¹ • chartTensorField ob T.val)) ob.target :=
      (smoothT ob ho).const_smul gain
    rwa [smul_smul,mul_inv_cancel₀ gp.ne',one_smul] at back
  have le : 128*(w:ℝ) ≤ span := by linarith only [thin]
  have fit (x : M) : 32*(w:ℝ) ≤ (R x).radius := (R x).fourth_receipt_fit (raw x) le
  have counts (x : M) : (R x).packet.count ≤ sheets := by
    obtain ⟨m,keys,smallCount,_⟩ := (raw x).2.2.2
    have eq := Fintype.card_congr keys
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans smallCount
  obtain ⟨E₀,kept,bumps,within,admitted⟩ := exists_fourth_flight_partition R P T reg
    (fun x => (raw x).2.1) fit
  let F := fun x => (R x).fourthCell stage T reg w (fit x)
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates packets prim atoms
  have pricesAt (x : M) := (R x).fourth_cell_restrict T reg stage enough
    (w:=w) (v:=v) thin (fit x) le (rows x) (rooms x)
  have template (x : M) := (R x).fourth_cell_template T reg stage enough
    (w:=w) (v:=v) thin (raw x) (fit x)
  have width : secondaryAmplitude a ^ expo = base.δ := (secondaryAmplitude_angular site.positive P).2.2.2
  obtain ⟨repaired,gridBuy,src,t,widths,located,idents,tnn,re,im,data,tariffs,buy⟩ :=
    RegisteredFailedStage.radial_roll_grid_quote_intensity
      (h:=h) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor sheets slots
      R counts (fun x => (raw x).2.2.1) (fun x => (raw x).2.1)
      rate value hr (fun x => ⟨(rooms x).1,(rooms x).2.1⟩) T reg fit E₀ kept bumps
      order deg scalar arity layout packets
  refine ⟨repaired,?_⟩
  intro W₀ roomAt fine address
  refine ⟨src,t,widths,located,idents,tnn,?_⟩
  intro ρ
  refine ⟨re,im,?_⟩
  intro η I₀ loc c strength column history weight density response rem δ
  let s : Pos := ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
  have plen : p ≤ J := by unfold J; omega
  have rank : J ≤ H₀ := (registered_joint_signed_orders n stage N).2
  obtain ⟨m,keys,number,cut,damping,lawBound,masses,full,«hull»,ordinary,gaussian,wide⟩ :=
    E₀.registered_joint_signed_inputs F order J J sheets le_rfl w s within
      mass joint rate value rawCap γ slow (fun x => (pricesAt x).2) template
  have jets := E₀.registered_joint_signed_density F order p J
    (quarticFeedbackSourceOrder N depth 2) sheets plen (fourthExitSlope_order n stage N).1 w bumps
    rate value mass joint rawCap γ slow gain hr mpos hγ oneSlow hg m keys number
    (fun i => (template i.val).1) (fun x => (pricesAt x).2) full «hull» wide
    bill cheap paid smoothT
  have start := E₀.registered_joint_signed_start_at F order p J H₀ sheets rank step w s
    atoms prim repaired mass gain (d^2*budget) mpos prices (registeredJointSignedRadius p mass gain prices)
    le_rfl lawBound masses jets gridBuy
  have responseCap : ∀ i : I₀, ∑ j, |response i j| ≤ gain*(d^2*fee) :=
    E₀.registered_roll_response F order step atoms prim repaired p J sheets plen w s within bumps
      gain budget gp.le prices sheets rate value mass joint rawCap (γ/2) slow hr mpos (half_pos hγ)
      oneSlow m keys number cut damping start lawBound masses full «hull» ordinary gaussian
  have lower := E₀.registered_joint_fourth_floor F P order N deg sheets degree mass joint rate
    value rawCap γ slow hr hγ B K mpos oneSlow entry bumps within (fun x => (pricesAt x).2)
    template bill cheap paid smoothT
  have floor := (E₀.registered_joint_floor_budget F order p scalar s step gp lower).1
  have atNode (i : I₀) : gain/2 ≤ strength i := by
    have mem : c i ∈ (E₀.equation F i.1).domain :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (F i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    exact lower i.1 (loc i).1 ⟨c i,mem⟩
  have positive (i : I₀) : 0 < strength i := (half_pos gp).trans_le (atNode i)
  obtain ⟨tiny,bound⟩ := (registered_roll_threshold stage fee).choose_spec a site.positive reserve
  change d < 1/2 at tiny
  have normRow (i : I₀) : ∑ j, |response i j| ≤ η * strength i :=
    (responseCap i).trans (bound gain _ gp.le (atNode i))
  obtain ⟨u,upos,close,solve,_⟩ := registered_slot_feedback strength positive response tiny normRow
  have upper (i : I₀) : u i ≤ 2 := by
    have small : d/(1-d) ≤ 1 := (div_le_one (by linarith only [tiny] : 0 < 1-d)).mpr
      (by linarith only [tiny])
    linarith only [(abs_le.mp (close i)).2,small]
  have trialError : ∀ k : ℕ, ∀ j, |u j - registeredSignedTrial strength response k j| ≤ d^k := registered_signed_trial_gap strength response positive s.property.le tiny normRow
    u close solve
  obtain ⟨fields,supp,germs,identity⟩ := E₀.registered_signed_upgrade_of_balance_at F order
    step atoms repaired p p scalar P.secondary (x:=expo) (Or.inl rfl) d u upos solve floor
  refine ⟨normRow,u,upos,close,upper,solve,trialError,?_⟩
  intro v₀
  have one : (s:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have plainStart := E₀.registered_roll_motion_start F order step atoms prim repaired
    (d:=s) (sheets:=sheets) (radius:=registeredJointSignedRadius p mass gain prices) one
    (registered_roll_gram_cost_nonneg H₀ V₁ (registeredRollProfilePrice n H₀ V₁)) start
  let price := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass gain prices ^ 2 * budget
  have unit := E₀.registered_joint_history_initial F order step atoms prim repaired J w s bumps one
    price plainStart
  have scale : ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*(pull*price)) = gain*initial :=
    (registered_joint_signed_unit (n:=n) p sheets mass gain budget prices
      (zero_le_one.trans mpos) gp.le ‖integerFeedbackStressRead tensor‖
      (physicalMaterialOverlap (n:=n) M L:ℝ) pull 0).1
  have norm (t : I₀ → ℝ) (ht : ∀ j, |t j| ≤ 1) (i : ↥E₀.labels) :
      WeightedJetBound J s (E₀.equation F i).domain
        (fun z => ∑ j, t j • (column j).chartRead i z) (gain*initial) := by
    rw [← scale]
    exact unit t ht i
  have shift : d^(J/4097+1)*((w:ℝ)/d)^J ≤ 1 := by
    simpa only [one_mul] using registered_roll_mesh_power site.positive site.small stage J
      (η:=d) s.property.le (r:=1) (pow_one d).le
  have tail (i : ↥E₀.labels) :
      ForcingJet J w (E₀.equation F i).domain (E₀.equation F i).domain
        (fun z => ∑ j, (u j-v₀ j) • (column j).chartRead i z) (gain*|initial|) := by
    have rawTail := registered_roll_trial_error J s w within (E₀.equation F i).domain
      (E₀.equation F i).openDomain (fun j => (column j).chartRead i)
      (fun j => ((column j).smooth i).contDiffOn) (fun t ht => norm t ht i) u v₀
      (pow_pos s.property (J/4097+1)) (trialError _) shift
    exact rawTail.increase (mul_le_mul_of_nonneg_left (le_abs_self initial) gp.le)
  refine ⟨?_,tail,?_,?_⟩
  · intro charge high sampled
    have larger (x : M) := (R x).fourth_cell_restrict T reg stage high
      (w:=w) (v:=v) thin (fit x) le (rows x) (rooms x)
    have broad (x : M) := (R x).fourth_cell_template T reg stage high
      (w:=w) (v:=v) thin (raw x) (fit x)
    obtain ⟨m₁,keys₁,number₁,cut₁,damping₁,law₁,mass₁,full₁,hull₁,_,_,wide₁⟩ :=
      E₀.registered_joint_signed_inputs F order (J+p) (J+p) sheets le_rfl w s within
        mass joint rate value rawCap γ slow (fun x => (larger x).2) broad
    have all := E₀.registered_roll_iterate F order J p step w s gain gp prices column bumps
      sheets rate value mass joint rawCap (γ/2) slow hr mpos (half_pos hγ) oneSlow
      m₁ keys₁ number₁ cut₁ damping₁ law₁ mass₁ full₁ hull₁ wide₁
      (fun i => (larger i.val).2.2.2.2) jets positive charge sampled
    intro price₀ rootCost recursion
    refine ⟨all,?_⟩
    intro i
    simpa only [pow_zero,one_mul,Nat.add_zero] using
      all (J/4097+1) 0 (Nat.zero_le _) i
  · intro C hc angle orderLimit trial
    have actual (i : ↥E₀.labels) := registered_roll_trial_buy J w (E₀.equation F i).domain
      (E₀.equation F i).openDomain (fun j => (column j).chartRead i)
      (fun j => ((column j).smooth i).contDiffOn) u v₀ (tail i) (trial i)
    have rn : 0 ≤ radius := by
      by_contra! hn
      exact (mul_neg_of_neg_of_pos hn (Real.rpow_pos_of_pos site.positive P.β)).not_ge
        (show 0 ≤ radius*a^P.β by rw [← radiusEq]; exact nn)
    have held : ∀ i : ↥E₀.labels, E₀.width i.val ≤ 16 := by
      intro i
      rw [congrFun kept i.val]
      change 32*(w:ℝ)/2 ≤ 16
      linarith only [bumps.choose_spec.1]
    exact E₀.registered_fourth_exit_window F order N (deg+1) sheets scalar P width
      rate value mass joint hr mpos rawCap (γ/2) slow (C+|initial|) (half_pos hγ) oneSlow
      (add_nonneg hc (abs_nonneg initial)) deg slots cost coord radius rn radiusEq angle angle
      m keys number cut damping lawBound masses full «hull» arity layout
      (fun i k hk => (R i.val).fourth_frozen T reg stage w (fit i.val) (frozen i.val k hk))
      oneCoord (fun i => (coordinates i).1) (fun i => (coordinates i).2) held orderLimit bumps
      wide (fun i => (pricesAt i.val).2.2.2.2) (admitted order) packets column u floor actual
  intro fresh W index key t₁ ρ₁
  constructor
  · intro window
    refine ReachedGaussianPartition.registered_joint_fourth_mean base phase wave U V Z F E₀ P
      order N deg sheets degree mass joint rate value rawCap γ slow hr hγ B K mpos oneSlow
      radius cost coord nn radiusEq oneCoord seed err mov uLabel sheets budget width inside
      gate entry early bumps within (admitted order) counts (fun x => (pricesAt x).1)
      (fun x => (pricesAt x).2) template bill cheap paid smoothT prior arity layout
      (fun i k hk => (R i.val).fourth_frozen T reg stage w (fit i.val) (frozen i.val k hk))
      coordinates slots packets repaired ?_ src ρ located re im u η tiny upos close
      fields supp germs (fun o => (identity o).1) window (fun _ => base.δ)
    intro r₀ J₁ table law sheet angular perSlot density₁ fits
    exact E₀.registered_roll_motion_start F order step atoms prim repaired
      (d:=s) (sheets:=sheets) (radius:=r₀) (within.trans bumps.choose_spec.1)
      (registered_roll_gram_cost_nonneg H₀ V₁ (registeredRollProfilePrice n H₀ V₁))
      (gridBuy r₀ J₁ table law sheet angular perSlot density₁ fits)
  let limit₁ := registeredJointExitRadius p mass gain prices
  let err₁ := registeredJointExitError a site.positive 1
  let A₁ := spatialPrimaryTotalPrice n tags₁ 1 2 limit₁
  have moveLast : A₁*native₁*a^(3/160:ℝ) ≤ 11 ∧
      A₁*(proj₁*(err₁:ℝ))*a^(3/160:ℝ) ≤ 11 :=
    threshold₁.choose_spec a site.positive entry₁ site.small
  have plain : registeredJointSignedRadius p mass gain prices ≤ (limit₁:ℝ) :=
    registered_joint_signed_radius_le p mass gain prices (Real.sqrt 2)
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2))
  have enlarged : Real.sqrt 2 * registeredJointSignedRadius p mass gain prices ≤ (limit₁:ℝ) :=
    le_rfl
  have profile : shape ≤ (shape.toNNReal:ℝ) := Real.le_coe_toNNReal _
  have frequency : value ≤ (value.toNNReal:ℝ) := Real.le_coe_toNNReal _
  have priceEq : a^(2:ℝ)*(err₁:ℝ) = a^(199/100:ℝ) := by
    change a^(2:ℝ)*(a^(-(1/100:ℝ))*(1:ℝ)) = _
    rw [mul_one,← Real.rpow_add site.positive,show (2:ℝ) + -(1/100:ℝ) = 199/100 by norm_num]
  let b : ℝ≥0 := ⟨mass,zero_le_one.trans mpos⟩
  have available := buy limit₁ value.toNNReal shape.toNNReal err₁ moveLast.1 moveLast.2
    J (registeredJointSignedFees gain prices) b b lawBound masses jets plain profile frequency
  have spacing : (step:ℝ) = Real.sqrt exit.δ*exit.amplitude^P.β :=
    congrArg (fun x : ℝ => Real.sqrt x*site.amplitude^P.β) width
  have capProfile (i) : (data i).profile ≤ shape.toNNReal := by
    exact_mod_cast (show ((data i).profile:ℝ) ≤ (shape.toNNReal:ℝ) from (tariffs i).1.trans profile)
  have capFrequency (i) : ‖(data i).frequency‖ ≤ (value.toNNReal:ℝ) :=
    (tariffs i).2.trans frequency
  have atomic : ∀ i, t i ≤ (registeredJointSignedRadius p mass gain prices)^2 := available.1
  obtain ⟨freshRe,freshIm,movement⟩ := E₀.radial_charged_movement F P sheets slots order w bumps
    (fun i => counts i.val) step spacing atoms (fun _ _ => le_rfl) repaired N depth
    limit₁ value.toNNReal shape.toNNReal src t widths located data capProfile capFrequency
    re im moveLast.1 (registeredJointSignedRadius p mass gain prices)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) atomic enlarged
    u (fun i => (upos i).le) upper
  refine ⟨⟨freshRe,freshIm,movement,?_⟩,?_⟩
  · intro v₁ active entered finite
    refine RegisteredFailedStage.radial_aggregate_joint_prices failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ exp source atoms repaired strength response positive u entered normRow close
      solve movement ?_
    intro o z hz v₁₀ v₁₁
    change ForcingJet N δ (site.chart o).target {z}
      (fun y => chartTensorField (site.chart o) (linearStrain (I:=IM) site.σ site.reference
        (secondarySiteLatticeWeight atoms
          (fun i l => (repaired i l).reweight (fun _ => v₁ ⟨i,l⟩)) (fun _ => base.δ)).weight.field)
        y v₁₀ v₁₁) ((10*a^(13/8:ℝ))*(‖v₁₀‖*‖v₁₁‖))
    rw [radial_secondary_reweight_eq atoms repaired (fun _ => base.δ) v₁]
    have nn : 0 ≤ (10*a^(13/8:ℝ))*(‖v₁₀‖*‖v₁₁‖) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg site.positive.le _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (radial_trial_projection_jet exit W₀ src ρ (fun i => Real.sqrt (v₁ (key i)))
      re o v₁₀ v₁₁ z hz N nn).mpr (finite o z hz v₁₀ v₁₁)
  refine available.2.imp ?_ ?_
  · intro physical
    obtain ⟨realRead,imagRead,quote⟩ := physical.2 u (fun j => (upos j).le)
    exact ⟨realRead,imagRead,quote (Or.inr ⟨upper,enlarged⟩)⟩
  rintro ⟨i,excess,witness⟩
  refine ⟨i,?_⟩
  rw [← priceEq]
  exact ⟨excess,witness⟩

#print axioms RegisteredFailedStage.radial_roll_fourth_iterated_aggregate

/-- The original alternatives and iteration estimates follow on the same grid. -/
theorem RegisteredFailedStage.radial_roll_fourth_iterated
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ) (B K : ℝ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    (deg J₀ : ℕ) (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*P.β)
    (mass joint rate value rawCap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (oneCoord : 1 ≤ coord)
    (span : ℝ) (ht : 0 < span/128)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (uLabel : U.label = sampledPrimaryLabel) :
    let stage := failed.stage
    let N := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let a := site.amplitude
    let expo := blockExponent stage
    let p := depth-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^expo),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^expo)^(-3:ℝ)*a^(-(expo/32))
    let d := Real.sqrt (secondaryAmplitude a ^ expo)
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geo J sheets mass joint rate value
      rawCap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^P.β,(registered_fourth_charges P site.positive site.small degree).2.2.1⟩
    let base := site.fourthExit stage
    let H₀ := quarticFeedbackOrder N depth
    let tariff := fun k : ℕ => (2:ℝ)^(k+1)*materialNativeAmplitudePrice site.atlas geo (k+1)*
      ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max N 2) shape value (max 1 weightL) μ
    let budget := registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition base J)
    let initial := ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * unitRoom))
    let fee := registeredRollUnitBill tensor site.atlas geo J p sheets rate value mass joint rawCap
      (γ/2) slow hr (half_pos hγ) initial
    let tags₁ := registeredReturnCount n M L sheets*slots
    let native₁ := packetTransitionPrice (site.transition H₀) H₀ *
      spatialPrimaryNativePrice H₀ value.toNNReal shape.toNNReal
    let proj₁ := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let threshold₁ := registered_joint_exit_threshold (n:=n) stage p tags₁ mass prices
      (zero_le_one.trans mpos) native₁ proj₁ 1
    a ≤ ((registered_roll_threshold stage fee).choose:ℝ) →
    a ≤ (threshold₁.choose:ℝ) →
    J ≤ J₀ → r = radius*a^P.β → (w:ℝ) ≤ span/128 →
    (∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) →
    a ≤ (registeredJointMotionThreshold h tensor site.atlas geo stage J p N sheets
      rate value mass joint rawCap (γ/2) slow hr (half_pos hγ) B K initial : ℝ) →
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geo p N (deg+1) sheets P
      mass joint rate value rawCap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geo p N deg sheets P
      mass joint rate value rawCap γ slow radius cost coord hr hγ).choose →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    let v : Pos := ⟨span/128,ht⟩
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window span B K) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets v span rawCap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Y₀ ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ v Y₀ joint) →
    (∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost) →
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let exit : Site := {base with demand := T}
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N depth 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots,
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar P.secondary
      (x:=expo) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∃ repaired : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let W₀ := secondarySiteLatticeWeight atoms repaired (fun _ => base.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let fine : Pos := ⟨Real.sqrt base.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    let address := E₀.chargedGridPhaseData F order step fine atoms
    ∃ (src : Fin W₀.weight.count → FixedGaussianMaterial exit) (t : Fin W₀.weight.count → ℝ),
    (∀ a, (src a).width = fine) ∧
    (∀ i, (src i).source = (address i).1 ∧
      (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude F (roomAt i)) ∧
      ∀ y ∈ (src i).body, ∀ j, |(y-(address i).2.1) j| ≤ (fine:ℝ)*(3/a^P.β)) ∧
    (∀ i, (src i).center = (address i).2.1 ∧ (src i).frequency = (address i).2.2) ∧
    (∀ i, 0 ≤ t i) ∧
    let ρ := fun i => Real.sqrt (a^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, W₀.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) ∧
    (∀ i, W₀.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) ∧
    let η := d
    let I₀ := E₀.registeredSheetIndex F step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex F i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength F order p scalar i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn F (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage F E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let density := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p d density
    let rem := fun (j : I₀) (o : L) (y : X) =>
      let ob := base.chart o
      ∑ m : Fin (p+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (p-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution F E₀ order 1 l 0 i).val y)
    let δ : Pos := ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
    (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
    ∃ u : I₀ → ℝ, (∀ j, 0 < u j) ∧ (∀ j, |u j - 1| ≤ η/(1-η)) ∧ (∀ j, u j ≤ 2) ∧
      (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
      (∀ k : ℕ, ∀ j, |u j - registeredSignedTrial strength response k j| ≤ d^k) ∧
    let v₀ := registeredSignedTrial strength response (J/4097+1)
    (∀ charge : ℕ → ℝ → ℝ, J+p ≤ J₀ →
      E₀.RegisteredRollSampling F step w
        ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
        J p gain column strength charge →
      let price₀ := registeredRollMassPrice tensor site.atlas geo J p sheets rate value mass joint
        rawCap (γ/2) slow hr (half_pos hγ)
      let rootCost := ∑ k : Fin (p+1), charge k.val (prices.2.2 k.val)
      let recursion := registeredRollIterationCost rootCost (fun C => charge 0 (price₀ C))
      (∀ l : ℕ, E₀.RegisteredRollBand F column (registeredSignedTrial strength response l)
        J p w ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
        gain (recursion l)) ∧
      ∀ i, WeightedJetBound J w (E₀.equation F i).domain
        (fun z => ∑ j, v₀ j • (column j).chartRead i z) (gain*recursion (J/4097+1))) ∧
    (∀ i, ForcingJet J w (E₀.equation F i).domain (E₀.equation F i).domain
      (fun z => ∑ j, (u j-v₀ j) • (column j).chartRead i z) (gain*|initial|)) ∧
    (∀ C : ℝ, ∀ hc : 0 ≤ C, registeredFourthResidualDemand n stage < ((deg+1:ℕ):ℝ)*P.β →
      a ≤ ((registered_fourth_residual_exit_threshold tensor site.atlas geo P N (deg+1) sheets
        rate value mass joint hr rawCap (γ/2) slow (C+|initial|) (half_pos hγ)
        (add_nonneg hc (abs_nonneg initial)) deg cost coord radius).choose:ℝ) →
      (∀ i, WeightedJetBound J w (E₀.equation F i).domain
        (fun z => ∑ j, v₀ j • (column j).chartRead i z) (gain*C)) →
      ∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) ∧
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let W := secondarySiteLatticeWeight atoms fresh (fun _ => base.δ)
    let index := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
    let key := fun i : Fin W₀.weight.count => ((Fintype.equivFin index).symm i).1
    let t₁ := fun i => u (key i) * t i
    let ρ₁ := fun i => Real.sqrt (a^((n:ℝ)*P.β)) * Real.sqrt (t₁ i)
    ((∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) →
     ∀ (H₁ : Weight), H₁.weight.mean = 0 →
      (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
        H₁.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
      Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U
        (V.appendModes W) (Z.appendModes H₁))) ∧
    (((∀ i, W.weight.realField i = ρ₁ i • (src i).onManifold (src i).nativeReal) ∧
     (∀ i, W.weight.imagField i = ρ₁ i • (src i).onManifold (src i).nativeImag) ∧
     W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
     ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
       site.reference (site.chart b) z N (Real.sqrt a) site.σ a base.δ 11 11)) ∨
    ∃ i, RegisteredJointExcess (src i) N δ cap₀ (a^(199/100:ℝ)) ∧
      RegisteredProjectionWitness (src i) (registeredProjectionLevel N (N+(depth-520+1))
        (registeredKPrice (N+(depth-520+1)) shape value (max 1 weightL) μ)
        (a^(199/100:ℝ)))) := by
  classical
  intro stage N depth site a expo p J w gain d geo prices scalar step base H₀
    tariff V₁ repair shape cap₀ budget unitRoom pull initial fee tags₁ native₁ proj₁ threshold₁ reserve entry₁ enough radiusEq thin inside gate entry early
    R v rows raw rooms frozen live T exit bill cheap paid smoothT prior
  obtain ⟨reg,fit,E₀,kept,bumps,grid⟩ :=
    RegisteredFailedStage.radial_roll_fourth_iterated_aggregate
      (h:=h) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor sheets slots B K
      deg J₀ degree mass joint rate value rawCap γ slow hr hγ mpos oneSlow
      radius cost coord nn oneCoord span ht seed err mov phase wave U V Z uLabel
      reserve entry₁ enough radiusEq thin inside gate entry early R rows raw rooms frozen
      bill cheap paid smoothT prior
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates packets prim atoms
  obtain ⟨repaired,src,t,widths,located,idents,tnn,re,im,normRow,u,upos,close,upper,
    solve,estimate,all,tail,read,mean,_,finish⟩ := grid order arity layout coordinates packets
  exact ⟨repaired,src,t,widths,located,idents,tnn,re,im,normRow,u,upos,close,upper,
    solve,estimate,all,tail,read,mean,finish⟩

#print axioms RegisteredFailedStage.radial_roll_fourth_iterated

set_option maxHeartbeats 180000000 in
/-- On the purchased grid the signed equations have a positive simultaneous
solution, with a quantitative error at every finite iteration. The mean
uses only the residual window of that solution. Its two physical charges are
independent of the residual window. -/
theorem RegisteredFailedStage.radial_roll_fourth_trial
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ) (B K : ℝ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    (deg J₀ : ℕ) (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*P.β)
    (mass joint rate value rawCap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (oneCoord : 1 ≤ coord)
    (span : ℝ) (ht : 0 < span/128)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (uLabel : U.label = sampledPrimaryLabel) :
    let stage := failed.stage
    let N := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let a := site.amplitude
    let expo := blockExponent stage
    let p := depth-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^expo),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^expo)^(-3:ℝ)*a^(-(expo/32))
    let d := Real.sqrt (secondaryAmplitude a ^ expo)
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geo J sheets mass joint rate value
      rawCap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^P.β,(registered_fourth_charges P site.positive site.small degree).2.2.1⟩
    let base := site.fourthExit stage
    let H₀ := quarticFeedbackOrder N depth
    let tariff := fun k : ℕ => (2:ℝ)^(k+1)*materialNativeAmplitudePrice site.atlas geo (k+1)*
      ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max N 2) shape value (max 1 weightL) μ
    let budget := registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition base J)
    let initial := ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * unitRoom))
    let fee := registeredRollUnitBill tensor site.atlas geo J p sheets rate value mass joint rawCap
      (γ/2) slow hr (half_pos hγ) initial
    let tags₁ := registeredReturnCount n M L sheets*slots
    let native₁ := packetTransitionPrice (site.transition H₀) H₀ *
      spatialPrimaryNativePrice H₀ value.toNNReal shape.toNNReal
    let proj₁ := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let threshold₁ := registered_joint_exit_threshold (n:=n) stage p tags₁ mass prices
      (zero_le_one.trans mpos) native₁ proj₁ 1
    a ≤ ((registered_roll_threshold stage fee).choose:ℝ) →
    a ≤ (threshold₁.choose:ℝ) →
    J ≤ J₀ → r = radius*a^P.β → (w:ℝ) ≤ span/128 →
    (∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) →
    a ≤ (registeredJointMotionThreshold h tensor site.atlas geo stage J p N sheets
      rate value mass joint rawCap (γ/2) slow hr (half_pos hγ) B K initial : ℝ) →
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geo p N (deg+1) sheets P
      mass joint rate value rawCap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geo p N deg sheets P
      mass joint rate value rawCap γ slow radius cost coord hr hγ).choose →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    let v : Pos := ⟨span/128,ht⟩
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window span B K) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets v span rawCap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Y₀ ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ v Y₀ joint) →
    (∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost) →
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let exit : Site := {base with demand := T}
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N depth 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots,
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar P.secondary
      (x:=expo) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∃ repaired : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let W₀ := secondarySiteLatticeWeight atoms repaired (fun _ => base.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let fine : Pos := ⟨Real.sqrt base.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    let address := E₀.chargedGridPhaseData F order step fine atoms
    ∃ (src : Fin W₀.weight.count → FixedGaussianMaterial exit) (t : Fin W₀.weight.count → ℝ),
    (∀ a, (src a).width = fine) ∧
    (∀ i, (src i).source = (address i).1 ∧
      (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude F (roomAt i)) ∧
      ∀ y ∈ (src i).body, ∀ j, |(y-(address i).2.1) j| ≤ (fine:ℝ)*(3/a^P.β)) ∧
    (∀ i, (src i).center = (address i).2.1 ∧ (src i).frequency = (address i).2.2) ∧
    (∀ i, 0 ≤ t i) ∧
    let ρ := fun i => Real.sqrt (a^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, W₀.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) ∧
    (∀ i, W₀.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) ∧
    let η := d
    let I₀ := E₀.registeredSheetIndex F step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex F i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength F order p scalar i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn F (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage F E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let density := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p d density
    let rem := fun (j : I₀) (o : L) (y : X) =>
      let ob := base.chart o
      ∑ m : Fin (p+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (p-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution F E₀ order 1 l 0 i).val y)
    let δ : Pos := ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
    (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
    ∃ u : I₀ → ℝ, (∀ j, 0 < u j) ∧ (∀ j, |u j - 1| ≤ η/(1-η)) ∧ (∀ j, u j ≤ 2) ∧
      (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
      (∀ k : ℕ, ∀ j, |u j - registeredSignedTrial strength response k j| ≤ d^k) ∧
    let v₀ := registeredSignedTrial strength response (J/4097+1)
    (∀ i, ForcingJet J w (E₀.equation F i).domain (E₀.equation F i).domain
      (fun z => ∑ j, (u j-v₀ j) • (column j).chartRead i z) (gain*|initial|)) ∧
    (∀ C : ℝ, ∀ hc : 0 ≤ C, registeredFourthResidualDemand n stage < ((deg+1:ℕ):ℝ)*P.β →
      a ≤ ((registered_fourth_residual_exit_threshold tensor site.atlas geo P N (deg+1) sheets
        rate value mass joint hr rawCap (γ/2) slow (C+|initial|) (half_pos hγ)
        (add_nonneg hc (abs_nonneg initial)) deg cost coord radius).choose:ℝ) →
      (∀ i, WeightedJetBound J w (E₀.equation F i).domain
        (fun z => ∑ j, v₀ j • (column j).chartRead i z) (gain*C)) →
      ∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) ∧
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let W := secondarySiteLatticeWeight atoms fresh (fun _ => base.δ)
    let index := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
    let key := fun i : Fin W₀.weight.count => ((Fintype.equivFin index).symm i).1
    let t₁ := fun i => u (key i) * t i
    let ρ₁ := fun i => Real.sqrt (a^((n:ℝ)*P.β)) * Real.sqrt (t₁ i)
    ((∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) →
     ∀ (H₁ : Weight), H₁.weight.mean = 0 →
      (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
        H₁.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
      Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U
        (V.appendModes W) (Z.appendModes H₁))) ∧
    (((∀ i, W.weight.realField i = ρ₁ i • (src i).onManifold (src i).nativeReal) ∧
     (∀ i, W.weight.imagField i = ρ₁ i • (src i).onManifold (src i).nativeImag) ∧
     W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
     ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
       site.reference (site.chart b) z N (Real.sqrt a) site.σ a base.δ 11 11)) ∨
    ∃ i, RegisteredJointExcess (src i) N δ cap₀ (a^(199/100:ℝ)) ∧
      RegisteredProjectionWitness (src i) (registeredProjectionLevel N (N+(depth-520+1))
        (registeredKPrice (N+(depth-520+1)) shape value (max 1 weightL) μ)
        (a^(199/100:ℝ)))) := by
  classical
  intro stage N depth site a expo p J w gain d geo prices scalar step base H₀
    tariff V₁ repair shape cap₀ budget unitRoom pull initial fee tags₁ native₁ proj₁ threshold₁ reserve entry₁ enough radiusEq thin inside gate entry early
    R v rows raw rooms frozen live T exit bill cheap paid smoothT prior
  obtain ⟨reg,fit,E₀,kept,bumps,grid⟩ :=
    RegisteredFailedStage.radial_roll_fourth_iterated
      (h:=h) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor sheets slots B K
      deg J₀ degree mass joint rate value rawCap γ slow hr hγ mpos oneSlow
      radius cost coord nn oneCoord span ht seed err mov phase wave U V Z uLabel
      reserve entry₁ enough radiusEq thin inside gate entry early R rows raw rooms frozen
      bill cheap paid smoothT prior
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates packets prim atoms
  obtain ⟨repaired,src,t,widths,located,idents,tnn,re,im,normRow,u,upos,close,upper,
    solve,estimate,_,tail,read,finish⟩ := grid order arity layout coordinates packets
  exact ⟨repaired,src,t,widths,located,idents,tnn,re,im,normRow,u,upos,close,upper,
    solve,estimate,tail,read,finish⟩

#print axioms RegisteredFailedStage.radial_roll_fourth_trial

set_option maxHeartbeats 180000000 in
/-- On the purchased grid the signed equations have a positive simultaneous
solution, with a quantitative error at every finite iteration. The mean
uses only the residual window of that solution. Its two physical charges are
independent of the residual window. -/
theorem RegisteredFailedStage.radial_roll_fourth_purchased
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ) (B K : ℝ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    (deg J₀ : ℕ) (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*P.β)
    (mass joint rate value rawCap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (oneCoord : 1 ≤ coord)
    (span : ℝ) (ht : 0 < span/128)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (uLabel : U.label = sampledPrimaryLabel) :
    let stage := failed.stage
    let N := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let a := site.amplitude
    let expo := blockExponent stage
    let p := depth-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^expo),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^expo)^(-3:ℝ)*a^(-(expo/32))
    let d := Real.sqrt (secondaryAmplitude a ^ expo)
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geo J sheets mass joint rate value
      rawCap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^P.β,(registered_fourth_charges P site.positive site.small degree).2.2.1⟩
    let base := site.fourthExit stage
    let H₀ := quarticFeedbackOrder N depth
    let tariff := fun k : ℕ => (2:ℝ)^(k+1)*materialNativeAmplitudePrice site.atlas geo (k+1)*
      ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max N 2) shape value (max 1 weightL) μ
    let budget := registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition base J)
    let initial := ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * unitRoom))
    let fee := registeredRollUnitBill tensor site.atlas geo J p sheets rate value mass joint rawCap
      (γ/2) slow hr (half_pos hγ) initial
    let tags₁ := registeredReturnCount n M L sheets*slots
    let native₁ := packetTransitionPrice (site.transition H₀) H₀ *
      spatialPrimaryNativePrice H₀ value.toNNReal shape.toNNReal
    let proj₁ := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let threshold₁ := registered_joint_exit_threshold (n:=n) stage p tags₁ mass prices
      (zero_le_one.trans mpos) native₁ proj₁ 1
    a ≤ ((registered_roll_threshold stage fee).choose:ℝ) →
    a ≤ (threshold₁.choose:ℝ) →
    J ≤ J₀ → r = radius*a^P.β → (w:ℝ) ≤ span/128 →
    (∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) →
    a ≤ (registeredJointMotionThreshold h tensor site.atlas geo stage J p N sheets
      rate value mass joint rawCap (γ/2) slow hr (half_pos hγ) B K initial : ℝ) →
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geo p N (deg+1) sheets P
      mass joint rate value rawCap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geo p N deg sheets P
      mass joint rate value rawCap γ slow radius cost coord hr hγ).choose →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    let v : Pos := ⟨span/128,ht⟩
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window span B K) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets v span rawCap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Y₀ ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ v Y₀ joint) →
    (∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost) →
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let exit : Site := {base with demand := T}
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N depth 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots,
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar P.secondary
      (x:=expo) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∃ repaired : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let W₀ := secondarySiteLatticeWeight atoms repaired (fun _ => base.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let fine : Pos := ⟨Real.sqrt base.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    let address := E₀.chargedGridPhaseData F order step fine atoms
    ∃ (src : Fin W₀.weight.count → FixedGaussianMaterial exit) (t : Fin W₀.weight.count → ℝ),
    (∀ a, (src a).width = fine) ∧
    (∀ i, (src i).source = (address i).1 ∧
      (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude F (roomAt i)) ∧
      ∀ y ∈ (src i).body, ∀ j, |(y-(address i).2.1) j| ≤ (fine:ℝ)*(3/a^P.β)) ∧
    (∀ i, (src i).center = (address i).2.1 ∧ (src i).frequency = (address i).2.2) ∧
    (∀ i, 0 ≤ t i) ∧
    let ρ := fun i => Real.sqrt (a^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, W₀.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) ∧
    (∀ i, W₀.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) ∧
    let η := d
    let I₀ := E₀.registeredSheetIndex F step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex F i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength F order p scalar i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn F (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage F E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let density := fun j m (i : I₀) =>
      (history j m).densityRead F E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p d density
    let rem := fun (j : I₀) (o : L) (y : X) =>
      let ob := base.chart o
      ∑ m : Fin (p+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (p-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution F E₀ order 1 l 0 i).val y)
    let δ : Pos := ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
    (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
    ∃ u : I₀ → ℝ, (∀ j, 0 < u j) ∧ (∀ j, |u j - 1| ≤ η/(1-η)) ∧ (∀ j, u j ≤ 2) ∧
      (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
      (∀ k : ℕ, ∀ j, |u j - registeredSignedTrial strength response k j| ≤ d^k) ∧
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let W := secondarySiteLatticeWeight atoms fresh (fun _ => base.δ)
    let index := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
    let key := fun i : Fin W₀.weight.count => ((Fintype.equivFin index).symm i).1
    let t₁ := fun i => u (key i) * t i
    let ρ₁ := fun i => Real.sqrt (a^((n:ℝ)*P.β)) * Real.sqrt (t₁ i)
    ((∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) →
     ∀ (H₁ : Weight), H₁.weight.mean = 0 →
      (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
        H₁.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
      Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U
        (V.appendModes W) (Z.appendModes H₁))) ∧
    (((∀ i, W.weight.realField i = ρ₁ i • (src i).onManifold (src i).nativeReal) ∧
     (∀ i, W.weight.imagField i = ρ₁ i • (src i).onManifold (src i).nativeImag) ∧
     W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
     ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
       site.reference (site.chart b) z N (Real.sqrt a) site.σ a base.δ 11 11)) ∨
    ∃ i, RegisteredJointExcess (src i) N δ cap₀ (a^(199/100:ℝ)) ∧
      RegisteredProjectionWitness (src i) (registeredProjectionLevel N (N+(depth-520+1))
        (registeredKPrice (N+(depth-520+1)) shape value (max 1 weightL) μ)
        (a^(199/100:ℝ)))) := by
  classical
  intro stage N depth site a expo p J w gain d geo prices scalar step base H₀
    tariff V₁ repair shape cap₀ budget unitRoom pull initial fee tags₁ native₁ proj₁ threshold₁ reserve entry₁ enough radiusEq thin inside gate entry early
    R v rows raw rooms frozen live T exit bill cheap paid smoothT prior
  obtain ⟨reg,fit,E₀,kept,bumps,grid⟩ :=
    RegisteredFailedStage.radial_roll_fourth_trial
      (h:=h) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor sheets slots B K
      deg J₀ degree mass joint rate value rawCap γ slow hr hγ mpos oneSlow
      radius cost coord nn oneCoord span ht seed err mov phase wave U V Z uLabel
      reserve entry₁ enough radiusEq thin inside gate entry early R rows raw rooms frozen
      bill cheap paid smoothT prior
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates packets prim atoms
  obtain ⟨repaired,src,t,widths,located,idents,tnn,re,im,normRow,u,upos,close,upper,
    solve,estimate,_,_,finish⟩ := grid order arity layout coordinates packets
  exact ⟨repaired,src,t,widths,located,idents,tnn,re,im,normRow,u,upos,close,upper,
    solve,estimate,finish⟩

#print axioms RegisteredFailedStage.radial_roll_fourth_purchased

end RegisteredCombinedReturn

end RegisteredIntegralDepth

end UniformCore


end RegisteredCoreCost
end TransitionPrice


end FailedRadialRoom

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set MeasureTheory CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.Convergence
open scoped ContDiff BigOperators
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

section FineNeumann
variable {I : Type*} [Fintype I]

#print axioms registered_neumann_density_step
#print axioms registered_neumann_residual
#print axioms registered_neumann_depth

#print axioms registered_neumann_mass_jet
#print axioms registered_live_contraction_cap
end FineNeumann

#print axioms registered_fine_assembled_gain
#print axioms registered_fine_lattice_coarse_price
#print axioms registered_fine_lattice_ratio
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
