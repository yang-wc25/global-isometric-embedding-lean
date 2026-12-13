import CriticalEmbedding.Feedback.SmallResidual
import CriticalEmbedding.Feedback.RollGrid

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

section RegisteredMeasuredBalance
variable {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]

/-- The bottom rows test the same coefficients as the exact top equations.
Only bottom rows have slack, in the same closed cube as the corrections. -/
def registeredJointMatrix (B : I → ℝ) (R : I → I → ℝ) («D» : T → I → ℝ)
    (ρ K : ℝ) (F : Finset T) : I ⊕ ↥F → I ⊕ ↥F → ℝ :=
  Sum.elim (fun i => Sum.elim (fun j => (if j = i then B i else 0) + R i j) (fun _ => 0))
    (fun t => Sum.elim («D» t.val) (fun w => if w = t then -(K/ρ) else 0))

def registeredJointRhs (R : I → I → ℝ) («D» : T → I → ℝ) (F : Finset T) : I ⊕ ↥F → ℝ :=
  Sum.elim (fun i => -(∑ j, R i j)) (fun t => -(∑ j, «D» t.val j))

def RegisteredJointSeparation (B : I → ℝ) (R : I → I → ℝ) («D» : T → I → ℝ)
    (ρ K : ℝ) : Prop :=
  ∃ F : Finset T, RegisteredSignedSeparator (registeredJointMatrix B R «D» ρ K F)
    (registeredJointRhs R «D» F) ρ

private theorem registered_joint_top (B : I → ℝ) (R : I → I → ℝ)
    («D» : T → I → ℝ) (ρ K : ℝ) (F : Finset T) (x : I ⊕ ↥F → ℝ) (i : I) :
    (∑ j, registeredJointMatrix B R «D» ρ K F (.inl i) j * x j) =
      B i * x (.inl i) + ∑ j, R i j * x (.inl j) := by
  rw [Fintype.sum_sum_type]
  simp only [registeredJointMatrix,Sum.elim_inl,Sum.elim_inr,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Fintype.sum_ite_eq',Finset.sum_const_zero,add_zero]

private theorem registered_joint_bottom (B : I → ℝ) (R : I → I → ℝ)
    («D» : T → I → ℝ) (ρ K : ℝ) (F : Finset T) (x : I ⊕ ↥F → ℝ) (t : ↥F) :
    (∑ j, registeredJointMatrix B R «D» ρ K F (.inr t) j * x j) =
      (∑ j, «D» t.val j * x (.inl j)) - K/ρ * x (.inr t) := by
  rw [Fintype.sum_sum_type]
  simp only [registeredJointMatrix,Sum.elim_inr,Sum.elim_inl,ite_mul,zero_mul,
    Fintype.sum_ite_eq',neg_mul,sub_eq_add_neg]

private theorem registered_joint_translate (B : I → ℝ) (R : I → I → ℝ)
    (x : I → ℝ) (i : I) :
    B i * x i + (∑ j, R i j * x j) = -(∑ j, R i j) ↔
      (1+x i) * B i = B i - ∑ j, (1+x j) * R i j := by
  have eq : (∑ j, (1+x j) * R i j) = (∑ j, R i j) + ∑ j, R i j*x j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [eq]
  constructor <;> intro h <;> linarith only [h]

set_option maxHeartbeats 8000000 in
/-- The observation family may be infinite. Compactness is applied only to
the coefficient cube cut out by the exact balance, never to the test set.
If the simultaneous choice is impossible, finitely many observations and
one real vector certify the strict failure. -/
theorem registered_joint_measured_balance (B : I → ℝ) (R : I → I → ℝ)
    («D» : T → I → ℝ) {ρ K : ℝ} (rp : 0 < ρ) (kp : 0 < K) :
    (∃ u : I → ℝ, (∀ j, |u j - 1| ≤ ρ) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
      (∀ t, |∑ j, «D» t j * u j| ≤ K)) ∨ RegisteredJointSeparation B R «D» ρ K := by
  classical
  let box := Icc (fun _ : I => -ρ) (fun _ : I => ρ)
  let balance := {x : I → ℝ | ∀ i, B i * x i + (∑ j, R i j * x j) = -(∑ j, R i j)}
  let sets := fun t => {x : I → ℝ | |∑ j, «D» t j * (1+x j)| ≤ K}
  have cb : IsClosed balance := by
    have eq : balance = ⋂ i, {x : I → ℝ | B i * x i + (∑ j, R i j*x j) = -(∑ j, R i j)} := by
      ext x
      simp only [balance,mem_setOf_eq,mem_iInter]
    rw [eq]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    exact (continuous_const.mul (continuous_apply i)).add
      (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
  have cp : IsCompact (box ∩ balance) := isCompact_Icc.inter_right cb
  have cls (t) : IsClosed (sets t) := by
    refine isClosed_le ?_ continuous_const
    exact (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_const.add (continuous_apply j))).abs
  by_cases fail : Disjoint (box ∩ balance) (⋂ t, sets t)
  · right
    obtain ⟨F,empty⟩ := cp.elim_finite_subfamily_closed sets cls fail
    refine ⟨F,?_⟩
    rcases registered_signed_box (registeredJointMatrix B R «D» ρ K F)
        (registeredJointRhs R «D» F) rp.le with ⟨x,bound,solves⟩ | sep
    · exfalso
      let v := fun i => x (.inl i)
      refine Set.disjoint_left.mp empty (show v ∈ box ∩ balance from ?_) ?_
      · refine ⟨⟨fun i => (abs_le.mp (bound (.inl i))).1,
          fun i => (abs_le.mp (bound (.inl i))).2⟩,?_⟩
        intro i
        exact (registered_joint_top B R «D» ρ K F x i).symm.trans (solves (.inl i))
      refine mem_iInter.mpr fun t => mem_iInter.mpr fun ht => ?_
      let y : ↥F := ⟨t,ht⟩
      have bot : (∑ j, «D» t j * v j) - K/ρ * x (.inr y) = -(∑ j, «D» t j) :=
        (registered_joint_bottom B R «D» ρ K F x y).symm.trans (solves (.inr y))
      have eq : (∑ j, «D» t j * (1+v j)) = K/ρ * x (.inr y) := by
        simp only [mul_add,mul_one,Finset.sum_add_distrib]
        linarith only [bot]
      change |∑ j, «D» t j * (1+v j)| ≤ K
      rw [eq,abs_mul,abs_of_pos (div_pos kp rp)]
      exact (mul_le_mul_of_nonneg_left (bound (.inr y)) (div_pos kp rp).le).trans_eq
        (div_mul_cancel₀ _ rp.ne')
    exact sep
  left
  obtain ⟨x,⟨hx,hb⟩,all⟩ := Set.not_disjoint_iff.mp fail
  refine ⟨fun j => 1+x j,fun j => ?_,fun i => (registered_joint_translate B R x i).mp (hb i),
    fun t => mem_iInter.mp all t⟩
  rw [add_sub_cancel_left]
  exact abs_le.mpr ⟨hx.1 j,hx.2 j⟩

set_option maxHeartbeats 6000000 in
theorem registered_joint_measured_exclusive (B : I → ℝ) (R : I → I → ℝ)
    («D» : T → I → ℝ) {ρ K : ℝ} (rp : 0 < ρ) (kp : 0 < K) (u : I → ℝ)
    (close : ∀ j, |u j - 1| ≤ ρ) (solve : ∀ i, u i * B i = B i - ∑ j, u j * R i j)
    (bound : ∀ t, |∑ j, «D» t j * u j| ≤ K) :
    ¬ RegisteredJointSeparation B R «D» ρ K := by
  rintro ⟨F,sep⟩
  let x : I ⊕ ↥F → ℝ := Sum.elim (fun j => u j-1) (fun t => (∑ j, «D» t.val j*u j)/(K/ρ))
  have pos := div_pos kp rp
  refine registered_signed_box_exclusive _ _ x ?_ ?_ sep
  · rintro (i|t)
    · exact close i
    change |(∑ j, «D» t.val j*u j)/(K/ρ)| ≤ ρ
    rw [abs_div,abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr ((bound t.val).trans_eq (mul_div_cancel₀ _ rp.ne').symm)
  rintro (i|t)
  · rw [registered_joint_top]
    refine (registered_joint_translate B R (fun j => u j-1) i).mpr ?_
    have eq (j : I) : 1 + (u j-1) = u j := by ring
    simp only [eq]
    exact solve i
  rw [registered_joint_bottom]
  change (∑ j, «D» t.val j*(u j-1)) - K/ρ * ((∑ j, «D» t.val j*u j)/(K/ρ)) = -(∑ j, «D» t.val j)
  rw [mul_div_cancel₀ _ pos.ne']
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  ring

#print axioms registered_joint_measured_balance
#print axioms registered_joint_measured_exclusive
end RegisteredMeasuredBalance

/-- An actual observation and a contractive real functional on its derivative space. -/
def registeredJointProbe (site : Site) (N : ℕ) : Type _ :=
  Σ o : L, Σ k : {k : ℕ // k ≤ N}, (↥(site.obs o) ×
    {l : StrongDual ℝ (X [×k.val]→L[ℝ] ChartForm X) // ‖l‖ ≤ 1})

def registeredJointProbeRow (site : Site) (N : ℕ) (δ : Pos) {I : Type*}
    (f : I → L → X → ChartForm X) (t : registeredJointProbe site N) (j : I) : ℝ :=
  t.2.2.2.val ((δ:ℝ)^t.2.1.val • iteratedFDeriv ℝ t.2.1.val (f j t.1) t.2.2.1.val)

set_option maxHeartbeats 6000000 in
theorem registered_joint_probe_sum (site : Site) (N : ℕ) (δ : Pos) {I : Type*} [Fintype I]
    (f : I → L → X → ChartForm X)
    (smooth : ∀ j o, ContDiffOn ℝ ∞ (f j o) (site.chart o).target) (u : I → ℝ)
    (o : L) (k : ℕ) (hk : k ≤ N) (z : X) (hz : z ∈ site.obs o)
    (l : StrongDual ℝ (X [×k]→L[ℝ] ChartForm X)) (hl : ‖l‖ ≤ 1) :
    (∑ j, registeredJointProbeRow site N δ f ⟨o,⟨k,hk⟩,⟨z,hz⟩,⟨l,hl⟩⟩ j * u j) =
      l ((δ:ℝ)^k • iteratedFDeriv ℝ k (fun y => ∑ j, u j • f j o y) z) := by
  have hit : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have reg (j : I) : ContDiffAt ℝ k (f j o) z :=
    ((smooth j o).contDiffAt ((site.chart o).open_target.mem_nhds hit)).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => (reg j).const_smul (u j)),Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  change l ((δ:ℝ)^k • iteratedFDeriv ℝ k (f j o) z) * u j = _
  rw [iteratedFDeriv_const_smul_apply' (reg j),smul_comm ((δ:ℝ)^k) (u j),
    map_smul l (u j),smul_eq_mul,mul_comm]

set_option maxHeartbeats 9000000 in
/-- All scalar rows test the same coefficients. The nonnegative cap covers
the extra zero in the window supremum even on an empty observation set. -/
theorem registered_joint_probe_iff (site : Site) (N : ℕ) (δ : Pos) {I : Type*} [Fintype I]
    (f : I → L → X → ChartForm X)
    (smooth : ∀ j o, ContDiffOn ℝ ∞ (f j o) (site.chart o).target)
    (u : I → ℝ) {K : ℝ} (nn : 0 ≤ K) :
    (∀ t, |∑ j, registeredJointProbeRow site N δ f t j * u j| ≤ K) ↔
    ∀ o, registeredWindowCost N δ (site.obs o) (fun z => ∑ j, u j • f j o z) ≤ K := by
  let total := fun o z => ∑ j, u j • f j o z
  have reg (o : L) : ContDiffOn ℝ ∞ (total o) (site.chart o).target :=
    ContDiffOn.sum fun j _ => (smooth j o).const_smul (u j)
  have cost (o : L) := registered_window_jet N δ (site.obs o) (site.chart o).target (total o)
    (nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale)
    (site.chart o).open_target
    (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale)
    (reg o)
  constructor
  · intro rows o
    apply (cost o).2
    refine ⟨reg o,(reg o).of_le (by simp),nn,?_⟩
    intro k hk z hz
    let v := (δ:ℝ)^k • iteratedFDeriv ℝ k (total o) z
    obtain ⟨l,hl,ev⟩ := exists_dual_vector'' ℝ v
    change l v = ‖v‖ at ev
    have bound := rows ⟨o,⟨k,hk⟩,⟨z,hz⟩,⟨l,hl⟩⟩
    rw [registered_joint_probe_sum site N δ f smooth u o k hk z hz l hl] at bound
    change |l v| ≤ K at bound
    rw [ev,abs_of_nonneg (norm_nonneg _)] at bound
    simpa only [v,norm_smul,Real.norm_of_nonneg (pow_nonneg δ.property.le k)] using bound
  · rintro paid ⟨o,⟨k,hk⟩,⟨z,hz⟩,⟨l,hl⟩⟩
    rw [registered_joint_probe_sum site N δ f smooth u o k hk z hz l hl,← Real.norm_eq_abs]
    refine (l.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg δ.property.le k)]
    exact ((cost o).1.budget.2.2 k hk z hz).trans (paid o)

#print axioms registered_joint_probe_sum
#print axioms registered_joint_probe_iff

set_option maxHeartbeats 95000000 in
/-- The original fourth return with simultaneous balance and measured
remainder. The only alternative is strict separation on a finite collection
of true observations, including the case of no observations. The elected
weights are fixed before the next oscillations and the next return word. -/
theorem ReachedGaussianPartition.registered_joint_fourth_actual
    (base : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x))
      (fourthSamplingSite base phase wave U V Z) (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
    (E₀ : ReachedGaussianPartition R) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (order N deg count : ℕ)
    (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (radius_eq : r = radius*base.amplitude^par.β)
    (oneCoord : 1 ≤ coord)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3) (uLabel : U.label = sampledPrimaryLabel)
    (sheets : ℕ) (budget : ℝ)
    (width : secondaryAmplitude base.amplitude ^ blockExponent stage = base.δ)
    (inside : ∀ o, base.obs o ⊆ CenteredGaussianMenu.sourceInterior base o) :
    let a := base.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry base.atlas := ⟨base.window,base.closed,base.inside⟩
    let prices := registeredFourthPrices tensor base.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par base.positive base.small degree).2.2.1⟩
    let s : Pos := ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (base.secondary stage).positive _)⟩
    let room := fun g => (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass g prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition base J)
    let initial := fun g => ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * room g))
    a ≤ (registeredJointMotionThreshold h tensor base.atlas geometry stage J p N count
      rate value mass joint cap (γ/2) slow hr (half_pos hγ) B K (initial 1) : ℝ) →
    a ≤ (exists_registered_fourth_threshold h tensor base.atlas geometry p N (deg+1) count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor base.atlas geometry p N deg count par
      mass joint rate value cap γ slow radius cost coord hr hγ).choose →
    E₀.PhysicalBumps R w → d ≤ w → (∀ i a', E₀.admitsBand R order par.secondary e h₀ i a') →
    (∀ x : M, (R x).packet.count ≤ count) →
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window (128*(w:ℝ)) B K) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ x : M, (R x).active ⊆ base.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ base.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (base.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (base.chart o) (fourthSamplingSite base phase wave U V Z).demand.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob (fourthSamplingSite base phase wave U V Z).demand.val) ob.target) →
    let live := base.withMaterialPhases phase wave
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∀ (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i : ↥E₀.labels, ∀ k ≤ N, (R i.val).packet.FrozenAngularJets (deg+1+k) cost) →
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ (slots : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary R order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀ repaired : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M,
    let H₀ := quarticFeedbackOrder N (nativeGridFeedbackDepth n stage)
    (∀ (r₀ : ℝ) (K : ℕ) (table : ℕ → ℝ × ℝ) (law sheet : ℝ≥0),
      (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ (law:ℝ)) →
      (∀ (i : ↥E₀.labels) j, ((R i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
      (∀ (i : ↥E₀.labels) j k, k ≤ p →
        WeightedJetBound (K-k) w (E₀.equation R i).domain (fun z => (w:ℝ)^k •
          (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z) (table k).2) →
      Real.sqrt law * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 table) ≤ r₀ →
      E₀.RegisteredJointStart R order step atoms prim repaired H₀ s
        ((sheets:ℝ) * 11^n * r₀^2 * budget)) →
    let W₀ := secondarySiteLatticeWeight atoms repaired (fun _ => base.δ)
    let roomAt := E₀.chargedGridRoom R order step atoms
    ∀ (src : Fin W₀.weight.count → FixedGaussianMaterial (fourthSamplingSite base phase wave U V Z))
      (ρ : Fin W₀.weight.count → ℝ),
    let locatedAt := fun v : ℝ =>
      let address := E₀.chargedGridPhaseData R order step v atoms
      ∀ b, (src b).source = (address b).1 ∧
        (src b).chart.symm '' (src b).body ⊆ tsupport (E₀.amplitude R (roomAt b)) ∧
        ∀ y ∈ (src b).body, ∀ k, |(y-(address b).2.1) k| ≤ v*(3/a^par.β)
    locatedAt (Real.sqrt base.δ) →
    (∀ b, W₀.weight.realField b = ρ b • (src b).onManifold (src b).nativeReal) →
    (∀ b, W₀.weight.imagField b = ρ b • (src b).onManifold (src b).nativeImag) →
    ∀ η : ℝ, 0 < η → η < 1/2 →
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage R E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let density := fun j m (i : I₀) =>
      (history j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse p d density
    let rem := fun (j : I₀) (o : L) (y : X) =>
      let ob := base.chart o
      ∑ m : Fin (p+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (p-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution R E₀ order 1 l 0 i).val y)
    let δ : Pos := ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
    let tests := registeredJointProbeRow base N δ rem
    RegisteredJointSeparation strength response tests (η/(1-η)) (a^(1/8:ℝ)) ∨
    ∃ u : I₀ → ℝ, (∀ j, 0 < u j) ∧ (∀ j, |u j - 1| ≤ η/(1-η)) ∧ (∀ j, u j ≤ 2) ∧
      (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
      (∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) ∧
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    ∀ waves : (Σ j : I₀, Fin (atoms j.1 j.2).count) → ℝ,
    let W := secondarySiteLatticeWeight atoms fresh waves
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U (V.appendModes W) (Z.appendModes B)) := by
  classical
  intro a e p J w gain h₀ d geometry prices scalar step s room pull initial gate entry early
  intro bumps within admitted counts rows rooms raw bill cheap paid smooth live prior
  intro arity layout frozen coordinates slots packets prim atoms repaired H₀ gridBuy
  intro W₀ roomAt src ρ locatedAt located re im
  intro η etaPos tiny I₀ loc c strength column history weight density response rem δ tests
  have den : 0 < 1-η := by linarith only [tiny]
  have rp : 0 < η/(1-η) := div_pos etaPos den
  have kp : 0 < a^(1/8:ℝ) := Real.rpow_pos_of_pos base.positive _
  rcases registered_joint_measured_balance strength response tests rp kp with
    ⟨u,close,solve,measured⟩ | sep
  · have small : η/(1-η) < 1 := (div_lt_one den).mpr (by linarith only [tiny])
    have pos (j : I₀) : 0 < u j := by linarith only [(abs_le.mp (close j)).1,small]
    have upper (j : I₀) : u j ≤ 2 := by linarith only [(abs_le.mp (close j)).2,small]
    have reg (j : I₀) (o : L) : ContDiffOn ℝ ∞ (rem j o) (base.chart o).target := by
      have atlas := signedObserverAtlas (site:=base) o
      dsimp only [rem]
      refine ContDiffOn.sum fun m _ => ContDiffOn.const_smul _ ?_
      apply ContDiffOn.sub
      · exact ContDiffOn.sum fun i _ =>
          ((atoms i.1 i.2).diagonal_smooth (prim i.1 i.2) (base.chart o) atlas).const_smul _
      refine ContDiffOn.sum fun l _ => ContDiffOn.const_smul _ ?_
      exact ContDiffOn.sum fun i _ =>
        (history j m.val).contribution_regular R E₀ order 1 l 0 i (base.chart o) atlas
    have window := (registered_joint_probe_iff base N δ rem reg u kp.le).mp measured
    have gp : 0 < gain :=
      one_pos.trans_le (registered_fourth_charges par base.positive base.small degree).1
    have lower := E₀.registered_joint_fourth_floor R par order N deg count degree mass joint rate
      value cap γ slow hr hγ B K mpos oneSlow entry bumps within rooms raw bill cheap paid smooth
    have floor := (E₀.registered_joint_floor_budget R order p scalar s step gp lower).1
    obtain ⟨fields,supp,germs,identity⟩ := E₀.registered_signed_upgrade_of_balance_at R order
      step atoms repaired p p scalar par.secondary (x:=e) (Or.inl rfl) d u pos solve floor
    refine Or.inr ⟨u,pos,close,upper,solve,window,?_⟩
    exact ReachedGaussianPartition.registered_joint_fourth_mean base phase wave U V Z R E₀ par
      order N deg count degree mass joint rate value cap γ slow hr hγ B K mpos oneSlow
      radius cost coord nn radius_eq oneCoord seed err mov uLabel sheets budget width inside
      gate entry early bumps within admitted counts rows rooms raw bill cheap paid smooth prior
      arity layout frozen coordinates slots packets repaired gridBuy src ρ located re im u η tiny
      pos close fields supp germs (fun o => (identity o).1) window
  exact Or.inl sep

#print axioms ReachedGaussianPartition.registered_joint_fourth_actual

/-- The final reweighting costs at most a factor of two in squared intensity.
The original primary quote is unchanged. -/
def registeredJointExitRadius (p : ℕ) (mass gain : ℝ)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) : ℝ≥0 :=
  ⟨Real.sqrt 2 * registeredJointSignedRadius p mass gain prices,
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

def registeredJointExitError (a : ℝ) (ha : 0 < a) (err : ℝ≥0) : ℝ≥0 :=
  ⟨a^(-(1/100:ℝ)) * (err:ℝ),mul_nonneg (Real.rpow_nonneg ha.le _) err.property⟩

set_option maxHeartbeats 4500000 in
/-- Both secondary charges at the radius of the signed solution. The threshold
is fixed before the amplitude, using the exact square-root growth of the radius.
The projection charge also allows a factor of a^(-1/100). -/
theorem registered_joint_exit_threshold (stage p tags : ℕ) (mass : ℝ)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) (hm : 0 ≤ mass) (V E : ℝ) (err : ℝ≥0) :
    ∃ t : Pos, ∀ a : ℝ, ∀ ha : 0 < a, a ≤ (t:ℝ) → a ≤ 1 →
      let gain := (a^blockExponent stage)^(-3:ℝ)*a^(-(blockExponent stage/32))
      let radius := registeredJointExitRadius p mass gain prices
      let A := spatialPrimaryTotalPrice n tags 1 2 radius
      A*V*a^(3/160:ℝ) ≤ 11 ∧
      A*(E*(registeredJointExitError a ha err:ℝ))*a^(3/160:ℝ) ≤ 11 := by
  let d := (3*blockExponent stage + blockExponent stage/32)/2
  let gap := -d + -(1/100:ℝ) + 3/160
  have pos : 0 < gap := by
    dsimp only [gap,d]
    linarith only [blockExponent_le stage]
  let unit := registeredJointExitRadius p mass 1 prices
  let A₀ := spatialPrimaryTotalPrice n tags 1 2 unit
  let C := |A₀*V| + |A₀*(E*(err:ℝ))|
  have cn : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have spend := fixedSourceThreshold_spec cn pos (by norm_num : (0:ℝ) < 11)
  refine ⟨⟨_,spend.1⟩,?_⟩
  intro a ha entry small gain radius A
  have paid : C*a^gap ≤ 11 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      spend.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl C cn le_rfl
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
    (Real.rpow_pos_of_pos ha _)
  have root : Real.sqrt gain = a^(-d) := by
    dsimp only [gain]
    rw [← Real.rpow_mul ha.le,← Real.rpow_add ha,Real.sqrt_eq_rpow,← Real.rpow_mul ha.le]
    congr 1
    dsimp only [d]
    ring
  have scaling : (radius:ℝ) = (unit:ℝ)*a^(-d) := by
    have nn (g : ℝ) : 0 ≤ registeredJointSignedRadius p mass g prices :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h := congrArg Real.sqrt (registered_joint_signed_radius_sq p mass gain prices hm gp.le)
    rw [Real.sqrt_sq (nn gain),Real.sqrt_mul gp.le,Real.sqrt_sq (nn 1),root] at h
    change Real.sqrt 2 * registeredJointSignedRadius p mass gain prices =
      Real.sqrt 2 * registeredJointSignedRadius p mass 1 prices * a^(-d)
    rw [h]
    ring
  have price : A = A₀*a^(-d) := by
    unfold A A₀ spatialPrimaryTotalPrice
    rw [scaling,← mul_assoc _ (unit:ℝ)]
  constructor
  · have v : A₀*V ≤ C := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    calc
      _ = A₀*V*a^(-d+3/160) := by rw [price,Real.rpow_add ha]; ring
      _ ≤ C*a^(-d+3/160) := mul_le_mul_of_nonneg_right v (Real.rpow_nonneg ha.le _)
      _ ≤ C*a^gap := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha small
        (by dsimp only [gap]; linarith)) cn
      _ ≤ _ := paid
  · have e : A₀*(E*(err:ℝ)) ≤ C := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    calc
      _ = A₀*(E*(err:ℝ))*a^gap := by
        change A*(E*(a^(-(1/100:ℝ))*(err:ℝ)))*a^(3/160:ℝ) = _
        dsimp only [gap]
        rw [price,Real.rpow_add ha,Real.rpow_add ha]
        ring
      _ ≤ C*a^gap := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg ha.le _)
      _ ≤ _ := paid

#print axioms registered_joint_exit_threshold

set_option maxHeartbeats 180000000 in
/-- One original flight, one partition and one collection of repaired positions.
Both numerical charges are paid before taking any observations. The same
positive weights give the fourth mean and physical prices unless there is
a finite separator or a strict unit-direction witness on a selected body. -/
theorem RegisteredFailedStage.radial_joint_fourth_purchased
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
    let repair := registeredJointConstant (M:=M) (n:=n) (L:=L) H₀
    let tariff := fun k : ℕ => (2:ℝ)^(k+1)*materialNativeAmplitudePrice site.atlas geo (k+1)*
      ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max N 2) shape value (max 1 weightL) μ
    let budget := (2:ℝ)^H₀ * (1+value^2) * (shape+tariff H₀)^2 / 2
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition base J)
    let initial := ‖integerFeedbackStressRead tensor‖ *
      ((physicalMaterialOverlap (n:=n) M L:ℝ) * (pull * unitRoom))
    let tags₁ := registeredReturnCount n M L sheets*slots
    let native₁ := packetTransitionPrice (site.transition H₀) H₀ *
      spatialPrimaryNativePrice H₀ value.toNNReal shape.toNNReal
    let proj₁ := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let threshold₁ := registered_joint_exit_threshold (n:=n) stage p tags₁ mass prices
      (zero_le_one.trans mpos) native₁ proj₁ 1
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
    ∀ η : ℝ, 0 < η → η < 1/2 →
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
    let tests := registeredJointProbeRow base N δ rem
    RegisteredJointSeparation strength response tests (η/(1-η)) (a^(1/8:ℝ)) ∨
    ∃ u : I₀ → ℝ, (∀ j, 0 < u j) ∧ (∀ j, |u j - 1| ≤ η/(1-η)) ∧ (∀ j, u j ≤ 2) ∧
      (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
      (∀ o, registeredWindowCost N δ (base.obs o) (fun z => ∑ j, u j • rem j o z) ≤ a^(1/8:ℝ)) ∧
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let W := secondarySiteLatticeWeight atoms fresh (fun _ => base.δ)
    let index := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
    let key := fun i : Fin W₀.weight.count => ((Fintype.equivFin index).symm i).1
    let t₁ := fun i => u (key i) * t i
    let ρ₁ := fun i => Real.sqrt (a^((n:ℝ)*P.β)) * Real.sqrt (t₁ i)
    (∀ (H₁ : Weight), H₁.weight.mean = 0 →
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
  intro stage N depth site a expo p J w gain d geo prices scalar step base H₀ repair
    tariff shape cap₀ budget unitRoom pull initial tags₁ native₁ proj₁ threshold₁ entry₁ enough radiusEq thin inside gate entry early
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
  obtain ⟨repaired,gridBuy,_,_,src,t,widths,located,idents,tnn,re,im,_,_,buy⟩ :=
    RegisteredFailedStage.radial_joint_grid_quote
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
  intro η etaPos tiny I₀ loc c strength column history weight density response rem δ tests
  have actual := ReachedGaussianPartition.registered_joint_fourth_actual
    base phase wave U V Z F E₀ P order N deg sheets degree mass joint rate value rawCap γ slow
    hr hγ B K mpos oneSlow radius cost coord nn radiusEq oneCoord seed err mov uLabel sheets budget
    width inside gate entry early bumps within (admitted order) counts (fun x => (pricesAt x).1)
    (fun x => (pricesAt x).2) template bill cheap paid smoothT prior arity layout
    (fun i k hk => (R i.val).fourth_frozen T reg stage w (fit i.val) (frozen i.val k hk))
    coordinates slots packets repaired gridBuy src ρ located re im η etaPos tiny
  rcases actual with sep | ⟨u,upos,close,upper,solve,window,mean⟩
  · exact Or.inl sep
  refine Or.inr ⟨u,upos,close,upper,solve,window,?_⟩
  intro fresh W index key t₁ ρ₁
  refine ⟨mean (fun _ => base.δ),?_⟩
  let s : Pos := ⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
  obtain ⟨m,keys,number,_,_,lawBound,masses,full,«hull»,_,_,wide⟩ :=
    E₀.registered_joint_signed_inputs F order J J sheets le_rfl w s within
      mass joint rate value rawCap γ slow (fun x => (pricesAt x).2) template
  have jets := E₀.registered_joint_signed_density F order p J _ sheets
    (by dsimp only [J]; omega) (fourthExitSlope_order n stage N).1 w bumps
    rate value mass joint rawCap γ slow gain hr mpos hγ oneSlow hg m keys number
    (fun i => (template i.val).1) (fun x => (pricesAt x).2) full «hull» wide
    bill cheap paid smoothT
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
  refine available.imp ?_ ?_
  · intro physical
    obtain ⟨realRead,imagRead,quote⟩ := physical.2 u (fun j => (upos j).le)
    exact ⟨realRead,imagRead,quote (Or.inr ⟨upper,enlarged⟩)⟩
  rintro ⟨i,excess,witness⟩
  refine ⟨i,?_⟩
  rw [← priceEq]
  exact ⟨excess,witness⟩

#print axioms RegisteredFailedStage.radial_joint_fourth_purchased

/-- The actual reweighted angular fields stay in the very same room. -/
theorem registered_roll_weighted_support {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M)
    (j : Fin Q.count) (u : ℝ) {Z : Set M}
    (hr : tsupport ((Q.positions G).realPosition j) ⊆ Z)
    (hi : tsupport ((Q.positions G).imagPosition j) ⊆ Z) :
    let U := G.reweight (fun _ => u)
    tsupport ((Q.positions U).realPosition j) ⊆ Z ∧
      tsupport ((Q.positions U).imagPosition j) ⊆ Z := by
  intro U
  obtain ⟨re,im⟩ := registered_joint_weight_positions Q G j u
  rw [re,im]
  exact ⟨(tsupport_smul_subset_right (fun _ : M => Real.sqrt u) ((Q.positions G).realPosition j)).trans hr,
    (tsupport_smul_subset_right (fun _ : M => Real.sqrt u) ((Q.positions G).imagPosition j)).trans hi⟩

/-- Drop the width saving only for the pre-existing motion threshold. -/
theorem ReachedGaussianPartition.registered_roll_motion_start
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {J : ℕ} {d : Pos} {sheets : ℕ} {radius budget : ℝ} (one : (d:ℝ) ≤ 1)
    (nn : 0 ≤ budget)
    (start : E₀.RegisteredJointStart R order step atoms old fresh J d
      ((sheets:ℝ) * 11^n * radius^2 * ((d:ℝ)^2 * budget))) :
    E₀.RegisteredJointStart R order step atoms old fresh J d
      ((sheets:ℝ) * 11^n * radius^2 * budget) := by
  have le : (d:ℝ)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ d.property.le one 2
  have bound := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left nn le)
    (by positivity : 0 ≤ (sheets:ℝ) * 11^n * radius^2)
  refine ⟨start.1.trans bound,start.2.1,?_⟩
  intro i t ht e₀
  have paid := start.2.2 i t ht
  exact ⟨paid.1.trans bound,fun k hk y hy => (paid.2 k hk y hy).trans bound⟩

set_option maxHeartbeats 20000000 in
/-- The signed column is old minus fresh. Its true absolute response row is
bounded by the gain, the square of the width and a fixed unit-price sum. -/
theorem ReachedGaussianPartition.registered_roll_response
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p J sheets : ℕ) (enough : p ≤ J)
    (w d : Pos) (within : (d:ℝ) ≤ w) (bumps : E₀.PhysicalBumps R w)
    (gain budget : ℝ) (hg : 0 ≤ gain) (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ))
    (count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (old j.1 j.2) (fresh j.1 j.2)
    let density := fun j m (i : I₀) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun k => (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun l => (site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice
      (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price := materialFeedbackPrice 1 mass reader sheet tensorFee 0 J
    let unitRoom := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass 1 prices ^ 2 * budget
    let pull := materialTensorPullbackPrice J (registeredNodeTransition site J)
    let initial := ‖integerFeedbackStressRead tensor‖*
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*(pull*unitRoom))
    let fee := initial * ∑ m : Fin (p+1), sheet (J-m.val) * max ‖(0:ℝ)‖ (price m.val)
    E₀.RegisteredJointStart R order step atoms old fresh J d
      ((sheets:ℝ) * 11^n * registeredJointSignedRadius p mass gain prices ^ 2 * ((d:ℝ)^2 * budget)) →
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ M₀) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let t := (R i.val).packet.templateRaw (slots i) z a
      ∃ j, γ ≤ inner ℝ (t.2.1 (t.1 j)) u) →
    (∀ i, WeightedJetBound J d (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) K, K ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice J d K joint) →
    ∀ i : I₀, ∑ j, |registeredSignedResponse p d density i j| ≤ gain * ((d:ℝ)^2 * fee) := by
  intro I₀ loc c seed density O A ampFee sheet tensorFee reader price unitRoom pull initial fee
  intro start angular masses full «hull» ordinary gaussian i
  have one : (d:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  let room := (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass gain prices ^ 2 *
    ((d:ℝ)^2 * budget)
  let actual := ‖integerFeedbackStressRead tensor‖*
    ((physicalMaterialOverlap (n:=n) M L:ℝ)*(pull*room))
  have tested := E₀.registered_joint_history_initial R order step atoms old fresh J w d
    bumps one room start
  have row := E₀.registered_joint_response_price R order J p enough actual step seed
    w d within one bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping angular masses full «hull» ordinary gaussian tested i
  have scale : actual = gain * ((d:ℝ)^2 * initial) := by
    dsimp only [actual,initial,room,unitRoom]
    rw [registered_joint_signed_radius_sq p mass gain prices (zero_le_one.trans mpos) hg]
    ring
  refine row.trans_eq ?_
  rw [scale,mul_assoc gain,mul_assoc ((d:ℝ)^2)] <;> rfl

#print axioms registered_roll_weighted_support
#print axioms ReachedGaussianPartition.registered_roll_motion_start
#print axioms ReachedGaussianPartition.registered_roll_response

/-- The normalized response price has no amplitude, partition or packet
selection argument. -/
def registeredRollUnitBill
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (A₀ : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry A₀)
    (J p count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (hγ : 0 < γ) (initial : ℝ) : ℝ :=
  let A := fun k => (compact_material_native_transition_price A₀.chart
    A₀.smoothChart geo.window (fun l => (geo.closed l).isCompact) geo.inside (k+1)).choose
  let ampFee := fun k => materialNativeAmplitudePrice A₀ geo (k+1)
  let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice
    (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
  let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
    nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
  let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
  let price := materialFeedbackPrice 1 mass reader sheet tensorFee 0 J
  initial * ∑ m : Fin (p+1), sheet (J-m.val) * max ‖(0:ℝ)‖ (price m.val)

/-- Reserve the contraction at the actual packet width. The factor of
two in the row comparison comes from the lower bound on the strength. -/
theorem registered_roll_threshold (stage : ℕ) (fee : ℝ) :
    ∃ t : Pos, ∀ a : ℝ, 0 < a → a ≤ (t:ℝ) →
      let d := Real.sqrt (secondaryAmplitude a ^ blockExponent stage)
      d < 1/2 ∧ ∀ gain B : ℝ, 0 ≤ gain → gain/2 ≤ B →
        gain*(d^2*fee) ≤ d*B := by
  let β := ((4097/4096:ℝ)*blockExponent stage)*(1/2:ℝ)
  have pb : 0 < β := mul_pos (mul_pos (by norm_num) (blockExponent_pos stage)) (by norm_num)
  let K := 1+|fee|
  have one : 1 ≤ K := le_add_of_nonneg_right (abs_nonneg _)
  have nn : 0 ≤ K := zero_le_one.trans one
  have spend := fixedSourceThreshold_spec nn pb (by norm_num : (0:ℝ) < 1/4)
  refine ⟨⟨_,spend.1⟩,?_⟩
  intro a ha entry d
  have dp : 0 < d := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
  have eq : d = a^β := by
    unfold d secondaryAmplitude β
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ha.le,← Real.rpow_mul ha.le]
  have pay : K*d ≤ 1/4 := by
    rw [eq]
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      spend.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl K nn le_rfl
  have tiny : d < 1/2 := ((le_mul_of_one_le_left dp.le one).trans pay).trans_lt (by norm_num)
  refine ⟨tiny,?_⟩
  intro gain B hg floor
  have rate : d*fee ≤ 1/2 := by
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right ((le_abs_self fee).trans
      (le_add_of_nonneg_left zero_le_one)) dp.le).trans pay).trans (by norm_num)
  calc
    _ = d * (gain * (d*fee)) := by ring
    _ ≤ d * (gain * (1/2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rate hg) dp.le
    _ ≤ d*B := mul_le_mul_of_nonneg_left ((by ring : gain * (1/2) = gain/2).le.trans floor) dp.le

#print axioms registered_roll_threshold

/-- One simultaneous correction using the signed response matrix, with
the sign convention of registered_slot_feedback. -/
def registeredSignedStep {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (t : I → ℝ) (i : I) : ℝ :=
  1 - (∑ j, t j * R₀ i j) / B i

/-- Finite trials computed before choosing any solution. -/
def registeredSignedTrial {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | k+1 => registeredSignedStep B R₀ (registeredSignedTrial B R₀ k)

theorem registered_signed_step_bound {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i)
    (x y : I → ℝ) {gap : ℝ} (nn : 0 ≤ gap) (bound : ∀ i, |x i - y i| ≤ gap)
    (i : I) :
    |registeredSignedStep B R₀ x i - registeredSignedStep B R₀ y i| ≤ η * gap := by
  have eq : registeredSignedStep B R₀ x i - registeredSignedStep B R₀ y i =
      (∑ j, (y j-x j)*R₀ i j) / B i := by
    simp only [registeredSignedStep,sub_mul,Finset.sum_sub_distrib,sub_div]
    ring
  rw [eq,abs_div,abs_of_pos (floor i)]
  apply (div_le_iff₀ (floor i)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm η gap,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rows i) nn)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (bound j) (abs_nonneg _)

theorem registered_signed_trial_box {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (small : η < 1/2) (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i)
    (k : ℕ) : ∀ i, |registeredSignedTrial B R₀ k i| ≤ 2 := by
  induction k with
  | zero => intro i; norm_num [registeredSignedTrial]
  | succ k ih =>
    intro i
    have h := registered_signed_step_bound B R₀ floor rows (registeredSignedTrial B R₀ k)
      (fun _ => 0) (by norm_num : (0:ℝ) ≤ 2) (fun j => by simpa only [sub_zero] using ih j) i
    have zero : registeredSignedStep B R₀ (fun _ => 0) i = 1 := by simp [registeredSignedStep]
    rw [zero] at h
    rw [registeredSignedTrial]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,small]

theorem registered_signed_trial_gap {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2) (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i)
    (u : I → ℝ) (close : ∀ i, |u i-1| ≤ η/(1-η))
    (solve : ∀ i, u i * B i = B i - ∑ j, u j * R₀ i j)
    (k : ℕ) : ∀ i, |u i-registeredSignedTrial B R₀ k i| ≤ η^k := by
  induction k with
  | zero =>
    intro i
    rw [registeredSignedTrial,pow_zero]
    exact (close i).trans ((div_le_one (by linarith only [small] : 0 < 1-η)).mpr
      (by linarith only [small]))
  | succ k ih =>
    intro i
    have fixed : registeredSignedStep B R₀ u i = u i := by
      apply (mul_right_cancel₀ (floor i).ne')
      rw [registeredSignedStep,sub_mul,one_mul,div_mul_cancel₀ _ (floor i).ne',solve i]
    have step := registered_signed_step_bound B R₀ floor rows u (registeredSignedTrial B R₀ k)
      (pow_nonneg nn _) ih i
    rw [fixed,← pow_succ'] at step
    exact step

#print axioms registered_signed_trial_gap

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
  obtain ⟨repaired,gridBuy,src,t,widths,located,idents,tnn,re,im,_,_,buy⟩ :=
    RegisteredFailedStage.radial_roll_grid_quote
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
  refine available.imp ?_ ?_
  · intro physical
    obtain ⟨realRead,imagRead,quote⟩ := physical.2 u (fun j => (upos j).le)
    exact ⟨realRead,imagRead,quote (Or.inr ⟨upper,enlarged⟩)⟩
  rintro ⟨i,excess,witness⟩
  refine ⟨i,?_⟩
  rw [← priceEq]
  exact ⟨excess,witness⟩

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
