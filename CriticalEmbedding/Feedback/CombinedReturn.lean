import CriticalEmbedding.Feedback.SmallResidual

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
