import CriticalEmbedding.Feedback.RegisteredReplacements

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

section RegisteredAggregateRetune

set_option maxHeartbeats 9000000 in
/-- A column equality on the physical room transfers the jet of the
whole signed change. No equality of the extensions outside the room
is needed. -/
theorem ReachedGaussianPartition.registered_aggregate_change_read {I : Type*} [Fintype I]
    (seed fresh delta : I → ReachedGaussianTarget R E₀) (u : I → ℝ)
    (same : ∀ j i z, z ∈ (E₀.equation R i).domain →
      (fresh j).chartRead i z - (seed j).chartRead i z = (delta j).chartRead i z)
    (J : ℕ) (w : Pos) {changeFee : ℝ} :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let D := E₀.registeredAggregateTarget R delta u
    (∀ i, WeightedJetBound J w (O i) (D.chartRead i) changeFee) →
    ∀ i, WeightedJetBound J w (O i)
      (fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) changeFee := by
  intro O D paid i
  have jet : ForcingJet J w (O i) (O i) (D.chartRead i) changeFee :=
    ⟨(D.smooth i).contDiffOn,(D.smooth i).contDiffOn.of_le (by simp),paid i⟩
  have eq : EqOn (fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z))
      (D.chartRead i) (O i) := by
    intro z hz
    change (∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) =
      ∑ j, u j • (delta j).chartRead i z
    exact Finset.sum_congr rfl fun j _ => congrArg (u j • ·) (same j i z hz)
  exact (ForcingJet.congr (E₀.equation R i).openDomain Subset.rfl jet eq).budget.2

#print axioms ReachedGaussianPartition.registered_aggregate_change_read

set_option maxHeartbeats 14000000 in
/-- The signed sum at the old gains is a single purchase. Only the
second difference uses the displacement of the gains. Both comparisons
use the original open domain and the same observing width. -/
theorem ReachedGaussianPartition.registered_aggregate_shift {I : Type*} [Fintype I]
    (seed fresh : I → ReachedGaussianTarget R E₀) (u v : I → ℝ)
    (J : ℕ) (w : Pos) (i : ↥E₀.labels) {total changeFee gainFee : ℝ} :
    let O := (E₀.equation R i).domain
    let A := E₀.registeredAggregateTarget R seed u
    let B := E₀.registeredAggregateTarget R fresh v
    WeightedJetBound J w O (A.chartRead i) total →
    WeightedJetBound J w O
      (fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) changeFee →
    WeightedJetBound J w O
      (fun z => ∑ j, (v j-u j) • (fresh j).chartRead i z) gainFee →
    WeightedJetBound J w O (B.chartRead i - A.chartRead i) (changeFee+gainFee) ∧
    WeightedJetBound J w O (B.chartRead i) (total+changeFee+gainFee) := by
  intro O A B paid changed moved
  let delta := fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)
  let shift := fun z => ∑ j, (v j-u j) • (fresh j).chartRead i z
  have split : B.chartRead i - A.chartRead i = delta + shift := by
    funext z
    change (∑ j, v j • (fresh j).chartRead i z) - (∑ j, u j • (seed j).chartRead i z) =
      (∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) +
        (∑ j, (v j-u j) • (fresh j).chartRead i z)
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_sub,sub_smul]
    abel
  have op : IsOpen O := (E₀.equation R i).openDomain
  have sd : ContDiffOn ℝ ∞ delta O :=
    (ContDiff.sum (s:=Finset.univ) (fun j _ =>
      (((fresh j).smooth i).sub ((seed j).smooth i)).const_smul (u j))).contDiffOn
  have ss : ContDiffOn ℝ ∞ shift O :=
    (ContDiff.sum (s:=Finset.univ) (fun j _ =>
      ((fresh j).smooth i).const_smul (v j-u j))).contDiffOn
  have prior : ForcingJet J w O O (A.chartRead i) total :=
    ⟨(A.smooth i).contDiffOn,(A.smooth i).contDiffOn.of_le (by simp),paid⟩
  have diff : ForcingJet J w O O delta changeFee := ⟨sd,sd.of_le (by simp),changed⟩
  have motion : ForcingJet J w O O shift gainFee := ⟨ss,ss.of_le (by simp),moved⟩
  have combined := ForcingJet.add op Subset.rfl diff motion
  rw [← split] at combined
  have full := ForcingJet.add op Subset.rfl prior combined
  rw [show A.chartRead i + (B.chartRead i - A.chartRead i) = B.chartRead i by abel,
    ← add_assoc] at full
  exact ⟨combined.budget.2,full.budget.2⟩

set_option maxHeartbeats 18000000 in
/-- A pointwise sum of the new column norms suffices. The old columns
need no individual prices, and no supremum is taken before summing the
signed column differences at the original gains. -/
theorem ReachedGaussianPartition.registered_aggregate_retune {I : Type*} [Fintype I]
    (seed fresh : I → ReachedGaussianTarget R E₀) (u v : I → ℝ)
    (J : ℕ) (w : Pos) {total changeFee gap mass : ℝ}
    (gp : 0 ≤ gap) (mp : 0 ≤ mass) (smallGain : ∀ j, |v j-u j| ≤ gap) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := E₀.registeredAggregateTarget R seed u
    let B := E₀.registeredAggregateTarget R fresh v
    (∀ i, WeightedJetBound J w (O i) (A.chartRead i) total) →
    (∀ i, WeightedJetBound J w (O i)
      (fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) changeFee) →
    (∀ i, ∀ k ≤ J, ∀ z ∈ O i,
      (∑ j, (w:ℝ)^k * ‖iteratedFDeriv ℝ k ((fresh j).chartRead i) z‖) ≤ mass) →
    ∀ i, WeightedJetBound J w (O i) (B.chartRead i - A.chartRead i) (changeFee+gap*mass) ∧
      WeightedJetBound J w (O i) (B.chartRead i) (total+changeFee+gap*mass) := by
  intro O A B paid changed columns i
  refine E₀.registered_aggregate_shift R seed fresh u v J w i (gainFee:=gap*mass) (paid i) (changed i)
    ⟨mul_nonneg gp mp,?_⟩
  intro k hk z hz
  let f := fun j => (fresh j).chartRead i
  let b := fun j => v j-u j
  have reg (j) : ContDiffAt ℝ k (f j) z := ((fresh j).smooth i).contDiffAt.of_le (by simp)
  have eq : (fun y => ∑ j, b j • f j y) = ∑ j, b j • f j := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply]
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y => ∑ j, b j • f j y) z‖ ≤ gap*mass
  rw [eq,iteratedFDeriv_sum_apply (f:=fun j => b j • f j) (u:=Finset.univ)
    (fun j _ => (reg j).const_smul (b j))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (columns i k hk z hz) gp)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [iteratedFDeriv_const_smul_apply (reg j),norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (smallGain j)
    (mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _))

#print axioms ReachedGaussianPartition.registered_aggregate_shift
#print axioms ReachedGaussianPartition.registered_aggregate_retune

set_option maxHeartbeats 28000000 in
/-- The normalized fine columns are purchased at width d after
multiplication by the square of the mesh ratio. Count only the active
new columns. The width loss and the division by the mesh square apply
only to the displaced gains. -/
theorem ReachedGaussianPartition.registered_aggregate_retune_active
    (J : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w width : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (narrow : (d:ℝ) ≤ width) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed fresh : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (u v : E₀.registeredSheetIndex R step → ℝ)
    (off : ∀ j, (fresh j).registeredVanish R E₀
      {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    {total changeFee gap cost : ℝ} (gp : 0 ≤ gap) (nn : 0 ≤ cost)
    (smallGain : ∀ j, |v j-u j| ≤ gap) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := E₀.registeredAggregateTarget R seed u
    let B := E₀.registeredAggregateTarget R fresh v
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    let a := (site.amplitude^par.β)^2
    let gainFee := ((width:ℝ)/(d:ℝ))^J * (gap*(active*(cost/a)))
    (∀ i, WeightedJetBound J width (O i) (A.chartRead i) total) →
    (∀ i, WeightedJetBound J width (O i)
      (fun z => ∑ j, u j • ((fresh j).chartRead i z - (seed j).chartRead i z)) changeFee) →
    (∀ j i, WeightedJetBound J d (O i) (a • (fresh j).chartRead i) cost) →
    ∀ i, WeightedJetBound J width (O i) (B.chartRead i - A.chartRead i) (changeFee+gainFee) ∧
      WeightedJetBound J width (O i) (B.chartRead i) (total+changeFee+gainFee) := by
  classical
  intro O A B active a gainFee paid changed each i
  refine E₀.registered_aggregate_shift R seed fresh u v J width i (gainFee:=gainFee) (paid i) (changed i) ?_
  let ob := site.chart (owner i.val)
  let f := fun j => (fresh j).chartRead i
  let live := fun z => E₀.registeredFeedbackLive R step d par.β (ob.symm z)
  have op : IsOpen (O i) := (E₀.equation R i).openDomain
  have ap : 0 < a := pow_pos (Real.rpow_pos_of_pos site.positive _) _
  have an : 0 ≤ active := by
    have hp := site.positive
    dsimp only [active]
    positivity
  have fine := registered_tail_sum f (fun j => (fresh j).smooth i) live J d (O i) a cost active
    ap nn an (fun j => each j i)
    (fun z _ => E₀.registered_feedback_count R par count w bumps sheets step d spacing (ob.symm z))
    (by
      intro z hz j dead
      have mem : z ∈ ob.target := (E₀.equation R i).inside hz
      let Z := {x | E₀.registeredFeedbackLive R step d par.β x j}
      have gone : ∀ᶠ y in 𝓝 z, ob.symm y ∈ Zᶜ :=
        (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds mem)).preimage_mem_nhds
          ((E₀.registered_live_closed R step d par.β j).isOpen_compl.mem_nhds dead)
      filter_upwards [gone,op.mem_nhds hz] with y hy hy'
      have eq := (fresh j).same i hy'
      rw [(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,
        off j (owner i.val) y ((E₀.equation R i).inside hy') hy,map_zero] at eq
      exact eq)
    (fun j => v j-u j) gap gp smallGain
  exact weighted_jet_scale_comparison _ (O i) d width J fine
    ((one_le_div d.property).mpr narrow) (by rw [div_mul_cancel₀ _ d.property.ne'])

#print axioms ReachedGaussianPartition.registered_aggregate_retune_active

end RegisteredAggregateRetune

theorem ReachedGaussianTarget.registered_weighted_stage_price
    (order m J : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (w d : Pos) (narrow : (d:ℝ) ≤ w) (fee : ℝ) :
    let O := (E₀.equation R i).domain
    let T := H₁.registeredSignedStage R E₀ order m
    WeightedJetBound J w O (fun z => (w:ℝ)^m • T.densityRead R E₀ order 1 0 i a z) fee →
    WeightedJetBound J w O
      ((H₁.registeredWeightedStage R E₀ order d m).densityRead R E₀ order 1 0 i a)
      (((d:ℝ)/(w:ℝ))^m * fee) := by
  intro O T small
  let f := fun z => (w:ℝ)^m • T.densityRead R E₀ order 1 0 i a z
  have smooth : ContDiffOn ℝ ∞ f O :=
    ((T.densityRead_spec R E₀ order 1 0 i a).1.contDiffOn).const_smul _
  have jet : ForcingJet J w O O f fee := ⟨smooth,smooth.of_le (by simp),small⟩
  have scaled := ForcingJet.scale (E₀.equation R i).openDomain Subset.rfl (((d:ℝ)/(w:ℝ))^m) jet
  rw [abs_of_nonneg (pow_nonneg (div_nonneg d.property.le w.property.le) _)] at scaled
  have eq : (H₁.registeredWeightedStage R E₀ order d m).densityRead R E₀ order 1 0 i a =
      ((d:ℝ)/(w:ℝ))^m • f := by
    funext z
    rw [H₁.registered_weighted_density R E₀,Pi.smul_apply]
    dsimp only [f,smul_eq_mul,T]
    rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
  rw [eq]
  exact scaled.budget.2

#print axioms ReachedGaussianTarget.registered_owner_remainder
#print axioms ReachedGaussianPartition.registered_aggregate_correction

open scoped NNReal

def registeredOwnerCap {I : Type*} [Fintype I] (fee : I → ℝ) : ℝ :=
  ((Finset.univ.sup fun i => (⟨|fee i|,abs_nonneg _⟩:ℝ≥0)):ℝ)

theorem registered_owner_cap {I : Type*} [Fintype I] (fee : I → ℝ) :
    0 ≤ registeredOwnerCap fee ∧ ∀ i, fee i ≤ registeredOwnerCap fee := by
  classical
  let f := fun i => (⟨|fee i|,abs_nonneg _⟩:ℝ≥0)
  exact ⟨(Finset.univ.sup f).property,fun i =>
    (le_abs_self _).trans (show f i ≤ Finset.univ.sup f from
      Finset.le_sup (f:=f) (Finset.mem_univ i))⟩

def ReachedGaussianTarget.registeredOwnerTensor
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  let d := Real.sqrt (site.amplitude^x)
  let idx := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
  let frozen := E₀.chargedGridPrimary R order p C par band i d step
  let c := fun l => physicalLatticeSite (step:ℝ) (idx l).2.val
  let gain := fun l => H₁.densityRead R E₀ order 1 0 i (idx l).1 (c l) /
    E₀.actualStrength R order p C i (idx l).1 d (c l)
  registeredGaugeDelta
    (materialTensorSum 1 fun l => materialTensorSum (gain l) fun _ : Fin 1 =>
      (atoms l).signedColumnTensor (frozen l))
    (materialTensorSum 1 fun k : Fin (q+1) => materialTensorSum (d^k.val) fun _ : Fin 1 =>
      H₁.contribution R E₀ order 1 k.val 0 i)

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianTarget.registered_owner_structure
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) (o : L) :
    let ob := site.chart o
    let field := H₁.registeredOwnerDifference R E₀ order p q C par band step i atoms ob
    field = chartTensorField ob (H₁.registeredOwnerTensor R E₀ order p q C par band step i atoms).val ∧
    ContDiffOn ℝ ∞ field ob.target ∧
    ∀ z ∈ ob.target, ob.symm z ∉ tsupport (E₀.amplitude R i) → field z = 0 := by
  classical
  intro ob field
  have maximal := signedObserverAtlas (site:=site) o
  let d := Real.sqrt (site.amplitude^x)
  let frozen := E₀.chargedGridPrimary R order p C par band i d step
  constructor
  · funext z
    dsimp only [ReachedGaussianTarget.registeredOwnerTensor,registeredGaugeDelta]
    rw [chartTensorField_sub,Pi.sub_apply]
    simp only [field,ReachedGaussianTarget.registeredOwnerDifference,gaugeTensorSumChart,one_smul,
      Fin.sum_univ_one,OriginalAngularAtoms.signedColumnTensor,OriginalAngularAtoms.diagonal,
      GlobalSamplingPrimary.chartMean]
    <;> rw [Fin.sum_univ_eq_sum_range]
  constructor
  · dsimp only [field,ReachedGaussianTarget.registeredOwnerDifference]
    apply ContDiffOn.sub
    · exact ContDiffOn.sum fun l _ => ((atoms l).diagonal_smooth (frozen l) ob maximal).const_smul _
    · exact ContDiffOn.sum fun k _ =>
        (H₁.contribution_regular R E₀ order 1 k 0 i ob maximal).const_smul _
  intro z hz live
  have dead (k : ℕ) : chartTensorField ob (H₁.contribution R E₀ order 1 k 0 i).val z = 0 :=
    (H₁.observer_off_amplitude R E₀ order 1 k 0 i o z hz live).eq_of_nhds
  dsimp only [field,ReachedGaussianTarget.registeredOwnerDifference]
  simp only [dead,smul_zero,Finset.sum_const_zero,sub_zero]
  apply Finset.sum_eq_zero
  intro l _
  have empty : (atoms l).diagonal (frozen l) ob z = 0 := by
    ext u v
    change (atoms l).diagonal (frozen l) ob z u v = 0
    let α := E₀.amplitude R i
    let sm := ((E₀.amplitude_data R).1 i).1
    have nearby : ∀ᶠ q in 𝓝 z, ob.symm q ∉ tsupport α :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds live)
    have zero : α ∘ (ob.symm : X → M) =ᶠ[𝓝 z] (0 : X → ℝ) :=
      nearby.mono fun _ q => image_eq_zero_of_notMem_tsupport q
    have dz : fderiv ℝ (α ∘ (ob.symm : X → M)) z = 0 := by rw [zero.fderiv_eq]; simp
    have gone {Θ : Type} (V : GlobalSamplingPrimary Θ n M) (b : ℝ) (nn : 0 ≤ b) (θ : Θ) :
        ((materialAmplitudePrimary V α sm).reweight (fun _ => b)).chartMean ob θ z u v = 0 := by
      rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _ => b) (fun _ => nn) ob θ z]
      change b * (materialAmplitudePrimary V α sm).chartMean ob θ z u v = 0
      rw [materialAmplitudePrimary_mean V α sm ob maximal θ hz]
      have dead : ob.symm z ∉ tsupport α := live
      simp [image_eq_zero_of_notMem_tsupport dead,dz]
    have off (θ : (R i.val).packet.commonBody) : (frozen l).chartMean ob θ z u v = 0 := by
      apply gone
      exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _)
        ((R i.val).packet.density _).property) (le_max_left _ _)
    rw [OriginalAngularAtoms.diagonal_eq_read]
    simp only [OriginalAngularAtoms.read, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, off, smul_zero, Finset.sum_const_zero, mul_zero]

  rw [show (atoms l).diagonal (E₀.chargedGridPrimary R order p C par band i
    (Real.sqrt (site.amplitude^x)) step l) ob z = 0 from empty,smul_zero]

set_option maxHeartbeats 50000000 in
theorem ReachedGaussianTarget.registered_owner_transfer
    (order p q J : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step bump v : Pos) (bumps : E₀.PhysicalBumps R bump) (one : (v:ℝ) ≤ 1)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (fee : ↥E₀.labels × Fin n × Fin n → ℝ) :
    let field := fun i o => H₁.registeredOwnerDifference R E₀ order p q C par band step i (atoms i)
      (site.chart o)
    let Z := fun i : ↥E₀.labels => ball (R i.val).center (E₀.width i.val/2)
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
    let price := materialTensorPullbackPrice J T * (registeredRoomAssemblyPrice n * registeredOwnerCap fee)
    (∀ i p₀ p₁, JetBudget J v (Z i) (Z i)
      (fun z => field i (owner i.val) z (nativeSlotBasis n p₀) (nativeSlotBasis n p₁))
      (fee (i,p₀,p₁))) →
    ∀ o, ForcingJet J v (site.chart o).target (site.obs o) (fun z => ∑ i, field i o z)
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*price) := by
  classical
  intro field Z T price paid o
  let ob := site.chart o
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have info := fun i b => H₁.registered_owner_structure R E₀ order p q C par band step i (atoms i) b
  have smooth (i) : ContDiffOn ℝ ∞ (field i o) ob.target := (info i o).2.1
  have vanishes (i:↥E₀.labels) (z:X) (hz:z∈site.obs o) (gone:ob.symm z∉tsupport (E₀.amplitude R i)) :
      field i o =ᶠ[𝓝 z] 0 := by
    have h := domain hz
    have outside : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport (E₀.amplitude R i) :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds h)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds gone)
    filter_upwards [outside,ob.open_target.mem_nhds h] with y hy hv
    exact (info i o).2.2 y hv hy
  obtain ⟨nn,bound⟩ := registered_owner_cap fee
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
  have tn : 0 ≤ T := zero_le_one.trans tr.1
  have pn : 0 ≤ price := by
    dsimp only [price,materialTensorPullbackPrice,registeredRoomAssemblyPrice]
    positivity
  have all : ContDiffOn ℝ ∞ (fun z => ∑ i, field i o z) ob.target :=
    ContDiffOn.sum fun i _ => smooth i
  refine ⟨all,all.of_le (by simp),?_⟩
  refine weighted_jet_sum_overlap (fun i => field i o) ob.open_target smooth domain v J
    (physicalMaterialOverlap (n:=n) M L) ?_ pn ?_
  · intro i
    refine ⟨pn,?_⟩
    intro k hk z hz
    by_cases live : ob.symm z ∈ tsupport (E₀.amplitude R i)
    · let e := site.chart (owner i.val)
      let V := field i (owner i.val)
      let g := (e : M → X) ∘ (ob.symm : X → M)
      let Ω := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
      have hp : ob.symm z ∈ tsupport (E₀.part i : M → ℝ) := by
        rwa [← ((E₀.amplitude_data R).1 i).2.2.1]
      have loc := E₀.subordinate i hp
      have into : Z i ⊆ (E₀.equation R i).domain :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall
          (half_le_self (E₀.buffer i.val).1.le))).trans ((E₀.buffer i.val).2.trans inter_subset_left)
      have target := into.trans (E₀.equation R i).inside
      have sv : ContDiffOn ℝ ∞ V (Z i) := (info i (owner i.val)).2.1.mono target
      let slot := fun a : Fin n × Fin n => fun y => V y (nativeSlotBasis n a.1) (nativeSlotBasis n a.2)
      have row (a : Fin n × Fin n) : ForcingJet J v (Z i) (Z i) (slot a) (registeredOwnerCap fee) := by
        have jet : ForcingJet J v (Z i) (Z i) (slot a) (fee (i,a)) :=
          ⟨(sv.clm_apply contDiffOn_const).clm_apply contDiffOn_const,paid i a.1 a.2⟩
        exact jet.increase (bound _)
      have basis := registered_room_basis_matrix (fun _ : Fin 1 => V) (fun _ => 1) (Z i) isOpen_ball
        J v (registeredOwnerCap fee) nn (fun a b => by simpa only [Fin.sum_univ_one,one_mul] using row (a,b))
      have native : WeightedJetBound J v (Z i) V
          (registeredRoomAssemblyPrice n * registeredOwnerCap fee) := by
        simpa only [Fin.sum_univ_one,one_smul] using basis.budget.2
      have source : e.symm (g z) ∈ site.window (owner i.val) :=
        (interior_subset ((R i.val).source (subset_closure (into loc.2)))).2
      have here : z ∈ Ω := ⟨domain hz,loc.1⟩
      have opened : IsOpen Ω := ob.isOpen_inter_preimage_symm e.open_source
      have he := signedObserverAtlas (site:=site) (owner i.val)
      have ho := signedObserverAtlas (site:=site) o
      have sg : ContDiffOn ℝ ∞ g Ω := maximalTransition_contDiffOn he ho
      have bounds (l : ℕ) (lo : 1 ≤ l) (hi : l ≤ J+1) :
          ‖iteratedFDeriv ℝ l g z‖ ≤ T^l :=
        tr.2 site.center site.scale site.smallScale (owner i.val) o z hz
          ((e.left_inv loc.1 : e.symm (g z) = ob.symm z) ▸ source) l lo (by omega)
      have atSource : WeightedJetBound J v {g z} V
          (registeredRoomAssemblyPrice n * registeredOwnerCap fee) := by
        refine ⟨native.1,?_⟩
        intro l hl y hy
        rw [mem_singleton_iff.mp hy]
        exact native.2 l hl (g z) loc.2
      have pulled := material_tensor_pullback_point_price g V opened isOpen_ball
        sg sv z here loc.2 v one J tr.1 atSource bounds
      have nearEq : field i o =ᶠ[𝓝 z] (fun y => (V (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)) := by
        filter_upwards [opened.mem_nhds here] with y hy
        dsimp only [field,V]
        rw [(info i o).1,(info i (owner i.val)).1,chartTensorField_eq_maximalCoordinates,
          chartTensorField_eq_maximalCoordinates]
        exact maximalTensorCoordinates_transition he ho _ hy.1 hy.2
      rw [(nearEq.iteratedFDeriv ℝ k).eq_of_nhds]
      exact pulled.2 k hk z (mem_singleton _)
    · have dead : field i o =ᶠ[𝓝 z] (fun _ => (0 : ChartForm X)) := vanishes i z hz live
      rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
      exact pn
  · obtain ⟨hw,small,inner,covered,overlap,support,form⟩ := bumps
    intro x hx
    let patches:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
      (⟨(bump:ℝ),hw⟩:{s:ℝ//0<s})
    have subset:Finset.univ.filter (fun i:↥E₀.labels=>x∈tsupport (field i o))⊆
        Finset.univ.filter (fun i:↥E₀.labels=>ob.symm x∈tsupport (patches i)):=by
      intro i hi
      have trueSupport:ob.symm x∈tsupport (E₀.amplitude R i):=by
        by_contra off
        exact (notMem_tsupport_iff_eventuallyEq.mpr (vanishes i x hx off)) (Finset.mem_filter.mp hi).2
      have names:tsupport (E₀.amplitude R i)=tsupport (patches i):=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,names ▸ trueSupport⟩
    exact (Finset.card_le_card subset).trans (overlap (ob.symm x))

#print axioms ReachedGaussianTarget.registered_owner_transfer

set_option maxHeartbeats 45000000 in
/-- The single aggregate source controls its actual placed fields. The observer
uses the coarse width and overlap of the original partition, so no sum over
the charged lattice is needed for the normal velocity. -/
theorem ReachedGaussianTarget.registered_aggregate_normal (order depth q J:ℕ) (initial:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (d : Pos) (narrow : (d:ℝ) ≤ v) (deep : J+1+q ≤ depth)
    (P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ m i, tsupport (P m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ m, E₀.PlacedMaterialGerms R order 1 0
      (H₁.registeredSignedStage R E₀ order m.val).tensorField (P m))
    (B K : ℝ) (nonneg : 0 ≤ K)
    (row : ∀ i : ↥E₀.labels,
      WeightedJetBound (J+1) v (R i.val).active (R i.val).normal.row B)
    (frame : ∀ i : ↥E₀.labels,
      WeightedJetBound (J+1) v (R i.val).active (R i.val).normal.frame 2)
    (metricPrice : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).active,
      FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=H₁.registeredSignedStage R E₀ order
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth v K joint) →
    (∀i,WeightedJetBound depth v (O i) (H₁.chartRead i) initial) →
    let Dₜ := fun m : Fin (q+1) => price m.val
    let density := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
    let Dₙ := fun m => (1+mass*|density m|)*nativeMaterialCoefficientPrice n count (J+1) 0
      (ampFee (J+1)) mass joint rate value positive
    let raw := finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P m)))
    let combined := registeredSignedMeanScale ((d:ℝ)^2) raw
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead tensor‖*Dₙ m
    let cost := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 K * force m|
    let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ)
    ∀ o : L, ∀ z ∈ site.obs o, ∀ t ≤ J,
      (v:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (combined.field ∘ ((site.chart o).symm : X → M)) z‖ ≤
        (d:ℝ)^2 * (transport / (v:ℝ) * ∑ m, cost m) := by
  classical
  intro O stages A ampFee sheet tensorFee reader price angular masses full «hull» ordinary gaussian initialJet
    Dₜ density Dₙ raw combined amp force cost transport o z hz t ht
  let e := site.chart o
  have jets := H₁.registered_signed_source_jets R E₀ order depth initial w v within one bumps small
    count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number cut damping
    angular masses full «hull» ordinary gaussian (by
      intro i
      rw [H₁.registered_signed_zero R E₀ order]
      exact initialJet i)
  have size (i:↥E₀.labels):(R i.val).packet.count≤count:=by
    have eq:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have native (m : Fin (q+1)) (i : ↥E₀.labels) :
      ForcingJet J v (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((P m i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
        (cost m / (v:ℝ)^(m.val+1)) := by
    have le : J+1 ≤ depth-m.val := by omega
    obtain ⟨source,ds⟩ := jets m.val (by omega) i
    have primary := H₁.registered_signed_primary R E₀ order m.val (J+1) i count (size i)
      (cut i) rate value positive (damping i) w v within one bumps mass |density m| joint mpos
      (abs_nonneg _) (angular i) (masses i) (by
        intro a
        have paid := ds a
        exact ⟨abs_nonneg _,fun k hk z hz =>
          (paid.2 k (hk.trans le) z hz).trans (le_abs_self _)⟩) (by
        intro U sub
        unfold MaterialHaarRoom.JointCoefficientPrice
        intro Θ B₀ k l coeff germ b
        exact registered_integral_reduce (le.trans (Nat.sub_le _ _)) (v:=v) le_rfl
          (gaussian i U sub k l coeff germ b))
    have jet := ((H₁.registeredSignedStage R E₀ order m.val).registered_signed_native
      R E₀ order q J (P m) (germs m) i m v w within bumps small B K (Dₜ m) (Dₙ m)
      nonneg (row i) (frame i) (metricPrice i)
      ⟨source.1,fun k hk => source.2 k (hk.trans le)⟩ primary).2
    apply jet.increase
    apply div_le_div_of_nonneg_right _ (pow_nonneg v.property.le _)
    dsimp only [cost,force,originalMeanGeometryFee]
    rw [← mul_assoc]
    exact le_abs_self _
  have estimate : (v:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (raw.field ∘ (e.symm : X → M)) z‖ ≤
      transport / (v:ℝ) * ∑ m, cost m := by
    let V := fun m => finiteNormalMean Finset.univ (P m)
    have eq := signedNormalJets (site:=site) V (fun m => (d:ℝ)^m.val) o z hz t
    change iteratedFDeriv ℝ (t+1) (raw.field ∘ (e.symm : X → M)) z = _ at eq
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le t)).trans
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    have unit := E₀.placed_observed_grade R J v w one bumps (P m) (cost m/(v:ℝ)^(m.val+1))
      (div_nonneg (abs_nonneg _) (pow_nonneg v.property.le _)) (supp m) (native m) o z hz t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _),mul_left_comm]
    refine (mul_le_mul (pow_le_pow_left₀ d.property.le narrow m.val) unit
      (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (pow_nonneg v.property.le _)).trans ?_
    rw [pow_succ]
    dsimp only [transport]
    exact le_of_eq (by field_simp [v.property.ne'] <;> ring)
  let f := raw.field ∘ (e.symm : X → M)
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have reg : ContDiffAt ℝ (t+1:ℕ) f z :=
    ((raw.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (signedObserverAtlas (site:=site) o) hit)).contDiffAt).of_le (by simp)
  change (v:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (fun y => (d:ℝ)^2 • f y) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left estimate (sq_nonneg _)

#print axioms ReachedGaussianTarget.registered_aggregate_normal

section RegisteredSmallError
open Metric Filter Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped NNReal

private theorem registered_small_sum {I : Type*} (S : Finset I) (f g : I → ℝ) (a : ℝ)
    (per : ∀ j ∈ S, |f j| ≤ a * g j) :
    |∑ j ∈ S, f j| ≤ a * ∑ j ∈ S, g j := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum per)

private theorem registered_small_grid {q grid : ℕ} (fits : q+1 ≤ grid)
    {τ mask factor ρ mass : ℝ} (tp : 0 ≤ τ) (one : τ ≤ 1) (fp : |factor| ≤ 1)
    (dp : 0 ≤ ρ) (dm : ρ ≤ mass) (density A B : ℝ) :
    |(|factor|) * (mask * (max 1 (ρ*density) * (τ^(q+4+1)*A + τ^grid*B)))| ≤
      τ^(q+1) * (|mask| * (max 1 (mass*|density|) * (|A| + |B|))) := by
  have gain : |max 1 (ρ*density)| ≤ max 1 (mass*|density|) := by
    rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    exact max_le_max le_rfl ((mul_le_mul_of_nonneg_left (le_abs_self _) dp).trans
      (mul_le_mul_of_nonneg_right dm (abs_nonneg _)))
  have price : |τ^(q+4+1)*A + τ^grid*B| ≤ τ^(q+1)*(|A| + |B|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg tp _),abs_of_nonneg (pow_nonneg tp _),mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one (by omega)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one fits) (abs_nonneg _))
  rw [abs_mul,abs_abs,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) fp).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul gain price (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))) (abs_nonneg _)).trans_eq ?_
  ring

private theorem registered_small_taylor {q b : ℕ} (fits : q+1 ≤ b)
    {τ mask factor : ℝ} (tp : 0 ≤ τ) (one : τ ≤ 1) (fp : |factor| ≤ 1) (A : ℝ) :
    |factor * (mask * (τ^b * A))| ≤ τ^(q+1) * (|mask| * |A|) := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg tp _)]
  refine (mul_le_of_le_one_left (by positivity) fp).trans ?_
  rw [mul_left_comm |mask|]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one fits) (by positivity)

def registeredSpatialLimit (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (rate cap : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X)
    (mass density joint amp : ℝ) : ℝ :=
    let ν := 2*par.β/x
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let fees := fun (s : Fin 4) (k : Fin (N+1)) =>
      originalFrozenGridFees n N (q+4) k.val Ngrid test (maskedMomentSlot u v s) rate cap ν mass joint
        positive (physical_band_radius par band).1
    let lattice := fun s : Fin 4 => max 1 (mass*|density|) *
      (|∑ k, (fees s k).1| + |∑ k, (fees s k).2|)
    let taylor := fun s : Fin 4 => physicalGroundTaylorFee mass density joint rate cap ν positive
      (physical_band_radius par band).1 test (maskedMomentSlot u v s) N (q+4-maskedMomentDegree s)
    (∑ s, |2^N * mask| * lattice s) + ∑ s, |2^N * mask| * |taylor s|

theorem ReachedGaussianPartition.registered_spatial_small
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (rate cap : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X) (w bump step : Pos)
    (mass density joint : ℝ)
    (fits : q+1 ≤ Ngrid) {d τ : ℝ} (hd : Real.sqrt (site.amplitude^x) = d)
    (dp : 0 ≤ d) (ds : d ≤ 1) (b : d ≤ bump) (tp : 0 ≤ τ) (one : τ ≤ 1)
    (dw : d/(w:ℝ) = τ) (sd : (step:ℝ)/d = τ) (dm : ((R i.val).packet.density a:ℝ) ≤ mass) :
    |E₀.registeredSpatialFee R i a N q Ngrid par band rate cap positive test u v w bump step
      mass density joint| ≤ τ^(q+1) * registeredSpatialLimit N q Ngrid par band rate cap positive
        test u v mass density joint
        (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)) := by
  have factor (s : Fin 4) : |d^(maskedMomentDegree s-maskedCutDerivativeCount s) *
      (d/(bump:ℝ))^(maskedCutDerivativeCount s)| ≤ 1 := by
    have bp := bump.property
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_one₀ (pow_le_one₀ dp ds) (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one bp).mpr b))
  dsimp only [ReachedGaussianPartition.registeredSpatialFee,registeredSpatialLimit]
  rw [hd,dw,sd,mul_add (τ^(q+1))]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · apply registered_small_sum
    intro s _
    exact registered_small_grid fits tp one (factor s) ((R i.val).packet.density a).property dm _ _ _
  · apply registered_small_sum
    intro s _
    have deg : maskedMomentDegree s ≤ 4 := by fin_cases s <;> decide
    exact registered_small_taylor (by omega : q+1 ≤ q+4-maskedMomentDegree s+1) tp one (factor s) _

def registeredPaddingLimit (N q count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (p₀ p₁ : Fin n) (mass density joint amp : ℝ) : ℝ :=
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let cost := fun k => (count:ℝ) * ∑ s : Fin 4, 2^N * mask *
      physicalWidthCoefficientFee mass density joint rate value positive p₀
        (maskedMomentSlot u v s) N (k-maskedMomentDegree s)
    ∑ k ∈ Finset.range 4, |cost (q+1+k)|

theorem registered_padding_small (N q count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (p₀ p₁ : Fin n) (w : Pos) (mass density joint d amp : ℝ) {τ : ℝ}
    (tp : 0 ≤ τ) (one : τ ≤ 1) (dw : d/(w:ℝ) = τ) :
    |registeredPaddingFee N q count rate value positive p₀ p₁ w mass density joint d amp| ≤
    τ^(q+1) * registeredPaddingLimit N q count rate value positive p₀ p₁ mass density joint amp := by
  dsimp only [registeredPaddingFee,registeredPaddingLimit]
  rw [dw]
  apply registered_small_sum
  intro k _
  rw [abs_mul,abs_abs,abs_of_nonneg (pow_nonneg tp _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one (Nat.le_add_right _ k)) (abs_nonneg _)

private theorem registered_return_slot_mono (degree k:ℕ) (rate value ν μ gain mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (test:Fin n) (s:(X×X)⊕Option X)
    (μpos:0≤μ) (μle:μ≤mass) (gainPos:0≤gain) (gainLe:gain≤max 1 mass) :
    |groundAngularSlotFee rate value positive ν hν test s degree k μ gain cost coord|≤
    |groundAngularSlotFee rate value positive ν hν test s degree k mass (max 1 mass) cost coord| := by
  let base:=groundAngularSlotFee rate value positive ν hν test s degree k 1 1 cost coord
  have fact (a b:ℝ):groundAngularSlotFee rate value positive ν hν test s degree k a b cost coord=a*b*base:=by
    dsimp only [base,groundAngularSlotFee]
    ring
  rw [fact μ gain,fact mass (max 1 mass),abs_mul,abs_mul,
    abs_of_nonneg (mul_nonneg μpos gainPos),abs_of_nonneg (mul_nonneg (μpos.trans μle)
      (zero_le_one.trans (le_max_left _ _)))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul μle gainLe gainPos (μpos.trans μle)) (abs_nonneg _)


def registeredAngleLimit
    (rate value : ℝ) (positive : 0 < rate)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (test : Fin n) (u v : X) (degree N : ℕ) (cost coord mass amplitude : ℝ) : ℝ :=
    let ν:=2*par.β/x
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k mass (max 1 mass) cost coord
    ∑s:Fin 4,|2^N*mask| * (∑k:Fin (N+1),|per s k.val|)

private theorem ReachedGaussianPartition.registered_angle_small
    (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count)
    (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (test : Fin n) (u v : X) (degree N : ℕ) (cost coord : ℝ)
    (order : ℕ) (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    {mass : ℝ} (law : (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (dm : ((Rᵣ i.val).packet.density a:ℝ) ≤ mass) :
    |Eᵣ.registeredAngleFee Rᵣ i a rate value positive arity par band test u v degree N cost coord| ≤
      |registeredAngleLimit rate value positive par band test u v degree N cost coord mass
        (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1))| *
        |r|^(degree+1) := by
  have hm := (Eᵣ.registered_angular_layout_mass Rᵣ order i arity selected).le.trans law
  dsimp only [ReachedGaussianPartition.registeredAngleFee,registeredAngleLimit]
  rw [abs_mul,abs_abs,abs_pow,(Rᵣ i.val).sample_eq]
  refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans (le_abs_self _))) (by positivity)
  intro s _
  rw [abs_mul,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  exact registered_return_slot_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ (measureReal_nonneg) hm
    (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl dm)

private theorem registered_angle_power {h β loss r B : ℝ} {q degree : ℕ}
    (hp : 0 < h) (small : h ≤ 1) (rn : 0 ≤ r) (bn : 0 ≤ B)
    (fit : loss + β*((q:ℝ)+1) ≤ β*((degree:ℝ)+1)) :
    B*h^(-loss)*(r*h^β)^(degree+1) ≤ (h^β)^(q+1)*(B*r^(degree+1)) := by
  have power : h^(-loss)*(h^β)^(degree+1) ≤ (h^β)^(q+1) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    push_cast
    linarith only [fit]
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right power (mul_nonneg bn (pow_nonneg rn _)))
  exact le_of_eq (by ring)

def registeredOwnerLimit
    (N q Ngrid count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (degree : ℕ) (cost coord : ℝ) (p₀ p₁ : Fin n)
    (mass density joint amp radius : ℝ) : ℝ :=
  let u := nativeSlotBasis n p₀
  let v := nativeSlotBasis n p₁
  let B := |registeredAngleLimit rate value positive par band p₀ u v degree N cost coord mass amp|
  let G := |registeredSpatialLimit N q Ngrid par band rate value positive p₀ u v mass density joint amp|
  let «D» := |registeredPaddingLimit N q count rate value positive p₀ p₁ mass density joint amp|
  ((count:ℝ)*(2*16+3)^n*|density| * B)*radius^(degree+1) + ((count:ℝ)*G + «D»)

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_owner_small
    (i : ↥Eᵣ.labels) (N q Ngrid count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (degree : ℕ) (cost coord : ℝ) (p₀ p₁ : Fin n) (w bump step : Pos)
    (mass density joint : ℝ)
    (order : ℕ) (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    (law : (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (dm : ∀ a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass)
    (counted : (Rᵣ i.val).packet.count ≤ count) (width : Eᵣ.width i.val ≤ 16)
    (fits : q+1 ≤ Ngrid) (radius : ℝ) (rn : 0 ≤ radius) (sample : r = radius*site.amplitude^par.β)
    (fit : ((blockExponent stage/2+2*par.β)*(n:ℝ)) + par.β*((q:ℝ)+1) ≤ par.β*((degree:ℝ)+1))
    (ds : Real.sqrt (site.amplitude^x) ≤ 1) (b : Real.sqrt (site.amplitude^x) ≤ bump)
    (dw : Real.sqrt (site.amplitude^x)/(w:ℝ) = site.amplitude^par.β)
    (mesh : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^par.β) :
    |Eᵣ.registeredOwnerFee Rᵣ i N q Ngrid count rate value positive arity par band degree cost coord
      p₀ p₁ w bump step mass density joint| ≤ (site.amplitude^par.β)^(q+1) *
      registeredOwnerLimit N q Ngrid count rate value positive par band degree cost coord p₀ p₁
        mass density joint (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩
          (N+1)) radius := by
  classical
  let τ := site.amplitude^par.β
  have tp : 0 ≤ τ := (Real.rpow_pos_of_pos site.positive _).le
  have one : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  let d := Real.sqrt (site.amplitude^x)
  let u := nativeSlotBasis n p₀
  let v := nativeSlotBasis n p₁
  let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  have sd : (step:ℝ)/d = τ := by rw [mesh,mul_div_cancel_left₀ _ dp.ne']
  let B := |registeredAngleLimit rate value positive par band p₀ u v degree N cost coord mass amp|
  let G := |registeredSpatialLimit N q Ngrid par band rate value positive p₀ u v mass density joint amp|
  let «D» := |registeredPaddingLimit N q count rate value positive p₀ p₁ mass density joint amp|
  let idx := (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i step)).symm
  let ang := fun l => ((step:ℝ)/d)^n*density*
    Eᵣ.registeredAngleFee Rᵣ i (idx l).1 rate value positive arity par band p₀ u v degree N cost coord
  have bn : 0 ≤ B := abs_nonneg _
  have gn : 0 ≤ G := abs_nonneg _
  have angle : |∑ l, ang l| ≤ τ^(q+1)*(((count:ℝ)*(2*16+3)^n*|density| * B)*radius^(degree+1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _l : Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)),
        |density| * (B * (radius*τ)^(degree+1))) (Finset.sum_le_sum ?_) ?_
    · intro l _
      dsimp only [ang]
      rw [sd,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg tp _)]
      have price := Eᵣ.registered_angle_small Rᵣ i (idx l).1 rate value positive arity par band
        p₀ u v degree N cost coord order selected law (dm _)
      rw [sample,abs_of_nonneg (mul_nonneg rn tp)] at price
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ tp one)) price
        (abs_nonneg _) (abs_nonneg _)
    have grid : (∑ _l : Eᵣ.chargedGridIndex Rᵣ i step, |density| * (B*(radius*τ)^(degree+1))) ≤
        ((count:ℝ)*(2*16+3)^n*|density| * B)*site.amplitude^(-((blockExponent stage/2+2*par.β)*(n:ℝ)))*
          (radius*τ)^(degree+1) := by
      have eq : step = (⟨d*τ,mul_pos dp (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) :=
        Subtype.ext mesh
      rw [eq]
      exact registered_angular_grid_total (degree:=degree) par site.positive site.small band
        counted (Eᵣ.buffer i.val).1.le width (abs_nonneg _) bn rn (Rᵣ i.val).center
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [Finset.sum_const,Finset.card_univ] at grid
    exact grid.trans (registered_angle_power site.positive site.small rn (by positivity) fit)
  dsimp only [ReachedGaussianPartition.registeredOwnerFee,registeredOwnerLimit]
  rw [mul_add ((site.amplitude^par.β)^(q+1)),mul_add ((site.amplitude^par.β)^(q+1))]
  refine (abs_add_le _ _).trans (add_le_add angle ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _a : Fin (Rᵣ i.val).packet.count, τ^(q+1)*G) (Finset.sum_le_sum ?_) ?_
    · intro a _
      exact (Eᵣ.registered_spatial_small Rᵣ i a N q Ngrid par band rate value positive p₀ u v w bump
        step mass density joint fits rfl dp.le ds b tp one dw sd (dm a)).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg tp _))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr counted) gn)
      (pow_nonneg tp _)
  exact (registered_padding_small N q count rate value positive p₀ p₁ w mass density joint d amp tp one
    dw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg tp _))


theorem ReachedGaussianTarget.registered_weighted_difference
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (o : L) (z : X) (hz : z ∈ (site.chart o).target) (m : ℕ) (a : ℝ) :
    (H₁.registeredWeightedStage R E₀ order a m).registeredOwnerDifference R E₀ order p q C par
      band step i atoms (site.chart o) z =
    a^m • (H₁.registeredSignedStage R E₀ order m).registeredOwnerDifference R E₀ order p q C par
      band step i atoms (site.chart o) z := by
  dsimp only [ReachedGaussianTarget.registeredOwnerDifference]
  rw [smul_sub,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    rw [H₁.registered_weighted_density R E₀ order a m, mul_div_assoc, mul_smul]
  · apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm (a^m)]
    have same := E₀.registered_contribution_sum R
      (fun _ : Fin 1 => H₁.registeredSignedStage R E₀ order m) (fun _ => a^m)
      (H₁.registeredWeightedStage R E₀ order a m) order k i (fun _ _ => rfl) o z hz
    simp only [Fin.sum_univ_one] at same
    rw [same]

theorem registered_owner_cap_compare {I J : Type*} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (idx : I → J) {u : ℝ} (un : 0 ≤ u)
    (paid : ∀ i, |f i| ≤ u*g (idx i)) :
    registeredOwnerCap f ≤ u * registeredOwnerCap g := by
  classical
  change (Finset.univ.sup fun i => (⟨|f i|,abs_nonneg _⟩:ℝ≥0)) ≤
    (⟨u * registeredOwnerCap g,mul_nonneg un (registered_owner_cap g).1⟩:ℝ≥0)
  apply Finset.sup_le
  intro i _
  exact (paid i).trans (mul_le_mul_of_nonneg_left ((registered_owner_cap g).2 _) un)

theorem registered_return_threshold {q : ℕ} {β : ℝ}
    (higher : 9/8 < β*((q:ℝ)+1)) (price : ℝ) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      (h^β)^(q+1)*price ≤ h^(9/8:ℝ) := by
  let gap := β*((q:ℝ)+1)-9/8
  have gp : 0 < gap := sub_pos.mpr higher
  have spend := fixedSourceThreshold_spec (abs_nonneg price) gp one_pos
  refine ⟨⟨_,spend.1⟩,?_⟩
  intro h hp under
  have small : h^gap*|price| ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      spend.2.2 h 1 hp under one_pos le_rfl 1 le_rfl |price| (abs_nonneg _) le_rfl
  have eq : (h^β)^(q+1) = h^(9/8:ℝ)*h^gap := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    dsimp only [gap]
    ring
  rw [eq,mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _)
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hp.le _)).trans small)

theorem registered_weighted_row_price {m q : ℕ} (le : m ≤ q)
    {τ actual limit : ℝ} (tn : 0 ≤ τ) (an : 0 ≤ actual)
    (paid : actual ≤ τ^(q-m+1)*limit) (A B «D» : ℝ) :
    |τ^m| * (A*(B*(«D»*actual))) ≤ τ^(q+1)*|A*(B*(«D»*limit))| := by
  rw [abs_of_nonneg (pow_nonneg tn m),← mul_assoc A B,← mul_assoc (A*B),
    ← mul_assoc A B,← mul_assoc (A*B),abs_mul]
  have bill : A*B*«D»*actual ≤ |A*B*«D»| * (τ^(q-m+1)*|limit|) :=
    mul_le_mul (le_abs_self _) (paid.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (pow_nonneg tn _))) an (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left bill (pow_nonneg tn m)).trans_eq ?_
  rw [show q+1=m+(q-m+1) by omega,pow_add]
  ring

end RegisteredSmallError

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
