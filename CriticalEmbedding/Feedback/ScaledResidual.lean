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

def ReachedGaussianTarget.registeredOwnerTensorAt
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d : ℝ) (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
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
theorem ReachedGaussianTarget.registered_owner_structure_at
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d : ℝ) (dd : 0 ≤ d) (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) (o : L) :
    let ob := site.chart o
    let field := H₁.registeredOwnerDifferenceAt R E₀ order p q C par band d step i atoms ob
    field = chartTensorField ob (H₁.registeredOwnerTensorAt R E₀ order p q C par band d step i atoms).val ∧
    ContDiffOn ℝ ∞ field ob.target ∧
    ∀ z ∈ ob.target, ob.symm z ∉ tsupport (E₀.amplitude R i) → field z = 0 := by
  classical
  intro ob field
  have maximal := signedObserverAtlas (site:=site) o
  let frozen := E₀.chargedGridPrimary R order p C par band i d step
  constructor
  · funext z
    dsimp only [ReachedGaussianTarget.registeredOwnerTensorAt,registeredGaugeDelta]
    rw [chartTensorField_sub,Pi.sub_apply]
    simp only [field,ReachedGaussianTarget.registeredOwnerDifferenceAt,gaugeTensorSumChart,one_smul,
      Fin.sum_univ_one,OriginalAngularAtoms.signedColumnTensor,OriginalAngularAtoms.diagonal,
      GlobalSamplingPrimary.chartMean]
    <;> rw [Fin.sum_univ_eq_sum_range]
  constructor
  · dsimp only [field,ReachedGaussianTarget.registeredOwnerDifferenceAt]
    apply ContDiffOn.sub
    · exact ContDiffOn.sum fun l _ => ((atoms l).diagonal_smooth (frozen l) ob maximal).const_smul _
    · exact ContDiffOn.sum fun k _ =>
        (H₁.contribution_regular R E₀ order 1 k 0 i ob maximal).const_smul _
  intro z hz live
  have dead (k : ℕ) : chartTensorField ob (H₁.contribution R E₀ order 1 k 0 i).val z = 0 :=
    (H₁.observer_off_amplitude R E₀ order 1 k 0 i o z hz live).eq_of_nhds
  dsimp only [field,ReachedGaussianTarget.registeredOwnerDifferenceAt]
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
      exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le dd) _)
        ((R i.val).packet.density _).property) (le_max_left _ _)
    rw [OriginalAngularAtoms.diagonal_eq_read]
    simp only [OriginalAngularAtoms.read, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, off, smul_zero, Finset.sum_const_zero, mul_zero]

  rw [show (atoms l).diagonal (E₀.chargedGridPrimary R order p C par band i
    d step l) ob z = 0 from empty,smul_zero]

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
  exact H₁.registered_owner_structure_at R E₀ order p q C par band (Real.sqrt (site.amplitude^x))
    (Real.sqrt_nonneg _) step i atoms o

set_option maxHeartbeats 50000000 in
theorem ReachedGaussianTarget.registered_owner_transfer_at
    (order p q J : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d : ℝ) (dd : 0 ≤ d) (step bump v : Pos) (bumps : E₀.PhysicalBumps R bump) (one : (v:ℝ) ≤ 1)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (fee : ↥E₀.labels × Fin n × Fin n → ℝ) :
    let field := fun i o => H₁.registeredOwnerDifferenceAt R E₀ order p q C par band d step i (atoms i)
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
  have info := fun i b => H₁.registered_owner_structure_at R E₀ order p q C par band d dd step i (atoms i) b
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
  exact H₁.registered_owner_transfer_at R E₀ order p q J C par band (Real.sqrt (site.amplitude^x))
    (Real.sqrt_nonneg _) step bump v bumps one atoms fee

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

end RegisteredCombinedReturn
end RegisteredIntegralDepth
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
