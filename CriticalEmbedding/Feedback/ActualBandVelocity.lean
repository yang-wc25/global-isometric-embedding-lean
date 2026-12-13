import CriticalEmbedding.Feedback.ActualMeanVelocity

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
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000
open GaussianPrimary Metric
open scoped MeasureTheory
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)
section TwoBandPrices

section RegisteredFirstReserve

open GlobalEmbedding.Upgrade

/-- Evaluate the same motion cap at the sampling tolerance itself.
No smaller cap and no new choice of the sampled atoms is needed. -/
theorem registered_frozen_ceiling_reserve {eps : ℝ} (pos : 0 < eps) (one : eps ≤ 1)
    (paid : 4*eps^(9/8:ℝ) ≤ eps) : eps ≤ 1/4 := by
  have low : eps ≤ eps^(1/8:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge pos one (by norm_num : (1/8:ℝ) ≤ 1)
  have factor : eps^(9/8:ℝ) = eps^(1/8:ℝ)*eps := by
    rw [show (9/8:ℝ)=1/8+1 by norm_num,Real.rpow_add pos,Real.rpow_one]
  rw [factor,← mul_assoc] at paid
  have small : 4*eps^(1/8:ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul]
    exact paid
  linarith only [low,small]

#print axioms registered_frozen_ceiling_reserve

set_option maxHeartbeats 9500000 in
/-- Use the frozen sampling and physical jets at their purchased
prices, and the signed change of the same measured grid. -/
theorem registered_fine_reserved_comparison
    {physical leading original changed strain : X → ChartForm X}
    {O Z : Set X} {z : X} {N k : ℕ} {δ h eps : ℝ} {width : Pos}
    (op : IsOpen O) (mem : z ∈ O) (hz : z ∈ Z) (hp : 0<h) (small : eps≤1/4)
    (eq : (width:ℝ)=δ) (hk : k ≤ N) (u v : X)
    (first : Nonempty (QuarticComponentJet (fun y => (physical y-original y) u v) z k δ
      ((2*eps*h^(9/8:ℝ))*(‖u‖*‖v‖))))
    (second : Nonempty (QuarticComponentJet (fun y => (leading y-physical y) u v) z k δ
      ((eps*h^(9/8:ℝ))*(‖u‖*‖v‖))))
    (third : ForcingJet N width O Z (changed-original+strain) (h^(9/8:ℝ))) :
    Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) u v) z k δ
      ((2*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  subst δ
  have sub : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr mem
  have point : ForcingJet N width O {z} (changed-original+strain) (h^(9/8:ℝ)) :=
    ⟨third.smooth,third.budget.1,third.budget.2.1,by
      intro l hl y hy
      rw [mem_singleton_iff.mp hy]
      exact third.budget.2.2 l hl z hz⟩
  have neg := ForcingJet.neg op sub (ForcingJet.bilinear_component op sub point u v)
  have last : Nonempty (QuarticComponentJet (fun y => -((changed-original+strain) y u v))
      z k width (h^(9/8:ℝ)*(‖u‖*‖v‖))) := by
    refine ⟨⟨O,op,mem,(neg.smooth z mem).of_le (by simp),?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k op mem]
    exact neg.budget.2.2 k hk z (mem_singleton _)
  have same : (fun y => (leading y-changed y-strain y) u v) =
      ((fun y => (physical y-original y) u v)+(fun y => (leading y-physical y) u v)+
        (fun y => -((changed-original+strain) y u v))) := by
    funext y
    simp only [Pi.sub_apply,Pi.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
    ring
  rw [same]
  refine registered_two_components width.property.le
    (registered_two_components width.property.le first second le_rfl) last ?_
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have fraction : 2*eps+eps+1 ≤ 2 := by linarith only [small]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right fraction (Real.rpow_nonneg hp.le (9/8:ℝ))

#print axioms registered_fine_reserved_comparison

/-- The same two-unit witness also fulfils the published three-unit
comparison when a caller only needs the original conclusion. -/
theorem registered_fine_reserved_relax {f : X → ℝ} {u v z : X} {k : ℕ} {δ h : ℝ}
    (hp : 0 < h) (paid : Nonempty (QuarticComponentJet f z k δ
      ((2*h^(9/8:ℝ))*(‖u‖*‖v‖)))) :
    Nonempty (QuarticComponentJet f z k δ ((3*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  obtain ⟨p⟩ := paid
  exact ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3)
      (Real.rpow_nonneg hp.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))⟩⟩

#print axioms registered_fine_reserved_relax

private theorem registered_reserved_pair_read (site : Site) (P Q : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    chartTensorField e (linearStrain (I:=IM) site.σ site.reference (P.field+Q.field)) y u v =
      chartTensorField e (linearStrain (I:=IM) site.σ site.reference P.field) y u v +
        chartTensorField e (linearStrain (I:=IM) site.σ site.reference Q.field) y u v := by
  let W := fun i : Fin 2 => if i=0 then P else Q
  have eq : (∑ i,(W i).field) = P.field+Q.field := by rw [Fin.sum_univ_two] <;> rfl
  have read := (finite_normal_mean_strain Finset.univ W site.reference site.σ).2 (e.symm y)
    (inverseChartTangent e y u) (inverseChartTangent e y v)
  rw [eq,Fin.sum_univ_two] at read
  exact read

set_option maxHeartbeats 78000000 in
/-- Keep the identical paired spatial sources and elected positions.
The intermediate scalar is the actual formal reading. Its comparison
cost is zero, and the remaining jet uses the two-unit estimate. -/
theorem ReachedGaussianPartition.registered_elected_mean_two
    {site : Site} {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ) (stage m order : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (loss : (raw.mean 0).loss = 0) (P Q : QuarticMeanField n M)
    {c : ℕ} (means : Fin c → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates raw
      (0:Fin 2).castSucc c means 0)
    (assembled : (finiteNormalMean Finset.univ means).field = P.field+Q.field) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    ∀ (step : Pos)
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=Letter) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    (∀ o : L, let e := site.chart o
      let changed := chartTensorField e (E₀.registeredGridTensor R order step atoms prim).val
      let leading := chartTensorField e site.demand.val - chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference P.field)
      let strain := chartTensorField e (linearStrain (I:=IM) site.σ site.reference Q.field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) u v)
          z k site.δ ((2*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : Weight := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ (installedPhase : Letter → M → ℝ) (installedWave : Letter → ℝ),
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site installedPhase installedWave stage m rates
      (registeredFirstMeanShare (registeredFirstMovement raw) 2) U U U (0:Fin 2).castSucc) := by
  intro N step atoms prim win params width movement gate components waves U installedPhase installedWave
  let T := site.withMaterialPhases installedPhase installedWave
  have sameSources : SpatialNormalMeanSources (q:=q) tensor dual basis site installedPhase installedWave
      stage m rates raw (0:Fin 2).castSucc c means 0 :=
    ⟨source.owner,source.rank,source.chart,source.body,source.support,source.kernel,
      source.germ,source.source,source.price⟩
  refine registered_first_mean_purchased_share (q:=q) U means sameSources 2 0 2
    (by norm_num) width loss movement gate ?_
  intro o z hz k hk u v
  let e := site.chart o
  let f := (mixedChartLift T U U U (0:Fin 2).castSucc).formalMean o (T.chart o) u v
  refine ⟨f,?_,?_⟩
  · have eq : (fun y => f y-f y) = (fun _ : X => (0:ℝ)) := funext fun _ => sub_self _
    change Nonempty (QuarticComponentJet (fun y => f y-f y) z k site.δ
      ((0*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))
    rw [eq,zero_mul,zero_mul]
    refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ l => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℝ),Pi.zero_apply,norm_zero,mul_zero]
  · obtain ⟨orig⟩ := components o z hz k hk u v
    let given := fun y => (chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference P.field) y-
      chartTensorField e (E₀.registeredGridTensor R order step atoms prim).val y-
      chartTensorField e (linearStrain (I:=IM) site.σ site.reference Q.field) y) u v
    let actual := fun y => f y - quarticPacketComponent e u v
      (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) y
    have target : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
    let O := orig.window ∩ e.target
    have op : IsOpen O := orig.isOpen.inter e.open_target
    have here : z ∈ O := ⟨orig.mem,target⟩
    have same : EqOn actual given O := by
      intro y hy
      have val : quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
          (finiteNormalMean Finset.univ means).field) y =
          chartTensorField e (linearStrain (I:=IM) site.σ site.reference
            (finiteNormalMean Finset.univ means).field) y u v :=
        congrArg (fun A : ChartForm X => A u v)
          (mixed_divided_strain_observer site (finiteNormalMean Finset.univ means) e
            (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) hy.2)
      have diag : U.observedGram U (T.phase o) (T.wavelength o) e y u v =
          chartTensorField e (E₀.registeredGridTensor R order step atoms prim).val y u v := by
        rw [E₀.registered_grid_tensor_chart R order step atoms prim e]
        simpa only [Fintype.sum_sigma,Fin.sum_univ_one,ContinuousLinearMap.sum_apply] using
          originalLatticeWeight_registered_zero
            (I₁:=Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)))
            (angle:=fun j=>(R j.1.val).packet.commonBody)
            (law₁:=fun j=>(E₀.gaussian R order j.1).law₀) (points:=fun _=>1)
            (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)
            (T.phase o) (T.wavelength o) e y u v
      have read : f y = quarticPacketComponent e u v site.demand.val y -
          U.observedGram U (T.phase o) (T.wavelength o) e y u v := rfl
      dsimp only [actual,given,ContinuousLinearMap.sub_apply]
      rw [read,diag,val,assembled,registered_reserved_pair_read site P Q e y u v]
      change quarticPacketComponent e u v site.demand.val y - _ - _ =
        quarticPacketComponent e u v site.demand.val y - _ - _ - _
      ring
    change Nonempty (QuarticComponentJet actual z k site.δ _)
    refine ⟨⟨O,op,here,?_,?_⟩⟩
    · exact (orig.reg.mono (show O ⊆ orig.window from inter_subset_left)).congr_of_mem
        (fun _ hy => same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact orig.restrict_bound op here

#print axioms ReachedGaussianPartition.registered_elected_mean_two


set_option maxHeartbeats 20000000 in
/-- Forget a reservation at an unchanged first-stage receiver. -/
theorem registered_first_mean_forget_share
    [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U V Z : Weight} {portion : ℝ≥0} (budget : (portion:ℝ) ≤ (raw.meanError 0:ℝ))
    (paid : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw portion) U V Z (0:Fin 2).castSucc)) :
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      U V Z (0:Fin 2).castSucc) := by
  obtain ⟨old⟩ := paid
  refine ⟨⟨old.count,old.summands,old.value,old.error,old.movement,old.remaining,old.paidPosition,?_,?_⟩⟩
  · intro a z hz k hk
    refine (old.paidError a z hz k hk).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg site.positive.le _))
    change ((registeredFirstMeanShare raw portion).meanError 0:ℝ) ≤ (raw.meanError 0:ℝ)
    simpa only [registeredFirstMeanShare,if_pos rfl] using budget
  · intro l hl a z hz
    obtain ⟨fees,pay,reg⟩ := old.jets l hl a z hz
    refine ⟨fees,?_,reg⟩
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := fun K => pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates K
    have fixed : par (registeredFirstMeanShare raw portion) = par raw :=
      registered_first_share_parameters (q:=q) j β basis site r m rates raw portion
    change (raw.mean l).Pays site.amplitude site.δ ((par raw).β+(par raw).η) (l.val+1) (∑ i,fees i)
    rw [← fixed]
    exact pay

#print axioms registered_first_mean_forget_share

end RegisteredFirstReserve

section RegisteredHalfMovement

open GlobalEmbedding.Upgrade

/-- Lower the derivative order of the actual positions, without any
monotonicity requirement on the separately selected chart prices. -/
theorem registered_real_position_sum_mono (site : Site) (W : Weight)
    {m k : ℕ} (le : m ≤ k) (o : L) (z : X) :
    (∑ a, registeredPrimaryPositionPrice site W m o z a) ≤
      ∑ a, registeredPrimaryPositionPrice site W k o z a := by
  apply Finset.sum_le_sum
  intro a _
  exact (registered_primary_position_price_le site W m o z a _).mpr
    (((registered_primary_position_price_le site W k o z a _).mp le_rfl).lower_order
      (Nat.add_le_add_right le 2))

/-- The actual live tag count uses at most half the quoted count.
The factor two in the paid mass gives a second independent saving.
The sheet fee is used with its original sign under the square root. -/
theorem registered_grid_position_quarter (hn : 0<n) (C sheets slots p : ℕ)
    (mass sheet : ℝ≥0) (fees : ℕ → ℝ × ℝ) :
    let tags := physicalMaterialOverlap (n:=n) M L*sheets*slots
    let count := registeredCoarseCount n C M L sheets*slots
    let cap : ℝ≥0 := ⟨2*Real.sqrt (mass:ℝ),by positivity⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees),
      Real.sqrt_nonneg _⟩
    4*spatialPrimaryTotalPrice n tags 1 2 (registeredStrainRadius mass sheet p fees) ≤
      spatialPrimaryTotalPrice n count 1 2 (cap*intensity) := by
  intro tags count cap intensity
  have factor : 2 ≤ (2:ℕ)^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ n from hn)
  have cover : 2*(physicalMaterialOverlap (n:=n) M L*sheets) ≤ registeredCoarseCount n C M L sheets :=
    (Nat.mul_le_mul_right _ factor).trans
      ((registeredReturnCount_bounds n M L sheets).1.trans (Nat.le_add_right _ _))
  have number : 2*tags ≤ count := by
    dsimp only [tags,count]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ cover
  have size : 2*(tags:ℝ) ≤ (count:ℝ) := by exact_mod_cast number
  let radius := registeredStrainRadius mass sheet p fees
  have twice : ((cap*intensity:ℝ≥0):ℝ) = 2*(radius:ℝ) := by
    rw [NNReal.coe_mul]
    change 2*Real.sqrt (mass:ℝ)*Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees) =
      2*Real.sqrt ((mass:ℝ)*((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees))
    rw [Real.sqrt_mul mass.property,mul_assoc]
  change 4*spatialPrimaryTotalPrice n tags 1 2 radius ≤ _
  unfold spatialPrimaryTotalPrice
  rw [twice]
  have both := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (2*((2:ℝ≥0):ℝ)+5)^n))
      (Real.sqrt_nonneg (↑(1:ℕ):ℝ))) (by positivity : 0 ≤ 2*(radius:ℝ))
  refine le_trans ?_ both
  exact le_of_eq (by ring)

#print axioms registered_real_position_sum_mono
#print axioms registered_grid_position_quarter

/-- Spend the position component of the existing failed-state receipt.
The gain of the true reweighted real positions is at most sqrt 2. -/
theorem registered_grid_position_discount {a loss live booked price : ℝ}
    (hp : 0 < a) (ha : a ≤ 1) (reserve : loss ≤ 1/160)
    (nn : 0 ≤ live) (pn : 0 ≤ price)
    (quarter : 4*live ≤ booked) (paid : booked*price*a^(3/160:ℝ) ≤ 1) :
    live*(Real.sqrt 2*|price|)*a^(-loss) ≤
      (Real.sqrt (1/2:ℝ)/2)*a^(-1/40:ℝ) := by
  have gain : Real.sqrt 2 = 2*Real.sqrt (1/2:ℝ) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg 2) (by positivity : 0 ≤ 2*Real.sqrt (1/2:ℝ))).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)] <;> norm_num
  have bill : 4*live*price*a^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right quarter pn)
      (Real.rpow_nonneg hp.le _)).trans paid
  have first : live*(Real.sqrt 2*|price|)*a^(3/160:ℝ) ≤ Real.sqrt (1/2:ℝ)/2 := by
    rw [abs_of_nonneg pn,gain]
    calc
      _ = (Real.sqrt (1/2:ℝ)/2)*(4*live*price*a^(3/160:ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) bill
  have width : a^(-loss) ≤ a^(3/160:ℝ)*a^(-1/40:ℝ) := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp ha (by linarith only [reserve])
  refine le_trans (mul_le_mul_of_nonneg_left width (by positivity)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right first (Real.rpow_nonneg hp.le _)

#print axioms registered_grid_position_discount

set_option maxHeartbeats 20000000 in
/-- At the exact quoted order the nonnegative real tariff and its
nonnegative-real storage coincide, including the frequency charge. -/
theorem registered_grid_position_tariff (site : Site) (rate value K α : ℝ)
    (positive : 0 < rate) (hv : 0 ≤ value) (hx : 0 < K) (ha : 0 < α) (N : ℕ) :
    let profile := registeredReturnTariff N
      (registeredNodeSignalPrice site rate value positive (N+1)) value (K/α)
    let native := packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile
    0 ≤ native ∧ packetTransitionPrice (site.transition N) N *
        spatialPrimaryNativePrice N value.toNNReal profile.toNNReal = native := by
  intro profile native
  have tr : 0 ≤ site.transition N := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have tp : 0 ≤ packetTransitionPrice (site.transition N) N := by
    unfold packetTransitionPrice
    positivity
  have ap : 0 < materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1) := by
    let transition := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
      site.window (fun i => (site.closed i).isCompact) site.inside (N+1)
    exact (quantitative_material_amplitude_observer_prices (n:=n) (M:=M) (N+1)
      (physicalMaterialOverlap (n:=n) M L) transition.choose transition.choose_spec.1).choose_spec.1
  have signal : 0 ≤ registeredNodeSignalPrice site rate value positive (N+1) :=
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(N+1)) ap.le)
      ((groundParameterMenu n rate value positive).positionPrice (N+1)).property
  have pn : 0 ≤ profile := by
    have each := mul_nonneg
      (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(N+1)) signal)
      (by positivity : 0 ≤ value+K/α+value*(K/α)*2)
    exact add_nonneg each each
  refine ⟨mul_nonneg tp (by unfold spatialPrimaryNativePrice; positivity),?_⟩
  rw [Real.coe_toNNReal _ hv,Real.coe_toNNReal _ pn] <;> rfl

#print axioms registered_grid_position_tariff

set_option maxHeartbeats 32000000 in
/-- Use the first conclusion of registered_grid_strain at H-2, where
H is the order in PaidFailure. Lower the measured field, keeping all
thresholds and prices exactly as installed. -/
theorem registered_grid_position_half_band
    (site : Site) (W : Weight) {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (hn : 0<n) (m C sheets slots p : ℕ) (mass sheet : ℝ≥0) (fees : ℕ → ℝ × ℝ)
    (rate value K α : ℝ) (positive : 0 < rate) (hv : 0 ≤ value) (hx : 0 < K) (ha : 0 < α) :
    let N := quarticFeedbackOrder m (nativeGridFeedbackDepth n stage)
    let tags := physicalMaterialOverlap (n:=n) M L*sheets*slots
    let count := registeredCoarseCount n C M L sheets*slots
    let cap : ℝ≥0 := ⟨2*Real.sqrt (mass:ℝ),by positivity⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees),
      Real.sqrt_nonneg _⟩
    let profile := fun j => registeredReturnTariff j
      (registeredNodeSignalPrice site rate value positive (j+1)) value (K/α)
    let native := fun j => packetTransitionPrice (site.transition j) j *
      spatialPrimaryNativePrice j value (profile j)
    let total := spatialPrimaryTotalPrice n tags 1 2 (registeredStrainRadius mass sheet p fees)
    let quoted := spatialPrimaryTotalPrice n count 1 2 (cap*intensity)
    spatialPrimaryLoss n P.β P.β ≤ 1/160 →
    quoted * (packetTransitionPrice (site.transition N) N *
      spatialPrimaryNativePrice N value.toNNReal (profile N).toNNReal) * site.amplitude^(3/160:ℝ) ≤ 1 →
    (∀ j o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site W j o z a) ≤
        total*(Real.sqrt 2*|native (j+2)|)*site.amplitude^(-spatialPrimaryLoss n P.β P.β)) →
    ∀ o z, z ∈ site.obs o → (∑ a, registeredPrimaryPositionPrice site W m o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ) := by
  intro N tags count cap intensity profile native total quoted reserve paid measured o z hz
  have high : m+2 ≤ N := by
    dsimp only [N,quarticFeedbackOrder]
    omega
  have bill := measured (N-2) o z hz
  rw [show N-2+2=N by omega] at bill
  have cut : 4*total ≤ quoted :=
    registered_grid_position_quarter (M:=M) (L:=L) hn C sheets slots p mass sheet fees
  have nn : 0 ≤ total := by
    unfold total spatialPrimaryTotalPrice
    positivity
  obtain ⟨pn,same⟩ := registered_grid_position_tariff site rate value K α positive hv hx ha N
  change packetTransitionPrice (site.transition N) N *
    spatialPrimaryNativePrice N value.toNNReal (profile N).toNNReal = native N at same
  rw [same] at paid
  exact (registered_real_position_sum_mono site W (show m ≤ N-2 by omega) o z).trans
    (bill.trans (registered_grid_position_discount site.positive site.small reserve nn pn cut paid))

#print axioms registered_grid_position_half_band

set_option maxHeartbeats 10000000 in
/-- The two half-amplitude readings together spend only half the unit
movement allowance. The other half remains for the neutral correction. -/
theorem registered_joined_position_half (site : Site) (U : Fin 2 → Weight)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ) (m : ℕ)
    (paid : ∀ t o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site (U t) m o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    ∀ o z, z ∈ site.obs o → (∑ a, registeredPrimaryPositionPrice site A m o z a) ≤
      (1/2:ℝ)*site.amplitude^(-1/40:ℝ) := by
  intro A o z hz
  have joined := registered_joined_position_le site U phase wave
    m (fun _ => Real.sqrt (1/2:ℝ)/2) paid o z hz
  change (∑ a, registeredPrimaryPositionPrice site A m o z a) ≤
    (Real.sqrt (1/2:ℝ)*∑ _t : Fin 2, Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ) at joined
  refine joined.trans_eq ?_
  rw [Fin.sum_univ_two]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  calc
    _ = (Real.sqrt (1/2:ℝ))^2*site.amplitude^(-1/40:ℝ) := by ring
    _ = _ := by rw [sq]

#print axioms registered_joined_position_half

end RegisteredHalfMovement

/-- Supply the first grid mean on exactly the two selected lists. The
receiver may choose its later fields after the equal-energy normalization. -/
theorem registered_first_mean_of_two_bands [DecidableEq L]
    {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {β : Module.Basis J ℝ (StrongDual ℝ Model)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (paid : ∀ t, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      (U t) (U t) (U t) (0:Fin 2).castSucc)) (V Z : Weight) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      A V Z (0:Fin 2).castSucc) := by
  intro A
  obtain ⟨first⟩ := paid 0
  obtain ⟨second⟩ := paid 1
  refine ⟨MaterialGridMeanData.average (U:=A) (V:=V) (Z:=Z) first second ?_⟩
  intro T a u v y
  have eq := registered_half_band_mean U zero smooth named T V Z a u v y
  dsimp only at eq
  rw [Fin.sum_univ_two] at eq
  exact eq

#print axioms registered_first_mean_of_two_bands

/-- On the live support two purchases with the same phase geometry
agree in every chart. Away from it both physical velocities vanish. -/
theorem registered_velocity_slot
    {site : Site} {W U : Weight} {new old : Site}
    (P : MixedPrimaryCover new W) (Q : MixedPrimaryCover old U)
    {src : Fin W.weight.count → FixedGaussianMaterial site}
    {prior : Fin U.weight.count → FixedGaussianMaterial site}
    {geom : Fin W.weight.count → L × Model × StrongDual ℝ Model}
    {geom₀ : Fin U.weight.count → L × Model × StrongDual ℝ Model}
    (layout : ChargedPhaseLayout P src geom) (older : ChargedPhaseLayout Q prior geom₀)
    (other : Letter → M → ℝ) (wave wave₀ : Letter → ℝ)
    (l : Fin W.weight.count) (k : Fin U.weight.count)
    (label : W.label l = Finsupp.single (Sum.inl l.val) 1)
    (label₀ : U.label k = Finsupp.single (Sum.inl k.val) 1)
    (re : W.weight.realField l = U.weight.realField k)
    (im : W.weight.imagField l = U.weight.imagField k)
    (point : geom l = geom₀ k) (freq : wave (Sum.inl l.val) = wave₀ (Sum.inl k.val))
    (o : L) (y : Model) (hy : y ∈ (site.chart o).target)
    (sameChart : new.chart = site.chart) (sameOld : old.chart = site.chart) :
    let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let B := site.withMaterialPhases (chargedPhaseRegister prior other) wave₀
    let tab := WeightCarrierTable.integer W.weight W.label (A.phase o) (A.wavelength o)
    let base := WeightCarrierTable.integer U.weight U.label (B.phase o) (B.wavelength o)
    fullIntegerVelocityOperators tab (site.chart o) y (some l) =
      fullIntegerVelocityOperators base (site.chart o) y (some k) := by
  intro A B tab base
  let e := site.chart o
  by_cases live : e.symm y ∈ tsupport (W.weight.realField l) ∪ tsupport (W.weight.imagField l)
  case neg =>
    have off : e.symm y ∉ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) := by
      rwa [← re,← im]
    exact (fullIntegerVelocityOperators_zero_off_positions tab e y l (fun h => live (Or.inl h))
      (fun h => live (Or.inr h))).trans
      (fullIntegerVelocityOperators_zero_off_positions base e y k (fun h => off (Or.inl h))
        (fun h => off (Or.inr h))).symm
  have live₀ : e.symm y ∈ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) := by
    rwa [← re,← im]
  have hp : e.symm y ∈ (site.chart (P.source l)).symm '' P.body l := by
    rw [← sameChart]
    exact live.elim (P.realBody l) (P.imagBody l)
  have hq : e.symm y ∈ (site.chart (Q.source k)).symm '' Q.body k := by
    rw [← sameOld]
    exact live₀.elim (Q.realBody k) (Q.imagBody k)
  have choice : P.source l = Q.source k :=
    (layout l).1.trans ((congrArg Prod.fst point).trans (older k).1.symm)
  have phase : A.phase o (Sum.inl l.val) y = B.phase o (Sum.inl k.val) y := by
    have left := (layout.observer_germ other l e hy hp).eq_of_nhds
    have right := (older.observer_germ other k e hy hq).eq_of_nhds
    rw [choice,point] at left
    exact left.trans right.symm
  have carrier : tab.phase l y = base.phase k y := by
    change materialIntegerPhase (W.label l) (A.phase o) wave y =
      materialIntegerPhase (U.label k) (B.phase o) wave₀ y
    rw [label,label₀]
    have support (j : ℕ) : (Finsupp.single (Sum.inl j : Letter) (1:ℤ)).support = {Sum.inl j} := by simp
    simp only [materialIntegerPhase,Finsupp.prod,support,Finset.prod_singleton,phase,freq,Finsupp.single_eq_same]
  simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,carrier,re,im]

/-- The actual singleton tables use one common open domain. Their fees
add once, without a second charge for the zero mean. -/
theorem registered_joined_full_velocity
    (site : Site) (U : Fin 2 → Weight)
    (other : Letter → M → ℝ) (wv : Fin 2 → Letter → ℝ)
    (prior : ∀ t, Fin (U t).weight.count → FixedGaussianMaterial site)
    (geom : ∀ t, Fin (U t).weight.count → L × Model × StrongDual ℝ Model)
    (Q : ∀ t, MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)) (U t))
    (older : ∀ t, ChargedPhaseLayout (Q t) (prior t) (geom t))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (zero : ∀ t, (U t).weight.mean = 0)
    (o : L) (z : Model) (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (β η : ℝ)
    (pos : 0 < η) (low : site.amplitude ≤ fixedSourceThreshold 2 η 1) (one : 1 ≤ (rate.loss:ℝ))
    (observed : ∀ t, (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)).observedVelocityWindow
      (U t) o N ell rate β 0 z) :
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let picked := fun a => geom (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave : Letter → ℝ),
      let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P : MixedPrimaryCover A W, ChargedPhaseLayout P src picked →
        (∀ a, wave (Sum.inl a.val) = wv (read a).1 (Sum.inl (read a).2.val)) →
        A.observedVelocityWindow W o N ell rate (β+η) 0 z := by
  intro W I read picked src wave A P layout waves
  choose O fee op member target table paid using observed
  let e := site.chart o
  let tab := WeightCarrierTable.integer W.weight W.label (A.phase o) (A.wavelength o)
  let region := ⋂ t, O t
  have opened : IsOpen region := isOpen_iInter_of_finite op
  have here : z ∈ region := Set.mem_iInter.mpr member
  have inside : ({z} : Set Model) ⊆ region := Set.singleton_subset_iff.mpr here
  have sub (t : Fin 2) : region ⊆ O t := Set.iInter_subset _ t
  have chart : region ⊆ e.target := (sub 0).trans (target 0)
  have mean : W.weight.mean = 0 := by
    change (U 0).weight.mean + (U 1).weight.mean = 0
    rw [zero,zero,add_zero]
  let cost := fun a => fee (read a).1 (some (read a).2)
  refine ⟨region,Option.elim' 0 cost,opened,here,chart,?_,?_⟩
  · apply fullVelocityJetTable_of_zero_mean_modes tab e
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) N ell region {z}
      opened inside chart mean cost
    intro a
    let t := (read a).1
    let k := (read a).2
    have modes := table t (some k)
    have eq (y : Model) (hy : y ∈ region) :=
      registered_velocity_slot P (Q t) layout (older t) other wave (wv t) a k rfl
        (by rw [named] <;> rfl) rfl rfl rfl (waves a) o y (chart hy) rfl rfl
    exact ⟨ForcingJet.congr opened inside (modes.1.restrict_domain (sub t))
        (fun y hy => congrArg Prod.fst (eq y hy)),
      ForcingJet.congr opened inside (modes.2.restrict_domain (sub t))
        (fun y hy => congrArg Prod.snd (eq y hy))⟩
  · let raw := fun p : I => fee p.1 (some p.2)
    have costSum : (∑ a, Option.elim' (0:ℝ) cost a) = ∑ t, ∑ k, fee t (some k) := by
      rw [Fintype.sum_option]
      change 0 + (∑ a, raw (read a)) = _
      rw [zero_add,read.sum_comp raw]
      dsimp only [I,raw]
      rw [Fintype.sum_sigma]
    have each (t : Fin 2) : rate.Pays site.amplitude site.δ β 0 (∑ k, fee t (some k)) := by
      refine (paid t).down (Finset.sum_nonneg (fun k _ => (table t (some k)).1.budget.2.1)) ?_
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (table t none).1.budget.2.1
    rw [costSum,Fin.sum_univ_two]
    exact registered_double_paid pos site.positive low one (each 0) (each 1)

#print axioms registered_joined_full_velocity
/-- For a fixed physical primary, a fresh receipt may use different
extensions of the phases. On the support the two charts and phase germs
agree, and outside it the corresponding velocities are zero. -/
theorem registered_same_primary_velocity
    (site : Site) (U : Weight) (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (src prior : Fin U.weight.count → FixedGaussianMaterial site)
    (geom : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) wave) U)
    (Q : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister prior other) wave) U)
    (current : ChargedPhaseLayout P src geom) (previous : ChargedPhaseLayout Q prior geom)
    (named : U.label = sampledPrimaryLabel) (zero : U.weight.mean = 0)
    {o : L} {z : Model} {N : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ}
    (observed : (site.withMaterialPhases (chargedPhaseRegister prior other) wave).observedVelocityWindow
      U o N ell rate τ 0 z) :
    (site.withMaterialPhases (chargedPhaseRegister src other) wave).observedVelocityWindow
      U o N ell rate τ 0 z := by
  obtain ⟨O,fee,opened,here,chart,table,paid⟩ := observed
  let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
  let e := site.chart o
  let tab := WeightCarrierTable.integer U.weight U.label (A.phase o) (A.wavelength o)
  let cost := fun a => fee (some a)
  have inside : ({z} : Set Model) ⊆ O := Set.singleton_subset_iff.mpr here
  refine ⟨O,Option.elim' 0 cost,opened,here,chart,?_,?_⟩
  · apply fullVelocityJetTable_of_zero_mean_modes tab e
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
      N ell O {z} opened inside chart zero cost
    intro a
    have label : U.label a = Finsupp.single (Sum.inl a.val) 1 := by rw [named] <;> rfl
    have eq (y : Model) (hy : y ∈ O) :=
      registered_velocity_slot P Q current previous other wave wave a a label label
        rfl rfl rfl rfl o y (chart hy) rfl rfl
    have modes := table (some a)
    exact ⟨ForcingJet.congr opened inside modes.1 (fun y hy => congrArg Prod.fst (eq y hy)),
      ForcingJet.congr opened inside modes.2 (fun y hy => congrArg Prod.snd (eq y hy))⟩
  · have total : (∑ a, Option.elim' (0:ℝ) cost a) = ∑ a, fee (some a) := by
      rw [Fintype.sum_option]
      exact zero_add _
    rw [total]
    refine paid.down (Finset.sum_nonneg (fun a _ => (table (some a)).1.budget.2.1)) ?_
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (table none).1.budget.2.1

#print axioms registered_same_primary_velocity

/-- Only the change of observation width costs powers of the amplitude.
Keeping the original width still uses the tariff at the full jet order. -/
def registeredPrimaryWidthRate (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (N transit : ℕ) : ForcingSeedRate :=
  count.times ⟨chart*(sample*shape*(1+(2:ℝ≥0)^N*freq)),transit⟩

theorem registered_primary_width_native (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (N : ℕ) :
    registeredPrimaryWidthRate count sample shape freq chart N N =
      sampledPrimarySeedRate count sample shape freq chart N := rfl

theorem registered_primary_width_loss (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (N : ℕ) :
    (registeredPrimaryWidthRate count sample shape freq chart N 0).loss = count.loss := by
  change count.loss + ((0:ℕ):ℝ≥0) = count.loss
  rw [Nat.cast_zero,add_zero]

#print axioms registered_primary_width_native
#print axioms registered_primary_width_loss

/-- Read a primary at the exponent used by the owner estimate. At index
zero the increased exponent preserves the same coefficient and loss. -/
theorem registered_primary_velocity_raise
    (site : Site) (U : Weight) {o : L} {z : Model} {N : ℕ} {ell : Pos}
    {rate : ForcingSeedRate} {β η : ℝ} (extra : 0 ≤ η)
    (observed : site.observedVelocityWindow U o N ell rate β 0 z) :
    site.observedVelocityWindow U o N ell rate (β+η) 0 z := by
  obtain ⟨O,fee,op,here,inside,table,paid⟩ := observed
  refine ⟨O,fee,op,here,inside,table,paid.nonneg,paid.bound.trans ?_⟩
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ rate.coefficient.property
  apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right extra) rate.loss.property)

#print axioms registered_primary_velocity_raise

/-- The primary count has loss at least two. One copy of eta absorbs
the whole extra transit and a second remains available to sum both bands. -/
theorem registered_primary_transit_loss {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 0 < n) (reserve : ℕ) (funded : (reserve:ℝ)*par.β < par.η)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (N transit : ℕ) :
    let count := primaryGridCountRate n tags 2 2
    let high := registeredPrimaryWidthRate count sample shape freq chart N (transit+reserve)
    let low := registeredPrimaryWidthRate count sample shape freq chart N transit
    (high.loss:ℝ)*par.β + par.η ≤ (low.loss:ℝ)*(par.β+par.η) := by
  intro count high low
  have two : 2 ≤ (low.loss:ℝ) := by
    change 2 ≤ (((n:ℝ≥0)*2 + transit : ℝ≥0):ℝ)
    push_cast
    have np : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    linarith only [np,Nat.cast_nonneg transit (α:=ℝ)]
  have lossEq : (high.loss:ℝ) = (low.loss:ℝ)+(reserve:ℝ) := by
    change ((count.loss+((transit+reserve:ℕ):ℝ≥0):ℝ≥0):ℝ) =
      ((count.loss+(transit:ℝ≥0):ℝ≥0):ℝ) + (reserve:ℝ)
    simp only [Nat.cast_add,NNReal.coe_add,NNReal.coe_natCast,add_assoc]
  rw [lossEq]
  linarith only [funded,mul_le_mul_of_nonneg_right two par.eta_pos.le]

#print axioms registered_primary_transit_loss

/-- Transfer a raw physical observation across either band at the
original count exponent. The coefficient still quotes the full order. -/
theorem registered_primary_velocity_reserved
    (site : Site) (U : Weight) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 0 < n) (reserve : ℕ) (funded : (reserve:ℝ)*par.β < par.η)
    {tags : ℕ} {sample shape freq chart : ℝ≥0} {N transit : ℕ}
    {o : L} {z : Model} {ell : Pos}
    (observed : site.observedVelocityWindow U o N ell
      (registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
        sample shape freq chart N (transit+reserve)) par.β 0 z) :
    site.observedVelocityWindow U o N ell
      (registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
        sample shape freq chart N transit) (par.β+par.η) 0 z := by
  let count := primaryGridCountRate n tags 2 2
  let high := registeredPrimaryWidthRate count sample shape freq chart N (transit+reserve)
  let low := registeredPrimaryWidthRate count sample shape freq chart N transit
  have eq : high.coefficient = low.coefficient := rfl
  have bound : (high.loss:ℝ)*par.β + par.η ≤ (low.loss:ℝ)*(par.β+par.η) :=
    registered_primary_transit_loss par hn reserve funded tags sample shape freq chart N transit
  obtain ⟨O,fee,op,here,inside,table,paid⟩ := observed
  refine ⟨O,fee,op,here,inside,table,paid.nonneg,paid.bound.trans ?_⟩
  change high.value site.amplitude site.δ par.β 0 ≤
    low.value site.amplitude site.δ (par.β+par.η) 0
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ low.coefficient.property
  apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
  rw [neg_mul,neg_mul]
  exact neg_le_neg ((le_add_of_nonneg_right par.eta_pos.le).trans bound)

#print axioms registered_primary_velocity_reserved

section RegisteredMeanWindows

/-- A new neutral field preserves the installed phase geometry and each
cell's list of oscillating keys. -/
theorem registered_with_mean_layout {site live : Site} {A : Weight}
    (c : MixedPrimaryCover live A) (P : QuarticMeanField n M)
    (src : Fin A.weight.count → FixedGaussianMaterial site)
    (geom : Fin A.weight.count → L × X × StrongDual ℝ X) :
    (ChargedPhaseLayout (MixedPrimaryCover.registeredWithNormal c P) src geom ↔
      ChargedPhaseLayout c src geom) ∧
    ∀ o O, fourierCellPrimaryPalette live (registeredWithMean A P)
      (MixedPrimaryCover.registeredWithNormal c P) o O =
        fourierCellPrimaryPalette live A c o O :=
  ⟨Iff.rfl,fun _ _ => rfl⟩

/-- The neutral slot pays only positive derivatives of the physical
mean. Its width is the actual observation width. -/
def registeredMeanWindowPrice (site : Site) (P : QuarticMeanField n M)
    (N : ℕ) (v : Pos) (o : L) (z : X) : ℝ :=
  let e := site.chart o
  (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun j =>
    (v:ℝ)^j * ‖iteratedFDerivWithin ℝ (j+1) (P.field ∘ (e.symm : X → M)) e.target z‖)

theorem registered_mean_window_price_le (site : Site) (P : QuarticMeanField n M)
    (N : ℕ) (v : Pos) (o : L) (z : X) (C : ℝ) :
    registeredMeanWindowPrice site P N v o z ≤ C ↔
      ∀ j ≤ N, (v:ℝ)^j * ‖iteratedFDerivWithin ℝ (j+1)
        (P.field ∘ ((site.chart o).symm : X → M)) (site.chart o).target z‖ ≤ C := by
  dsimp only [registeredMeanWindowPrice]
  rw [Finset.sup'_le_iff]
  exact ⟨fun h j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    fun h j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩

theorem registered_mean_window_price_mono (site : Site) (P : QuarticMeanField n M)
    {N k : ℕ} {v w : Pos} (o : L) (z : X) (order : k ≤ N) (width : (v:ℝ) ≤ w) :
    registeredMeanWindowPrice site P k v o z ≤ registeredMeanWindowPrice site P N w o z := by
  apply (registered_mean_window_price_le site P k v o z _).mpr
  intro j hj
  have high := (registered_mean_window_price_le site P N w o z _).mp le_rfl j (hj.trans order)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le width j) (norm_nonneg _)).trans high

/-- Use the old native purchase through order m+2. A wider observer
pays a width ratio only for the derivatives actually read. -/
theorem registered_mean_window_native (site : Site) (A : Weight) (P : QuarticMeanField n M)
    (m N : ℕ) (v : Pos) (o : L) (z : X) (order : N ≤ m+2) :
    registeredMeanWindowPrice site P N v o z ≤
      (max 1 ((v:ℝ)/site.δ))^N * registeredPrimaryMeanPrice site (registeredWithMean A P) m o z := by
  let C := registeredPrimaryMeanPrice site (registeredWithMean A P) m o z
  let B := max 1 ((v:ℝ)/site.δ)
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have one : 1 ≤ B := le_max_left _ _
  have wide : (v:ℝ) ≤ B*site.δ := (div_le_iff₀ pos).mp (le_max_right _ _)
  have paid : NativePacketBound (site.chart o) z (m+2) site.δ P.field C :=
    (registered_primary_mean_price_le site (registeredWithMean A P) m o z C).mp le_rfl
  apply (registered_mean_window_price_le site P N v o z _).mpr
  intro j hj
  have bound : (v:ℝ)^j ≤ B^j*site.δ^j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ v.property.le wide j
  refine (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (paid.2 j (hj.trans order))
    (pow_nonneg (zero_le_one.trans one) j)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one hj) ((norm_nonneg _).trans paid.1))

set_option maxHeartbeats 14000000 in
/-- Discard the old neutral fee. Transfer both quadratures of every
remaining slot with their actual scalar and pay the new neutral slot once. -/
private theorem registered_reinstall_velocity_window
    (site : Site) (A W : Weight) (read : Fin W.weight.count ≃ Fin A.weight.count)
    (b : ℝ) {o : L} {N : ℕ} {v : Pos} {z : X}
    {old rate : ForcingSeedRate} {τ τ' : ℝ} {prior : ℕ}
    (observed : site.observedVelocityWindow A o N v old τ prior z)
    (slot : ∀ y i, fullIntegerVelocityOperators
      (WeightCarrierTable.integer W.weight W.label (site.phase o) (site.wavelength o))
      (site.chart o) y (some i) =
      b • fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.weight A.label (site.phase o) (site.wavelength o))
        (site.chart o) y (some (read i)))
    (C : ℝ)
    (jets : ∀ j ≤ N, (v:ℝ)^j * ‖iteratedFDerivWithin ℝ (j+1)
      (W.weight.mean ∘ ((site.chart o).symm : X → M)) (site.chart o).target z‖ ≤ C)
    (cap : C + |b| * old.value site.amplitude site.δ τ prior ≤
      rate.value site.amplitude site.δ τ' prior) :
    site.observedVelocityWindow W o N v rate τ' prior z := by
  obtain ⟨O,fees,op,hit,sub,table,bill⟩ := observed
  let e := site.chart o
  let tab := WeightCarrierTable.integer W.weight W.label (site.phase o) (site.wavelength o)
  let raw := fun i : Fin A.weight.count => fees (some i)
  let cost := fun i : Fin W.weight.count => |b| * raw (read i)
  have inside : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr hit
  have nonneg : 0 ≤ C :=
    (mul_nonneg (pow_nonneg v.property.le 0) (norm_nonneg _)).trans (jets 0 (Nat.zero_le N))
  refine ⟨O,Option.elim' C cost,op,hit,sub,?_,?_⟩
  · refine fullVelocityJetTable_of_slots tab e N v O {z} C cost ?_ ?_
    · apply fullIntegerVelocityOperators_mean tab e
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
        N v O {z} op inside sub C nonneg
      intro j hj y hy
      have eq : y = z := Set.mem_singleton_iff.mp hy
      subst y
      have paid := jets j hj
      rw [iteratedFDerivWithin_of_isOpen (j+1) e.open_target (sub hit)] at paid
      exact paid
    · intro i
      have both := table (some (read i))
      exact ⟨ForcingJet.congr op inside (ForcingJet.scale op inside b both.1)
          (fun y _ => congrArg Prod.fst (slot y i)),
        ForcingJet.congr op inside (ForcingJet.scale op inside b both.2)
          (fun y _ => congrArg Prod.snd (slot y i))⟩
  · have keep : old.Pays site.amplitude site.δ τ prior (∑ i, raw i) := by
      refine bill.down (Finset.sum_nonneg (fun i _ => (table (some i)).1.budget.2.1)) ?_
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (table none).1.budget.2.1
    rw [Fintype.sum_option]
    change rate.Pays site.amplitude site.δ τ' prior (C + ∑ i, |b| * raw (read i))
    rw [← Finset.mul_sum,read.sum_comp raw]
    exact ⟨add_nonneg nonneg (mul_nonneg (abs_nonneg b) keep.nonneg),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left keep.bound (abs_nonneg b))).trans cap⟩

/-- Replace an arbitrary old mean on an already installed table.
All old labels, phases, wavelengths and individual mode prices survive. -/
theorem registered_with_mean_window (site : Site) (A : Weight) (P : QuarticMeanField n M)
    {o : L} {N : ℕ} {v : Pos} {z : X} {old rate : ForcingSeedRate} {τ τ' : ℝ} {prior : ℕ}
    (observed : site.observedVelocityWindow A o N v old τ prior z)
    (cap : registeredMeanWindowPrice site P N v o z + old.value site.amplitude site.δ τ prior ≤
      rate.value site.amplitude site.δ τ' prior) :
    site.observedVelocityWindow (registeredWithMean A P) o N v rate τ' prior z := by
  refine registered_reinstall_velocity_window site A (registeredWithMean A P)
    (Equiv.refl _) 1 observed ?_ (registeredMeanWindowPrice site P N v o z)
    ((registered_mean_window_price_le site P N v o z _).mp le_rfl) ?_
  · intro y i
    rw [one_smul] <;> rfl
  · simpa only [abs_one,one_mul] using cap

theorem registered_mean_window_nonneg (site : Site) (P : QuarticMeanField n M)
    (N : ℕ) (v : Pos) (o : L) (z : X) : 0 ≤ registeredMeanWindowPrice site P N v o z := by
  have base := (registered_mean_window_price_le site P N v o z _).mp le_rfl 0 (Nat.zero_le N)
  exact (mul_nonneg (pow_nonneg v.property.le 0) (norm_nonneg _)).trans base

/-- An independent neutral allowance is added once, at the same exponent. -/
theorem registered_with_mean_window_plus (site : Site) (A : Weight) (P : QuarticMeanField n M)
    {o : L} {N : ℕ} {v : Pos} {z : X} {old extra : ForcingSeedRate} {τ : ℝ} (pos : 0 ≤ τ)
    (observed : site.observedVelocityWindow A o N v old τ 0 z)
    (cap : registeredMeanWindowPrice site P N v o z ≤ extra.value site.amplitude site.δ τ 0) :
    site.observedVelocityWindow (registeredWithMean A P) o N v (old.plus extra) τ 0 z := by
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have left : old.Pays site.amplitude site.δ τ 0 (old.value site.amplitude site.δ τ 0) :=
    ⟨old.value_nonneg site.positive.le hd.le τ 0,le_rfl⟩
  have right : extra.Pays site.amplitude site.δ τ 0 (registeredMeanWindowPrice site P N v o z) :=
    ⟨registered_mean_window_nonneg site P N v o z,cap⟩
  apply registered_with_mean_window site A P observed
  rw [add_comm]
  exact (left.add site.positive site.small hd pos right).bound

/-- The eta entry applies only to an unraised receipt at beta. -/
theorem registered_with_mean_window_eta (site : Site) (A : Weight) (P : QuarticMeanField n M)
    {o : L} {N : ℕ} {v : Pos} {z : X} {rate : ForcingSeedRate} {β η : ℝ}
    (pos : 0 < η) (low : site.amplitude ≤ fixedSourceThreshold 2 η 1)
    (loss : 1 ≤ (rate.loss:ℝ))
    (observed : site.observedVelocityWindow A o N v rate β 0 z)
    (cap : registeredMeanWindowPrice site P N v o z ≤ rate.value site.amplitude site.δ β 0) :
    site.observedVelocityWindow (registeredWithMean A P) o N v rate (β+η) 0 z := by
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have left : rate.Pays site.amplitude site.δ β 0 (registeredMeanWindowPrice site P N v o z) :=
    ⟨registered_mean_window_nonneg site P N v o z,cap⟩
  have right : rate.Pays site.amplitude site.δ β 0 (rate.value site.amplitude site.δ β 0) :=
    ⟨rate.value_nonneg site.positive.le hd.le β 0,le_rfl⟩
  exact registered_with_mean_window site A P observed
    (registered_double_paid pos site.positive low loss left right).bound

set_option maxHeartbeats 16000000 in
/-- The real and imaginary parts of each demodulated velocity receive
the same scalar. Only the oscillating part of the bill is scaled. -/
theorem registered_half_with_mean_window (site : Site) (A : Weight) (P : QuarticMeanField n M)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (A.weight.imagField i))
    {o : L} {N : ℕ} {v : Pos} {z : X} {old rate : ForcingSeedRate} {τ : ℝ}
    (observed : site.observedVelocityWindow A o N v old τ 0 z)
    (cap : registeredMeanWindowPrice site P N v o z +
      Real.sqrt (1/2:ℝ) * old.value site.amplitude site.δ τ 0 ≤
        rate.value site.amplitude site.δ τ 0) :
    site.observedVelocityWindow
      (registeredWithMean (A.rescaledModes (fun _ => Real.sqrt (1/2:ℝ))) P) o N v rate τ 0 z := by
  let b := Real.sqrt (1/2:ℝ)
  let W := registeredWithMean (A.rescaledModes (fun _ => b)) P
  let e := site.chart o
  let T := WeightCarrierTable.integer A.weight A.label (site.phase o) (site.wavelength o)
  let S₀ := WeightCarrierTable.integer W.weight W.label (site.phase o) (site.wavelength o)
  refine registered_reinstall_velocity_window site A W (Equiv.refl _) b observed ?_
    (registeredMeanWindowPrice site P N v o z)
    ((registered_mean_window_price_le site P N v o z _).mp le_rfl) ?_
  · intro y i
    have act (u : X) := (fullIntegerVelocityOperators_apply S₀ e y u (some i)).trans
      ((A.rescaledModes_slot (fun _ => b) smooth (site.phase o) (site.wavelength o) e y u i).trans
        (congrArg (fun t => b • t) (fullIntegerVelocityOperators_apply T e y u (some i)).symm))
    exact Prod.ext (ContinuousLinearMap.ext fun u => congrArg Prod.fst (act u))
      (ContinuousLinearMap.ext fun u => congrArg Prod.snd (act u))
  · rw [abs_of_nonneg (show 0 ≤ b from Real.sqrt_nonneg _)]
    exact cap

/-- Restrict a paid table to a lower order and a smaller observation
width without changing a single fee. -/
theorem registered_velocity_window_lower (site : Site) (W : Weight)
    {o : L} {N k : ℕ} {v w : Pos} {z : X} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    (observed : site.observedVelocityWindow W o N w rate τ prior z)
    (order : k ≤ N) (width : (v:ℝ) ≤ w) :
    site.observedVelocityWindow W o k v rate τ prior z := by
  obtain ⟨O,fees,op,hit,sub,table,bill⟩ := observed
  refine ⟨O,fees,op,hit,sub,?_,bill⟩
  have rat : max 1 ((v:ℝ)/(w:ℝ)) = 1 := max_eq_left ((div_le_one w.property).mpr width)
  intro i
  have a := (table i).1.change_width (v:=v) (U':=O) (Z':={z}) order Subset.rfl Subset.rfl
  have b := (table i).2.change_width (v:=v) (U':=O) (Z':={z}) order Subset.rfl Subset.rfl
  simpa only [rat,one_pow,one_mul] using And.intro a b

set_option maxHeartbeats 16000000 in
/-- One coarse observation at the highest source order funds all six
requests of the selected grid. The joint receipt already includes eta.
The mean may use the space freed by the two equal square-root weights. -/
theorem registered_half_with_mean_stages (site : Site) (U : Fin 2 → Weight)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (P : QuarticMeanField n M) (r m D : ℕ) (β η : ℝ) (beta : 0 ≤ β)
    (old rate : ForcingSeedRate) :
    let A := registered_band_weight U
    let W := registeredWithMean (A.rescaledModes (fun _ => Real.sqrt (1/2:ℝ))) P
    let N := quarticFeedbackOrder m D
    let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ o z, z ∈ site.obs o → site.observedVelocityWindow A o N w old (β+η) 0 z) →
    (∀ o z, z ∈ site.obs o → registeredMeanWindowPrice site P N w o z +
      Real.sqrt (1/2:ℝ) * old.value site.amplitude site.δ (β+η) 0 ≤
        rate.value site.amplitude site.δ (β+η) 0) →
    ∀ i : Fin 3, ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*β) →
      ∀ o z, z ∈ site.obs o →
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      site.observedVelocityWindow W o (quarticFeedbackSourceOrder m D i) v rate (β+η) 0 z := by
  intro A W N w observed cap i y hy o z hz v
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let read : Fin A.weight.count ≃ I := (Fintype.equivFin I).symm
  have high : site.observedVelocityWindow W o N w rate (β+η) 0 z :=
    registered_half_with_mean_window site A P (fun j => smooth (read j).1 (read j).2)
      (observed o z hz) (cap o z hz)
  have le : blockExponent r ≤ y := by rcases hy with eq | eq <;> linarith
  exact registered_velocity_window_lower site W high (quarticFeedbackSourceOrder_le m D i)
    (Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small le))

/-- A quarter of the old allowance suffices after the actual rescaling.
No new eta and no lower bound on the old coefficient are used. -/
theorem registered_half_window_reserve {C R : ℝ} (price : 0 ≤ R) (mean : C ≤ R/4) :
    C + Real.sqrt (1/2:ℝ)*R ≤ R := by
  have root : Real.sqrt (1/2:ℝ) ≤ 3/4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num),sq_nonneg (Real.sqrt (1/2:ℝ) - 3/4)]
  linarith only [mean,mul_le_mul_of_nonneg_right root price]

/-- A scalar test using the first comparison's existing square bound.
The width surcharge is explicit, even when the coarse radius exceeds
the native position width. -/
theorem registered_half_window_square_reserve {N : ℕ} {C B R h : ℝ}
    (price : 0 ≤ R) (square : (2:ℝ)^N*C^2 ≤ h^(9/8:ℝ))
    (fit : 16*(B^N)^2*h^(9/8:ℝ) ≤ (2:ℝ)^N*R^2) :
    B^N*C ≤ R/4 := by
  have charged : (2:ℝ)^N*(4*(B^N*C))^2 ≤ (2:ℝ)^N*R^2 := by
    calc
      _ = 16*(B^N)^2*((2:ℝ)^N*C^2) := by ring
      _ ≤ 16*(B^N)^2*h^(9/8:ℝ) := mul_le_mul_of_nonneg_left square (by positivity)
      _ ≤ _ := fit
  have bound := (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^N by positivity)).mp charged
  have upper : 4*(B^N*C) ≤ R := le_of_sq_le_sq bound price
  linarith only [upper]

/-- The already purchased mean at m+2D covers velocity orders up to
m+2D+2. The only remaining entries run through m+3D+5. -/
theorem registered_half_window_from_first_mean (site : Site) (A : Weight)
    (P : QuarticMeanField n M) (m D : ℕ) (v : Pos) (o : L) (z : X) {R : ℝ}
    (price : 0 ≤ R)
    (low : (max 1 ((v:ℝ)/site.δ))^(m+2*D+2) *
      registeredPrimaryMeanPrice site (registeredWithMean A P) (m+2*D) o z ≤ R/4)
    (tail : ∀ j : ℕ, m+2*D+2 < j → j ≤ m+3*D+5 →
      (v:ℝ)^j * ‖iteratedFDerivWithin ℝ (j+1) (P.field ∘ ((site.chart o).symm : X → M))
        (site.chart o).target z‖ ≤ R/4) :
    registeredMeanWindowPrice site P (quarticFeedbackOrder m D) v o z +
      Real.sqrt (1/2:ℝ)*R ≤ R := by
  apply registered_half_window_reserve price
  apply (registered_mean_window_price_le site P _ v o z _).mpr
  intro j hj
  by_cases known : j ≤ m+2*D+2
  · have paid := (registered_mean_window_native site A P (m+2*D) (m+2*D+2) v o z le_rfl).trans low
    exact (registered_mean_window_price_le site P (m+2*D+2) v o z _).mp paid j known
  · unfold quarticFeedbackOrder at hj
    exact tail j (lt_of_not_ge known) (by omega)

#print axioms registered_half_window_square_reserve
#print axioms registered_half_window_from_first_mean
#print axioms registered_with_mean_layout
#print axioms registered_mean_window_native
#print axioms registered_with_mean_window
#print axioms registered_with_mean_window_plus
#print axioms registered_with_mean_window_eta
#print axioms registered_half_with_mean_window
#print axioms registered_velocity_window_lower
#print axioms registered_half_with_mean_stages
#print axioms registered_half_window_reserve

/-- Reinstall the same physical table on a different extension of the
same charged phases. The neutral operator is independent of that extension. -/
theorem registered_same_primary_velocity_any_mean
    (site : Site) (U : Weight) (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (src prior : Fin U.weight.count → FixedGaussianMaterial site)
    (geom : Fin U.weight.count → L × X × StrongDual ℝ X)
    (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) wave) U)
    (Q : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister prior other) wave) U)
    (current : ChargedPhaseLayout P src geom) (previous : ChargedPhaseLayout Q prior geom)
    (named : U.label = sampledPrimaryLabel)
    {o : L} {z : X} {N : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ} {d : ℕ}
    (observed : (site.withMaterialPhases (chargedPhaseRegister prior other) wave).observedVelocityWindow
      U o N ell rate τ d z) :
    (site.withMaterialPhases (chargedPhaseRegister src other) wave).observedVelocityWindow
      U o N ell rate τ d z := by
  obtain ⟨O,fee,opened,here,chart,table,paid⟩ := observed
  have inside : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr here
  refine ⟨O,fee,opened,here,chart,?_,paid⟩
  intro i
  cases i with
  | none => exact table none
  | some a =>
    have label : U.label a = Finsupp.single (Sum.inl a.val) 1 := by rw [named] <;> rfl
    have eq (y : X) (hy : y ∈ O) :=
      registered_velocity_slot P Q current previous other wave wave a a label label
        rfl rfl rfl rfl o y (chart hy) rfl rfl
    have modes := table (some a)
    exact ⟨ForcingJet.congr opened inside modes.1 (fun y hy => congrArg Prod.fst (eq y hy)),
      ForcingJet.congr opened inside modes.2 (fun y hy => congrArg Prod.snd (eq y hy))⟩

#print axioms registered_same_primary_velocity_any_mean

end RegisteredMeanWindows

end TwoBandPrices

section RegisteredGridSingle
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The spatial Jacobian, each corrected angular mass, and the center strength all
have separate bounds on the same grid. This estimate uses only the zeroth-order
entries of the already funded coefficients and allows a zero density. -/
theorem ReachedGaussianPartition.registered_one_band_magnitude (order p J:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (d w step:{t:ℝ//0<t}) (small:(d:ℝ)≤w) (mesh:(step:ℝ)≤d)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (fees:ℕ→ℝ×ℝ)
    (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (μcap sheetCap:ℝ≥0) (hm:(E₀.gaussian R order i).law₀.real univ≤μcap)
    (hs:((R i.val).packet.density a:ℝ)≤sheetCap)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let jac:=((step:ℝ)/(d:ℝ))^n
    Real.sqrt (atoms.weight l)*Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) ≤
      Real.sqrt μcap*Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees) := by
  intro jac
  have mass : atoms.weight l≤μcap := (Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>(atoms.positive j).le) (Finset.mem_univ l)).trans (atoms.mass.le.trans hm)
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order C j).densityRead R E₀ order j C i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val|≤(fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p C i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have space : jac≤1 := pow_le_one₀ (div_nonneg step.property.le d.property.le) ((div_le_one d.property).mpr mesh)
  have sheet : jac*((R i.val).packet.density a:ℝ)≤sheetCap :=
    (mul_le_of_le_one_left ((R i.val).packet.density a).property space).trans hs
  exact mul_le_mul (Real.sqrt_le_sqrt mass)
    (Real.sqrt_le_sqrt (mul_le_mul sheet (max_le nonneg strength) (le_max_left _ _) sheetCap.property))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- All observations of the actual primary fields, at their coarse and fine return
widths. The count and the velocity prices use the same finite register. Only active
supports contribute, and the zero Fourier mean carries zero velocity. -/
theorem ReachedGaussianPartition.registered_one_band_velocity [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨cover,countEq,lossEq,src,geom,letter⟩ := E₀.charged_sitewise_native_velocities_on_buffer R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms angleBound other later
  refine ⟨src,?_⟩
  intro phase observed
  let originalCover : MixedPrimaryCover observed U :=
    ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
      cover.label,cover.countRate,cover.loss,cover.count⟩
  refine ⟨originalCover,countEq,lossEq,geom,?_⟩
  intro k grade chart chartBound y receiver o z hz v
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac:=((step:ℝ)/(d:ℝ))^n
  let scalar := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
    Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
      max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  have mesh : (step:ℝ)≤d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le small par.beta_pos.le))
  have scalarCap (a:Fin U.weight.count) : scalar a≤(mass*material:ℝ≥0) := by
    have hc : center a∈(E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact E₀.registered_one_band_magnitude R order p J C (room a) (pick a).1 d w step within mesh
      (center a) hc fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
  let tab := fun t:L=>WeightCarrierTable.integer U.weight U.label (observed.phase t) (observed.wavelength t)
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let τ := par.β
  let sourceCap := ((mass*material:ℝ≥0):ℝ)*(tariff.toNNReal:ℝ)*(1+(2:ℝ)^N*(value.toNNReal:ℝ))
  let moved := site.amplitude^(-(N:ℝ)*τ)
  let eachFee := (chart:ℝ)*(moved*sourceCap)
  let list : Option (Fin U.weight.count) → ℝ := Option.elim' 0 (fun a=>if a∈active then eachFee else 0)
  have target : z∈(site.chart o).target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have y0 : 0≤y := by rcases receiver with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have smallV : (v:ℝ)≤1 := (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le small y0)).trans_eq Real.sqrt_one
  have mv : 0≤moved := Real.rpow_nonneg site.positive.le _
  have sc : 0≤sourceCap := by dsimp only [sourceCap]; positivity
  have ef : 0≤eachFee := mul_nonneg chart.property (mul_nonneg mv sc)
  have carried (a:Fin U.weight.count) (hit:a∈active) :
      ∃O:Set Model,IsOpen O ∧ z∈O ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) eachFee := by
    obtain ⟨_,_,_,_,freq,window,Ω,openΩ,marked,domain,re,im⟩ := letter a
    obtain ⟨p₀,hp₀,eqp⟩ := (Finset.mem_filter.mp hit).2
    let e := site.chart (cover.source a)
    have atSource : (site.chart o).symm z∈e.source := eqp ▸ e.map_target (domain (marked hp₀))
    have atP : e ((site.chart o).symm z)=p₀ := by rw [←eqp];exact e.right_inv (domain (marked hp₀))
    let rawFee := scalar a*tariff*(1+(2:ℝ)^N*‖(src a).frequency‖)
    let factor := (max 1 ((v:ℝ)/(d:ℝ)))^k
    have fr : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).1) (factor*rawFee) :=
      re.change_width grade Subset.rfl Subset.rfl
    have fi : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).2) (factor*rawFee) :=
      im.change_width grade Subset.rfl Subset.rfl
    have factorBound : factor≤moved :=
      (forcingSeed_width_ratio site.positive small par.beta_pos.le (le_refl (0:ℝ)) band receiver k).trans
        (Real.rpow_le_rpow_of_exponent_ge site.positive small (by
          have kk:(k:ℝ)≤N:=by exact_mod_cast grade
          dsimp only [τ]
          nlinarith only [mul_le_mul_of_nonneg_right kk par.beta_pos.le]))
    have rawCap : rawFee≤sourceCap := mul_le_mul
      (mul_le_mul (scalarCap a) (Real.le_coe_toNNReal _) (by
        dsimp only [tariff]
        have nn := E₀.physical_amplitude_observer R w bumps siteSmall (N+1) (owner (room a).val)
          (∅:Set Model) (empty_subset _)
        obtain ⟨_,q⟩:=nn
        exact mul_nonneg (mul_nonneg (by positivity) (q (room a)).1) (NNReal.coe_nonneg _))
        (NNReal.coe_nonneg _))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freq.trans (Real.le_coe_toNNReal _)) (by positivity)))
      (by positivity) (by positivity)
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    obtain ⟨V,op,mem,rr,ii⟩ := returnedVelocity_at_observer U site phase wave
      (cover.source a) o (some a) k v smallV Ω (cover.body a) openΩ z target atSource T (by exact_mod_cast tr.1)
      (by change e ((site.chart o).symm z)∈Ω;rw [atP];exact marked hp₀)
      (by change e ((site.chart o).symm z)∈cover.body a;rw [atP];exact hp₀)
      (fun l positive enough=>tr.2 site.center site.scale site.smallScale _ _ z hz
        (window ⟨p₀,hp₀,eqp⟩) l positive (by omega)) (factor*rawFee) ⟨fr,fi⟩
    have price : (returnedVelocityChartPrice T k:ℝ)*(factor*rawFee)≤eachFee :=
      mul_le_mul (by exact_mod_cast chartBound) (mul_le_mul factorBound rawCap re.budget.2.1 mv)
        fr.budget.2.1 chart.property
    exact ⟨V,op,mem,rr.increase price,ii.increase price⟩
  have off (a:Fin U.weight.count) (outside:a∉active) :
      (site.chart o).symm z∉tsupport (U.weight.realField a)∪tsupport (U.weight.imagField a) := by
    intro hit
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.elim (cover.realBody a) (cover.imagBody a)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab o) (site.chart o)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) k v (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _:Model=>(0:PacketTarget)) y‖≤0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:PacketTarget),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,member,ins,table⟩ := exists_singleton_fullVelocityJetTable (tab o) (site.chart o) z target
    k v (site.chart o).target (site.chart o).open_target target active (fun _=>eachFee) 0 off mean carried
  refine ⟨O,list,op,member,ins,table,?_⟩
  have countPaid : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count o z hz).trans ?_⟩
    rw [countEq,lossEq]
    dsimp only [τ,ForcingSeedRate.value,NNReal.coe_mul]
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ count.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive small
    exact le_of_eq (by ring)
  let word : ForcingSeedRate := ⟨chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal)),N⟩
  have single : word.Pays site.amplitude site.δ τ 0 eachFee := by
    refine ⟨ef,?_⟩
    dsimp only [word,eachFee,moved,sourceCap,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have total : (∑a,list a)=(active.card:ℝ)*eachFee := by
    rw [Fintype.sum_option]
    have restrict : (∑i,list (some i))=∑i∈active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi=>by simp [list,hi])).symm
    have constant : (∑i∈active,list (some i))=∑_i∈active,eachFee :=
      Finset.sum_congr rfl (fun i hi=>by simp [list,hi])
    rw [restrict,constant]
    simp [list,nsmul_eq_mul]
  rw [total]
  exact countPaid.mul site.positive (Real.rpow_pos_of_pos site.positive _) single

#print axioms ReachedGaussianPartition.registered_one_band_velocity

end RegisteredGridSingle

section RegisteredFineFirstComparison

open Filter IsManifold GaussianPrimary GlobalEmbedding.Upgrade
open scoped Classical ContDiff BigOperators NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 36000
@[reducible] private local instance registeredFirstGramFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFirstGramFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

section RegisteredReplacedMean

open GlobalEmbedding.Upgrade

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {A B C : Weight}

set_option maxHeartbeats 34000000 in
/-- Reuse the exact list of means and every right comparison. The additional
left comparison is the old observed Gram minus the new one. The first
receiver ignores both later weights. -/
def registeredReplacedFirstMean
    (W V Z : Weight) (budget : 3 ≤ (raw.meanError 0:ℝ))
    (old : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) A B C (0:Fin 2).castSucc)
    (changeGram : let T := site.withMaterialPhases phase wave
      let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
      ∀ o z, z ∈ site.obs o → ∀ k ≤ N, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y =>
        A.observedGram A (T.phase o) (T.wavelength o) (T.chart o) y u v -
        W.observedGram W (T.phase o) (T.wavelength o) (T.chart o) y u v)
        z k site.δ (site.amplitude^(9/8:ℝ)*(‖u‖*‖v‖)))) :
    MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw W V Z (0:Fin 2).castSucc := by
  let T := site.withMaterialPhases phase wave
  let err := fun o z k => old.error o z k + site.amplitude^(9/8:ℝ)
  refine ⟨old.count,old.summands,old.value,err,old.movement,?_,old.paidPosition,?_,?_⟩
  · intro o z hz k hk u v
    obtain ⟨O,read,f,c,d,op,mem,active,price,left,right⟩ := old.remaining o z hz k hk u v
    refine ⟨O,read,f,c+site.amplitude^(9/8:ℝ)*(‖u‖*‖v‖),d,op,mem,active,?_,?_,right⟩
    · dsimp only [err]
      rw [add_mul,add_right_comm c]
      exact add_le_add price le_rfl
    · let before := fun y =>
        (mixedChartLift T A B C (0:Fin 2).castSucc).formalMean o (T.chart o) u v y - f y
      let gram := fun U : Weight =>
        fun y => U.observedGram U (T.phase o) (T.wavelength o) (T.chart o) y u v
      have eq : (fun y =>
          (mixedChartLift T W V Z (0:Fin 2).castSucc).formalMean o (T.chart o) u v y - f y) =
          before + (fun y => gram A y - gram W y) := by
        funext y
        let demand := quarticPacketComponent (T.chart o) u v T.demand.val y
        change demand - gram W y - f y = (demand - gram A y - f y) + (gram A y - gram W y)
        abel
      change Nonempty (QuarticComponentJet (fun y =>
        (mixedChartLift T W V Z (0:Fin 2).castSucc).formalMean o (T.chart o) u v y - f y)
        z k site.δ (c+site.amplitude^(9/8:ℝ)*(‖u‖*‖v‖)))
      rw [eq]
      have δp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
      exact registered_two_components δp.le left (changeGram o z hz k hk u v) le_rfl
  · intro o z hz k hk
    have hp := site.positive
    have paid := old.paidError o z hz k hk
    change (Real.sqrt site.amplitude)^2 * old.error o z k ≤
      ((registeredFirstMeanShare raw 2).meanError 0:ℝ) * site.amplitude^(2+1/8:ℝ) at paid
    have share : ((registeredFirstMeanShare raw 2).meanError 0:ℝ) = 2 := by
      simp [registeredFirstMeanShare]
    rw [share] at paid
    change (Real.sqrt site.amplitude)^2 * (old.error o z k + site.amplitude^(9/8:ℝ)) ≤
      (raw.meanError 0:ℝ) * site.amplitude^(2+1/8:ℝ)
    have one : (Real.sqrt site.amplitude)^2 * site.amplitude^(9/8:ℝ) =
        site.amplitude^(2+1/8:ℝ) := by
      rw [Real.sq_sqrt hp.le,show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add hp,Real.rpow_one]
    rw [mul_add,one]
    calc
      _ ≤ 2*site.amplitude^(2+1/8:ℝ) + site.amplitude^(2+1/8:ℝ) := add_le_add paid le_rfl
      _ = 3*site.amplitude^(2+1/8:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg hp.le _)
  · intro l hl o z hz
    obtain ⟨fees,pay,reg⟩ := old.jets l hl o z hz
    refine ⟨fees,?_,reg⟩
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := fun K => pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates K
    have fixed : par (registeredFirstMeanShare raw 2) = par raw :=
      registered_first_share_parameters (q:=q) j β basis site r m rates raw 2
    change (raw.mean l).Pays site.amplitude site.δ ((par raw).β+(par raw).η) (l.val+1) (∑ i,fees i)
    rw [← fixed]
    exact pay

#print axioms registeredReplacedFirstMean

set_option maxHeartbeats 22000000 in
/-- Apply the two-unit receipt to any new table at the installed phases.
The measured increment is new minus old, with one unit available. -/
theorem registered_first_mean_replace
    (W V Z : Weight) (budget : 3 ≤ (raw.meanError 0:ℝ))
    (paid : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) A B C (0:Fin 2).castSucc))
    (increment : let T := site.withMaterialPhases phase wave
      let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
      let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
      ∀ o z, z ∈ site.obs o → ∀ u v : X,
      ForcingJet N δ (site.chart o).target {z} (fun y =>
        W.observedGram W (T.phase o) (T.wavelength o) (T.chart o) y u v -
        A.observedGram A (T.phase o) (T.wavelength o) (T.chart o) y u v)
        (site.amplitude^(9/8:ℝ)*(‖u‖*‖v‖))) :
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      W V Z (0:Fin 2).castSucc) := by
  obtain ⟨old⟩ := paid
  refine ⟨registeredReplacedFirstMean (q:=q) (raw:=raw) W V Z budget old ?_⟩
  intro T N o z hz k hk u v
  let e := site.chart o
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
  let gram := fun U : Weight =>
    fun y => U.observedGram U (T.phase o) (T.wavelength o) (T.chart o) y u v
  have eq : (fun y => gram A y - gram W y) = -(fun y => gram W y - gram A y) :=
    funext fun _ => (neg_sub _ _).symm
  have jet := ForcingJet.neg e.open_target sub (increment o z hz u v)
  change Nonempty (QuarticComponentJet (fun y => gram A y - gram W y)
    z k site.δ (site.amplitude^(9/8:ℝ)*(‖u‖*‖v‖)))
  rw [eq]
  refine ⟨⟨e.target,e.open_target,hit,(jet.smooth z hit).of_le (by simp),?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k e.open_target hit]
  exact jet.budget.2.2 k hk z (mem_singleton z)

#print axioms registered_first_mean_replace

end RegisteredReplacedMean


/-- One unit of the first comparison, on the signed sum of real metric
changes. This is the full chart tensor at the original observing width. -/
def RegisteredFineRealChange (site : Site) (r m : ℕ) (A : Weight) {d : ℕ}
    (F H : Fin d → M → PacketTarget) : Prop :=
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
  let δ : Pos := ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩
  ∀ o z, z ∈ site.obs o →
    let e := site.chart o
    ForcingJet N δ e.target {z}
      (registeredRealFieldGram F H e -
        registeredRealFieldGram A.weight.realField A.weight.imagField e)
      (site.amplitude^(9/8:ℝ))

variable [DecidableEq L] {q : ℕ} {J F₀ : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F₀} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}

/-- A common neutral slot cancels. The two actual registers need not have
the same size. All subsequent weights are chosen after this comparison. -/
theorem registered_fine_real_first (A W : Weight)
    (prior : A.label = sampledPrimaryLabel) (named : W.label = sampledPrimaryLabel)
    (same : W.weight.mean = A.weight.mean) (budget : 3 ≤ (raw.meanError 0:ℝ))
    (paid : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) A A A (0:Fin 2).castSucc))
    (changeGram : RegisteredFineRealChange site r m A W.weight.realField W.weight.imagField) :
    ∀ V Z : Weight, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m
      rates raw W V Z (0:Fin 2).castSucc) := by
  intro V Z
  refine registered_first_mean_replace (q:=q) (raw:=raw) W V Z budget paid ?_
  intro T N δ o z hz u v
  let e := site.chart o
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
  apply ForcingJet.congr e.open_target sub
    (ForcingJet.bilinear_component e.open_target sub (changeGram o z hz) u v)
  intro y _
  change W.observedGram W (T.phase o) (T.wavelength o) e y u v -
    A.observedGram A (T.phase o) (T.wavelength o) e y u v = _
  rw [registered_observed_real_fields W named,registered_observed_real_fields A prior,same,
    add_sub_add_left_eq_sub] <;> rfl

#print axioms registered_fine_real_first

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}

/-- Both sets of angular weights have already been applied to the physical
positions. In particular the fresh family may use any sheet gain and any
angle-dependent reweighting. Each repeated angular occurrence is counted. -/
theorem registered_fine_primary_first
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (old fresh : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (v : Pos) (budget : 3 ≤ (raw.meanError 0:ℝ)) :
    let A : Weight := ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let W : Weight := ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) A A A (0:Fin 2).castSucc) →
    RegisteredFineRealChange site r m A W.weight.realField W.weight.imagField →
    ∀ V Z : Weight, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m
      rates raw W V Z (0:Fin 2).castSucc) := by
  intro A W paid
  exact registered_fine_real_first (q:=q) (raw:=raw) A W rfl rfl rfl budget paid

#print axioms registered_fine_primary_first

/-- The flat register reads the same tensor as the angular rule at each
lattice point, with the weights already applied to both positions. -/
theorem registered_fine_lattice_real
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (P : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (v : Pos) (e : OpenPartialHomeomorph M X) :
    let A := originalSiteLatticeWeight atoms P (fun _ => (v:ℝ)^2)
    registeredRealFieldGram A.realField A.imagField e =
      fun z => ∑ i : I, ∑ l, (atoms i l).diagonal (P i l) e z := by
  intro A
  let layout := Σ a : (Σ i : I, Fin (points i)), Fin 1 × Fin (atoms a.1 a.2).count
  let read : Fin A.count ≃ layout := (Fintype.equivFin layout).symm
  funext z
  let ground := fun a : layout =>
    ((atoms a.1.1 a.1.2).positions (P a.1.1 a.1.2)).chartMean e a.2.2 z
  calc
    _ = ∑ i : Fin A.count, ground (read i) := rfl
    _ = ∑ a : layout, ground a := read.sum_comp ground
    _ = ∑ i : I, ∑ l, (atoms i l).diagonal (P i l) e z := by
      rw [Fintype.sum_sigma,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      rw [Fintype.sum_prod_type,Fin.sum_univ_one] <;> rfl

#print axioms registered_fine_lattice_real

/-- For the actual grouped fields, their two smoothness witnesses suffice
to reduce the entire comparison to numerical derivatives. All old
imaginary smoothness is obtained directly from the lattice. -/
theorem registered_fine_lattice_change
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (old : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (v : Pos) (site : Site) (r m : ℕ) {d : ℕ} (F H : Fin d → M → PacketTarget)
    (sf : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (F i))
    (sh : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (H i)) :
    let A : Weight := ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    RegisteredFineRealChange site r m A F H ↔
      ∀ o : L, let e := site.chart o
        let delta := registeredRealFieldGram F H e -
          (fun y => ∑ i : I, ∑ l, (atoms i l).diagonal (old i l) e y)
        ∀ z ∈ site.obs o, ∀ k ≤ N,
          site.δ^k * ‖iteratedFDeriv ℝ k delta z‖ ≤ site.amplitude^(9/8:ℝ) := by
  intro A N
  let G : GlobalSamplingPrimary (Fin d) n M := ⟨F,H,sf,sh⟩
  have read (e : OpenPartialHomeomorph M X) :
      registeredRealFieldGram A.weight.realField A.weight.imagField e =
      fun y => ∑ i : I, ∑ l, (atoms i l).diagonal (old i l) e y :=
    registered_fine_lattice_real atoms old v e
  constructor
  · intro paid o e delta z hz k hk
    have jet : ForcingJet N ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ e.target {z}
        (registeredRealFieldGram F H e -
          registeredRealFieldGram A.weight.realField A.weight.imagField e)
        (site.amplitude^(9/8:ℝ)) := paid o z hz
    rw [read e] at jet
    exact jet.budget.2.2 k hk z (mem_singleton z)
  intro paid
  unfold RegisteredFineRealChange
  intro N₀ δ o z hz e
  rw [read e]
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have newReg : ContDiffOn ℝ ∞ (registeredRealFieldGram F H e) e.target :=
    ContDiffOn.sum (s:=Finset.univ) fun i _ => G.chartMean_smooth e he i
  have oldReg : ContDiffOn ℝ ∞
      (fun y => ∑ i : I, ∑ l, (atoms i l).diagonal (old i l) e y) e.target :=
    ContDiffOn.sum (s:=Finset.univ) fun i _ => ContDiffOn.sum (s:=Finset.univ)
      fun l _ => (atoms i l).diagonal_smooth (old i l) e he
  have reg := newReg.sub oldReg
  refine ⟨reg,reg.of_le (by simp),Real.rpow_nonneg site.positive.le _,?_⟩
  intro k hk y hy
  have eq : y = z := mem_singleton_iff.mp hy
  subst y
  exact paid o z hz k hk

#print axioms registered_fine_lattice_change

/-- Test the actual signed grid increment without any angular, spatial
or derivative multiplicity loss. The new gains may vary by sheet,
lattice point and angle. All table smoothness follows from the primary
fields. The old allowance is available at every installed phase. -/
theorem ReachedGaussianPartition.registered_fine_grid_first
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {laws : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner x)) site (owner x) j metric
      (laws (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)
    (order : ℕ) (step v : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old base : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (gain : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → ℝ)
    (budget : 3 ≤ (raw.meanError 0:ℝ)) :
    let fresh := fun i l => (base i l).reweight (gain i l)
    let A : Weight := ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let W : Weight := ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    (∀ (φ : Letter → M → ℝ) (wave₀ : Letter → ℝ),
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ wave₀ r m rates
        (registeredFirstMeanShare raw 2) A A A (0:Fin 2).castSucc)) →
    (∀ o : L, let e := site.chart o
      let delta := chartTensorField e (E₀.registeredGridTensor R order step atoms fresh).val -
        chartTensorField e (E₀.registeredGridTensor R order step atoms old).val
      ∀ z ∈ site.obs o, ∀ k ≤ N,
        site.δ^k * ‖iteratedFDeriv ℝ k delta z‖ ≤ site.amplitude^(9/8:ℝ)) →
    ∀ (φ : Letter → M → ℝ) (wave₀ : Letter → ℝ) (V Z : Weight),
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ wave₀ r m rates raw
        W V Z (0:Fin 2).castSucc) := by
  intro fresh A W N paid changeGram φ wave₀
  refine registered_fine_primary_first (q:=q) (raw:=raw) atoms old fresh v budget (paid φ wave₀) ?_
  unfold RegisteredFineRealChange
  intro N₀ δ o z hz e
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  let T := fun (P : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) =>
      chartTensorField e (E₀.registeredGridTensor R order step atoms P).val
  have read (P : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
      let U := originalSiteLatticeWeight atoms P (fun _ => (v:ℝ)^2)
      registeredRealFieldGram U.realField U.imagField e = T P := by
    intro U
    exact (registered_fine_lattice_real atoms P v e).trans
      (E₀.registered_grid_tensor_chart R order step atoms P e).symm
  have smooth (P : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
      ContDiffOn ℝ ∞ (T P) e.target := by
    dsimp only [T]
    rw [E₀.registered_grid_tensor_chart R order step atoms P e]
    exact ContDiffOn.sum (s:=Finset.univ) fun i _ => ContDiffOn.sum (s:=Finset.univ)
      fun l _ => (atoms i l).diagonal_smooth (P i l) e he
  have reg := (smooth fresh).sub (smooth old)
  have newer : registeredRealFieldGram W.weight.realField W.weight.imagField e = T fresh := read fresh
  have prior : registeredRealFieldGram A.weight.realField A.weight.imagField e = T old := read old
  change ForcingJet N₀ δ e.target {z} (registeredRealFieldGram W.weight.realField
    W.weight.imagField e - registeredRealFieldGram A.weight.realField A.weight.imagField e)
    (site.amplitude^(9/8:ℝ))
  rw [newer,prior]
  refine ⟨reg,reg.of_le (by simp),Real.rpow_nonneg site.positive.le _,?_⟩
  intro k hk y hy
  have eq : y = z := mem_singleton_iff.mp hy
  subst y
  exact changeGram o z hz k hk

#print axioms ReachedGaussianPartition.registered_fine_grid_first

end RegisteredFineFirstComparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
