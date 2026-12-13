import CriticalEmbedding.Feedback.SelectedStrain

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
section GaugeCubatureResolve
section GaugeFeedbackRows
open GlobalEmbedding.Paper.SymmetricSquareNorms
section GaugeNodeBudget

section RegisteredMeanGram

set_option maxHeartbeats 9000000 in
/-- The neutral slot of a weight with nonzero letter labels cannot
resonate with any letter, in either order. Both neutral tests fire on
the neutral pair and recover the full metric of the mean. -/
private theorem registered_gram_neutral_pair (W : Weight)
    (nonzero : ∀ i, W.label i ≠ 0) (φ : (ℕ ⊕ ℕ) → X → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let p := WeightCarrierTable.integer W.weight W.label φ wave
    W.observedGram W φ wave e z u v =
      chartTensorField e (inducedMetric (I:=IM) W.weight.mean) z u v +
      ∑ i : Fin W.weight.count, ∑ j : Fin W.weight.count,
        let x := realVelocityCoefficients p e z u (some i)
        let y := realVelocityCoefficients p e z v (some j)
        (if W.label i = W.label j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0) +
        (if W.label i+W.label j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0) := by
  classical
  intro p
  let k := W.carriers φ wave
  let G (i j : Option (Fin W.weight.count)) :=
    let x := realVelocityCoefficients p e z u i
    let y := realVelocityCoefficients p e z v j
    (if k.slotLabel i = k.slotLabel j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0) +
    (if k.slotLabel i+k.slotLabel j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0)
  have nz (i : Fin W.weight.count) : k.label i ≠ 0 := nonzero i
  have row (j) : G none (some j) = 0 := by
    simp only [G,LiftedWeightCarriers.slotLabel,zero_add,if_neg (nz j).symm,if_neg (nz j)]
  have col (i) : G (some i) none = 0 := by
    simp only [G,LiftedWeightCarriers.slotLabel,add_zero,if_neg (nz i)]
  have vel (t : X) : (realVelocityCoefficients p e z t none).1 =
      weightChartVelocity e W.weight.mean z t := by
    simpa only [LiftedWeightCarriers.slotLabel,map_zero,Real.cos_zero,Real.sin_zero,
      one_smul,zero_smul,add_zero,weightRealSlot] using k.realizes_slot e z t none
  have diag : G none none = chartTensorField e (inducedMetric (I:=IM) W.weight.mean) z u v := by
    simp only [G,LiftedWeightCarriers.slotLabel,zero_add,if_pos rfl,vel]
    change _ = inner ℝ (weightChartVelocity e W.weight.mean z u) (weightChartVelocity e W.weight.mean z v)
    ring
  unfold MixedPhysicalWeight.observedGram
  rw [fourth_gram_resonant_slots]
  change (∑ i, ∑ j, G i j) = chartTensorField e (inducedMetric (I:=IM) W.weight.mean) z u v +
    ∑ i, ∑ j, G (some i) (some j)
  simp only [Fintype.sum_option,row,col,diag,Finset.sum_const_zero,zero_add,add_zero] <;> ac_rfl

set_option maxHeartbeats 12000000 in
/-- Adding a genuine mean leaves the sampled diagonal unchanged and
adds precisely the metric of that mean to the recorded zero mode. -/
theorem registered_with_mean_gram (W : Weight) (P : QuarticMeanField n M)
    (zero : W.weight.mean = 0) (named : W.label = sampledPrimaryLabel)
    (φ : (ℕ ⊕ ℕ) → X → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    (registeredWithMean W P).observedGram (registeredWithMean W P) φ wave e z u v =
      W.observedGram W φ wave e z u v + chartTensorField e (inducedMetric (I:=IM) P.field) z u v := by
  have nz (i : Fin W.weight.count) : W.label i ≠ 0 := by
    rw [named]
    intro bad
    have key := DFunLike.congr_fun bad (Sum.inl i.val)
    exact (one_ne_zero : (1:ℤ) ≠ 0) (by
      simpa only [sampledPrimaryLabel,Finsupp.single_eq_same,Finsupp.zero_apply] using key)
  have old : chartTensorField e (inducedMetric (I:=IM) W.weight.mean) z u v = 0 := by
    rw [zero]
    have off (t : X) : weightChartVelocity e (0 : M → CriticalEmbedding.E (criticalDim n)) z t = 0 := by
      change (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
        (fun _ : M => (0 : CriticalEmbedding.E (criticalDim n))) (e.symm z)) (inverseChartTangent e z t) = 0
      simp
    change inner ℝ (weightChartVelocity e 0 z u) (weightChartVelocity e 0 z v) = 0
    rw [off,inner_zero_left]
  have replaced := registered_gram_neutral_pair (registeredWithMean W P) nz φ wave e z u v
  have base := registered_gram_neutral_pair W nz φ wave e z u v
  dsimp only at replaced base
  rw [replaced,base,old,zero_add,add_comm (chartTensorField e
    (inducedMetric (I:=IM) (registeredWithMean W P).weight.mean) z u v)]
  <;> rfl

#print axioms registered_with_mean_gram

set_option maxHeartbeats 9000000 in
/-- Before taking the Fourier mean the two ordered mixed products
remain present in the induced metric of the actual field. -/
theorem registered_with_mean_metric (W : Weight) (P : QuarticMeanField n M)
    (zero : W.weight.mean = 0) (x : M) :
    inducedMetric (I:=IM) (registeredWithMean W P).weight.field x =
      inducedMetric (I:=IM) W.weight.field x +
        metricCrossTerm (I:=IM) W.weight.field P.field x + inducedMetric (I:=IM) P.field x := by
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ W.weight.field :=
    W.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField)
      (fun j _ => W.weight.realSmooth j))
  have update : (registeredWithMean W P).weight.field = W.weight.field + P.field := by
    change P.field + ∑ i, W.weight.realField i = (W.weight.mean + ∑ i, W.weight.realField i) + P.field
    rw [zero,zero_add,add_comm]
  rw [update]
  exact GlobalEmbedding.Offline.inducedMetric_add W.weight.field P.field smooth P.smooth x

#print axioms registered_with_mean_metric

private theorem registered_mean_velocity_jet (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : Pos) (C : ℝ)
    (paid : NativePacketBound e z m δ P.field C) :
    ForcingJet m δ e.target {z} (fderiv ℝ (P.field ∘ (e.symm : X → M))) C := by
  have sf : ContDiffOn ℝ ∞ (P.field ∘ (e.symm : X → M)) e.target :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  apply ForcingJet.derivative e.open_target sf ((norm_nonneg _).trans paid.1)
  intro k hk y hy
  have eq : y = z := mem_singleton_iff.mp hy
  subst y
  have b := paid.2 k hk
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz] at b
  exact b

set_option maxHeartbeats 12000000 in
/-- At every paid observer the derivative of the new mean costs at
most its native price. Its full tensor square costs the binomial factor
times the square of that price at the original width. -/
theorem registered_mean_metric_jet (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : Pos) (C : ℝ)
    (paid : NativePacketBound e z m δ P.field C) :
    ForcingJet m δ e.target {z} (chartTensorField e (inducedMetric (I:=IM) P.field)) (2^m*C^2) := by
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hz
  have velocity := registered_mean_velocity_jet P e he z hz m δ C paid
  rw [pow_two C,← mul_assoc]
  apply ForcingJet.congr e.open_target sub (ForcingJet.bilinear e.open_target sub
    (CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=CriticalEmbedding.E (criticalDim n)))
    CriticalEmbedding.NewBatch09.norm_orderedGram_le_one velocity velocity)
  intro y hy
  rw [chartTensorField_inducedMetric_eqOn e he P.field P.smooth hy]
  ext u v <;> rfl

#print axioms registered_mean_metric_jet

set_option maxHeartbeats 9000000 in
/-- The price applies directly to the difference of the two actual
formal observables, for every choice of the observation phases. -/
theorem registered_with_mean_gram_jet (W : Weight) (P : QuarticMeanField n M)
    (zero : W.weight.mean = 0) (named : W.label = sampledPrimaryLabel)
    (φ : (ℕ ⊕ ℕ) → X → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : Pos) (C : ℝ)
    (paid : NativePacketBound e z m δ P.field C) (u v : X) :
    ForcingJet m δ e.target {z}
      (fun y => (registeredWithMean W P).observedGram (registeredWithMean W P) φ wave e y u v -
        W.observedGram W φ wave e y u v) (2^m*C^2*(‖u‖*‖v‖)) := by
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hz
  have tensor := registered_mean_metric_jet P e he z hz m δ C paid
  apply ForcingJet.congr e.open_target sub (ForcingJet.bilinear_component e.open_target sub tensor u v)
  intro y _
  simp only [registered_with_mean_gram W P zero named,add_sub_cancel_left]

#print axioms registered_with_mean_gram_jet

set_option maxHeartbeats 18000000 in
/-- The physical metric change also contains the two ordered cross
products with the original field. Their price uses the actual derivative
of that field at this observer, including cancellations between letters. -/
theorem registered_with_mean_metric_jet (W : Weight) (P : QuarticMeanField n M)
    (zero : W.weight.mean = 0)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : Pos) (C : ℝ)
    (paid : NativePacketBound e z m δ P.field C) :
    let A := registeredWindowCost m δ {z} (fderiv ℝ (W.weight.field ∘ (e.symm : X → M)))
    ForcingJet m δ e.target {z}
      (chartTensorField e (inducedMetric (I:=IM) (registeredWithMean W P).weight.field) -
        chartTensorField e (inducedMetric (I:=IM) W.weight.field))
      (2^m*(2*A*C+C^2)) := by
  intro A
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hz
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ W.weight.field :=
    W.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField)
      (fun j _ => W.weight.realSmooth j))
  let F := W.weight.field ∘ (e.symm : X → M)
  have sf : ContDiffOn ℝ ∞ F e.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have a : ForcingJet m δ e.target {z} (fderiv ℝ F) A :=
    (registered_window_jet m δ {z} e.target _ isCompact_singleton e.open_target sub
      (sf.fderiv_of_isOpen e.open_target (m:=∞) (by simp))).1
  have c := registered_mean_velocity_jet P e he z hz m δ C paid
  let G := CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=CriticalEmbedding.E (criticalDim n))
  have norm : ‖G‖ ≤ 1 := CriticalEmbedding.NewBatch09.norm_orderedGram_le_one
  have cross : ForcingJet m δ e.target {z}
      (chartTensorField e (metricCrossTerm (I:=IM) W.weight.field P.field))
      (2^m*A*C + 2^m*C*A) := by
    apply ForcingJet.congr e.open_target sub (ForcingJet.add e.open_target sub
      (ForcingJet.bilinear e.open_target sub G norm a c)
      (ForcingJet.bilinear e.open_target sub G norm c a))
    intro y hy
    rw [chartTensorField_metricCrossTerm_eqOn e he _ _ smooth P.smooth hy]
    ext u v <;> rfl
  have eq : inducedMetric (I:=IM) (registeredWithMean W P).weight.field =
      inducedMetric (I:=IM) W.weight.field + metricCrossTerm (I:=IM) W.weight.field P.field +
        inducedMetric (I:=IM) P.field := funext (registered_with_mean_metric W P zero)
  rw [eq,chartTensorField_add,chartTensorField_add,
    show (2:ℝ)^m*(2*A*C+C^2) = (2^m*A*C+2^m*C*A)+2^m*C^2 by ring]
  apply ForcingJet.congr e.open_target sub (ForcingJet.add e.open_target sub cross
    (registered_mean_metric_jet P e he z hz m δ C paid))
  intro y _
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

#print axioms registered_with_mean_metric_jet

end RegisteredMeanGram

/-- The original spacing pays the Jacobian and the original target jets
pay the positive part of the strength. This leaves at most one 4096th
of the block exponent, independently of the number of feedback stages. -/
theorem ReachedGaussianPartition.registered_node_spacing
    (i : ↥E₀.labels) (order p J : ℕ) (scalar : ℝ) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w : Pos) (small : (d:ℝ) ≤ w) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (fees : ℕ → ℝ × ℝ)
    (source : ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun y => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a y)
      (fees j).2) (A : ℝ) :
    let jac := ((step:ℝ)/(d:ℝ))^n
    let density := ((R i.val).packet.density a:ℝ)
    let strength := density * max 0 (E₀.actualStrength R order p scalar i a d z)
    let K := density * physicalDensityPolynomialFee p 0 fees * A^2
    jac*strength*A^2/(site.amplitude^par.β)^2 ≤ K*site.amplitude^(-(blockExponent stage/4096)) ∧
      K*site.amplitude^(-(blockExponent stage/4096)) ≤
        K*site.amplitude^(-((1021/1024:ℝ)*blockExponent stage)) := by
  intro jac density strength K
  have dp : 0 ≤ density := ((R i.val).packet.density a).property
  have bound := registered_placed_strength R E₀ i order p J scalar a d w small z hz fees source
  have sn : 0 ≤ strength := mul_nonneg dp (le_max_left _ _)
  have kn : 0 ≤ K := mul_nonneg (mul_nonneg dp ((le_max_left _ _).trans bound)) (sq_nonneg _)
  have jp : jac ≤ 1 := by
    dsimp only [jac]
    rw [spacing,mul_comm (d:ℝ),mul_div_cancel_right₀ _ d.property.ne']
    exact pow_le_one₀ (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
  have reduced : jac*strength*A^2 ≤ K := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_of_le_one_left sn jp).trans (mul_le_mul_of_nonneg_left bound dp)
  constructor
  · rw [div_eq_mul_inv,pow_two (site.amplitude^par.β),← Real.rpow_add site.positive,← Real.rpow_neg site.positive.le]
    exact mul_le_mul reduced
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [par.fine_width]))
      (Real.rpow_nonneg site.positive.le _) kn
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [blockExponent_pos stage])) kn

#print axioms ReachedGaussianPartition.registered_node_spacing

/-- Keeping the exact lattice Jacobian cancels the inverse square in the
actual node bill and leaves the remaining powers available for counting. -/
theorem ReachedGaussianPartition.registered_actual_grid_spacing
    (i : ↥E₀.labels) (order p J : ℕ) (scalar : ℝ) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w : Pos) (small : (d:ℝ) ≤ w) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (fees : ℕ → ℝ × ℝ)
    (source : ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun y => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a y)
      (fees j).2)
    (dim : 2 ≤ n) (k : ℕ) (A value P : ℝ) :
    let τ := site.amplitude^par.β
    let jac := ((step:ℝ)/(d:ℝ))^n
    let density := ((R i.val).packet.density a:ℝ)
    let strength := density * max 0 (E₀.actualStrength R order p scalar i a d z)
    jac * strength * registeredGaugeNodePrice k τ A value P ≤
      τ^(n-2) * (density * physicalDensityPolynomialFee p 0 fees) *
        registeredGaugeNodePrice k 1 A value P := by
  intro τ jac density strength
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have eq : jac = τ^(n-2)*τ^2 := by
    dsimp only [jac]
    rw [spacing,mul_comm (d:ℝ),mul_div_cancel_right₀ _ d.property.ne',← pow_add,Nat.sub_add_cancel dim]
  have bound := registered_placed_strength R E₀ i order p J scalar a d w small z hz fees source
  have dp : 0 ≤ density := ((R i.val).packet.density a).property
  calc
    _ = τ^(n-2) * strength * registeredGaugeNodePrice k 1 A value P := by
      rw [eq]
      unfold registeredGaugeNodePrice
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound dp) (pow_nonneg tp.le _))
      (registeredGaugeNodePrice_nonneg _ _ _ _ _)

#print axioms ReachedGaussianPartition.registered_actual_grid_spacing

/-- The same selected partition is used for every order and for both
wavelengths. The lattice and the corrected table are chosen before any
of their derivative indices. -/
def ReachedGaussianPartition.RegisteredAdmittedGrids
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (scalar rate value α K : ℝ) (positive : 0 < rate) : Prop :=
  ∀ (x : ℝ) (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β),
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let step : Pos := ⟨(d:ℝ)*τ,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let F := fun k => registeredGaugeNodePrice k τ
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
    (∀ k, 0 ≤ F k) ∧ ∀ (order p : ℕ)
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀),
      ∃ (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
        E₀.RegisteredActualGrid R order p scalar step atoms par band prim F

end GaugeNodeBudget
end GaugeFeedbackRows
end GaugeCubatureResolve
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
