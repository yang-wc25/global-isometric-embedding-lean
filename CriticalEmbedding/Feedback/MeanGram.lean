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

section RegisteredPhysicalSlotGram

/-- A full table of actual velocities. The sum is taken before measuring
any derivative of a change of tables. No angle or frequency is frozen. -/
def registeredRealFieldGram {d : ℕ} (F H : Fin d → M → Y)
    (e : OpenPartialHomeomorph M X) : X → ChartForm X :=
  fun z => ∑ i, chartTensorField e (physicalHermitianMeanTensor (F i) (H i)).val z

private theorem registered_slot_real_pair (W : QuarticWeight n M) (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u v : X) (i : Fin W.count) :
    let a := realVelocityCoefficients T e z u (some i)
    let b := realVelocityCoefficients T e z v (some i)
    (inner ℝ a.1 b.1 + inner ℝ a.2 b.2)/2 =
      chartTensorField e (physicalHermitianMeanTensor (W.realField i) (W.imagField i)).val z u v := by
  intro a b
  let L := weightFourierVelocity W T.phase e (some i) z u
  let R := weightFourierVelocity W T.phase e (some i) z v
  calc
    _ = fourierHermitianPair L R := by
      simp only [PiLp.inner_apply,Real.inner_apply,← Finset.sum_add_distrib,Finset.sum_div,
        fourierHermitianPair]
      apply Finset.sum_congr rfl
      intro t _
      have a₁ : a.1 t = (L t).re := rfl
      have a₂ : a.2 t = -(L t).im := rfl
      have b₁ : b.1 t = (R t).re := rfl
      have b₂ : b.2 t = -(R t).im := rfl
      simp only [a₁,a₂,b₁,b₂,Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring
    _ = _ := hermitianPair_demodulated (T.phase i z) (T.unit i z)
      (weightChartVelocity e (W.realField i) z u) (weightChartVelocity e (W.imagField i) z u)
      (weightChartVelocity e (W.realField i) z v) (weightChartVelocity e (W.imagField i) z v)

set_option maxHeartbeats 13000000 in
/-- The angular rule may repeat physical points. The registered letters,
which are indexed by occurrence, still contribute exactly once each.
The zero slot is retained for weights with an arbitrary common mean. -/
theorem registered_observed_real_fields (W : Weight) (named : W.label = sampledPrimaryLabel)
    (φ : Key → X → ℝ) (wave : Key → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    W.observedGram W φ wave e z u v =
      chartTensorField e (inducedMetric (I:=IM) W.weight.mean) z u v +
        registeredRealFieldGram W.weight.realField W.weight.imagField e z u v := by
  have oriented (i : Fin W.weight.count) : primaryIntegerCharacter (W.label i) = 1 := by
    rw [named]
    exact primaryIntegerCharacter_single (Sum.inl i.val : Key) 1
  have nz (i : Fin W.weight.count) : W.label i ≠ 0 := by
    intro eq
    have h := oriented i
    rw [eq,map_zero] at h
    exact zero_ne_one h
  have separated (i j : Fin W.weight.count) : W.label i + W.label j ≠ 0 := by
    intro eq
    have h := congrArg (primaryIntegerCharacter (κ:=Key)) eq
    rw [map_add,oriented,oriented,map_zero] at h
    norm_num at h
  have distinct (i j : Fin W.weight.count) (ne : j ≠ i) : W.label i ≠ W.label j := by
    intro eq
    have h := DFunLike.congr_fun eq (Sum.inl i.val)
    have different : j.val ≠ i.val := fun bad => ne (Fin.ext bad)
    simp [named,sampledPrimaryLabel,Finsupp.single_apply,different,Ne.symm different] at h
  have read := registered_gram_neutral_pair W nz φ wave e z u v
  dsimp only at read
  rw [read]
  simp only [registeredRealFieldGram,ContinuousLinearMap.sum_apply]
  apply congrArg (fun b : ℝ => chartTensorField e (inducedMetric (I:=IM) W.weight.mean) z u v + b)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,if_neg (separated i i),add_zero]
    exact registered_slot_real_pair W.weight (WeightCarrierTable.integer W.weight W.label φ wave)
      e z u v i
  · intro j _ ne
    simp only [if_neg (distinct i j ne),if_neg (separated i j),zero_add]
  · exact fun absent => (absent (Finset.mem_univ i)).elim

#print axioms registered_observed_real_fields

end RegisteredPhysicalSlotGram

end RegisteredMeanGram

set_option maxHeartbeats 9000000 in
/-- Both coordinate maps come from the installed physical fields.
The lowered covector and the first variation use that same pair. -/
theorem registered_observed_kernel_data (site : Site) (W : Weight)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M) :
    let F := site.reference ∘ (e.symm : X → M)
    let V := W.weight.field ∘ (e.symm : X → M)
    ContDiffOn ℝ ∞ F e.target ∧ ContDiffOn ℝ ∞ V e.target ∧
    ContDiffOn ℝ ∞ (primaryLowered F V) e.target ∧
    ∀ y ∈ e.target, ∀ u v : X,
      chartTensorField e (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v =
        site.σ⁻¹ * incrementsCoordinateMetricVariation F V y u v := by
  intro F V
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ W.weight.field :=
    W.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField)
      (fun j _ => W.weight.realSmooth j))
  have sf : ContDiffOn ℝ ∞ F e.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have sv : ContDiffOn ℝ ∞ V e.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  let adj : (X →L[ℝ] CriticalEmbedding.E (criticalDim n)) ≃ₗᵢ[ℝ]
      (CriticalEmbedding.E (criticalDim n) →L[ℝ] X) := ContinuousLinearMap.adjoint
  have low : ContDiffOn ℝ ∞ (primaryLowered F V) e.target :=
    (adj.contDiff.comp_contDiffOn (sf.fderiv_of_isOpen e.open_target (m:=∞) (by simp))).clm_apply sv
  refine ⟨sf,sv,low,?_⟩
  intro y hy u v
  have nh := e.open_target.mem_nhds hy
  have variation := (increments_inducedMetric_hasDerivAt F V y u v
    ((sf.contDiffAt nh).differentiableAt (by simp))
    ((sv.contDiffAt nh).differentiableAt (by simp))).deriv
  change incrementsCoordinateMetricVariation F V y u v = _ at variation
  rw [variation]
  exact congrArg (fun a : ℝ => site.σ⁻¹ * a)
    (metricCrossTerm_chart_eqOn e he site.reference W.weight.field site.smooth smooth u v hy)

#print axioms registered_observed_kernel_data

set_option maxHeartbeats 8000000 in
/-- Lower the actual field with the actual reference on this chart.
No vanishing mean, choice of phase or normal frame is needed. -/
theorem registered_physical_stress (site : Site) (W : Weight)
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    let F := site.reference ∘ (ob.symm : X → M)
    let fld := W.weight.field ∘ (ob.symm : X → M)
    let C := site.σ⁻¹ • primaryLowered F fld
    ∀ y ∈ ob.target, Injective (fderiv ℝ F y) → ∀ u v : X,
      chartTensorField ob (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v =
        2*homogeneousStress j F C y (j.symm (symmetricSquareProduct X u v)) -
        2*site.σ⁻¹*inner ℝ (primaryNormalHessian F y u v) (primaryNormal F fld y) := by
  intro F fld C y hy imm u v
  obtain ⟨sg,sw,low,read⟩ := registered_observed_kernel_data site W ob hob
  have mem := ob.open_target.mem_nhds hy
  have regular : ContDiffAt ℝ ∞ F y := sg.contDiffAt mem
  have dl : DifferentiableAt ℝ (primaryLowered F fld) y :=
    (low.contDiffAt mem).differentiableAt (by simp)
  have dc : fderiv ℝ C y = site.σ⁻¹ • fderiv ℝ (primaryLowered F fld) y :=
    (dl.hasFDerivAt.const_smul _).fderiv
  have score : 2*homogeneousStress j F C y (j.symm (symmetricSquareProduct X u v)) =
      inner ℝ (fderiv ℝ C y u) v + inner ℝ (fderiv ℝ C y v) u -
      2*inner ℝ (primaryChristoffel F y u v) (C y) :=
    homogeneousStress_product j F C regular u v
  have measured : chartTensorField ob (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v =
      site.σ⁻¹ * incrementsCoordinateMetricVariation F fld y u v := read y hy u v
  rw [measured,primary_metric_lc_normal F fld y u v (regular.of_le (by simp)) imm
    ((sw.contDiffAt mem).differentiableAt (by simp)),primaryLCPair_eq_covariant F fld u v y dl,
    score,dc,show C y = site.σ⁻¹ • primaryLowered F fld y from rfl]
  simp only [primaryIIPair,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

#print axioms registered_physical_stress

set_option maxHeartbeats 12500000 in
/-- With the actual number of normal slots every smooth position has a
unique normal coordinate. Its own first variation supplies the forcing,
so this representation does not require the field to be normal. -/
theorem registered_physical_full_slot (site : Site) (W : Weight)
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (N : NormalMeanChart S h site.reference ob site.σ) (size : h = criticalDim n - n) :
    let F := site.reference ∘ (ob.symm : X → M)
    let fld := W.weight.field ∘ (ob.symm : X → M)
    let C := site.σ⁻¹ • primaryLowered F fld
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let T := integerFeedbackStressRead N.stress ∘ chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference W.weight.field)
    ∀ y ∈ N.domain, Injective (fderiv ℝ F y) →
      fld y = registeredSlotVector N.stress (N.metric y) site.σ F N.frame str C T y ∧
      ∀ q ∈ (N.row y).ker, T y q = 2*homogeneousStress N.stress F C y q := by
  intro F fld C str T y hy imm
  let A := fderiv ℝ F y
  let U := (LinearMap.range A.toLinearMap)ᗮ
  have ranks : Module.finrank ℝ U = Module.finrank ℝ (CriticalEmbedding.E h) := by
    have add := A.range.finrank_add_finrank_orthogonal
    change Module.finrank ℝ (LinearMap.range A.toLinearMap) + Module.finrank ℝ U =
      Module.finrank ℝ Y at add
    rw [LinearMap.finrank_range_of_inj (f:=A.toLinearMap) imm] at add
    simp only [finrank_euclideanSpace_fin] at add ⊢
    omega
  have image : (N.frame y).range = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩
      exact N.normal y hy w
    · exact (ranks.trans (LinearMap.finrank_range_of_inj (f:=(N.frame y).toLinearMap)
        (physical_mean_frame_injective (N:=N) (hy:=hy))).symm).le
  have mem : primaryNormal F fld y ∈ (N.frame y).range := by
    rw [image]
    exact primaryNormal_orthogonal F fld y imm
  obtain ⟨w,repr⟩ := mem
  change N.frame y w = primaryNormal F fld y at repr
  let D₀ := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) w
  let H₀ := homogeneousStress N.stress F C y
  let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference W.weight.field) y
  have slot (u v : X) :
      let t := N.stress.symm (symmetricSquareProduct X u v)
      strain u v = 2*H₀ t - 2*D₀ (N.row y t) := by
    intro t
    have pair : D₀ (N.row y t) =
        site.σ⁻¹ * inner ℝ (primaryNormalHessian F y u v) (primaryNormal F fld y) := by
      have row : N.row y t = site.σ⁻¹ • (N.frame y).adjoint (primaryNormalHessian F y u v) :=
        N.shape y hy u v
      change inner ℝ w (N.row y t) = _
      rw [row,real_inner_smul_right,(N.frame y).adjoint_inner_right,repr,real_inner_comm
        (primaryNormal F fld y) (primaryNormalHessian F y u v)]
    rw [pair,← mul_assoc 2 site.σ⁻¹ (inner ℝ (primaryNormalHessian F y u v) (primaryNormal F fld y))]
    exact registered_physical_stress site W ob hob N.stress y (N.inside hy) imm u v
  have factor : H₀ - (1/2:ℝ) • T y = D₀.comp (N.row y) := by
    apply mean_stress_read_ext N.stress
    intro u v
    let t := N.stress.symm (symmetricSquareProduct X u v)
    change H₀ t - (1/2:ℝ) * integerFeedbackStressRead N.stress strain
      (N.stress.symm (symmetricSquareProduct X u v)) = D₀ (N.row y t)
    rw [integerFeedbackStressRead_product,slot u v,slot v u]
    dsimp only [t]
    rw [symmetricSquareProduct_comm X v u]
    ring
  have coeff : metricRowCoefficient (N.metric y) (N.row y) (H₀ - (1/2:ℝ) • T y) = D₀ := by
    rw [factor]
    apply ContinuousLinearMap.ext
    intro b
    exact congrArg D₀ (metricRowRightInverse_rightInverse (N.metric y) (N.positive y hy)
      (N.row y) (N.onto y hy) b)
  constructor
  · have regular : ContDiffAt ℝ ∞ F y :=
      (registered_observed_kernel_data site W ob hob).1.contDiffAt (ob.open_target.mem_nhds (N.inside hy))
    have row : physicalMaterialShapeRow N.stress site.σ F N.frame str y = N.row y :=
      (normalChart_physical_shape N y hy regular).symm
    have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    have scaled : site.σ • C y = primaryLowered F fld y :=
      smul_inv_smul₀ nz (primaryLowered F fld y)
    change fld y = freeGramRightInverse A (site.σ • C y) +
      N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        (metricRowCoefficient (N.metric y) (physicalMaterialShapeRow N.stress site.σ F N.frame str y)
          (H₀ - (1/2:ℝ) • T y)))
    rw [row,coeff,show (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm D₀ = w from
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm_apply_apply w,repr,scaled]
    dsimp only [primaryNormal,A]
    abel
  · intro q hq
    have eq := DFunLike.congr_fun factor q
    change H₀ q - (1/2:ℝ)*T y q = D₀ (N.row y q) at eq
    rw [show N.row y q = 0 from hq,map_zero] at eq
    change T y q = 2*H₀ q
    linear_combination -2*eq

#print axioms registered_physical_full_slot

/-- Test the lowered field of this weight on the owner's original
material kernel, transporting both slots of the observer. -/
def ReachedGaussianPartition.registeredPrimaryKernelTest
    (W : Weight) (i : ↥E₀.labels) (a : L) (z u v : X) : ℝ :=
  let e := site.chart (owner i.val)
  let back := (e : M → X) ∘ ((site.chart a).symm : X → M)
  let p := back z
  let J := fderiv ℝ back z
  let q := tensor.symm (symmetricSquareProduct X (J u) (J v))
  let k := metricKernelProjection metric ((R i.val).normal.row p) q
  let F := site.reference ∘ (e.symm : X → M)
  let fld := W.weight.field ∘ (e.symm : X → M)
  let C := site.σ⁻¹ • primaryLowered F fld
  homogeneousStress tensor F C p k

set_option maxHeartbeats 12000000 in
/-- Every live owner uses its original kernel. Passing to the divided
equation alters neither the shape row nor the stress metric. -/
theorem ReachedGaussianPartition.registered_primary_kernel_homogeneous_at
    (W : Weight) (size : h = criticalDim n - n)
    (imm : ∀ x : M, ∀ p ∈ (R x).normal.domain,
      Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner x)).symm : X → M)) p))
    (i : ↥E₀.labels) (a : L) (z : X)
    (live : (site.chart a).symm z ∈ tsupport (E₀.part i : M → ℝ)) (u v : X) :
    let e := site.chart (owner i.val)
    let back := (e : M → X) ∘ ((site.chart a).symm : X → M)
    let p := back z
    let J := fderiv ℝ back z
    let q := tensor.symm (symmetricSquareProduct X (J u) (J v))
    let k := metricKernelProjection metric ((R i.val).normal.row p) q
    k ∈ ((R i.val).normal.row p).ker ∧
      normalKernelRead (registeredOwnerChart R E₀ i) (registeredPrimaryOpposite site W)
        (site.chart a) z u v = (-2:ℝ) * E₀.registeredPrimaryKernelTest R W i a z u v := by
  intro e back p J q k
  let N := (R i.val).normal
  let D₀ := registeredOwnerChart R E₀ i
  let F := site.reference ∘ (e.symm : X → M)
  let fld := W.weight.field ∘ (e.symm : X → M)
  let C := site.σ⁻¹ • primaryLowered F fld
  let T := registeredPrimaryOpposite site W
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have room : p ∈ (R i.val).active :=
    ((E₀.buffer i.val).2
      (Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
        (Metric.ball_subset_closedBall (E₀.subordinate i live).2))).1
  have dom : p ∈ N.domain := (R i.val).packet.inDomain ((R i.val).subset room)
  have stress : D₀.stress = tensor := (R i.val).tensor_eq
  have met : D₀.metric p = metric := congrFun (R i.val).metric_eq p
  have proj : D₀.kernelPart p (D₀.stress.symm (symmetricSquareProduct X (J u) (J v))) = k := by
    unfold NormalMeanChart.kernelPart
    rw [stress,met] <;> rfl
  have hk : k ∈ (N.row p).ker := by
    rw [← proj]
    exact D₀.kernelPart_mem (show p ∈ D₀.domain from room) _
  refine ⟨hk,?_⟩
  have read : integerFeedbackStressRead tensor
      (chartTensorField e (linearStrain (I:=IM) site.σ site.reference W.weight.field) p) k =
      2*homogeneousStress tensor F C p k := by
    rw [← show N.stress = tensor from (R i.val).tensor_eq]
    exact (registered_physical_full_slot site W e he N size p dom (imm i.val p dom)).2 k hk
  have opposite : chartTensorField e T.val =
      -chartTensorField e (linearStrain (I:=IM) site.σ site.reference W.weight.field) := by
    change chartTensorField e ((-site.σ⁻¹) • metricCrossTerm (I:=IM) site.reference W.weight.field) =
      -chartTensorField e (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference W.weight.field)
    rw [chartTensorField_smul,chartTensorField_smul,neg_smul]
  change D₀.readGlobalMeanTensor T p
      (D₀.kernelPart p (D₀.stress.symm (symmetricSquareProduct X (J u) (J v)))) =
    (-2:ℝ)*homogeneousStress tensor F C p k
  rw [proj,D₀.readGlobalMeanTensor_eq_fixedStressRead T,Function.comp_apply,stress]
  change integerFeedbackStressRead tensor (chartTensorField e T.val p) k = _
  rw [opposite,Pi.neg_apply,map_neg,ContinuousLinearMap.neg_apply,read,neg_mul]

#print axioms ReachedGaussianPartition.registered_primary_kernel_homogeneous_at

set_option maxHeartbeats 9000000 in
/-- The weighted residual of the opposite strain is exactly the
weighted homogeneous stress on the original moving kernels. Outside
each support its partition coefficient is zero. -/
theorem ReachedGaussianPartition.registered_primary_kernel_homogeneous
    (W : Weight) (size : h = criticalDim n - n)
    (imm : ∀ x : M, ∀ p ∈ (R x).normal.domain,
      Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner x)).symm : X → M)) p))
    (a : L) (z u v : X) :
    (∑ i : ↥E₀.labels, E₀.part i ((site.chart a).symm z) *
      normalKernelRead (registeredOwnerChart R E₀ i) (registeredPrimaryOpposite site W)
        (site.chart a) z u v) =
      (-2:ℝ) * ∑ i : ↥E₀.labels, E₀.part i ((site.chart a).symm z) *
        E₀.registeredPrimaryKernelTest R W i a z u v := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : (site.chart a).symm z ∈ tsupport (E₀.part i : M → ℝ)
  · rw [(E₀.registered_primary_kernel_homogeneous_at R W size imm i a z hit u v).2]
    exact mul_left_comm _ _ _
  · simp only [image_eq_zero_of_notMem_tsupport hit,zero_mul,mul_zero]

#print axioms ReachedGaussianPartition.registered_primary_kernel_homogeneous

/-- The installed mean takes the negative of the preceding residual.
This equality of functions also rewrites all iterated derivatives. -/
theorem ReachedGaussianPartition.registeredPrimaryKernel_eq_homogeneous
    (W : Weight) (size : h = criticalDim n - n)
    (imm : ∀ x : M, ∀ p ∈ (R x).normal.domain,
      Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner x)).symm : X → M)) p))
    (a : L) (u v : X) :
    E₀.registeredPrimaryKernel R W a u v =
      fun z => (2:ℝ) * ∑ i : ↥E₀.labels, E₀.part i ((site.chart a).symm z) *
        E₀.registeredPrimaryKernelTest R W i a z u v := by
  funext z
  unfold ReachedGaussianPartition.registeredPrimaryKernel
  rw [E₀.registered_primary_kernel_homogeneous R W size imm a z u v,neg_mul,neg_neg]

#print axioms ReachedGaussianPartition.registeredPrimaryKernel_eq_homogeneous

section RegisteredKernelGeometry
open Module GlobalEmbedding.Paper.SymmetricSquareNorms

set_option maxHeartbeats 5000000 in
/-- On the true kernel, a nonzero stress has a strictly negative
unprojected column, even for a non-isometric choice of coordinates. -/
private theorem registered_kernel_negative_column
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {N : NormalMeanChart S h F e σ} {z : X} {hz : z ∈ N.domain}
    {Ω : Type*} [MeasurableSpace Ω] (P : PhysicalMeanMenu N z hz Ω)
    (signed : P.Signed) (q : S) (hq : q ∈ (N.row z).ker) (nz : q ≠ 0) :
    ∃ j, P.column j q < 0 := by
  let v : (N.row z).ker := ⟨q,hq⟩
  have hv : v ≠ 0 := fun eq => nz (congrArg Subtype.val eq)
  obtain ⟨j,hj⟩ := P.signed_iff_kernel_column.mp signed (-v) (neg_ne_zero.mpr hv)
  change 0 < P.column j (-q) at hj
  rw [map_neg,neg_pos] at hj
  exact ⟨j,hj⟩

set_option maxHeartbeats 6500000 in
/-- A genuine signed Gaussian menu excludes every nonzero positive
rank-one square from its row kernel. The mass has the required sign
because the original mark uses the Gaussian volume integral. -/
theorem registered_room_square_detected (x : M) (z : X) (hz : z ∈ (R x).active)
    (u : X) (hu : u ≠ 0) :
    let N := (R x).normal
    N.row z (N.stress.symm (symmetricSquareProduct X u u)) ≠ 0 := by
  intro N zero
  let q := N.stress.symm (symmetricSquareProduct X u u)
  let P := (R x).packet
  have hw : z ∈ P.window := (R x).subset hz
  have nz : q ≠ 0 := by
    let ξ := InnerProductSpace.toDual ℝ X u
    have test : mixedStressCovector N.stress ξ ξ q = ξ u * ξ u := by
      dsimp only [q]
      rw [mixedStressCovector_apply,N.stress.apply_symm_apply,contractionKernelCovectorEval_apply,
        contractionKernelQuotientMap_product]
      change ξ ((1/2:ℝ) • (ξ u • u + ξ u • u)) = _
      simp only [map_smul,map_add,smul_eq_mul]
      ring
    have nonzero : ξ u ≠ 0 := fun bad => hu ((inner_self_eq_zero (𝕜:=ℝ)).mp bad)
    intro bad
    rw [bad,map_zero] at test
    exact mul_ne_zero nonzero nonzero test.symm
  obtain ⟨j,neg⟩ := registered_kernel_negative_column (P.menu z hw) ((R x).signed z hz) q zero nz
  rw [P.menu_column z hw j] at neg
  have nn : 0 ≤ N.primaryColumn z (P.sheetLaw j) (P.mark j z) q := by
    dsimp only [q]
    rw [N.primaryColumn_slot z (P.sheetLaw j) (P.mark j z) (P.integrable z hw j) u u]
    refine integral_nonneg (fun t => ?_)
    have mass : 0 ≤ (P.mark j z t).mass := by
      let field := P.original j
      let pt := (z,field.offset z + P.samplingRadius • t.val)
      have mark : P.mark j z t = N.complexColumnMark z (field.frequency pt)
          (field.angular.right pt 0) (field.angular.right pt 1) (field.angular.gaussianMass pt) :=
        field.realizes z hw t
      rw [mark]
      change 0 ≤ field.angular.gaussianMass pt
      unfold NativeAngularField.gaussianMass nativeGaussianMass
      exact integral_nonneg (fun _ => (Real.exp_pos _).le)
    exact mul_nonneg (mul_nonneg (mul_nonneg mass (by norm_num)) (sq_nonneg _)) (mul_self_nonneg _)
  exact nn.not_gt neg

#print axioms registered_room_square_detected

set_option maxHeartbeats 8500000 in
/-- Differentiating the true normal pairing shows that any null
direction of the first derivative would give a forbidden square. -/
theorem registered_room_active_immersion (x : M) (z : X) (hz : z ∈ (R x).active) :
    Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner x)).symm : X → M)) z) := by
  let e := site.chart (owner x)
  let N := (R x).normal
  let F := site.reference ∘ (e.symm : X → M)
  have dom : z ∈ N.domain := (R x).packet.inDomain ((R x).subset hz)
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner x)) (site.center (owner x)) site.scale
  have sf : ContDiffOn ℝ ∞ F e.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have regular : ContDiffAt ℝ 2 F z :=
    (sf.contDiffAt (e.open_target.mem_nhds (N.inside dom))).of_le (by simp)
  change Injective (fderiv ℝ F z)
  apply (injective_iff_map_eq_zero _).mpr
  intro u null
  by_contra nonzero
  refine registered_room_square_detected R x z hz u nonzero ?_
  change N.row z (N.stress.symm (symmetricSquareProduct X u u)) = 0
  have row : N.row z (N.stress.symm (symmetricSquareProduct X u u)) =
      site.σ⁻¹ • (N.frame z).adjoint (primaryNormalHessian F z u u) := N.shape z dom u u
  rw [row]
  apply ext_inner_left ℝ
  intro b
  let Z := fun p => N.frame p b
  have diff : DifferentiableAt ℝ Z z :=
    ((N.frameSmooth.clm_apply (contDiffOn_const (c:=b))).contDiffAt
      (N.openDomain.mem_nhds dom)).differentiableAt (by simp)
  have normal : ∀ᶠ p in 𝓝 z, Z p ∈ (LinearMap.range (fderiv ℝ F p).toLinearMap)ᗮ := by
    filter_upwards [N.openDomain.mem_nhds dom] with p hp
    exact N.normal p hp b
  have mixed := Installation.NormalStrain.mixed_terms_hessian F Z z u u regular diff normal
  rw [null,inner_zero_left,inner_zero_right,zero_add] at mixed
  have orth : inner ℝ (fderiv ℝ (fderiv ℝ F) z u u) (Z z) = 0 := by linarith only [mixed]
  have projected : inner ℝ (primaryNormalHessian F z u u) (Z z) = 0 := by
    have same := Submodule.starProjection_inner_eq_zero (fderiv ℝ (fderiv ℝ F) z u u) (Z z)
      normal.self_of_nhds
    rw [inner_sub_left,sub_eq_zero] at same
    exact same.symm.trans orth
  rw [real_inner_smul_right,(N.frame z).adjoint_inner_right,
    real_inner_comm (N.frame z b) (primaryNormalHessian F z u u),inner_zero_right]
  change site.σ⁻¹ * inner ℝ (primaryNormalHessian F z u u) (Z z) = 0
  rw [projected,mul_zero]

#print axioms registered_room_active_immersion

include R in
set_option maxHeartbeats 6500000 in
/-- Each point is the material center of its own room. The signed
neighborhood at that center suffices for global immersion. -/
theorem registered_rooms_reference_immersion (x : M) :
    Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x) := by
  let e := site.chart (owner x)
  let y := (R x).center
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner x)) (site.center (owner x)) site.scale
  have inside : y ∈ e.target := (R x).normal.inside (R x).inside
  have active : y ∈ (R x).active := Metric.mem_ball_self (R x).positive
  have back : e.symm y = x := (R x).material
  have inj := registered_room_active_immersion R x y active
  have localInj : Injective (mfderiv IM 𝓘(ℝ,Y) site.reference (e.symm y)) := by
    have onto := inverseChartTangent_surjective e he inside
    intro v w eq
    obtain ⟨p,rfl⟩ := onto v
    obtain ⟨q,rfl⟩ := onto w
    have same : fderiv ℝ (site.reference ∘ (e.symm : X → M)) y p =
        fderiv ℝ (site.reference ∘ (e.symm : X → M)) y q := by
      rw [fderiv_chart_repr_apply site.reference e he inside ((site.smooth _).mdifferentiableAt (by simp)) p,
        fderiv_chart_repr_apply site.reference e he inside ((site.smooth _).mdifferentiableAt (by simp)) q]
      exact congrArg (tangentSpaceCastModel 𝓘(ℝ,Y) (site.reference (e.symm y))) eq
    exact congrArg (inverseChartTangent e y) (inj same)
  rwa [back] at localInj

#print axioms registered_rooms_reference_immersion

include R in
set_option maxHeartbeats 6500000 in
/-- The immersion thus obtained works on every maximal chart and on
its entire target, including points outside the signed ball. -/
theorem registered_rooms_chart_immersion (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target) :
    Injective (fderiv ℝ (site.reference ∘ (e.symm : X → M)) z) := by
  have inv : Injective (inverseChartTangent e z) :=
    ((maximalChart_mdifferentiable he).symm.mfderiv_injective hz).comp
      (tangentSpaceCastModel IM z).symm.injective
  intro u v eq
  rw [fderiv_chart_repr_apply site.reference e he hz ((site.smooth _).mdifferentiableAt (by simp)) u,
    fderiv_chart_repr_apply site.reference e he hz ((site.smooth _).mdifferentiableAt (by simp)) v] at eq
  exact inv (registered_rooms_reference_immersion R (e.symm z)
    ((tangentSpaceCastModel 𝓘(ℝ,Y) (site.reference (e.symm z))).injective eq))

#print axioms registered_rooms_chart_immersion

theorem registered_rooms_immersion (x : M) (z : X) (hz : z ∈ (R x).normal.domain) :
    Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner x)).symm : X → M)) z) :=
  registered_rooms_chart_immersion R (site.chart (owner x))
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner x)) (site.center (owner x)) site.scale)
    z ((R x).normal.inside hz)

#print axioms registered_rooms_immersion

include R in
set_option maxHeartbeats 5000000 in
/-- The packet gives exactly n kernel coordinates. Rank-nullity for
its onto row determines the number of normal slots. -/
theorem registered_room_codimension (x : M) : h = criticalDim n - n := by
  let N := (R x).normal
  let y := (R x).center
  have rank := (N.row y).toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ (N.row y).range + Module.finrank ℝ (N.row y).ker =
    Module.finrank ℝ S at rank
  have dim : Module.finrank ℝ (N.row y).ker = n := by
    simpa only [finrank_euclideanSpace_fin] using (R x).packet.coordinates.toLinearEquiv.finrank_eq
  have total : Module.finrank ℝ S = criticalDim n := by
    refine N.stress.finrank_eq.trans ?_
    simpa only [finrank_euclideanSpace_fin,criticalDim] using GlobalEmbedding.Paper.symmetricSquare_finrank X
  rw [show (N.row y).range = ⊤ from LinearMap.range_eq_top.mpr (N.onto y (R x).inside),
    finrank_top,finrank_euclideanSpace_fin,dim,total] at rank
  omega

#print axioms registered_room_codimension

/-- Both geometric facts in the homogeneous formula are supplied by
the actual rooms. The inverse chart yields a material point even when
no global nonemptiness assumption was made. -/
theorem ReachedGaussianPartition.registeredPrimaryKernel_eq_room_stress
    (W : Weight) (a : L) (u v : X) :
    E₀.registeredPrimaryKernel R W a u v =
      fun z => (2:ℝ) * ∑ i : ↥E₀.labels, E₀.part i ((site.chart a).symm z) *
        E₀.registeredPrimaryKernelTest R W i a z u v :=
  E₀.registeredPrimaryKernel_eq_homogeneous R W
    (registered_room_codimension R ((site.chart a).symm 0)) (registered_rooms_immersion R) a u v

#print axioms ReachedGaussianPartition.registeredPrimaryKernel_eq_room_stress

set_option maxHeartbeats 5000000 in
/-- In order zero no overlap price is needed. A single owner with
strictly positive mask dominates the absolute weighted residual. -/
theorem ReachedGaussianPartition.registered_primary_kernel_live_bound
    (W : Weight) (a : L) (z u v : X) :
    ∃ i : ↥E₀.labels, 0 < E₀.part i ((site.chart a).symm z) ∧
      |E₀.registeredPrimaryKernel R W a u v z| ≤
        2 * |E₀.registeredPrimaryKernelTest R W i a z u v| := by
  classical
  let x := (site.chart a).symm z
  let V := fun i : ↥E₀.labels => E₀.registeredPrimaryKernelTest R W i a z u v
  let live := Finset.univ.filter (fun i : ↥E₀.labels => E₀.part i x ≠ 0)
  have some : live.Nonempty := by
    by_contra none
    have zero (i : ↥E₀.labels) : E₀.part i x = 0 := by
      by_contra hi
      exact none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have total := E₀.sum x
    simp [zero] at total
  obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image live (fun j => |V j|) some
  have pos : 0 < E₀.part i x :=
    lt_of_le_of_ne (E₀.part.nonneg i x) (Finset.mem_filter.mp hi).2.symm
  refine ⟨i,pos,?_⟩
  rw [E₀.registeredPrimaryKernel_eq_room_stress R W a u v]
  change |(2:ℝ) * ∑ j, E₀.part j x * V j| ≤ 2 * |V i|
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ ∑ j, |E₀.part j x * V j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, E₀.part j x * |V i| := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases zero : E₀.part j x = 0
      · simp [zero]
      have nn := E₀.part.nonneg j x
      rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (maximal j (Finset.mem_filter.mpr ⟨hj,zero⟩)) nn
    _ = |V i| := by rw [←Finset.sum_mul,E₀.sum,one_mul]

#print axioms ReachedGaussianPartition.registered_primary_kernel_live_bound

end RegisteredKernelGeometry

set_option maxHeartbeats 12000000 in
/-- The selected field pays its full stress covector. In dimension zero
the stress reader itself vanishes, even for a signed comparison budget. -/
theorem registered_selected_stress_jet (site : Site) (W : Weight)
    {m : ℕ} {K fee : ℝ}
    (selected : ∃ B : PrimaryFeedbackComponents site m K fee, B.selected = W)
    (a : L) (z : X) (obs : z ∈ site.obs a) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart a).target {z}
      (integerFeedbackStressRead j ∘ chartTensorField (site.chart a)
        (linearStrain (I:=IM) site.σ site.reference W.weight.field))
      (‖integerFeedbackStressRead j‖*(fee*site.amplitude^(13/8:ℝ))) := by
  let e := site.chart a
  let F := chartTensorField e (linearStrain (I:=IM) site.σ site.reference W.weight.field)
  let C := fee*site.amplitude^(13/8:ℝ)
  let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  have slots (u v : X) : ForcingJet m δ e.target {z} (fun y => F y u v) (C*(‖u‖*‖v‖)) :=
    ((registered_primary_any_mean_iff site W m K fee).mp selected).2 a z obs u v
  by_cases good : 0 ≤ C
  · have he : e ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    have hit : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale obs
    have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ W.weight.field :=
      W.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField)
        (fun i _ => W.weight.realSmooth i))
    have reg : ContDiffOn ℝ ∞ F e.target := by
      change ContDiffOn ℝ ∞ (chartTensorField e
        (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference W.weight.field)) e.target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth smooth).const_smul _
    have sub := Set.singleton_subset_iff.mpr hit
    exact ForcingJet.linear e.open_target sub (integerFeedbackStressRead j)
      (registered_chart_jet_of_components e.open_target sub F reg good slots)
  have vanish (x : X) : x = 0 := by
    by_contra hx
    have pos := norm_pos_iff.mpr hx
    exact good (nonneg_of_mul_nonneg_right (slots x x).budget.2.1 (mul_pos pos pos))
  have reader : integerFeedbackStressRead j = 0 := by
    apply ContinuousLinearMap.ext
    intro B
    have zero : B = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      rw [vanish x,map_zero] <;> rfl
    rw [zero,map_zero] <;> rfl
  rw [reader,norm_zero,zero_mul]
  change ForcingJet m δ e.target {z} (0 : X → StrongDual ℝ S) 0
  exact ForcingJet.zero

#print axioms registered_selected_stress_jet

section RegisteredNormalMeanKernel

variable (site₀ : Site) (W : Weight) (zero : W.weight.mean = 0) (P₀ : QuarticMeanField n M)
    (normal : ∀ a y, y ∈ (site₀.chart a).target →
      P₀.field ((site₀.chart a).symm y) ∈ Installation.PolarGap.firstJetNormal
        (fderiv ℝ (site₀.reference ∘ ((site₀.chart a).symm : X → M)) y))
    (a : L) (N : NormalMeanChart S h site₀.reference (site₀.chart a) site₀.σ)
    (size : h = criticalDim n - n)

set_option maxHeartbeats 15000000
include zero normal size in
/-- Every normal mean gives the same stress reading on the actual row
kernel. The covector on the right is lowered from the original field. -/
theorem registered_normal_mean_kernel_read
    (z : X) (hz : z ∈ N.domain)
    (imm : Injective (fderiv ℝ (site₀.reference ∘ ((site₀.chart a).symm : X → M)) z)) :
    let e := site₀.chart a
    let F := site₀.reference ∘ (e.symm : X → M)
    let C := site₀.σ⁻¹ • primaryLowered F (W.weight.field ∘ (e.symm : X → M))
    let T := integerFeedbackStressRead N.stress ∘ chartTensorField e
      (linearStrain (I:=IM) site₀.σ site₀.reference (registeredWithMean W P₀).weight.field)
    ∀ q ∈ (N.row z).ker, T z q = 2*homogeneousStress N.stress F C z q := by
  intro e F C T q hq
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site₀.atlas.smoothChart a) (site₀.center a) site₀.scale
  have dim : Module.finrank ℝ Y = Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h) := by
    have rank := (fderiv ℝ F z).range.finrank_add_finrank_orthogonal
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) +
      Module.finrank ℝ (Installation.PolarGap.firstJetNormal (fderiv ℝ F z)) =
      Module.finrank ℝ Y at rank
    rw [LinearMap.finrank_range_of_inj (f:=(fderiv ℝ F z).toLinearMap) imm] at rank
    simp only [finrank_euclideanSpace_fin] at rank ⊢
    omega
  have hnear : ∀ᶠ y in 𝓝 z, P₀.field (e.symm y) ∈
      Installation.PolarGap.firstJetNormal (fderiv ℝ F y) := by
    filter_upwards [e.open_target.mem_nhds (N.inside hz)] with y hy
    exact normal a y hy
  have kill := N.normal_strain_kills_row_kernel P₀ he site₀.smooth hz imm dim hnear q hq
  let form := fun f : M → Y => chartTensorField e (linearStrain (I:=IM) site₀.σ site₀.reference f) z
  have add : form (registeredWithMean W P₀).weight.field = form W.weight.field + form P₀.field := by
    ext u v
    change form (registeredWithMean W P₀).weight.field u v = form W.weight.field u v + form P₀.field u v
    have opposite : chartTensorField e (registeredPrimaryOpposite site₀ W).val z u v =
        -form W.weight.field u v := neg_mul _ _
    refine (registered_primary_mean_add site₀ W zero P₀ e z u v).trans ?_
    rw [opposite]
    change -(-form W.weight.field u v - form P₀.field u v) = _
    abel
  change integerFeedbackStressRead N.stress (form P₀.field) q = 0 at kill
  change integerFeedbackStressRead N.stress (form (registeredWithMean W P₀).weight.field) q = _
  rw [add,map_add,ContinuousLinearMap.add_apply,kill,add_zero]
  exact (registered_physical_full_slot site₀ W e he N size z hz imm).2 q hq

#print axioms registered_normal_mean_kernel_read

variable {m : ℕ} {K fee : ℝ}
    (selected : ∃ B : PrimaryFeedbackComponents site₀ m K fee, B.selected = registeredWithMean W P₀)

set_option maxHeartbeats 12000000
include zero normal size selected in
/-- The necessary kernel test has no loss from projection or from the
chosen mean. It applies to every vector of the actual material kernel. -/
theorem registered_normal_mean_kernel_necessary
    (z : X) (obs : z ∈ site₀.obs a) (hz : z ∈ N.domain)
    (imm : Injective (fderiv ℝ (site₀.reference ∘ ((site₀.chart a).symm : X → M)) z)) :
    let e := site₀.chart a
    let F := site₀.reference ∘ (e.symm : X → M)
    let C := site₀.σ⁻¹ • primaryLowered F (W.weight.field ∘ (e.symm : X → M))
    ∀ q ∈ (N.row z).ker,
      2*|homogeneousStress N.stress F C z q| ≤
        ‖integerFeedbackStressRead N.stress‖*(fee*site₀.amplitude^(13/8:ℝ))*‖q‖ := by
  intro e F C q hq
  let T := integerFeedbackStressRead N.stress ∘ chartTensorField e
    (linearStrain (I:=IM) site₀.σ site₀.reference (registeredWithMean W P₀).weight.field)
  have jet := registered_selected_stress_jet site₀ (registeredWithMean W P₀) selected a z obs N.stress
  have cap : ‖T z‖ ≤ ‖integerFeedbackStressRead N.stress‖*(fee*site₀.amplitude^(13/8:ℝ)) := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      jet.budget.2.2 0 (Nat.zero_le _) z (mem_singleton z)
  have same : T z q = 2*homogeneousStress N.stress F C z q :=
    registered_normal_mean_kernel_read site₀ W zero P₀ normal a N size z hz imm q hq
  calc
    _ = |2*homogeneousStress N.stress F C z q| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ = ‖T z q‖ := by rw [same,Real.norm_eq_abs]
    _ ≤ _ := ((T z).le_opNorm q).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))

#print axioms registered_normal_mean_kernel_necessary

set_option maxHeartbeats 17000000
include zero normal size selected in
/-- The same necessary test applies to all derivatives of the covector
composed with the moving kernel projection. In particular it bounds the
original strain readings on the projected basis of the kernel at the center. -/
theorem registered_normal_mean_kernel_jet_necessary
    (z : X) (obs : z ∈ site₀.obs a) (hz : z ∈ N.domain)
    (imm : Injective (fderiv ℝ (site₀.reference ∘ ((site₀.chart a).symm : X → M)) z)) :
    let e := site₀.chart a
    let F := site₀.reference ∘ (e.symm : X → M)
    let C := site₀.σ⁻¹ • primaryLowered F (W.weight.field ∘ (e.symm : X → M))
    let δ : Pos := ⟨site₀.δ,Real.rpow_pos_of_pos site₀.positive _⟩
    let O := N.domain ∩ {y | Injective (fderiv ℝ F y)}
    let proj := fun y => metricKernelProjection (N.metric y) (N.row y)
    let price := (2:ℝ)^m*(‖integerFeedbackStressRead N.stress‖*(fee*site₀.amplitude^(13/8:ℝ))) *
      registeredWindowCost m δ {z} proj
    let raw := integerFeedbackStressRead N.stress ∘ chartTensorField e
      (linearStrain (I:=IM) site₀.σ site₀.reference W.weight.field)
    let basis := Module.finBasis ℝ (N.row z).ker
    IsOpen O ∧ z ∈ O ∧
      ForcingJet m δ O {z} (fun y => (2:ℝ) • (homogeneousStress N.stress F C y).comp (proj y)) price ∧
      (∀ q : S, registeredWindowCost m δ {z}
        (fun y => 2*homogeneousStress N.stress F C y (proj y q)) ≤ price*‖q‖) ∧
      ∀ i, registeredWindowCost m δ {z}
        (fun y => raw y (proj y (basis i).val)) ≤ price*‖(basis i).val‖ := by
  intro e F C δ O proj price raw basis
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site₀.atlas.smoothChart a) (site₀.center a) site₀.scale
  have sf : ContDiffOn ℝ ∞ F N.domain :=
    ((site₀.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono N.inside
  have op : IsOpen O := (sf.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).continuousOn.isOpen_inter_preimage
    N.openDomain ContinuousLinearMap.isOpen_injective
  have mem : z ∈ O := ⟨hz,imm⟩
  have hit : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr mem
  have dom : O ⊆ N.domain := inter_subset_left
  have sp : ContDiffOn ℝ ∞ proj O :=
    (contDiffOn_metricKernelProjection N.metric N.row N.metricSmooth N.rowSmooth N.positive N.onto).mono dom
  have jp := (registered_window_jet m δ {z} O proj isCompact_singleton op hit sp).1
  let T := integerFeedbackStressRead N.stress ∘ chartTensorField e
    (linearStrain (I:=IM) site₀.σ site₀.reference (registeredWithMean W P₀).weight.field)
  have whole := registered_selected_stress_jet site₀ (registeredWithMean W P₀) selected a z obs N.stress
  have localJet : ForcingJet m δ O {z} T
      (‖integerFeedbackStressRead N.stress‖*(fee*site₀.amplitude^(13/8:ℝ))) :=
    ⟨whole.smooth.mono (dom.trans N.inside),whole.budget.1.mono (dom.trans N.inside),whole.budget.2⟩
  have composed := ForcingJet.bilinear op hit (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) localJet jp
  have projected : ForcingJet m δ O {z}
      (fun y => (2:ℝ) • (homogeneousStress N.stress F C y).comp (proj y)) price := by
    apply ForcingJet.congr op hit composed
    intro y hy
    apply ContinuousLinearMap.ext
    intro q
    exact (registered_normal_mean_kernel_read site₀ W zero P₀ normal a N size y hy.1 hy.2
      (proj y q) (metricKernelProjection_mem (N.metric y) (N.positive y hy.1)
        (N.row y) (N.onto y hy.1) q)).symm
  have scalar (q : S) : ForcingJet m δ O {z}
      (fun y => 2*homogeneousStress N.stress F C y (proj y q)) (price*‖q‖) := by
    let test : StrongDual ℝ S →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ q
    have opnorm : ‖test‖ ≤ ‖q‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro D₀
      exact (D₀.le_opNorm q).trans_eq (mul_comm _ _)
    exact (ForcingJet.linear op hit test projected).increase
      ((mul_le_mul_of_nonneg_right opnorm projected.budget.2.1).trans_eq (mul_comm _ _))
  refine ⟨op,mem,projected,?_,?_⟩
  · intro q
    exact (registered_window_jet m δ {z} O _ isCompact_singleton op hit (scalar q).smooth).2 _ (scalar q)
  intro i
  let q := (basis i).val
  have measured : ForcingJet m δ O {z} (fun y => raw y (proj y q)) (price*‖q‖) := by
    apply ForcingJet.congr op hit (scalar q)
    intro y hy
    exact (registered_physical_full_slot site₀ W e he N size y hy.1 hy.2).2
      (proj y q) (metricKernelProjection_mem (N.metric y) (N.positive y hy.1)
        (N.row y) (N.onto y hy.1) q)
  exact (registered_window_jet m δ {z} O _ isCompact_singleton op hit measured.smooth).2 _ measured

#print axioms registered_normal_mean_kernel_jet_necessary

end RegisteredNormalMeanKernel

section RegisteredActualKernelTests

set_option maxHeartbeats 14000000 in
/-- A moving kernel covector is determined by its readings on a frozen
basis. At the sample itself the projection difference vanishes. Narrowing
the derivative scale therefore buys the contraction at every positive
order. The final estimate is at the original scale. -/
theorem registered_kernel_center_tests
    {V K₀ I₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [FiniteDimensional ℝ K₀] [Fintype I₀]
    {O : Set X} (op : IsOpen O) {z : X} (hz : z ∈ O) (m : ℕ) (δ : Pos)
    (A : X → V →L[ℝ] V) (T : X → StrongDual ℝ V)
    (sa : ContDiffOn ℝ ∞ A O) (st : ContDiffOn ℝ ∞ T O)
    (fixed : ∀ y ∈ O, ∀ v, T y (A y v) = T y v)
    (incl : K₀ →L[ℝ] V) (back : V →L[ℝ] K₀) (center : A z = incl.comp back)
    (basis : Module.Basis I₀ ℝ K₀) :
    let Δ := registeredWindowCost m δ {z} (fun y => A y - A z)
    let r := max 1 (2*((2:ℝ)^m*Δ))
    let lift := fun i => ContinuousLinearMap.smulRightL ℝ V ℝ
      ((basis.coord i).toContinuousLinearMap.comp back)
    let fee := fun i => registeredWindowCost m δ {z} (fun y => T y (incl (basis i)))
    ForcingJet m δ O {z} T (r^m*(2*∑ i, ‖lift i‖*fee i)) := by
  classical
  intro Δ r lift fee
  have sub : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr hz
  have big : 1 ≤ r := le_max_left _ _
  have rp : 0 < r := zero_lt_one.trans_le big
  let d : Pos := ⟨(δ:ℝ)/r,div_pos δ.property rp⟩
  have small : (d:ℝ) ≤ δ := div_le_self δ.property.le big
  let diff := fun y => A y - A z
  have df : ForcingJet m δ O {z} diff Δ :=
    (registered_window_jet m δ {z} O diff isCompact_singleton op sub (sa.sub contDiffOn_const)).1
  have narrow : ForcingJet m d O {z} diff (Δ/r) := by
    refine ⟨df.smooth,df.budget.1,div_nonneg df.budget.2.1 rp.le,?_⟩
    intro k hk y hy
    have eq : y = z := mem_singleton_iff.mp hy
    subst y
    cases k with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero,diff,sub_self,norm_zero,mul_zero] using
        (div_nonneg df.budget.2.1 rp.le)
    | succ k =>
      apply (le_div_iff₀ rp).mpr
      have width : (d:ℝ)^(k+1)*r ≤ (δ:ℝ)^(k+1) := by
        rw [pow_succ,mul_assoc,show (d:ℝ)*r = δ from div_mul_cancel₀ _ rp.ne',pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le small _) δ.property.le
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right width (norm_nonneg _)).trans (df.budget.2.2 _ hk z (mem_singleton z))
  have tests (i : I₀) : ForcingJet m d O {z} (fun y => T y (incl (basis i))) (fee i) := by
    have jet : ForcingJet m δ O {z} (fun y => T y (incl (basis i))) (fee i) :=
      (registered_window_jet m δ {z} O _ isCompact_singleton op sub
        (st.clm_apply contDiffOn_const)).1
    simpa only [one_pow,one_mul] using jet.change_width_of_le_mul (delta:=d) (B:=(1:ℝ)) le_rfl
      (by rw [one_mul]; exact small)
  let bill := ∑ i, ‖lift i‖*fee i
  let table := fun (i : I₀) (y : X) => lift i (T y (incl (basis i)))
  have bought : ForcingJet m d O {z} (fun y => ∑ i, table i y) bill :=
    ForcingJet.sum op sub Finset.univ table (fun i => ‖lift i‖*fee i)
      (fun i _ => ForcingJet.linear op sub (lift i) (tests i))
  let p := registeredWindowCost m d {z} T
  obtain ⟨paid,least⟩ := registered_window_jet m d {z} O T isCompact_singleton op sub st
  have changeRow : ForcingJet m d O {z} (fun y => (T y).comp (diff y)) ((2:ℝ)^m*p*(Δ/r)) :=
    ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ V V ℝ)
      (ContinuousLinearMap.norm_compL_le ℝ V V ℝ) paid narrow
  have absorb : p ≤ bill + (2:ℝ)^m*p*(Δ/r) := by
    apply least
    apply ForcingJet.congr op sub (ForcingJet.add op sub bought changeRow)
    intro y hy
    apply ContinuousLinearMap.ext
    intro v
    have repr : (∑ i, table i y) v = T y (A z v) := by
      have expand := congrArg ((T y).comp incl) (basis.sum_repr (back v))
      rw [map_sum] at expand
      simp only [map_smul] at expand
      rw [center,ContinuousLinearMap.sum_apply]
      exact expand
    change T y v = (∑ i, table i y) v + T y (A y v - A z v)
    rw [repr,map_sub,fixed y hy]
    ring
  have low : (2:ℝ)^m*(Δ/r) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ rp).mpr
    linarith only [show 2*((2:ℝ)^m*Δ) ≤ r from le_max_right _ _]
  have bound : p ≤ 2*bill := by
    have h := mul_le_mul_of_nonneg_right low (show 0 ≤ p from paid.budget.2.1)
    have rearrange : (2:ℝ)^m*p*(Δ/r) ≤ (1/2)*p := by
      rw [mul_right_comm]
      exact h
    linarith only [absorb,rearrange]
  exact (paid.increase bound).change_width_of_le_mul big
    (by change (δ:ℝ) ≤ r*((δ:ℝ)/r); rw [mul_div_cancel₀ _ rp.ne'] <;> exact le_rfl)

#print axioms registered_kernel_center_tests

end RegisteredActualKernelTests

section RegisteredMovingTest
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance registeredMovingRelationsClosed {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance registeredMovingSquareNorm {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

set_option maxHeartbeats 11000000 in
/-- A live mask supplies one open overlap for the chart change, both
transported slots, the actual moving projection and its masked test.
Only the original row is used in the projection. -/
theorem ReachedGaussianPartition.registered_primary_moving_test
    (W : Weight) (i : ↥E₀.labels) (a : L) (z : X) (hz : z ∈ (site.chart a).target)
    (live : (site.chart a).symm z ∈ tsupport (E₀.part i : M → ℝ)) :
    let e := site.chart (owner i.val)
    let ob := site.chart a
    let back := (e : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back
    let A := fun y => metricKernelProjection metric ((R i.val).normal.row (back y))
    let T := fun y => E₀.part i (ob.symm y) • ((integerFeedbackStressRead tensor
      (chartTensorField e (registeredPrimaryOpposite site W).val (back y))).comp (A y))
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ob.target ∧ MapsTo (ob.symm : X → M) O e.source ∧
      MapsTo back O (R i.val).normal.domain ∧
      ContDiffOn ℝ ∞ back O ∧ ContDiffOn ℝ ∞ J O ∧
      ContDiffOn ℝ ∞ (fun y => meanObserverStressMap tensor tensor (J y)) O ∧
      ContDiffOn ℝ ∞ A O ∧ ContDiffOn ℝ ∞ T O ∧
      ∀ y ∈ O, ∀ q, T y (A y q) = T y q := by
  intro e ob back J A T
  let N := (R i.val).normal
  let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  let O := U ∩ back ⁻¹' N.domain
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have hit := E₀.subordinate i live
  have room : back z ∈ (R i.val).active :=
    ((E₀.buffer i.val).2
      (Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
        (Metric.ball_subset_closedBall hit.2))).1
  have dom : back z ∈ N.domain := (R i.val).packet.inDomain ((R i.val).subset room)
  have ou : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
  have su : ContDiffOn ℝ ∞ back U := maximalTransition_contDiffOn he hob
  have op : IsOpen O := su.continuousOn.isOpen_inter_preimage ou N.openDomain
  have mem : z ∈ O := ⟨⟨hz,hit.1⟩,dom⟩
  have sub : O ⊆ ob.target := fun _ hy => hy.1.1
  have src : MapsTo (ob.symm : X → M) O e.source := fun _ hy => hy.1.2
  have into : MapsTo back O N.domain := fun _ hy => hy.2
  have sb : ContDiffOn ℝ ∞ back O := su.mono inter_subset_left
  have sj : ContDiffOn ℝ ∞ J O := sb.fderiv_of_isOpen op (m:=∞) (by simp)
  have pull : ContDiffOn ℝ ∞ (fun y => meanObserverStressMap tensor tensor (J y)) O := by
    have sq := (smooth_symmetric_square_transport (E:=X) (F:=X) (n:=∞)).comp_contDiffOn sj
    change ContDiffOn ℝ ∞ (fun y => tensor.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((symmetricSquareMapL (J y)).comp tensor.toContinuousLinearEquiv.toContinuousLinearMap)) O
    exact contDiffOn_const.clm_comp (sq.clm_comp contDiffOn_const)
  let B := N.row ∘ back
  have row : ContDiffOn ℝ ∞ B O := N.rowSmooth.comp sb into
  have onto : ∀ y ∈ O, Surjective (B y) := fun y hy => N.onto (back y) (into hy)
  have pos : ∀ q : S, q ≠ 0 → 0 < metric q q := by
    have met : N.metric (back z) = metric := congrFun (R i.val).metric_eq (back z)
    rw [←met]
    exact N.positive (back z) dom
  have sa : ContDiffOn ℝ ∞ A O :=
    contDiffOn_metricKernelProjection (fun _ : X => metric) B contDiffOn_const row (fun _ _ => pos) onto
  let cov := fun y => integerFeedbackStressRead tensor
    (chartTensorField e (registeredPrimaryOpposite site W).val (back y))
  have sc : ContDiffOn ℝ ∞ cov O :=
    (integerFeedbackStressRead tensor).contDiff.comp_contDiffOn
      ((registered_primary_opposite_smooth site W e he).comp sb (fun _ hy => N.inside (into hy)))
  have sm : ContDiffOn ℝ ∞ (fun y => E₀.part i (ob.symm y)) O :=
    (((E₀.part i).contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn).mono sub
  have st : ContDiffOn ℝ ∞ T O := sm.smul (sc.clm_comp sa)
  refine ⟨O,op,mem,sub,src,into,sb,sj,pull,sa,st,?_⟩
  intro y hy q
  have proj : A y (A y q) = A y q :=
    metricKernelProjection_of_mem metric (B y) (A y q)
      (metricKernelProjection_mem metric pos (B y) (onto y hy) q)
  exact congrArg (fun b => E₀.part i (ob.symm y) * cov y b) proj

#print axioms ReachedGaussianPartition.registered_primary_moving_test

set_option maxHeartbeats 9500000 in
/-- The transported masked test equals the original weighted residual
on every pair of slots. This algebraic identity also holds off support. -/
theorem ReachedGaussianPartition.registered_primary_moving_test_read
    (W : Weight) (i : ↥E₀.labels) (a : L) (z u v : X) :
    let e := site.chart (owner i.val)
    let ob := site.chart a
    let back := (e : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back
    let A := fun y => metricKernelProjection metric ((R i.val).normal.row (back y))
    let T := fun y => E₀.part i (ob.symm y) • ((integerFeedbackStressRead tensor
      (chartTensorField e (registeredPrimaryOpposite site W).val (back y))).comp (A y))
    E₀.part i (ob.symm z) *
      normalKernelRead (registeredOwnerChart R E₀ i) (registeredPrimaryOpposite site W) ob z u v =
    ((T z).comp (meanObserverStressMap tensor tensor (J z)))
      (tensor.symm (symmetricSquareProduct X u v)) := by
  intro e ob back J A T
  let N := registeredOwnerChart R E₀ i
  let p := back z
  let q := symmetricSquareProduct X (J z u) (J z v)
  have stress : N.stress = tensor := (R i.val).tensor_eq
  have met : N.metric p = metric := congrFun (R i.val).metric_eq p
  have proj : N.kernelPart p (N.stress.symm q) = A z (tensor.symm q) := by
    unfold NormalMeanChart.kernelPart
    rw [stress,met] <;> rfl
  rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
  change E₀.part i (ob.symm z) * N.readGlobalMeanTensor (registeredPrimaryOpposite site W) p
    (N.kernelPart p (N.stress.symm q)) = T z (tensor.symm q)
  rw [proj,N.readGlobalMeanTensor_eq_fixedStressRead,stress] <;> rfl

#print axioms ReachedGaussianPartition.registered_primary_moving_test_read

end RegisteredMovingTest

/-- A price on a fixed basis of the range at the observation. All
variation of the projection remains in the displayed derivative factor. -/
def registeredFrozenKernelPrice (m : ℕ) (d : Pos) (z : X)
    (A : X → S →L[ℝ] S) (T : X → StrongDual ℝ S) : ℝ :=
  let back := (A z).codRestrict (A z).range (fun v => ⟨v,rfl⟩)
  let basis := Module.finBasis ℝ (A z).range
  let lift := fun i => ContinuousLinearMap.smulRightL ℝ S ℝ
    ((basis.coord i).toContinuousLinearMap.comp back)
  let Δ := registeredWindowCost m d {z} (fun y => A y - A z)
  let r := max 1 (2*((2:ℝ)^m*Δ))
  let fee := fun i => registeredWindowCost m d {z} (fun y => T y (basis i).val)
  r^m*(2*∑ i, ‖lift i‖*fee i)

theorem registered_frozen_kernel_price (m : ℕ) (d : Pos) (z : X)
    (A : X → S →L[ℝ] S) (T : X → StrongDual ℝ S) {O : Set X}
    (op : IsOpen O) (mem : z ∈ O) (sa : ContDiffOn ℝ ∞ A O)
    (st : ContDiffOn ℝ ∞ T O) (fixed : ∀ y ∈ O, ∀ q, T y (A y q) = T y q) :
    ForcingJet m d O {z} T (registeredFrozenKernelPrice m d z A T) := by
  let back := (A z).codRestrict (A z).range (fun v => ⟨v,rfl⟩)
  have repr : A z = (A z).range.subtypeL.comp back := ContinuousLinearMap.ext (fun _ => rfl)
  exact registered_kernel_center_tests op mem m d A T sa st fixed
    (A z).range.subtypeL back repr (Module.finBasis ℝ (A z).range)

#print axioms registered_frozen_kernel_price

def ReachedGaussianPartition.registeredOwnerKernelRow
    (W : Weight) (i : ↥E₀.labels) (a : L) (y : X) : StrongDual ℝ S :=
  let ob := site.chart a
  let e := site.chart (owner i.val)
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let A := metricKernelProjection metric ((R i.val).normal.row (back y))
  let row := integerFeedbackStressRead tensor (chartTensorField e (registeredPrimaryOpposite site W).val (back y))
  E₀.part i (ob.symm y) • row.comp A

def ReachedGaussianPartition.registeredPulledKernelRow
    (W : Weight) (i : ↥E₀.labels) (a : L) (y : X) : StrongDual ℝ S :=
  let e := site.chart (owner i.val)
  let back := (e : M → X) ∘ ((site.chart a).symm : X → M)
  (E₀.registeredOwnerKernelRow R W i a y).comp (meanObserverStressMap tensor tensor (fderiv ℝ back y))

def ReachedGaussianPartition.registeredPulledKernelPrice
    (W : Weight) (i : ↥E₀.labels) (a : L) (m : ℕ) (z : X) : ℝ := by
  classical
  let ob := site.chart a
  let e := site.chart (owner i.val)
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let A := fun y => metricKernelProjection metric ((R i.val).normal.row (back y))
  let pull := fun y => meanObserverStressMap tensor tensor (fderiv ℝ back y)
  let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  exact if ob.symm z ∈ tsupport (E₀.part i : M → ℝ) then
    (2:ℝ)^m*registeredFrozenKernelPrice m d z A (E₀.registeredOwnerKernelRow R W i a) *
      registeredWindowCost m d {z} pull
    else 0

set_option maxHeartbeats 18000000 in
/-- At an inactive mask every derivative is zero. At a live mask the
finite basis is chosen at the sample only. Both tangent slots are then
pulled back using the same transition. -/
theorem ReachedGaussianPartition.registered_pulled_kernel_price
    (W : Weight) (i : ↥E₀.labels) (a : L) (m : ℕ) (z : X) (hz : z ∈ (site.chart a).target) :
    ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart a).target {z}
      (E₀.registeredPulledKernelRow R W i a) (E₀.registeredPulledKernelPrice R W i a m z) := by
  classical
  let ob := site.chart a
  let e := site.chart (owner i.val)
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let A := fun y => metricKernelProjection metric ((R i.val).normal.row (back y))
  let pull := fun y => meanObserverStressMap tensor tensor (fderiv ℝ back y)
  let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let T := E₀.registeredOwnerKernelRow R W i a
  let U := E₀.registeredPulledKernelRow R W i a
  have off (x : X) (hx : x ∈ ob.target) (gone : ob.symm x ∉ tsupport (E₀.part i : M → ℝ)) :
      U =ᶠ[𝓝 x] (0 : X → StrongDual ℝ S) := by
    have tend : ContinuousAt (ob.symm : X → M) x :=
      ob.continuousOn_symm.continuousAt (ob.open_target.mem_nhds hx)
    filter_upwards [tend.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp gone)] with y hy
    change E₀.part i (ob.symm y) = 0 at hy
    apply ContinuousLinearMap.ext
    intro q
    change E₀.part i (ob.symm y) * integerFeedbackStressRead tensor
      (chartTensorField e (registeredPrimaryOpposite site W).val (back y)) (A y (pull y q)) = 0
    rw [hy,zero_mul]
  have reg : ContDiffOn ℝ ∞ U ob.target := by
    intro x hx
    by_cases live : ob.symm x ∈ tsupport (E₀.part i : M → ℝ)
    · obtain ⟨O,op,mem,_,_,_,_,_,spull,_,st,_⟩ :=
        E₀.registered_primary_moving_test R W i a x hx live
      have here : ContDiffOn ℝ ∞ U O := st.clm_comp spull
      exact (here.contDiffAt (op.mem_nhds mem)).contDiffWithinAt
    exact ((contDiffAt_const (c:=(0 : StrongDual ℝ S))).congr_of_eventuallyEq
      (off x hx live)).contDiffWithinAt
  change ForcingJet m d ob.target {z} U
    (if ob.symm z ∈ tsupport (E₀.part i : M → ℝ) then
      (2:ℝ)^m*registeredFrozenKernelPrice m d z A T * registeredWindowCost m d {z} pull
    else 0)
  split
  · rename_i live
    obtain ⟨O,op,mem,_,_,_,_,_,spull,sa,st,fixed⟩ :=
      E₀.registered_primary_moving_test R W i a z hz live
    have sub : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr mem
    have tested := registered_frozen_kernel_price m d z A T op mem sa st fixed
    have jet := (registered_window_jet m d {z} O pull isCompact_singleton op sub spull).1
    have composed := ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ S S ℝ)
      (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) tested jet
    exact ⟨reg,reg.of_le (by simp),composed.budget.2⟩
  · rename_i gone
    refine ⟨reg,reg.of_le (by simp),le_rfl,?_⟩
    intro k _ x hx
    rw [mem_singleton_iff.mp hx]
    change (d:ℝ)^k * ‖iteratedFDeriv ℝ k U z‖ ≤ 0
    have dead : U =ᶠ[𝓝 z] (fun _ => (0 : StrongDual ℝ S)) := off z hz gone
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero] <;> exact le_rfl

#print axioms ReachedGaussianPartition.registered_pulled_kernel_price

/-- Only active owners contribute. The projection variation, both chart
slots and the norm of the symmetric reader are included explicitly. -/
def ReachedGaussianPartition.registeredPrimaryKernelPrice
    (W : Weight) (a : L) (m : ℕ) (z : X) : ℝ :=
  ‖normalMeanStressReader tensor‖ * ∑ i, E₀.registeredPulledKernelPrice R W i a m z

set_option maxHeartbeats 23000000 in
theorem ReachedGaussianPartition.registered_primary_kernel_finite
    (W : Weight) (a : L) (m : ℕ) (z : X) (hz : z ∈ (site.chart a).target) (u v : X) :
    ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart a).target {z}
      (E₀.registeredPrimaryKernel R W a u v)
      (E₀.registeredPrimaryKernelPrice R W a m z*(‖u‖*‖v‖)) := by
  let e := site.chart a
  let row := fun i => E₀.registeredPulledKernelRow R W i a
  let price := fun i => E₀.registeredPulledKernelPrice R W i a m z
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hz
  have rows := ForcingJet.sum e.open_target sub Finset.univ row price
    (fun i _ => E₀.registered_pulled_kernel_price R W i a m z hz)
  have total := ForcingJet.linear e.open_target sub (normalMeanStressReader tensor) rows
  have scalar := ForcingJet.bilinear_component e.open_target sub total u v
  apply ForcingJet.congr e.open_target sub (ForcingJet.neg e.open_target sub scalar)
  intro y _
  let q := tensor.symm (symmetricSquareProduct X u v)
  change -(∑ i, E₀.part i (e.symm y) *
    normalKernelRead (registeredOwnerChart R E₀ i) (registeredPrimaryOpposite site W) e y u v) =
    -((∑ i, row i y) q)
  rw [ContinuousLinearMap.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl (fun i _ =>
    E₀.registered_primary_moving_test_read R W i a y u v))

#print axioms ReachedGaussianPartition.registered_primary_kernel_finite

set_option maxHeartbeats 30000000 in
/-- The same fixed normal mean works at every order and for every
installation. The comparison fee uses finite kernel tests of the input
weight, with the complementary correction charged to movement. -/
theorem ReachedGaussianPartition.registered_finite_test_normal (W : Weight)
    (zero : W.weight.mean = 0) :
    ∃ P : QuarticMeanField n M,
      P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
        (registeredPrimaryOpposite site W) (E₀.part i) ∧
      (∀ a z, z ∈ (site.chart a).target →
        P.field ((site.chart a).symm z) ∈ Installation.PolarGap.firstJetNormal
          (fderiv ℝ (site.reference ∘ ((site.chart a).symm : X → M)) z)) ∧
      ∀ (m : ℕ) (K fee : ℝ),
      (∀ a z, z ∈ site.obs a →
        registeredPrimaryMeanPrice site (registeredWithMean W P) m a z +
          (∑ j, registeredPrimaryPositionPrice site W m a z j) ≤ K*site.amplitude^(-1/40:ℝ)) →
      (∀ a z, z ∈ site.obs a → E₀.registeredPrimaryKernelPrice R W a m z ≤
        fee*site.amplitude^(13/8:ℝ)) →
      ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let installed := site.withMaterialPhases phase wave
        ∃ p : PrimaryFeedbackComponents installed m K fee, p.selected = registeredWithMean W P ∧
          ∀ a, p.data.carrier a = (registeredPrimaryCarrierTable installed p.selected a).phase := by
  obtain ⟨P,field,_,normal,_,_⟩ := E₀.registered_primary_normal R W zero
  refine ⟨P,field,normal,?_⟩
  intro m K fee move pay phase wave installed
  refine (E₀.registered_primary_normal_test R W zero P field phase wave m K fee).mpr ⟨move,?_⟩
  intro a z hz u v
  have hit : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  exact (E₀.registered_primary_kernel_finite R W a m z hit u v).increase
    (mul_le_mul_of_nonneg_right (pay a z hz) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

#print axioms ReachedGaussianPartition.registered_finite_test_normal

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
