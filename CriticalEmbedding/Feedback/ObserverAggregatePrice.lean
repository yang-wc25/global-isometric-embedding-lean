import CriticalEmbedding.Feedback.ObserverJointHistory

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
section ObserverNodePrices
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets
section AggregateSignedHistory
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets
variable {I : Type*} [Fintype I] (targets : I → ReachedGaussianTarget R E₀)
  (coeff : I → ℝ) (H₁ : ReachedGaussianTarget R E₀)

set_option maxHeartbeats 30000000 in
/-- The uniform price of the signed histories pays for the simultaneous
positive reweighting at the actual width and its normal mean. -/
theorem ReachedGaussianPartition.registered_joint_signed_upgrade (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (depth : ℕ) (enough : q ≤ depth) (w d : Pos) (within : (d:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w) (roomCost : ℝ)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    {η : ℝ} (small : η < 1/2) :
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i (d:ℝ) step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 (d:ℝ) (c i)
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let initial := ‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice depth (registeredNodeTransition site depth)*roomCost))
    let price:=materialFeedbackPrice 1 mass reader sheet tensorFee 0 depth
    let fee := initial * ∑ m : Fin (q+1), sheet (depth-m.val) * max ‖(0:ℝ)‖ (price m.val)
    E₀.RegisteredJointStart R order step atoms frozen prim depth d roomCost →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth d (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth d K joint) →
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a (d:ℝ) z.val) →
    (∀ i : I₀, fee ≤ η * B i) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i ≤ 2) ∧
      (∀ i, u i * B i = B i + ∑ j, u j * (∑ m : Fin (q+1), (d:ℝ)^m.val * density j m.val i)) ∧
      ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
        let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
          registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P j m)))
        let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
        let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
          let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
          let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
          let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), (d:ℝ)^l •
            ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
          let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), (d:ℝ)^m.val •
            (signed j m.val y - poly j m.val y)
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  intro frozen I₀ loc c B seed Hⱼ density O A ampFee sheet tensorFee reader initial price fee
  intro start angular masses full «hull» ordinary gaussian floor budget
  have one : (d:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have tested := E₀.registered_joint_history_initial R order step atoms frozen prim depth w d
    bumps one roomCost start
  have row := E₀.registered_joint_response_price R order depth q enough initial step seed
    w d within one bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping angular masses full «hull» ordinary gaussian tested
  exact E₀.registered_signed_upgrade_at R order step atoms prim p q C par band (d:ℝ) small
    floor (fun i => (row i).trans (budget i))

#print axioms ReachedGaussianPartition.registered_joint_signed_upgrade

/-- The retained fourth-cell grades fit inside the order paid by the packet.
The same depth also pays the normal velocity through grade N+2. -/
theorem registered_joint_signed_orders (n stage N : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let J := N+p+5
    p+N+3 ≤ J ∧ J ≤ quarticFeedbackOrder N depth := by
  intro depth p J
  obtain ⟨lo,hi⟩ := registered_radial_order_bounds n stage N
  change N+2*(depth+1)+p+5 ≤ _ at lo
  dsimp only [J]
  omega

theorem ReachedGaussianPartition.registered_joint_start_lower
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {J H₀ : ℕ} {d : Pos} {C : ℝ} (rank : J ≤ H₀)
    (start : E₀.RegisteredJointStart R order step atoms old fresh H₀ d C) :
    E₀.RegisteredJointStart R order step atoms old fresh J d C := by
  refine ⟨start.1,start.2.1,?_⟩
  intro i t ht e₀
  have paid := start.2.2 i t ht
  exact ⟨paid.1,fun k hk => paid.2 k (hk.trans rank)⟩

set_option maxHeartbeats 8000000 in
/-- Choose a single list of keys for the old floor and the signed history.
Only the weighted bounds see the change in width. -/
theorem ReachedGaussianPartition.registered_joint_signed_inputs
    (order J depth count : ℕ) (rank : depth ≤ J) (w s : Pos) (within : (s:ℝ) ≤ w)
    (mass joint rate value cap γ slow : ℝ)
    (rooms : ∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint)
    (raw : ∀ x : M, (R x).active ⊆ site.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    ∃ (m : ↥E₀.labels → ℕ) (keys : ∀ i, Fin (m i) ≃ Fin (R i.val).packet.count),
      (∀ i, m i ≤ count) ∧
      (∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n) ∧
      (∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) ∧
      (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) ∧
      (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) ∧
      (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (keys i) z‖ ≤ cap) ∧
      (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m i), ∀ u : X, ‖u‖ = 1 →
        let q := (R i.val).packet.templateRaw (keys i) z a
        ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
      (∀ i, WeightedJetBound depth s (O i) ((R i.val).packet.templateRaw (keys i)) slow) ∧
      (∀ (i : ↥E₀.labels) Z, Z ⊆ (R i.val).packet.window →
        (R i.val).packet.JointCoefficientPrice depth s Z joint) ∧
      (∀ i, WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (keys i)) slow) := by
  intro O
  choose m keys data using fun i : ↥E₀.labels => (raw i.val).2
  refine ⟨m,keys,fun i => (data i).1,fun i => (rooms i.val).1,
    fun i => (rooms i.val).2.1,fun i => (rooms i.val).2.2.1.1,fun i => (rooms i.val).2.2.1.2,
    fun i => (data i).2.1,fun i => (data i).2.2.1,?_,?_,fun i => (data i).2.2.2⟩
  · intro i
    have paid := fourth_shorten_weight (w:=s) (v:=w) within (data i).2.2.2
    exact ⟨paid.1,fun k hk => paid.2 k (hk.trans rank)⟩
  · intro i Z hZ
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ body j len field agrees l
    have paid := fourth_shorten_weight (w:=s) (v:=w) within
      ((rooms i.val).2.2.2 Z hZ j len field agrees l)
    exact ⟨paid.1,fun k hk => paid.2 k (hk.trans rank)⟩

#print axioms registered_joint_signed_orders
#print axioms ReachedGaussianPartition.registered_joint_start_lower
#print axioms ReachedGaussianPartition.registered_joint_signed_inputs

/-- Fees on the original fourth grid, before the signed feedback. -/
def registeredJointSignedFees (gain : ℝ) (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) :
    ℕ → ℝ × ℝ := fun k => (gain*prices.2.1 k,gain*prices.2.2 k)

/-- Minimum quoted radius for the two common mass bounds. -/
def registeredJointSignedRadius (p : ℕ) (mass gain : ℝ)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  Real.sqrt mass * Real.sqrt (mass*physicalDensityPolynomialFee p 0
    (registeredJointSignedFees gain prices))

theorem registered_joint_signed_radius_le (p : ℕ) (mass gain : ℝ)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) (amplify : ℝ) (ha : 1 ≤ amplify) :
    registeredJointSignedRadius p mass gain prices ≤
      amplify * registeredJointSignedRadius p mass gain prices :=
  le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ha

set_option maxHeartbeats 9000000 in
/-- Reuse the same keys and the wide template bound for the original density.
The fixed fee table works for every later purchase on this grid. -/
theorem ReachedGaussianPartition.registered_joint_signed_density
    (order p J K count : ℕ) (plen : p ≤ J) (enough : J ≤ K)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (rate value mass joint cap γ slow gain : ℝ) (hr : 0 < rate)
    (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow) (hg : 1 ≤ gain)
    (m : ↥E₀.labels → ℕ) (keys : ∀ i, Fin (m i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m i ≤ count)
    (seen : ∀ i : ↥E₀.labels, (R i.val).active ⊆ site.obs (owner i.val))
    (rooms : ∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint)
    (full : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      ‖(R i.val).packet.templateRaw (keys i) z‖ ≤ cap)
    («hull» : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      ∀ a : Fin (m i), ∀ u : X, ‖u‖ = 1 →
        let q := (R i.val).packet.templateRaw (keys i) z a
        ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u)
    (wide : ∀ i, WeightedJetBound J w (E₀.equation R i).domain
      ((R i.val).packet.templateRaw (keys i)) slow)
    (bill : ℝ) (cheap : bill ≤ 1)
    (paid : ∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet K w O {z} (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) bill)
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain * prices.1
    let fees := registeredJointSignedFees gain prices
    ∀ (i : ↥E₀.labels) j k, k ≤ p →
      WeightedJetBound (J-k) w (E₀.equation R i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z) (fees k).2 := by
  intro geometry prices scalar fees
  have fresh (o : L) (z : X) (hz : z ∈ site.obs o) :
      ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
        ForcingJet K w O {z} (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) 1 := by
    obtain ⟨O,op,hit,sub,jet⟩ := paid o z hz
    exact ⟨O,op,hit,sub,jet.increase cheap⟩
  have jets := E₀.registered_fourth_shared_jets R order p J K count plen enough w bumps
    rate value mass joint cap (γ/2) slow gain 1 hr mpos (half_pos hγ) oneSlow hg zero_le_one
    m keys number seen fresh smooth rooms full «hull» wide
  exact fun i j k hk => (jets.1 k (hk.trans plen) i).2 j

#print axioms registered_joint_signed_radius_le
#print axioms ReachedGaussianPartition.registered_joint_signed_density

set_option maxHeartbeats 8000000 in
/-- Read the first purchase of radial_joint_grid_weighted at a chosen radius.
The two masses and all degree fees are fixed by the physical room prices. -/
theorem ReachedGaussianPartition.registered_joint_signed_start_at
    (order p J H₀ sheets : ℕ) (rank : J ≤ H₀) (step w s : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (mass gain budget : ℝ) (mpos : 1 ≤ mass)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) (radius : ℝ)
    (fit : registeredJointSignedRadius p mass gain prices ≤ radius) :
    let scalar := gain * prices.1
    let fees := registeredJointSignedFees gain prices
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) j, ((R i.val).packet.density j:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) j k, k ≤ p →
      WeightedJetBound (J-k) w (E₀.equation R i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z) (fees k).2) →
    (∀ (r₀ : ℝ) (K : ℕ) (table : ℕ → ℝ × ℝ) (law sheet : ℝ≥0),
      (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ (law:ℝ)) →
      (∀ (i : ↥E₀.labels) j, ((R i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
      (∀ (i : ↥E₀.labels) j k, k ≤ p →
        WeightedJetBound (K-k) w (E₀.equation R i).domain (fun z => (w:ℝ)^k •
          (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z) (table k).2) →
      Real.sqrt law * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 table) ≤ r₀ →
      E₀.RegisteredJointStart R order step atoms old fresh H₀ s
        ((sheets:ℝ) * 11^n * r₀^2 * budget)) →
    E₀.RegisteredJointStart R order step atoms old fresh J s
      ((sheets:ℝ) * 11^n * radius^2 * budget) := by
  intro scalar fees angular masses density buy
  let b : ℝ≥0 := ⟨mass,zero_le_one.trans mpos⟩
  exact E₀.registered_joint_start_lower R order step atoms old fresh rank
    (buy radius J fees b b angular masses density fit)

#print axioms ReachedGaussianPartition.registered_joint_signed_start_at

/-- The polynomial quote at the real exit and the two common masses are
homogeneous in the initial gain. No mesh factor enters this equality. -/
theorem registered_joint_signed_radius_sq (p : ℕ) (mass gain : ℝ)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) (hm : 0 ≤ mass) (hg : 0 ≤ gain) :
    registeredJointSignedRadius p mass gain prices ^ 2 =
      gain * (registeredJointSignedRadius p mass 1 prices ^ 2) := by
  have nn (g : ℝ) : 0 ≤ physicalDensityPolynomialFee p 0 (registeredJointSignedFees g prices) := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg fun _ _ => by positivity
  have lin : physicalDensityPolynomialFee p 0 (registeredJointSignedFees gain prices) =
      gain * physicalDensityPolynomialFee p 0 (registeredJointSignedFees 1 prices) := by
    unfold physicalDensityPolynomialFee
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [registeredJointSignedFees,abs_mul,abs_of_nonneg hg,abs_one,one_mul]
    <;> ring
  unfold registeredJointSignedRadius
  rw [mul_pow,mul_pow,Real.sq_sqrt hm,Real.sq_sqrt (mul_nonneg hm (nn gain)),
    Real.sq_sqrt (mul_nonneg hm (nn 1)),lin]
  ring

/-- The actual purchase at the minimal radius can be used for both the
history and the movement. The optional √2 reserve need only be spent by
the final physical positions. -/
theorem registered_joint_signed_unit (p sheets : ℕ) (mass gain budget : ℝ)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ)) (hm : 0 ≤ mass) (hg : 0 ≤ gain)
    (stress overlap pull bill : ℝ) :
    let room := fun g => (sheets:ℝ) * 11^n * registeredJointSignedRadius p mass g prices ^ 2 * budget
    let initial := fun g => stress * (overlap * (pull * room g))
    initial gain = gain * initial 1 ∧
    (initial 1 * bill < 1/4 → 0 < gain → initial gain * bill < gain/4) := by
  intro room initial
  have scale : initial gain = gain * initial 1 := by
    dsimp only [initial,room]
    rw [registered_joint_signed_radius_sq p mass gain prices hm hg]
    ring
  refine ⟨scale,?_⟩
  intro cheap pos
  rw [scale,mul_assoc]
  exact (mul_lt_mul_of_pos_left cheap pos).trans_eq (by ring)

#print axioms registered_joint_signed_radius_sq
#print axioms registered_joint_signed_unit

set_option maxHeartbeats 35000000 in
/-- A single-cell indicator extracts one column at the packet width. The
purchased normal rows and the same placed germs give both motion bounds. -/
theorem ReachedGaussianPartition.registered_joint_motion_native
    (order depth q N : ℕ) (deep : q+N+3 ≤ depth) (initial : ℝ) (step : Pos)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (w d : Pos) (within : (d:ℝ) ≤ w) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (P : E₀.registeredSheetIndex R step → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (germs : ∀ j m, E₀.PlacedMaterialGerms R order 1 0
      ((seed j).registeredSignedStage R E₀ order m.val).tensorField (P j m))
    (J₀ : ℕ) (rank : N+3 ≤ J₀) (B κ : ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀
      (R x).packet.window (128*(w:ℝ)) B κ) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let transition := fun k => (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun l => (site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (transition k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price := materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
    let J := N+2
    let Dₜ := fun m : Fin (q+1) => price m.val
    let density := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
    let Dₙ := fun m => (1+mass*|density m|)*nativeMaterialCoefficientPrice n count (J+1) 0
      (ampFee (J+1)) mass joint rate value positive
    let amp := ampFee (J+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m + ‖integerFeedbackStressRead tensor‖*Dₙ m
    let A := fun m => |κ * force m|
    let K := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 κ * force m|
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ M₀) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let p := (R i.val).packet.templateRaw (slots i) z a
      ∃ k, γ ≤ inner ℝ (p.2.1 (p.1 k)) u) →
    (∀ i, WeightedJetBound depth d (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) U, U ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice depth d U joint) →
    (∀ t : E₀.registeredSheetIndex R step → ℝ, (∀ j, |t j| ≤ 1) → ∀ i,
      WeightedJetBound depth d (O i) (fun z => ∑ j, t j • (seed j).chartRead i z) initial) →
    (∀ m, 0 ≤ A m) ∧ (∀ m, 0 ≤ K m) ∧
    ∀ j m i, (∀ y ∈ O i,
        ‖(P j m i).field ((site.chart (owner i.val)).symm y)‖ ≤ A m / (d:ℝ)^m.val) ∧
      ForcingJet (N+2) d (O i) (O i)
        (fderiv ℝ ((P j m i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
        (K m / (d:ℝ)^(m.val+1)) := by
  classical
  intro O transition ampFee sheet tensorFee reader price J Dₜ density Dₙ amp force A K
  intro angular masses full «hull» ordinary gaussian tested
  refine ⟨fun _ => abs_nonneg _,fun _ => abs_nonneg _,?_⟩
  intro j m i
  have one : (d:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have start (o : ↥E₀.labels) : WeightedJetBound depth d (O o)
      (((seed j).registeredSignedStage R E₀ order 0).chartRead o) initial := by
    rw [(seed j).registered_signed_zero R E₀ order]
    let t := fun l : E₀.registeredSheetIndex R step => if l = j then (1:ℝ) else 0
    have ht : ∀ l, |t l| ≤ 1 := by intro l; dsimp only [t]; split <;> simp
    have eq : (fun z => ∑ l, t l • (seed l).chartRead o z) = (seed j).chartRead o := by
      funext z
      rw [Finset.sum_eq_single j]
      · simp [t]
      · intro l _ hlj
        simp [t,hlj]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [← eq]
    exact tested t ht o
  have jets := (seed j).registered_signed_source_jets R E₀ order depth initial w d within one
    bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow
    m₀ slots number cut damping angular masses full «hull» ordinary gaussian start
  have size : (R i.val).packet.count ≤ count := by
    have eq := Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have le : J+1 ≤ depth-m.val := by dsimp only [J]; omega
  obtain ⟨source,ds⟩ := jets m.val (by omega) i
  have primary := (seed j).registered_signed_primary R E₀ order m.val (J+1) i count size
    (cut i) rate value positive (damping i) w d within one bumps mass |density m| joint mpos
    (abs_nonneg _) (angular i) (masses i) (by
      intro a
      have paid := ds a
      exact ⟨abs_nonneg _,fun k hk z hz =>
        (paid.2 k (hk.trans le) z hz).trans (le_abs_self _)⟩) (by
      intro U sub
      unfold MaterialHaarRoom.JointCoefficientPrice
      intro Θ B₀ k l coeff germ b
      have paid := gaussian i U sub k l coeff germ b
      exact ⟨paid.1,fun r hr => paid.2 r (hr.trans (le.trans (Nat.sub_le _ _)))⟩)
  have thin : (d:ℝ) ≤ 2*(128*(w:ℝ)) := by linarith only [within,w.property]
  have inv : 0 ≤ κ := (norm_nonneg _).trans ((rows i.val).section_at
    ((R i.val).subset (Metric.mem_ball_self (R i.val).positive))).2
  obtain ⟨row,_,frame⟩ := (rows i.val).2 d thin (R i.val).active (R i.val).subset
  have metricPrice (z) (hz : z ∈ (R i.val).active) :
      FullMetricRowJetPrice metric 0 κ ((R i.val).normal.row z) := by
    obtain ⟨onto,right,bound,all⟩ := (rows i.val).1 z ((R i.val).subset hz)
    exact ⟨onto,right,bound,fun k hk => all k (hk.trans (Nat.zero_le _))⟩
  obtain ⟨valueAt,speed⟩ := ((seed j).registeredSignedStage R E₀ order m.val).registered_signed_native
    R E₀ order q J (P j m) (germs j m) i m d w within bumps site.smallScale B κ (Dₜ m) (Dₙ m)
    inv ⟨row.1,fun k hk => row.2 k (hk.trans rank)⟩
    ⟨frame.1,fun k hk => frame.2 k (hk.trans rank)⟩ metricPrice
    ⟨source.1,fun k hk => source.2 k (hk.trans le)⟩ primary
  constructor
  · intro y hy
    exact (valueAt y hy).trans (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg d.property.le _))
  · apply speed.increase
    apply div_le_div_of_nonneg_right _ (pow_nonneg d.property.le _)
    dsimp only [K,force,originalMeanGeometryFee]
    rw [← mul_assoc]
    exact le_abs_self _

#print axioms ReachedGaussianPartition.registered_joint_motion_native

-- The three coefficients load, stress, primary are
--   (2:ℝ)^(J+1)*(2^(J+1)*amp*amp), ‖integerFeedbackStressRead tensor‖,
--   nativeMaterialCoefficientPrice n count (J+1) 0 (ampFee (J+1)) mass joint rate value positive.
-- The two readers are κ and originalMeanGeometryFee (h:=h) tensor J B 2 κ.
private theorem registered_motion_factor {scale x bound : ℝ} (mass slot : ℝ)
    (hs : 1 ≤ scale) (hx : |x| ≤ scale*bound) :
    |slot*(1+mass*x)| ≤ scale * (|slot| * (1+|mass|*bound)) := by
  rw [abs_mul,mul_left_comm scale]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg slot)
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul,mul_add scale,mul_one,mul_left_comm scale]
  exact add_le_add hs (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

/-- The unit price bounds the actual history and its density simultaneously.
No lower bound on the initial price beyond nonnegativity is needed. -/
theorem registered_joint_motion_history (depth : ℕ) (mass reader : ℝ)
    (sheet : ℕ → ℝ) (slot : ℕ → ℕ → ℝ) {scale initial : ℝ}
    (hs : 1 ≤ scale) (nn : 0 ≤ initial) (fit : initial ≤ scale) :
    let actual := materialFeedbackPrice initial mass reader sheet slot 0 depth
    let unit := materialFeedbackPrice 1 |mass| |reader| (fun k => |sheet k|)
      (fun k b => |slot k b|) 0 depth
    ∀ k, |actual k| ≤ scale * unit k ∧
      |sheet (depth-k) * max ‖(0:ℝ)‖ (actual k)| ≤
        scale * (|sheet (depth-k)| * max ‖(0:ℝ)‖ (unit k)) := by
  intro actual unit
  have dens (k : ℕ) (h : |actual k| ≤ scale * unit k) :
      |sheet (depth-k) * max ‖(0:ℝ)‖ (actual k)| ≤
        scale * (|sheet (depth-k)| * max ‖(0:ℝ)‖ (unit k)) := by
    have non : 0 ≤ max ‖(0:ℝ)‖ (actual k) := (norm_nonneg _).trans (le_max_left _ _)
    rw [abs_mul,abs_of_nonneg non,mul_left_comm scale]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [mul_max_of_nonneg _ _ (zero_le_one.trans hs),norm_zero,mul_zero]
    exact max_le_max le_rfl ((le_abs_self _).trans h)
  have paid (k : ℕ) : |actual k| ≤ scale * unit k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        simpa only [actual,unit,materialFeedbackPrice_zero,abs_of_nonneg nn,mul_one] using fit
      | succ j =>
        dsimp only [actual,unit]
        rw [materialFeedbackPrice_succ,materialFeedbackPrice_succ,abs_mul,mul_left_comm scale]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg reader)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro b _
        have earlier : j+1-(b.val+1) < j+1 := by omega
        exact registered_motion_factor mass (slot (depth-(j+1)) (b.val+1)) hs
          (dens _ (ih _ earlier))
  exact fun k => ⟨paid k,dens k (paid k)⟩

#print axioms registered_joint_motion_history

/-- A finite common cap depending only on the fixed price data.
The packet width and the selected grid do not enter this expression. -/
def registeredJointMotionCap (depth q : ℕ) (mass reader : ℝ)
    (sheet : ℕ → ℝ) (slot : ℕ → ℕ → ℝ) (load stress primary κ geometry C₀ : ℝ) : ℝ :=
  let unit := materialFeedbackPrice 1 |mass| |reader| (fun k => |sheet k|)
    (fun k b => |slot k b|) 0 depth
  let dens := fun m : Fin (q+1) => |sheet (depth-m.val)| * max ‖(0:ℝ)‖ (unit m.val)
  let force := fun m : Fin (q+1) => |load| * unit m.val +
    |stress| * (|primary| * (1+|mass| * dens m))
  max 1 C₀ * ∑ m : Fin (q+1), max |κ| |geometry| * |force m|

theorem registered_joint_motion_cap_nonneg (depth q : ℕ) (mass reader : ℝ)
    (sheet : ℕ → ℝ) (slot : ℕ → ℕ → ℝ) (load stress primary κ geometry C₀ : ℝ) :
    0 ≤ registeredJointMotionCap depth q mass reader sheet slot load stress primary κ geometry C₀ := by
  unfold registeredJointMotionCap
  exact mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (abs_nonneg _))

/-- Sum the original displacement and speed prices with one overall gain.
The additive one in the local primary price is absorbed at the same scale. -/
theorem registered_joint_motion_gain (depth q : ℕ) (mass reader : ℝ)
    (sheet : ℕ → ℝ) (slot : ℕ → ℕ → ℝ) (load stress primary κ geometry C₀ : ℝ)
    {gain initial : ℝ} (hg : 1 ≤ gain) (nn : 0 ≤ initial) (fit : initial ≤ gain*C₀) :
    let price := materialFeedbackPrice initial mass reader sheet slot 0 depth
    let density := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
    let force := fun m : Fin (q+1) =>
      load*price m.val + stress*((1+mass*|density m|)*primary)
    let A := fun m => |κ * force m|
    let K := fun m => |geometry * force m|
    let C := registeredJointMotionCap depth q mass reader sheet slot load stress primary κ geometry C₀
    (∑ m, A m) ≤ gain*C ∧ (∑ m, K m) ≤ gain*C := by
  intro price density force A K C
  let scale := gain * max 1 C₀
  have hs : 1 ≤ scale := one_le_mul_of_one_le_of_one_le hg (le_max_left _ _)
  have fit' : initial ≤ scale :=
    fit.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hg))
  let unit := materialFeedbackPrice 1 |mass| |reader| (fun k => |sheet k|)
    (fun k b => |slot k b|) 0 depth
  let dens := fun m : Fin (q+1) => |sheet (depth-m.val)| * max ‖(0:ℝ)‖ (unit m.val)
  let fixed := fun m : Fin (q+1) => |load| * unit m.val +
    |stress| * (|primary| * (1+|mass| * dens m))
  have history := registered_joint_motion_history depth mass reader sheet slot hs nn fit'
  have bound (m : Fin (q+1)) : |force m| ≤ scale * fixed m := by
    have base : |primary * (1 + mass*|density m|)| ≤
        scale * (|primary| * (1+|mass| * dens m)) := by
      apply registered_motion_factor mass primary hs
      rw [abs_abs]
      exact (history m.val).2
    dsimp only [force,fixed]
    rw [mul_add scale]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,mul_left_comm scale]
      exact mul_le_mul_of_nonneg_left (history m.val).1 (abs_nonneg _)
    · rw [abs_mul,mul_comm _ primary,mul_left_comm scale]
      exact mul_le_mul_of_nonneg_left base (abs_nonneg _)
  let W := max |κ| |geometry|
  have wn : 0 ≤ W := (abs_nonneg _).trans (le_max_left _ _)
  have total (z : ℝ) (hz : |z| ≤ W) : (∑ m, |z * force m|) ≤ gain*C := by
    change _ ≤ gain * (max 1 C₀ * ∑ m, W * |fixed m|)
    rw [← mul_assoc gain,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    change |z * force m| ≤ scale * (W * |fixed m|)
    rw [abs_mul,mul_left_comm scale]
    exact mul_le_mul hz ((bound m).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hs))) (abs_nonneg _) wn
  exact ⟨total κ (le_max_left _ _),total geometry (le_max_right _ _)⟩

#print axioms registered_joint_motion_cap_nonneg
#print axioms registered_joint_motion_gain

/-- The common displacement and speed price is fixed by the atlas, the
purchased material and the unit initial estimate, before choosing the state. -/
def registeredJointMotionPrice (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (depth q N count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (hγ : 0 < γ) (B κ C₀ : ℝ) : ℝ :=
  let transition := fun k => (compact_material_native_transition_price atlas.chart
      atlas.smoothChart geometry.window (fun l => (geometry.closed l).isCompact) geometry.inside (k+1)).choose
  let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
  let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
  let tensorFee := fun k b => materialTensorPullbackPrice k (transition k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
  let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
  let J := N+2
  let amp := ampFee (J+1)
  registeredJointMotionCap depth q mass reader sheet tensorFee
    ((2:ℝ)^(J+1)*(2^(J+1)*amp*amp)) ‖integerFeedbackStressRead tensor‖
    (nativeMaterialCoefficientPrice n count (J+1) 0 amp mass joint rate value positive)
    κ (originalMeanGeometryFee (h:=h) tensor J B 2 κ) (max C₀ 0)

/-- The normal chart price uses the very windows entering the native prices. -/
def registeredJointMotionThreshold (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (stage depth q N count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (hγ : 0 < γ) (B κ C₀ : ℝ) : Pos :=
  let chart := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside (N+2)) (N+2)
  let C := registeredJointMotionPrice h tensor atlas geometry depth q N count
    rate value mass joint M₀ γ slow positive hγ B κ C₀
  let buy := exists_registered_fourth_signed_motion_sums (n:=n) (M:=M) (L:=L)
    stage N count chart C C
  ⟨buy.choose,buy.choose_spec.1⟩

#print axioms registeredJointMotionPrice
#print axioms registeredJointMotionThreshold

set_option maxHeartbeats 35000000 in
/-- Price the simultaneous fourth correction directly from the test on the
actual signed sources. The threshold has no dependence on the selected grid,
the partition, the placements or the amplitude. -/
theorem ReachedGaussianPartition.registered_joint_motion_paid
    (order depth q N : ℕ) (deep : q+N+3 ≤ depth) (initial : ℝ) (step : Pos)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (w d : Pos) (within : (d:ℝ) ≤ w) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (P : E₀.registeredSheetIndex R step → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (germs : ∀ j m, E₀.PlacedMaterialGerms R order 1 0
      ((seed j).registeredSignedStage R E₀ order m.val).tensorField (P j m))
    (J₀ : ℕ) (rank : N+3 ≤ J₀) (B κ : ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀
      (R x).packet.window (128*(w:ℝ)) B κ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (supp : ∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i))
    (u : E₀.registeredSheetIndex R step → ℝ) {η : ℝ} (small : η < 1/2)
    (pos : ∀ i, 0 < u i) (close : ∀ i, |u i - 1| ≤ η/(1-η))
    (C₀ : ℝ) (entry : site.amplitude ≤
      (registeredJointMotionThreshold h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
        stage depth q N count rate value mass joint M₀ γ slow positive hγ B κ C₀ : ℝ))
    (width : secondaryAmplitude site.amplitude ^ blockExponent stage = site.δ)
    (packet : (d:ℝ) = Real.sqrt site.δ)
    (fit : initial ≤ (site.amplitude^blockExponent stage)^(-3:ℝ)*
      site.amplitude^(-(blockExponent stage/32))*C₀) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P j m)))
    let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ M₀) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let p := (R i.val).packet.templateRaw (slots i) z a
      ∃ k, γ ≤ inner ℝ (p.2.1 (p.1 k)) u) →
    (∀ i, WeightedJetBound depth d (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) U, U ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice depth d U joint) →
    (∀ t : E₀.registeredSheetIndex R step → ℝ, (∀ j, |t j| ≤ 1) → ∀ i,
      WeightedJetBound depth d (O i) (fun z => ∑ j, t j • (seed j).chartRead i z) initial) →
    ∀ o z, z ∈ site.obs o → ∀ old : X → Y,
      meanObservationPrice old z N site.δ ≤
        (1/2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) →
      meanObservationPrice old z N site.δ +
        meanObservationPrice (combined.field ∘ ((site.chart o).symm : X → M)) z N site.δ ≤
        3*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
  classical
  intro O normal combined angular masses full «hull» ordinary gaussian tested o z hz old bought
  let gain := (site.amplitude^blockExponent stage)^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
  have hg : 1 ≤ gain := by
    have he := blockExponent_pos stage
    dsimp only [gain]
    rw [←Real.rpow_mul site.positive.le,←Real.rpow_add site.positive]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show blockExponent stage*(-3:ℝ) + -(blockExponent stage/32) ≤ 0 by linarith only [he])
  let invoice := max initial 0
  have nn : 0 ≤ invoice := le_max_right _ _
  have fit' : invoice ≤ gain * max C₀ 0 :=
    max_le (fit.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hg)))
      (mul_nonneg (zero_le_one.trans hg) (le_max_right _ _))
  have start (t : E₀.registeredSheetIndex R step → ℝ) (ht : ∀ j, |t j| ≤ 1) (i : ↥E₀.labels) :
      WeightedJetBound depth d (O i) (fun y => ∑ j, t j • (seed j).chartRead i y) invoice :=
    ⟨nn,fun k hk y hy => ((tested t ht i).2 k hk y hy).trans (le_max_left _ _)⟩
  obtain ⟨nnA,nnK,native⟩ := E₀.registered_joint_motion_native R order depth q N deep invoice
    step seed w d within bumps count rate value mass joint M₀ γ slow positive mpos hγ oneSlow
    m₀ slots number cut damping P germs J₀ rank B κ rows angular masses full «hull» ordinary gaussian start
  let transition := fun k => (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun l => (site.closed l).isCompact) site.inside (k+1)).choose
  let ampFee := fun k => materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
  let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
  let tensorFee := fun k b => materialTensorPullbackPrice k (transition k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
  let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
  let price := materialFeedbackPrice invoice mass reader sheet tensorFee 0 depth
  let J := N+2
  let Dₜ := fun m : Fin (q+1) => price m.val
  let density := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
  let Dₙ := fun m => (1+mass*|density m|)*nativeMaterialCoefficientPrice n count (J+1) 0
      (ampFee (J+1)) mass joint rate value positive
  let amp := ampFee (J+1)
  let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m + ‖integerFeedbackStressRead tensor‖*Dₙ m
  let A := fun m => |κ * force m|
  let K := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 κ * force m|
  let C := registeredJointMotionPrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
    depth q N count rate value mass joint M₀ γ slow positive hγ B κ C₀
  have sums : (∑ m, A m) ≤ gain*C ∧ (∑ m, K m) ≤ gain*C :=
    registered_joint_motion_gain depth q mass reader sheet tensorFee
      ((2:ℝ)^(J+1)*(2^(J+1)*amp*amp)) ‖integerFeedbackStressRead tensor‖
      (nativeMaterialCoefficientPrice n count (J+1) 0 amp mass joint rate value positive)
      κ (originalMeanGeometryFee (h:=h) tensor J B 2 κ) (max C₀ 0) hg nn fit'
  have paid := (exists_registered_fourth_signed_motion_sums (n:=n) (M:=M) (L:=L)
    stage N count (normalMeanChartPrice site (N+2)) C C).choose_spec.2 site entry width
      q A K η small sums.1 sums.2
  have size (i : ↥E₀.labels) : (R i.val).packet.count ≤ count := by
    have eq := Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have one : (d:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have wide : site.δ ≤ (d:ℝ) := by
    have sq : (d:ℝ)^2 = site.δ := by
      rw [packet]
      exact Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
    rw [←sq,pow_two]
    exact mul_le_of_le_one_right d.property.le one
  refine E₀.registered_fourth_signed_motion_total R order q N par step d w spacing one bumps
    count size seed off P supp germs A K nnA nnK native u small pos close o z hz old
    ((1/2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ))
    (3*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)) wide bought ?_
  rw [←packet] at paid
  exact paid

#print axioms ReachedGaussianPartition.registered_joint_motion_paid

set_option maxHeartbeats 54000000 in
/-- Use the original angular packets and the purchased joint grid on the
fourth exit. The signed correction and its motion use the same placements
for every subsequent choice of waves. -/
theorem ReachedGaussianPartition.registered_joint_fourth_mean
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
    ∀ (u : E₀.registeredSheetIndex R step → ℝ) (η : ℝ), η < 1/2 →
    (∀ i, 0 < u i) → (∀ i, |u i - 1| ≤ η/(1-η)) →
    ∀ fields : E₀.registeredSheetIndex R step → Fin (p+1) → ↥E₀.labels → QuarticMeanField n M,
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage R E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (p+1) =>
      registeredSignedMeanScale (d^m.val) (finiteNormalMean Finset.univ (fields j m)))
    let Q := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let residual := fun (o : L) (y : X) =>
      let ob := base.chart o
      ∑ j, u j • ∑ m : Fin (p+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (p-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution R E₀ order 1 l 0 i).val y)
    (∀ j m i, tsupport (fields j m i).field ⊆ tsupport (E₀.amplitude R i)) →
    (∀ j (m : Fin (p+1)), E₀.PlacedMaterialGerms R order 1 0 (history j m.val).tensorField (fields j m)) →
    (∀ o : L, let ob := base.chart o
      let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
      let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms prim).val
      let strain := chartTensorField ob (linearStrain (I:=IM) base.σ base.reference Q.field)
      EqOn (changed - original + strain) (residual o) ob.target) →
    (∀ o, registeredWindowCost N ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
      (base.obs o) (residual o) ≤ a^(1/8:ℝ)) →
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
  intro W₀ roomAt src ρ locatedAt located re im u η tiny upos close fields
  intro I₀ loc c strength column history weight normal Q fresh residual supp germs identity window
  have hg : 1 ≤ gain := (registered_fourth_charges par base.positive base.small degree).1
  have plen : p ≤ J := by dsimp only [J]; omega
  obtain ⟨deep,rank⟩ := registered_joint_signed_orders n stage N
  obtain ⟨m,keys,number,cut,damping,lawBound,masses,full,«hull»,ordinary,gaussian,wide⟩ :=
    E₀.registered_joint_signed_inputs R order J J count le_rfl w s within
      mass joint rate value cap γ slow rooms raw
  have density := E₀.registered_joint_signed_density R order p J _ count plen
    (fourthExitSlope_order n stage N).1 w bumps rate value mass joint cap γ slow gain
    hr mpos hγ oneSlow hg m keys number (fun i => (raw i.val).1) rooms full «hull» wide
    bill cheap paid smooth
  have start := E₀.registered_joint_signed_start_at R order p J H₀ sheets rank step w s
    atoms prim repaired mass gain budget mpos prices (registeredJointSignedRadius p mass gain prices)
    le_rfl lawBound masses density gridBuy
  have tested := E₀.registered_joint_history_initial R order step atoms prim repaired J w s
    bumps (within.trans bumps.choose_spec.1) (room gain) start
  have packet : d = Real.sqrt base.δ := congrArg Real.sqrt width
  have held : locatedAt d := by rw [packet]; exact located
  have off := E₀.registered_joint_column_off R order p scalar par step atoms repaired admitted
    src ρ held re im
  have scale : initial gain = gain * initial 1 :=
    (registered_joint_signed_unit (n:=n) p sheets mass gain budget prices
      (zero_le_one.trans mpos) (zero_le_one.trans hg) ‖integerFeedbackStressRead tensor‖
      (physicalMaterialOverlap (n:=n) M L:ℝ) pull 0).1
  have motion := E₀.registered_joint_motion_paid R order J p N deep (initial gain) step
    column w s within bumps count rate value mass joint cap (γ/2) slow hr mpos (half_pos hγ) oneSlow
    m keys number cut damping fields germs J (by dsimp only [J]; omega) B K rows par rfl off supp
    u tiny upos close (initial 1) gate width packet scale.le lawBound masses full «hull» ordinary gaussian tested
  let angular := (1/2:ℝ)*a^(1/8:ℝ)
  have angle := E₀.registered_fourth_paid_angle R par order N deg count degree mass joint rate
    value cap γ slow hr hγ B K mpos oneSlow radius cost coord nn radius_eq oneCoord inside
    entry early bumps within admitted counts rooms raw bill cheap paid smooth arity layout
    frozen coordinates slots packets
  have small : angular+a^(1/8:ℝ) ≤ (3/2:ℝ)*a^(1/8:ℝ) := by
    unfold angular
    exact le_of_eq (by ring)
  obtain ⟨left,right,total,grid,travel⟩ := E₀.registered_fourth_paid_grid_reserve_half R par order N
    (deg+1) count degree mass joint rate value cap γ slow hr hγ B K mpos oneSlow width inside
    entry bumps within admitted counts rows rooms raw bill cheap paid smooth angular (a^(1/8:ℝ)) small
  have pay : left+a^(1/8:ℝ)+right ≤ (seed.meanError 2:ℝ)*a^(1/8:ℝ) := by
    rw [err]
    exact total
  refine ReachedGaussianPartition.registered_secondary_fourth_mean_from_upgrade
    base phase wave U V Z R E₀ stage N order p p seed scalar par.secondary (x:=e) (h₀:=h₀)
    (Or.inl rfl) width step angular left right (a^(1/8:ℝ)) pay uLabel atoms repaired u fields
    grid prior angle supp germs identity window ?_
  intro o z hz
  rw [mov]
  exact motion o z hz _ (travel o z hz)

#print axioms ReachedGaussianPartition.registered_joint_fourth_mean

end AggregateSignedHistory

end ObserverNodePrices
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
