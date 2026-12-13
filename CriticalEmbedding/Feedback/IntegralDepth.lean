import CriticalEmbedding.Feedback.KernelIntegral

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

theorem registered_integral_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J N : ℕ} {O : Set X} {w : Pos} {f : X → V} {A : ℝ}
    (low : J ≤ N) (paid : ForcingJet N w O O f A) : ForcingJet J w O O f A :=
  ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
    fun k hk => paid.budget.2.2 k (hk.trans low)⟩

theorem registered_integral_reduce {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J N : ℕ} {w v : Pos} {Z : Set V} {f : V → W} {A : ℝ}
    (low : J ≤ N) (small : (v:ℝ) ≤ w) (paid : WeightedJetBound N w Z f A) :
    WeightedJetBound J v Z f A := by
  refine ⟨paid.1,?_⟩
  intro k hk z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le small k)
    (norm_nonneg _)).trans (paid.2 k (hk.trans low) z hz)

#print axioms registered_integral_budget
#print axioms registered_integral_depth_cost
#print axioms registered_integral_depth_schedule

set_option maxHeartbeats 16000000 in
/-- The initial mass is the original strength. Ratio powers cancel
before any differentiation and require no square root price. -/
theorem ReachedGaussianPartition.registered_integral_initial_mass
    (order p J budget : ℕ) (enough : J+p ≤ budget) (scalar demandFee : ℝ)
    (d : Pos) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let depth := J+p
    let initial := ‖integerFeedbackStressRead tensor‖*demandFee
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee scalar depth
    let fees := fun k : Fin (p+1) => sheet (depth-k.val)*max ‖scalar‖ (price k.val)
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →
    (∀ i, O i ⊆ site.obs (owner i.val)) →
    (∀ o, ForcingJet budget v (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) demandFee) →
    ∀ i : ↥E₀.labels, ∀ a, ForcingJet J v (O i) (O i)
      (E₀.actualStrength R order p scalar i a d) (∑ k, fees k) := by
  intro O A ampFee sheet tensorFee reader depth initial price fees narrow
    angular masses full «hull» ordinary gaussian observed demand i a
  let stages := E₀.sharedTargets R order scalar
  have initialJet := E₀.initial_from_physical_demand R order budget scalar v demandFee observed demand
  have ordinary' (i) : WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    registered_integral_reduce enough within (ordinary i)
  have gaussian' (i : ↥E₀.labels) (K) (hk : K ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice depth v K joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Z j n₀ coeff germ l
    exact registered_integral_reduce enough within (gaussian i K hk j n₀ coeff germ l)
  have all := E₀.paid_shared_source_jets R order depth scalar initial w v within one bumps
    site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number
    cut damping angular masses full «hull» ordinary' gaussian'
    (fun l => registered_integral_reduce enough le_rfl (initialJet l))
  let f := fun k : Fin (p+1) => (stages k.val).densityRead R E₀ order k.val scalar i a
  let op := (E₀.equation R i).openDomain
  have each (k : Fin (p+1)) : ForcingJet J v (O i) (O i)
      (fun z => (d:ℝ)^k.val * f k z) (fees k) := by
    have le : J ≤ depth-k.val := by dsimp only [depth]; omega
    have reg : ContDiffOn ℝ ∞ (fun z => (v:ℝ)^k.val • f k z) (O i) :=
      (((stages k.val).densityRead_spec R E₀ order k.val scalar i a).1.const_smul _).contDiffOn
    have paid : ForcingJet J v (O i) (O i) (fun z => (v:ℝ)^k.val • f k z) (fees k) :=
      ⟨reg,reg.of_le (by simp),registered_integral_reduce le le_rfl
        ((all k.val (by dsimp only [depth]; omega) i).2 a)⟩
    let c := ((d:ℝ)/(v:ℝ))^k.val
    have nn : 0 ≤ c := pow_nonneg (div_nonneg d.property.le v.property.le) _
    have cap : c ≤ 1 := pow_le_one₀ (div_nonneg d.property.le v.property.le)
      ((div_le_one v.property).mpr narrow)
    have part := ForcingJet.scale op Subset.rfl c paid
    rw [abs_of_nonneg nn] at part
    refine ForcingJet.congr op Subset.rfl
      (part.increase (mul_le_of_le_one_left paid.budget.2.1 cap)) ?_
    intro z _
    change (d:ℝ)^k.val * f k z = ((d:ℝ)/(v:ℝ))^k.val * ((v:ℝ)^k.val * f k z)
    rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ v.property.ne')]
  exact ForcingJet.sum op Subset.rfl Finset.univ
    (fun (k : Fin (p+1)) z => (d:ℝ)^k.val * f k z) fees (fun k _ => each k)

#print axioms ReachedGaussianPartition.registered_integral_initial_mass

set_option maxHeartbeats 26000000 in
/-- A new mass uses the preceding coefficient vector on exactly the
same index set. Its value equation and all its derivatives are obtained
together. Only the preceding owner sums are differentiated. -/
theorem ReachedGaussianPartition.registered_integral_next_mass
    (order q J budget t : ℕ) (enough : J+q ≤ budget)
    (step d : Pos) (initial : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (B : E₀.registeredSheetIndex R step → ℝ) (floor : ∀ j, 0 < B j)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let depth := J+q
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
    let fees := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    let field := fun j m (i : I₀) => row j m i.1 (loc i).1
    let den := fun j m i => field j m i (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    let term := fun k : ℕ => ((registeredNeumannRow B response)^k) (fun _ => 1)
    let nextMass := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : X) =>
      (d:ℝ)^2 * ∑ m : Fin (q+1), (d:ℝ)^m.val * ∑ j, term t j * row j m.val i a z
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →
    (∀ i, WeightedJetBound depth v (O i)
      (fun z => ∑ j, term t j • (seed j).chartRead i z) initial) →
    (∀ i, term (t+1) i * B i = nextMass i.1 (loc i).1 (c i)) ∧
    ∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
      ∀ a, ForcingJet J v (O i) (O i) (nextMass i a) ((d:ℝ)^2 * ∑ m, fees m) := by
  intro O A ampFee sheet tensorFee reader depth price fees I₀ loc c row field den response term
    nextMass narrow angular masses full «hull» ordinary gaussian prior
  have ordinary' (i) : WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    registered_integral_reduce enough within (ordinary i)
  have gaussian' (i : ↥E₀.labels) (K) (hk : K ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice depth v K joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Z j n₀ coeff germ l
    exact registered_integral_reduce enough within (gaussian i K hk j n₀ coeff germ l)
  have jets := E₀.registered_history_price R seed (term t) order depth initial w v within one bumps
    site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number
    cut damping angular masses full «hull» ordinary' gaussian' prior
  have each (i : I₀) : term (t+1) i * B i = nextMass i.1 (loc i).1 (c i) ∧
      ForcingJet J v (O i.1) (O i.1) (nextMass i.1 (loc i).1) ((d:ℝ)^2 * ∑ m, fees m) := by
    obtain ⟨eq,buy⟩ := registered_neumann_mass_jet q J t d v narrow B floor c field (fun _ => 1)
      i (O i.1) (E₀.equation R i.1).openDomain fees
    refine ⟨eq,buy ?_⟩
    intro m
    have enough' : J ≤ depth-m.val := by dsimp only [depth]; omega
    exact registered_integral_lower enough'
      ((jets m.val (by dsimp only [depth]; omega) i.1).2 (loc i).1)
  refine ⟨fun i => (each i).1,?_⟩
  intro i present a
  obtain ⟨j⟩ := present
  let e := Fintype.equivFin (E₀.chargedGridIndex R i step)
  have atSlot : ForcingJet J v (O i) (O i) (nextMass i (e.symm (e (a,j.2))).1)
      ((d:ℝ)^2 * ∑ m, fees m) := (each ⟨i,e (a,j.2)⟩).2
  rwa [e.symm_apply_apply] at atSlot

#print axioms ReachedGaussianPartition.registered_integral_next_mass

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_integral_next_mass_unit
    (order q J budget t : ℕ) (enough : J+q ≤ budget)
    (step d : Pos) (initial : ℝ) (ip : 0 < initial)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (B : E₀.registeredSheetIndex R step → ℝ) (floor : ∀ j, 0 < B j)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let depth := J+q
    let price:=materialFeedbackPrice 1 mass reader sheet tensorFee 0 depth
    let fees := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    let field := fun j m (i : I₀) => row j m i.1 (loc i).1
    let den := fun j m i => field j m i (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    let term := fun k : ℕ => ((registeredNeumannRow B response)^k) (fun _ => 1)
    let nextMass := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : X) =>
      (d:ℝ)^2 * ∑ m : Fin (q+1), (d:ℝ)^m.val * ∑ j, term t j * row j m.val i a z
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →
    (∀ i, WeightedJetBound depth v (O i)
      (fun z => ∑ j, term t j • (seed j).chartRead i z) initial) →
    (∀ i, term (t+1) i * B i = nextMass i.1 (loc i).1 (c i)) ∧
    ∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
      ∀ a, ForcingJet J v (O i) (O i) (nextMass i a) ((d:ℝ)^2 * ∑ m, initial*fees m) := by
  intro O A ampFee sheet tensorFee reader depth price fees I₀ loc c row field den response term
    nextMass narrow angular masses full «hull» ordinary gaussian prior
  have ordinary' (i) : WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    registered_integral_reduce enough within (ordinary i)
  have gaussian' (i : ↥E₀.labels) (K) (hk : K ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice depth v K joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Z j n₀ coeff germ l
    exact registered_integral_reduce enough within (gaussian i K hk j n₀ coeff germ l)
  let normalized := fun j => initial⁻¹ * term t j
  have input (i) : WeightedJetBound depth v (O i)
      (fun z => ∑ j, normalized j • (seed j).chartRead i z) 1 := by
    let total := fun z => ∑ j, term t j • (seed j).chartRead i z
    have sm : ContDiff ℝ ∞ total :=
      ContDiff.sum (s:=Finset.univ) (fun j _ => ((seed j).smooth i).const_smul _)
    have eq : (fun z => ∑ j, normalized j • (seed j).chartRead i z) = initial⁻¹ • total := by
      funext z
      simp only [Pi.smul_apply,normalized,total,Finset.smul_sum,mul_smul]
    rw [eq]
    refine ⟨zero_le_one,?_⟩
    intro k hk z hz
    have reg : ContDiffAt ℝ k total z := sm.contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ip),
      mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ((prior i).2 k hk z hz) (inv_pos.mpr ip).le).trans_eq
      (inv_mul_cancel₀ ip.ne')
  have jets := E₀.registered_history_price R seed normalized order depth 1 w v within one bumps
    site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number
    cut damping angular masses full «hull» ordinary' gaussian' input
  have each (i : I₀) : term (t+1) i * B i = nextMass i.1 (loc i).1 (c i) ∧
      ForcingJet J v (O i.1) (O i.1) (nextMass i.1 (loc i).1) ((d:ℝ)^2 * ∑ m, initial*fees m) := by
    obtain ⟨eq,buy⟩ := registered_neumann_mass_jet q J t d v narrow B floor c field (fun _ => 1)
      i (O i.1) (E₀.equation R i.1).openDomain (fun m => initial*fees m)
    refine ⟨eq,buy ?_⟩
    intro m
    have enough' : J ≤ depth-m.val := by dsimp only [depth]; omega
    have jet := registered_integral_lower enough'
      ((jets m.val (by dsimp only [depth]; omega) i.1).2 (loc i).1)
    have back := ForcingJet.scale (E₀.equation R i.1).openDomain Subset.rfl initial jet
    rw [abs_of_pos ip] at back
    refine ForcingJet.congr (E₀.equation R i.1).openDomain Subset.rfl back ?_
    intro z _
    simp only [Pi.smul_apply,smul_eq_mul,normalized,field,row]
    rw [mul_left_comm initial]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ ip.ne',one_mul]
  refine ⟨fun i => (each i).1,?_⟩
  intro i present a
  obtain ⟨j⟩ := present
  let e := Fintype.equivFin (E₀.chargedGridIndex R i step)
  have atSlot : ForcingJet J v (O i) (O i) (nextMass i (e.symm (e (a,j.2))).1)
      ((d:ℝ)^2 * ∑ m, initial*fees m) := (each ⟨i,e (a,j.2)⟩).2
  rwa [e.symm_apply_apply] at atSlot


/-- A fixed column normalization pays the affine part of the history
price once. The physical factor d² then occurs at every iteration. -/
def registeredIteratePrice (initial : ℝ) (charge nextFee : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1+|initial|
  | k+1 => (registeredIteratePrice initial charge nextFee k * charge k) * (1+|nextFee k|)

private theorem iterate_price_pos (initial : ℝ) (charge nextFee : ℕ → ℝ) (cp : ∀ k, 0 < charge k)
    (k : ℕ) : 0 < registeredIteratePrice initial charge nextFee k := by
  induction k with
  | zero => simp only [registeredIteratePrice]; positivity
  | succ k ih =>
    rw [registeredIteratePrice]
    exact mul_pos (mul_pos ih (cp k)) (by positivity)

theorem registered_iterate_positive
    (order p J : ℕ) (C : ℝ) (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) (w d : Pos) (fee : ℕ → ℝ × ℝ)
    (cash : (d:ℝ)/(w:ℝ)*physicalSharedTailPrice p fee ≤ 1/2)
    (source : ∀ k ≤ p, WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z)
      (fee k).2)
    {m₀ : ℕ} (slots : Fin m₀ ≃ Fin (R i.val).packet.count) (nativeWidth : Pos) (unit : ℝ)
    (meanOrder : ℕ)
    (mtj : (R i.val).packet.PhysicalMeanPrice slots site (owner i.val)
      meanOrder nativeWidth C unit (keepFloor:=true))
    (z : (E₀.equation R i).domain) (seen : z.val ∈ site.obs (owner i.val)) :
    0 < E₀.actualStrength R order p C i a d z.val := by
  let f := fun k : ℕ => (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z.val
  have first : 1 ≤ f 0 := by
    let part := materialChartPart (site.chart (owner i.val)) (E₀.part i)
    have primitive := (R i.val).divided_material_price_with_floor part (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order meanOrder nativeWidth C unit mtj
    dsimp only [f]
    rw [((E₀.sharedTargets R order C 0).densityRead_spec R E₀ order 0 C i a).2 z]
    let G := E₀.gaussian R order i
    change 1 ≤ ((E₀.cover R i) z).selected 0 C
      ((E₀.equation R i).readGlobalMeanTensor (E₀.sharedTargets R order C 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order C]
    exact primitive.2.1 z seen a rfl
  have price (s : Fin p) : (w:ℝ)^(s.val+1)*|f (s.val+1)| ≤ (fee (s.val+1)).2 := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (pow_nonneg w.property.le _),f] using
      (source (s.val+1) (Nat.succ_le_of_lt s.isLt)).2 0 (Nat.zero_le _) z.val z.property
  have margin := registered_signed_margin (p:=p) le_rfl fee f d w ((d:ℝ)/(w:ℝ))
    d.property.le w.property price le_rfl cash
  exact lt_of_lt_of_le (by linarith only [first,div_pos d.property w.property]) margin

set_option maxHeartbeats 60000000 in
theorem ReachedGaussianPartition.registered_integral_iterate
    (order p q last t budget : ℕ)
    (fit : registeredIntegralDepth n q last t + p ≤ budget)
    (step d : Pos) (scalar demandFee : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let output := fun k : ℕ => if k = t then last else registeredIntegralDepth n q last (t-(k+1)) + q
    let need := fun k : ℕ => registeredIntegralDepth n q last (t-k)
    let depth := need 0+p
    let initial := ‖integerFeedbackStressRead tensor‖*demandFee
    let price := materialFeedbackPrice initial mass reader sheet tensorFee scalar depth
    let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
    let entry := ∑ j : Fin (p+1), (fees j.val).2
    let nextFee := fun k : ℕ =>
      let lev := need (k+1)+q
      let hist := materialFeedbackPrice 1 mass reader sheet tensorFee 0 lev
      ∑ m : Fin (q+1), sheet (lev-m.val)*max ‖(0:ℝ)‖ (hist m.val)
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 d (c i)
    let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    let field := fun j m (i : I₀) => row j m i.1 (loc i).1
    let den := fun j m i => field j m i (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    let term := fun k : ℕ => ((registeredNeumannRow B response)^k) (fun _ => 1)
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →
    (∀ i, O i ⊆ site.obs (owner i.val)) →
    (∀ o, ForcingJet budget v (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) demandFee) →
    ∀ (nativeWidth : Pos) (unit : ℝ) (meanOrder : ℕ),
    (∀ i : ↥E₀.labels, (R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      meanOrder nativeWidth scalar unit (keepFloor:=true)) →
    (d:ℝ)/(v:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 →
    ∀ charge : ℕ → ℝ, (∀ k, 0 < charge k) →
    (∀ k ≤ t, ∀ (amount : ℝ) (coeff : I₀ → ℝ), 0 < amount →
      (∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
        let idx := Fintype.equivFin (E₀.chargedGridIndex R i step)
        let center := fun j : E₀.chargedGridIndex R i step => physicalLatticeSite (step:ℝ) j.2.val
        let strength := fun j : E₀.chargedGridIndex R i step =>
          E₀.actualStrength R order p scalar i j.1 d (center j)
        ∃ field₀ : Fin (R i.val).packet.count → X → ℝ,
          (∀ j, 0 < strength j) ∧ (∀ j, coeff ⟨i,idx j⟩ * strength j = field₀ j.1 (center j)) ∧
          ∀ a, ForcingJet (need k) v (O i) (O i) (field₀ a) amount) →
      ∀ i, WeightedJetBound (output k) v (O i)
        (fun z => ∑ j, coeff j • (seed j).chartRead i z) (amount * charge k)) →
    let ticket := registeredIteratePrice entry charge nextFee
    (∀ j, 0 < B j) ∧ ∀ k ≤ t, ∀ i, WeightedJetBound (output k) v (O i)
      (fun z => ∑ j, term k j • (seed j).chartRead i z)
        ((((d:ℝ)^2)^k * ticket k) * charge k) := by

  classical
  intro O A ampFee sheet tensorFee reader output need depth initial price fees entry nextFee
    I₀ loc c B row field den response term narrow angular masses full «hull» ordinary gaussian
    observed demand nativeWidth unit meanOrder mtj cash charge cp lift ticket
  have enough : depth ≤ budget := by simpa only [depth,need,Nat.sub_zero] using fit
  have initialJet := E₀.initial_from_physical_demand R order budget scalar v demandFee observed demand
  have ordinary' (i) : WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    registered_integral_reduce enough within (ordinary i)
  have gaussian' (i : ↥E₀.labels) (K) (hk : K ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice depth v K joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Z j n₀ coeff germ l
    exact registered_integral_reduce enough within (gaussian i K hk j n₀ coeff germ l)
  have all := E₀.paid_shared_source_jets R order depth scalar initial w v within one bumps
    site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number
    cut damping angular masses full «hull» ordinary' gaussian'
    (fun l => registered_integral_reduce enough le_rfl (initialJet l))
  have initialMass := E₀.registered_integral_initial_mass R order p (need 0) budget enough scalar
    demandFee d w v within one bumps count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping narrow angular masses full «hull» ordinary gaussian observed demand
  have hit (i : ↥E₀.labels) (j : E₀.chargedGridIndex R i step) :
      0 < E₀.actualStrength R order p scalar i j.1 d (physicalLatticeSite (step:ℝ) j.2.val) := by
    have inside : physicalLatticeSite (step:ℝ) j.2.val ∈ O i :=
      (E₀.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step _).mp j.2.property)
    exact registered_iterate_positive (R:=R) (E₀:=E₀) order p depth scalar i j.1 v d fees cash
      (fun j₀ hj => (all j₀ (hj.trans (Nat.le_add_left _ _)) i).2 j.1)
      (slots i) nativeWidth unit meanOrder (mtj i) ⟨_,inside⟩ (observed i inside)
  have floor (j : I₀) : 0 < B j := hit j.1 (loc j)
  have pos (k : ℕ) : 0 < ((d:ℝ)^2)^k * ticket k :=
    mul_pos (pow_pos (pow_pos d.property 2) k) (iterate_price_pos entry charge nextFee cp k)
  obtain ⟨stepEq,previous,small⟩ := registered_integral_depth_schedule n q last t
  refine ⟨floor,?_⟩
  intro k hk
  induction k with
  | zero =>
    apply lift 0 hk _ (term 0) (pos 0)
    intro i _ idx center strength
    refine ⟨fun a => E₀.actualStrength R order p scalar i a d, hit i,?_,?_⟩
    · intro j
      change (1:ℝ)*strength j = strength j
      exact one_mul _
    · intro a
      apply (initialMass i a).increase
      change entry ≤ ((d:ℝ)^2)^0 * (1+|entry|)
      rw [pow_zero,one_mul]
      linarith only [le_abs_self entry]
  | succ k ih =>
    have prior : ∀ i, WeightedJetBound (need (k+1)+q) v (O i)
        (fun z => ∑ j, term k j • (seed j).chartRead i z) ((((d:ℝ)^2)^k * ticket k) * charge k) := by
      have eq : output k = need (k+1)+q := previous k hk
      rw [← eq]
      exact ih (Nat.le_of_succ_le hk)
    have still : need (k+1)+q ≤ budget := by
      have eq : output k = need (k+1)+q := previous k hk
      have link : need k = output k + (output k+n+1) := stepEq k (Nat.le_of_succ_le hk)
      rw [← eq]
      exact (Nat.le_add_right _ _).trans (link.ge.trans
        ((small k (Nat.le_of_succ_le hk)).trans ((Nat.le_add_right _ _).trans fit)))
    let H := (((d:ℝ)^2)^k * ticket k) * charge k
    have hp : 0 < H := mul_pos (pos k) (cp k)
    obtain ⟨matchNode,jet⟩ := E₀.registered_integral_next_mass_unit R order q (need (k+1))
      budget k still step d H hp seed B floor w v within one bumps count rate value mass joint
      M₀ γ slow positive mpos hγ oneSlow m₀ slots number cut damping narrow angular masses full «hull»
      ordinary gaussian prior
    apply lift (k+1) hk _ (term (k+1)) (pos (k+1))
    intro i live idx center strength
    let field₀ := fun (a : Fin (R i.val).packet.count) (z : X) =>
      (d:ℝ)^2 * ∑ m : Fin (q+1), (d:ℝ)^m.val * ∑ j, term k j * row j m.val i a z
    refine ⟨field₀,hit i,?_,?_⟩
    · intro j
      have same : term (k+1) ⟨i,idx j⟩ * strength (idx.symm (idx j)) =
          field₀ (idx.symm (idx j)).1 (center (idx.symm (idx j))) := matchNode ⟨i,idx j⟩
      rwa [idx.symm_apply_apply] at same
    · intro a
      apply (jet i live a).increase
      rw [← Finset.mul_sum]
      change (d:ℝ)^2 * (H * nextFee k) ≤ ((d:ℝ)^2)^(k+1) *
        ((ticket k * charge k) * (1+|nextFee k|))
      have hi : nextFee k ≤ 1+|nextFee k| := by linarith only [le_abs_self (nextFee k)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hp.le)
        (sq_nonneg (d:ℝ))).trans_eq ?_
      dsimp only [H]
      rw [pow_succ]
      ring

#print axioms ReachedGaussianPartition.registered_integral_iterate

private theorem registered_iterate_half
    (order p J : ℕ) (C : ℝ) (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) (w d : Pos) (fee : ℕ → ℝ × ℝ)
    (cash : (d:ℝ)/(w:ℝ)*physicalSharedTailPrice p fee ≤ 1/2)
    (source : ∀ k ≤ p, WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z)
      (fee k).2)
    {m₀ : ℕ} (slots : Fin m₀ ≃ Fin (R i.val).packet.count) (nativeWidth : Pos) (unit : ℝ)
    (meanOrder : ℕ)
    (mtj : (R i.val).packet.PhysicalMeanPrice slots site (owner i.val)
      meanOrder nativeWidth C unit (keepFloor:=true))
    (z : (E₀.equation R i).domain) (seen : z.val ∈ site.obs (owner i.val)) :
    1/2 ≤ E₀.actualStrength R order p C i a d z.val := by
  let f := fun k : ℕ => (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z.val
  have first : 1 ≤ f 0 := by
    let part := materialChartPart (site.chart (owner i.val)) (E₀.part i)
    have primitive := (R i.val).divided_material_price_with_floor part (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order meanOrder nativeWidth C unit mtj
    dsimp only [f]
    rw [((E₀.sharedTargets R order C 0).densityRead_spec R E₀ order 0 C i a).2 z]
    let G := E₀.gaussian R order i
    change 1 ≤ ((E₀.cover R i) z).selected 0 C
      ((E₀.equation R i).readGlobalMeanTensor (E₀.sharedTargets R order C 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order C]
    exact primitive.2.1 z seen a rfl
  have price (s : Fin p) : (w:ℝ)^(s.val+1)*|f (s.val+1)| ≤ (fee (s.val+1)).2 := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (pow_nonneg w.property.le _),f] using
      (source (s.val+1) (Nat.succ_le_of_lt s.isLt)).2 0 (Nat.zero_le _) z.val z.property
  have margin := registered_signed_margin (p:=p) le_rfl fee f d w ((d:ℝ)/(w:ℝ))
    d.property.le w.property price le_rfl cash
  exact le_trans (by linarith only [first,div_pos d.property w.property]) margin

open Filter

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_tail_row
    (order q : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w v : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (fine : (d:ℝ) = (v:ℝ)*site.amplitude^par.β)
    (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun l : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R l.1 step)).symm l.2
    let c := fun l : I₀ => physicalLatticeSite (step:ℝ) (loc l).2.val
    let den := fun j m (i : I₀) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    let a := (site.amplitude^par.β)^2
    (∀ j (m : Fin (q+1)) (i : I₀), (d:ℝ)^m.val * |a * den j m.val i| ≤ K m) →
    ∀ i, ∑ j, |response i j| ≤ active * ((v:ℝ)^2 * ∑ m, K m) := by
  classical
  intro I₀ loc c den response active a bound i
  let point := (site.chart (owner i.1.val)).symm (c i)
  let live := E₀.registeredFeedbackLive R step d par.β point
  let fee := (v:ℝ)^2 * ∑ m, K m
  have room : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  have each (j : I₀) : |response i j| ≤ if live j then fee else 0 := by
    by_cases hit : live j
    · rw [if_pos hit]
      dsimp only [response,registeredSignedResponse,fee]
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_neg]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound j m i) (sq_nonneg _))
      rw [abs_mul,abs_of_nonneg (pow_nonneg d.property.le _),abs_mul,
        abs_of_nonneg (show 0 ≤ a from sq_nonneg _),show (d:ℝ)^2 = (v:ℝ)^2*a by
          rw [fine,mul_pow] <;> rfl]
      exact le_of_eq (by ring)
    · let Z := {x | E₀.registeredFeedbackLive R step d par.β x j}
      have dead (m : ℕ) : den j m i = 0 :=
        ((seed j).registeredSignedStage R E₀ order m).registered_density_off R E₀ order Zᶜ
          ((seed j).registered_stage_off R E₀ order Zᶜ
            (E₀.registered_live_closed R step d par.β j).isOpen_compl (off j) m) i.1 (loc i).1 room hit
      simp only [if_neg hit,response,registeredSignedResponse,dead,mul_zero,Finset.sum_const_zero,
        neg_zero,abs_zero,le_refl]
  refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (E₀.registered_feedback_count R par count w bumps sheets step d spacing point)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun m _ => nn m))

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_tail_strength
    (order p q last t budget : ℕ)
    (fit : registeredIntegralDepth n q last t + p ≤ budget)
    (step d : Pos) (scalar demandFee : ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let output := fun k : ℕ => if k = t then last else registeredIntegralDepth n q last (t-(k+1)) + q
    let need := fun k : ℕ => registeredIntegralDepth n q last (t-k)
    let depth := need 0+p
    let initial := ‖integerFeedbackStressRead tensor‖*demandFee
    let price := materialFeedbackPrice initial mass reader sheet tensorFee scalar depth
    let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
    let entry := ∑ j : Fin (p+1), (fees j.val).2
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 d (c i)
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →
    (∀ i, O i ⊆ site.obs (owner i.val)) →
    (∀ o, ForcingJet budget v (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) demandFee) →
    ∀ (nativeWidth : Pos) (unit : ℝ) (meanOrder : ℕ),
    (∀ i : ↥E₀.labels, (R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      meanOrder nativeWidth scalar unit (keepFloor:=true)) →
    (d:ℝ)/(v:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 →

    ∀ i, 1/2 ≤ B i ∧ |B i| ≤ entry := by
  classical
  intro O A ampFee sheet tensorFee reader output need depth initial price fees entry I₀ loc c B
    narrow angular masses full «hull» ordinary gaussian observed demand nativeWidth unit meanOrder mtj cash
  have enough : depth ≤ budget := by simpa only [depth,need,Nat.sub_zero] using fit
  have initialJet := E₀.initial_from_physical_demand R order budget scalar v demandFee observed demand
  have ordinary' (i) : WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    registered_integral_reduce enough within (ordinary i)
  have gaussian' (i : ↥E₀.labels) (K) (hk : K ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice depth v K joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Z j n₀ coeff germ l
    exact registered_integral_reduce enough within (gaussian i K hk j n₀ coeff germ l)
  have all := E₀.paid_shared_source_jets R order depth scalar initial w v within one bumps
    site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number
    cut damping angular masses full «hull» ordinary' gaussian'
    (fun l => registered_integral_reduce enough le_rfl (initialJet l))
  have initialMass := E₀.registered_integral_initial_mass R order p (need 0) budget enough scalar
    demandFee d w v within one bumps count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping narrow angular masses full «hull» ordinary gaussian observed demand
  have hit (i : ↥E₀.labels) (j : E₀.chargedGridIndex R i step) :
      1/2 ≤ E₀.actualStrength R order p scalar i j.1 d (physicalLatticeSite (step:ℝ) j.2.val) := by
    have inside : physicalLatticeSite (step:ℝ) j.2.val ∈ O i :=
      (E₀.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step _).mp j.2.property)
    exact registered_iterate_half (R:=R) (E₀:=E₀) order p depth scalar i j.1 v d fees cash
      (fun j₀ hj => (all j₀ (hj.trans (Nat.le_add_left _ _)) i).2 j.1)
      (slots i) nativeWidth unit meanOrder (mtj i) ⟨_,inside⟩ (observed i inside)

  intro i
  have mem : c i ∈ O i.1 :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  refine ⟨hit i.1 (loc i),?_⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
    (initialMass i.1 (loc i).1).budget.2.2 0 (Nat.zero_le _) (c i) mem

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_tail_column
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)

    (J : ℕ) (a cap mass entry : ℝ) (ap : 0 < a) (cp : 0 ≤ cap) (mp : 0 ≤ mass)
    (law : ∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass)
    (masses : ∀ (i : ↥E₀.labels) l, ((R i.val).packet.density l:ℝ) ≤ mass)
    (nn : 0 ≤ F J) (price : a * F J ≤ cap)
    (j : E₀.registeredSheetIndex R step) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let frozen := E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2
    let seed := E₀.registeredNormalizedColumn R d (atoms j.1 j.2) frozen (prim j.1 j.2)
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    (step:ℝ) ≤ d → (d:ℝ) ≤ 1 →
    |E₀.actualStrength R order p scalar j.1 loc.1 d c| ≤ entry →
    ∀ i, WeightedJetBound J d (E₀.equation R i).domain (a • seed.chartRead i)
      (‖integerFeedbackStressRead tensor‖ * (mass *
        (mass * |entry| * cap * registeredNodeObserverPrice site J))) := by
  intro d frozen seed loc c spacing one bound i
  let jac := ((step:ℝ)/(d:ℝ))^n
  let ρ := ((R j.1.val).packet.density loc.1:ℝ)
  let B := E₀.actualStrength R order p scalar j.1 loc.1 d c
  let strength := ρ * max 0 B
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have sj : jac ≤ 1 := pow_le_one₀ (div_nonneg step.property.le d.property.le)
    ((div_le_one d.property).mpr spacing)
  have dp : 0 ≤ ρ := ((R j.1.val).packet.density loc.1).property
  have sp : 0 ≤ strength := mul_nonneg dp (le_max_left _ _)
  obtain ⟨T,U,_,_,fields,_⟩ := grid j.1 j.2
  have jet := E₀.registered_observer_seed R step d one par.β j (atoms j.1 j.2) frozen (prim j.1 j.2)
    T U jac strength jp sp J (F J) nn (by
      intro b
      obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,all⟩ := fields b
      exact ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,all J⟩)
  have paid := ForcingJet.scale (E₀.equation R i).openDomain Subset.rfl a (jet.2 i)
  rw [abs_of_pos ap] at paid
  have st : jac*strength ≤ mass * |entry| :=
    (mul_le_of_le_one_left sp sj).trans (mul_le_mul (masses j.1 loc.1)
      (max_le (abs_nonneg _) ((le_abs_self B).trans (bound.trans (le_abs_self _))))
      (le_max_left _ _) mp)
  refine (paid.increase ?_).budget.2
  rw [mul_left_comm a,mul_left_comm a]
  -- Reassociate the gain at the native Gram price.
  have obsNN := registered_node_observer_nonneg site J
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul (law j.1) _ (by positivity) mp
  rw [← mul_assoc a,mul_left_comm a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul st price (mul_nonneg ap.le nn)
    (mul_nonneg mp (abs_nonneg _))) obsNN

set_option maxHeartbeats 40000000 in
theorem ReachedGaussianPartition.registered_tail_history

    (order q budget : ℕ) (enough : q ≤ budget) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d : Pos) (cost : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)

    let price := materialFeedbackPrice cost mass reader sheet tensorFee 0 q
    let K := fun m : Fin (q+1) => |sheet (q-m.val)*max ‖(0:ℝ)‖ (price m.val)|
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    let field := fun j m (i : I₀) => row j m i.1 (loc i).1
    let den := fun j m i => field j m i (c i)
    let response := fun i j => (d:ℝ)^2 * registeredSignedResponse q d den i j
    (d:ℝ) ≤ v →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound budget w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice budget w K joint) →

    (step:ℝ) = (d:ℝ)*site.amplitude^par.β →
    (d:ℝ) = (v:ℝ)*site.amplitude^par.β →
    (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count) →
    (∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j}) →
    (∀ j i, WeightedJetBound q d (O i) ((site.amplitude^par.β)^2 • (seed j).chartRead i) cost) →
    ∀ i, ∑ j, |response i j| ≤
      ((registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))) *
        ((v:ℝ)^2 * ∑ m, K m) := by
  classical
  intro O A ampFee sheet tensorFee reader price K I₀ loc c row field den response narrow angular masses
    full «hull» ordinary gaussian spacing fine sheets off each
  apply E₀.registered_tail_row R order q par step d w v spacing fine bumps count sheets seed off K
    (fun _ => abs_nonneg _)
  intro j m i
  let a := (site.amplitude^par.β)^2
  let coeff := fun l : I₀ => if l = j then a else 0
  have input (u) : WeightedJetBound q d (O u)
      (fun z => ∑ l, coeff l • (seed l).chartRead u z) cost := by
    have eq : (fun z => ∑ l, coeff l • (seed l).chartRead u z) = a • (seed j).chartRead u := by
      funext z
      rw [Finset.sum_eq_single j]
      · simp only [coeff,if_true,Pi.smul_apply]
      · intro l _ h
        rw [show coeff l = 0 from if_neg h,zero_smul]
      · simp
    rw [eq]
    exact each j u
  have ordinary' (u) : WeightedJetBound q d (O u) ((R u.val).packet.templateRaw (slots u)) slow :=
    registered_integral_reduce enough (narrow.trans within) (ordinary u)
  have gaussian' (u : ↥E₀.labels) (Z) (hz : Z ⊆ (R u.val).packet.window) :
      (R u.val).packet.JointCoefficientPrice q d Z joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ W k l coeff₀ germ b
    exact registered_integral_reduce enough (narrow.trans within) (gaussian u Z hz k l coeff₀ germ b)
  have jets := E₀.registered_history_price R seed coeff order q cost w d (narrow.trans within)
    (narrow.trans one) bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping angular masses full «hull» ordinary' gaussian' input
  have mem : c i ∈ O i.1 :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  have h := ((jets m.val (Nat.le_of_lt_succ m.isLt) i.1).2 (loc i).1).budget.2.2
    0 (Nat.zero_le _) (c i) mem
  dsimp only [K]
  refine le_trans ?_ (le_abs_self _)
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  rw [Finset.sum_eq_single j] at h
  · rw [show coeff j = a from if_pos rfl,abs_mul,abs_of_nonneg (pow_nonneg d.property.le _)] at h
    exact h
  · intro l _ hl
    rw [show coeff l = 0 from if_neg hl,zero_mul]
  · simp


set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_tail_read
    (J t : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w v : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (narrow : (d:ℝ) ≤ v)
    (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (cost η : ℝ) (nn : 0 ≤ cost) (ep : 0 ≤ η) (small : η < 1/2) :
    let I₀ := E₀.registeredSheetIndex R step
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    let a := (site.amplitude^par.β)^2
    (∀ j i, WeightedJetBound J d (O i) (a • (seed j).chartRead i) cost) →
    ∀ (B : I₀ → ℝ) (response : I₀ → I₀ → ℝ), (∀ i, 0 < B i) →
    (∀ i, ∑ j, |response i j| ≤ η * B i) →
    let term := fun k : ℕ => ((registeredNeumannRow B response)^k) (fun _ => 1)
    ∀ bill : ℕ → ℝ,
    (∀ k < t, ∀ i, WeightedJetBound J v (O i)
      (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) →
    ((v:ℝ)/(d:ℝ))^J * ((η^t*2) * (active*(cost/a))) ≤ site.amplitude^(9/8:ℝ) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * response i j) ∧
      ∀ i, WeightedJetBound J v (O i) (fun z => ∑ j, u j • (seed j).chartRead i z)
        ((∑ k ∈ Finset.range t, bill k) + site.amplitude^(9/8:ℝ)) := by
  classical
  intro I₀ O active a each B response floor rows term bill paid tail
  obtain ⟨u,pos,close,solve,_⟩ := registered_neumann_positive B response floor ep small rows
  obtain ⟨split,rem,_⟩ := registered_neumann_read B response floor ep small rows u close solve t
  let b := ((registeredNeumannRow B response)^t) u
  refine ⟨u,pos,close,solve,?_⟩
  intro i
  let ob := site.chart (owner i.val)
  let f := fun j => (seed j).chartRead i
  let live := fun z => E₀.registeredFeedbackLive R step d par.β (ob.symm z)
  have op : IsOpen (O i) := (E₀.equation R i).openDomain
  have ap : 0 < a := pow_pos (Real.rpow_pos_of_pos site.positive _) _
  have an : 0 ≤ active := by
    have hp := site.positive
    dsimp only [active]
    positivity
  have coarse := registered_tail_sum f (fun j => (seed j).smooth i) live J d (O i) a cost active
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
      have eq := (seed j).same i hy'
      rw [(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,
        off j (owner i.val) y ((E₀.equation R i).inside hy') hy,map_zero] at eq
      exact eq)
    b (η^t*2) (by positivity) rem
  let rest := fun z => ∑ j, b j • f j z
  have wide := weighted_jet_scale_comparison rest (O i) d v J coarse
    ((one_le_div d.property).mpr narrow) (by rw [div_mul_cancel₀ _ d.property.ne'])
  have reg (c : I₀ → ℝ) : ContDiffOn ℝ ∞ (fun z => ∑ j, c j • f j z) (O i) :=
    (ContDiff.sum (s:=Finset.univ) (fun j _ => ((seed j).smooth i).const_smul (c j))).contDiffOn
  have error : ForcingJet J v (O i) (O i) rest (site.amplitude^(9/8:ℝ)) :=
    ⟨reg b,(reg b).of_le (by simp),Real.rpow_nonneg site.positive.le _,
      fun k hk y hy => (wide.2 k hk y hy).trans tail⟩
  let head := fun k z => ∑ j, term k j • f j z
  have first := ForcingJet.sum op (Subset.rfl : O i ⊆ O i) (Finset.range t) head bill
    (fun k hk => (show ForcingJet J v (O i) (O i) (head k) (bill k) from
      ⟨reg (term k),(reg (term k)).of_le (by simp),paid k (Finset.mem_range.mp hk) i⟩))
  have total := ForcingJet.add op Subset.rfl first error
  have eq : (fun z => ∑ j, u j • f j z) = (fun z => ∑ k ∈ Finset.range t, head k z) + rest := by
    funext z
    simp only [Pi.add_apply,head,rest]
    conv_rhs => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [split j,add_smul,Finset.sum_smul]
  change WeightedJetBound J v (O i) (fun z => ∑ j, u j • f j z) _
  rw [eq]
  exact total.budget.2

#print axioms ReachedGaussianPartition.registered_tail_history
#print axioms ReachedGaussianPartition.registered_tail_read

end RegisteredIntegralDepth
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
