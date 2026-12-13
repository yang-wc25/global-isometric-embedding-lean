import CriticalEmbedding.Feedback.PaidPalette

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass

section ElectedMeanSources

local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

variable {h : ℕ} {L : Type*} [Fintype L] {S : Type} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
private theorem ReachedGaussianPartition.registered_source_overlap (p:ℕ)
    (w:{s:ℝ // 0<s}) (bumps:E₀.PhysicalBumps R w)
    (cost:Fin (p+1)→↥E₀.labels→ℝ) (fee:Fin (p+1)→ℝ)
    (nonnegative:∀j,0≤fee j) (priced:∀j i,cost j i≤fee j) (x:M) :
    let I₁:=Fin (p+1)×↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    (∑a:Fin (Fintype.card I₁),normalMeanOccupiedPrice
      (tsupport (E₀.amplitude R (enum a).2)) x (cost (enum a).1 (enum a).2)) ≤
      (physicalMaterialOverlap (n:=n) M L:ℝ)*∑j:Fin (p+1),fee j := by
  classical
  intro I₁ enum
  have count:(Finset.univ.filter
      (fun i:↥E₀.labels=>x∈tsupport (E₀.amplitude R i))).card≤
      physicalMaterialOverlap (n:=n) M L:=by
    obtain ⟨hw,_,_,_,«over»,support,_⟩:=bumps
    have same (i:↥E₀.labels):=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter
      (fun i:↥E₀.labels=>x∈tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card≤_
    simp_rw [same]
    exact «over» x
  let f:=fun a:I₁=>normalMeanOccupiedPrice (tsupport (E₀.amplitude R a.2)) x (cost a.1 a.2)
  change (∑a,f (enum a))≤_
  rw [enum.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (∑i,normalMeanOccupiedPrice (tsupport (E₀.amplitude R i)) x (cost j i))≤_
  calc
    _≤∑i:↥E₀.labels,if x∈tsupport (E₀.amplitude R i) then fee j else 0:=by
      apply Finset.sum_le_sum
      intro i _
      unfold normalMeanOccupiedPrice
      split_ifs <;> first | exact priced j i | exact le_rfl
    _=((Finset.univ.filter
        (fun i:↥E₀.labels=>x∈tsupport (E₀.amplitude R i))).card:ℝ)*fee j:=by
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast count) (nonnegative j)

set_option maxHeartbeats 160000000 in
/-- Place each degree of the signed return, with its actual fine multiplier.
The source price controls position as well as all receiver derivatives. -/
theorem ReachedGaussianTarget.registered_signed_mean_sources
    (H₁ : ReachedGaussianTarget R E₀)
    {codim : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ)→M→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (stage m order depth q : ℕ) (initial : ℝ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (w:Pos) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ m i, tsupport (P m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ m, E₀.PlacedMaterialGerms R order 1 0
      (H₁.registeredSignedStage R E₀ order m.val).tensorField (P m))
    (B K : ℝ)
    (loss : (raw.mean 0).loss = 0) :
    let J:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
    let v:Pos:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=Real.sqrt site.δ
    (v:ℝ)≤w → d≤v → J+1+q ≤ depth →
    (∀ i : ↥E₀.labels,
      WeightedJetBound (J+1) v (R i.val).active (R i.val).normal.row B) →
    (∀ i : ↥E₀.labels,
      WeightedJetBound (J+1) v (R i.val).active (R i.val).normal.frame 2) →
    (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).active,
      FullMetricRowJetPrice metric 0 |K| ((R i.val).normal.row z)) →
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
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead tensor‖*Dₙ m
    let cost := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 |K| * force m|
    let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ)
    transport*(∑j:Fin (q+1),cost j) ≤ ((raw.mean 0).coefficient:ℝ) →
    let I₁:=Fin (q+1)×↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>registeredSignedMeanScale (d^2*d^(enum a).1.val)
      (P (enum a).1 (enum a).2)
    Nonempty (SpatialNormalMeanSources (q:=codim) tensor dual basis site phase wave stage m rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0) := by
  classical
  intro J v d within fit deep row frame metricPrice O stages A ampFee sheet tensorFee reader price
    angular masses full «hull» ordinary gaussian initialJet Dₜ density Dₙ amp force cost transport bought I₁ enum means
  have one : (v:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have narrow : site.δ≤1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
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
  have made (j:Fin (q+1)) (i:↥E₀.labels) :
      ∃«D»:NormalMeanChart S h site.G (site.chart (owner i.val)) site.slope,
        ∃receipt:RealizedNormalMean.SourcePrices «D» J v,
          (site.chart (owner i.val)).symm '' «D».support=tsupport (E₀.amplitude R i) ∧
          (site.chart (owner i.val)).symm '' «D».support⊆site.window (owner i.val) ∧
          tsupport (registeredSignedMeanScale (d^2*d^j.val) (P j i)).field⊆
            (site.chart (owner i.val)).symm '' «D».support ∧
          (∀z∈«D».domain,∀b∈(«D».row z).ker,«D».forcing z b=0) ∧
          (∀z∈«D».domain,(registeredSignedMeanScale (d^2*d^j.val) (P j i)).field ∘
            ((site.chart (owner i.val)).symm:Model→M)=ᶠ[𝓝 z] «D».position) ∧
          receipt.positionPrice «D»≤cost j := by
    have le : J+1 ≤ depth-j.val := by omega
    obtain ⟨source,ds⟩ := jets j.val (by omega) i
    have primary := H₁.registered_signed_primary R E₀ order j.val (J+1) i count (size i)
      (cut i) rate value positive (damping i) w v within one bumps mass |density j| joint mpos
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
    let N:=E₀.equation R i
    let T:=H₁.registeredSignedStage R E₀ order j.val
    let gain:=(v:ℝ)^j.val
    let Q:=(2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ j+‖integerFeedbackStressRead N.stress‖*Dₙ j
    have forcing:=T.scaled_placed_forcing_price R E₀ order 1 (J+1) 0 gain i w v within
      bumps small (Dₜ j) (Dₙ j) ⟨source.1,fun k hk=>source.2 k (hk.trans le)⟩ primary
    have inv (z:Model) (hz:z∈N.domain) : FullMetricRowJetPrice (N.metric z) 0 |K| (N.row z) := by
      rw [show N.metric z=metric from congrFun (R i.val).metric_eq z]
      exact metricPrice i z hz
    let a := d^2*d^j.val
    have ap : 0 ≤ a := mul_nonneg (sq_nonneg d) (pow_nonneg (Real.sqrt_nonneg _) _)
    have ag : a ≤ gain := (mul_le_of_le_one_left (pow_nonneg (Real.sqrt_nonneg _) j.val)
      ((Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).le.trans narrow)).trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) fit j.val)
    obtain ⟨«D»,receipt,body,window,support,kernel,germ,priced⟩:=
      T.scaled_room_normal_source R E₀ order 1 J 0 0 gain a (pow_pos v.property _) ap i v
        (P j) (germs j) (supp j i) B 2 |K| Q (abs_nonneg _) (row i) (frame i) inv forcing
    refine ⟨«D»,receipt,body,window,support,kernel,germ,?_⟩
    rw [priced]
    have stress : N.stress = tensor := (R i.val).tensor_eq
    have charge : originalMeanGeometryFee (h:=h) N.stress J B 2 |K| * Q ≤ cost j := by
      dsimp only [Q]
      rw [stress]
      exact le_abs_self _
    have gp : 0 < gain := pow_pos v.property _
    exact (mul_le_mul_of_nonneg_left charge (div_nonneg ap gp.le)).trans
      (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one gp).mpr ag))
  choose chart receipt body window support kernel germ priced using made
  refine ⟨{
    owner:=fun a=>owner (enum a).2.val
    rank:=fun _=>h
    chart:=fun a=>chart (enum a).1 (enum a).2
    body:=fun a=>window (enum a).1 (enum a).2
    support:=fun a=>support (enum a).1 (enum a).2
    kernel:=fun a=>kernel (enum a).1 (enum a).2
    germ:=fun a=>germ (enum a).1 (enum a).2
    source:=fun a=>receipt (enum a).1 (enum a).2
    price:=?_}⟩
  intro b z hz
  let tariff:ℝ:=normalMeanChartPrice site J
  have sumPrice:=E₀.registered_source_overlap R q w bumps
    (fun j i=>tariff*(receipt j i).positionPrice (chart j i)) (fun j=>tariff*cost j)
    (fun j=>mul_nonneg (normalMeanChartPrice site J).2 (abs_nonneg _))
    (fun j i=>mul_le_mul_of_nonneg_left (priced j i) (normalMeanChartPrice site J).2)
    ((site.chart b).symm z)
  have actual:
      (∑a:Fin (Fintype.card I₁),normalMeanOccupiedPrice
        ((site.chart (owner (enum a).2.val)).symm '' (chart (enum a).1 (enum a).2).support)
        ((site.chart b).symm z) (tariff*(receipt (enum a).1 (enum a).2).positionPrice
          (chart (enum a).1 (enum a).2))) ≤
        (physicalMaterialOverlap (n:=n) M L:ℝ)*tariff*(∑j:Fin (q+1),cost j):=by
    simp_rw [body]
    have eqn:(physicalMaterialOverlap (n:=n) M L:ℝ)*
        (∑j:Fin (q+1),tariff*cost j)=
        (physicalMaterialOverlap (n:=n) M L:ℝ)*tariff*(∑j:Fin (q+1),cost j):=by
      rw [←Finset.mul_sum]
      ring
    exact sumPrice.trans_eq eqn
  apply actual.trans
  apply bought.trans
  change ((raw.mean 0).coefficient:ℝ)≤
    ((raw.mean 0).coefficient:ℝ)*
      site.amplitude^(-((raw.mean 0).loss:ℝ)*
        ((pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas
          ⟨site.window,site.closed,site.inside⟩ stage m rates raw).β+
         (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas
          ⟨site.window,site.closed,site.inside⟩ stage m rates raw).η))*
      site.δ^(-1:ℝ)
  rw [loss]
  simp only [NNReal.coe_zero,zero_mul,neg_zero,Real.rpow_zero,mul_one,Real.rpow_neg_one]
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos site.positive _)).mpr
  exact mul_le_of_le_one_right (raw.mean 0).coefficient.2 narrow

#print axioms ReachedGaussianTarget.registered_signed_mean_sources


set_option maxHeartbeats 120000000 in
theorem registered_paired_spatial_sources
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ)→M→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (stage m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw left right : NativeGridSeedCosts)
    (loss : (raw.mean 0).loss = 0) (first : (left.mean 0).loss = 0) (last : (right.mean 0).loss = 0)
    (budget : ((left.mean 0).coefficient:ℝ) + ((right.mean 0).coefficient:ℝ) ≤ ((raw.mean 0).coefficient:ℝ))
    {a b : ℕ} (P : Fin a → QuarticMeanField n M) (Q : Fin b → QuarticMeanField n M)
    (L₀ : SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates left
      (0:Fin 2).castSucc a P 0)
    (R₀ : SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates right
      (0:Fin 2).castSucc b Q 0) :
    ∃ c, ∃ W : Fin c → QuarticMeanField n M,
      Nonempty (SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates raw
        (0:Fin 2).castSucc c W 0) ∧
      (finiteNormalMean Finset.univ W).field =
        (finiteNormalMean Finset.univ P).field+(finiteNormalMean Finset.univ Q).field := by
  classical
  let I := Fin a ⊕ Fin b
  let enum := (Fintype.equivFin I).symm
  let W := Sum.elim P Q
  let own := Sum.elim L₀.owner R₀.owner
  let rk := Sum.elim L₀.rank R₀.rank
  let chart (i:I) : NormalMeanChart S (rk i) site.G (site.chart (own i)) site.slope :=
    match i with
    | .inl j => L₀.chart j
    | .inr j => R₀.chart j
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
  let v:Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos site.positive _)⟩
  let inputs (i:I) : RealizedNormalMean.SourcePrices (chart i) grade v :=
    match i with
    | .inl j => L₀.source j
    | .inr j => R₀.source j
  have body (i:I) : (site.chart (own i)).symm '' (chart i).support ⊆ site.window (own i) := by
    cases i with
    | inl j => exact L₀.body j
    | inr j => exact R₀.body j
  have supported (i:I) : tsupport (W i).field ⊆ (site.chart (own i)).symm '' (chart i).support := by
    cases i with
    | inl j => exact L₀.support j
    | inr j => exact R₀.support j
  have kernel (i:I) : ∀ z ∈ (chart i).domain, ∀ x ∈ ((chart i).row z).ker, (chart i).forcing z x=0 := by
    cases i with
    | inl j => exact L₀.kernel j
    | inr j => exact R₀.kernel j
  have germs (i:I) : ∀ z ∈ (chart i).domain,
      (W i).field ∘ ((site.chart (own i)).symm : X → M) =ᶠ[𝓝 z] (chart i).position := by
    cases i with
    | inl j => exact L₀.germ j
    | inr j => exact R₀.germ j
  refine ⟨Fintype.card I, W ∘ enum, ⟨{
    owner := own ∘ enum
    rank := rk ∘ enum
    chart := fun i => chart (enum i)
    body := fun i => body (enum i)
    support := fun i => supported (enum i)
    kernel := fun i => kernel (enum i)
    germ := fun i => germs (enum i)
    source := fun i => inputs (enum i)
    price := ?_ }⟩, ?_⟩
  · intro o z hz
    let site₁ := site.withMaterialPhases phase wave
    let fee (i:I) := normalMeanOccupiedPrice
      ((site₁.chart (own i)).symm '' (chart i).support) ((site₁.chart o).symm z)
      ((normalMeanChartPrice site₁ grade:ℝ)*(inputs i).positionPrice (chart i))
    change (∑ i,fee (enum i)) ≤ _
    rw [enum.sum_comp,Fintype.sum_sum_type]
    have one := L₀.price o z hz
    have two := R₀.price o z hz
    simp only [loss,first,last,NNReal.coe_zero,neg_zero,zero_mul,Real.rpow_zero,mul_one] at one two ⊢
    refine (add_le_add one two).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg (show 0 ≤ site₁.δ from
      Real.rpow_nonneg site.positive.le _) _)
  · let field := fun i:I => (W i).field
    change (∑ i,field (enum i)) = _
    rw [enum.sum_comp,Fintype.sum_sum_type]
    rfl

#print axioms registered_paired_spatial_sources

private theorem registered_paired_strain (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (P Q : QuarticMeanField n M) (e : OpenPartialHomeomorph M X) (y u v : X) :
    chartTensorField e (linearStrain (I:=IM) site.σ site.reference (P.field+Q.field)) y u v =
      chartTensorField e (linearStrain (I:=IM) site.σ site.reference P.field) y u v +
        chartTensorField e (linearStrain (I:=IM) site.σ site.reference Q.field) y u v := by
  let W := fun j : Fin 2 => if j=0 then P else Q
  have eq : (finiteNormalMean Finset.univ W).field = P.field+Q.field := by
    change (∑ i,(W i).field) = _
    rw [Fin.sum_univ_two]
    rfl
  have strain := (finite_normal_mean_strain Finset.univ W site.reference site.σ).2 (e.symm y)
    (inverseChartTangent e y u) (inverseChartTangent e y v)
  change (∑ i,(W i).field) = P.field+Q.field at eq
  rw [eq,Fin.sum_univ_two] at strain
  exact strain


set_option maxHeartbeats 180000000 in
/-- The returned table is itself the intermediate tensor. Its diagonal
comparison costs zero and the entire remaining jet has the paid price. -/
theorem ReachedGaussianPartition.registered_elected_mean
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ)→M→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (stage m order : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (loss : (raw.mean 0).loss = 0)
    (P Q : QuarticMeanField n M)
    {c : ℕ} (means : Fin c → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates raw
      (0:Fin 2).castSucc c means 0)
    (assembled : (finiteNormalMean Finset.univ means).field = P.field+Q.field) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    ∀ (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    3 ≤ (raw.meanError 0:ℝ) →
    (∀ o : L, let e := site.chart o
      let changed := chartTensorField e (E₀.registeredGridTensor R order step atoms prim).val
      let leading := chartTensorField e site.demand.val - chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference P.field)
      let strain := chartTensorField e (linearStrain (I:=IM) site.σ site.reference Q.field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) u v)
          z k site.δ ((3*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates (registeredFirstMovement raw)
      U U U (0:Fin 2).castSucc) := by
  intro N step atoms prim win params width movement gate budget components waves U
  let continuum := fun o => chartTensorField (site.chart o) (E₀.registeredGridTensor R order step atoms prim).val
  let price : ℝ≥0 := ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
  have paid : (price:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 :=
    (mul_le_mul_of_nonneg_right (show (price:ℝ) ≤ (raw.meanMovement 0:ℝ) from movement)
      (Real.rpow_nonneg site.positive.le _)).trans gate
  refine registered_reprice_first_mean (q:=q) tensor dual basis site phase wave stage m rates raw U
    (originalSiteLatticeWeight_grid_mean (q:=q) tensor dual basis site phase wave
      stage m rates raw means source atoms prim waves continuum width loss movement ?_)
    price (fun _ _ => rfl) paid
  intro o z hz k hk u v
  obtain ⟨second⟩ := components o z hz k hk u v
  let e := site.chart o
  refine ⟨0,(3*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖),?_,?_,?_⟩
  · change 0+(3*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) ≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*(‖u‖*‖v‖)
    rw [zero_add,show (1+1/8:ℝ)=9/8 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · have zero : (fun y=>continuum o y u v-∑i:↥E₀.labels,∑ l,
        (atoms i l).diagonal (prim i l) e y u v) = (fun _ : X => (0:ℝ)) := by
      funext y
      dsimp only [continuum,e]
      rw [E₀.registered_grid_tensor_chart R order step atoms prim (site.chart o)]
      simp only [ContinuousLinearMap.sum_apply,sub_self]
    change Nonempty (QuarticComponentJet (fun y=>continuum o y u v-∑i:↥E₀.labels,∑ l,
      (atoms i l).diagonal (prim i l) e y u v) z k site.δ 0)
    rw [zero]
    refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ l => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℝ),Pi.zero_apply,norm_zero,mul_zero]
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v

    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference P.field) y-continuum o y-
        chartTensorField e (linearStrain (I:=IM) site.σ site.reference Q.field) y) u v
    have target:z∈e.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (finiteNormalMean Finset.univ means) e
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (finiteNormalMean Finset.univ means).field) y) u v := by
        exact congrArg (fun A:ChartForm (CriticalEmbedding.E n)=>A u v) strain
      dsimp only [expected,supplied,ContinuousLinearMap.sub_apply]
      rw [val,assembled,registered_paired_strain site P Q e y u v]
      change quarticPacketComponent e u v site.demand.val y - _ - _ =
        quarticPacketComponent e u v site.demand.val y - _ - _ - _
      ring
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

#print axioms ReachedGaussianPartition.registered_elected_mean


def registeredMeanMovementCap (raw : NativeGridSeedCosts) : Pos :=
  let gate := fixedSourceThreshold_spec (raw.meanMovement 0).property
    (by norm_num : 0 < (1/40:ℝ)) (by norm_num : 0 < (3:ℝ))
  ⟨_,gate.1⟩

theorem registered_mean_movement_gate (raw : NativeGridSeedCosts) (h : ℝ) (hp : 0<h)
    (small : h ≤ (registeredMeanMovementCap raw:ℝ)) :
    (raw.meanMovement 0:ℝ)*h^(1/40:ℝ) ≤ 3 := by
  have gate := fixedSourceThreshold_spec (raw.meanMovement 0).property
    (by norm_num : 0 < (1/40:ℝ)) (by norm_num : 0 < (3:ℝ))
  simpa only [one_mul,mul_one,pow_one,mul_comm] using
    gate.2.2 h 1 hp small one_pos le_rfl 1 le_rfl (raw.meanMovement 0) (raw.meanMovement 0).property le_rfl

set_option maxHeartbeats 240000000 in
/-- The material mean of the corrected one-band table uses the same signed
fields as the comparison. Both source lists and their combined physical
price are determined by the incoming material purchases. -/
theorem ReachedGaussianTarget.registered_elected_table_mean
    (H₁ : ReachedGaussianTarget R E₀)
    {codim : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ)→M→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (stage m order depth q : ℕ) (initial : ℝ)
    (rates early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (dim : ℕ) (power : Pos)
    (tags angles : ℕ) (massCap intensity tariff freq : ℝ≥0)
    (p J₀ : ℕ) (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ m i, tsupport (P m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ m, E₀.PlacedMaterialGerms R order 1 0
      (H₁.registeredSignedStage R E₀ order m.val).tensorField (P m))
    (B K : ℝ)
    (joint₀ : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window t B K)
    (counts : ∀ x : M, (R x).packet.count ≤ count) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := registeredCalibratedStart (q:=codim) tensor dual basis win stage m early
      (registeredPhysicalSeed det) dim power
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : Pos := ⟨t/128,hw⟩
    let J := N+2
    let v:Pos:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=Real.sqrt site.δ
    site.exponent = blockExponent stage + 2*par.β →
    (v:ℝ) ≤ w → J+1+q ≤ depth → N+p+5 ≤ J₀ →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ w Z joint₀) →
    (∀ k ≤ J₀, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J₀-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J₀-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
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
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead tensor‖*Dₙ m
    let cost := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 |K| * force m|
    let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ)
    let firstFee := registeredFirstSourcePrice h tensor site.atlas win p N count rate value mass
      joint₀ positive B K fee
    let signedFee := transport * ∑ j : Fin (q+1), cost j
    let pre := (firstFee.toNNReal:ℝ) + (signedFee.toNNReal:ℝ)
    let raw := registeredPhysicalAtoms win stage m tags angles det dim power pre massCap intensity tariff freq
    site.amplitude ≤ (registeredMeanMovementCap raw:ℝ) →
    let sourceMean := E₀.triangleMean R order p scalar d
    let signedMean := registeredSignedMeanScale (d^2) (finiteNormalMean Finset.univ
      (fun j : Fin (q+1) => registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j))))
    ∀ (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
    (∀ o : L, let e := site.chart o
      let changed := chartTensorField e (E₀.registeredGridTensor R order step atoms prim).val
      let leading := chartTensorField e site.demand.val - chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference sourceMean.field)
      let strain := chartTensorField e (linearStrain (I:=IM) site.σ site.reference signedMean.field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) u v)
          z k site.δ ((3*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave stage m rates (registeredFirstMovement raw)
      U U U (0:Fin 2).castSucc) := by

  classical
  intro win par N w J v d exp within deep enough rooms targets O A ampFee sheet tensorFee reader price
    full «hull» ordinary gaussian initialJet Dₜ density Dₙ amp force cost transport firstFee signedFee pre raw
    low sourceMean signedMean step atoms prim components waves U
  have exp₀ : blockExponent stage ≤ site.exponent :=
    by rw [exp]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)
  have fit : d ≤ (v:ℝ) := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small exp₀)
  have election := registered_physical_election (q:=codim) tensor dual basis win stage m tags angles
    det dim power pre massCap intensity tariff freq early rates
  have paid := registered_physical_atoms_paid win stage m tags angles det dim power pre
    massCap intensity tariff freq
  let left : NativeGridSeedCosts := {raw with mean := fun _ => ForcingSeedRate.fixed firstFee.toNNReal}
  let right : NativeGridSeedCosts := {raw with mean := fun _ => ForcingSeedRate.fixed signedFee.toNNReal}
  obtain ⟨original⟩ := E₀.registered_first_mean_sources (q:=codim) R dual basis phase wave stage m
    order p J₀ rates left scalar t hw bumps count counts rate value mass joint₀ positive mpos B K fee
    rows within exp₀ rfl enough (Real.le_coe_toNNReal firstFee) rooms targets
  have shape (i : ↥E₀.labels) := (rows i.val).2 v
    (within.trans (by change t/128≤2*t; linarith only [hw])) (R i.val).active (R i.val).subset
  have rank : J+1 ≤ J₀ := by dsimp only [J]; omega
  obtain ⟨returned⟩ := H₁.registered_signed_mean_sources (codim:=codim) R E₀ dual basis phase wave
    stage m order depth q initial rates right w bumps small count rate value mass joint M₀ γ slow
    positive mpos hγ oneSlow m₀ slots number (fun i=>(rooms i.val).1) (fun i=>(rooms i.val).2.1)
    P supp germs B K rfl within fit deep (by
      intro i
      exact ⟨(shape i).1.1,fun k hk=>(shape i).1.2 k (hk.trans rank)⟩) (by
      intro i
      exact ⟨(shape i).2.2.1,fun k hk=>(shape i).2.2.2 k (hk.trans rank)⟩) (by
      intro i y hy
      obtain ⟨onto,inverse,bd,jets⟩ := (rows i.val).1 y ((R i.val).subset hy)
      exact ⟨onto,inverse,bd.trans (le_abs_self _),fun k hk =>
        (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩)
    (fun i=>(rooms i.val).2.2.1.1) (fun i=>(rooms i.val).2.2.1.2)
    full «hull» ordinary gaussian initialJet (Real.le_coe_toNNReal signedFee)
  obtain ⟨c,means,⟨source⟩,assembled⟩ := registered_paired_spatial_sources (site:=site) (q:=codim)
    tensor dual basis phase wave stage m rates raw left right paid.1 rfl rfl paid.2.1 _ _ original returned
  have combined : (finiteNormalMean Finset.univ means).field = sourceMean.field+signedMean.field := by
    rw [assembled]
    refine congrArg₂ (· + ·) ?_ ?_
    · let I₁ := Fin (p+1) × ↥E₀.labels
      let enum := (Fintype.equivFin I₁).symm
      let F := E₀.triangleFields R order p scalar
      let f := fun a : I₁ ↦ d^a.1.val • (F a.1 a.2).field
      change (∑ a, f (enum a)) = _
      rw [enum.sum_comp]
      change (∑ a : Fin (p+1) × ↥E₀.labels, f a) = _
      rw [Fintype.sum_prod_type]
      change (∑ j : Fin (p+1), ∑ i : ↥E₀.labels, d^j.val • (F j i).field) =
        ∑ j : Fin (p+1), d^j.val • (∑ i : ↥E₀.labels, (F j i).field)
      simp only [Finset.smul_sum]
    · let I₂ := Fin (q+1) × ↥E₀.labels
      let enum := (Fintype.equivFin I₂).symm
      let f := fun a:I₂ => (d^2*d^a.1.val) • (P a.1 a.2).field
      change (∑ a,f (enum a)) = _
      rw [enum.sum_comp,Fintype.sum_prod_type]
      change (∑ j : Fin (q+1), ∑ i : ↥E₀.labels, (d^2*d^j.val) • (P j i).field) =
        d^2 • (∑ j : Fin (q+1), d^j.val • (∑ i : ↥E₀.labels, (P j i).field))
      simp only [Finset.smul_sum,smul_smul]
  have width : site.exponent = blockExponent stage + 2*
      (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas win stage m rates raw).β := by
    have same : pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas win stage m rates raw =
        par := election.1
    rw [same]
    exact exp
  have err : 3 ≤ (raw.meanError 0:ℝ) := by
    have one := paid.2.2.2.1 1 le_rfl
    change 2*(1:ℝ)+1 ≤ (raw.meanError 0:ℝ) at one
    exact (by norm_num : (3:ℝ) ≤ 2*1+1).trans one
  exact E₀.registered_elected_mean (q:=codim) R dual basis phase wave stage m order rates raw paid.1
    sourceMean signedMean means source combined step atoms prim width paid.2.2.1
    (registered_mean_movement_gate raw _ site.positive low) err components waves

#print axioms ReachedGaussianTarget.registered_elected_table_mean

set_option maxHeartbeats 240000000 in
/-- Expose the two paid lists before taking any comparison estimate.
The room data fix both source prices without choosing grid atoms,
wavelengths or a comparison allowance. -/
theorem ReachedGaussianTarget.registered_elected_table_sources
    (H₁ : ReachedGaussianTarget R E₀)
    {codim : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ)→M→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (stage m order depth q : ℕ) (initial : ℝ)
    (rates early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (dim : ℕ) (power : Pos)
    (tags angles : ℕ) (massCap intensity tariff freq : ℝ≥0)
    (p J₀ : ℕ) (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ m i, tsupport (P m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ m, E₀.PlacedMaterialGerms R order 1 0
      (H₁.registeredSignedStage R E₀ order m.val).tensorField (P m))
    (B K : ℝ)
    (joint₀ : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window t B K)
    (counts : ∀ x : M, (R x).packet.count ≤ count)
    (spatialLoss : ℕ := 0) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := registeredCalibratedStart (q:=codim) tensor dual basis win stage m early
      (registeredReservedSeed det spatialLoss) dim power
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : Pos := ⟨t/128,hw⟩
    let J := N+2
    let v:Pos:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=Real.sqrt site.δ
    site.exponent = blockExponent stage + 2*par.β →
    (v:ℝ) ≤ w → J+1+q ≤ depth → N+p+5 ≤ J₀ →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ w Z joint₀) →
    (∀ k ≤ J₀, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J₀-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J₀-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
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
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead tensor‖*Dₙ m
    let cost := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 |K| * force m|
    let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ)
    let firstFee := registeredFirstSourcePrice h tensor site.atlas win p N count rate value mass
      joint₀ positive B K fee
    let signedFee := transport * ∑ j : Fin (q+1), cost j
    let pre := (firstFee.toNNReal:ℝ) + (signedFee.toNNReal:ℝ)
    let raw := registeredPhysicalAtomsFrom win stage m tags angles
      (registeredReservedSeed det spatialLoss) dim power pre massCap intensity tariff freq
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    let sourceMean := E₀.triangleMean R order p scalar d
    let signedMean := registeredSignedMeanScale (d^2) (finiteNormalMean Finset.univ
      (fun j : Fin (q+1) => registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j))))
    ∃ c : ℕ, ∃ means : Fin c → QuarticMeanField n M,
      Nonempty (SpatialNormalMeanSources (q:=codim) tensor dual basis site phase wave stage m rates raw
        (0:Fin 2).castSucc c means 0) ∧
      (finiteNormalMean Finset.univ means).field = sourceMean.field+signedMean.field ∧
      site.exponent = blockExponent stage + 2*
        (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas win stage m rates raw).β ∧
      (raw.mean 0).loss = 0 ∧ ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 ∧
      3 ≤ (raw.meanError 0:ℝ) := by

  classical
  intro win par N w J v d exp within deep enough rooms targets O A ampFee sheet tensorFee reader price
    full «hull» ordinary gaussian initialJet Dₜ density Dₙ amp force cost transport firstFee signedFee pre raw
    low sourceMean signedMean
  have exp₀ : blockExponent stage ≤ site.exponent :=
    by rw [exp]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)
  have fit : d ≤ (v:ℝ) := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small exp₀)
  have election := registered_physical_election_from (q:=codim) tensor dual basis win stage m tags angles
    (registeredReservedSeed det spatialLoss) dim power pre massCap intensity tariff freq early rates
  have paid := registered_reserved_atoms_paid win stage m tags angles spatialLoss det dim power pre
    massCap intensity tariff freq
  let left : NativeGridSeedCosts := {raw with mean := fun _ => ForcingSeedRate.fixed firstFee.toNNReal}
  let right : NativeGridSeedCosts := {raw with mean := fun _ => ForcingSeedRate.fixed signedFee.toNNReal}
  obtain ⟨original⟩ := E₀.registered_first_mean_sources (q:=codim) R dual basis phase wave stage m
    order p J₀ rates left scalar t hw bumps count counts rate value mass joint₀ positive mpos B K fee
    rows within exp₀ rfl enough (Real.le_coe_toNNReal firstFee) rooms targets
  have shape (i : ↥E₀.labels) := (rows i.val).2 v
    (within.trans (by change t/128≤2*t; linarith only [hw])) (R i.val).active (R i.val).subset
  have rank : J+1 ≤ J₀ := by dsimp only [J]; omega
  obtain ⟨returned⟩ := H₁.registered_signed_mean_sources (codim:=codim) R E₀ dual basis phase wave
    stage m order depth q initial rates right w bumps small count rate value mass joint M₀ γ slow
    positive mpos hγ oneSlow m₀ slots number (fun i=>(rooms i.val).1) (fun i=>(rooms i.val).2.1)
    P supp germs B K rfl within fit deep (by
      intro i
      exact ⟨(shape i).1.1,fun k hk=>(shape i).1.2 k (hk.trans rank)⟩) (by
      intro i
      exact ⟨(shape i).2.2.1,fun k hk=>(shape i).2.2.2 k (hk.trans rank)⟩) (by
      intro i y hy
      obtain ⟨onto,inverse,bd,jets⟩ := (rows i.val).1 y ((R i.val).subset hy)
      exact ⟨onto,inverse,bd.trans (le_abs_self _),fun k hk =>
        (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩)
    (fun i=>(rooms i.val).2.2.1.1) (fun i=>(rooms i.val).2.2.1.2)
    full «hull» ordinary gaussian initialJet (Real.le_coe_toNNReal signedFee)
  obtain ⟨c,means,⟨source⟩,assembled⟩ := registered_paired_spatial_sources (site:=site) (q:=codim)
    tensor dual basis phase wave stage m rates raw left right paid.1 rfl rfl paid.2.1 _ _ original returned
  have combined : (finiteNormalMean Finset.univ means).field = sourceMean.field+signedMean.field := by
    rw [assembled]
    refine congrArg₂ (· + ·) ?_ ?_
    · let I₁ := Fin (p+1) × ↥E₀.labels
      let enum := (Fintype.equivFin I₁).symm
      let F := E₀.triangleFields R order p scalar
      let f := fun a : I₁ ↦ d^a.1.val • (F a.1 a.2).field
      change (∑ a, f (enum a)) = _
      rw [enum.sum_comp]
      change (∑ a : Fin (p+1) × ↥E₀.labels, f a) = _
      rw [Fintype.sum_prod_type]
      change (∑ j : Fin (p+1), ∑ i : ↥E₀.labels, d^j.val • (F j i).field) =
        ∑ j : Fin (p+1), d^j.val • (∑ i : ↥E₀.labels, (F j i).field)
      simp only [Finset.smul_sum]
    · let I₂ := Fin (q+1) × ↥E₀.labels
      let enum := (Fintype.equivFin I₂).symm
      let f := fun a:I₂ => (d^2*d^a.1.val) • (P a.1 a.2).field
      change (∑ a,f (enum a)) = _
      rw [enum.sum_comp,Fintype.sum_prod_type]
      change (∑ j : Fin (q+1), ∑ i : ↥E₀.labels, (d^2*d^j.val) • (P j i).field) =
        d^2 • (∑ j : Fin (q+1), d^j.val • (∑ i : ↥E₀.labels, (P j i).field))
      simp only [Finset.smul_sum,smul_smul]
  have width : site.exponent = blockExponent stage + 2*
      (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas win stage m rates raw).β := by
    have same : pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim) tensor dual basis site.atlas win stage m rates raw =
        par := election.1
    rw [same]
    exact exp
  have err : 3 ≤ (raw.meanError 0:ℝ) := by
    have one := paid.2.2.2.1 1 le_rfl
    change 2*(1:ℝ)+1 ≤ (raw.meanError 0:ℝ) at one
    exact (by norm_num : (3:ℝ) ≤ 2*1+1).trans one
  exact ⟨c,means,⟨source⟩,combined,width,paid.1,paid.2.2.1,err⟩

#print axioms ReachedGaussianTarget.registered_elected_table_sources

set_option maxHeartbeats 240000000 in
/-- The material mean of the corrected one-band table uses the same signed
fields as the comparison. Both source lists and their combined physical
price are determined by the incoming material purchases. -/
theorem ReachedGaussianTarget.registered_elected_table_mean_paid
    (H₁ : ReachedGaussianTarget R E₀)
    {codim : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ)→M→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (stage m order depth q : ℕ) (initial : ℝ)
    (rates early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (dim : ℕ) (power : Pos)
    (tags angles : ℕ) (massCap intensity tariff freq : ℝ≥0)
    (p J₀ : ℕ) (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ m i, tsupport (P m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ m, E₀.PlacedMaterialGerms R order 1 0
      (H₁.registeredSignedStage R E₀ order m.val).tensorField (P m))
    (B K : ℝ)
    (joint₀ : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window t B K)
    (counts : ∀ x : M, (R x).packet.count ≤ count)
    (spatialLoss : ℕ := 0) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := registeredCalibratedStart (q:=codim) tensor dual basis win stage m early
      (registeredReservedSeed det spatialLoss) dim power
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : Pos := ⟨t/128,hw⟩
    let J := N+2
    let v:Pos:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=Real.sqrt site.δ
    site.exponent = blockExponent stage + 2*par.β →
    (v:ℝ) ≤ w → J+1+q ≤ depth → N+p+5 ≤ J₀ →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ w Z joint₀) →
    (∀ k ≤ J₀, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J₀-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J₀-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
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
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead tensor‖*Dₙ m
    let cost := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 |K| * force m|
    let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ)
    let firstFee := registeredFirstSourcePrice h tensor site.atlas win p N count rate value mass
      joint₀ positive B K fee
    let signedFee := transport * ∑ j : Fin (q+1), cost j
    let pre := (firstFee.toNNReal:ℝ) + (signedFee.toNNReal:ℝ)
    let raw := registeredPhysicalAtomsFrom win stage m tags angles
      (registeredReservedSeed det spatialLoss) dim power pre massCap intensity tariff freq
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    let sourceMean := E₀.triangleMean R order p scalar d
    let signedMean := registeredSignedMeanScale (d^2) (finiteNormalMean Finset.univ
      (fun j : Fin (q+1) => registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j))))
    ∀ (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
    (∀ o : L, let e := site.chart o
      let changed := chartTensorField e (E₀.registeredGridTensor R order step atoms prim).val
      let leading := chartTensorField e site.demand.val - chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference sourceMean.field)
      let strain := chartTensorField e (linearStrain (I:=IM) site.σ site.reference signedMean.field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) u v)
          z k site.δ ((3*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave stage m rates (registeredFirstMovement raw)
      U U U (0:Fin 2).castSucc) := by

  classical
  intro win par N w J v d exp within deep enough rooms targets O A ampFee sheet tensorFee reader price
    full «hull» ordinary gaussian initialJet Dₜ density Dₙ amp force cost transport firstFee signedFee pre raw
    low sourceMean signedMean step atoms prim components waves U
  obtain ⟨c,means,⟨source⟩,combined,width,loss,movement,err⟩ :=
    H₁.registered_elected_table_sources (codim:=codim) (spatialLoss:=spatialLoss) R E₀
      dual basis phase wave stage m order depth q initial rates early det dim power tags angles
      massCap intensity tariff freq p J₀ scalar t hw bumps small count rate value mass joint M₀ γ slow
      positive mpos hγ oneSlow m₀ slots number P supp germs B K joint₀ fee rows counts
      exp within deep enough rooms targets full «hull» ordinary gaussian initialJet low
  exact E₀.registered_elected_mean (q:=codim) R dual basis phase wave stage m order rates raw loss
    sourceMean signedMean means source combined step atoms prim width movement low err components waves

#print axioms ReachedGaussianTarget.registered_elected_table_mean_paid

end ElectedMeanSources

end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
