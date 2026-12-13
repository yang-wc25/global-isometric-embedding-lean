import CriticalEmbedding.Feedback.IntegralDepth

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

private theorem registered_return_sum {I : Type*} [Fintype I]
    {N : ℕ} {w : Pos} {O : Set X} (op : IsOpen O)
    (f : I → X → ℝ) (fee : I → ℝ) (paid : ∀ j, JetBudget N w O O (f j) (fee j)) :
    JetBudget N w O O (fun z => ∑ j, f j z) (∑ j, fee j) := by
  refine ⟨ContDiffOn.sum (s:=Finset.univ) (fun j _ => (paid j).1),
    Finset.sum_nonneg (fun j _ => (paid j).2.1),?_⟩
  intro k hk z hz
  rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
    ((paid j).1.contDiffAt (op.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le k)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (paid j).2.2 k hk z hz

private theorem ReachedGaussianPartition.registered_grid_regular (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (ob:OpenPartialHomeomorph M X) (maximal:ob∈IsManifold.maximalAtlas IM ∞ M)
    (c:X) (hc:c∈(E₀.equation R i).domain) (jac:ℝ) (k:ℕ) :
    let d:=Real.sqrt (h^x)
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
    ContinuousOn (fun q:X×P.commonBody=>iteratedFDeriv ℝ k (U.chartMean ob q.2) q.1) (ob.target ×ˢ univ):=by
  intro d G P U
  let ν:=2*par.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let row:=E₀.unitPacket R order i a
  let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
  let mark:=fun θ:Θ=>row.raw (θ,(d,c))
  have buf:(d,c)∈row.buffer:=by rw [(E₀.unitPacket_cylinder R order i a).1];exact hc
  have legal:d∈Ioc 0 (Q.plan a).cap:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),
    ((E₀.admitsBand_iff R order par band hh i a).mp admitted).2⟩
  have sr:PolynomialMarkSmooth mark:=by
    let Φ:=fun θ:Θ=>(θ,(d,c))
    have smooth:ContDiff ℝ ∞ Φ:=contDiff_id.prodMk contDiff_const
    exact ⟨row.smooth.width.comp smooth,row.smooth.weight.comp smooth,row.smooth.frequency.comp smooth,
      row.smooth.damping.comp smooth,row.smooth.chirp.comp smooth,
      fun l=>(row.smooth.realCoeff l).comp smooth,fun l=>(row.smooth.imagCoeff l).comp smooth⟩
  have footprint:tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1];exact (E₀.subordinate i).trans inter_subset_left
  let gain:=jac*(P.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)
  exact gaussian_amplitude_observer_jets (Q.plan a) legal (row.placed _ buf) mark sr (row.marks _ buf)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint gain ob maximal k

private theorem ReachedGaussianPartition.registered_grid_integrable (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (ob:OpenPartialHomeomorph M X) (maximal:ob∈IsManifold.maximalAtlas IM ∞ M) (z:X) (hz:z∈ob.target)
    (c:X) (hc:c∈(E₀.equation R i).domain) (jac:ℝ) :
    let d:=Real.sqrt (h^x)
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
    Integrable (fun θ=>U.chartMean ob θ z) G.law₀:=by
  intro d G P U
  have smooth:=E₀.registered_grid_regular R order p C par band hh i a admitted ob maximal c hc jac 0
  let forget:=continuousMultilinearCurryFin0 ℝ X (ChartForm X)
  have atSite:Continuous (fun θ:P.commonBody=>iteratedFDeriv ℝ 0 (U.chartMean ob θ) z):=
    smooth.comp_continuous (continuous_const.prodMk continuous_id) (fun θ=>⟨hz,mem_univ _⟩)
  have cont:=forget.continuous.comp atSite
  change Continuous (fun θ:P.commonBody=>forget (forget.symm (U.chartMean ob θ z))) at cont
  simp only [LinearIsometryEquiv.apply_symm_apply] at cont
  letI:CompactSpace P.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
  letI:=G.law₀_finite
  exact cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianTarget.registered_two_width_return
    (order p N q Ngrid : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate cap : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate cap)
    (test : Fin n) (u v : X) (w : Pos) (one : (w:ℝ) ≤ 1) (bump : Pos) (wb : (w:ℝ) ≤ bump) (bumps : E₀.PhysicalBumps R bump)
    (mass density joint : ℝ) (mpos : 1 ≤ mass) (step : Pos)
    (adm : E₀.admitsBand R order par x site.amplitude i a) :
    let G := E₀.gaussian R order i
    let P := (R i.val).packet
    let d := Real.sqrt (site.amplitude^x)
    let K := closedBall (R i.val).center (E₀.width i.val)
    let Z := ball (R i.val).center (E₀.width i.val/2)
    let α := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let row := H₁.coefficient R E₀ order 1 0 i a
    let ν := 2*par.β/x
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let factor := fun s : Fin 4 => d^(maskedMomentDegree s-maskedCutDerivativeCount s) *
      (d/(bump:ℝ))^(maskedCutDerivativeCount s)
    let fees := fun (s : Fin 4) (k : Fin (N+1)) =>
      originalFrozenGridFees n N (q+4) k.val Ngrid test (maskedMomentSlot u v s) rate cap ν mass joint
        positive (physical_band_radius par band).1
    let lattice := fun s : Fin 4 => max 1 ((P.density a:ℝ)*density) *
      ((d/(w:ℝ))^(q+4+1) * (∑ k, (fees s k).1) + ((step:ℝ)/d)^Ngrid * (∑ k, (fees s k).2))
    let taylor := fun s : Fin 4 => physicalGroundTaylorFee mass density joint rate cap ν positive
      (physical_band_radius par band).1 test (maskedMomentSlot u v s) N (q+4-maskedMomentDegree s)
    let fee₁ := ∑ s, |factor s| * (2^N * mask * lattice s)
    let fee₂ := ∑ s, factor s * (2^N * mask * ((d/(w:ℝ))^(q+4-maskedMomentDegree s+1)*taylor s))
    let result := H₁.registeredSignedGrid R E₀ order p C par band i a d step u v -
      truncatedMaskedSlot G a row α u v (q+4) d
    G.law₀.real univ ≤ mass → (P.density a:ℝ) ≤ mass →
    WeightedJetBound (N+(q+5)) w K (H₁.densityRead R E₀ order 1 0 i a) density →
    (∀ U ⊆ P.window, P.JointCoefficientPrice (N+(q+5)) w U joint) →
    d ≤ (w:ℝ) → (step:ℝ) ≤ d → (∀ c ∈ K, 0 < E₀.actualStrength R order p C i a d c) →
    ContDiffOn ℝ N result Z ∧ WeightedJetBound N ⟨d^2,by
      exact pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) _⟩ Z result (fee₁+fee₂) := by
  classical
  intro G P d K Z α row ν amp mask factor fees lattice taylor fee₁ fee₂ result
    lawMass sheetMass paid gaussian small fine floor
  letI := G.law₀_finite
  have dd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  let δ : Pos := ⟨d^2,pow_pos dd _⟩
  have within : (δ:ℝ) ≤ w := by
    change d^2 ≤ (w:ℝ)
    rw [pow_two]
    exact (mul_le_of_le_one_right dd.le (small.trans one)).trans small
  let slot := fun s => maskedMomentSlot u v s
  let V := fun s => cutTranslatedPacketSlot (H₁.registeredSignedMenu R E₀ order i a)
    (slot s) (site.amplitude^par.β)
  let field := fun s => frozenSourceGridError G.law₀ (V s) K (isCompact_closedBall _ _) step d
  let cut₁ := fun s => scaledMaskedMultiplier α (bump:ℝ) u v s
  let f := fun s z => factor s • (cut₁ s z • field s z)
  let center := finiteWidthMaskedSlot G a row α u v d (site.amplitude^par.β)
  let discrete := H₁.registeredSignedGrid R E₀ order p C par band i a d step u v
  let poly := truncatedMaskedSlot G a row α u v (q+4) d
  have mk := E₀.selected_mask_prices R i bump δ bumps (within.trans wb) site.smallScale u v N
  have half : Z ⊆ K := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le))
  have into : K ⊆ (E₀.equation R i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have smooth (s) : ContDiff ℝ ∞ (field s) :=
    registered_signed_frozen_smooth G.law₀ G.compactAngle (V s)
      (cutTranslatedPacketSlot_regular _ test _ _) K (isCompact_closedBall _ _) step d
  have masks (s) : ContDiff ℝ ∞ (cut₁ s) := contDiff_const.mul
    (registered_signed_mask_smooth α ((E₀.amplitude_data R).2.2.1 i).1 u v s)
  have coeff := H₁.coefficient_density_spatial_price R E₀ order 1 0 i a (N+(q+5)) w K density paid
  have each (s : Fin 4) : ForcingJet N δ Z Z (f s) (|factor s| * (2^N*mask*lattice s)) := by
    have budget := H₁.original_grid_error_price R E₀ order 1 0 i a cut par band rate cap positive early
      test (slot s) N (q+4) Ngrid w one ((P.density a:ℝ)*density) joint mass lawMass coeff gaussian
      site.amplitude site.positive adm small step fine
    have base : ForcingJet N δ Z Z (field s) (lattice s) :=
      ⟨(smooth s).contDiffOn,(smooth s).contDiffOn.of_le (by simp),budget.1,
        fun k hk z hz => budget.2 k hk z (ball_subset_closedBall hz)⟩
    have mult : ForcingJet N δ Z Z (cut₁ s) mask :=
      ⟨(masks s).contDiffOn,(masks s).contDiffOn.of_le (by simp),(mk s).1,
        fun k hk z hz => (mk s).2 k hk z (into (half hz))⟩
    exact ForcingJet.scale isOpen_ball Subset.rfl (factor s)
      (ForcingJet.product isOpen_ball Subset.rfl mult base)
  have grid : ForcingJet N δ Z Z (discrete - center) fee₁ := by
    refine ForcingJet.congr isOpen_ball Subset.rfl (ForcingJet.sum isOpen_ball Subset.rfl Finset.univ
      f (fun s => |factor s| * (2^N*mask*lattice s)) (fun s _ => each s)) ?_
    intro z hz
    have eqn := H₁.registered_signed_grid_difference R E₀ order p C par band i a adm test u v step floor hz
    refine eqn.trans (Finset.sum_congr rfl ?_)
    intro s _
    have cnt : maskedCutDerivativeCount s ≤ maskedMomentDegree s := by fin_cases s <;> decide
    have buy : factor s * (bump:ℝ)^(maskedCutDerivativeCount s) = d^(maskedMomentDegree s) := by
      dsimp only [factor]
      rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ bump.property.ne'),← pow_add,Nat.sub_add_cancel cnt]
    change d^(maskedMomentDegree s) * (maskedMomentMultiplier α u v s z * field s z) = f s z
    dsimp only [f,cut₁,scaledMaskedMultiplier,smul_eq_mul]
    rw [← buy]
    ring
  have physical : ContDiffOn ℝ N (center - poly) Z ∧ WeightedJetBound N w Z (center - poly) fee₂ :=
    H₁.paid_physical_position R E₀ order 1 0 i a cut par band rate cap positive early test u v
      N q w bump one wb bumps site.smallScale mass density joint mpos lawMass sheetMass paid gaussian
      site.amplitude site.positive adm
  have down := weighted_jet_scale_comparison (center - poly) Z w δ N physical.2
    (cap:=1) le_rfl (by rw [one_mul]; exact within)
  have part : JetBudget N δ Z Z (center - poly) fee₂ :=
    ⟨physical.1,by simpa only [one_pow,one_mul] using down⟩
  have sum := JetBudget.add isOpen_ball (Subset.rfl : Z ⊆ Z) grid.budget part
  rw [sub_add_sub_cancel] at sum
  exact sum

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianTarget.registered_two_width_padding
    (order p m N : ℕ) (fit : m ≤ p) (i : ↥E₀.labels)
    (count : ℕ) (counted : (R i.val).packet.count ≤ count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (p₀ p₁ : Fin n) (w : Pos) (one : (w:ℝ) ≤ 1) (bump : Pos) (wb : (w:ℝ) ≤ bump) (bumps : E₀.PhysicalBumps R bump)
    (mass density joint : ℝ) (mpos : 1 ≤ mass) (d : ℝ) :
    let e := site.chart (owner i.val)
    let G := E₀.gaussian R order i
    let O := (E₀.equation R i).domain
    let α := materialChartPart e (E₀.amplitude R i)
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let cost := fun k => (count:ℝ) * ∑ s : Fin 4, 2^N * mask *
      physicalWidthCoefficientFee mass density joint rate value positive p₀
        (maskedMomentSlot u v s) N (k-maskedMomentDegree s)
    let read := fun k z => chartTensorField e (H₁.contribution R E₀ order 1 k 0 i).val z u v
    let excess := fun z => d^m * ((∑ a, truncatedMaskedSlot G a
      (H₁.coefficient R E₀ order 1 0 i a) α u v (p-m+4) d z) -
      ∑ l ∈ Finset.range (p-m+1), d^l * read l z)
    G.law₀.real univ ≤ mass → (∀ a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ a, WeightedJetBound (N+p+5-m) w O (H₁.densityRead R E₀ order 1 0 i a) density) →
    (∀ U ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice (N+p+5-m) w U joint) →
    JetBudget N w O O excess (∑ k ∈ Finset.range 4,
      |d^m * (d/(w:ℝ))^(p-m+1+k)| * cost (p-m+1+k)) := by
  intro e G O α u v amp mask cost read excess law sheets weights prices
  have op : IsOpen O := (E₀.equation R i).openDomain
  let part := fun (k : ℕ) z => d^m * (d^(p-m+1+k) * read (p-m+1+k) z)
  have each (k : ℕ) (hk : k ∈ Finset.range 4) :
      JetBudget N w O O (part k) (|d^m * (d/(w:ℝ))^(p-m+1+k)| * cost (p-m+1+k)) := by
    have need : N+(p-m+1+k) ≤ N+p+5-m := by
      have low := Finset.mem_range.mp hk
      omega
    have shorter (a) : WeightedJetBound (N+(p-m+1+k)) w O
        (H₁.densityRead R E₀ order 1 0 i a) density :=
      ⟨(weights a).1,fun j hj => (weights a).2 j (hj.trans need)⟩
    have raw : ∀ U ⊆ (R i.val).packet.window,
        (R i.val).packet.JointCoefficientPrice (N+(p-m+1+k)) w U joint := by
      intro U hU label size orig same l
      have h := prices U hU label size orig same l
      exact ⟨h.1,fun j hj => h.2 j (hj.trans need)⟩
    have base := H₁.paid_contribution_slot R E₀ order 1 (p-m+1+k) 0 i count counted cut rate value
      positive early p₀ p₁ N bump w wb one O op Subset.rfl mass density joint mask mpos
      law sheets shorter raw (E₀.selected_mask_prices R i bump w bumps wb site.smallScale u v N)
    have same : part k = (d^m * (d/(w:ℝ))^(p-m+1+k)) •
        (fun z => (w:ℝ)^(p-m+1+k) * read (p-m+1+k) z) := by
      funext z
      dsimp only [part,Pi.smul_apply,smul_eq_mul]
      rw [mul_assoc (d^m) ((d/(w:ℝ))^(p-m+1+k)),← mul_assoc ((d/(w:ℝ))^(p-m+1+k)),
        div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
    rw [same]
    exact JetBudget.const_smul op Subset.rfl _ base
  have same : EqOn excess (fun z => ∑ k ∈ Finset.range 4, part k z) O := by
    intro z hz
    let coeff := H₁.coefficient R E₀ order 1 0 i
    have atDegree (l : ℕ) :
        (∑ a, originalMaskedCoefficient G a (coeff a) α u v l z) = read l z :=
      (material_table_masked_coefficient G (E₀.energy R order i) coeff α p₀ p₁
        (H₁.thick R E₀ order 1 0 i) l ⟨z,hz⟩).trans
          (H₁.contribution_slot R E₀ order 1 l 0 i ⟨z,hz⟩ p₀ p₁).symm
    have poly : (∑ a, truncatedMaskedSlot G a (coeff a) α u v (p-m+4) d z) =
        ∑ l ∈ Finset.range (p-m+1+4), d^l * read l z := by
      simp_rw [truncatedMaskedSlot_coefficients]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum,atDegree]
    dsimp only [excess,part]
    rw [poly, Finset.sum_range_add,add_sub_cancel_left,Finset.mul_sum]
  refine ⟨(ContDiffOn.sum (s:=Finset.range 4) (fun k hk => (each k hk).1)).congr same,
    Finset.sum_nonneg (fun k hk => (each k hk).2.1), ?_⟩
  intro l hl z hz
  rw [((same.eventuallyEq_of_mem (op.mem_nhds hz)).iteratedFDeriv ℝ l).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun k hk =>
      ((each k hk).1.contDiffAt (op.mem_nhds hz)).of_le (by exact_mod_cast hl))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le l)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => (each k hk).2.2 l hl z hz

def ReachedGaussianPartition.registeredSpatialFee
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (rate cap : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X) (w bump step : Pos)
    (mass density joint : ℝ) : ℝ :=
    let P := (R i.val).packet
    let d := Real.sqrt (site.amplitude^x)
    let ν := 2*par.β/x
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let factor := fun s : Fin 4 => d^(maskedMomentDegree s-maskedCutDerivativeCount s) *
      (d/(bump:ℝ))^(maskedCutDerivativeCount s)
    let fees := fun (s : Fin 4) (k : Fin (N+1)) =>
      originalFrozenGridFees n N (q+4) k.val Ngrid test (maskedMomentSlot u v s) rate cap ν mass joint
        positive (physical_band_radius par band).1
    let lattice := fun s : Fin 4 => max 1 ((P.density a:ℝ)*density) *
      ((d/(w:ℝ))^(q+4+1) * (∑ k, (fees s k).1) + ((step:ℝ)/d)^Ngrid * (∑ k, (fees s k).2))
    let taylor := fun s : Fin 4 => physicalGroundTaylorFee mass density joint rate cap ν positive
      (physical_band_radius par band).1 test (maskedMomentSlot u v s) N (q+4-maskedMomentDegree s)
    let fee₁ := ∑ s, |factor s| * (2^N * mask * lattice s)
    let fee₂ := ∑ s, factor s * (2^N * mask * ((d/(w:ℝ))^(q+4-maskedMomentDegree s+1)*taylor s))
    fee₁+fee₂

def registeredPaddingFee (N q count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (p₀ p₁ : Fin n) (w : Pos) (mass density joint d amp : ℝ) : ℝ :=
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let cost := fun k => (count:ℝ) * ∑ s : Fin 4, 2^N * mask *
      physicalWidthCoefficientFee mass density joint rate value positive p₀
        (maskedMomentSlot u v s) N (k-maskedMomentDegree s)
    ∑ k ∈ Finset.range 4, |(d/(w:ℝ))^(q+1+k)| * cost (q+1+k)

set_option maxHeartbeats 40000000 in
theorem ReachedGaussianTarget.registered_integral_remainder
    (order p q N Ngrid : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (count : ℕ) (counted : (R i.val).packet.count ≤ count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)

    (p₀ p₁ : Fin n) (w bump step : Pos) (one : (w:ℝ) ≤ 1) (wb : (w:ℝ) ≤ bump)
    (bumps : E₀.PhysicalBumps R bump) (mass density joint : ℝ) (mpos : 1 ≤ mass)
    (adm : ∀ a, E₀.admitsBand R order par x site.amplitude i a) :
    let d := Real.sqrt (site.amplitude^x)
    let δ : Pos := ⟨d^2,pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) _⟩
    let Z := ball (R i.val).center (E₀.width i.val/2)
    let K := closedBall (R i.val).center (E₀.width i.val)
    let e := site.chart (owner i.val)
    let G := E₀.gaussian R order i
    let O := (E₀.equation R i).domain
    let α := materialChartPart e (E₀.amplitude R i)
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let read := fun k z => chartTensorField e (H₁.contribution R E₀ order 1 k 0 i).val z u v

    let fee := fun a => E₀.registeredSpatialFee R i a N q Ngrid par band rate value positive p₀ u v
      w bump step mass density joint
    let padding := registeredPaddingFee N q count rate value positive p₀ p₁ w mass density joint d amp
    G.law₀.real univ ≤ mass → (∀ a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ a, WeightedJetBound (N+q+5) w O (H₁.densityRead R E₀ order 1 0 i a) density) →
    (∀ U ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice (N+q+5) w U joint) →
    d ≤ (w:ℝ) → (step:ℝ) ≤ d → (∀ a, ∀ c ∈ K, 0 < E₀.actualStrength R order p C i a d c) →
    JetBudget N δ Z Z (fun z =>
      (∑ a, H₁.registeredSignedGrid R E₀ order p C par band i a d step u v z) -
        ∑ l ∈ Finset.range (q+1), d^l * read l z) ((∑ a, fee a) + padding) := by
  classical
  intro d δ Z K e G O α u v amp read fee padding law sheets weights prices narrow fine floor
  let grid := fun a => H₁.registeredSignedGrid R E₀ order p C par band i a d step u v
  let trunc := fun a => truncatedMaskedSlot G a (H₁.coefficient R E₀ order 1 0 i a) α u v (q+4) d
  let poly := fun z => ∑ l ∈ Finset.range (q+1), d^l * read l z
  have sub : K ⊆ O := (E₀.buffer i.val).2.trans inter_subset_left
  have each (a) : JetBudget N δ Z Z (grid a - trunc a) (fee a) := by
    have raw := H₁.registered_two_width_return R E₀ order p N q Ngrid C par band i a cut rate value
      positive early p₀ u v w one bump wb bumps mass density joint mpos step (adm a)
      law (sheets a) (by
        rw [← Nat.add_assoc]
        exact ⟨(weights a).1,fun k hk z hz => (weights a).2 k hk z (sub hz)⟩)
      (by rw [← Nat.add_assoc]; exact prices) narrow fine (floor a)
    exact raw
  have first := registered_return_sum (N:=N) (w:=δ) (O:=Z) isOpen_ball
    (fun a => grid a - trunc a) fee each
  have rest : JetBudget N w O O (fun z => (∑ a, trunc a z) - poly z) padding := by
    simpa only [Nat.sub_zero,pow_zero,one_mul] using
      H₁.registered_two_width_padding R E₀ order q 0 N (Nat.zero_le _) i count counted cut
        rate value positive early p₀ p₁ w one bump wb bumps mass density joint mpos d law sheets
        weights prices
  have inside : Z ⊆ O := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le))).trans sub
  have dw : (δ:ℝ) ≤ w := by
    change d^2 ≤ (w:ℝ)
    rw [sq]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (narrow.trans one)).trans narrow
  have last : JetBudget N δ Z Z (fun z => (∑ a, trunc a z) - poly z) padding :=
    ⟨rest.1.mono inside,rest.2.1,fun k hk z hz =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le dw k)
        (norm_nonneg _)).trans (rest.2.2 k hk z (inside hz))⟩
  have full := JetBudget.add isOpen_ball (Subset.rfl : Z ⊆ Z) first last
  have eq : (fun z => ∑ a, (grid a - trunc a) z) + (fun z => (∑ a, trunc a z) - poly z) =
      (fun z => (∑ a, grid a z) - poly z) := by
    funext z
    simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_sub_distrib,sub_add_sub_cancel]
  rw [eq] at full
  exact full

variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

variable (Hᵣ : ReachedGaussianTarget Rᵣ Eᵣ)

def ReachedGaussianPartition.registeredAngleFee
    (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count)
    (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (test : Fin n) (u v : X) (degree N : ℕ) (cost coord : ℝ) : ℝ :=
    let P := (Rᵣ i.val).packet
    let ν:=2*par.β/x
    let amplitude:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let μ:=radialMomentHaar arity
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
    let B:=∑s:Fin 4,2^N*mask*(∑k:Fin (N+1),|per s k.val|)

    |B| * P.samplingRadius^(degree+1)

set_option maxHeartbeats 40000000 in
theorem ReachedGaussianTarget.registered_angular_remainder
    (order p:ℕ) (C:ℝ) (i:↥Eᵣ.labels) (a:Fin (Rᵣ i.val).packet.count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds (Rᵣ i.val).packet.samplingRadius rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:Eᵣ.admitsBand Rᵣ order par x site.amplitude i a) (test:Fin n) (u v:X)
    (degree slots N:ℕ) (cost coord:ℝ) (paid:∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)

    (w step : Pos) (bumps : Eᵣ.PhysicalBumps Rᵣ w)
    (rule : RadialFixedMomentPacket arity degree slots) :
    let d := Real.sqrt (site.amplitude^x)
    let δ : Pos := ⟨d^2,pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) _⟩
    let space := ((step:ℝ)/d)^n
    let e := site.chart (owner i.val)
    let G := Eᵣ.gaussian Rᵣ order i
    let Q := Eᵣ.radialSiteMomentAtoms Rᵣ order i arity selected rule
    let B := Eᵣ.registeredAngleFee Rᵣ i a rate value positive arity par band test u v degree N cost coord
    d ≤ (w:ℝ) → d ≤ 1 → ∀ c ∈ (Eᵣ.equation Rᵣ i).domain,
    let strength := Eᵣ.actualStrength Rᵣ order p C i a d c
    let U := Eᵣ.chargedBandPrimary Rᵣ order p C par band i a d space c
    let gain := Hᵣ.densityRead Rᵣ Eᵣ order 1 0 i a c
    let err := fun z => Q.diagonal U e z u v - ∫ θ, U.chartMean e θ z u v ∂G.law₀
    0 < strength → ∀ density, |gain| ≤ density →
    JetBudget N δ e.target e.target ((gain/strength) • err) (space*density*B) := by
  classical
  intro d δ space e G Q B within small c hc strength U gain err pos density bound
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  have sp : 0 ≤ space := pow_nonneg (div_nonneg step.property.le dp.le) _
  have dn := (abs_nonneg _).trans bound
  have atlas := signedObserverAtlas (site:=site) (owner i.val)
  let P := (Rᵣ i.val).packet
  letI : CompactSpace P.commonBody := isCompact_iff_compactSpace.mp G.compactAngle
  letI : IsFiniteMeasure G.law₀ := G.law₀_finite
  have sm : ContDiffOn ℝ ∞ (fun z => ∫ θ, U.chartMean e θ z ∂G.law₀) e.target := by
    apply contDiffOn_infty.2
    intro m
    let obs : NativeMeanObservation P.commonBody X (ChartForm X) m :=
      U.observed e atlas ∅ isCompact_empty (empty_subset _)
        (fun k _ => Eᵣ.registered_grid_regular Rᵣ order p C par band site.positive i a admitted
          e atlas c hc space k)
    exact obs.mean_regular G.law₀
  have reg : ContDiffOn ℝ ∞ err e.target := by
    have scalar : ContDiffOn ℝ ∞ (fun z => (Q.diagonal U e z -
        ∫ θ, U.chartMean e θ z ∂G.law₀) u v) e.target :=
      (((Q.diagonal_smooth U e atlas).sub sm).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    refine scalar.congr ?_
    intro z hz
    have hi := Eᵣ.registered_grid_integrable Rᵣ order p C par band site.positive i a admitted
      e atlas z hz c hc space
    have eq : (∫ θ, U.chartMean e θ z ∂G.law₀) u v = ∫ θ, U.chartMean e θ z u v ∂G.law₀ :=
      ((CriticalEmbedding.Convergence.Smoothing.bilinearEvaluation u v).integral_comp_comm hi).symm
    change Q.diagonal U e z u v - _ = Q.diagonal U e z u v - (∫ θ, U.chartMean e θ z ∂G.law₀) u v
    rw [eq]
  have rr : 0 ≤ P.samplingRadius := P.radius_pos.le
  have bn : 0 ≤ B := mul_nonneg (abs_nonneg _) (pow_nonneg rr _)
  refine ⟨(reg.const_smul _).of_le (by simp),mul_nonneg (mul_nonneg sp dn) bn,?_⟩
  intro k hk z hz
  let y := siteOffset d z c
  have back : c + d • y = z := by
    dsimp only [y,siteOffset]
    rw [smul_smul,mul_inv_cancel₀ dp.ne',one_smul]
    abel
  have paid := Hᵣ.registered_signed_radial_price Rᵣ Eᵣ order p C i a cut rate value positive early
    arity selected par band site.positive admitted test u v degree slots N cost coord paid one forward
    backward rule w within bumps site.smallScale space sp c hc pos y (back.symm ▸ hz) k hk
  have width : (δ:ℝ) = site.amplitude^x := Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)

  have atZ : ContDiffAt ℝ k err z := (reg.contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' atZ,width]
  rw [back] at paid
  refine paid.trans ?_
  have decay : Real.exp (-(rate/2)*‖y‖^2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [positive]) (sq_nonneg _))
  have compare (A : ℝ) :
      d^k * (space * |gain| * A * P.samplingRadius^(degree+1) * Real.exp (-(rate/2)*‖y‖^2)) ≤
      space * density * (|A| * P.samplingRadius^(degree+1)) := by
    have maj := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_abs_self A) (mul_nonneg sp (abs_nonneg gain))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound sp) (abs_nonneg _)))
      (pow_nonneg rr (degree+1))
    rw [← mul_assoc (space*density)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right maj (Real.exp_pos _).le) (pow_nonneg dp.le k)).trans ?_
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ dp.le small)).trans
      (mul_le_of_le_one_right (by positivity) decay)
  exact compare _


def ReachedGaussianPartition.registeredOwnerFee
    (i : ↥Eᵣ.labels) (N q Ngrid count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (degree : ℕ) (cost coord : ℝ) (p₀ p₁ : Fin n) (w bump step : Pos)
    (mass density joint : ℝ) : ℝ :=
  let d := Real.sqrt (site.amplitude^x)
  let u := nativeSlotBasis n p₀
  let v := nativeSlotBasis n p₁
  let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
  let idx := (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i step)).symm
  let ang := fun l => ((step:ℝ)/d)^n*density*
    Eᵣ.registeredAngleFee Rᵣ i (idx l).1 rate value positive arity par band p₀ u v degree N cost coord
  let spatial := fun a => Eᵣ.registeredSpatialFee Rᵣ i a N q Ngrid par band rate value positive p₀ u v
    w bump step mass density joint
  (∑ l, ang l) + ((∑ a, spatial a) +
    registeredPaddingFee N q count rate value positive p₀ p₁ w mass density joint d amp)

def ReachedGaussianTarget.registeredOwnerDifference
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (ob : OpenPartialHomeomorph M X) (z : X) : ChartForm X :=
  let d := Real.sqrt (site.amplitude^x)
  let idx := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
  let frozen := E₀.chargedGridPrimary R order p C par band i d step
  let c := fun l => physicalLatticeSite (step:ℝ) (idx l).2.val
  let gain := fun l => H₁.densityRead R E₀ order 1 0 i (idx l).1 (c l) /
    E₀.actualStrength R order p C i (idx l).1 d (c l)
  (∑ l, gain l • (atoms l).diagonal (frozen l) ob z) -
    ∑ k ∈ Finset.range (q+1), d^k • chartTensorField ob (H₁.contribution R E₀ order 1 k 0 i).val z

set_option maxHeartbeats 70000000 in
theorem ReachedGaussianTarget.registered_owner_remainder
    (order p q N Ngrid : ℕ) (C : ℝ) (i : ↥Eᵣ.labels)
    (count : ℕ) (counted : (Rᵣ i.val).packet.count ≤ count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)

    (admitted : ∀ a, Eᵣ.admitsBand Rᵣ order par x site.amplitude i a)
    (degree slots:ℕ) (cost coord:ℝ) (paid:∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)

    (p₀ p₁ : Fin n) (w bump step : Pos) (oneW : (w:ℝ) ≤ 1) (wb : (w:ℝ) ≤ bump)
    (bumps : Eᵣ.PhysicalBumps Rᵣ bump) (mass density joint : ℝ) (mpos : 1 ≤ mass)
    (rule : Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)) →
      RadialFixedMomentPacket arity degree slots) :
    let d := Real.sqrt (site.amplitude^x)
    let δ : Pos := ⟨d^2,pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) _⟩
    let Z := ball (Rᵣ i.val).center (Eᵣ.width i.val/2)
    let K := closedBall (Rᵣ i.val).center (Eᵣ.width i.val)
    let O := (Eᵣ.equation Rᵣ i).domain
    let G := Eᵣ.gaussian Rᵣ order i
    let Q := fun l => Eᵣ.radialSiteMomentAtoms Rᵣ order i arity selected (rule l)
    let e := site.chart (owner i.val)
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    G.law₀.real univ ≤ mass → (∀ a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass) →
    (∀ a, WeightedJetBound (N+q+5) w O (Hᵣ.densityRead Rᵣ Eᵣ order 1 0 i a) density) →
    (∀ U ⊆ (Rᵣ i.val).packet.window, (Rᵣ i.val).packet.JointCoefficientPrice (N+q+5) w U joint) →
    d ≤ (w:ℝ) → (step:ℝ) ≤ d → (∀ a, ∀ c ∈ K, 0 < Eᵣ.actualStrength Rᵣ order p C i a d c) →
    JetBudget N δ Z Z (fun z =>
      Hᵣ.registeredOwnerDifference Rᵣ Eᵣ order p q C par band step i Q e z u v)
      (Eᵣ.registeredOwnerFee Rᵣ i N q Ngrid count rate value positive arity par band degree cost coord
        p₀ p₁ w bump step mass density joint) := by
  classical
  intro d δ Z K O G Q e u v law sheets weights prices narrow fine floor
  let idx := (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i step)).symm
  let c := fun l => physicalLatticeSite (step:ℝ) (idx l).2.val
  let frozen := Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
  let gain := fun l => Hᵣ.densityRead Rᵣ Eᵣ order 1 0 i (idx l).1 (c l) /
    Eᵣ.actualStrength Rᵣ order p C i (idx l).1 d (c l)
  let raw := fun l z => ∫ θ, (frozen l).chartMean e θ z u v ∂G.law₀
  let ang := fun l => gain l • (fun z => (Q l).diagonal (frozen l) e z u v - raw l z)
  let fee := fun l => ((step:ℝ)/d)^n*density*
    Eᵣ.registeredAngleFee Rᵣ i (idx l).1 rate value positive arity par band p₀ u v degree N cost coord
  have sub : K ⊆ O := (Eᵣ.buffer i.val).2.trans inter_subset_left
  have inside : Z ⊆ e.target := ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self (Eᵣ.buffer i.val).1.le))).trans sub).trans
      (Eᵣ.equation Rᵣ i).inside
  have each (l) : JetBudget N δ Z Z (ang l) (fee l) := by
    have hc : c l ∈ K := (mem_physicalLatticeSites K (isCompact_closedBall _ _) step _).mp
      (idx l).2.property
    have bound : |Hᵣ.densityRead Rᵣ Eᵣ order 1 0 i (idx l).1 (c l)| ≤ density := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (weights (idx l).1).2 0 (Nat.zero_le _) (c l) (sub hc)
    have jet := Hᵣ.registered_angular_remainder Rᵣ Eᵣ order p C i (idx l).1 cut rate value positive
      (by rw [(Rᵣ i.val).sample_eq]; exact early) arity selected par band (admitted (idx l).1)
      p₀ u v degree slots N cost coord paid one forward backward bump step bumps (rule l)
      (narrow.trans wb) (narrow.trans oneW) (c l) (sub hc) (floor _ _ hc) density bound
    exact ⟨jet.1.mono inside,jet.2.1,fun k hk z hz => jet.2.2 k hk z (inside hz)⟩
  have angle := registered_return_sum (O:=Z) (N:=N) (w:=δ) isOpen_ball ang fee each
  have integral := Hᵣ.registered_integral_remainder Rᵣ Eᵣ order p q N Ngrid C par band i count counted cut
    rate value positive early p₀ p₁ w bump step oneW wb bumps mass density joint mpos admitted law
    sheets weights prices narrow fine floor
  have total := JetBudget.add isOpen_ball (Subset.rfl : Z ⊆ Z) angle integral
  let read := fun k z => chartTensorField e (Hᵣ.contribution Rᵣ Eᵣ order 1 k 0 i).val z u v
  have reindex (z : X) : (∑ l, gain l * raw l z) =
      ∑ a, Hᵣ.registeredSignedGrid Rᵣ Eᵣ order p C par band i a d step u v z := by
    let I := Eᵣ.chargedGridIndex Rᵣ i step
    let term := fun j : I =>
      let y := physicalLatticeSite (step:ℝ) j.2.val
      (Hᵣ.densityRead Rᵣ Eᵣ order 1 0 i j.1 y / Eᵣ.actualStrength Rᵣ order p C i j.1 d y) *
        ∫ θ, (Eᵣ.chargedBandPrimary Rᵣ order p C par band i j.1 d (((step:ℝ)/d)^n) y).chartMean
          e θ z u v ∂G.law₀
    change (∑ l, term (idx l)) = _
    rw [idx.sum_comp]
    change (∑ j : Fin (Rᵣ i.val).packet.count × ↥(physicalLatticeSites K
      (isCompact_closedBall _ _) step), term j) = _
    rw [Fintype.sum_prod_type]
    simp only [term,Finset.sum_coe_sort,ReachedGaussianTarget.registeredSignedGrid,K,e,G]
  have eq : (fun z => Hᵣ.registeredOwnerDifference Rᵣ Eᵣ order p q C par band step i Q e z u v) =
      (fun z => ∑ l, ang l z) + (fun z =>
        (∑ a, Hᵣ.registeredSignedGrid Rᵣ Eᵣ order p C par band i a d step u v z) -
          ∑ k ∈ Finset.range (q+1), d^k * read k z) := by
    funext z
    rw [Pi.add_apply,← reindex]
    change ((∑ l, gain l • (Q l).diagonal (frozen l) e z) -
      ∑ k ∈ Finset.range (q+1), d^k • chartTensorField e (Hᵣ.contribution Rᵣ Eᵣ order 1 k 0 i).val z) u v = _
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ang,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
      sub_add_sub_cancel,read]
  rw [eq]
  exact total

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_return_floor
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

    ∀ i : ↥E₀.labels, ∀ a, ∀ c ∈ closedBall (R i.val).center (E₀.width i.val),
      0 < E₀.actualStrength R order p scalar i a d c := by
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

  intro i a c hc
  have inside : c ∈ O i := (E₀.buffer i.val).2.trans inter_subset_left hc
  exact registered_iterate_positive (R:=R) (E₀:=E₀) order p depth scalar i a v d fees cash
    (fun j₀ hj => (all j₀ (hj.trans (Nat.le_add_left _ _)) i).2 a)
    (slots i) nativeWidth unit meanOrder (mtj i) ⟨_,inside⟩ (observed i inside)

def ReachedGaussianTarget.registeredWeightedStage (order : ℕ) (d : ℝ) (m : ℕ) :=
  E₀.registeredAggregateTarget R (fun _ : Fin 1 => H₁.registeredSignedStage R E₀ order m)
    (fun _ => d^m)

theorem ReachedGaussianTarget.registered_weighted_density (order : ℕ) (d : ℝ) (m : ℕ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : X) :
    (H₁.registeredWeightedStage R E₀ order d m).densityRead R E₀ order 1 0 i a z =
      d^m * (H₁.registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z := by
  simp [ReachedGaussianTarget.registeredWeightedStage,ReachedGaussianPartition.registeredAggregateTarget,
    ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
    map_smul,smul_eq_mul,Fin.sum_univ_one]

private theorem registered_return_algebra {I J V : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ) (ap : a ≠ 0)
    (u : I → ℝ) (gain : J → I → ℝ) (read prior : I → V) (poly : J → V)
    (strain : V)
    (mass : ∀ i, u i - 1 = a * ∑ m, gain m i)
    (triangle : (∑ j, u j • (a⁻¹ • (prior j - read j))) - strain = ∑ m, poly m) :
    (∑ j, u j • read j) - (∑ i, prior i) + a • strain =
      a • ∑ m, ((∑ i, gain m i • prior i) - poly m) := by
  rw [Finset.sum_sub_distrib,← triangle,Finset.sum_comm,smul_sub,Finset.smul_sum]
  have first : (∑ i, a • ∑ m, gain m i • prior i) = ∑ i, (u i - 1) • prior i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mass, mul_smul,Finset.sum_smul]
  rw [first,smul_sub,Finset.smul_sum]
  have second (i : I) : a • (u i • (a⁻¹ • (prior i - read i))) =
      u i • prior i - u i • read i := by
    rw [smul_comm a,smul_inv_smul₀ ap,smul_sub]
  simp only [second,sub_smul,one_smul,Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 70000000 in
theorem ReachedGaussianPartition.registered_aggregate_correction (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    :
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let seed := fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun i j => a * registeredSignedResponse q d density i j

    ∀ u : I₀ → ℝ, (∀ j, 0 < B j) → (∀ j, 0 < u j) →
    (∀ i, u i * B i = B i - ∑ j, u j * response i j) →
    let T := E₀.registeredAggregateTarget R seed u
    let W := fun m => T.registeredWeightedStage R E₀ order d m
    ∃ P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
      (∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
      (∀ j, E₀.PlacedMaterialGerms R order 1 0
        (T.registeredSignedStage R E₀ order j.val).tensorField (P j)) ∧
      let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
        registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j)))
      let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
      ∀ o : L,
        let ob := site.chart o
        let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
        let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
        let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (registeredSignedMeanScale a normal).field)
        let residual := fun z => a • ∑ m : Fin (q+1), ∑ i : ↥E₀.labels,
          (W m.val).registeredOwnerDifference R E₀ order p (q-m.val) C par band step i (atoms i) ob z
        EqOn (changed - base + strain) residual ob.target ∧
        ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
          (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  classical
  intro width d a frozen I₀ loc c B seed Hⱼ density response u floor pos solve T W
  let gain := fun (m : Fin (q+1)) (i : I₀) =>
    (W m.val).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) / B i
  have mass (i : I₀) : u i - 1 = a * ∑ m, gain m i := by
    have hc : c i ∈ (E₀.equation R i.1).domain :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    have per (m : Fin (q+1)) : gain m i * B i = d^m.val * ∑ j, u j * density j m.val i := by
      dsimp only [gain,W]
      rw [div_mul_cancel₀ _ (floor i).ne',T.registered_weighted_density R E₀]
      have h := E₀.registered_history_sum R seed u order m.val i.1 (c i) hc
      change (T.registeredSignedStage R E₀ order m.val).chartRead i.1 (c i) = _ at h
      simp [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
        h,density,Hⱼ,map_sum,map_smul,smul_eq_mul]
    apply mul_right_cancel₀ (floor i).ne'
    rw [sub_mul,one_mul,solve, mul_assoc,Finset.sum_mul]
    simp only [per,response,registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,
      sub_neg_eq_add,add_sub_cancel_left,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P,supp,germ,tri⟩ := T.registered_signed_triangle R E₀ order q
  refine ⟨P,supp,germ,?_⟩
  intro normal fresh o ob changed base strain residual
  have eq : EqOn (changed - base + strain) residual ob.target := by
    intro z hz
    let prior := fun i : I₀ => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob z
    let read := fun j : I₀ => (atoms j.1 j.2).diagonal (prim j.1 j.2) ob z
    let piece := fun (m : Fin (q+1)) i => ∑ k ∈ Finset.range (q-m.val+1),
      d^k • chartTensorField ob ((W m.val).contribution R E₀ order 1 k 0 i).val z
    let poly := fun m => ∑ i, piece m i
    let linear := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference normal.field) z
    have triangle : (∑ j, u j • (a⁻¹ • (prior j - read j))) - linear = ∑ m, poly m := by
      have orig : chartTensorField ob T.tensorField.val z =
          ∑ j, u j • (a⁻¹ • (prior j - read j)) := by
        dsimp only [T,ReachedGaussianPartition.registeredAggregateTarget]
        simp only [gaugeTensorSumChart,Fin.sum_univ_one,one_smul]
        exact Finset.sum_congr rfl fun j _ => congrArg (u j • ·) (congrFun
          (E₀.registered_normalized_read R width (atoms j.1 j.2) (frozen j.1 j.2)
            (prim j.1 j.2) ob) z)
      rw [← orig]
      refine ((tri d o).1 hz).trans ?_
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [poly,piece]
      rw [Finset.sum_comm (s:=(Finset.univ : Finset ↥E₀.labels)),Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_comm (d^m.val)]
      apply congrArg ((d^k) • ·)
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have same := E₀.registered_contribution_sum R
        (fun _ : Fin 1 => T.registeredSignedStage R E₀ order m.val) (fun _ => d^m.val)
        (W m.val) order k i (fun _ _ => rfl) o z hz
      simpa only [Fin.sum_univ_one] using same.symm
    have actual : changed z = ∑ j, u j • read j :=
      E₀.registered_sheet_read R order step atoms prim u pos ob z
    have original : base z = ∑ i, prior i := by
      dsimp only [base]
      rw [E₀.registered_grid_tensor_chart R order step atoms frozen ob,Fintype.sum_sigma]
    have line : strain z = a • linear := signed_scaled_strain (site:=site) a normal ob z
    change changed z - base z + strain z = _
    rw [actual,original,line]
    refine (registered_return_algebra a (pow_ne_zero _ width.property.ne') u gain read prior poly
      linear mass triangle).trans ?_
    apply congrArg (a • ·)
    apply Finset.sum_congr rfl
    intro m _
    rw [Fintype.sum_sigma]
    dsimp only [poly]
    rw [← Finset.sum_sub_distrib]
    rfl
  exact ⟨eq,fun k => eq.iteratedFDerivWithin (𝕜:=ℝ) k⟩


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
