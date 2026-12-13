import CriticalEmbedding.Feedback.CenterJets
import CriticalEmbedding.Feedback.JointGaugeMoments
import CriticalEmbedding.Feedback.ObserverNodePrices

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

section CommonKernelIntegral
open Installation.NativeAccelerationJets Metric

def registeredKernelChart (w : Pos) (z y : X) (t : X × X) : X × X :=
  (z+(w:ℝ) • t.1,y+t.2)

private theorem registered_kernel_chart_smooth (w : Pos) (z y : X) :
    ContDiff ℝ ∞ (registeredKernelChart w z y) :=
  (contDiff_const.add (contDiff_fst.const_smul (w:ℝ))).prodMk (contDiff_const.add contDiff_snd)

private theorem registered_kernel_chart_zero (w : Pos) (z y : X) :
    registeredKernelChart w z y 0 = (z,y) := by simp [registeredKernelChart]

private theorem registered_kernel_unscale (w : Pos) (H : X × X → ℝ)
    (reg : ∀ z y, ContDiffAt ℝ ∞ (H ∘ registeredKernelChart w z y) 0) : ContDiff ℝ ∞ H := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨z,y⟩
  let T := fun p : X × X => ((w:ℝ)⁻¹ • (p.1-z),p.2-y)
  have sm : ContDiff ℝ ∞ T :=
    ((contDiff_fst.sub contDiff_const).const_smul _).prodMk (contDiff_snd.sub contDiff_const)
  have atPoint : ContDiffAt ℝ ∞ (H ∘ registeredKernelChart w z y) (T (z,y)) := by
    simpa [T] using reg z y
  have same : (H ∘ registeredKernelChart w z y) ∘ T = H := by
    funext p
    simp [T,registeredKernelChart,smul_smul,w.property.ne'] <;> congr 2 <;> abel
  have h : ContDiffAt ℝ ∞ ((H ∘ registeredKernelChart w z y) ∘ T) (z,y) :=
    atPoint.comp (z,y) sm.contDiffAt
  rwa [same] at h

private theorem registered_kernel_slice (H : X × X → ℝ) (smooth : ContDiff ℝ ∞ H)
    (w d : Pos) (fine : (d:ℝ) ≤ w) (k j : ℕ) (x y : X) :
    let F := H ∘ registeredKernelChart w (x-(d:ℝ) • y) y
    (w:ℝ)^k * ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖ ≤ ‖iteratedFDeriv ℝ k F 0‖ ∧
    ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖ ≤
      ‖iteratedFDeriv ℝ (j+k) F 0‖ := by
  intro F
  have sf : ContDiff ℝ ∞ F := smooth.comp (registered_kernel_chart_smooth _ _ _)
  constructor
  · let L₀ := ContinuousLinearMap.inl ℝ X X
    have short : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => by simp [L₀])
    let g := fun t : X => H (t-(d:ℝ) • y,y)
    let f := fun t : X => g (x+t)
    have shift : iteratedFDeriv ℝ k f 0 = iteratedFDeriv ℝ k g x := by
      simpa only [add_zero] using iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=g) k x 0
    have eq : (fun t => F (0+L₀ t)) =
        f ∘ GlobalEmbedding.Continuation.slowDilation (w:ℝ) w.property.ne' := by
      funext t
      change _ = H ((x+(w:ℝ) • t)-(d:ℝ) • y,y)
      simp only [zero_add]
      change H (x-(d:ℝ) • y+(w:ℝ) • t,y+0) = _
      rw [add_zero]
      congr 2
      abel
    have bound := jointLinearPrice L₀ short F sf 0 0 k
    rw [eq,GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation f (w:ℝ) w.property,
      smul_zero,shift,map_zero,zero_add] at bound
    exact bound
  · let r₀ : Pos := ⟨(d:ℝ)/(w:ℝ),div_pos d.property w.property⟩
    have small : (r₀:ℝ) ≤ 1 := (div_le_one w.property).mpr fine
    let g := shiftedBanachSource (frozenSiteTensor H k) d x
    have eq : shiftedBanachSource (frozenSiteTensor F k) r₀ 0 = fun t => g (y+t) := by
      funext t
      let b := x-(d:ℝ) • (y+t)
      have same : (fun s : X => F (0-(r₀:ℝ) • t,s)) = fun s => H (b,y+s) := by
        funext s
        change H (x-(d:ℝ) • y+(w:ℝ) • (0-((d:ℝ)/(w:ℝ)) • t),y+s) = _
        rw [zero_sub,smul_neg,smul_smul,mul_div_cancel₀ _ w.property.ne']
        dsimp only [b]
        rw [smul_add]
        congr 2
        abel
      change iteratedFDeriv ℝ k (fun s => F (0-(r₀:ℝ) • t,s)) t =
        iteratedFDeriv ℝ k (fun s => H (b,s)) (y+t)
      rw [same]
      exact iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=fun s => H (b,s)) k y t
    have bound := movingSiteTensor_raw_bound F sf r₀ 0 0 k j
    rw [eq,iteratedFDeriv_comp_add_left,add_zero,max_eq_left small,one_pow,one_mul,smul_zero,sub_zero] at bound
    exact bound

def registeredKernelIntegral (n : ℕ) (rate price : ℝ) : ℝ :=
  ∫ y : CriticalEmbedding.E n, price * Real.exp (-(rate/2)*‖y‖^2)

theorem registered_kernel_integrals (J N : ℕ) (d w : Pos) (fine : (d:ℝ) ≤ w)
    (rate price : ℝ) (positive : 0 < rate) (nn : 0 ≤ price)
    (H : X × X → ℝ) (paid : ∀ z y, RegisteredKernelJet (J+(N+n+1))
      (H ∘ registeredKernelChart w z y) (price * Real.exp (-(rate/2)*‖y‖^2))) :
    let center := registeredKernelIntegral n rate price
    let mixed := ((N+n+1+1:ℕ):ℝ)*center
    ContDiff ℝ ∞ H ∧ 0 ≤ center ∧ 0 ≤ mixed ∧
    (∀ k ≤ J, ∀ x : X, (w:ℝ)^k *
      (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center) ∧
    ∀ k ≤ J, ∀ x : X, (∑ j ∈ Finset.range (N+n+1+1),
      ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤ mixed := by
  intro center mixed
  have smooth := registered_kernel_unscale w H (fun z y => (paid z y).1)
  have hc : 0 ≤ center := integral_nonneg (fun y => mul_nonneg nn (Real.exp_pos _).le)
  have major := (integrable_floor_gaussian n (half_pos positive)).const_mul price
  refine ⟨smooth,hc,mul_nonneg (Nat.cast_nonneg _) hc,?_,?_⟩
  · intro k hk x
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall (fun y => mul_nonneg
      (pow_nonneg w.property.le _) (norm_nonneg _))) major (.of_forall ?_)
    intro y
    exact (registered_kernel_slice H smooth w d fine k 0 x y).1.trans
      ((paid _ y).2 k (by omega))
  · intro k hk x
    have bound (j : ℕ) (hj : j ∈ Finset.range (N+n+1+1)) :
        (∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤ center := by
      have low := Finset.mem_range.mp hj
      refine integral_mono_of_nonneg (.of_forall (fun y => norm_nonneg _)) major (.of_forall ?_)
      intro y
      exact (registered_kernel_slice H smooth w d fine k j x y).2.trans
        ((paid _ y).2 (j+k) (by omega))
    exact (Finset.sum_le_sum bound).trans (by simp [mixed,nsmul_eq_mul])

#print axioms registered_kernel_integrals

set_option maxHeartbeats 12000000 in
private theorem ReachedGaussianPartition.registered_common_profile
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d : Pos) (θ : (R i.val).packet.commonBody) (τ : ℝ) (u v z y : X)
    (hz : z ∈ (E₀.equation R i).domain) :
    let χ := E₀.registeredKernelMask R i d τ z
    let p := E₀.registeredCenterParameters R i a θ d z
    let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
    p.2.2.1 = m.damping ∧
    -E₀.registeredCommonKernel R order i a z d θ τ y u v =
      registeredJointProfile u v ((p,χ y,fderiv ℝ χ y),y) := by
  intro χ p m
  let P := (R i.val).packet
  let field := P.original a
  let shift := P.samplingRadius • (P.key a θ).val
  let pt := (z,field.offset z+shift)
  let ξ := m.frequency
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let s := fun k => registeredGaugeSlope ξ (b k) (lift (b k)) (lift ξ)
  have eq : m = P.sheetPolynomial a 1 pt (d:ℝ) := by
    change P.sheetPolynomial a ((R i.val).ground.gate z) pt (d:ℝ) = _
    rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds]
  have tuple : (m.frequency,m.damping,m.chirp,m.realCoeff 0,m.imagCoeff 0) =
      field.gaussianParameters z shift := by
    rw [eq]
    exact P.sheetPolynomial_parameters a z shift (d:ℝ)
  have same : p = ((d:ℝ),ξ,m.damping,m.chirp,lift (b 0),lift (b 1),s 0,s 1) := by
    have freq : field.frequency pt = ξ := congrArg Prod.fst tuple.symm
    change ((d:ℝ),field.frequency pt,(field.gaussianParameters z shift).2.1,
      (field.gaussianParameters z shift).2.2.1,lift (b 0),lift (b 1),
      registeredGaugeSlope (field.frequency pt) (b 0) (lift (b 0)) (lift (field.frequency pt)),
      registeredGaugeSlope (field.frequency pt) (b 1) (lift (b 1)) (lift (field.frequency pt))) = _
    rw [freq,← tuple]
  have amp : ContDiff ℝ ∞ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)) :=
    ((E₀.amplitude_data R).2.2.1 i).1
  have sc : ContDiff ℝ ∞ χ := (amp.comp (contDiff_const.add (contDiff_id.const_smul (d:ℝ)))).mul
    ((R i.val).ground.smoothCut.comp (contDiff_id.const_smul τ))
  rw [same]
  refine ⟨rfl,?_⟩
  unfold ReachedGaussianPartition.registeredCommonKernel
  rw [neg_neg]
  exact registered_joint_profile_eq d ξ m.damping m.chirp (lift (b 0)) (lift (b 1))
    (s 0) (s 1) χ sc u v y

/-- The tail price uses only the order, observation pair, damping
floor and prepaid parameter and mask bounds. -/
def registeredCommonFee (J : ℕ) (u v : X) (rate A amp : ℝ) (positive : 0 < rate) : ℝ :=
  let K := (registered_physical_cut_bound n (J+1)).choose
  let B := registeredKernelMaskPrice (J+1) amp K
  let C := max A (max B B)
  let fee := (registered_joint_profile_tail u v rate C positive J).2.choose
  (J.factorial:ℝ)*fee*(max C 1)^J

set_option maxHeartbeats 15000000 in
theorem ReachedGaussianPartition.registered_common_kernel_price
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (J : ℕ) (d w b : Pos) (fine : (d:ℝ) ≤ w) (coarse : (w:ℝ) ≤ b)
    (bumps : E₀.PhysicalBumps R b) (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (τ rate value A : ℝ) (width : τ ∈ Icc (0:ℝ) 1) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (u v : X) (paid : ∀ θ, ForcingJet J w (E₀.equation R i).domain (E₀.equation R i).domain
      (E₀.registeredCenterParameters R i a θ d) A) :
    let price := registeredCommonFee J u v rate A
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)) positive
    0 < price ∧ ∀ θ, ∀ z ∈ (E₀.equation R i).domain, ∀ y : X,
      RegisteredKernelJet J (fun t : X × X => -E₀.registeredCommonKernel R order i a
        (z+(w:ℝ) • t.1) d θ τ (y+t.2) u v) (price * Real.exp (-(rate/2)*‖y‖^2)) := by
  intro price
  let K := (registered_physical_cut_bound n (J+1)).choose
  have nn := (registered_physical_cut_bound n (J+1)).choose_spec.1
  have cap := (registered_physical_cut_bound n (J+1)).choose_spec.2
  let B := registeredKernelMaskPrice (J+1)
    (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)) K
  let C := max A (max B B)
  have smooth := (registered_joint_profile_tail u v rate C positive J).1
  let fee := (registered_joint_profile_tail u v rate C positive J).2.choose
  have fp : 0 < fee := (registered_joint_profile_tail u v rate C positive J).2.choose_spec.1
  have tail := (registered_joint_profile_tail u v rate C positive J).2.choose_spec.2
  have one : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨show 0 < (J.factorial:ℝ)*fee*(max C 1)^J by positivity,?_⟩
  intro θ z hz y
  let χ := E₀.registeredKernelMask R i d τ
  let P := E₀.registeredCenterParameters R i a θ d
  let p := fun t : X × X =>
    let x := z+(w:ℝ) • t.1
    let s := y+t.2
    (P x,χ x s,fderiv ℝ (χ x) s)
  have hp : RegisteredKernelJet J p C :=
    (E₀.registered_scaled_parameters R i a θ J d w b fine coarse bumps cut nn cap width z y hz (paid θ)).1
  have damping : ∀ t : X, rate*‖t‖^2 ≤ (p 0).1.2.2.1 t t := by
    have floor := ((R i.val).gaussian_mark_bounds
      (materialChartPart (site.chart (owner i.val)) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early
      a θ ⟨z,hz⟩ (d:ℝ)).1
    change ∀ t : X, rate*‖t‖^2 ≤ (P (z+(w:ℝ) • (0:X))).2.2.1 t t
    rw [smul_zero,add_zero]
    dsimp only [P]
    rw [(E₀.registered_common_profile R order i a d θ τ u v z y hz).1]
    exact floor
  have estimate := hp.profile y (registeredJointProfile u v) smooth fp.le
    (fun bound => tail (p 0) bound damping y)
  have «near» : ∀ᶠ t : X × X in 𝓝 0, z+(w:ℝ) • t.1 ∈ (E₀.equation R i).domain := by
    have enter := (E₀.equation R i).openDomain.mem_nhds hz
    have cont : Continuous (fun t : X × X => z+(w:ℝ) • t.1) :=
      continuous_const.add (continuous_fst.const_smul _)
    have enter' : ∀ᶠ t in 𝓝 (z+(w:ℝ) • (0:X)), t ∈ (E₀.equation R i).domain := by
      rw [smul_zero,add_zero]
      exact enter
    exact (cont.continuousAt (x:=0)).eventually enter'
  have same : (fun t : X × X => -E₀.registeredCommonKernel R order i a
      (z+(w:ℝ) • t.1) d θ τ (y+t.2) u v) =ᶠ[𝓝 0]
      (fun t => registeredJointProfile u v (p t,y+t.2)) := by
    filter_upwards [«near»] with t ht
    exact (E₀.registered_common_profile R order i a d θ τ u v _ _ ht).2
  refine ⟨estimate.1.congr_of_eventuallyEq same,?_⟩
  intro k hk
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  exact estimate.2 k hk

#print axioms ReachedGaussianPartition.registered_common_kernel_price

private theorem registered_kernel_vanish (c s : X → ℝ) (d : Pos) (A B : Y)
    (L K : X →L[ℝ] Y) (ξ : StrongDual ℝ X) (y u v : X)
    (hc : c =ᶠ[𝓝 y] (fun _ => 0)) (hs : s =ᶠ[𝓝 y] (fun _ => 0)) :
    registeredGaugeCorrection (registeredGaugeProfile c s d A B L K)
      (registeredGaugeProfile s (-c) d A B L K) ξ d y u v = 0 := by
  have p : registeredGaugeProfile c s d A B L K =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [hc,hs] with w a b
    simp [registeredGaugeProfile,a,b]
  have q : registeredGaugeProfile s (-c) d A B L K =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [hc,hs] with w a b
    simp [registeredGaugeProfile,a,b]
  simp [registeredGaugeCorrection,registeredGaugeRow,p.fderiv_eq (𝕜:=ℝ),q.fderiv_eq (𝕜:=ℝ),
    p.eq_of_nhds,q.eq_of_nhds]

theorem ReachedGaussianPartition.registered_common_kernel_support
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d : Pos) (τ : ℝ) (tp : 0 < τ) (flight : 2*(d:ℝ) ≤ τ*(E₀.width i.val/2))
    (u v : X) (θ : (R i.val).packet.commonBody) (z y : X)
    (live : E₀.registeredCommonKernel R order i a z d θ τ y u v ≠ 0) :
    z ∈ closedBall (R i.val).center (E₀.width i.val) ∧ y ∈ closedBall (0:X) (2/τ) := by
  let P := R i.val
  let e := site.chart (owner i.val)
  let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
  let χ := E₀.registeredKernelMask R i d τ z
  have hit : y ∈ tsupport χ := by
    by_contra away
    have zero : χ =ᶠ[𝓝 y] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp away
    have dead (b : Bool) : registeredGaugeSignal m χ b =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [zero] with w hw
      simp [registeredGaugeSignal,hw]
    apply live
    unfold ReachedGaussianPartition.registeredCommonKernel
    exact neg_eq_zero.mpr (registered_kernel_vanish _ _ d _ _ _ _ _ y u v (dead false) (dead true))
  let f := materialChartPart e (E₀.amplitude R i)
  have mask : z+(d:ℝ) • y ∈ tsupport f := by
    by_contra no
    refine (notMem_tsupport_iff_eventuallyEq.mpr (show χ =ᶠ[𝓝 y] (fun _ => 0) from ?_)) hit
    have sm : Continuous (fun t : X => z+(d:ℝ) • t) := continuous_const.add (continuous_const_smul _)
    filter_upwards [(sm.continuousAt (x:=y)).eventually
      (notMem_tsupport_iff_eventuallyEq.mp no)] with t ht
    change f (z+(d:ℝ) • t) = 0 at ht
    change f (z+(d:ℝ) • t) * _ = 0
    rw [ht,zero_mul]
  have cut : τ • y ∈ tsupport P.ground.cut := by
    by_contra no
    refine (notMem_tsupport_iff_eventuallyEq.mpr (show χ =ᶠ[𝓝 y] (fun _ => 0) from ?_)) hit
    have sm : Continuous (fun t : X => τ • t) := continuous_const_smul _
    filter_upwards [(sm.continuousAt (x:=y)).eventually
      (notMem_tsupport_iff_eventuallyEq.mp no)] with t ht
    change P.ground.cut (τ • t) = 0 at ht
    change _ * P.ground.cut (τ • t) = 0
    rw [ht,mul_zero]
  have bound : ‖τ • y‖ ≤ 2 := by
    simpa only [mem_closedBall,dist_zero_right] using P.ground.cutSupport cut
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp] at bound
  have sz : ‖y‖ ≤ 2/τ := (le_div_iff₀ tp).mpr (by rwa [mul_comm])
  have half : z+(d:ℝ) • y ∈ ball P.center (E₀.width i.val/2) := by
    have same := ((E₀.amplitude_data R).1 i).2.2.1
    have sub : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [same]
      exact (E₀.subordinate i).trans inter_subset_left
    rw [show tsupport f = e '' tsupport (E₀.amplitude R i) from materialChartPart_tsupport e _ sub,
      same] at mask
    obtain ⟨p,hp,eq⟩ := mask
    rw [← eq]
    exact (E₀.subordinate i hp).2
  have reach : dist z (z+(d:ℝ) • y) ≤ E₀.width i.val/2 := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
    apply (mul_le_mul_of_nonneg_left sz d.property.le).trans
    rw [← mul_div_assoc,div_le_iff₀ tp,mul_comm (d:ℝ),mul_comm _ τ]
    exact flight
  refine ⟨mem_closedBall.mpr ?_,mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  exact (dist_triangle _ (z+(d:ℝ) • y) _).trans
    ((add_le_add reach (mem_ball.mp half).le).trans (by rw [add_halves]))

#print axioms ReachedGaussianPartition.registered_common_kernel_support

theorem RegisteredKernelJet.mul {J : ℕ} {f g : X × X → ℝ} {A B : ℝ}
    (hf : RegisteredKernelJet J f A) (hg : RegisteredKernelJet J g B) :
    RegisteredKernelJet J (fun t => f t * g t) ((2:ℝ)^J*A*B) := by
  have localJet {h : X × X → ℝ} {C : ℝ} (paid : RegisteredKernelJet J h C) :
      ∃ U ∈ 𝓝 (0:X × X), JetBudget J ⟨1,one_pos⟩ U {0} h C := by
    obtain ⟨U,nh,sm⟩ := paid.1.contDiffOn (m:=(J:ℕ∞ω)) (by simp) (by simp)
    refine ⟨U,nh,sm,(norm_nonneg _).trans (paid.2 0 (Nat.zero_le _)),?_⟩
    intro j hj t ht
    obtain rfl := mem_singleton_iff.mp ht
    change (1:ℝ)^j * _ ≤ _
    rw [one_pow,one_mul]
    exact paid.2 j hj
  obtain ⟨U,hu,pu⟩ := localJet hf
  obtain ⟨V,hv,pv⟩ := localJet hg
  obtain ⟨O,sub,op,hit⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  have left : JetBudget J ⟨1,one_pos⟩ O {0} f A := ⟨pu.1.mono (sub.trans inter_subset_left),pu.2⟩
  have right : JetBudget J ⟨1,one_pos⟩ O {0} g B := ⟨pv.1.mono (sub.trans inter_subset_right),pv.2⟩
  have bound := JetBudget.smul op (singleton_subset_iff.mpr hit) left right
  refine ⟨hf.1.mul hg.1,?_⟩
  intro k hk
  have t := bound.2.2 k hk 0 (mem_singleton _)
  change (1:ℝ)^k * _ ≤ _ at t
  rwa [one_pow,one_mul] at t

theorem RegisteredKernelJet.sum {I : Type*} [Fintype I] {J : ℕ} (f : I → X × X → ℝ)
    (weight : I → ℝ) (positive : ∀ j, 0 ≤ weight j) {A : ℝ}
    (paid : ∀ j, RegisteredKernelJet J (f j) A) :
    RegisteredKernelJet J (fun t => ∑ j, weight j * f j t) ((∑ j, weight j)*A) := by
  let g := fun j => fun t => weight j • f j t
  have smooth (j) : ContDiffAt ℝ ∞ (g j) 0 := (paid j).1.const_smul _
  change RegisteredKernelJet J (fun t => ∑ j, g j t) _
  refine ⟨ContDiffAt.sum (fun j _ => smooth j),?_⟩
  intro k hk
  have reg (j) : ContDiffAt ℝ k (f j) 0 := (paid j).1.of_le (by simp)
  have eq : (fun t => ∑ j, g j t) = ∑ j, g j := by funext t; rw [Finset.sum_apply]
  rw [eq,iteratedFDeriv_sum_apply (fun j _ => (smooth j).of_le (by simp)),Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  dsimp only [g]
  rw [iteratedFDeriv_const_smul_apply' (reg j),norm_smul,Real.norm_eq_abs,abs_of_nonneg (positive j)]
  exact mul_le_mul_of_nonneg_left ((paid j).2 k hk) (positive j)

private theorem registered_mass_jet {J : ℕ} {w : Pos} {z : X} {mass : X → ℝ} {A : ℝ}
    {O : Set X} (op : IsOpen O) (hz : z ∈ O) (paid : ForcingJet J w O O mass A)
    (ρ : ℝ) (nn : 0 ≤ ρ) :
    RegisteredKernelJet J (fun t : X × X => (-ρ) * mass (z+(w:ℝ) • t.1)) (ρ*A) := by
  let f := fun t : X × X => mass (z+(w:ℝ) • t.1)
  have initial : RegisteredKernelJet J f A := registered_scaled_center op hz paid
  change RegisteredKernelJet J (fun t => (-ρ) • f t) _
  refine ⟨initial.1.const_smul _,?_⟩
  intro k hk
  have reg : ContDiffAt ℝ k f 0 := initial.1.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (initial.2 k hk) nn

/-- The common angular rule has a single total weight, even with
repeated atoms. The lattice Jacobian remains outside this continuum
source, exactly as in registered_common_sheet. -/
def ReachedGaussianPartition.registeredCommonSource
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (Q : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (mass : X → ℝ) (d : Pos) (τ : ℝ) (u v : X) (p : X × X) : ℝ :=
  ((R i.val).packet.density a:ℝ) * mass p.1 *
    ∑ j, Q.weight j * E₀.registeredCommonKernel R order i a p.1 d (Q.point j) τ p.2 u v

set_option maxHeartbeats 22000000 in
theorem ReachedGaussianPartition.registered_common_integrals
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (J N : ℕ) (d w b : Pos) (fine : (d:ℝ) ≤ w) (coarse : (w:ℝ) ≤ b)
    (bumps : E₀.PhysicalBumps R b) (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (τ rate value A : ℝ) (tp : 0 < τ) (small : τ ≤ 1) (positive : 0 < rate)
    (flight : 2*(d:ℝ) ≤ τ*(E₀.width i.val/2))
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (u v : X) (paid : ∀ θ, ForcingJet (J+(N+n+1)) w (E₀.equation R i).domain (E₀.equation R i).domain
      (E₀.registeredCenterParameters R i a θ d) A) :
    let fee := registeredCommonFee (J+(N+n+1)) u v rate A
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+(N+n+1)+1)) positive
    0 < fee ∧ ∀ (Q : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (mass : X → ℝ) (B : ℝ), ForcingJet (J+(N+n+1)) w (E₀.equation R i).domain
        (E₀.equation R i).domain mass B →
      let H₀ := E₀.registeredCommonSource R order i a Q mass d τ u v
      let price := (2:ℝ)^(J+(N+n+1))*(((R i.val).packet.density a:ℝ)*B)*
        ((E₀.gaussian R order i).law₀.real univ * fee)
      let center := registeredKernelIntegral n rate price
      let mixed := ((N+n+1+1:ℕ):ℝ)*center
      ContDiff ℝ ∞ H₀ ∧
      (∀ z ∉ closedBall (R i.val).center (E₀.width i.val), ∀ y, H₀ (z,y) = 0) ∧
      (∀ y ∉ closedBall (0:X) (2/τ), ∀ z, H₀ (z,y) = 0) ∧
      0 ≤ center ∧ 0 ≤ mixed ∧
      (∀ k ≤ J, ∀ x : X, (w:ℝ)^k *
        (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H₀ (t-(d:ℝ) • y,y)) x‖) ≤ center) ∧
      ∀ k ≤ J, ∀ x : X, (∑ j ∈ Finset.range (N+n+1+1),
        ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H₀ k) d x) y‖) ≤ mixed := by
  let depth := J+(N+n+1)
  intro fee
  obtain ⟨fp,all⟩ := E₀.registered_common_kernel_price R order i a depth d w b fine coarse
    bumps cut τ rate value A ⟨tp.le,small⟩ positive early u v paid
  refine ⟨fp,?_⟩
  intro Q mass B mp H₀ price center mixed
  let ρ := ((R i.val).packet.density a:ℝ)
  have nn : 0 ≤ ρ := ((R i.val).packet.density a).property
  have pn : 0 ≤ price := mul_nonneg (mul_nonneg (by positivity) (mul_nonneg nn mp.budget.2.1))
    (mul_nonneg measureReal_nonneg fp.le)
  let K := closedBall (R i.val).center (E₀.width i.val)
  let Z := closedBall (0:X) (2/τ)
  have off (z y : X) (outside : ¬(z ∈ K ∧ y ∈ Z)) : H₀ (z,y) = 0 := by
    dsimp only [H₀,ReachedGaussianPartition.registeredCommonSource]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    apply mul_eq_zero_of_right
    by_contra live
    exact outside (E₀.registered_common_kernel_support R order i a d τ tp flight u v (Q.point j) z y live)
  have full (z y : X) : RegisteredKernelJet depth (H₀ ∘ registeredKernelChart w z y)
      (price * Real.exp (-(rate/2)*‖y‖^2)) := by
    by_cases hz : z ∈ K
    · have entered : z ∈ (E₀.equation R i).domain := ((E₀.buffer i.val).2 hz).1
      let f := fun j : Fin Q.count => fun t : X × X =>
        -E₀.registeredCommonKernel R order i a (z+(w:ℝ) • t.1) d (Q.point j) τ (y+t.2) u v
      have sum := RegisteredKernelJet.sum f Q.weight (fun j => (Q.positive j).le)
        (fun j => all (Q.point j) z entered y)
      have product := (registered_mass_jet (E₀.equation R i).openDomain entered mp ρ nn).mul sum
      have eq : H₀ ∘ registeredKernelChart w z y = fun t : X × X =>
          ((-ρ)*mass (z+(w:ℝ) • t.1)) * ∑ j, Q.weight j * f j t := by
        funext t
        simp only [H₀,ReachedGaussianPartition.registeredCommonSource,Function.comp_apply,
          registeredKernelChart,f,ρ,mul_neg,Finset.sum_neg_distrib,neg_mul,neg_neg]
      rw [eq]
      rw [Q.mass] at product
      simpa only [price,depth,ρ,mul_assoc] using product
    · have zero : H₀ ∘ registeredKernelChart w z y =ᶠ[𝓝 0] (fun _ => 0) := by
        have sm := (registered_kernel_chart_smooth w z y).continuous.fst
        have here : (registeredKernelChart w z y 0).1 ∈ Kᶜ := by
          rw [registered_kernel_chart_zero]
          exact hz
        filter_upwards [(sm.continuousAt (x:=0)).eventually
          (isClosed_closedBall.isOpen_compl.mem_nhds here)] with t ht
        exact off _ _ (fun h => ht h.1)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq zero,?_⟩
      intro k hk
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      exact mul_nonneg pn (Real.exp_pos _).le
  obtain ⟨smooth,hc,hm,slow,fast⟩ := registered_kernel_integrals J N d w fine rate price positive pn H₀ full
  exact ⟨smooth,fun z hz y => off z y (fun h => hz h.1),fun y hy z => off z y (fun h => hy h.2),
    hc,hm,slow,fast⟩

#print axioms ReachedGaussianPartition.registered_common_integrals

theorem ReachedGaussianPartition.registered_common_fine_flight
    (i : ↥E₀.labels) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (b : Pos) (wide : 16*(b:ℝ) ≤ E₀.width i.val)
    (coarse : Real.sqrt (site.amplitude^blockExponent stage) ≤ (b:ℝ)) :
    let τ := site.amplitude^par.β
    let d := Real.sqrt (site.amplitude^(blockExponent stage+2*par.β))
    let w := Real.sqrt (site.amplitude^blockExponent stage)
    0 < τ ∧ τ ≤ 1 ∧ d = w*τ ∧ d ≤ w ∧ 2*d ≤ τ*(E₀.width i.val/2) := by
  intro τ d w
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have small : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have sq : site.amplitude^(2*par.β) = τ^2 := by
    rw [show 2*par.β = par.β*(↑(2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast site.positive.le]
  have eq : d = w*τ := by
    dsimp only [d,w]
    rw [Real.rpow_add site.positive,sq,Real.sqrt_mul (Real.rpow_nonneg site.positive.le _),
      Real.sqrt_sq tp.le]
  have bound : 2*w ≤ E₀.width i.val/2 := by dsimp only [w]; linarith [b.property]
  refine ⟨tp,small,eq,?_,?_⟩
  · rw [eq]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) small
  · rw [eq,← mul_assoc,mul_comm (2*w)]
    exact mul_le_mul_of_nonneg_left bound tp.le

#print axioms ReachedGaussianPartition.registered_common_fine_flight
end CommonKernelIntegral

section ActualAngularError

open Metric Installation.FirstJetClass

private theorem actualAngularRegular
    {A Vec T:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Vec] [NormedSpace ℝ Vec]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁:Measure T) [IsFiniteMeasure μ₁] (key:T→A) (continuousKey:Continuous key)
    (V:A×Vec→ℝ) (regular:ContDiff ℝ ∞ V) (k:ℕ) (z:Vec) :
    ContDiff ℝ k (fun x:Vec=>∫ c:T,V (key c,x) ∂μ₁) ∧
    iteratedFDeriv ℝ k (fun x:Vec=>∫ c:T,V (key c,x) ∂μ₁) z=
      ∫ c:T,iteratedFDeriv ℝ k (fun x:Vec=>V (key c,x)) z ∂μ₁ := by
  let L:=ContinuousLinearMap.inr ℝ A Vec
  have slice (c:A) (x:Vec) (j:ℕ):iteratedFDeriv ℝ j (fun y:Vec=>V (c,y)) x=
      (iteratedFDeriv ℝ j V (c,x)).compContinuousLinearMap (fun _=>L):=by
    have same (y:Vec):(c,(0:Vec))+L y=(c,y):=by simp [L]
    simpa only [same] using material_affine_slice_jet V regular (c,0) L x j
  let obs:NativeMeanObservation T Vec ℝ k:=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun c x=>V (key c,x)
      regular:=fun c=>(regular.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint:=by
        intro j _
        let read:=ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin j=>L)
        have sc:Continuous (fun w:Vec×T=>(key w.2,w.1)):=(continuousKey.comp continuous_snd).prodMk continuous_fst
        exact (read.continuous.comp ((regular.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).continuous.comp sc)).continuousOn.congr
          (fun w _=>slice _ _ _) }
  exact ⟨contDiffOn_univ.mp (obs.mean_regular μ₁),obs.mean_jet μ₁ k le_rfl (Set.mem_univ z)⟩

private theorem actualAngularJet
    {A Vec T:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Vec] [NormedSpace ℝ Vec]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁:Measure T) [IsFiniteMeasure μ₁] (key:T→A) (continuousKey:Continuous key)
    (V:A×Vec→ℝ) (regular:ContDiff ℝ ∞ V) (k:ℕ) (z:Vec) :
    iteratedFDeriv ℝ k (fun x:Vec=>∫ c:T,V (key c,x) ∂μ₁) z=
      ∫ c:T,iteratedFDeriv ℝ k (fun x:Vec=>V (key c,x)) z ∂μ₁ :=
  (actualAngularRegular μ₁ key continuousKey V regular k z).2

private theorem actualAngularRead {A Vec T:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Vec] [NormedSpace ℝ Vec]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {μ:Measure T} [IsFiniteMeasure μ] (Q:OriginalAngularAtoms μ)
    (key:T→A) (ck:Continuous key) (f:A×Vec→ℝ) (regular:ContDiff ℝ ∞ f) :
    let F:=fun z:Vec=>Q.read (fun θ=>f (key θ,z))-∫θ,f (key θ,z) ∂μ
    ContDiff ℝ ∞ F ∧ ∀m:ℕ,∀z:Vec,iteratedFDeriv ℝ m F z=
      Q.read (fun θ=>iteratedFDeriv ℝ m (fun u:Vec=>f (key θ,u)) z)-
        ∫θ,iteratedFDeriv ℝ m (fun u:Vec=>f (key θ,u)) z ∂μ := by
  classical
  intro F
  have node (θ:T):ContDiff ℝ ∞ (fun z:Vec=>f (key θ,z)):=regular.comp (contDiff_const.prodMk contDiff_id)
  have finite:ContDiff ℝ ∞ (fun z:Vec=>Q.read (fun θ=>f (key θ,z))):=by
    exact ContDiff.sum (s:=Finset.univ) (fun i _=>(node (Q.point i)).const_smul (Q.weight i))
  have mean:ContDiff ℝ ∞ (fun z:Vec=>∫θ,f (key θ,z) ∂μ):=contDiff_infty.mpr fun k=>
    (actualAngularRegular μ key ck f regular k 0).1
  refine ⟨finite.sub mean,fun m z=>?_⟩
  change iteratedFDeriv ℝ m ((fun u:Vec=>Q.read (fun θ=>f (key θ,u)))-(fun u:Vec=>∫θ,f (key θ,u) ∂μ)) z=_
  rw [iteratedFDeriv_sub_apply (finite.contDiffAt.of_le (by simp)) (mean.contDiffAt.of_le (by simp)),
    actualAngularJet μ key ck f regular m z]
  congr 1
  change iteratedFDeriv ℝ m (fun u:Vec=>∑i,Q.weight i • f (key (Q.point i),u)) z=_
  rw [iteratedFDeriv_sum_apply (fun i _=>((node (Q.point i)).const_smul _).contDiffAt.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedFDeriv_const_smul_apply' ((node (Q.point i)).contDiffAt.of_le (by simp))


/-- The signed gauge coefficient on one room. The physical factor d²
is intentionally outside this angular observation. -/
def ReachedGaussianPartition.registeredAngleGauge (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) (d : Pos) (ρ : ℝ) (u v z : X)
    (θ : (R i.val).packet.commonBody) : X → ℝ :=
  let P := (R i.val).packet
  let field := P.original a
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
  let χ := fun y => mask (z+(d:ℝ) • y)*(R i.val).ground.cut (ρ • y)
  let pt := (z,field.offset z + P.samplingRadius • θ.val a)
  let g := P.sheetPolynomial a 1 pt (d:ℝ)
  let ξ := field.frequency pt
  let b := field.angular.right pt
  let C := fun l => lift (b l)
  let L := fun l => registeredGaugeSlope ξ (b l) (C l) (lift ξ)
  let c := registeredGaugeSignal g χ false
  let s := registeredGaugeSignal g χ true
  let R₀ := registeredGaugeProfile c s d (C 0) (C 1) (L 0) (L 1)
  let R₁ := registeredGaugeProfile s (-c) d (C 0) (C 1) (L 0) (L 1)
  fun y => registeredGaugeCorrection R₀ R₁ ξ d y u v

set_option maxHeartbeats 7000000 in
theorem ReachedGaussianPartition.registered_angle_derivatives
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d : Pos) (ρ : ℝ) (u v z : X) (hz : z ∈ (E₀.equation R i).domain)
    {J : ℕ} {cost rad : ℝ}
    (paid : (R i.val).packet.FrozenAngularJets J cost)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (Q : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (q : X) :
    let P := (R i.val).packet
    let field := P.original a
    let g := E₀.registeredAngleGauge R i a d ρ u v z
    let law := (E₀.gaussian R order i).law₀
    let error := fun y => Q.read (fun θ => g θ y) - ∫ θ, g θ y ∂law
    (∀ θ : P.commonBody, field.frequency
      (z,field.offset z + P.samplingRadius • θ.val a) q ∈ Icc 1 (1+rad)) →
    ContDiff ℝ ∞ error ∧ ∀ m y, iteratedFDeriv ℝ m error y =
      Q.read (fun θ => iteratedFDeriv ℝ m (g θ) y) - ∫ θ, iteratedFDeriv ℝ m (g θ) y ∂law := by
  intro P field g law error axis
  let G := E₀.gaussian R order i
  letI := G.law₀_finite
  letI : CompactSpace P.commonBody := isCompact_iff_compactSpace.mp G.compactAngle
  let shift := fun θ : P.commonBody => P.samplingRadius • θ.val a
  let key := fun θ => field.gaussianParameters z (shift θ)
  have cs : Continuous shift :=
    ((continuous_apply a).comp continuous_subtype_val).const_smul _
  obtain ⟨_,_,regular,valid⟩ := paid a z ((R i.val).subset hz)
  have ck : Continuous key := regular.continuousOn.comp_continuous cs (fun θ =>
    (valid (P.key a θ) _ ⟨P.radius_pos.le,le_rfl⟩).1)
  let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
  let χ := fun y => mask (z+(d:ℝ) • y)*(R i.val).ground.cut (ρ • y)
  have sc : ContDiff ℝ ∞ χ := by
    have sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    have ss : ContDiff ℝ ∞ (R i.val).ground.cut := by
      rw [cut]
      exact (groundParameterMenu n 1 1 one_pos).smoothCutoff
    exact (sm.comp (contDiff_const.add (contDiff_id.const_smul _))).mul
      (ss.comp (contDiff_id.const_smul _))
  obtain ⟨inv,sm,unit⟩ := jointSmoothInverse (K:=Icc 1 (1+rad)) isCompact_Icc (fun h => by linarith [h.1])
  let param := registeredAxisAt (site:=site) (owner i.val) d q z
  let response := registeredAxisResponse inv param χ u v
  have sf : ContDiff ℝ ∞ response := (registered_joint_profile_tail u v 1 1 one_pos 0).1.comp
    ((((registered_axis_parameters_smooth inv sm).comp (contDiff_const.prodMk contDiff_fst)).prodMk
      ((sc.comp contDiff_snd).prodMk ((sc.fderiv_right (m:=∞) (by simp)).comp contDiff_snd))).prodMk
      contDiff_snd)
  have same : g = fun θ y => response (key θ,y) := by
    funext θ y
    let pt := (z,field.offset z+shift θ)
    let m := P.sheetPolynomial a 1 pt (d:ℝ)
    let ξ := field.frequency pt
    let b := field.angular.right pt
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let s := fun l => registeredGaugeSlope ξ (b l) (lift (b l)) (lift ξ)
    have eq : registeredAxisParameters inv (param,key θ) =
        ((d:ℝ),ξ,m.damping,m.chirp,lift (b 0),lift (b 1),s 0,s 1) :=
      E₀.registered_axis_read R i a z hz θ d q inv (unit _ (axis θ))
    dsimp only [response,registeredAxisResponse]
    rw [eq]
    exact registered_joint_profile_eq d ξ m.damping m.chirp (lift (b 0)) (lift (b 1))
      (s 0) (s 1) χ sc u v y
  dsimp only [error]
  rw [same]
  exact actualAngularRead Q key ck response sf


theorem actualOffsetPrice (f : X → ℝ) (regular : ContDiff ℝ ∞ f)
    (d : Pos) (z : X) {J : ℕ} {fee : ℝ} (nn : 0 ≤ fee)
    (paid : ∀ k ≤ J, ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ fee) :
    ForcingJet J d univ univ (fun x => f (siteOffset d x z)) fee := by
  let g := fun x => f (siteOffset d x z)
  have sm : ContDiff ℝ ∞ g :=
    regular.comp ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹)
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),nn,?_⟩
  intro k hk x _
  let y := siteOffset d x z
  have same : (fun t : X => g (x+(d:ℝ) • t)) = (fun t => f (y+(1:ℝ) • t)) := by
    funext t
    dsimp only [g,y,siteOffset]
    rw [show x+(d:ℝ) • t-z = (x-z)+(d:ℝ) • t by abel,
      smul_add,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  have a := norm_material_dilated_jet g x d k
  have b := norm_material_dilated_jet f y ⟨1,one_pos⟩ k
  change ‖iteratedFDeriv ℝ k (fun t : X => g (x+(d:ℝ) • t)) 0‖ = _ at a
  rw [same] at a
  simp only [one_pow,one_mul] at b
  exact (a.symm.trans b).le.trans (paid k hk y)

theorem registered_angle_grid_count (center : X) (R₀ : ℝ) (hr : 0 ≤ R₀) (step : Pos) :
    let S₀ := physicalLatticeSites (closedBall center R₀) (isCompact_closedBall _ _) step
    (S₀.card : ℝ) ≤ (2*(R₀/(step:ℝ))+3)^n := by
  classical
  intro S₀
  let coord := fun _ : Unit => fun k : Fin n => ((step:ℝ)⁻¹ • (center-(0:X))) k
  have «near» (j) (hj : j ∈ S₀) :
      ∀ k, |coord () k - ((-j) k : ℝ)| ≤ R₀/(step:ℝ) := by
    apply primaryGrid_coordinate_bound (0:X) center step (-j)
    intro k
    rw [← physicalLatticeSite_original,mul_div_cancel₀ _ step.property.ne']
    have mem := (mem_physicalLatticeSites (closedBall center R₀)
      (isCompact_closedBall _ _) step j).mp hj
    have size : ‖center - physicalLatticeSite (step:ℝ) j‖ ≤ R₀ := by
      rw [← dist_eq_norm,dist_comm]
      exact mem_closedBall.mp mem
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans size
  have count := registered_site_count S₀ ({()} : Finset Unit) (fun _ => ())
    (fun _ => 0) (fun _ => 0) (fun j => -j)
    (fun _ _ e => neg_injective (congrArg (fun t => t.2.2.2) e))
    1 1 1 (by simp) (fun _ _ => by simp) (fun _ _ => Nat.zero_lt_one)
    (fun _ _ => Nat.zero_lt_one) coord (radius:=R₀/(step:ℝ))
    (div_nonneg hr step.property.le) «near»
  simpa using count

#print axioms ReachedGaussianPartition.registered_angle_derivatives
#print axioms registered_angle_grid_count


theorem ReachedGaussianPartition.registered_angle_radius
    (w : ℝ) (width : E₀.width = fun x => (R x).radius/2)
    (room : ∀ x, (R x).radius = 32*w) (bumps : E₀.PhysicalBumps R w)
    (i : ↥E₀.labels) : E₀.width i.val ≤ 16 := by
  obtain ⟨_,small,_⟩ := bumps
  rw [width]
  change (R i.val).radius/2 ≤ 16
  rw [room]
  linarith only [small]

theorem ReachedGaussianPartition.registered_angle_placed_gain (i : ↥E₀.labels)
    (order p J : ℕ) (scalar : ℝ) (a : Fin (R i.val).packet.count)
    (d w : Pos) (small : (d:ℝ) ≤ w) (fees : ℕ → ℝ × ℝ)
    (source : ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun y => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a y)
      (fees j).2) :
    let density := ((R i.val).packet.density a:ℝ)
    let G := density * physicalDensityPolynomialFee p 0 fees
    0 ≤ G ∧ ∀ z ∈ closedBall (R i.val).center (E₀.width i.val),
      |-(density * max 0 (E₀.actualStrength R order p scalar i a d z))| ≤ G := by
  intro density G
  have dp : 0 ≤ density := ((R i.val).packet.density a).property
  have read (z) (hz : z ∈ closedBall (R i.val).center (E₀.width i.val)) :=
    registered_placed_strength R E₀ i order p J scalar a d w small z
      ((E₀.buffer i.val).2.trans inter_subset_left hz) fees source
  refine ⟨mul_nonneg dp ((le_max_left _ _).trans (read _ (mem_closedBall_self (E₀.buffer i.val).1.le))),?_⟩
  intro z hz
  rw [abs_neg,abs_of_nonneg (mul_nonneg dp (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left (read _ hz) dp

theorem registered_site_count_power {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a x : ℝ} (hp : 0 < a) (small : a ≤ 1)
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*P.β)
    (R₀ R₁ : ℝ) (hr : 0 ≤ R₀) (hR : R₀ ≤ R₁) :
    let step := Real.sqrt (a^x)*a^P.β
    let loss := (blockExponent stage/2+2*P.β)*(n:ℝ)
    (2*(R₀/step)+3)^n ≤ (2*R₁+3)^n * a^(-loss) := by
  intro step loss
  let t := blockExponent stage/2+2*P.β
  have tp : 0 < t := by dsimp only [t]; linarith only [blockExponent_pos stage,P.beta_pos]
  have lt : a^t ≤ step := by
    dsimp only [step]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    dsimp only [t]
    rcases band with e | e <;> rw [e] <;> linarith only [P.beta_pos]
  have pos := Real.rpow_pos_of_pos hp t
  have le := Real.rpow_le_one hp.le small tp.le
  have bound : 2*(R₀/step)+3 ≤ (2*R₁+3)/(a^t) := by
    apply (add_le_add (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left hr pos lt).trans (div_le_div_of_nonneg_right hR pos.le))
      (by norm_num : (0:ℝ) ≤ 2)) (le_refl 3)).trans
    rw [add_div, mul_div_assoc]
    exact add_le_add le_rfl ((le_div_iff₀ pos).mpr (mul_le_of_le_one_right (by norm_num) le))
  have sp := pos.trans_le lt
  have eq : a^(-loss) = ((a^t)^n)⁻¹ := by
    rw [Real.rpow_neg hp.le]
    dsimp only [loss,t]
    rw [Real.rpow_mul_natCast hp.le]
  rw [eq,← div_eq_mul_inv,← div_pow]
  exact pow_le_pow_left₀ (by positivity) bound n

/-- First choose angular degree, then the actual angular fee and the
allowed radius. The loss includes every spatial node in a band. -/
theorem registered_actual_angular_degree {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage) (J : ℕ) (target : ℝ) :
    let loss := (blockExponent stage/2+2*P.β)*(n:ℝ)
    ∃ first : ℕ, ∀ degree : ℕ, first ≤ degree → ∀ C radius : ℝ, 0 ≤ C → 0 ≤ radius →
    ∃ cap : Pos, ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
    let w := Real.sqrt (a^blockExponent stage)
    let d := Real.sqrt (a^(blockExponent stage+2*P.β))
    let step := d * a^P.β
    ∀ charge : ℝ, charge ≤ C * a^(-loss) * (radius * a^P.β)^(degree+1) →
      |(step/d)^n| * ((max 1 (w/d))^J * charge) ≤ a^target := by
  intro loss
  obtain ⟨first,depth⟩ := registered_angular_degree P.beta_pos J loss target
  refine ⟨first,?_⟩
  intro degree fit C radius nn nr
  obtain ⟨cap,paid⟩ := depth degree fit C radius nn nr
  refine ⟨cap,?_⟩
  intro a hp under w d step
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have tp := Real.rpow_pos_of_pos hp P.β
  have same : d = w * a^P.β := by
    dsimp only [d,w]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
        ← Real.rpow_add hp]
    congr 1
    ring
  have fine : w/d*(step/d) = 1 := by
    dsimp only [step]
    rw [mul_div_cancel_left₀ _ dp.ne',div_mul_eq_mul_div,← same,div_self dp.ne']
  exact paid a hp under ⟨w,wp⟩ ⟨d,dp⟩ ⟨step,mul_pos dp tp⟩ rfl fine n


/-- The sign is fixed by the old-minus-new convention. At an admitted
center the ground gate is one, including at the boundary of the buffer. -/
theorem ReachedGaussianPartition.registered_angle_common
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d : Pos) (τ : ℝ) (u v z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (y : X) :
    E₀.registeredCommonKernel R order i a z d θ τ y u v =
      - E₀.registeredAngleGauge R i a d τ u v z θ y := by
  let P := (R i.val).packet
  let pt := (z,(P.original a).offset z + P.samplingRadius • (P.key a θ).val)
  have mark : ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z) =
      P.sheetPolynomial a 1 pt (d:ℝ) := by
    change P.sheetPolynomial a ((R i.val).ground.gate z) pt (d:ℝ) = _
    rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds]
  dsimp only [ReachedGaussianPartition.registeredCommonKernel]
  rw [mark] <;> rfl

theorem ReachedGaussianPartition.registered_angular_layout_mass
    (order : ℕ) (i : ↥E₀.labels) (arity : Fin (R i.val).packet.count → ℕ)
    (selected : (R i.val).packet.arity = fun j => arity j+1) :
    (radialMomentHaar arity).real univ = (E₀.gaussian R order i).law₀.real univ := by
  let P := (R i.val).packet
  let point := radialMomentCommonRead P.sheet P.arity arity selected
  have law : MeasurePreserving point (radialMomentHaar arity) (E₀.gaussian R order i).law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  unfold Measure.real
  rw [← law.map_eq,Measure.map_apply law.measurable MeasurableSet.univ,preimage_univ]

theorem registered_angular_slot_cap {J : ℕ}
    (b : Fin n × Fin n → Fin (J+1) → ℝ) (s : Fin n × Fin n)
    {m M : ℝ} (mn : 0 ≤ m) (mm : m ≤ M) :
    (∑ k, |m * b s k|) ≤ M * ∑ t, ∑ k, |b t k| := by
  simp only [abs_mul,abs_of_nonneg mn,← Finset.mul_sum]
  exact mul_le_mul mm
    (Finset.single_le_sum (f:=fun t => ∑ k, |b t k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mn.trans mm)

theorem registered_angular_grid_total {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a x : ℝ} (hp : 0 < a) (small : a ≤ 1)
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*P.β)
    {num count degree : ℕ} (counted : num ≤ count) {R₀ G B r : ℝ}
    (hr : 0 ≤ R₀) (hR : R₀ ≤ 16) (gn : 0 ≤ G) (bn : 0 ≤ B) (rn : 0 ≤ r)
    (center : X) :
    let step : Pos := ⟨Real.sqrt (a^x)*a^P.β,
      mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hp _)⟩
    let S₀ := physicalLatticeSites (closedBall center R₀) (isCompact_closedBall _ _) step
    (∑ _l : Fin num × ↥S₀, G * (B * (r*a^P.β)^(degree+1))) ≤
      ((count:ℝ) * (2*16+3)^n * G * B) * a^(-((blockExponent stage/2+2*P.β)*(n:ℝ))) *
        (r*a^P.β)^(degree+1) := by
  intro step S₀
  have nodes := (registered_angle_grid_count center R₀ hr step).trans
    (registered_site_count_power P hp small band R₀ 16 hr hR)
  have amount := mul_le_mul (Nat.cast_le.mpr counted : (num:ℝ) ≤ count)
    nodes (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right amount (by positivity :
    0 ≤ G * (B * (r*a^P.β)^(degree+1)))).trans_eq (by ring)


theorem registered_angular_reweight {t m s : ℝ}
    (nonneg : 0 ≤ s) (nearby : |t-1| ≤ 1) (same : t*s=m) :
    |m| ≤ 2*max 0 s := by
  rw [← same,abs_mul,abs_of_nonneg nonneg,max_eq_right nonneg]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by
    obtain ⟨lo,hi⟩ := abs_le.mp nearby
    constructor <;> linarith)) nonneg

theorem registered_angular_gain_limit {ρ M m s fee : ℝ}
    (dp : 0 ≤ ρ) (dm : ρ ≤ M) (fp : 0 ≤ fee)
    (bound : |-(ρ * max 0 s)| ≤ ρ * fee)
    (small : |m| ≤ 2*max 0 s) :
    |-(ρ*m)| ≤ 2*M*fee := by
  rw [abs_neg,abs_of_nonneg (mul_nonneg dp (le_max_left _ _))] at bound
  rw [abs_neg,abs_mul,abs_of_nonneg dp]
  calc
    _ ≤ ρ*(2*max 0 s) := mul_le_mul_of_nonneg_left small dp
    _ = 2*(ρ*max 0 s) := by ring
    _ ≤ 2*(M*fee) := mul_le_mul_of_nonneg_left
      (bound.trans (mul_le_mul_of_nonneg_right dm fp)) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

/-- On a fixed lattice the old signed convention and the common kernel
agree both in the finite rule and under the original Haar law. -/
theorem ReachedGaussianPartition.registered_angle_error_eq
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d : Pos) (τ : ℝ) (u v z : X) (hz : z ∈ (E₀.equation R i).domain)
    (Q : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (b : ℝ) (y : X) :
    let g := E₀.registeredAngleGauge R i a d τ u v z
    let f := fun θ => E₀.registeredCommonKernel R order i a z d θ τ y u v
    b * (∑ j, Q.weight j * f (Q.point j)) - b * (∫ θ, f θ ∂(E₀.gaussian R order i).law₀) =
      (-b) * Q.read (fun θ => g θ y) - (-b) * (∫ θ, g θ y ∂(E₀.gaussian R order i).law₀) := by
  intro g f
  have same : f = fun θ => -g θ y :=
    funext fun θ => E₀.registered_angle_common R order i a d τ u v z hz θ y
  rw [same,integral_neg]
  simp only [OriginalAngularAtoms.read,smul_eq_mul,mul_neg,Finset.sum_neg_distrib,neg_mul]


/-- The budget is independent of the amplitude. This cap works for
any charged spatial grid, including the empty one. -/
def RegisteredAngularGridCap {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (J degree : ℕ) (limit radius : ℝ) : Prop :=
  ∀ target : ℝ, (registered_actual_angular_degree P J target).choose ≤ degree →
    ∃ cap : Pos, ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
    let w := Real.sqrt (a^blockExponent stage)
    let d := Real.sqrt (a^(blockExponent stage+2*P.β))
    let step := d * a^P.β
    ∀ charge : ℝ,
      charge ≤ limit * a^(-((blockExponent stage/2+2*P.β)*(n:ℝ))) *
        (radius*a^P.β)^(degree+1) →
      |(step/d)^n| * ((max 1 (w/d))^J * charge) ≤ a^target

end ActualAngularError

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
