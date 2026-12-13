import CriticalEmbedding.Feedback.GaugeSupportCosts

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
section QuarterGauge
section SupportPrice

set_option maxHeartbeats 12000000 in
/-- Every original masked angle has zero central tangential displacement and velocity. -/
theorem ReachedGaussianPartition.registered_transition_ground
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ T.nativeReal z
    let r₀ := (d:ℝ)/(h₀^par.β) * materialCutoffBound G a
    T.cutoff 0 = mask z ∧ J.adjoint (T.nativeReal z) = 0 ∧
    (∀ l k : X, inner ℝ (J l) («D» k) = 0) ∧
    (mask z ≠ 0 → T.body ⊆ Metric.closedBall z r₀ ∧ Metric.closedBall z r₀ ⊆ T.chart.target) := by
  intro G d Q plan good active B mask sm T F J «D» r₀
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let N := fun k => field.angular.realGround k pt
  let mark := (G.menu a).mark θ ((d:ℝ),z)
  let χ := A.ground.cut
  let ρ := Q.radius a d
  have cut : B.cutoff = (fun y => χ (ρ • y)) := rfl
  have atCenter : T.cutoff 0 = mask z := by
    change mask (z+(d:ℝ) • (0:X)) * B.cutoff 0 = mask z
    simp only [cut,smul_zero,add_zero,show χ 0 = 1 from A.ground.unitCut _ (by simp),mul_one]
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : mark.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : mark.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  let c := registeredGroundCarrier mark χ ρ d z false
  let s := registeredGroundCarrier mark χ ρ d z true
  have real : B.nativeReal = registeredMovingPosition c (-s) z (mark.realCoeff 0) (mark.imagCoeff 0) 0 := by
    unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
    rw [cut]
    exact (registered_moving_frozen mark χ (G.menu a).coordinate ρ d z).1
  have pos : T.spatialSite.localReal = (fun y => mask y • (c y • N 0 + (-s y) • N 1)) := by
    funext y
    change T.nativeReal y = _
    rw [show T.nativeReal y = _ from (B.masked_positions mask sm y).1,real,rc,ic]
    simp [registeredMovingPosition]
  have sv : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  have off (l : X) : (fun y => inner ℝ (J l) (T.nativeReal y)) = (fun _ => (0:ℝ)) := by
    have orth (m : Fin 2) : inner ℝ (J l) (N m) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape m live).2 _ ⟨l,rfl⟩
    funext y
    change inner ℝ (J l) (T.spatialSite.localReal y) = 0
    rw [pos]
    simp [real_inner_smul_right,inner_add_right,orth]
  have central : J.adjoint (T.nativeReal z) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [J.adjoint_inner_left,real_inner_comm]
    exact congrFun (off (J.adjoint (T.nativeReal z))) z
  have orthogonal (l k y : X) : inner ℝ (J l) (fderiv ℝ T.nativeReal y k) = 0 := by
    have diff := sv.differentiable (by simp) y
    have null : fderiv ℝ (fun t => inner ℝ (J l) (T.nativeReal t)) y k = 0 := by
      rw [off l]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) diff] at null
    simpa using null
  refine ⟨atCenter,central,fun l k => orthogonal l k z,?_⟩
  intro nonzero
  let τ := h₀^par.β
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  have rad : Q.radius a d = τ := ((physical_band_radius par band).2.2 h₀ hp).1
  have flight : r₀ ≤ E₀.width i.val/2 := by
    have native : (d:ℝ)/τ = h₀^(x/2-par.β) := par.growing_radius_identity hp
    change (d:ℝ)/τ * materialCutoffBound G a ≤ E₀.width i.val/2
    rw [native]
    exact admitted.2.2.2
  have centered : z ∈ Metric.ball (R i.val).center (E₀.width i.val/2) := by
    let e := site.chart (owner i.val)
    have same := ((E₀.amplitude_data R).1 i).2.2.1
    have src : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [same]
      exact (E₀.subordinate i).trans inter_subset_left
    have live : z ∈ tsupport mask := subset_tsupport _ nonzero
    rw [show tsupport mask = e '' tsupport (E₀.amplitude R i) from
      materialChartPart_tsupport e _ src,same] at live
    obtain ⟨p,hp₀,eq⟩ := live
    rw [←eq]
    exact (E₀.subordinate i hp₀).2
  have inside : Metric.closedBall z r₀ ⊆ T.chart.target := by
    intro y hy
    apply (E₀.buffer i.val).2.trans inter_subset_right
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle y z _).trans ((add_le_add
      ((Metric.mem_closedBall.mp hy).trans flight) (Metric.mem_ball.mp centered).le).trans
      (by rw [add_halves]))
  have cover : T.body ⊆ Metric.closedBall z r₀ := by
    intro y hy
    have base := (B.masked_body_subset mask sm hy).1
    change y ∈ primaryCutoffBody (fun v => (G.menu a).cutoff (Q.radius a d • v)) z d at base
    rw [rad] at base
    obtain ⟨w,hw,rfl⟩ := base
    have onCut : τ • w ∈ tsupport (G.menu a).cutoff :=
      (tsupport_comp_subset_preimage _ (continuous_const_smul τ)) hw
    have size : ‖τ • w‖ ≤ materialCutoffBound G a := materialCutoffBound_support G a _ onCut
    apply Metric.mem_closedBall.mpr
    change dist (z + (d:ℝ) • w) z ≤ r₀
    have move : dist (z + (d:ℝ) • w) z = (d:ℝ)/τ * ‖τ • w‖ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos d.property,abs_of_pos tp,←mul_assoc,div_mul_cancel₀ _ tp.ne']
    rw [move]
    exact mul_le_mul_of_nonneg_left size (div_pos d.property tp).le
  exact ⟨cover,inside⟩

#print axioms ReachedGaussianPartition.registered_transition_ground

set_option maxHeartbeats 18000000 in
/-- A single angular placement of the actual masked packet. Both original
widths fit the observation ball. Neither a cutoff price nor an error budget
is assumed, and both profile and projection are read on this placement. -/
theorem ReachedGaussianPartition.registered_transition_on_packet
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let B := fun θ => (plan.selected (d:ℝ) good z active θ).masked mask sm
    let r₀ := (d:ℝ)/(h₀^par.β) * materialCutoffBound G a
    mask z ≠ 0 →
    ∃ (b : Pos) (T : Fin atoms.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
      (rots : ↥(range atoms.point) → Y →L[ℝ] Y) (masks : ↥(range atoms.point) → X → ℝ)
      (radii : ↥(range atoms.point) → ℝ),
      (b:ℝ) = r₀ ∧ (d:ℝ) ≤ (b:ℝ) ∧ (d:ℝ)^2 ≤ (b:ℝ) ∧
      (∀ j k, atoms.point j = atoms.point k → T j = T k) ∧
      ∀ (m N : ℕ) (δ : Pos) (j : Fin atoms.count), (δ:ℝ) ≤ (b:ℝ) →
        let A := B (atoms.point j)
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        (atoms.positions P).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
        (atoms.positions P).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
        (∀ y ∈ (T j).chart.target, ∀ u v : X, (atoms.positions P).chartMean (T j).chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram (T j) (fun _ => 1)
            (primaryOffset (T j).center (T j).width y) u v) ∧
        (T j).source = A.source ∧ (T j).center = z ∧
        (T j).width = d ∧ (T j).frequency = A.frequency ∧ (T j).body = A.body ∧
        (T j).nativeReal z = A.nativeReal z ∧
        fderiv ℝ (T j).nativeReal z = fderiv ℝ A.nativeReal z ∧
        (T j).nativeImag =ᶠ[𝓝 z] A.nativeImag ∧
        let K := rots ⟨atoms.point j,mem_range_self j⟩
        let χ := masks ⟨atoms.point j,mem_range_self j⟩
        let r₁ := radii ⟨atoms.point j,mem_range_self j⟩
        let F := site.reference ∘ (A.chart.symm : X → M)
        let v := A.nativeReal z
        let «D» := fderiv ℝ A.nativeReal z
        let Z := A.body ∩ tsupport (fderiv ℝ χ)
        let price := registeredTransitionBallPrice F v «D» z χ site.σ
          (1/((site.scale:ℝ)*α)) m δ b Z
        (T j).nativeReal = (fun y => χ y • (v + K (F y - F z))) ∧
        (T j).nativeImag = (fun y => χ y • A.nativeImag y) ∧
        ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ A.body ∧
        0 < r₁ ∧ (∀ y ∈ Metric.closedBall z r₁, χ =ᶠ[𝓝 y] fun _ => 1) ∧
        (∃ data : SampledGaussianMaterial (T j).chart (T j).body
          ((T j).onManifold (T j).nativeReal) ((T j).onManifold (T j).nativeImag)
          ((T j).extension.phase ∘ ((T j).chart.symm : X → M)) (((T j).width:ℝ)^2) N,
          data.frequency = A.frequency ∧ (data.profile:ℝ) = registeredTransitionShape (T j) N) ∧
        ∀ y ∈ (T j).body, ∀ u w : X, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
          ForcingJet m δ O {y} ((T j).spatialSite.sourceProjection site.reference site.σ u w)
            (price*(‖u‖*‖w‖)) := by
  classical
  intro G d Q plan good active mask sm B r₀ nonzero
  let τ := h₀^par.β
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  have rad : Q.radius a d = τ := ((physical_band_radius par band).2.2 h₀ hp).1
  have tone : τ ≤ 1 := by
    have dx : 0 < x := by
      rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
    rw [←rad]
    change (d:ℝ)^(2*par.β/x) ≤ 1
    exact Real.rpow_le_one d.property.le admitted.1
      (div_nonneg (mul_nonneg (by norm_num) par.beta_pos.le) dx.le)
  have widthFits : (d:ℝ) ≤ r₀ :=
    ((le_div_iff₀ tp).mpr (mul_le_of_le_one_right d.property.le tone)).trans
      (le_mul_of_one_le_right (div_pos d.property tp).le (materialCutoffBound_one G a))
  have squareFits : (d:ℝ)^2 ≤ r₀ := by
    rw [pow_two]
    exact (mul_le_of_le_one_right d.property.le admitted.1).trans widthFits
  let b : Pos := ⟨r₀,d.property.trans_le widthFits⟩
  have ready (θ : (R i.val).packet.commonBody) (_h : θ ∈ range atoms.point) :
      let A := B θ
      let J := fderiv ℝ (site.reference ∘ (A.chart.symm : X → M)) A.center
      A.cutoff 0 ≠ 0 ∧ Function.Injective J ∧
      ∀ u w, inner ℝ (J u) (fderiv ℝ A.nativeReal A.center w) = 0 := by
    intro A J
    have ground := E₀.registered_transition_ground R order i a par band hp admitted z hz θ
    refine ⟨(show A.cutoff 0 ≠ 0 from fun h => nonzero (ground.1.symm.trans h)),?_,ground.2.2.1⟩
    intro u w eq
    have bound : α * ‖u-w‖ ≤ ‖((site.scale:ℝ)⁻¹ • J) (u-w)‖ := floor.2 _
    rw [ContinuousLinearMap.smul_apply,map_sub,eq,sub_self,smul_zero,norm_zero] at bound
    by_contra ne
    exact (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  obtain ⟨T,P,rots,masks,radii,same,read⟩ :=
    registered_transition_atoms_with_receipts atoms jac strength jp sp B ready
  refine ⟨b,T,P,rots,masks,radii,rfl,widthFits,squareFits,same,?_⟩
  intro m N δ j wide A amp
  obtain ⟨pr,pi₀,mean,home,center,width,freq,body,valR,velocity,germ,re,im,sc,supp,rp,flat,
    cap,bill,_,paid,outer,all,_⟩ := read m N δ j
  obtain ⟨data,label,profile⟩ := registered_transition_material (T j) N
  refine ⟨pr,pi₀,mean,home,center,width,freq,body,valR,velocity,germ,re,im,sc,supp,rp,flat,
    ⟨data,label.trans freq,profile⟩,?_⟩
  let K := rots ⟨atoms.point j,mem_range_self j⟩
  let χ := masks ⟨atoms.point j,mem_range_self j⟩
  let F := site.reference ∘ (A.chart.symm : X → M)
  let v := A.nativeReal z
  let «D» := fderiv ℝ A.nativeReal z
  let Z := A.body ∩ tsupport (fderiv ℝ χ)
  let U := fun y => v + K (F y - F z)
  let low := registeredWindowCost m δ Z (site.σ⁻¹ • primaryLowered F U)
  let cost := registeredWindowCost m δ Z (registeredTransitionForm F U χ site.σ)
  have sf : ContDiffOn ℝ ∞ F A.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas A.spatialSite.maximal)).contDiffOn
  have cp : IsCompact Z :=
    (primaryCutoffBody_compact A.cutoff A.compact A.center A.width).inter_right (isClosed_tsupport _)
  have ground := E₀.registered_transition_ground R order i a par band hp admitted z hz (atoms.point j)
  obtain ⟨cover,inside⟩ := ground.2.2.2 nonzero
  have held : Z ⊆ Metric.closedBall z (b:ℝ) := inter_subset_left.trans cover
  have inv := registered_rotation_inverse (fderiv ℝ F z) site.scale ha floor
  have fee := registered_transition_ball_price F v «D» z χ site.σ (1/((site.scale:ℝ)*α))
    m δ b cp A.chart.open_target held inside wide sf sc K low cost ground.2.1 inv cap bill
    paid (outer b wide)
  intro y hy u w
  obtain ⟨O,op,mem,jet⟩ := all y hy u w
  exact ⟨O,op,mem,jet.increase
    (mul_le_mul_of_nonneg_right fee (mul_nonneg (norm_nonneg u) (norm_nonneg w)))⟩

#print axioms ReachedGaussianPartition.registered_transition_on_packet

set_option maxHeartbeats 8000000 in
/-- Price the actual masked material selected at this angle, for every order. -/
theorem ReachedGaussianPartition.registered_joint_shape
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (admitted : E₀.admitsBand R order par x h₀ i a)
    (w : Pos) (within : Real.sqrt (h₀^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (θ : (R i.val).packet.commonBody) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∀ N : ℕ, registeredTransitionShape T N ≤ tariff N ∧ ‖T.frequency‖ ≤ value := by
  intro G d Q plan good active B mask sm T tariff N
  let Z := GaussianPrimary.offset T.center T.width '' T.body
  have offset : ContDiff ℝ ∞ (GaussianPrimary.offset T.center T.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).image offset.continuous
  have rad : Q.radius a d = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  have scale : h₀^par.β ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le small par.beta_pos.le⟩
  have raw := E₀.charged_position_profile_price R order (N+1) i a cut rate value positive early
    d w admitted.1 within bumps site.smallScale (h₀^par.β) scale z hz θ Z
  have jets (im : Bool) : ForcingJet (N+1) (⟨1,one_pos⟩:Pos) univ Z
      (fun y => GaussianPrimary.envelope y • (mask (z+(d:ℝ) • y) •
        ((G.menu a).cutoff (Q.radius a d • y) • (G.menu a).amplitude θ ((d:ℝ),z) im y))) (tariff N) := by
    rw [rad]
    exact raw.2 im
  have left : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z
      (fun y => GaussianPrimary.envelope y • T.realShape y) (tariff N) := by
    rw [show T.realShape = _ from (B.masked_shapes mask sm).1]
    exact jets false
  have right : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z
      (fun y => GaussianPrimary.envelope y • T.imagShape y) (tariff N) := by
    rw [show T.imagShape = _ from (B.masked_shapes mask sm).2]
    exact jets true
  refine ⟨?_,raw.1⟩
  unfold registeredTransitionShape
  exact max_le
    ((registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ _ compact isOpen_univ
      (subset_univ _) left.smooth).2 _ left)
    ((registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ _ compact isOpen_univ
      (subset_univ _) right.smooth).2 _ right)

#print axioms ReachedGaussianPartition.registered_joint_shape

/-- Charge the original Hessian in the normalized reference scale. -/
theorem registered_joint_scale (J : X →L[ℝ] Y) (s d : Pos)
    (freq : StrongDual ℝ X) (H₀ : X →L[ℝ] X →L[ℝ] Y)
    {α V K C₀ C₁ S₀ S₁ W : ℝ} (ha : 0 < α)
    (inv : ‖freeGramRightInverse J‖ ≤ 1 / ((s:ℝ)*α))
    (small : (d:ℝ) ≤ 1) (fast : ‖freq‖ ≤ V) (kp : 0 ≤ K)
    (base : C₀ ≤ S₀) (nn : 0 ≤ C₁) (nextPrice : C₁ ≤ S₁)
    (hess : ‖(s:ℝ)⁻¹ • H₀‖ ≤ W) :
    C₀ + K*(‖freeGramRightInverse J‖*((d:ℝ)+‖freq‖)*C₁*‖H₀‖) ≤
      S₀ + K*((1+V)*S₁*W/α) := by
  have pos := add_nonneg d.property.le (norm_nonneg freq)
  have coeff := mul_le_mul inv (add_le_add small fast) pos
    (div_nonneg zero_le_one (mul_pos s.property ha).le)
  have fee := mul_le_mul coeff nextPrice nn
    ((mul_nonneg (norm_nonneg (freeGramRightInverse J)) pos).trans coeff)
  refine add_le_add base (mul_le_mul_of_nonneg_left ?_ kp)
  have fn := (norm_nonneg _).trans fast
  have sn := nn.trans nextPrice
  refine (mul_le_mul_of_nonneg_right fee (norm_nonneg H₀)).trans ?_
  refine le_trans (b := (1+V)*S₁*‖(s:ℝ)⁻¹ • H₀‖/α) (le_of_eq ?_)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hess (by positivity)) ha.le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.property),
    one_div,mul_inv_rev,div_eq_mul_inv]
  ring

#print axioms registered_joint_scale

/-- The normalized input is evaluated at the inverse affine chart.
At wavelength d² the change of width contributes max 1 (d²/d) = 1. -/
private theorem registered_joint_actual_pull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {g : X → V} {K : ℝ} (z : X) (d δ : Pos) (Z : Set X)
    (width : (d:ℝ)^2 = (δ:ℝ)) (small : (d:ℝ) ≤ 1)
    (jet : ForcingJet J ⟨1,one_pos⟩ univ univ g K) :
    let f := g ∘ GaussianPrimary.offset z d
    ForcingJet J δ univ Z f K ∧ registeredWindowCost J δ Z f ≤ K := by
  intro f
  have sw : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have sm : ContDiff ℝ ∞ f := (contDiffOn_univ.mp jet.smooth).comp sw
  have same : (fun y => f (z+(d:ℝ) • y)) = g :=
    funext fun y => congrArg g (GaussianPrimary.offset_centered d.property.ne' z y)
  have raw : ForcingJet J d univ Z f K := by
    refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
    intro k hk x _
    let y := GaussianPrimary.offset z d x
    have back : z+(d:ℝ) • y = x := by
      change z+(d:ℝ) • ((d:ℝ)⁻¹ • (x-z)) = x
      rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
    have b : (1:ℝ)^k * ‖iteratedFDeriv ℝ k g y‖ ≤ K :=
      jet.budget.2.2 k hk y (mem_univ _)
    rw [one_pow,one_mul,← same,registered_affine_jet_norm,back] at b
    exact b
  have ratio : (δ:ℝ)/(d:ℝ) = (d:ℝ) := by
    rw [← width,pow_two,mul_div_cancel_right₀ _ d.property.ne']
  have paid : ForcingJet J δ univ Z f K := by
    simpa only [ratio,max_eq_left small,one_pow,one_mul] using
      raw.change_width (v:=δ) (le_refl J) (Subset.refl univ) (Subset.refl Z)
  refine ⟨paid,?_⟩
  unfold registeredWindowCost
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  intro t ht
  rcases ht with rfl | ⟨k,hk,x,hx,rfl⟩
  · exact paid.budget.2.1
  · exact paid.budget.2.2 k hk x hx

/-- The exact difference price is taken only on the normalized body.
Outside the common cutoff both profiles vanish on a neighborhood. -/
theorem registered_joint_actual_profile {site : Site} (T U : FixedGaussianMaterial site)
    (cut : U.cutoff = T.cutoff) (J : ℕ) :
    let A := registeredCoreProfile U false - registeredCoreProfile T false
    let w := GaussianPrimary.offset T.center T.width
    let P := registeredWindowCost (J+1) ⟨1,one_pos⟩ (w '' T.body) A
    P ≤ registeredTransitionShape U J + registeredTransitionShape T J ∧
    ForcingJet (J+1) ⟨1,one_pos⟩ univ univ A P ∧
    ∀ x ∉ T.body, registeredJointSlowForm A T.frequency T.center T.width =ᶠ[𝓝 x] 0 := by
  intro A w P
  obtain ⟨old,p⟩ := registered_profile_global T J false
  obtain ⟨new,q⟩ := registered_profile_global U J false
  have off (y : X) (hy : y ∉ tsupport T.cutoff) : A =ᶠ[𝓝 y] 0 := by
    have hu : y ∉ tsupport U.cutoff := by rw [cut]; exact hy
    filter_upwards [new y hu,old y hy] with a ha hb
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  let I := w '' T.body
  have sw : ContDiff ℝ ∞ w := (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact I :=
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).image sw.continuous
  have diff := ForcingJet.sub isOpen_univ (Subset.refl univ) q p
  obtain ⟨base,least⟩ := registered_window_jet (J+1) ⟨1,one_pos⟩ I univ A compact
    isOpen_univ (subset_univ _) diff.smooth
  refine ⟨least _ (registered_trim_jet diff (Subset.refl univ) (subset_univ I)),?_,?_⟩
  · refine ⟨base.smooth,base.budget.1,base.budget.2.1,?_⟩
    intro k hk y _
    by_cases h : y ∈ tsupport T.cutoff
    · exact base.budget.2.2 k hk y ⟨T.center + (T.width:ℝ) • y,⟨y,h,rfl⟩,
        GaussianPrimary.offset_centered T.width.property.ne' T.center y⟩
    rw [((off y h).iteratedFDeriv ℝ k).eq_of_nhds]
    exact ((show ForcingJet (J+1) ⟨1,one_pos⟩ univ univ (0 : X → Y) 0 from
      ForcingJet.zero).budget.2.2 k hk y (mem_univ _)).trans base.budget.2.1
  intro x hx
  have out : w x ∉ tsupport T.cutoff := by
    intro h
    refine hx ⟨w x,h,?_⟩
    change T.center + (T.width:ℝ) • ((T.width:ℝ)⁻¹ • (x-T.center)) = x
    rw [smul_inv_smul₀ T.width.property.ne',add_comm,sub_add_cancel]
  have gone := off (w x) out
  have dead : ∀ᶠ y in 𝓝 (w x), A y = 0 ∧ fderiv ℝ A y = 0 := by
    filter_upwards [gone,gone.fderiv (𝕜:=ℝ)] with y hy hd
    exact ⟨hy,by simpa using hd⟩
  have here : ContinuousAt w x := sw.continuous.continuousAt
  filter_upwards [here.eventually dead] with y hy
  ext u v : 2
  rw [registered_joint_slow_apply]
  dsimp only [w] at hy
  simp [hy.1,hy.2]

/-- The same repaired field is used at every order and on every observation
set, including sets crossing the support boundary. No physical price or
compactness of the observation set is required. -/
theorem registered_joint_diagonal_actual {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) {N : ℕ} {K : ℝ}
    (data : RegisteredJointReceipt B mask sm N K U)
    (J : ℕ) (δ : Pos) (width : (B.width:ℝ)^2 = (δ:ℝ)) (small : (B.width:ℝ) ≤ 1)
    (Z : Set X) :
    let T := B.masked mask sm
    let A := registeredCoreProfile U false - registeredCoreProfile T false
    let w := GaussianPrimary.offset B.center B.width
    let P := registeredWindowCost (J+1) ⟨1,one_pos⟩ (w '' T.body) A
    let V := registeredJointSlowForm A B.frequency B.center B.width
    let cap := (2:ℝ)^J * ((B.width:ℝ)^2 + ‖B.frequency‖^2) * P^2 / 2
    0 ≤ P ∧ P ≤ registeredTransitionShape U J + registeredTransitionShape T J ∧
    registeredWindowCost J δ Z (A ∘ w) ≤ P ∧
    registeredWindowCost J δ Z (fderiv ℝ A ∘ w) ≤ P ∧
    (∀ x ∉ T.body, V =ᶠ[𝓝 x] 0) ∧
    ForcingJet J δ univ Z V cap ∧ registeredWindowCost J δ Z V ≤ cap := by
  intro T A w P V cap
  obtain ⟨_,_,_,_,_,cut,_⟩ := data
  obtain ⟨price,jet,off⟩ := registered_joint_actual_profile T U cut J
  have deriv : ForcingJet J ⟨1,one_pos⟩ univ univ (fderiv ℝ A) P := by
    apply ForcingJet.derivative isOpen_univ jet.smooth jet.budget.2.1
    intro k hk y hy
    simpa only [one_pow,one_mul] using jet.budget.2.2 (k+1) (Nat.succ_le_succ hk) y hy
  obtain ⟨value,p₀⟩ := registered_joint_actual_pull B.center B.width δ Z width small
    (registered_lower_jet jet)
  obtain ⟨slope,p₁⟩ := registered_joint_actual_pull B.center B.width δ Z width small deriv
  refine ⟨jet.budget.2.1,price,p₀,p₁,off,?_⟩
  have eq : cap = (2:ℝ)^J * ((B.width:ℝ)^2 * P^2 + ‖B.frequency‖^2 * P^2) / 2 := by
    unfold cap
    ring
  rw [eq]
  exact registered_joint_slow_jet isOpen_univ (subset_univ Z) A B.frequency
    B.center B.width value slope

#print axioms registered_joint_actual_profile
#print axioms registered_joint_diagonal_actual

theorem registered_joint_actual_cap {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) {J N : ℕ} (grade : J ≤ N)
    (tariff : ℕ → ℝ) {K W α value : ℝ} (kp : 0 ≤ K) (ha : 0 < α)
    (small : (B.width:ℝ) ≤ 1) :
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let A := registeredCoreProfile U false - registeredCoreProfile T false
    let y := GaussianPrimary.offset B.center B.width
    let P := registeredWindowCost (J+1) ⟨1,one_pos⟩ (y '' T.body) A
    let shape := tariff N + K*((1+value)*tariff (N+1)*W/α)
    (∀ k, registeredTransitionShape T k ≤ tariff k ∧ ‖T.frequency‖ ≤ value) →
    (site.scale:ℝ)⁻¹ • fderiv ℝ F B.center ∈ Installation.FirstJetClass.firstJets W α →
    ‖(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) B.center‖ ≤ W →
    RegisteredJointReceipt B mask sm N K U →
    0 ≤ P ∧ P ≤ registeredTransitionShape U N + registeredTransitionShape T N ∧
    registeredTransitionShape U N ≤ shape ∧ registeredTransitionShape T N ≤ tariff N ∧
    P ≤ shape + tariff N ∧ ‖B.frequency‖ ≤ value ∧ ‖U.frequency‖ ≤ value := by
  intro T F A y P shape original floor hess receipt
  obtain ⟨_,_,_,_,freq,cut,_,_,_,_,_,cost,_⟩ := receipt
  have inv := registered_rotation_inverse (fderiv ℝ F B.center) site.scale ha floor
  have nn : 0 ≤ registeredTransitionShape T (N+1) :=
    (registered_profile_global T (N+1) false).2.budget.2.1
  have fresh : registeredTransitionShape U N ≤ shape := cost.trans
    (registered_joint_scale (fderiv ℝ F B.center) site.scale B.width T.frequency
      (fderiv ℝ (fderiv ℝ F) B.center) ha inv small (original N).2 kp
      (original N).1 nn (original (N+1)).1 hess)
  obtain ⟨_,base,_⟩ := registered_joint_actual_profile T U cut J
  obtain ⟨bound,top,_⟩ := registered_joint_actual_profile T U cut N
  have fee : P ≤ registeredTransitionShape U N + registeredTransitionShape T N := by
    refine le_trans ?_ bound
    unfold P registeredWindowCost
    refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
    intro t ht
    rcases ht with rfl | ⟨k,hk,x,_,rfl⟩
    · exact top.budget.2.1
    · exact top.budget.2.2 k (hk.trans (Nat.succ_le_succ grade)) x (mem_univ _)
  refine ⟨base.budget.2.1,fee,fresh,(original N).1,fee.trans (add_le_add fresh (original N).1),
    (original N).2,?_⟩
  rw [freq]
  exact (original N).2

/-- Keep the bill computed from the two physical prices, then compare it
first with the actual normalized price and finally with the uniform cap. -/
theorem registered_joint_actual_bill {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) {N : ℕ} {K : ℝ}
    (receipt : RegisteredJointReceipt B mask sm N K U)
    (J : ℕ) (δ : Pos) (width : (B.width:ℝ)^2 = (δ:ℝ)) (small : (B.width:ℝ) ≤ 1)
    (Z : Set X) (compact : IsCompact Z) {value S : ℝ} (fast : ‖B.frequency‖ ≤ value) :
    let T := B.masked mask sm
    let A := registeredCoreProfile U false - registeredCoreProfile T false
    let y := GaussianPrimary.offset B.center B.width
    let P := registeredWindowCost (J+1) ⟨1,one_pos⟩ (y '' T.body) A
    let P₀ := registeredWindowCost J δ Z (A ∘ y)
    let P₁ := registeredWindowCost J δ Z (fderiv ℝ A ∘ y)
    let bill := (2:ℝ)^J * ((B.width:ℝ)^2 * P₁^2 + ‖B.frequency‖^2 * P₀^2) / 2
    let localCap := (2:ℝ)^J * ((B.width:ℝ)^2 + ‖B.frequency‖^2) * P^2 / 2
    P ≤ S → bill ≤ localCap ∧ localCap ≤ (2:ℝ)^J * (1 + value^2) * S^2 / 2 := by
  intro T A y P P₀ P₁ bill localCap fee
  obtain ⟨nn,_,p₀,p₁,_⟩ := registered_joint_diagonal_actual B U mask sm receipt J δ width small Z
  have reg (mat : FixedGaussianMaterial site) : ContDiff ℝ ∞ (registeredCoreProfile mat false) :=
    GaussianPrimary.envelope_smooth.smul (mat.regular.smul mat.cosine_regular)
  have sa : ContDiff ℝ ∞ A := (reg U).sub (reg T)
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have n₀ : 0 ≤ P₀ := (registered_window_jet J δ Z univ (A ∘ y) compact isOpen_univ
    (subset_univ _) (sa.comp sy).contDiffOn).1.budget.2.1
  have n₁ : 0 ≤ P₁ := (registered_window_jet J δ Z univ (fderiv ℝ A ∘ y) compact isOpen_univ
    (subset_univ _) ((sa.fderiv_right (m:=∞) (by simp)).comp sy).contDiffOn).1.budget.2.1
  constructor
  · have parts := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n₁ p₁ 2) (sq_nonneg (B.width:ℝ)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n₀ p₀ 2) (sq_nonneg ‖B.frequency‖))
    have move := mul_le_mul_of_nonneg_left parts (show 0 ≤ (2:ℝ)^J by positivity)
    exact (div_le_div_of_nonneg_right move (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
      (by unfold localCap; ring)
  have fit := add_le_add ((pow_le_pow_left₀ B.width.property.le small 2).trans_eq (one_pow 2))
    (pow_le_pow_left₀ (norm_nonneg _) fast 2)
  have step := mul_le_mul_of_nonneg_left fit (show 0 ≤ (2:ℝ)^J by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul step (pow_le_pow_left₀ nn fee 2)
    (sq_nonneg _) (by positivity)) (by norm_num)

#print axioms registered_joint_actual_cap
#print axioms registered_joint_actual_bill

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_joint_actual_cap
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (admitted : E₀.admitsBand R order par x h₀ i a)
    (w : Pos) (within : Real.sqrt (h₀^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (θ : (R i.val).packet.commonBody)
    (U : FixedGaussianMaterial site) (J N : ℕ) (grade : J ≤ N)
    {K W α : ℝ} (kp : 0 ≤ K) (ha : 0 < α) (δ : Pos) (Z : Set X) (compact : IsCompact Z) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let F := site.reference ∘ (T.chart.symm : X → M)
    let shape := tariff N + K*((1+value)*tariff (N+1)*W/α)
    let A := registeredCoreProfile U false - registeredCoreProfile T false
    let y := GaussianPrimary.offset B.center B.width
    let P := registeredWindowCost (J+1) ⟨1,one_pos⟩ (y '' T.body) A
    let P₀ := registeredWindowCost J δ Z (A ∘ y)
    let P₁ := registeredWindowCost J δ Z (fderiv ℝ A ∘ y)
    let bill := (2:ℝ)^J * ((B.width:ℝ)^2 * P₁^2 + ‖B.frequency‖^2 * P₀^2) / 2
    let localCap := (2:ℝ)^J * ((B.width:ℝ)^2 + ‖B.frequency‖^2) * P^2 / 2
    (site.scale:ℝ)⁻¹ • fderiv ℝ F z ∈ Installation.FirstJetClass.firstJets W α →
    ‖(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ ≤ W →
    RegisteredJointReceipt B mask sm N K U → (d:ℝ)^2 = (δ:ℝ) →
    0 ≤ P ∧ P ≤ registeredTransitionShape U N + registeredTransitionShape T N ∧
    registeredTransitionShape U N ≤ shape ∧ registeredTransitionShape T N ≤ tariff N ∧
    P ≤ shape + tariff N ∧ ‖B.frequency‖ ≤ value ∧ ‖U.frequency‖ ≤ value ∧
    bill ≤ localCap ∧ localCap ≤ (2:ℝ)^J * (1 + value^2) * (shape + tariff N)^2 / 2 := by
  intro G d Q plan good active B mask sm T tariff F shape A y P P₀ P₁ bill localCap
  intro floor hess receipt width
  have original := E₀.registered_joint_shape R order i a cut rate value positive early
    par band hp small admitted w within bumps z hz θ
  obtain ⟨nn,sum,fresh,old,fee,fast,freq⟩ :=
    CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.registered_joint_actual_cap
      B U mask sm grade tariff kp ha admitted.1 original floor hess receipt
  exact ⟨nn,sum,fresh,old,fee,fast,freq,
    registered_joint_actual_bill B U mask sm receipt J δ width admitted.1 Z compact fast fee⟩

#print axioms ReachedGaussianPartition.registered_joint_actual_cap


set_option maxHeartbeats 11000000 in
/-- Read the exact repaired material at the requested order and pay it from
its original and next-order profiles. The normalized Hessian absorbs the
scale in the tangent inverse. -/
theorem ReachedGaussianPartition.registered_joint_material
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (admitted : E₀.admitsBand R order par x h₀ i a)
    (w : Pos) (within : Real.sqrt (h₀^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (θ : (R i.val).packet.commonBody)
    (U : FixedGaussianMaterial site) (N : ℕ) {K W α : ℝ} (kp : 0 ≤ K) (ha : 0 < α) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let F := site.reference ∘ (T.chart.symm : X → M)
    (site.scale:ℝ)⁻¹ • fderiv ℝ F z ∈ Installation.FirstJetClass.firstJets W α →
    ‖(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ ≤ W →
    RegisteredJointReceipt B mask sm N K U →
    ∃ data : SampledGaussianMaterial U.chart U.body (U.onManifold U.nativeReal)
        (U.onManifold U.nativeImag) (U.extension.phase ∘ (U.chart.symm : X → M)) ((U.width:ℝ)^2) N,
      data.frequency = T.frequency ∧ ‖data.frequency‖ ≤ value ∧
      (data.profile:ℝ) ≤ tariff N + K*((1+value)*tariff (N+1)*W/α) := by
  intro G d Q plan good active B mask sm T tariff F floor hess receipt
  obtain ⟨_,_,_,_,freq,_,_,_,_,_,_,cost,_⟩ := receipt
  have original := E₀.registered_joint_shape R order i a cut rate value positive early par band
    hp small admitted w within bumps z hz θ
  have inv := registered_rotation_inverse (fderiv ℝ F z) site.scale ha floor
  obtain ⟨old,_,price⟩ := registered_transition_material T (N+1)
  have nn : 0 ≤ registeredTransitionShape T (N+1) := old.profile.2.trans_eq price
  have bound := registered_joint_scale (fderiv ℝ F z) site.scale d T.frequency
    (fderiv ℝ (fderiv ℝ F) z) ha inv admitted.1 (original N).2 kp
    (original N).1 nn (original (N+1)).1 hess
  obtain ⟨data,label,profile⟩ := registered_transition_material U N
  refine ⟨data,label.trans freq,?_,profile.le.trans (cost.trans bound)⟩
  rw [label,freq]
  exact (original N).2

#print axioms ReachedGaussianPartition.registered_joint_material

set_option maxHeartbeats 5600000 in
/-- The original comparison already pays order two without a width factor
at every observed point, including the boundary of the observation set. -/
theorem RegisteredFailedStage.radial_joint_hessian_with_prices
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux)
      g Fout μ weightL α room failed.stage orderCap failed.state) :
    let site := roomSite
    ∀ i z, z ∈ site.obs i →
      let F := site.reference ∘ ((site.chart i).symm : X → M)
      ‖(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ ≤ weightL := by
  intro site i z hz F
  let G := (site.scale:ℝ)⁻¹ • F
  let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
  have visible : site.obs i ⊆ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale
  have targets : (site.chart i) ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have reg : ContDiffOn ℝ ∞ F (site.chart i).target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas targets)).contDiffOn
  have op := (site.chart i).open_target
  have dr := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have equal : EqOn T (fderiv ℝ G) (site.chart i).target := by
    intro y hy
    exact (((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul
      (site.scale:ℝ)⁻¹).fderiv.symm
  have hit := op.mem_nhds (visible hz)
  have eq : fderiv ℝ T z = fderiv ℝ (fderiv ℝ G) z :=
    (equal.eventuallyEq_of_mem hit).fderiv_eq
  have scaled : (site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z = fderiv ℝ (fderiv ℝ G) z :=
    (((dr.contDiffAt hit).differentiableAt (by simp)).hasFDerivAt.const_smul
      (site.scale:ℝ)⁻¹).fderiv.symm.trans eq
  have paid : ‖iteratedFDeriv ℝ 0 (fderiv ℝ (fderiv ℝ G)) z‖ ≤ weightL := by
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact (source.global_comparison_jets small i z hz).2.1 2 (by decide) (by decide)
  rw [norm_iteratedFDeriv_zero] at paid
  rw [scaled]
  exact paid

theorem RegisteredFailedStage.radial_joint_hessian_at_order
    {weightL α : ℝ} {orderCap : ℕ}
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage orderCap failed.state) :
    let site := roomSite
    ∀ i z, z ∈ site.obs i →
      let F := site.reference ∘ ((site.chart i).symm : X → M)
      ‖(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ ≤ weightL := by
  exact RegisteredFailedStage.radial_joint_hessian_with_prices (aux:=chosen.block)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ source

#print axioms RegisteredFailedStage.radial_joint_hessian_with_prices
#print axioms RegisteredFailedStage.radial_joint_hessian_at_order

set_option maxHeartbeats 22000000 in
/-- The secondary packet at the actual fourth-exit width. The two
profile orders and the normalized Hessian are paid before any choice
of center or angle. The new material retains the old central mean. -/
theorem RegisteredFailedStage.radial_joint_packet_compact
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (rate value : ℝ) (positive : 0 < rate)
    {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T}
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let N₀ := quarticFeedbackOrder m depth
    let h₁ := secondaryAmplitude site.amplitude
    let hp : 0 < h₁ := (site.secondary stage).positive
    let d : Pos := ⟨Real.sqrt (h₁^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff N₀ + K*((1+value)*tariff (N₀+1)*weightL/α)
    let C := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∀ (F : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) exit (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x) (E₀ : ReachedGaussianPartition F),
    ∀ (w : Pos), E₀.PhysicalBumps F w → (d:ℝ) ≤ (w:ℝ) →
    ∀ (order : ℕ) (scalar : ℝ) (i : ↥E₀.labels) (a : Fin (F i.val).packet.count),
    (F i.val).active ⊆ site.obs (owner i.val) →
    (F i.val).ground.cut = physicalGroundCutoff n →
    (F i.val).packet.PolynomialGaussianBounds r rate value →
    ∀ admitted : E₀.admitsBand F order P.secondary (blockExponent stage) h₁ i a,
    ∀ (z : X) (hz : z ∈ (E₀.equation F i).domain)
      (atoms : OriginalAngularAtoms (E₀.gaussian F order i).law₀),
    let G := E₀.gaussian F order i
    let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
      (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff F order P.secondary band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data F).2.2.1 i).1
    let jac := site.amplitude^((n:ℝ)*P.β)
    let strength := ((F i.val).packet.density a:ℝ) * max 0 (E₀.actualStrength F order (depth-520) scalar i a d z)
    0 ≤ K ∧
    ∃ (U : Fin atoms.count → FixedGaussianMaterial exit)
        (P₀ : GlobalSamplingPrimary ((F i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        ((registeredCoreProfile A true = registeredCoreProfile (B.masked mask sm) true ∧
          RegisteredJointCross (B.masked mask sm) A) ∧
          tsupport (registeredCoreProfile A false - registeredCoreProfile (B.masked mask sm) false) ⊆
            Metric.closedBall (0:X) 4) ∧
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P₀).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P₀).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P₀).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P₀).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        A.source = owner i.val ∧ (A.width:ℝ) = Real.sqrt exit.δ ∧
        A.chart.symm '' A.body ⊆ tsupport (E₀.amplitude F i) ∧
        (∃ data : SampledGaussianMaterial A.chart A.body (A.onManifold A.nativeReal)
            (A.onManifold A.nativeImag) (A.extension.phase ∘ (A.chart.symm : X → M)) ((A.width:ℝ)^2) N₀,
          data.frequency = B.frequency ∧ (data.profile:ℝ) ≤ shape ∧ ‖data.frequency‖ ≤ value) ∧
        (δ:ℝ)^2 * registeredJointCurvature A m δ ≤ C ∧
        ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
          (A.spatialSite.sourceProjection exit.reference exit.σ u v)
          (min C ((max (dist y z) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)) := by
  classical
  intro stage m depth site exit δ N₀ h₁ hp d band K tariff shape C F E₀ w bumps within
  intro order scalar i a observed cut early admitted z hz atoms
  intro G Q plan good active pick mask sm jac strength
  have seenZ : z ∈ site.obs (owner i.val) := observed hz
  have floor := RegisteredFailedStage.radial_slow_floor failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ source (owner i.val) z seenZ
  have hess := RegisteredFailedStage.radial_joint_hessian_at_order failed smooth hμ hμ₁ P
    geometry phase₀ wave₀ source (owner i.val) z seenZ
  have jp : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
  have sp : 0 ≤ strength := mul_nonneg ((F i.val).packet.density a).property (le_max_left _ _)
  obtain ⟨kp,buy⟩ := E₀.registered_uniform_joint_packet_compact F N₀ w bumps
  obtain ⟨U,P₀,same,read⟩ := buy order i a P.secondary band hp admitted z hz atoms jac strength
    jp sp ha floor
  refine ⟨kp,U,P₀,same,?_⟩
  intro j B A amp
  obtain ⟨split,receipt,re,im,centerMean,allMean,offCenter⟩ := read j
  obtain ⟨data,label,fast,profile⟩ := E₀.registered_joint_material F order i a cut rate value
    positive early P.secondary band hp (site.secondary stage).small admitted w within bumps z hz
    (atoms.point j) A N₀ kp ha floor hess receipt
  have receipt' := receipt
  obtain ⟨_,home,_,wide,_,_,sameBody,_⟩ := receipt'
  have location (U : FixedGaussianMaterial exit)
      (home : U.source = (B.masked mask sm).source)
      (sameBody : U.body = (B.masked mask sm).body) :
      U.source = owner i.val ∧
      U.chart.symm '' U.body ⊆ tsupport (E₀.amplitude F i) ∧
      ∀ y ∈ U.body, y ∈ site.obs U.source := by
    let chart₀ := exit.chart (owner i.val)
    have atOwner : U.source = owner i.val := home
    have align : U.chart = chart₀ := by rw [FixedGaussianMaterial.chart,atOwner] <;> rfl
    have support : tsupport (E₀.amplitude F i) ⊆ chart₀.source := by
      rw [((E₀.amplitude_data F).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have held : U.body ⊆ chart₀ '' tsupport (E₀.amplitude F i) := by
      have image : tsupport mask = chart₀ '' tsupport (E₀.amplitude F i) :=
        materialChartPart_tsupport chart₀ _ support
      rw [sameBody,← image]
      exact fun _ hy => (B.masked_body_subset mask sm hy).2
    refine ⟨atOwner,?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨p,hp,rfl⟩ := held hy
      rw [align,chart₀.left_inv (support hp)]
      exact hp
    intro y hy
    obtain ⟨p,hp,rfl⟩ := held hy
    rw [((E₀.amplitude_data F).1 i).2.2.1] at hp
    have mem := (E₀.subordinate i hp).2
    change chart₀ p ∈ Metric.ball (F i.val).center (E₀.width i.val/2) at mem
    have inCell : chart₀ p ∈ (F i.val).active := ((E₀.buffer i.val).2
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (half_le_self (E₀.buffer i.val).1.le) mem))).1
    rw [atOwner]
    exact observed inCell
  obtain ⟨atOwner,support,seen⟩ := location A home sameBody
  have width : (A.width:ℝ) = Real.sqrt exit.δ :=
    (congrArg Subtype.val (show A.width = d from wide)).trans
      (congrArg Real.sqrt (site.fourthExit_width P rfl).1)
  refine ⟨split,receipt,re,im,centerMean,allMean,atOwner,width,support,⟨data,label,profile,fast⟩,?_⟩
  have fit : (A.width:ℝ)^2 = (δ:ℝ) := by
    rw [width]
    exact Real.sq_sqrt δ.property.le
  have unit : (δ:ℝ) ≤ 1 := Real.rpow_le_one exit.positive.le exit.small exit.exponent_nonneg
  have grade : max m 2 ≤ N₀ := by unfold N₀ quarticFeedbackOrder; omega
  have one : 1 ≤ m := (chosen.block (stage+1)).grade_pos
  let G₀ := (e:ℝ)⁻¹ • (site.reference ∘ (A.chart.symm : X → M))
  have sm₀ : ContDiffOn ℝ ∞ G₀ A.chart.target :=
    ((site.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas A.spatialSite.maximal)).contDiffOn).const_smul _
  have reg := sm₀.fderiv_of_isOpen A.chart.open_target (m:=∞) (by simp)
  have ref : ForcingJet (max m 2) δ A.chart.target A.body (fderiv ℝ G₀) (max 1 weightL) := by
    refine ⟨reg,reg.of_le (by simp),zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk x hx
    have first := (RegisteredFailedStage.radial_comparison failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ exp source A.source x (seen x hx) A.chart.target A.chart.open_target (A.target hx) Subset.rfl).1
    exact first.budget.2.2 k (by change k ≤ m+1; omega) x (mem_singleton x)
  have direct := registered_K_direct A (max m 2) δ e (max 1 weightL) μ grade data
    shape value profile fast fit unit rfl ref
  obtain ⟨upper,slots⟩ := registered_K_of_joint A m δ C direct
  refine ⟨upper,?_⟩
  intro y hy u v
  rcases le_total C ((max (dist y z) (δ:ℝ))^2 * registeredJointCurvature A m δ) with le | le
  · rw [min_eq_left le]
    exact slots y hy u v
  · rw [min_eq_right le]
    exact (offCenter m δ).2 y hy u v

#print axioms RegisteredFailedStage.radial_joint_packet_compact

set_option maxHeartbeats 8500000 in
theorem RegisteredFailedStage.radial_joint_packet_diagonal
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (rate value : ℝ) (positive : 0 < rate)
    {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T}
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let N₀ := quarticFeedbackOrder m depth
    let h₁ := secondaryAmplitude site.amplitude
    let hp : 0 < h₁ := (site.secondary stage).positive
    let d : Pos := ⟨Real.sqrt (h₁^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff N₀ + K*((1+value)*tariff (N₀+1)*weightL/α)
    let C := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∀ (F : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) exit (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x) (E₀ : ReachedGaussianPartition F),
    ∀ (w : Pos), E₀.PhysicalBumps F w → (d:ℝ) ≤ (w:ℝ) →
    ∀ (order : ℕ) (scalar : ℝ) (i : ↥E₀.labels) (a : Fin (F i.val).packet.count),
    (F i.val).active ⊆ site.obs (owner i.val) →
    (F i.val).ground.cut = physicalGroundCutoff n →
    (F i.val).packet.PolynomialGaussianBounds r rate value →
    ∀ admitted : E₀.admitsBand F order P.secondary (blockExponent stage) h₁ i a,
    ∀ (z : X) (hz : z ∈ (E₀.equation F i).domain)
      (atoms : OriginalAngularAtoms (E₀.gaussian F order i).law₀),
    let G := E₀.gaussian F order i
    let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
      (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff F order P.secondary band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data F).2.2.1 i).1
    let jac := site.amplitude^((n:ℝ)*P.β)
    let strength := ((F i.val).packet.density a:ℝ) * max 0 (E₀.actualStrength F order (depth-520) scalar i a d z)
    0 ≤ K ∧
    ∃ (U : Fin atoms.count → FixedGaussianMaterial exit)
        (P₀ : GlobalSamplingPrimary ((F i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        (registeredCoreProfile A true = registeredCoreProfile (B.masked mask sm) true ∧
          RegisteredJointCross (B.masked mask sm) A) ∧
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P₀).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P₀).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P₀).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P₀).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        A.source = owner i.val ∧ (A.width:ℝ) = Real.sqrt exit.δ ∧
        A.chart.symm '' A.body ⊆ tsupport (E₀.amplitude F i) ∧
        (∃ data : SampledGaussianMaterial A.chart A.body (A.onManifold A.nativeReal)
            (A.onManifold A.nativeImag) (A.extension.phase ∘ (A.chart.symm : X → M)) ((A.width:ℝ)^2) N₀,
          data.frequency = B.frequency ∧ (data.profile:ℝ) ≤ shape ∧ ‖data.frequency‖ ≤ value) ∧
        (δ:ℝ)^2 * registeredJointCurvature A m δ ≤ C ∧
        ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
          (A.spatialSite.sourceProjection exit.reference exit.σ u v)
          (min C ((max (dist y z) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)) := by
  intro stage m depth site exit δ N₀ h₁ hp d band K tariff shape C F E₀ w bumps within
  intro order scalar i a observed cut early admitted z hz atoms
  intro G Q plan good active pick mask sm jac strength
  obtain ⟨kp,U,P₀,same,read⟩ := RegisteredFailedStage.radial_joint_packet_compact (h:=h)
    (owner:=owner) (tensor:=tensor) (metric:=metric) (H:=H) (r:=r) (laws:=laws) (body:=body)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source T rate value positive
    F E₀ w bumps within order scalar i a observed cut early admitted z hz atoms
  exact ⟨kp,U,P₀,same,fun j => ⟨(read j).1.1,(read j).2⟩⟩

#print axioms RegisteredFailedStage.radial_joint_packet_diagonal

set_option maxHeartbeats 22000000 in
/-- The secondary packet at the actual fourth-exit width. The two
profile orders and the normalized Hessian are paid before any choice
of center or angle. The new material retains the old central mean. -/
theorem RegisteredFailedStage.radial_joint_packet
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (rate value : ℝ) (positive : 0 < rate)
    {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T}
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let N₀ := quarticFeedbackOrder m depth
    let h₁ := secondaryAmplitude site.amplitude
    let hp : 0 < h₁ := (site.secondary stage).positive
    let d : Pos := ⟨Real.sqrt (h₁^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff N₀ + K*((1+value)*tariff (N₀+1)*weightL/α)
    let C := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∀ (F : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) exit (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x) (E₀ : ReachedGaussianPartition F),
    ∀ (w : Pos), E₀.PhysicalBumps F w → (d:ℝ) ≤ (w:ℝ) →
    ∀ (order : ℕ) (scalar : ℝ) (i : ↥E₀.labels) (a : Fin (F i.val).packet.count),
    (F i.val).active ⊆ site.obs (owner i.val) →
    (F i.val).ground.cut = physicalGroundCutoff n →
    (F i.val).packet.PolynomialGaussianBounds r rate value →
    ∀ admitted : E₀.admitsBand F order P.secondary (blockExponent stage) h₁ i a,
    ∀ (z : X) (hz : z ∈ (E₀.equation F i).domain)
      (atoms : OriginalAngularAtoms (E₀.gaussian F order i).law₀),
    let G := E₀.gaussian F order i
    let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
      (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff F order P.secondary band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data F).2.2.1 i).1
    let jac := site.amplitude^((n:ℝ)*P.β)
    let strength := ((F i.val).packet.density a:ℝ) * max 0 (E₀.actualStrength F order (depth-520) scalar i a d z)
    0 ≤ K ∧
    ∃ (U : Fin atoms.count → FixedGaussianMaterial exit)
        (P₀ : GlobalSamplingPrimary ((F i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P₀).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P₀).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P₀).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P₀).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        A.source = owner i.val ∧ (A.width:ℝ) = Real.sqrt exit.δ ∧
        A.chart.symm '' A.body ⊆ tsupport (E₀.amplitude F i) ∧
        (∃ data : SampledGaussianMaterial A.chart A.body (A.onManifold A.nativeReal)
            (A.onManifold A.nativeImag) (A.extension.phase ∘ (A.chart.symm : X → M)) ((A.width:ℝ)^2) N₀,
          data.frequency = B.frequency ∧ (data.profile:ℝ) ≤ shape ∧ ‖data.frequency‖ ≤ value) ∧
        (δ:ℝ)^2 * registeredJointCurvature A m δ ≤ C ∧
        ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
          (A.spatialSite.sourceProjection exit.reference exit.σ u v)
          (min C ((max (dist y z) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)) := by
  intro stage m depth site exit δ N₀ h₁ hp d band K tariff shape C F E₀ w bumps within
  intro order scalar i a observed cut early admitted z hz atoms
  intro G Q plan good active pick mask sm jac strength
  obtain ⟨kp,U,P₀,same,read⟩ := RegisteredFailedStage.radial_joint_packet_diagonal (h:=h)
    (owner:=owner) (tensor:=tensor) (metric:=metric) (H:=H) (r:=r) (laws:=laws) (body:=body)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source T rate value positive
    F E₀ w bumps within order scalar i a observed cut early admitted z hz atoms
  exact ⟨kp,U,P₀,same,fun j => (read j).2⟩

#print axioms RegisteredFailedStage.radial_joint_packet

end SupportPrice
end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
