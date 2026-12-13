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
  obtain ⟨kp,buy⟩ := E₀.registered_uniform_joint_packet_at_price F N₀ w bumps
  obtain ⟨U,P₀,same,read⟩ := buy order i a P.secondary band hp admitted z hz atoms jac strength
    jp sp ha floor
  refine ⟨kp,U,P₀,same,?_⟩
  intro j B A amp
  obtain ⟨receipt,re,im,centerMean,allMean,offCenter⟩ := read j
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
  refine ⟨receipt,re,im,centerMean,allMean,atOwner,width,support,⟨data,label,profile,fast⟩,?_⟩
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

#print axioms RegisteredFailedStage.radial_joint_packet

/-- A strict failure is witnessed by an actual differentiated scalar
projection in the interior of the chosen body. Neither direction can be
zero, and an observation at the center must be of order at least two. -/
def RegisteredJointExcess {site : Site} (A : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C ε : ℝ) : Prop :=
  ∃ x ∈ interior A.body,
    ε < min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) ∧
    ∃ u v : X, u ≠ 0 ∧ v ≠ 0 ∧ ∃ k ≤ m, (x = A.center → 2 ≤ k) ∧
      ε*(‖u‖*‖v‖) < (δ:ℝ)^k * ‖iteratedFDeriv ℝ k
        (A.spatialSite.sourceProjection site.reference site.σ u v) x‖

theorem registered_joint_test {site : Site} (A : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C ε : ℝ) (nn : 0 ≤ ε)
    (core : ∀ u v : X, ForcingJet 1 δ A.chart.target {A.center}
      (A.spatialSite.sourceProjection site.reference site.σ u v) 0)
    (paid : ∀ x ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v)
      (min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)))
    (no : ¬ RegisteredJointExcess A m δ C ε) :
    ∀ x ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v) (ε*(‖u‖*‖v‖)) := by
  intro x hx u v
  have slot := paid x hx u v
  have ok := mul_nonneg nn (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  by_cases hi : x ∈ interior A.body
  · refine ⟨slot.smooth,slot.budget.1,ok,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    by_contra! bad
    have strict := bad.trans_le (slot.budget.2.2 k hk x (mem_singleton x))
    have nu : u ≠ 0 := by
      intro h
      simp [h] at strict
    have nv : v ≠ 0 := by
      intro h
      simp [h] at strict
    have costly : ε < min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) :=
      lt_of_not_ge fun h => strict.not_ge
        (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
    refine no ⟨x,hi,costly,u,v,nu,nv,k,hk,?_,bad⟩
    intro atCenter
    by_contra! low
    rw [atCenter] at bad
    exact bad.not_ge (((core u v).budget.2.2 k (by omega) A.center (mem_singleton _)).trans ok)
  exact (registered_joint_boundary A x (A.target hx) hi m δ u v).increase ok

#print axioms registered_joint_test

set_option maxHeartbeats 36000000 in
/-- Assemble the same repaired fields in the actual fourth-exit grid.
The choices precede the comparison with the quoted prices. If the
secondary estimate fails, exhibit a strict jet excess at a specific
address, with the actual derivative, order, and both directions. -/
theorem RegisteredFailedStage.radial_joint_grid
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
    let site := roomSite
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    (∀ x, (R x).active ⊆ site.obs (owner x)) →
    (∀ x, Metric.closedBall (R x).center (2*(R x).radius) ⊆
      CenteredGaussianMenu.sourceInterior site (owner x)) →
    ∀ rate value : ℝ, ∀ positive : 0 < rate,
    (∀ x, (R x).ground.cut = physicalGroundCutoff n ∧ (R x).packet.PolynomialGaussianBounds r rate value) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) → E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let H₀ := quarticFeedbackOrder m depth
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let repair := registeredJointConstant (M:=M) (n:=n) (L:=L) H₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    ∃ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
    (∀ a, (src a).width = d) ∧
    (∀ a, (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
    (∀ a, (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2) ∧
    (∀ a, 0 ≤ t a) ∧
    let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
    (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) ∧
    (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) ∧
    ∃ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
    (∀ a, ((raw a).profile:ℝ) ≤ shape ∧ ‖(raw a).frequency‖ ≤ value) ∧
    ∀ (reply : RegisteredPhysicalQuote),
    let radius := reply.mass*reply.intensity
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (reply.shape:ℝ) → value ≤ (reply.frequency:ℝ) →
    (W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(reply.error:ℝ)) := by
  intro stage m depth count site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ repair tariff shape cap₀
  classical
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  have smaller (x : M) : Metric.closedBall (F x).center (2*(F x).radius) ⊆
      CenteredGaussianMenu.sourceInterior exit (owner x) :=
    (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (fit x) (by norm_num : (0:ℝ) ≤ 2))).trans (collars x)
  have ample (x : M) : 8*(w:ℝ) ≤ (F x).radius := by
    change 8*(w:ℝ) ≤ 32*(w:ℝ)
    linarith only [w.property]
  obtain ⟨within,admitted⟩ := E₀.registered_band_from_flight F order P.secondary
    (site.secondary stage).positive (site.secondary stage).small one kept
    (fun i => smaller i.val) (fun i => ample i.val) (registered_fourth_flight P site.positive site.small)
  have seen (x : M) : (F x).active ⊆ site.obs (owner x) := by
    have sub : (F x).active ⊆ (R x).active := Metric.ball_subset_ball (fit x)
    exact sub.trans (observed x)
  let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
    (Fintype.equivFin (E₀.chargedGridIndex F i step)).symm l
  let node := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
  have hz (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :
      node i l ∈ (E₀.equation F i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _
      (isCompact_closedBall _ _) step _).mp (loc i l).2.property
  have cell (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :=
    RegisteredFailedStage.radial_joint_packet (h:=h) (owner:=owner) (tensor:=tensor)
      (metric:=metric) (H:=H) (r:=r)
      (laws:=fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (body:=fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source T rate value positive
      F E₀ w bumps within order scalar i (loc i l).1 (seen i.val)
      (rooms i.val).1 (rooms i.val).2 (admitted i (loc i l).1) (node i l) (hz i l) (atoms i l)
  choose U prim same read using fun i l => (cell i l).2
  let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
  let roomAt := E₀.chargedGridRoom F order step atoms
  let address := E₀.chargedGridPhaseData F order step d atoms
  have delta : s = (d:ℝ) := congrArg Real.sqrt (site.fourthExit_width P rfl).1
  have rad := (secondaryAmplitude_angular site.positive P).1
  have sp : 0 < s := lt_of_lt_of_eq d.property delta.symm
  let index := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin index).symm
  let l := fun a : Fin W.weight.count => (enum a).1.2
  let pick := fun a : Fin W.weight.count => (Fintype.equivFin (E₀.chargedGridIndex F (roomAt a) step)).symm (l a)
  let center := fun a : Fin W.weight.count => physicalLatticeSite (step:ℝ) (pick a).2.val
  let atom := fun a : Fin W.weight.count => atoms (roomAt a) (l a)
  let angle := fun a : Fin W.weight.count => (enum a).2.2
  have hc (a : Fin W.weight.count) : center a ∈ (E₀.equation F (roomAt a)).domain := by
    apply ((E₀.buffer (roomAt a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let src := fun a : Fin W.weight.count => U (roomAt a) (l a) (angle a)
  have readAt (a : Fin W.weight.count) := read (roomAt a) (l a) (angle a)
  have tracked {B A : FixedGaussianMaterial exit} {mask : X → ℝ}
      {sm : ContDiff ℝ ∞ mask} {N : ℕ} {K : ℝ}
      (receipt : RegisteredJointReceipt B mask sm N K A) :
      A.center = B.center ∧ A.frequency = B.frequency ∧ A.body ⊆ B.body := by
    obtain ⟨_,_,ctr,_,freq,_,sameBody,_⟩ := receipt
    refine ⟨ctr,freq,?_⟩
    rw [sameBody]
    exact fun _ hy => (B.masked_body_subset mask sm hy).1
  have widths (a) : (src a).width = d := by
    obtain ⟨_,_,_,_,_,_,wide,_⟩ := readAt a
    exact Subtype.ext wide
  have located (a) : (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ k, |(y-(address a).2.1) k| ≤ (d:ℝ)*(3/site.amplitude^P.β) := by
    obtain ⟨receipt,_,_,_,_,home,_,support,_⟩ := readAt a
    refine ⟨home,support,?_⟩
    let G := E₀.gaussian F order (roomAt a)
    let χ := (G.menu (pick a).1).cutoff
    have cut : ∀ v ∈ tsupport χ, ∀ k : Fin n, |v k| ≤ ((3:ℝ≥0):ℝ) := by
      intro v hv k
      have inside : v ∈ Metric.closedBall (0:X) 2 := (F (roomAt a).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v k).trans ((show ‖v‖ ≤ 2 by
        simpa only [Metric.mem_closedBall,dist_zero_right] using inside).trans (by norm_num))
    have hp : 0 < secondaryAmplitude site.amplitude := (site.secondary stage).positive
    let ds : Pos := ⟨s,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    have band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
      (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
    have radius : Q.radius (pick a).1 ds = secondaryAmplitude site.amplitude^P.secondary.β :=
      ((physical_band_radius P.secondary band).2.2 _ hp).1
    intro y hy k
    have live : y ∈ primaryCutoffBody (fun v => χ (Q.radius (pick a).1 ds • v)) (center a) ds :=
      (tracked receipt).2.2 hy
    rw [radius] at live
    have bound : |(y-center a) k| ≤ s*(3/secondaryAmplitude site.amplitude^P.secondary.β) :=
      primaryCutoffBody_coordinate_bound _ (center a) ds
        (scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos hp P.secondary.β) cut) y live k
    rw [delta,rad] at bound
    exact bound
  have idents (a) : (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2 := by
    have record := tracked (readAt a).1
    refine ⟨record.1,?_⟩
    have freq : (src a).frequency = (((E₀.gaussian F order (roomAt a)).menu (pick a).1).mark
        ((atom a).point (angle a)) (s,center a)).frequency := record.2.1
    rw [delta] at freq
    exact freq
  let t := fun a : Fin W.weight.count => (atom a).weight (angle a) *
    (((F (roomAt a).val).packet.density (pick a).1:ℝ) * max 0
      (E₀.actualStrength F order (depth-520) scalar (roomAt a) (pick a).1 s (center a)))
  have nonneg (a : Fin W.weight.count) : 0 ≤ t a :=
    mul_nonneg ((atom a).positive (angle a)).le (mul_nonneg
      ((F (roomAt a).val).packet.density (pick a).1).property (le_max_left _ _))
  let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t a)
  have re (a : Fin W.weight.count) :
      W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal := by
    let i := roomAt a
    let j := angle a
    exact (read i (l a) j).2.1
  have im (a : Fin W.weight.count) :
      W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag := by
    let i := roomAt a
    let j := angle a
    exact (read i (l a) j).2.2.1
  have perNode (a : Fin W.weight.count) :
      ∃ raw : SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (raw.profile:ℝ) ≤ shape ∧ ‖raw.frequency‖ ≤ value := by
    obtain ⟨_,_,_,_,_,_,_,_,⟨data,_,profile,freq⟩,_⟩ := readAt a
    exact ⟨data,profile,freq⟩
  choose data fee using perNode
  refine ⟨prim,src,t,widths,located,idents,nonneg,re,im,data,fee,?_⟩
  intro reply radius paid J fees mass sheet lawBound sheetsBound prices bound profile frequency
  have intensity (a : Fin W.weight.count) : t a ≤ (radius:ℝ)^2 := by
    have cap := E₀.charged_grid_atomic_intensity_le F order (depth-520) J scalar (roomAt a)
      (pick a).1 ⟨s,sp⟩ w within (center a) (hc a) fees (prices _ _) mass sheet
      (lawBound _) (sheetsBound _ _) (atom a) (angle a)
    exact cap.trans (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2)
  let ε := site.amplitude^(2:ℝ)*(reply.error:ℝ)
  by_cases failure : ∃ a, RegisteredJointExcess (src a) m δ cap₀ ε
  · exact Or.inr failure
  left
  refine RegisteredFailedStage.radial_room_secondary_changed (q:=q) (h:=h) (owner:=owner)
    (spatialLoss:=spatialLoss) (metric:=metric) (H:=H) (r:=r) failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ tensor dual basis C sheets slots det dv power reply B K u paid R counts T reg fit
    E₀ bumps order deg scalar arity layout packets prim src t widths located intensity data
    (fun a => by exact_mod_cast (show ((data a).profile:ℝ) ≤ (reply.shape:ℝ) from
      (fee a).1.trans profile)) (fun a => (fee a).2.trans frequency) ?_ re im
  intro a x hx u₀ v₀
  obtain ⟨receipt,_,_,_,_,_,_,_,_,_,field⟩ := readAt a
  obtain ⟨_,_,base,_,_,_,_,_,_,_,_,_,core⟩ := receipt
  have central : ∀ u v : X, ForcingJet 1 δ (src a).chart.target {(src a).center}
      ((src a).spatialSite.sourceProjection exit.reference exit.σ u v) 0 := by
    rw [show (src a).center = center a from base]
    exact core δ
  have capAt : ∀ y ∈ (src a).body, ∀ u v : X, ForcingJet m δ (src a).chart.target {y}
      ((src a).spatialSite.sourceProjection exit.reference exit.σ u v)
      (min cap₀ ((max (dist y (src a).center) (δ:ℝ))^2 *
        registeredJointCurvature (src a) m δ) * (‖u‖*‖v‖)) := by
    rw [show (src a).center = center a from base]
    exact field
  have εp : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg site.positive.le _) reply.error.property
  have localPrice := registered_joint_test (src a) m δ cap₀ ε εp central capAt
    (fun bad => failure ⟨a,bad⟩) x hx u₀ v₀
  refine ⟨(src a).chart.target,(src a).chart.open_target,(src a).target hx,?_⟩
  exact localPrice.increase (by unfold ε; exact le_of_eq (by ring))

#print axioms RegisteredFailedStage.radial_joint_grid

theorem registered_gauge_coordinate_cost (N : ℕ) (δ : Pos) (z : X) (r : ℝ)
    (wide : (δ:ℝ) ≤ r) (Z : Set X) (compact : IsCompact Z)
    (cover : Z ⊆ Metric.closedBall z r) :
    registeredWindowCost N δ Z (fun x => x-z) ≤ r := by
  let B := Metric.closedBall z r
  have h : ForcingJet N δ univ B (fun x => x-z) (r*1) := by
    apply registered_gauge_primitive N δ z r wide univ isOpen_univ (subset_univ B)
      _ (contDiff_id.sub contDiff_const).contDiffOn (sub_self _)
    apply ForcingJet.congr isOpen_univ (subset_univ B)
      ((ForcingJet.const (ContinuousLinearMap.id ℝ X)).increase ContinuousLinearMap.norm_id_le)
    exact fun x _ => ((hasFDerivAt_id x).sub_const z).fderiv
  rw [mul_one] at h
  exact (registered_window_jet N δ Z univ _ compact isOpen_univ (subset_univ _) h.smooth).2 _
    (registered_trim_jet h (Subset.refl univ) cover)

#print axioms registered_gauge_coordinate_cost

end SupportPrice

end QuarterGauge

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
