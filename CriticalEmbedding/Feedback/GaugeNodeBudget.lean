import CriticalEmbedding.Feedback.GaugeCubatureResolve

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

/-- A single material is chosen for each distinct angular point. The
constant mask used to access the cell theorem leaves the already masked
physical fields unchanged. -/
private theorem registered_gauge_node_choice {site : Site}
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    (receipt : Θ → FixedGaussianMaterial site → Prop)
    (buy : ∀ l : Fin Q.count, ∃ U : FixedGaussianMaterial site, receipt (Q.point l) U) :
    ∃ (U : Fin Q.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary Θ n M),
      (∀ j k, Q.point j = Q.point k → U j = U k) ∧
      ∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
        receipt (Q.point j) (U j) ∧
        (Q.positions P).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
        (Q.positions P).imagPosition j = amp • (U j).onManifold (U j).nativeImag := by
  obtain ⟨U,P,paid,agree,fields⟩ := registered_primary_marked_cell Q (fun _ => 1) contDiff_const
    jac strength jp sp receipt (by rintro _ ⟨l,rfl⟩; exact buy l)
  refine ⟨U,P,agree,?_⟩
  intro j amp
  let B := U j
  let T := B.masked (fun _ => 1) contDiff_const
  have re : T.nativeReal = B.nativeReal := by
    funext y
    exact ((B.masked_positions (fun _ => 1) contDiff_const y).1).trans (one_smul ℝ _)
  have im : T.nativeImag = B.nativeImag := by
    funext y
    exact ((B.masked_positions (fun _ => 1) contDiff_const y).2).trans (one_smul ℝ _)
  refine ⟨paid j,?_ ,?_⟩
  · have hr : (Q.positions P).realPosition j = amp • T.onManifold T.nativeReal := (fields j).1
    rw [re] at hr
    exact hr
  · have hi : (Q.positions P).imagPosition j = amp • T.onManifold T.nativeImag := (fields j).2.1
    rw [im] at hi
    exact hi

/-- Reserve the spatial coordinate on the true support in offset variables,
including the cutoff boundary. -/
private theorem registered_node_offset {n : ℕ}
    (z : CriticalEmbedding.E n) (d : Pos) (τ : ℝ) (hp : 0 < τ) (one : τ ≤ 1)
    (χ : CriticalEmbedding.E n → ℝ) (inside : tsupport χ ⊆ Metric.closedBall 0 2)
    (V : Set (CriticalEmbedding.E n)) (cp : IsCompact V)
    (inc : V ⊆ primaryCutoffBody (fun y => χ (τ • y)) z d) (k : ℕ) :
    ForcingJet k ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' V)
      (id : CriticalEmbedding.E n → CriticalEmbedding.E n) (2/τ) := by
  let Z := GaussianPrimary.offset z d '' V
  have reg : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z := cp.image reg.continuous
  have sub : Z ⊆ Metric.closedBall 0 (2/τ) := by
    rintro _ ⟨y,hy,rfl⟩
    have live : τ • GaussianPrimary.offset z d y ∈ tsupport χ :=
      (tsupport_comp_subset_preimage χ (continuous_const_smul τ))
        ((primaryCutoffBody_offset _ z d y).1 (inc hy))
    have bound : ‖τ • GaussianPrimary.offset z d y‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using inside live
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm] at bound
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_div_iff₀ hp).mpr bound
  have wide : (1:ℝ) ≤ 2/τ := (le_div_iff₀ hp).mpr (by linarith)
  have price := registered_gauge_coordinate_cost k ⟨1,one_pos⟩ 0 (2/τ) wide Z compact sub
  have eq : (fun x : CriticalEmbedding.E n => x-0) = id := funext fun _ => sub_zero _
  rw [eq] at price
  exact (registered_window_jet k ⟨1,one_pos⟩ Z univ id compact isOpen_univ (subset_univ _)
    contDiff_id.contDiffOn).1.increase price

def registeredNodeSignalPrice (site : Site) (rate value : ℝ) (hr : 0 < rate) (k : ℕ) : ℝ :=
  (2:ℝ)^k * materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ k *
    ((groundParameterMenu n rate value hr).positionPrice k:ℝ)

set_option maxHeartbeats 24000000 in
/-- A corrected positive angular table for one actual lattice sheet.
The unchanged and corrected real and imaginary fields use the same weights.
The same chosen material supplies the strain identity and all Gram jets. -/
theorem ReachedGaussianPartition.registered_gauge_installed_sheet
    (order p : ℕ) (scalar : ℝ) (step : Pos) (j : E₀.registeredSheetIndex R step)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order j.1).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (w : Pos) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w)
    (cut : (R j.1.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R j.1.val).packet.PolynomialGaussianBounds r rate value)
    {weight α : ℝ} (ha : 0 < α) :
    let i := j.1
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
    let a := loc.1
    let z := physicalLatticeSite (step:ℝ) loc.2.val
    let hz : z ∈ (E₀.equation R i).domain :=
      (E₀.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step _).mp loc.2.property)
    ∀ admitted : E₀.admitsBand R order par x site.amplitude i a,
    (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α →
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band site.positive i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let selected := plan.selected (d:ℝ) good z active
    let old := fun θ => (selected θ).masked mask sm
    let jac := ((step:ℝ)/(d:ℝ))^n
    let strength := ((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p scalar i a d z)
    let frozen := E₀.chargedGridPrimary R order p scalar par band i d step j.2
    let τ := site.amplitude^par.β
    let receipt := fun θ (U : FixedGaussianMaterial site) =>
      let T := old θ
      let F := site.reference ∘ (T.chart.symm : X → M)
      let J := fderiv ℝ F z
      let A := R i.val
      let field := A.packet.original a
      let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
      let N := fun k => field.angular.realGround k pt
      let m := (G.menu a).mark θ ((d:ℝ),z)
      let ξ := m.frequency
      let b := field.angular.right pt
      let lift := registeredSlowColumn (site:=site) (owner i.val) z
      let C := fun k => lift (b k)
      let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
      let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
      let c := registeredGroundCarrier m T.cutoff 1 d z false
      let s := registeredGroundCarrier m T.cutoff 1 d z true
      let δ := (d:ℝ)^2
      let V := fun g f => registeredGaugeField g f z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
      let a₀ := registeredGaugeSignal m T.cutoff false
      let a₁ := registeredGaugeSignal m T.cutoff true
      let P := registeredGaugeProfile a₀ a₁ d (C 0) (C 1) L₀ L₁
      let «D» := registeredGaugeProfile a₁ (-a₀) d (C 0) (C 1) L₀ L₁
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧ U.frequency = T.frequency ∧
      U.cutoff = T.cutoff ∧ U.body = T.body ∧ U.nativeReal = V c s ∧ U.nativeImag = V s (-c) ∧
      ‖ξ‖ ≤ value ∧ (∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α)) ∧
      (∀ y u v, registeredNativeGram U y u v = registeredNativeGram T y u v +
        δ * registeredGaugeCorrection P «D» ξ d (GaussianPrimary.offset z d y) u v) ∧
      (∀ (k : ℕ) (u v : X),
        let Z := GaussianPrimary.offset z d '' T.body
        let price := registeredNodeSignalPrice site rate value positive (k+1)
        let fee := registeredGaugeGramPrice k d ξ (C 0) (C 1) L₀ L₁ (2/τ) price u v
        let read := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B (z+(d:ℝ) • y) u v
        ForcingJet k ⟨1,one_pos⟩ univ Z (read U - read T) fee) ∧
      ∀ y ∈ U.chart.target, ∀ u v : X,
        let dc := fderiv ℝ c y
        let ds := fderiv ℝ s y
        let change := fun w => registeredGaugeChange δ (c y) (s y) (dc w) (ds w) (C 0) (C 1) L₀ L₁ (y-z) w
        let tail := registeredGaugeTail (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z))
          (N 0) (N 1) dc ds change
        let slow := fun w t => (δ*dc w+s y*ξ w)*b 1 t + (δ*ds w-c y*ξ w)*b 0 t
        U.spatialSite.sourceProjection site.reference site.σ u v y =
          site.σ⁻¹*(tail u v+tail v u) + slow u v+slow v u
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
      (prim : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ l k, atoms.point l = atoms.point k → U l = U k) ∧
      ∀ l, let T := old (atoms.point l)
        let amp := Real.sqrt jac*Real.sqrt (atoms.weight l*strength)
        T.source = owner i.val ∧ T.chart.symm '' T.body ⊆ tsupport (E₀.amplitude R i) ∧
        (∀ y ∈ T.body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/τ)) ∧
        (atoms.positions frozen).realPosition l = amp • T.onManifold T.nativeReal ∧
        (atoms.positions frozen).imagPosition l = amp • T.onManifold T.nativeImag ∧
        (atoms.positions prim).realPosition l = amp • (U l).onManifold (U l).nativeReal ∧
        (atoms.positions prim).imagPosition l = amp • (U l).onManifold (U l).nativeImag ∧
        receipt (atoms.point l) (U l) := by
  intro i loc a z hz admitted floor G d Q plan good active mask sm selected old jac strength frozen τ receipt
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have sp : 0 ≤ strength := mul_nonneg ((R i.val).packet.density a).property (le_max_left _ _)
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have dx : 0 < x := by rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
  have small : (d:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small dx.le)).trans_eq Real.sqrt_one
  have rad : Q.radius a d = τ := ((physical_band_radius par band).2.2 site.amplitude site.positive).1
  have sub (θ) : (old θ).body ⊆ primaryCutoffBody
      (fun y => (R i.val).ground.cut (τ • y)) z d := by
    intro y hy
    have h := ((selected θ).masked_body_subset mask sm hy).1
    change y ∈ primaryCutoffBody (fun v => (R i.val).ground.cut (Q.radius a d • v)) z d at h
    rw [rad] at h
    exact h
  have buy (l : Fin atoms.count) : ∃ U, receipt (atoms.point l) U := by
    obtain ⟨U,home,ctr,wd,freq,co,body,re,im,price,identity,_,source⟩ :=
      E₀.registered_gauge_atom_gram R order i a par band site.positive admitted z hz atoms l ha floor
    have bound := ((R i.val).gaussian_mark_bounds
      (materialChartPart (site.chart (owner i.val)) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early
      a (atoms.point l) ⟨z,hz⟩ (d:ℝ)).2
    rw [Prod.norm_def] at bound
    refine ⟨U,home,ctr,wd,freq,co,body,re,im,(max_le_iff.mp bound).1,price,identity,?_,source⟩
    intro k u v Z price₀ fee read
    let θ := atoms.point l
    let T := old θ
    let m := (G.menu a).mark θ ((d:ℝ),z)
    have cp : IsCompact T.body := primaryCutoffBody_compact T.cutoff T.compact z d
    have coord := registered_node_offset z d τ tp tone (R i.val).ground.cut
      (R i.val).ground.cutSupport T.body cp (sub θ) (k+1)
    have sig (b : Bool) : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z
        (registeredGaugeSignal m T.cutoff b) price₀ := by
      have eq : T.cutoff = fun y => mask (z+(d:ℝ) • y)*(R i.val).ground.cut (τ • y) := by
        rw [← rad] <;> rfl
      rw [eq]
      exact E₀.registered_gauge_signal R order (k+1) i a cut rate value positive early d w
        small within bumps site.smallScale τ ⟨tp.le,tone⟩ z hz θ Z b
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a θ).val)
    let b := field.angular.right pt
    let ξ := m.frequency
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let C := fun t => lift (b t)
    let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
    let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
    have paid := registered_gauge_gram_price coord (sig false) (sig true) d ξ (C 0) (C 1) L₀ L₁ u v
    have back (y : X) : GaussianPrimary.offset z d (z+(d:ℝ) • y) = y := by
      change (d:ℝ)⁻¹ • (z+(d:ℝ) • y-z) = y
      rw [add_comm z,add_sub_cancel_right,inv_smul_smul₀ d.property.ne']
    refine ForcingJet.congr isOpen_univ (subset_univ Z) paid ?_
    intro y _
    simp only [Pi.sub_apply,read,identity,back]
    <;> ring
  obtain ⟨U,prim,agree,placed⟩ := registered_gauge_node_choice atoms jac strength jp sp receipt buy
  refine ⟨U,prim,agree,?_⟩
  intro l T amp
  let B := selected (atoms.point l)
  let e := site.chart (owner i.val)
  have inside : T.body ⊆ E₀.chargedGridBody R order par (x:=x) site.positive i a z := by
    intro y hy
    refine ⟨sub (atoms.point l) hy,?_⟩
    have support : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have hit : y ∈ tsupport mask := (B.masked_body_subset mask sm hy).2
    rw [show tsupport mask = e '' tsupport (E₀.amplitude R i) from
      materialChartPart_tsupport e _ support] at hit
    obtain ⟨v,hv,rfl⟩ := hit
    change e.symm (e v) ∈ tsupport (E₀.amplitude R i)
    rwa [e.left_inv (support hv)]
  have bodies := E₀.charged_grid_position_body R order p scalar par band site.positive i a admitted z hz jac atoms l
  have eq := plan.family_at (d:ℝ) good z active
  have pair := registered_masked_positions B (E₀.amplitude R i) sm
  obtain ⟨paid,gr,gi⟩ := placed l
  refine ⟨rfl,(Set.image_mono inside).trans bodies.2.2.2.2.1,?_,?_,?_,gr,gi,paid⟩
  · intro y hy k
    refine bodies.2.2.2.2.2 (3:ℝ≥0) ?_ y (inside hy) k
    intro v hv t
    have q : v ∈ Metric.closedBall (0:X) 2 := (R i.val).ground.cutSupport hv
    exact (PiLp.norm_apply_le v t).trans ((show ‖v‖ ≤ 2 by
      simpa only [Metric.mem_closedBall,dist_zero_right] using q).trans (by norm_num))
  · change Real.sqrt (atoms.weight l) •
      (Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p scalar i a d z)) •
        (fun y => E₀.amplitude R i y • (plan.family (d:ℝ) z).realPosition (atoms.point l) y)) = _
    rw [eq,mul_assoc jac]
    exact (registered_primary_reweight (a:=strength) (atoms.positive l) jp _).trans
      (congrArg (fun f => amp • f) pair.1)
  · change Real.sqrt (atoms.weight l) •
      (Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p scalar i a d z)) •
        (fun y => E₀.amplitude R i y • (plan.family (d:ℝ) z).imagPosition (atoms.point l) y)) = _
    rw [eq,mul_assoc jac]
    exact (registered_primary_reweight (a:=strength) (atoms.positive l) jp _).trans
      (congrArg (fun f => amp • f) pair.2)

#print axioms ReachedGaussianPartition.registered_gauge_installed_sheet

/-- Turn the offset price of the chosen materials into its global source-chart
price. On the complement of the closed body both gradients vanish as germs,
so enlarging to the whole chart needs no auxiliary cutoff. -/
theorem registered_node_native_jet {site : Site} (T U : FixedGaussianMaterial site)
    (body : U.body = T.body) (z : X) (d : Pos) (u v : X) (k : ℕ) (fee : ℝ) :
    let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
    let read := fun (B : FixedGaussianMaterial site) (w : X) => raw B (z+(d:ℝ) • w)
    ForcingJet k ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' T.body) (read U - read T) fee →
    ForcingJet k d univ univ (raw T - raw U) fee ∧
      tsupport (raw T - raw U) ⊆ T.body := by
  intro raw read paid
  let f := raw U - raw T
  let x := fun w : X => z+(d:ℝ) • w
  let y := GaussianPrimary.offset z d
  have back (w : X) : x (y w) = w := by
    dsimp only [x,y,GaussianPrimary.offset]
    rw [smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  have smooth : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have reg : ContDiffOn ℝ ∞ f univ := by
    have top : ContDiffOn ℝ ∞ (f ∘ x) univ := paid.smooth
    apply (top.comp smooth.contDiffOn (show MapsTo y univ univ from fun _ _ => mem_univ _)).congr
    intro w _
    simp only [Function.comp_apply,back]
  have dead (B : FixedGaussianMaterial site) (w : X) (hw : w ∉ B.body) :
      raw B =ᶠ[𝓝 w] (fun _ => (0:ℝ)) := by
    have r : B.nativeReal =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hw (B.spatialSite.local_support.1 h))
    have i : B.nativeImag =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hw (B.spatialSite.local_support.2 h))
    filter_upwards [r.fderiv (𝕜:=ℝ),i.fderiv (𝕜:=ℝ)] with a hr hi
    simp [raw,registeredNativeGram,hr,hi]
  have off (w : X) (hw : w ∉ T.body) : f =ᶠ[𝓝 w] (fun _ => (0:ℝ)) := by
    filter_upwards [dead T w hw,dead U w (by rwa [body])] with a ht hu
    simp only [f,Pi.sub_apply,ht,hu,sub_self]
  have chart : ForcingJet k d univ univ f fee := by
    refine ⟨reg,reg.of_le (by simp),paid.budget.2.1,?_⟩
    intro l hl w _
    by_cases hw : w ∈ T.body
    · have h := paid.budget.2.2 l hl (y w) ⟨w,hw,rfl⟩
      have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
        f z (inv_ne_zero d.property.ne') l (y w)
      simp only [inv_inv] at scale
      change (1:ℝ)^l * ‖iteratedFDeriv ℝ l (fun a => f (z+(d:ℝ) • a)) (y w)‖ ≤ fee at h
      rw [one_pow,one_mul,scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.2.le _)] at h
      change (d:ℝ)^l * ‖iteratedFDeriv ℝ l f (x (y w))‖ ≤ fee at h
      rwa [back] at h
    rw [((off w hw).iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using paid.budget.2.1
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℝ),Pi.zero_apply,norm_zero,mul_zero]
      exact paid.budget.2.1
  constructor
  · rw [← neg_sub]
    exact ForcingJet.neg isOpen_univ (subset_univ _) chart
  · intro w hw
    by_contra miss
    have vanish : raw T - raw U =ᶠ[𝓝 w] 0 := by
      filter_upwards [dead T w miss,dead U w (by rwa [body])] with a ht hu
      simp only [Pi.sub_apply,ht,hu,sub_self,Pi.zero_apply]
    exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hw

#print axioms registered_node_native_jet

private theorem registered_node_lift {ξ b : StrongDual ℝ X} {price α value R₀ : ℝ}
    (ha : 0 < α) (freq : ‖ξ‖ ≤ value) (size : ‖b‖ ≤ R₀) (lift : StrongDual ℝ X → Y)
    (paid : ∀ v, ‖lift v‖ ≤ |price| * (‖v‖/α)) :
    let P := |price| * (R₀/α)
    ‖lift b‖ ≤ P ∧ ‖registeredGaugeSlope ξ b (lift b) (lift ξ)‖ ≤ value*P := by
  intro P
  have vn := (norm_nonneg _).trans freq
  have rn := (norm_nonneg _).trans size
  have val : ‖lift b‖ ≤ P := (paid b).trans (by dsimp [P]; gcongr)
  have vel : ‖lift ξ‖ ≤ |price| * (value/α) := (paid ξ).trans (by gcongr)
  have sm (u : StrongDual ℝ X) (x : Y) : ‖u.smulRight x‖ ≤ ‖u‖ * ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_right_comm ‖u‖]
    exact mul_le_mul_of_nonneg_right (u.le_opNorm _) (norm_nonneg _)
  refine ⟨val,?_⟩
  rw [registeredGaugeSlope,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((sm ξ (lift b)).trans (mul_le_mul freq val (norm_nonneg _) vn))
      ((sm b (lift ξ)).trans (mul_le_mul size vel (norm_nonneg _) rn))))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  dsimp only [P]
  exact le_of_eq (by ring)

/-- The transition price precedes the lattice and both families of nodes.
Only the two right columns, the paid signal and the original strength
remain. The whole radius loss is a single inverse square. -/
theorem registered_node_budget (site : Site) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T : FixedGaussianMaterial site) (o : L) (y : X),
      y ∈ (site.chart o).target → (site.chart o).symm y ∈ site.window o →
      (site.chart o).symm y ∈ T.chart.symm '' T.body →
      ∀ (ξ b₀ b₁ : StrongDual ℝ X) (lift : StrongDual ℝ X → Y)
        (d : Pos) (value α τ A jac strength : ℝ),
        (d:ℝ) ≤ 1 → ‖ξ‖ ≤ value → 0 < α → 0 < τ → τ ≤ 1 →
        0 ≤ jac → 0 ≤ strength →
        (∀ v, ‖lift v‖ ≤ |site.slope| * (‖v‖/α)) →
        let L₀ := registeredGaugeSlope ξ b₀ (lift b₀) (lift ξ)
        let L₁ := registeredGaugeSlope ξ b₁ (lift b₁) (lift ξ)
        let t := (T.chart : M → X) ∘ (site.chart o).symm
        let B := (2:ℝ)^(0+1:ℕ)*A*(‖(d:ℝ) • lift b₁‖ + ‖L₀‖*(2/τ)) +
          (2:ℝ)^(0+1:ℕ)*A*(‖(-(d:ℝ)) • lift b₀‖ + ‖L₁‖*(2/τ))
        let slope := (|(d:ℝ)| + ‖ξ‖) * |B| * ‖fderiv ℝ t y‖
        let P := |site.slope| * (max ‖b₀‖ ‖b₁‖/α)
        jac*strength*slope^2 ≤ jac*strength*((1+value)*(4*|A| * (P+value*P*2))*K)^2/τ^2 := by
  obtain ⟨K,one,tr⟩ := compact_material_native_transition_price site.atlas.chart
    site.atlas.smoothChart site.window (fun i => (site.closed i).isCompact) site.inside 1
  refine ⟨K,one,?_⟩
  intro T o y atY win hit ξ b₀ b₁ lift d value α τ A jac strength small freq ha tp tone jp sp paid
  intro L₀ L₁ t B slope P
  have tr₁ : ‖fderiv ℝ t y‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using tr T.source o
      (site.center T.source) (site.center o) site.scale site.smallScale 1 le_rfl le_rfl y
      atY ⟨T.window hit,win⟩
  obtain ⟨v₀,h₀⟩ := registered_node_lift ha freq (le_max_left ‖b₀‖ ‖b₁‖) lift paid
  obtain ⟨v₁,h₁⟩ := registered_node_lift ha freq (le_max_right ‖b₀‖ ‖b₁‖) lift paid
  have pn : 0 ≤ P := (norm_nonneg _).trans v₀
  have vn := (norm_nonneg _).trans freq
  have e₀ : ‖(-(d:ℝ)) • lift b₀‖ ≤ P := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos d.property]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans v₀
  have e₁ : ‖(d:ℝ) • lift b₁‖ ≤ P := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans v₁
  have row (u r : ℝ) (up : 0 ≤ u) (rp : 0 ≤ r) (e : u ≤ P) (h : r ≤ value*P) :
      |(2:ℝ)^(0+1:ℕ)*A*(u+r*(2/τ))| * τ ≤ 2*|A| * (P+value*P*2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ u+r*(2/τ) by positivity),
      abs_of_nonneg (show (0:ℝ) ≤ 2^(0+1:ℕ) by positivity),pow_one,mul_assoc,add_mul,
      mul_assoc r,div_mul_cancel₀ _ tp.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add ((mul_le_of_le_one_right up tone).trans e)
      (mul_le_mul_of_nonneg_right h (by norm_num))) (by positivity)
  have bill : |B| * τ ≤ 4*|A| * (P+value*P*2) := by
    dsimp only [B]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) tp.le).trans ?_
    rw [add_mul]
    exact (add_le_add (row _ _ (norm_nonneg _) (norm_nonneg _) e₁ h₀)
      (row _ _ (norm_nonneg _) (norm_nonneg _) e₀ h₁)).trans (le_of_eq (by ring))
  have final : slope*τ ≤ (1+value)*(4*|A| * (P+value*P*2))*K := by
    dsimp only [slope]
    rw [mul_right_comm _ _ τ,mul_assoc (|(d:ℝ)| + ‖ξ‖),abs_of_pos d.property]
    exact mul_le_mul (mul_le_mul (add_le_add small freq) bill (by positivity) (by positivity))
      tr₁ (norm_nonneg _) (by positivity)
  apply (le_div_iff₀ (pow_pos tp 2)).mpr
  rw [mul_assoc (jac*strength),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp only [slope]; positivity) final 2)
    (mul_nonneg jp sp)

#print axioms registered_node_budget

/-- The angular budget is selected on the template before the site.
At a charged center no additional factor is paid for its slope. -/
theorem ReachedGaussianPartition.registered_node_slope
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (z:X) (hz:z∈(E₀.equation R i).domain) (θ:(R i.val).packet.commonBody)
    {α K:ℝ} (positive:0<α) (selected:(R i.val).packet.RightPrice K) :
    let A:=R i.val
    let field:=A.packet.original a
    let pt:=(z,field.offset z+A.packet.samplingRadius • (A.packet.key a θ).val)
    let b:=field.angular.right pt
    |site.slope| * (max ‖b 0‖ ‖b 1‖/α) ≤ K/α := by
  intro A field pt b
  have paid:=selected z (A.subset hz) a (A.packet.key a θ)
  exact (mul_le_of_le_one_left (div_nonneg ((norm_nonneg (b 0)).trans (le_max_left _ ‖b 1‖)) positive.le)
    site.slope_le).trans (div_le_div_of_nonneg_right paid.2 positive.le)

#print axioms ReachedGaussianPartition.registered_node_slope

/-- A common price for all the directions, nodes and sheets of a band.
The inverse square of the cutoff radius is the sole scale loss here. -/
def registeredGaugeNodePrice (k : ℕ) (τ A value P : ℝ) : ℝ :=
  (2:ℝ)^k * ((1+value)*(2*(2:ℝ)^(k+1)*|A| * (P+value*P*2)))^2 / τ^2

theorem registeredGaugeNodePrice_nonneg (k : ℕ) (τ A value P : ℝ) :
    0 ≤ registeredGaugeNodePrice k τ A value P := by
  unfold registeredGaugeNodePrice
  positivity

set_option maxHeartbeats 4000000 in
theorem registered_gauge_gram_price_le_uniform
    (k : ℕ) (d : Pos) (ξ b₀ b₁ : StrongDual ℝ X) (lift : StrongDual ℝ X → Y)
    (small : (d:ℝ) ≤ 1) {τ A value price α K : ℝ}
    (tp : 0 < τ) (tone : τ ≤ 1) (ha : 0 < α) (freq : ‖ξ‖ ≤ value)
    (paid : ∀ v, ‖lift v‖ ≤ |price| * (‖v‖/α))
    (uniform : |price| * (max ‖b₀‖ ‖b₁‖/α) ≤ K/α) (u v : X) :
    let L₀ := registeredGaugeSlope ξ b₀ (lift b₀) (lift ξ)
    let L₁ := registeredGaugeSlope ξ b₁ (lift b₁) (lift ξ)
    registeredGaugeGramPrice k d ξ (lift b₀) (lift b₁) L₀ L₁ (2/τ) A u v ≤
      (d:ℝ)^2 * registeredGaugeNodePrice k τ A value (K/α) * (‖u‖*‖v‖) := by
  intro L₀ L₁
  let P:=K/α
  let B:=(2:ℝ)^(k+1)*A*(‖(d:ℝ) • lift b₁‖ + ‖L₀‖*(2/τ)) +
    (2:ℝ)^(k+1)*A*(‖(-(d:ℝ)) • lift b₀‖ + ‖L₁‖*(2/τ))
  let m:=(2:ℝ)^(k+1)*|A| * (P+value*P*2)
  let bill:=fun w:X=>|(d:ℝ)| * (‖w‖*B) + |ξ w| * B
  obtain ⟨v₀,h₀⟩:=registered_node_lift ha freq (le_max_left ‖b₀‖ ‖b₁‖) lift paid
  obtain ⟨v₁,h₁⟩:=registered_node_lift ha freq (le_max_right ‖b₀‖ ‖b₁‖) lift paid
  have vn:0≤value:=(norm_nonneg _).trans freq
  have pn:0≤P:=(norm_nonneg _).trans (v₀.trans uniform)
  have mn:0≤m:=by dsimp only [m]; positivity
  have e₀:‖(-(d:ℝ)) • lift b₀‖ ≤ P:=by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos d.property]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans (v₀.trans uniform)
  have e₁:‖(d:ℝ) • lift b₁‖ ≤ P:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans (v₁.trans uniform)
  have col (x r:ℝ) (xp:0≤x) (rp:0≤r) (e:x≤P) (h:r≤value*P) :
      |(2:ℝ)^(k+1)*A*(x+r*(2/τ))| * τ ≤ m:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ x+r*(2/τ) by positivity),
      abs_of_nonneg (show (0:ℝ) ≤ 2^(k+1) by positivity),mul_assoc,add_mul,
      mul_assoc r,div_mul_cancel₀ _ tp.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add ((mul_le_of_le_one_right xp tone).trans e)
      (mul_le_mul_of_nonneg_right h (by norm_num))) (by positivity)
  have bound:|B|≤(2*m)/τ:=by
    apply (le_div_iff₀ tp).mpr
    dsimp only [B]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) tp.le).trans ?_
    rw [add_mul,two_mul]
    exact add_le_add
      (col _ _ (norm_nonneg _) (norm_nonneg _) e₁ (h₀.trans (mul_le_mul_of_nonneg_left uniform vn)))
      (col _ _ (norm_nonneg _) (norm_nonneg _) e₀ (h₁.trans (mul_le_mul_of_nonneg_left uniform vn)))
  have row (w:X): |bill w|≤(1+value)*((2*m)/τ)*‖w‖:=by
    have first:|(d:ℝ)|≤1:=by rwa [abs_of_pos d.property]
    have second:|ξ w|≤value*‖w‖:=
      (ξ.le_opNorm _).trans (mul_le_mul_of_nonneg_right freq (norm_nonneg _))
    have fact:bill w=(|(d:ℝ)| * ‖w‖+|ξ w|)*B:=by dsimp only [bill]; ring
    rw [fact,abs_mul,abs_of_nonneg (show 0≤|(d:ℝ)| * ‖w‖+|ξ w| by positivity)]
    exact (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right first (norm_nonneg w)) second)
      bound (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  change (d:ℝ)^2*((2:ℝ)^k*bill u*bill v)≤_
  have product:=mul_le_mul (row u) (row v) (abs_nonneg _) ((abs_nonneg _).trans (row u))
  rw [←abs_mul] at product
  rw [mul_assoc ((2:ℝ)^k)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans product) (by positivity : 0≤(2:ℝ)^k))
    (sq_nonneg (d:ℝ))).trans ?_
  dsimp only [registeredGaugeNodePrice,m,P]
  exact le_of_eq (by ring)

#print axioms registered_gauge_gram_price_le_uniform

/-- Exact readings retained for the same pair whose difference is priced. -/
def ReachedGaussianPartition.RegisteredActualStrain
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (T U : FixedGaussianMaterial site) : Prop :=
      let G := E₀.gaussian R order i
      let F := site.reference ∘ (T.chart.symm : X → M)
      let J := fderiv ℝ F z
      let A := R i.val
      let field := A.packet.original a
      let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
      let N := fun k => field.angular.realGround k pt
      let m := (G.menu a).mark θ ((d:ℝ),z)
      let ξ := m.frequency
      let b := field.angular.right pt
      let lift := registeredSlowColumn (site:=site) (owner i.val) z
      let C := fun k => lift (b k)
      let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
      let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
      let c := registeredGroundCarrier m T.cutoff 1 d z false
      let s := registeredGroundCarrier m T.cutoff 1 d z true
      let δ := (d:ℝ)^2
      let V := fun g f => registeredGaugeField g f z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
      let a₀ := registeredGaugeSignal m T.cutoff false
      let a₁ := registeredGaugeSignal m T.cutoff true
      let P := registeredGaugeProfile a₀ a₁ d (C 0) (C 1) L₀ L₁
      let «D» := registeredGaugeProfile a₁ (-a₀) d (C 0) (C 1) L₀ L₁
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧ U.frequency = T.frequency ∧
      U.cutoff = T.cutoff ∧ U.body = T.body ∧ U.nativeReal = V c s ∧ U.nativeImag = V s (-c) ∧
      (∀ y u v, registeredNativeGram U y u v = registeredNativeGram T y u v +
        δ * registeredGaugeCorrection P «D» ξ d (GaussianPrimary.offset z d y) u v) ∧
      ∀ y ∈ U.chart.target, ∀ u v : X,
        let dc := fderiv ℝ c y
        let ds := fderiv ℝ s y
        let change := fun w => registeredGaugeChange δ (c y) (s y) (dc w) (ds w) (C 0) (C 1) L₀ L₁ (y-z) w
        let tail := registeredGaugeTail (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z))
          (N 0) (N 1) dc ds change
        let slow := fun w t => (δ*dc w+s y*ξ w)*b 1 t + (δ*ds w-c y*ξ w)*b 0 t
        U.spatialSite.sourceProjection site.reference site.σ u v y =
          site.σ⁻¹*(tail u v+tail v u) + slow u v+slow v u

/-- A single table of corrected positions for all derivative orders. -/
def ReachedGaussianPartition.RegisteredActualGrid
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) : Prop :=
    ∀ (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      let Q := atoms i l
      let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let a := loc.1
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let strength := ((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p scalar i a d z)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step l
      ∃ T U : Fin Q.count → FixedGaussianMaterial site,
        (∀ j k, Q.point j = Q.point k → U j = U k) ∧
        (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
          (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
          (T j).source = owner i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (E₀.amplitude R i) ∧
          (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^par.β)) ∧
          (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
          (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
          (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
          (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
          ∀ (k:ℕ) (u v:X),
            let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
            ForcingJet k d univ univ (raw (T j) - raw (U j))
              ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
        ∀ j, E₀.RegisteredActualStrain R order i a z d (Q.point j) (T j) (U j)

/-- The constant is fixed on the template. Neither the grid nor its
angular cubature has to precede this choice. -/
def ReachedGaussianPartition.RegisteredGridPurchase (K:ℝ) : Prop :=
  ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → E₀.PhysicalBumps R w →
    (∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n) →
    ∀ (rate value : ℝ) (positive : 0 < rate),
    (∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) →
    ∀ (weight α : ℝ), 0 < α →
    (∀ i a, E₀.admitsBand R order par x site.amplitude i a) →
    (∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) →
    let τ := site.amplitude^par.β
    let F := fun k => registeredGaugeNodePrice k τ
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
    (∀ k, 0 ≤ F k) ∧ ∃ (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      E₀.RegisteredActualGrid R order p scalar step atoms par band prim F

set_option maxHeartbeats 50000000 in
theorem ReachedGaussianPartition.registered_gauge_actual_grid {K : ℝ}
    (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K) :
    E₀.RegisteredGridPurchase R K := by
  classical
  intro order p scalar step atoms stage par x band w within bumps cut rate value positive early
    weight α ha admitted floor τ F
  refine ⟨fun k => registeredGaugeNodePrice_nonneg _ _ _ _ _,?_⟩
  let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have dx : 0 < x := by rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
  have small : (d:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small dx.le)).trans_eq Real.sqrt_one
  let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) =>
    (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let center := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
  have hz (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
      center i l ∈ (E₀.equation R i).domain :=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step _).mp (loc i l).2.property)
  have sheet (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :=
    E₀.registered_gauge_installed_sheet R order p scalar step ⟨i,l⟩ (atoms i l) par band w
      within bumps (cut i) rate value positive (early i) ha (admitted i (loc i l).1) (floor i _ (hz i l))
  choose U prim receipt using sheet
  refine ⟨prim,?_⟩
  intro i l Q idx a z d₁ jac strength frozen
  let G := E₀.gaussian R order i
  let family := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let plan := family.plan a
  have good : (d:ℝ) ∈ Ioc 0 plan.cap :=
    ⟨d.property,((E₀.admitsBand_iff R order par band site.positive i a).mp (admitted i a)).2⟩
  have active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure (hz i l))
  let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
  let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  let T := fun j : Fin Q.count => (plan.selected (d:ℝ) good z active (Q.point j)).masked mask sm
  obtain ⟨agree,fields⟩ := receipt i l
  refine ⟨T,U i l,agree,?_,?_⟩
  · intro j amp
    obtain ⟨home,held,tight,fr,fi,gr,gi,src,_,_,_,_,body,_,_,freq,paid,_,jet,_⟩ := fields j
    refine ⟨src,body,home,held,tight,fr,fi,gr,gi,?_⟩
    intro k u v raw
    have native := (registered_node_native_jet (T j) (U i l j) body z d u v k _ (jet k u v)).1
    have uniform := E₀.registered_node_slope R i a z (hz i l) (Q.point j) ha (right i)
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a (Q.point j)).val)
    let b := field.angular.right pt
    let ξ := ((G.menu a).mark (Q.point j) ((d:ℝ),z)).frequency
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    exact native.increase (registered_gauge_gram_price_le_uniform
      (A:=registeredNodeSignalPrice site rate value positive (k+1)) k d ξ (b 0) (b 1) lift
      small tp tone ha freq paid uniform u v)
  · intro j
    obtain ⟨_,_,_,_,_,_,_,src,ctr,wd,fq,cutoff,body,re,im,_,_,identity,_,strain⟩ := fields j
    exact ⟨src,ctr,wd,fq,cutoff,body,re,im,identity,strain⟩

#print axioms ReachedGaussianPartition.registered_gauge_actual_grid

/-- Keep the center formula that the original plan used, including the
installed partition mask. No extra restriction is placed on the atoms. -/
def ReachedGaussianPartition.RegisteredMaskedGrid
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) : Prop :=
    ∀ (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      let Q := atoms i l
      let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let a := loc.1
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let strength := ((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p scalar i a d z)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step l
      ∃ T U : Fin Q.count → FixedGaussianMaterial site,
        (∀ j, (T j).cutoff = fun y =>
          materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i) (z+(d:ℝ) • y) *
            (R i.val).ground.cut (site.amplitude^par.β • y)) ∧
        (∀ j k, Q.point j = Q.point k → U j = U k) ∧
        (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
          (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
          (T j).source = owner i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (E₀.amplitude R i) ∧
          (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^par.β)) ∧
          (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
          (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
          (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
          (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
          ∀ (k:ℕ) (u v:X),
            let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
            ForcingJet k d univ univ (raw (T j) - raw (U j))
              ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
        ∀ j, E₀.RegisteredActualStrain R order i a z d (Q.point j) (T j) (U j)

theorem ReachedGaussianPartition.registered_masked_forget
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F) :
    E₀.RegisteredActualGrid R order p scalar step atoms par band prim F := by
  intro i l Q loc a z d jac strength frozen
  obtain ⟨T,U,_,fields⟩ := grid i l
  exact ⟨T,U,fields⟩

set_option maxHeartbeats 50000000 in
theorem ReachedGaussianPartition.registered_gauge_masked_grid {K : ℝ}
    (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K) :
  ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → E₀.PhysicalBumps R w →
    (∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n) →
    ∀ (rate value : ℝ) (positive : 0 < rate),
    (∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) →
    ∀ (weight α : ℝ), 0 < α →
    (∀ i a, E₀.admitsBand R order par x site.amplitude i a) →
    (∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) →
    let τ := site.amplitude^par.β
    let F := fun k => registeredGaugeNodePrice k τ
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
    (∀ k, 0 ≤ F k) ∧ ∃ (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F := by
  classical
  intro order p scalar step atoms stage par x band w within bumps cut rate value positive early
    weight α ha admitted floor τ F
  refine ⟨fun k => registeredGaugeNodePrice_nonneg _ _ _ _ _,?_⟩
  let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have dx : 0 < x := by rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
  have small : (d:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small dx.le)).trans_eq Real.sqrt_one
  let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) =>
    (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let center := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
  have hz (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
      center i l ∈ (E₀.equation R i).domain :=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step _).mp (loc i l).2.property)
  have sheet (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :=
    E₀.registered_gauge_installed_sheet R order p scalar step ⟨i,l⟩ (atoms i l) par band w
      within bumps (cut i) rate value positive (early i) ha (admitted i (loc i l).1) (floor i _ (hz i l))
  choose U prim receipt using sheet
  refine ⟨prim,?_⟩
  intro i l Q idx a z d₁ jac strength frozen
  let G := E₀.gaussian R order i
  let family := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let plan := family.plan a
  have good : (d:ℝ) ∈ Ioc 0 plan.cap :=
    ⟨d.property,((E₀.admitsBand_iff R order par band site.positive i a).mp (admitted i a)).2⟩
  have active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure (hz i l))
  let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
  let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  let T := fun j : Fin Q.count => (plan.selected (d:ℝ) good z active (Q.point j)).masked mask sm
  obtain ⟨agree,fields⟩ := receipt i l
  refine ⟨T,U i l,?_,agree,?_,?_⟩
  · intro j
    have rad : family.radius a d = site.amplitude^par.β :=
      ((physical_band_radius par band).2.2 site.amplitude site.positive).1
    change (T j).cutoff = fun y => mask (z+(d:ℝ) • y) *
      (R i.val).ground.cut (site.amplitude^par.β • y)
    rw [← rad] <;> rfl
  · intro j amp
    obtain ⟨home,held,tight,fr,fi,gr,gi,src,_,_,_,_,body,_,_,freq,paid,_,jet,_⟩ := fields j
    refine ⟨src,body,home,held,tight,fr,fi,gr,gi,?_⟩
    intro k u v raw
    have native := (registered_node_native_jet (T j) (U i l j) body z d u v k _ (jet k u v)).1
    have uniform := E₀.registered_node_slope R i a z (hz i l) (Q.point j) ha (right i)
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a (Q.point j)).val)
    let b := field.angular.right pt
    let ξ := ((G.menu a).mark (Q.point j) ((d:ℝ),z)).frequency
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    exact native.increase (registered_gauge_gram_price_le_uniform
      (A:=registeredNodeSignalPrice site rate value positive (k+1)) k d ξ (b 0) (b 1) lift
      small tp tone ha freq paid uniform u v)
  · intro j
    obtain ⟨_,_,_,_,_,_,_,src,ctr,wd,fq,cutoff,body,re,im,_,_,identity,_,strain⟩ := fields j
    exact ⟨src,ctr,wd,fq,cutoff,body,re,im,identity,strain⟩

#print axioms ReachedGaussianPartition.registered_gauge_masked_grid

section RegisteredActualProfiles
open Metric

def registeredReturnTariff (k : ℕ) (A value P : ℝ) : ℝ :=
  let B := value+P+value*P*2
  2^(k+1)*A*B + 2^(k+1)*A*B

set_option maxHeartbeats 15000000 in
private theorem registered_return_profile_pair {value P A : ℝ}
    (U : FixedGaussianMaterial site) (m : PolynomialMark (Fin 1) n (criticalDim n))
    (z : X) (d : Pos) (χ : X → ℝ) (center : U.center = z)
    (width : U.width = d) (cut : U.cutoff = χ)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (n₀ : ‖m.realCoeff 0‖ ≤ value) (n₁ : ‖m.imagCoeff 0‖ ≤ value)
    (p₀ : ‖C₀‖ ≤ P) (p₁ : ‖C₁‖ ≤ P) (l₀ : ‖L₀‖ ≤ value*P) (l₁ : ‖L₁‖ ≤ value*P)
    (small : (d:ℝ) ≤ 1) (Z : Set X) (k : ℕ)
    (coord : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y : X => (d:ℝ) • y) 2)
    (sig : ∀ b, ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (registeredGaugeSignal m χ b) A) :
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    let V := fun g f => registeredGaugeField g f z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    U.nativeReal = V c s → U.nativeImag = V s (-c) →
    ∃ f g : X → Y,
      U.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
      U.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • f y)
        (registeredReturnTariff k A value P) ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • g y)
        (registeredReturnTariff k A value P) := by
  intro c s V re im
  let H := { U with frequency := m.frequency }
  obtain ⟨B,_,ctr,wd,fr,co,_,br,bi⟩ := registered_gauge_material H m rfl C₀ C₁ L₀ L₁
  have ctr' : B.center = z := ctr.trans center
  have wd' : B.width = d := wd.trans width
  have co' : B.cutoff = χ := co.trans cut
  obtain ⟨r,i⟩ := registered_gauge_profiles B m fr C₀ C₁ L₀ L₁
    (by simpa only [ctr,wd,co] using br) (by simpa only [ctr,wd,co] using bi)
  change B.frequency = m.frequency at fr
  simp only [H,center,width,cut] at br bi
  simp only [wd',co'] at r i
  refine ⟨B.realShape,B.imagShape,?_,?_,?_,?_⟩
  · have eq : U.nativeReal = B.nativeReal := re.trans br.symm
    rw [eq,FixedGaussianMaterial.nativeReal,fr,ctr',wd']
  · have eq : U.nativeImag = B.nativeImag := im.trans bi.symm
    rw [eq,FixedGaussianMaterial.nativeImag,fr,ctr',wd']
  all_goals
    have ds : (d:ℝ)^2 ≤ 1 := pow_le_one₀ d.property.le small
    have nr : ‖m.realCoeff 0+(d:ℝ)^2 • C₁‖ ≤ value+P := by
      refine (norm_add_le _ _).trans (add_le_add n₀ ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ds).trans p₁
    have ni : ‖m.imagCoeff 0-(d:ℝ)^2 • C₀‖ ≤ value+P := by
      refine (norm_sub_le _ _).trans (add_le_add n₁ ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ds).trans p₀
    have pr := (ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.const (m.realCoeff 0+(d:ℝ)^2 • C₁))
      (ForcingJet.linear isOpen_univ (subset_univ Z) L₀ coord)).increase
        (add_le_add nr (mul_le_mul_of_nonneg_right l₀ (by norm_num : (0:ℝ) ≤ 2)))
    have pi₁ := (ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.const (m.imagCoeff 0-(d:ℝ)^2 • C₀))
      (ForcingJet.linear isOpen_univ (subset_univ Z) L₁ coord)).increase
        (add_le_add ni (mul_le_mul_of_nonneg_right l₁ (by norm_num : (0:ℝ) ≤ 2)))
  · change ForcingJet _ _ _ _ (registeredCoreProfile B false) _
    rw [r]
    exact ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) pr)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) pi₁)
  · change ForcingJet _ _ _ _ (registeredCoreProfile B true) _
    rw [i]
    exact ForcingJet.add isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) pr)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) pi₁)


set_option maxHeartbeats 45000000 in
theorem ReachedGaussianPartition.registered_actual_profiles
    (order k : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {weight α K : ℝ} (ha : 0 < α) (right : (R i.val).packet.RightPrice K)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (w : Pos) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let «D» := E₀.chargedGridBody R order par (x:=x) site.positive i a z
    let Z := GaussianPrimary.offset z d '' «D»
    let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
    let fee := registeredReturnTariff k (registeredNodeSignalPrice site rate value positive (k+1))
      value (K/α)
    T.cutoff = (fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y)) →
    T.source = owner i.val → T.chart.symm '' T.body ⊆ tsupport (E₀.amplitude R i) →
    E₀.RegisteredActualStrain R order i a z d θ T U →
    U.source = owner i.val ∧ U.body ⊆ «D» ∧
    ∃ f g : X → Y,
      U.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
      U.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • f y) fee ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • g y) fee := by
  intro d τ «D» Z m fee masked home held strain
  obtain ⟨src,ctr,wd,_,co,body,re,im,_⟩ := strain
  have sub : U.body ⊆ «D» := by
    intro y hy
    refine ⟨?_,?_⟩
    · have same : tsupport U.cutoff ⊆ tsupport (fun v => (R i.val).ground.cut (τ • v)) := by
        rw [co,masked]
        apply closure_mono
        intro v hv
        exact (mul_ne_zero_iff.mp hv).2
      change y ∈ primaryCutoffBody U.cutoff U.center U.width at hy
      rw [ctr,wd] at hy
      exact (primaryCutoffBody_offset _ z d y).2 (same ((primaryCutoffBody_offset _ z d y).1 hy))
    · have eq : T.chart = site.chart (owner i.val) := congrArg site.chart home
      rw [eq] at held
      exact held ⟨y,body ▸ hy,rfl⟩
  refine ⟨src.trans home,sub,?_⟩
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have fine : (d:ℝ) ≤ τ := by
    change Real.sqrt (site.amplitude^x) ≤ site.amplitude^par.β
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases band with h | h <;> rw [h] <;> linarith only [par.fine_width,blockExponent_pos stage]
  have small := fine.trans tone
  let D₀ := primaryCutoffBody (fun y => (R i.val).ground.cut (τ • y)) z d
  have cp : IsCompact D₀ := primaryCutoffBody_compact _
    (by
      have co : IsCompact (tsupport (fun y : X => (R i.val).ground.cut (τ • y))) := by
        apply (isCompact_closedBall (0:X) (2/τ)).of_isClosed_subset (isClosed_tsupport _)
        intro y hy
        have live := (R i.val).ground.cutSupport
          ((tsupport_comp_subset_preimage _ (continuous_const_smul τ)) hy)
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos tp,mul_comm] at live
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (le_div_iff₀ tp).mpr live
      exact co) z d
  have coord : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y : X => (d:ℝ) • y) 2 := by
    have id₀ := registered_node_offset z d τ tp tone (R i.val).ground.cut (R i.val).ground.cutSupport
      D₀ cp Subset.rfl (k+1)
    have into : «D» ⊆ D₀ := inter_subset_left
    have id₁ := registered_trim_jet id₀ Subset.rfl (Set.image_mono into)
    apply (ForcingJet.scale isOpen_univ (subset_univ Z) (d:ℝ) id₁).increase
    rw [abs_of_pos d.property]
    exact (mul_le_mul_of_nonneg_right fine (by positivity : 0 ≤ 2/τ)).trans_eq
      (by rw [mul_comm,div_mul_cancel₀ _ tp.ne'])
  have sig (b : Bool) : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (registeredGaugeSignal m T.cutoff b)
      (registeredNodeSignalPrice site rate value positive (k+1)) := by
    rw [masked]
    exact E₀.registered_gauge_signal R order (k+1) i a cut rate value positive early d w small within
      bumps site.smallScale τ ⟨tp.le,tone⟩ z hz θ Z b
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let N := fun k => field.angular.realGround k pt
  let ξ := m.frequency
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  have size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value :=
    ((R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨z,hz⟩ (d:ℝ)).2
  simp only [Prod.norm_def,max_le_iff] at size
  have paid : ∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α) :=
    fun β => (registered_slow_column (site:=site) (owner i.val) z β ha floor).1
  have uniform := E₀.registered_node_slope R i a z hz θ ha right
  obtain ⟨v₀,h₀⟩ := registered_node_lift ha size.1 (le_max_left ‖b 0‖ ‖b 1‖) lift paid
  obtain ⟨v₁,h₁⟩ := registered_node_lift ha size.1 (le_max_right ‖b 0‖ ‖b 1‖) lift paid
  have hn := mul_le_mul_of_nonneg_left uniform ((norm_nonneg _).trans size.1)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : m.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : m.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  apply registered_return_profile_pair U m z d T.cutoff ctr wd co (C 0) (C 1) L₀ L₁
    size.2.2.2.1 size.2.2.2.2 (v₀.trans uniform) (v₁.trans uniform) (h₀.trans hn) (h₁.trans hn)
    small Z k coord sig
  · try dsimp only
    rw [rc,ic]
    exact re
  · try dsimp only
    rw [rc,ic]
    exact im

#print axioms ReachedGaussianPartition.registered_actual_profiles
end RegisteredActualProfiles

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
