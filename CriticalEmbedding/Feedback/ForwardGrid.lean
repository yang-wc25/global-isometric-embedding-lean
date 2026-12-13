import CriticalEmbedding.Feedback.GroundEnergy
import CriticalEmbedding.Feedback.PrimaryCounting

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
section RegisteredPrimaryReading
variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
  {law : ∀ i, Measure (angle i)} {points : I → ℕ}

section RegisteredForwardGrid

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

-- The two profile bounds and the physical projection are charged on the
-- very same placement, prior to restricting its extension.
def RegisteredForwardPrice {site : Site} (A : FixedGaussianMaterial site)
    (ρ : ℝ) (N m : ℕ) (shape : ℝ≥0) (fee : X → X → ℝ) : Prop :=
  let active := {x : X | ρ • GaussianPrimary.offset A.center A.width x ∈ Metric.closedBall (0:X) 2}
  let sample := GaussianPrimary.offset A.center A.width '' A.body
  tsupport A.nativeReal ⊆ active ∧ tsupport A.nativeImag ⊆ active ∧
  ForcingJet (N+1) ⟨1,one_pos⟩ univ sample
    (fun y => GaussianPrimary.envelope y • A.realShape y) shape ∧
  ForcingJet (N+1) ⟨1,one_pos⟩ univ sample
    (fun y => GaussianPrimary.envelope y • A.imagShape y) shape ∧
  ∀ x ∈ A.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
    ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v) (fee u v)

private theorem ReachedGaussianPartition.registered_trim_at_room
    (i : ↥E₀.labels) (B : FixedGaussianMaterial site) (home : B.source = owner i.val)
    (ρ : ℝ) (rp : 0 < ρ) (N m : ℕ) (shape : ℝ≥0) (fee : X → X → ℝ) :
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let A := B.masked mask ((E₀.amplitude_data R).2.2.1 i).1
    RegisteredForwardPrice A ρ N m shape fee →
    ∃ T : FixedGaussianMaterial site, T.source = B.source ∧ T.center = B.center ∧
      T.width = B.width ∧ T.frequency = B.frequency ∧
      T.chart.symm '' T.body ⊆ tsupport (E₀.amplitude R i) ∧
      (∀ x ∈ T.body, ∀ j, |(x-B.center) j| ≤ (B.width:ℝ)*(3/ρ)) ∧
      T.onManifold T.nativeReal = A.onManifold A.nativeReal ∧
      T.onManifold T.nativeImag = A.onManifold A.nativeImag ∧
      (∀ x ∈ T.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          (T.spatialSite.sourceProjection site.reference site.σ u v) (fee u v)) ∧
      ∃ data : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal)
          (T.onManifold T.nativeImag) (T.extension.phase ∘ (T.chart.symm : X → M))
          ((T.width:ℝ)^2) N, data.frequency = B.frequency ∧ data.profile = shape := by
  intro mask A bought
  obtain ⟨T,src,ctr,wd,fq,inc,rad,re,im,projection,data⟩ :=
    registered_trimmed_material A ρ rp N m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ shape fee
      bought.1 bought.2.1 bought.2.2.1 bought.2.2.2.1 bought.2.2.2.2
  refine ⟨T,src,ctr,wd,fq,?_,rad,re,im,projection,data⟩
  let e := site.chart (owner i.val)
  have support : tsupport (E₀.amplitude R i) ⊆ e.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have eEq : T.chart = e := congrArg site.chart (src.trans home)
  rw [eEq]
  rintro _ ⟨x,hx,rfl⟩
  have live : x ∈ tsupport mask :=
    ((B.masked_body_subset mask ((E₀.amplitude_data R).2.2.1 i).1) (inc hx)).2
  rw [show tsupport mask = e '' tsupport (E₀.amplitude R i) from
    materialChartPart_tsupport e _ support] at live
  obtain ⟨y,hy,rfl⟩ := live
  rwa [e.left_inv (support hy)]

section RadialGaussianSource
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

theorem registered_masked_positions {site : Site} (B : FixedGaussianMaterial site)
    (a : M → ℝ) (sm : ContDiff ℝ ∞ (materialChartPart B.chart a)) :
    let T := B.masked (materialChartPart B.chart a) sm
    (fun x => a x • B.onManifold B.nativeReal x) = T.onManifold T.nativeReal ∧
    (fun x => a x • B.onManifold B.nativeImag x) = T.onManifold T.nativeImag := by
  intro T
  have atChart (x : M) (hx : x ∈ B.chart.source) : materialChartPart B.chart a (B.chart x) = a x := by
    exact materialChartPart_on_source B.chart a hx
  constructor
  · funext x
    change a x • B.chart.source.indicator (B.nativeReal ∘ (B.chart : M → X)) x =
      B.chart.source.indicator (T.nativeReal ∘ (B.chart : M → X)) x
    by_cases hx : x ∈ B.chart.source
    · simp only [Set.indicator_of_mem hx,Function.comp_apply, T,
        (B.masked_positions (materialChartPart B.chart a) sm (B.chart x)).1,atChart x hx]
    · simp only [Set.indicator_of_notMem hx,smul_zero]
  · funext x
    change a x • B.chart.source.indicator (B.nativeImag ∘ (B.chart : M → X)) x =
      B.chart.source.indicator (T.nativeImag ∘ (B.chart : M → X)) x
    by_cases hx : x ∈ B.chart.source
    · simp only [Set.indicator_of_mem hx,Function.comp_apply, T,
        (B.masked_positions (materialChartPart B.chart a) sm (B.chart x)).2,atChart x hx]
    · simp only [Set.indicator_of_notMem hx,smul_zero]

section RegisteredSinePlacement

set_option maxHeartbeats 2600000 in
/-- Demodulate in the normalized offset variable, keeping the prescribed
positive carrier, the original chart and the same cutoff. -/
theorem registered_inverse_material {site : Site} (B : FixedGaussianMaterial site)
    (U V : X → Y) (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V) :
    let d := (B.width:ℝ)
    let x := fun y : X => B.center + d • y
    let t := fun y : X => B.frequency y / d
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧
      (∀ y : X,
        GaussianPrimary.envelope y • T.realShape y =
          ((d^2)⁻¹ * B.cutoff y) • (Real.cos (t y) • U (x y) + Real.sin (t y) • V (x y)) ∧
        GaussianPrimary.envelope y • T.imagShape y =
          ((d^2)⁻¹ * B.cutoff y) • (Real.cos (t y) • V (x y) - Real.sin (t y) • U (x y))) ∧
      T.nativeReal = (fun w => B.cutoff (GaussianPrimary.offset B.center d w) • U w) ∧
      T.nativeImag = (fun w => B.cutoff (GaussianPrimary.offset B.center d w) • V w) := by
  intro d x t
  let f := fun y : X => Real.cos (t y) • U (x y) + Real.sin (t y) • V (x y)
  let g := fun y : X => Real.cos (t y) • V (x y) - Real.sin (t y) • U (x y)
  let a := fun y : X => (GaussianPrimary.envelope y)⁻¹ * (d^2)⁻¹
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  have st : ContDiff ℝ ∞ t := B.frequency.contDiff.div_const d
  have sf : ContDiff ℝ ∞ f := (st.cos.smul (su.comp sx)).add (st.sin.smul (sv.comp sx))
  have sg : ContDiff ℝ ∞ g := (st.cos.smul (sv.comp sx)).sub (st.sin.smul (su.comp sx))
  have nz (y : X) : GaussianPrimary.envelope y ≠ 0 := (Real.exp_pos _).ne'
  have sa : ContDiff ℝ ∞ a := contDiffOn_univ.mp
    ((GaussianPrimary.envelope_smooth.contDiffOn.inv (fun y _ => nz y)).mul contDiffOn_const)
  let T : FixedGaussianMaterial site := {B with
    cosine := fun y => a y • f y
    sine := fun y => a y • g y
    cosine_regular := sa.smul sf
    sine_regular := sa.smul sg}
  have scale (y : X) (v : Y) :
      GaussianPrimary.envelope y • (B.cutoff y • (a y • v)) =
        ((d^2)⁻¹ * B.cutoff y) • v := by
    simp only [a,smul_smul]
    congr 1
    field_simp [nz y,show d ≠ 0 from B.width.property.ne'] <;> ring
  have re (y : X) : GaussianPrimary.envelope y • T.realShape y =
      ((d^2)⁻¹ * B.cutoff y) • f y := scale y _
  have im (y : X) : GaussianPrimary.envelope y • T.imagShape y =
      ((d^2)⁻¹ * B.cutoff y) • g y := scale y _
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,fun y => ⟨re y,im y⟩,?_⟩
  have both (w : X) :
      let y := GaussianPrimary.offset B.center d w
      T.nativeReal w = B.cutoff y • U w ∧ T.nativeImag w = B.cutoff y • V w := by
    intro y
    have dn : d ≠ 0 := B.width.property.ne'
    have back : x y = w := by
      dsimp only [x,y,GaussianPrimary.offset]
      rw [smul_smul,mul_inv_cancel₀ dn,one_smul]
      abel
    have angle : GaussianPrimary.phase B.frequency B.center w / d^2 = t y := by
      dsimp only [t,y,GaussianPrimary.phase,GaussianPrimary.offset]
      rw [map_smul,smul_eq_mul]
      field_simp [dn] <;> ring
    have cancel (v : Y) : d^2 • (((d^2)⁻¹ * B.cutoff y) • v) = B.cutoff y • v := by
      rw [smul_smul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 dn),one_mul]
    have ra : GaussianPrimary.positionAmplitude T.realShape B.center d w = B.cutoff y • f y := by
      change d^2 • (GaussianPrimary.envelope y • T.realShape y) = _
      rw [re,cancel]
    have ia : GaussianPrimary.positionAmplitude T.imagShape B.center d w = B.cutoff y • g y := by
      change d^2 • (GaussianPrimary.envelope y • T.imagShape y) = _
      rw [im,cancel]
    have rot := GaussianPrimary.position_rotation B.frequency T.realShape T.imagShape B.center d w
    constructor
    · apply rot.1.trans
      rw [ra,ia,angle]
      change _ = B.cutoff y • U w
      simp only [f,g,back]
      calc
        _ = (Real.sin (t y)^2 + Real.cos (t y)^2) • (B.cutoff y • U w) := by module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
    · apply rot.2.trans
      rw [ra,ia,angle]
      simp only [f,g,back]
      calc
        _ = (Real.sin (t y)^2 + Real.cos (t y)^2) • (B.cutoff y • V w) := by module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
  exact ⟨funext fun w => (both w).1,funext fun w => (both w).2⟩

end RegisteredSinePlacement

set_option maxHeartbeats 2200000 in
theorem registered_moving_cut (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1) (ρ : ℝ) (d : Pos) (z : X)
    («D» E : X →L[ℝ] Y) :
    let c := fun r => registeredGroundCarrier m χ r d z false
    let s := fun r => registeredGroundCarrier m χ r d z true
    let V := fun r => registeredMovingPosition (c r) (-s r) z (m.realCoeff 0) (m.imagCoeff 0) «D»
    let W := fun r => registeredMovingPosition (c r) (s r) z (m.imagCoeff 0) (m.realCoeff 0) E
    V ρ = (fun x => χ (ρ • GaussianPrimary.offset z d x) • V 0 x) ∧
      W ρ = (fun x => χ (ρ • GaussianPrimary.offset z d x) • W 0 x) := by
  intro c s V W
  have zero : χ 0 = 1 := unit _ (by simp)
  constructor <;> funext x <;>
    simp only [V,W,c,s,registeredMovingPosition,registeredGroundCarrier,Pi.neg_apply,
      zero_smul,zero,mul_one] <;> module

set_option maxHeartbeats 9500000 in
/-- The same angular rule, weights, physical strength and original mark
produce both moving fields in one positive-frequency placement. -/
theorem ReachedGaussianPartition.registered_moving_source_cell
    (order p : ℕ) (C : ℝ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (jac : ℝ) (jp : 0 ≤ jac)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let ρ := h₀^par.β
    let A := R i.val
    let field := A.packet.original a
    let χ := A.ground.cut
    let N := fun (θ : A.packet.commonBody) (k : Fin 2) (y : X) =>
      field.angular.realGround k (y,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
    let mark := fun θ => (G.menu a).mark θ ((d:ℝ),z)
    let c := fun θ r => registeredGroundCarrier (mark θ) χ r d z false
    let s := fun θ r => registeredGroundCarrier (mark θ) χ r d z true
    let V := fun θ r => registeredMovingPosition (c θ r) (-s θ r) z
      ((mark θ).realCoeff 0) ((mark θ).imagCoeff 0) (fderiv ℝ (N θ 1) z)
    let W := fun θ r => registeredMovingPosition (c θ r) (s θ r) z
      ((mark θ).imagCoeff 0) ((mark θ).realCoeff 0) (fderiv ℝ (N θ 0) z)
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let strength := (A.packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d z)
    ∃ (B : Fin atoms.count → FixedGaussianMaterial site)
      (P : GlobalSamplingPrimary A.packet.commonBody n M),
      (∀ j k, atoms.point j = atoms.point k → B j = B k) ∧
      ∀ j, let θ := atoms.point j
        let T := (B j).masked mask sm
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        (B j).source = owner i.val ∧ (B j).center = z ∧ (B j).width = d ∧
        (B j).frequency = (mark θ).frequency ∧ (B j).cutoff = (fun y => χ (ρ • y)) ∧
        (B j).nativeReal = V θ ρ ∧ (B j).nativeImag = W θ ρ ∧
        (∀ y : X, let t := (mark θ).frequency y / (d:ℝ)
                  let w := z + (d:ℝ) • y
                  GaussianPrimary.envelope y • (B j).realShape y =
                    (((d:ℝ)^2)⁻¹ * χ (ρ • y)) •
                      (Real.cos t • V θ 0 w + Real.sin t • W θ 0 w) ∧
                  GaussianPrimary.envelope y • (B j).imagShape y =
                    (((d:ℝ)^2)⁻¹ * χ (ρ • y)) •
                      (Real.cos t • W θ 0 w - Real.sin t • V θ 0 w)) ∧
        (atoms.positions P).realPosition j = amp • T.onManifold T.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • T.onManifold T.nativeImag ∧
        ∀ w ∈ (B j).chart.target, ∀ u v : X, (atoms.positions P).chartMean (B j).chart j w u v =
          (atoms.weight j * (jac * strength)) * chargedMaskedGram (B j) mask
            (primaryOffset (B j).center (B j).width w) u v := by
  intro G d ρ A field χ N mark c s V W mask sm strength
  let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let plan := Q.plan a
  have good : (d:ℝ) ∈ Ioc 0 plan.cap :=
    ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
  have rad : Q.radius a d = ρ := ((physical_band_radius par band).2.2 h₀ hp).1
  let receipt := fun (θ : A.packet.commonBody) (B : FixedGaussianMaterial site) =>
    B.source = owner i.val ∧ B.center = z ∧ B.width = d ∧
    B.frequency = (mark θ).frequency ∧ B.cutoff = (fun y => χ (ρ • y)) ∧
    B.nativeReal = V θ ρ ∧ B.nativeImag = W θ ρ ∧
    (∀ y : X, let t := (mark θ).frequency y / (d:ℝ)
              let w := z + (d:ℝ) • y
              GaussianPrimary.envelope y • B.realShape y =
                (((d:ℝ)^2)⁻¹ * χ (ρ • y)) • (Real.cos t • V θ 0 w + Real.sin t • W θ 0 w) ∧
              GaussianPrimary.envelope y • B.imagShape y =
                (((d:ℝ)^2)⁻¹ * χ (ρ • y)) • (Real.cos t • W θ 0 w - Real.sin t • V θ 0 w))
  have buy : ∀ θ ∈ range atoms.point, ∃ B : FixedGaussianMaterial site, receipt θ B := by
    intro θ _
    let B := plan.selected (d:ℝ) good z active θ
    have cb : B.cutoff = (fun y => χ (ρ • y)) := by
      change (fun y => (G.menu a).cutoff (Q.radius a d • y)) = _
      rw [rad]
      <;> rfl
    obtain ⟨sc,ss,_⟩ := registered_ground_carrier (mark θ) χ A.ground.smoothCut A.ground.unitCut 0 d z
    have sv : ContDiff ℝ ∞ (V θ 0) :=
      (registered_moving_velocity (c θ 0) (-s θ 0) z ((mark θ).realCoeff 0)
        ((mark θ).imagCoeff 0) (fderiv ℝ (N θ 1) z) sc ss.neg).1
    have sw : ContDiff ℝ ∞ (W θ 0) :=
      (registered_moving_velocity (c θ 0) (s θ 0) z ((mark θ).imagCoeff 0)
        ((mark θ).realCoeff 0) (fderiv ℝ (N θ 0) z) sc ss).1
    obtain ⟨T,home,center,width,freq,cut,profile,re,im⟩ :=
      registered_inverse_material B (V θ 0) (W θ 0) sv sw
    have paired := registered_moving_cut (mark θ) χ A.ground.unitCut ρ d z
      (fderiv ℝ (N θ 1) z) (fderiv ℝ (N θ 0) z)
    rw [cb] at re im
    refine ⟨T,home,center,width,freq,cut.trans cb,re.trans paired.1.symm,im.trans paired.2.symm,?_⟩
    intro y
    have atY := profile y
    rw [cb] at atY
    exact atY
  have sp : 0 ≤ strength := mul_nonneg (A.packet.density a).property (le_max_left _ _)
  obtain ⟨B,P,paid,same,read⟩ := registered_primary_marked_cell atoms mask sm jac strength jp sp receipt buy
  refine ⟨B,P,same,?_⟩
  intro j
  obtain ⟨home,center,width,freq,cut,re,im,profile⟩ := paid j
  exact ⟨home,center,width,freq,cut,re,im,profile,read j⟩

#print axioms ReachedGaussianPartition.registered_moving_source_cell

/-- Envelope jets are priced *after* demodulating. In these coordinates
the moving coefficient has a reflected component at twice the carrier. -/
private theorem registered_reflected_trig (t q : ℝ) (A B C «D» : Y) :
    let a := Real.cos (t+q) • A - Real.sin (t+q) • (B + (1/2:ℝ) • «D»)
    let b := Real.cos (t+q) • B + Real.sin (t+q) • (A + (1/2:ℝ) • C)
    let r := Real.cos q - Real.cos (2*t+q)
    let s := Real.sin (2*t+q) + Real.sin q
    Real.cos t • a + Real.sin t • b =
      Real.cos q • A - Real.sin q • B + (1/4:ℝ) • (r • C - s • «D») ∧
    Real.cos t • b - Real.sin t • a =
      Real.sin q • A + Real.cos q • B + (1/4:ℝ) • (s • C + r • «D») := by
  intro a b r s
  have ci : Real.cos t * Real.cos (t+q) + Real.sin t * Real.sin (t+q) = Real.cos q := by
    rw [mul_comm (Real.cos t),mul_comm (Real.sin t),← Real.cos_sub,add_sub_cancel_left]
  have si : Real.cos t * Real.sin (t+q) - Real.sin t * Real.cos (t+q) = Real.sin q := by
    rw [mul_comm (Real.cos t),mul_comm (Real.sin t),← Real.sin_sub,add_sub_cancel_left]
  have ri : r = 2*Real.sin t*Real.sin (t+q) := by
    dsimp only [r]
    rw [show 2*t+q = t+(t+q) by ring,Real.cos_add,← ci]
    ring
  have sj : s = 2*Real.cos t*Real.sin (t+q) := by
    dsimp only [s]
    rw [show 2*t+q = t+(t+q) by ring,Real.sin_add,← si]
    ring
  constructor <;> rw [ri,sj,←ci,←si] <;> dsimp only [a,b] <;> module

set_option maxHeartbeats 2300000 in
theorem registered_reflected_profile (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1) (ρ : ℝ) (d : Pos) (z : X)
    (DA DB : X →L[ℝ] Y) (y : X) :
    let A := m.realCoeff 0
    let B := m.imagCoeff 0
    let c := registeredGroundCarrier m χ 0 d z false
    let s := registeredGroundCarrier m χ 0 d z true
    let V := registeredMovingPosition c (-s) z A B DB
    let W := registeredMovingPosition c s z B A DA
    let t := m.frequency y / (d:ℝ)
    let q := m.chirp y y/2
    let r := Real.cos q - Real.cos (2*t+q)
    let b := Real.sin (2*t+q) + Real.sin q
    let w := z + (d:ℝ) • y
    let H := χ (ρ • y) * Real.exp (-(m.damping y y)/2)
    (((d:ℝ)^2)⁻¹ * χ (ρ • y)) • (Real.cos t • V w + Real.sin t • W w) =
      H • (Real.cos q • A - Real.sin q • B +
        ((d:ℝ)/4) • (r • DA y - b • DB y)) ∧
    (((d:ℝ)^2)⁻¹ * χ (ρ • y)) • (Real.cos t • W w - Real.sin t • V w) =
      H • (Real.sin q • A + Real.cos q • B +
        ((d:ℝ)/4) • (b • DA y + r • DB y)) := by
  intro A B c s V W t q r b w H
  have back : w-z = (d:ℝ) • y := add_sub_cancel_left _ _
  have off : GaussianPrimary.offset z d w = y :=
    GaussianPrimary.offset_centered d.property.ne' z y
  have phase : m.frequency (w-z)/(d:ℝ)^2 = t := by
    dsimp only [t]
    rw [back,map_smul,smul_eq_mul]
    field_simp [d.property.ne'] <;> ring
  let e := (d:ℝ)^2 * Real.exp (-(m.damping y y)/2)
  have cz : c w = e * Real.cos (t+q) := by
    simp only [c,registeredGroundCarrier,off,zero_smul,unit 0 (by simp),mul_one,phase,
      Bool.false_eq_true,if_false,q,e]
  have sz : s w = e * Real.sin (t+q) := by
    simp only [s,registeredGroundCarrier,off,zero_smul,unit 0 (by simp),mul_one,phase,if_true,q,e]
  have factor : ((d:ℝ)^2)⁻¹ * χ (ρ • y) * e = H := by
    dsimp only [e,H]
    field_simp [d.property.ne'] <;> ring
  let a₀ := Real.cos (t+q) • A - Real.sin (t+q) • (B + (1/2:ℝ) • DB ((d:ℝ) • y))
  let b₀ := Real.cos (t+q) • B + Real.sin (t+q) • (A + (1/2:ℝ) • DA ((d:ℝ) • y))
  have vr : V w = e • a₀ := by
    simp only [V,registeredMovingPosition,a₀,Pi.neg_apply,cz,sz,back]
    module
  have wi : W w = e • b₀ := by
    simp only [W,registeredMovingPosition,b₀,cz,sz,back]
    module
  have pair := registered_reflected_trig t q A B (DA ((d:ℝ) • y)) (DB ((d:ℝ) • y))
  constructor
  · rw [vr,wi,show Real.cos t • (e • a₀) + Real.sin t • (e • b₀) =
        e • (Real.cos t • a₀ + Real.sin t • b₀) by module,smul_smul,factor,pair.1]
    simp only [r,b,map_smul]
    module
  · rw [vr,wi,show Real.cos t • (e • b₀) - Real.sin t • (e • a₀) =
        e • (Real.cos t • b₀ - Real.sin t • a₀) by module,smul_smul,factor,pair.2]
    simp only [r,b,map_smul]
    module

/-- The linear part of the extra angle is measured in the normalized
profile variable, so its derivative has an inverse width. -/
theorem registered_reflected_frequency (ξ : StrongDual ℝ X) (d : Pos) (y u : X) :
    fderiv ℝ (fun w => 2*(ξ w / (d:ℝ))) y u = 2 * ξ u / (d:ℝ) := by
  simp only [div_eq_inv_mul]
  rw [((ξ.hasFDerivAt.const_mul (d:ℝ)⁻¹).const_mul 2).fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms registered_reflected_profile
#print axioms registered_reflected_frequency

/-- Exact second derivative along the ray y = x • u of the scalar
coefficient of DA y in the reflected term. Put k = ξ u and
q = chirp u u / 2. No positivity assumption on k or on the node. -/
theorem registered_reflected_coefficient (d : Pos) (k q : ℝ) :
    let r := fun x : ℝ => ((d:ℝ)/4) *
      (Real.cos (q*x*x) - Real.cos ((2*k/(d:ℝ))*x+q*x*x))
    r 0 = 0 ∧ deriv r 0 = 0 ∧ deriv (deriv r) 0 = k^2/(d:ℝ) := by
  intro r
  let l := 2*k/(d:ℝ)
  let b := fun x : ℝ => q*x*x
  let t := fun x : ℝ => l*x+b x
  have db (x : ℝ) : HasDerivAt b (2*q*x) x := by
    have h := ((hasDerivAt_id' x).const_mul q).mul (hasDerivAt_id' x)
    convert h using 1
    ring
  have dt (x : ℝ) : HasDerivAt t (l+2*q*x) x := by
    simpa [t] using ((hasDerivAt_id' x).const_mul l).add (db x)
  have read : deriv r = fun x => ((d:ℝ)/4) *
      (-Real.sin (b x)*(2*q*x) - -Real.sin (t x)*(l+2*q*x)) := by
    funext x
    exact ((((Real.hasDerivAt_cos (b x)).comp x (db x)).sub
      ((Real.hasDerivAt_cos (t x)).comp x (dt x))).const_mul ((d:ℝ)/4)).deriv
  refine ⟨by simp [r],by rw [read]; simp [b,t],?_⟩
  have dx := (hasDerivAt_id' (0:ℝ)).const_mul (2*q)
  have h₁ := ((Real.hasDerivAt_sin (b 0)).comp 0 (db 0)).neg.mul dx
  have h₂ := ((Real.hasDerivAt_sin (t 0)).comp 0 (dt 0)).neg.mul (dx.const_add l)
  rw [read]
  apply ((h₁.sub h₂).const_mul ((d:ℝ)/4)).deriv.trans
  simp [b,t,l]
  <;> field_simp [d.property.ne'] <;> ring

#print axioms registered_reflected_coefficient

set_option maxHeartbeats 8000000 in
/-- Read an actual node of the charged primary. No new angular draw is made. -/
theorem ReachedGaussianPartition.registered_source_cell
    (order p N : ℕ) (C : ℝ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (admitted : E₀.admitsBand R order par x h₀ i a)
    (w : Pos) (within : Real.sqrt (h₀^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w)
    (c : X) (hc : c ∈ (E₀.equation R i).domain) (jac : ℝ) (jp : 0 ≤ jac)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let t := atoms.weight j*(((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ B : FixedGaussianMaterial site,
    let T := B.masked mask ((E₀.amplitude_data R).2.2.1 i).1
    T.source = owner i.val ∧ T.center = c ∧ T.width = d ∧
    T.frequency = ((G.menu a).mark (atoms.point j) ((d:ℝ),c)).frequency ∧
    T.chart.symm '' T.body ⊆ tsupport (E₀.amplitude R i) ∧
    (∀ y ∈ T.body, ∀ k, |(y-c) k| ≤ (d:ℝ)*(3/h₀^par.β)) ∧
    U.realPosition j = (Real.sqrt jac*Real.sqrt t) • T.onManifold T.nativeReal ∧
    U.imagPosition j = (Real.sqrt jac*Real.sqrt t) • T.onManifold T.nativeImag ∧
    ∃ raw : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
        (T.extension.phase ∘ (T.chart.symm : X → M)) (((T.width:ℝ))^2) N,
      (raw.profile:ℝ) = tariff ∧ ‖raw.frequency‖ ≤ value := by
  intro G d U t mask tariff
  let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let plan := Q.plan a
  let θ := atoms.point j
  have good : (d:ℝ) ∈ Ioc 0 plan.cap :=
    ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have active : c ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hc)
  let B := plan.selected (d:ℝ) good c active θ
  let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  let T := B.masked mask sm
  let e := site.chart (owner i.val)
  have rad : Q.radius a d = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  have inside : T.body ⊆ E₀.chargedGridBody R order par (x:=x) hp i a c := by
    have support : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    intro z hz
    obtain ⟨hz₀,live⟩ := B.masked_body_subset mask sm hz
    constructor
    · change z ∈ primaryCutoffBody (fun y => (G.menu a).cutoff (Q.radius a d • y)) c d at hz₀
      rw [rad] at hz₀
      exact hz₀
    · rw [show tsupport mask = e '' tsupport (E₀.amplitude R i) from
          materialChartPart_tsupport e _ support] at live
      obtain ⟨y,hy,rfl⟩ := live
      change e.symm (e y) ∈ tsupport (E₀.amplitude R i)
      rwa [e.left_inv (support hy)]
  have bodies := E₀.charged_grid_position_body R order p C par band hp i a admitted c hc jac atoms j
  have placed := plan.family_at (d:ℝ) good c active
  have pair := registered_masked_positions B (E₀.amplitude R i) sm
  let strength := ((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)
  refine ⟨B,rfl,rfl,rfl,rfl,(Set.image_mono inside).trans bodies.2.2.2.2.1,?_,?_,?_,?_⟩
  · intro y hy k
    refine bodies.2.2.2.2.2 (3:ℝ≥0) ?_ y (inside hy) k
    intro v hv l
    have q : v ∈ Metric.closedBall (0:X) 2 := (R i.val).ground.cutSupport hv
    exact (PiLp.norm_apply_le v l).trans ((show ‖v‖ ≤ 2 by
      simpa only [Metric.mem_closedBall,dist_zero_right] using q).trans (by norm_num))
  · change Real.sqrt (atoms.weight j) •
      (Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)) •
        (fun z => E₀.amplitude R i z • (plan.family (d:ℝ) c).realPosition θ z)) = _
    rw [placed,mul_assoc jac]
    exact (registered_primary_reweight (a:=strength) (atoms.positive j) jp _).trans
      (congrArg (fun f => (Real.sqrt jac*Real.sqrt t) • f) pair.1)
  · change Real.sqrt (atoms.weight j) •
      (Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)) •
        (fun z => E₀.amplitude R i z • (plan.family (d:ℝ) c).imagPosition θ z)) = _
    rw [placed,mul_assoc jac]
    exact (registered_primary_reweight (a:=strength) (atoms.positive j) jp _).trans
      (congrArg (fun f => (Real.sqrt jac*Real.sqrt t) • f) pair.2)
  · let Z := GaussianPrimary.offset T.center T.width '' T.body
    have scale : h₀^par.β ∈ Icc (0:ℝ) 1 :=
      ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le small par.beta_pos.le⟩
    have raw := E₀.charged_position_profile_price R order (N+1) i a cut rate value positive early
      d w admitted.1 within bumps site.smallScale (h₀^par.β) scale c hc θ Z
    have jets (im : Bool) : ForcingJet (N+1) (⟨1,one_pos⟩:Pos) univ Z
        (fun y => GaussianPrimary.envelope y • (mask (c+(d:ℝ) • y) •
          ((G.menu a).cutoff (Q.radius a d • y) • (G.menu a).amplitude θ ((d:ℝ),c) im y))) tariff := by
      rw [rad]
      exact raw.2 im
    let data : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
        (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) N :=
      ⟨T.center,T.frequency,T.width,rfl,T.realShape,T.imagShape,T.extension.buffer,univ,
        T.extension.openBuffer,isOpen_univ,T.extension.bodyIn,T.extension.domainIn,
        (fun _ _ => mem_univ _),T.extension.agrees,
        (fun y hy => (T.real_spec.2.2 y (T.extension.domainIn hy)).eq_of_nhds),
        (fun y hy => (T.imag_spec.2.2 y (T.extension.domainIn hy)).eq_of_nhds),
        ⟨tariff,(jets false).budget.2.1⟩,
        by rw [show T.realShape = _ from (B.masked_shapes mask sm).1]; exact jets false,
        by rw [show T.imagShape = _ from (B.masked_shapes mask sm).2]; exact jets true⟩
    exact ⟨data,rfl,raw.1⟩

#print axioms ReachedGaussianPartition.registered_source_cell

section PaidSlowSource
open Installation.FirstJetClass

def registeredSlowColumn {site : Site} (i : L) (z : X) (b : StrongDual ℝ X) : Y :=
  let G := site.reference ∘ ((site.chart i).symm : X → M)
  let T := (site.scale:ℝ)⁻¹ • fderiv ℝ G z
  site.slope • dualTangentLift T b

theorem registered_slow_column {site : Site} (i : L) (z : X) (b : StrongDual ℝ X)
    {weight α : ℝ} (ha : 0 < α) :
    let J := fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M)) z
    (site.scale:ℝ)⁻¹ • J ∈ firstJets weight α →
    let C := registeredSlowColumn (site:=site) i z b
    ‖C‖ ≤ |site.slope| * (‖b‖/α) ∧ ∀ u : X, inner ℝ (J u) C = site.σ * b u := by
  intro J floor C
  let T := (site.scale:ℝ)⁻¹ • J
  change T ∈ firstJets weight α at floor
  change ‖site.slope • dualTangentLift T b‖ ≤ _ ∧ _
  constructor
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_dualTangentLift_le floor ha b) (abs_nonneg _)
  intro u
  have recover : J u = (site.scale:ℝ) • T u := by
    simp only [T,ContinuousLinearMap.smul_apply,smul_smul,mul_inv_cancel₀ site.scale.property.ne',one_smul]
  change inner ℝ (J u) (site.slope • dualTangentLift T b) = ((site.scale:ℝ)*site.slope)*b u
  rw [recover,real_inner_smul_left,real_inner_smul_right,real_inner_comm,
    dualTangentLift_pair floor ha]
  ring

/-- The norm product needed in the linear part of the slow profile
comes from the material Hessian, without a lower frequency assumption. -/
theorem registered_slow_product (ξ b : StrongDual ℝ X) (H : X →L[ℝ] X →L[ℝ] Y)
    (B : Y) (s : ℝ)
    (pair : ∀ u v : X, s * inner ℝ (H u v) B = (1/2:ℝ)*(ξ u*b v+ξ v*b u)) :
    ‖ξ‖*‖b‖ ≤ 3 * (|s| * ‖H‖*‖B‖) := by
  let K := |s| * ‖H‖*‖B‖
  have kn : 0 ≤ K := by unfold K; positivity
  have read (u v : X) : |(1/2:ℝ)*(ξ u*b v+ξ v*b u)| ≤ K * ‖u‖ * ‖v‖ := by
    rw [←pair,abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans
    have cap := ((H u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap (norm_nonneg B))
      (abs_nonneg s)).trans_eq (by unfold K; ring)
  by_cases zero : ξ = 0
  · rw [zero,norm_zero,zero_mul]
    exact mul_nonneg (by norm_num) kn
  let w := (InnerProductSpace.toDual ℝ X).symm ξ
  have nw : ‖w‖ = ‖ξ‖ := LinearIsometryEquiv.norm_map _ _
  have ww : ξ w = ‖ξ‖^2 := by
    calc
      _ = inner ℝ w w := (InnerProductSpace.toDual_symm_apply).symm
      _ = _ := by rw [real_inner_self_eq_norm_sq,nw]
  have pos := norm_pos_iff.mpr zero
  have bw : |b w| ≤ K := by
    have test := read w w
    rw [show (1/2:ℝ)*(ξ w*b w+ξ w*b w) = ξ w*b w by ring,ww,nw,
      abs_mul,abs_of_nonneg (sq_nonneg _)] at test
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos pos)).mp (test.trans_eq (by ring))
  rw [mul_comm ‖ξ‖,← le_div_iff₀ pos]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) pos.le)
  intro u
  rw [Real.norm_eq_abs,div_mul_eq_mul_div,le_div_iff₀ pos]
  apply (mul_le_mul_iff_left₀ pos).mp
  have hu := read w u
  rw [nw,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hu
  have extra : |ξ u * b w| ≤ ‖ξ‖ * ‖u‖ * K := by
    rw [abs_mul]
    exact mul_le_mul (ξ.le_opNorm u) bw (abs_nonneg _) (by positivity)
  have triangle := abs_add_le (ξ w*b u+ξ u*b w) (-(ξ u*b w))
  rw [←sub_eq_add_neg,add_sub_cancel_right,abs_neg,abs_mul,ww,abs_of_nonneg (sq_nonneg _)] at triangle
  change |b u| * ‖ξ‖ * ‖ξ‖ ≤ 3*K * ‖u‖ * ‖ξ‖
  linarith only [hu,extra,triangle]

def registeredSlowAddition (χ : X → ℝ) (ξ : StrongDual ℝ X) (d : Pos)
    (C «D» : Y) (y : X) : Y :=
  ((GaussianPrimary.envelope y)⁻¹ * χ ((4:ℝ) • y)) •
    ((d:ℝ)^2 • C + ((d:ℝ)*ξ y) • «D»)

theorem registered_slow_addition_smooth (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ)
    (ξ : StrongDual ℝ X) (d : Pos) (C «D» : Y) :
    ContDiff ℝ ∞ (registeredSlowAddition χ ξ d C «D») := by
  have si : ContDiff ℝ ∞ (fun y : X => (GaussianPrimary.envelope y)⁻¹) :=
    contDiffOn_univ.mp (GaussianPrimary.envelope_smooth.contDiffOn.inv
      (fun _ _ => (Real.exp_pos _).ne'))
  exact (si.mul (reg.comp (contDiff_id.const_smul (4:ℝ)))).smul
    (contDiff_const.add ((contDiff_const.mul ξ.contDiff).smul contDiff_const))

def registeredSlowMaterial {site : Site} (B : FixedGaussianMaterial site)
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (C «D» : Y) : FixedGaussianMaterial site :=
  {B with
    cosine := B.cosine + registeredSlowAddition χ B.frequency B.width C «D»
    sine := B.sine + registeredSlowAddition χ B.frequency B.width «D» (-C)
    cosine_regular := B.cosine_regular.add (registered_slow_addition_smooth χ reg _ _ _ _)
    sine_regular := B.sine_regular.add (registered_slow_addition_smooth χ reg _ _ _ _)}

theorem registered_slow_split (χ cut mask : X → ℝ) (ξ : StrongDual ℝ X) (d : Pos)
    (C «D» : Y) (f : X → Y) (y : X) :
    GaussianPrimary.envelope y • (mask y •
      (cut y • (f y + registeredSlowAddition χ ξ d C «D» y))) =
    GaussianPrimary.envelope y • (mask y • (cut y • f y)) +
      mask y • ((cut y * χ ((4:ℝ) • y)) • ((d:ℝ)^2 • C + ((d:ℝ)*ξ y) • «D»)) := by
  have nz : GaussianPrimary.envelope y ≠ 0 := (Real.exp_pos _).ne'
  rw [smul_add,smul_add,smul_add]
  congr 1
  simp only [registeredSlowAddition,smul_smul]
  congr 1
  field_simp [nz] <;> ring

set_option maxHeartbeats 2100000 in
/-- The new normalized shape is inserted before phase rotation.
The carrier and the compact support stay in the original placement. -/
theorem registered_slow_material_positions {site : Site} (B : FixedGaussianMaterial site)
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (ρ : ℝ)
    (cut : B.cutoff = (fun y => χ (ρ • y))) (C «D» : Y) :
    let T := registeredSlowMaterial B χ reg C «D»
    let δ := (B.width:ℝ)^2
    let P := registeredSlowPulse B.frequency B.center δ false
    let Q := registeredSlowPulse B.frequency B.center δ true
    let h := registeredSlowMask χ ρ B.center B.width
    T.nativeReal = (fun x => B.nativeReal x + h x • (P x • C + Q x • (-«D»))) ∧
    T.nativeImag = (fun x => B.nativeImag x + h x • (P x • «D» + Q x • C)) := by
  intro T δ P Q h
  have pair (x : X) :
      T.nativeReal x = B.nativeReal x + h x • (P x • C + Q x • (-«D»)) ∧
      T.nativeImag x = B.nativeImag x + h x • (P x • «D» + Q x • C) := by
    let y := GaussianPrimary.offset B.center B.width x
    let t := GaussianPrimary.phase B.frequency B.center x / δ
    let V := h x • (P x • C + Q x • (-«D»))
    let W := h x • (P x • «D» + Q x • C)
    have dn : δ ≠ 0 := pow_ne_zero 2 B.width.property.ne'
    have back : B.center + (B.width:ℝ) • y = x := by
      dsimp only [y,GaussianPrimary.offset]
      rw [smul_smul,mul_inv_cancel₀ B.width.property.ne',one_smul]
      abel
    have ang : B.frequency y / (B.width:ℝ) = t := by
      dsimp only [y,t,δ,GaussianPrimary.phase,GaussianPrimary.offset]
      rw [map_smul,smul_eq_mul]
      field_simp [B.width.property.ne'] <;> ring
    have lift := registered_slow_profile B.frequency B.center B.width C «D» χ ρ y
    dsimp only at lift
    rw [back,ang] at lift
    have re : GaussianPrimary.envelope y • T.realShape y =
        GaussianPrimary.envelope y • B.realShape y + δ⁻¹ • (Real.cos t • V + Real.sin t • W) := by
      rw [lift.1]
      have eq := registered_slow_split χ B.cutoff (fun _ => 1) B.frequency B.width C «D» B.cosine y
      rw [cut] at eq
      change GaussianPrimary.envelope y • (B.cutoff y •
        (B.cosine y + registeredSlowAddition χ B.frequency B.width C «D» y)) =
        GaussianPrimary.envelope y • (B.cutoff y • B.cosine y) + _
      rw [cut]
      simpa only [one_smul] using eq
    have im : GaussianPrimary.envelope y • T.imagShape y =
        GaussianPrimary.envelope y • B.imagShape y + δ⁻¹ • (Real.cos t • W - Real.sin t • V) := by
      rw [lift.2]
      have eq := registered_slow_split χ B.cutoff (fun _ => 1) B.frequency B.width «D» (-C) B.sine y
      rw [cut] at eq
      change GaussianPrimary.envelope y • (B.cutoff y •
        (B.sine y + registeredSlowAddition χ B.frequency B.width «D» (-C) y)) =
        GaussianPrimary.envelope y • (B.cutoff y • B.sine y) + _
      rw [cut]
      simpa only [one_smul] using eq
    let amp := fun (f : X → Y) => GaussianPrimary.positionAmplitude f B.center B.width x
    have ar : amp T.realShape = amp B.realShape + (Real.cos t • V + Real.sin t • W) := by
      change δ • (GaussianPrimary.envelope y • T.realShape y) = _
      rw [re,smul_add,smul_inv_smul₀ dn] <;> rfl
    have ai : amp T.imagShape = amp B.imagShape + (Real.cos t • W - Real.sin t • V) := by
      change δ • (GaussianPrimary.envelope y • T.imagShape y) = _
      rw [im,smul_add,smul_inv_smul₀ dn] <;> rfl
    have old := GaussianPrimary.position_rotation B.frequency B.realShape B.imagShape B.center B.width x
    have fresh := GaussianPrimary.position_rotation B.frequency T.realShape T.imagShape B.center B.width x
    constructor
    · apply fresh.1.trans
      change Real.cos t • amp T.realShape - Real.sin t • amp T.imagShape = B.nativeReal x + V
      rw [ar,ai,show B.nativeReal x = _ from old.1]
      change _ = (Real.cos t • amp B.realShape - Real.sin t • amp B.imagShape) + V
      calc
        _ = (Real.cos t • amp B.realShape - Real.sin t • amp B.imagShape) +
          (Real.sin t^2 + Real.cos t^2) • V := by module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
    · apply fresh.2.trans
      change Real.sin t • amp T.realShape + Real.cos t • amp T.imagShape = B.nativeImag x + W
      rw [ar,ai,show B.nativeImag x = _ from old.2]
      change _ = (Real.sin t • amp B.realShape + Real.cos t • amp B.imagShape) + W
      calc
        _ = (Real.sin t • amp B.realShape + Real.cos t • amp B.imagShape) +
          (Real.sin t^2 + Real.cos t^2) • W := by module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
  exact ⟨funext fun x => (pair x).1,funext fun x => (pair x).2⟩
def registeredSlowFee (N : ℕ) (U V : ℝ) (ξ : StrongDual ℝ X) (d : Pos) (C «D» : Y) :=
  (d:ℝ)^2*((2:ℝ)^N*U*‖C‖)+(d:ℝ)*((2:ℝ)^N*(‖ξ‖*V)*‖«D»‖)

theorem registered_slow_billed (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2) (N : ℕ) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ ρ : ℝ, |ρ| ≤ 1 → ∀ (ξ : StrongDual ℝ X) (d : Pos) (C «D» : Y)
        (mask : X → ℝ) (f : X → Y) (fee old : ℝ),
      ForcingJet N ⟨1,one_pos⟩ univ univ mask fee →
      ForcingJet N ⟨1,one_pos⟩ univ univ
        (fun y => GaussianPrimary.envelope y • (mask y • (χ (ρ • y) • f y))) old →
      ForcingJet N ⟨1,one_pos⟩ univ univ
        (fun y => GaussianPrimary.envelope y • (mask y • (χ (ρ • y) •
          (f y + registeredSlowAddition χ ξ d C «D» y))))
        (old+(2:ℝ)^N*fee*registeredSlowFee N U V ξ d C «D») := by
  obtain ⟨U,V,up,vp,buy⟩ := registered_slow_profile_price χ reg unit supp N
  refine ⟨U,V,up,vp,?_⟩
  intro ρ hr ξ d C «D» mask f fee old hm hf
  have extra := ForcingJet.product isOpen_univ Subset.rfl hm (buy ρ hr ξ d C «D»)
  apply ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hf extra)
  exact fun y _ => registered_slow_split χ (fun w => χ (ρ • w)) mask ξ d C «D» f y

set_option maxHeartbeats 5800000 in
theorem OriginalSpatialSiteRoom.registered_paid_slow_pair {q : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {L H₀ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (ρ : ℝ) (d : {s:ℝ // 0<s}) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M)) z ∈
      firstJets weight α) :
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    let ξ := field.frequency p
    let N := fun (k : Fin 2) (y : X) => field.angular.realGround k (y,p.2)
    let G := site.reference ∘ ((site.chart i).symm : X → M)
    let menu := R.packet.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let m := menu.mark θ ((d:ℝ),z)
    let δ := (d:ℝ)^2
    let a := registeredGroundCarrier m R.ground.cut ρ d z false
    let b := registeredGroundCarrier m R.ground.cut ρ d z true
    let P := registeredSlowPulse m.frequency z δ false
    let Q := registeredSlowPulse m.frequency z δ true
    let mask := registeredSlowMask R.ground.cut ρ z d
    let C := registeredSlowColumn (site:=site) i z (field.angular.right p 1)
    let «D» := -registeredSlowColumn (site:=site) i z (field.angular.right p 0)
    let V := registeredSlowRow a b P Q mask (m.realCoeff 0) (-(m.imagCoeff 0)) C (-«D»)
    let W := registeredSlowRow a b P Q mask (m.imagCoeff 0) (m.realCoeff 0) «D» C
    ‖C‖ ≤ |site.slope| * (‖field.angular.right p 1‖/α) ∧
    ‖«D»‖ ≤ |site.slope| * (‖field.angular.right p 0‖/α) ∧
    m.frequency = ξ ∧ V z = δ • N 0 z + δ^2 • C ∧ W z = δ • N 1 z + δ^2 • «D» ∧
    ∀ u : X, fderiv ℝ V z u = -(ξ u) • N 1 z ∧ fderiv ℝ W z u = ξ u • N 0 z ∧
    inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) +
      inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ V) z u u) = 0 ∧
    inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ W z u) +
      inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ W) z u u) = 0 ∧
    ∀ v : X, (1/2:ℝ) * (inner ℝ (fderiv ℝ V z u) (fderiv ℝ V z v) +
      inner ℝ (fderiv ℝ W z u) (fderiv ℝ W z v)) =
        (1/2:ℝ) * (‖m.realCoeff 0‖^2 + ‖m.imagCoeff 0‖^2) * ξ u * ξ v := by
  intro field p ξ N G menu m δ a b P Q mask C «D» V W
  have live : p ∈ field.angular.guard := R.packet.phasePoint_mem j θ z (R.subset hz)
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ G z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (R.normal.inside (R.packet.inDomain (R.subset hz))))).contDiffAt
  have dr : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (regular.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have plateau : R.ground.gate z = 1 := (R.ground.plateau z (subset_closure hz)).eq_of_nhds
  have freq : m.frequency = ξ := by
    change R.ground.gate z • ξ = ξ
    rw [plateau,one_smul]
  have real : m.realCoeff 0 = N 0 z := by
    change R.ground.gate z • N 0 z = N 0 z
    rw [plateau,one_smul]
  have imag : m.imagCoeff 0 = N 1 z := by
    change R.ground.gate z • N 1 z = N 1 z
    rw [plateau,one_smul]
  let J := fderiv ℝ G z
  let K := fun u : X => fderiv ℝ (fderiv ℝ G) z u u
  let coeff := fun k => registeredSlowColumn (site:=site) i z (field.angular.right p k)
  have lift (k : Fin 2) (u : X) : inner ℝ (K u) (N k z) = ξ u * inner ℝ (J u) (coeff k) := by
    have norm : site.σ⁻¹ * inner ℝ (K u) (N k z) = ξ u * field.angular.right p k u := by
      refine (field.angular.realGround_hessian_pairing k live u u).trans ?_
      change (1/2:ℝ)*(ξ u * field.angular.right p k u + ξ u * field.angular.right p k u) = _
      ring
    have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    have read : inner ℝ (J u) (coeff k) = site.σ * field.angular.right p k u :=
      (registered_slow_column (site:=site) i z (field.angular.right p k) ha floor).2 u
    apply mul_left_cancel₀ (inv_ne_zero nz)
    rw [norm,read,mul_left_comm site.σ⁻¹,←mul_assoc site.σ⁻¹,inv_mul_cancel₀ nz,one_mul]
  let F := coeff 0
  have Cr (u) : inner ℝ (K u) (N 1 z) = ξ u * inner ℝ (J u) C := lift 1 u
  have Fi (u) : inner ℝ (K u) (N 0 z) = ξ u * inner ℝ (J u) F := lift 0 u
  have hd : δ ≠ 0 := pow_ne_zero 2 d.property.ne'
  have one : mask =ᶠ[𝓝 z] (fun _ => 1) :=
    registered_slow_plateau R.ground.cut R.ground.unitCut ρ z d
  obtain ⟨sa,sb,az,bz,da,db⟩ := registered_ground_carrier m R.ground.cut
    R.ground.smoothCut R.ground.unitCut ρ d z
  have normal (k : Fin 2) (u : X) : inner ℝ (J u) (N k z) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨u,rfl⟩
  refine ⟨(registered_slow_column (site:=site) i z (field.angular.right p 1) ha floor).1,?_,?_⟩
  · change ‖-F‖ ≤ _
    rw [norm_neg]
    exact (registered_slow_column (site:=site) i z (field.angular.right p 0) ha floor).1
  have first (u : X) := registered_slow_center a b mask (m.realCoeff 0) (-(m.imagCoeff 0)) C (-«D»)
    m.frequency z δ hd sa sb da db one u (J u) (K u)
    (by rw [real]; exact normal 0 u) (by rw [imag,inner_neg_right,normal,neg_zero])
    (by rw [imag,inner_neg_right,Cr,freq,neg_add_cancel])
  have second (u : X) := registered_slow_center a b mask (m.imagCoeff 0) (m.realCoeff 0) «D» C
    m.frequency z δ hd sa sb da db one u (J u) (K u)
    (by rw [imag]; exact normal 1 u) (by rw [real]; exact normal 0 u)
    (by rw [real,Fi,freq,show «D» = -F from rfl,inner_neg_right,mul_neg,add_neg_cancel])
  have vr (u : X) : fderiv ℝ V z u = -(ξ u) • N 1 z := by
    rw [(first u).1,freq,imag,neg_smul,smul_neg]
  have vi (u : X) : fderiv ℝ W z u = ξ u • N 0 z := by
    rw [(second u).1,freq,real]
  have Pz : P z = δ^2 := (registered_slow_pulse m.frequency z δ hd false).2.1
  have Qz : Q z = 0 := (registered_slow_pulse m.frequency z δ hd true).2.1
  change a z = δ at az
  change b z = 0 at bz
  refine ⟨freq,?_,?_,?_⟩
  · simp only [V,registeredSlowRow,az,bz,Pz,Qz,one.eq_of_nhds,real,zero_smul,add_zero,one_smul]
  · simp only [W,registeredSlowRow,az,bz,Pz,Qz,one.eq_of_nhds,imag,zero_smul,add_zero,one_smul]
  intro u
  refine ⟨vr u,vi u,(first u).2,(second u).2,?_⟩
  intro v
  rw [vr u,vr v,vi u,vi v,real,imag]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring


set_option maxHeartbeats 14500000 in
/-- At a charged center the original node, carrier, support, strength and
quadrature weights determine one new positive-frequency field. Both
normalized shape bills include the same physical mask. -/
theorem ReachedGaussianPartition.registered_paid_slow_source_cell
    (order p N : ℕ) (C : ℝ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (admitted : E₀.admitsBand R order par x h₀ i a)
    (w : Pos) (within : Real.sqrt (h₀^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (jac : ℝ) (jp : 0 ≤ jac)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ firstJets weight α) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let ρ := h₀^par.β
    let A := R i.val
    let field := A.packet.original a
    let χ := A.ground.cut
    let pt := fun θ : A.packet.commonBody =>
      (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
    let right := fun θ => field.angular.right (pt θ)
    let mark := fun θ => (G.menu a).mark θ ((d:ℝ),z)
    let lift := fun θ k => registeredSlowColumn (site:=site) (owner i.val) z (right θ k)
    let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let strength := (A.packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d z)
    let fee := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let old := (2:ℝ)^(N+1)*fee*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
    ∀ atoms : OriginalAngularAtoms G.law₀,
    ∃ (B : Fin atoms.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary A.packet.commonBody n M),
      (∀ j k, atoms.point j = atoms.point k → B j = B k) ∧
      ∀ j, let θ := atoms.point j
        let T := (B j).masked mask sm
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        let ξ := (mark θ).frequency
        let c := lift θ 1
        let e := -lift θ 0
        let extra := fun f g => registeredSlowFee (N+1) U V ξ d f g
        let tariff := old + (2:ℝ)^(N+1)*fee*max (extra c e) (extra e (-c))
        (B j).source = owner i.val ∧ (B j).center = z ∧ (B j).width = d ∧
        (B j).frequency = ξ ∧ (B j).cutoff = (fun y => χ (ρ • y)) ∧
        ‖c‖ ≤ |site.slope| * (‖right θ 1‖/α) ∧ ‖e‖ ≤ |site.slope| * (‖right θ 0‖/α) ∧
        ξ = field.frequency (pt θ) ∧
        ((∀ u : X, site.slope⁻¹ * inner ℝ (((site.scale:ℝ)⁻¹ • fderiv ℝ F z) u)
          ((B j).nativeReal z) = ((d:ℝ)^2)^2 * right θ 1 u) ∧
        (∀ u : X, fderiv ℝ (B j).nativeReal z u = -(ξ u) • (mark θ).imagCoeff 0 ∧
          fderiv ℝ (B j).nativeImag z u = ξ u • (mark θ).realCoeff 0 ∧
          inner ℝ (fderiv ℝ (fderiv ℝ F) z u u) (fderiv ℝ (B j).nativeReal z u) +
            inner ℝ (fderiv ℝ F z u) (fderiv ℝ (fderiv ℝ (B j).nativeReal) z u u) = 0 ∧
          inner ℝ (fderiv ℝ (fderiv ℝ F) z u u) (fderiv ℝ (B j).nativeImag z u) +
            inner ℝ (fderiv ℝ F z u) (fderiv ℝ (fderiv ℝ (B j).nativeImag) z u u) = 0)) ∧
        (atoms.positions P).realPosition j = amp • T.onManifold T.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • T.onManifold T.nativeImag ∧
        (∀ y ∈ (B j).chart.target, ∀ u v : X, (atoms.positions P).chartMean (B j).chart j y u v =
          (atoms.weight j * (jac * strength)) * chargedMaskedGram (B j) mask
            (primaryOffset (B j).center (B j).width y) u v) ∧
        ∃ raw : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
          (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) N,
          (raw.profile:ℝ) = tariff ∧ raw.frequency = ξ ∧ ‖raw.frequency‖ ≤ value := by
  intro G d ρ A field χ pt right mark lift F mask sm strength fee old
  obtain ⟨U,V,up,vp,buy⟩ := registered_slow_billed χ A.ground.smoothCut A.ground.unitCut
    A.ground.cutSupport (N+1)
  refine ⟨U,V,up,vp,?_⟩
  intro atoms
  let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let plan := Q.plan a
  have good : (d:ℝ) ∈ Ioc 0 plan.cap :=
    ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
  have rad : Q.radius a d = ρ := ((physical_band_radius par band).2.2 h₀ hp).1
  let select := fun θ => plan.selected (d:ℝ) good z active θ
  let fresh := fun θ => registeredSlowMaterial (select θ) χ A.ground.smoothCut (lift θ 1) (-lift θ 0)
  have sp : 0 ≤ strength := mul_nonneg (A.packet.density a).property (le_max_left _ _)
  obtain ⟨B,P,paid,same,read⟩ := registered_primary_marked_cell (site:=site) atoms mask sm jac strength jp sp
    (fun θ T => T = fresh θ) (fun θ _ => ⟨_,rfl⟩)
  refine ⟨B,P,same,?_⟩
  intro j θ T amp ξ c e extra tariff
  have id : B j = fresh θ := paid j
  have cb : (select θ).cutoff = (fun y => χ (ρ • y)) := by
    change (fun y => (G.menu a).cutoff (Q.radius a d • y)) = _
    rw [rad] <;> rfl
  have center := A.registered_paid_slow_pair a θ z hz ρ d ha floor
  obtain ⟨priceC,priceE,freq,valR,_,rows⟩ := center
  refine ⟨by rw [id] <;> rfl,by rw [id] <;> rfl,by rw [id] <;> rfl,by rw [id] <;> rfl,
    by rw [id]; exact cb,priceC,priceE,freq,?_,(read j).1,(read j).2.1,(read j).2.2,?_⟩
  · have orig := registered_moving_frozen (mark θ) χ (G.menu a).coordinate ρ d z
    let ca := registeredGroundCarrier (mark θ) χ ρ d z false
    let sa := registeredGroundCarrier (mark θ) χ ρ d z true
    have re : (select θ).nativeReal =
        registeredMovingPosition ca (-sa) z ((mark θ).realCoeff 0) ((mark θ).imagCoeff 0) 0 := by
      unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
      rw [cb]
      exact orig.1
    have im : (select θ).nativeImag =
        registeredMovingPosition ca sa z ((mark θ).imagCoeff 0) ((mark θ).realCoeff 0) 0 := by
      unfold FixedGaussianMaterial.nativeImag FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
      rw [cb]
      exact orig.2
    let p₁ := registeredSlowPulse ξ z ((d:ℝ)^2) false
    let q₁ := registeredSlowPulse ξ z ((d:ℝ)^2) true
    let cut₁ := registeredSlowMask χ ρ z d
    have moved := registered_slow_material_positions (select θ) χ A.ground.smoothCut ρ cb c e
    have vr : (B j).nativeReal = registeredSlowRow ca sa p₁ q₁ cut₁
        ((mark θ).realCoeff 0) (-((mark θ).imagCoeff 0)) c (-e) := by
      rw [id,show (fresh θ).nativeReal = _ from moved.1,re]
      funext y
      simp only [registeredMovingPosition,registeredSlowRow,Pi.neg_apply,
        ContinuousLinearMap.zero_apply,smul_zero,add_zero,neg_smul,smul_neg]
      <;> rfl
    have vi : (B j).nativeImag = registeredSlowRow ca sa p₁ q₁ cut₁
        ((mark θ).imagCoeff 0) ((mark θ).realCoeff 0) e c := by
      rw [id,show (fresh θ).nativeImag = _ from moved.2,im]
      funext y
      simp only [registeredMovingPosition,registeredSlowRow,
        ContinuousLinearMap.zero_apply,smul_zero,add_zero] <;> rfl
    have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
    have rc : (mark θ).realCoeff 0 = field.angular.realGround 0 (pt θ) := by
      change A.ground.gate z • field.angular.realGround 0 (pt θ) = _
      rw [gate,one_smul]
    have ic : (mark θ).imagCoeff 0 = field.angular.realGround 1 (pt θ) := by
      change A.ground.gate z • field.angular.realGround 1 (pt θ) = _
      rw [gate,one_smul]
    constructor
    · intro u
      have live : pt θ ∈ field.angular.guard :=
        A.packet.phasePoint_mem a θ z (A.subset hz)
      have normal : inner ℝ (fderiv ℝ F z u) (field.angular.realGround 0 (pt θ)) = 0 :=
        (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape 0 live).2 _ ⟨u,rfl⟩
      have pair : inner ℝ (fderiv ℝ F z u) c = site.σ * right θ 1 u :=
        (registered_slow_column (site:=site) (owner i.val) z (right θ 1) ha floor).2 u
      have valueR : (B j).nativeReal z = (d:ℝ)^2 • field.angular.realGround 0 (pt θ) +
          ((d:ℝ)^2)^2 • c := by rw [vr]; exact valR
      rw [valueR,ContinuousLinearMap.smul_apply,real_inner_smul_left,
        inner_add_right,real_inner_smul_right,real_inner_smul_right,normal,pair]
      change site.slope⁻¹ * ((site.scale:ℝ)⁻¹ *
        ((d:ℝ)^2 * 0 + ((d:ℝ)^2)^2 * (((site.scale:ℝ)*site.slope) * right θ 1 u))) = _
      field_simp [site.slope_ne,site.scale.property.ne'] <;> ring
    intro u
    rw [vr,vi]
    have xi : ξ = field.frequency (pt θ) := freq
    exact ⟨(rows u).1.trans (by rw [xi,ic]),(rows u).2.1.trans (by rw [xi,rc]),
      (rows u).2.2.1,(rows u).2.2.2.1⟩
  · let Z := GaussianPrimary.offset T.center T.width '' T.body
    have scale : ρ ∈ Icc (0:ℝ) 1 :=
      ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le small par.beta_pos.le⟩
    have raw := E₀.charged_position_profile_price R order (N+1) i a cut rate value positive early
      d w admitted.1 within bumps site.smallScale ρ scale z hz θ univ
    have hm := E₀.charged_offset_mask_price R i (N+1) w d within bumps site.smallScale z univ
    have hr : |ρ| ≤ 1 := by rw [abs_of_nonneg scale.1]; exact scale.2
    have hn : 0 ≤ (2:ℝ)^(N+1)*fee := mul_nonneg (by positivity) hm.budget.2.1
    have rp := buy ρ hr ξ d c e (fun y => mask (z+(d:ℝ) • y))
      ((G.menu a).amplitude θ ((d:ℝ),z) false) fee old hm (raw.2 false)
    have ip := buy ρ hr ξ d e (-c) (fun y => mask (z+(d:ℝ) • y))
      ((G.menu a).amplitude θ ((d:ℝ),z) true) fee old hm (raw.2 true)
    have realBill : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ
        (fun y => GaussianPrimary.envelope y • T.realShape y) tariff := by
      rw [show T.realShape = _ from ((B j).masked_shapes mask sm).1,id]
      change ForcingJet _ _ _ _ (fun y => GaussianPrimary.envelope y • (mask (z+(d:ℝ) • y) •
        ((select θ).cutoff y • ((select θ).cosine y + registeredSlowAddition χ ξ d c e y)))) _
      rw [cb]
      exact rp.increase (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hn))
    have imagBill : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ
        (fun y => GaussianPrimary.envelope y • T.imagShape y) tariff := by
      rw [show T.imagShape = _ from ((B j).masked_shapes mask sm).2,id]
      change ForcingJet _ _ _ _ (fun y => GaussianPrimary.envelope y • (mask (z+(d:ℝ) • y) •
        ((select θ).cutoff y • ((select θ).sine y + registeredSlowAddition χ ξ d e (-c) y)))) _
      rw [cb]
      exact ip.increase (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) hn))
    let data : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
        (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) N :=
      ⟨T.center,T.frequency,T.width,rfl,T.realShape,T.imagShape,T.extension.buffer,univ,
        T.extension.openBuffer,isOpen_univ,T.extension.bodyIn,T.extension.domainIn,
        (fun _ _ => mem_univ _),T.extension.agrees,
        (fun y hy => (T.real_spec.2.2 y (T.extension.domainIn hy)).eq_of_nhds),
        (fun y hy => (T.imag_spec.2.2 y (T.extension.domainIn hy)).eq_of_nhds),
        ⟨tariff,realBill.budget.2.1⟩,
        registered_trim_jet realBill Subset.rfl (subset_univ _),
        registered_trim_jet imagBill Subset.rfl (subset_univ _)⟩
    have exactFreq : T.frequency = ξ := by
      change (B j).frequency = ξ
      rw [id] <;> rfl
    exact ⟨data,rfl,exactFreq,by change ‖T.frequency‖ ≤ value; rw [exactFreq]; exact raw.1⟩

#print axioms ReachedGaussianPartition.registered_paid_slow_source_cell
/-- At the center of the compensated real column the old lowered-field
allowance forces smallness of the original right covector. The Taylor
reserve is the one used by the failed-stage calculation. -/
theorem registered_paid_slow_necessary (G V outer : X → Y) (z : X)
    (b : StrongDual ℝ X) (μ L fee «D» θ : ℝ) (d δ : Pos) (p Q m : ℕ) (O : Set X)
    (positive : 0 < μ) (nn : 0 ≤ fee) (read : ∀ u : X,
      μ⁻¹ * inner ℝ (fderiv ℝ G z u) (V z) = ((d:ℝ)^2)^2 * b u)
    (floor : ‖fderiv ℝ G z‖ ≤ L)
    (reserve : θ^(Q+1) ≤ θ^(2*p)*(d:ℝ)^2)
    (paid : ForcingJet (m+1) δ O {z} (V-outer) (μ*fee*((d:ℝ)^2*θ^(Q+1))))
    (lower : ForcingJet m δ O {z} (μ⁻¹ • primaryLowered G outer)
      ((d:ℝ)^2*((d:ℝ)^2*θ^(2*p))*«D»)) :
    ∀ u : X, |b u| ≤ θ^(2*p)*(«D»+L*fee)*‖u‖ := by
  intro u
  let J := fderiv ℝ G z
  let Δ := (V-outer) z
  have du : ‖J u‖ ≤ L*‖u‖ := (J.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right floor (norm_nonneg _))
  have dz : ‖Δ‖ ≤ μ*fee*((d:ℝ)^2*(θ^(2*p)*(d:ℝ)^2)) := by
    have first : ‖Δ‖ ≤ μ*fee*((d:ℝ)^2*θ^(Q+1)) := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        paid.budget.2.2 0 (Nat.zero_le _) z (mem_singleton _)
    exact first.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left reserve (sq_nonneg _)) (mul_nonneg positive.le nn))
  have low : ‖μ⁻¹ • primaryLowered G outer z‖ ≤ (d:ℝ)^2*((d:ℝ)^2*θ^(2*p))*«D» := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.smul_apply] using
      lower.budget.2.2 0 (Nat.zero_le _) z (mem_singleton _)
  have split : ((d:ℝ)^2)^2 * b u = inner ℝ (μ⁻¹ • primaryLowered G outer z) u +
      μ⁻¹ * inner ℝ (J u) Δ := by
    rw [←read,real_inner_smul_left,show inner ℝ (primaryLowered G outer z) u =
        inner ℝ (outer z) (J u) from J.adjoint_inner_left u (outer z),
      real_inner_comm (outer z)]
    change μ⁻¹ * inner ℝ (J u) (V z) = μ⁻¹ * inner ℝ (J u) (outer z) +
      μ⁻¹ * inner ℝ (J u) (V z - outer z)
    rw [inner_sub_right]
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos (pow_pos d.property 2) 2)).mp
  calc
    _ = |((d:ℝ)^2)^2 * b u| := by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ |inner ℝ (μ⁻¹ • primaryLowered G outer z) u| + |μ⁻¹ * inner ℝ (J u) Δ| :=
      by rw [split]; exact abs_add_le _ _
    _ ≤ (d:ℝ)^2*((d:ℝ)^2*θ^(2*p))*«D»*‖u‖ +
          μ⁻¹*(L*‖u‖*(μ*fee*((d:ℝ)^2*(θ^(2*p)*(d:ℝ)^2)))) := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr positive)]
      exact add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right low (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul du dz (norm_nonneg _) ((norm_nonneg _).trans du))) (inv_nonneg.mpr positive.le))
    _ = _ := by field_simp [positive.ne'] <;> ring

#print axioms registered_paid_slow_necessary

set_option maxHeartbeats 4000000 in
/-- The diagonal compatibility equation eliminates the second derivative of
the moving field. It applies even when its center value is changed. -/
theorem registered_lowered_compatibility (G W : X → Y) (z u : X) (μ : ℝ)
    (O : Set X) (op : IsOpen O) (mem : z ∈ O)
    (reg : ContDiffOn ℝ ∞ G O) (smooth : ContDiffOn ℝ ∞ W O)
    (low : ContDiffOn ℝ ∞ (μ⁻¹ • primaryLowered G W) O)
    (strain : ContDiffOn ℝ ∞ (fun y => μ⁻¹ * incrementsCoordinateMetricVariation G W y u u) O) :
    let L := μ⁻¹ • primaryLowered G W
    let E := fun y => μ⁻¹ * incrementsCoordinateMetricVariation G W y u u
    let H := fun y => fderiv ℝ (fderiv ℝ G) y u u
    inner ℝ (fderiv ℝ (fderiv ℝ L) z u u) u =
      (1/2:ℝ) * fderiv ℝ E z u +
      μ⁻¹ * (inner ℝ (fderiv ℝ H z u) (W z) + inner ℝ (H z) (fderiv ℝ W z u)) := by
  intro L E H
  let A := fun y => inner ℝ (fderiv ℝ L y u) u
  let B := fun y => inner ℝ (H y) (W y)
  have dr := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have eqn : A =ᶠ[𝓝 z] ((1/2:ℝ) • E + μ⁻¹ • B) := by
    filter_upwards [op.mem_nhds mem] with y hy
    have dg := (reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have dw := (smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have dl : DifferentiableAt ℝ L y :=
      (low.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have dj := (dr.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    let J := fun w => fderiv ℝ G w u
    have dJ : DifferentiableAt ℝ J y := dj.clm_apply (differentiableAt_const u)
    have id : (fun w => inner ℝ (L w) u) =
        μ⁻¹ • (fun w => inner ℝ (fderiv ℝ G w u) (W w)) := by
      funext w
      simp only [L,Pi.smul_apply,real_inner_smul_left,smul_eq_mul]
      rw [show inner ℝ (primaryLowered G W w) u = inner ℝ (W w) (fderiv ℝ G w u)
        from (fderiv ℝ G w).adjoint_inner_left u (W w),real_inner_comm (W w)]
    have d := congrArg (fun f : X → ℝ => fderiv ℝ f y u) id
    change fderiv ℝ (fun w => inner ℝ (L w) u) y u =
      fderiv ℝ (fun w => μ⁻¹ • inner ℝ (J w) (W w)) y u at d
    rw [fderiv_inner_apply ℝ dl (differentiableAt_const u),
      ((dJ.inner ℝ dw).hasFDerivAt.const_smul μ⁻¹).fderiv,ContinuousLinearMap.smul_apply,
      fderiv_inner_apply ℝ dJ dw] at d
    unfold J at d
    rw [fderiv_clm_apply dj (differentiableAt_const u)] at d
    simp [smul_eq_mul] at d
    have e := (increments_inducedMetric_hasDerivAt G W y u u dg dw).deriv
    change incrementsCoordinateMetricVariation G W y u u = _ at e
    simp only [A,B,E,H,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
    rw [real_inner_comm (fderiv ℝ W y u) (fderiv ℝ G y u)]
    linear_combination d
  have dd := ((dr.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt
    (op.mem_nhds mem)).differentiableAt (by simp)
  have dH : DifferentiableAt ℝ H z :=
    (dd.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const u)
  have dW := (smooth.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)
  have dL : DifferentiableAt ℝ (fderiv ℝ L) z :=
    ((low.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt
      (op.mem_nhds mem)).differentiableAt (by simp)
  have dE : DifferentiableAt ℝ E z :=
    (strain.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)
  have dB : DifferentiableAt ℝ B z := dH.inner ℝ dW
  have d : fderiv ℝ A z u = fderiv ℝ ((1/2:ℝ) • E + μ⁻¹ • B) z u := by rw [eqn.fderiv_eq]
  change fderiv ℝ A z u = fderiv ℝ (fun w => (1/2:ℝ) • E w + μ⁻¹ • B w) z u at d
  rw [((dE.hasFDerivAt.const_smul (1/2:ℝ)).add
    (dB.hasFDerivAt.const_smul μ⁻¹)).fderiv] at d
  unfold A B at d
  rw [fderiv_inner_apply ℝ (dL.clm_apply (differentiableAt_const u)) (differentiableAt_const u),
    fderiv_clm_apply dL (differentiableAt_const u),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,fderiv_inner_apply ℝ dH dW] at d
  simpa [smul_eq_mul,add_comm,real_inner_comm] using d

#print axioms registered_lowered_compatibility

set_option maxHeartbeats 6000000 in
/-- A center test for *any* recentering preserving the real velocity. The
three fees are the Taylor remainder, the strain and the lowered field. -/
theorem registered_recenter_test (G V W : X → Y) (z u : X) (μ ξ b : ℝ)
    (N : Y) (δ : Pos) (m : ℕ) (grade : 2 ≤ m) (O : Set X) (op : IsOpen O) (mem : z ∈ O)
    (reg : ContDiffOn ℝ ∞ G O) (smooth : ContDiffOn ℝ ∞ V O)
    (velocity : fderiv ℝ V z u = -ξ • N)
    (pair : μ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) N = ξ*b)
    (R S «D» : ℝ) (rem : ForcingJet (m+1) δ O {z} (V-W) R)
    (strain : ForcingJet m δ O {z} (fun y => μ⁻¹ * incrementsCoordinateMetricVariation G W y u u) S)
    (low : ForcingJet m δ O {z} (μ⁻¹ • primaryLowered G W) «D») :
    let H := fun y => fderiv ℝ (fderiv ℝ G) y u u
    |ξ^2*b| ≤ |μ⁻¹| * (‖fderiv ℝ H z u‖ * (‖V z‖ + R) +
        ‖H z‖ * (R / (δ:ℝ) * ‖u‖)) +
        1/2 * (S / (δ:ℝ) * ‖u‖) + «D» / (δ:ℝ)^2 * ‖u‖ * ‖u‖ * ‖u‖ := by
  intro H
  let L := μ⁻¹ • primaryLowered G W
  let E := fun y => μ⁻¹ * incrementsCoordinateMetricVariation G W y u u
  let T := V-W
  have sw : ContDiffOn ℝ ∞ W O := by
    have h := smooth.sub rem.smooth
    rw [sub_sub_cancel] at h
    exact h
  have eqn := registered_lowered_compatibility G W z u μ O op mem reg sw low.smooth strain.smooth
  have dt : fderiv ℝ T z u = -ξ • N - fderiv ℝ W z u := by
    unfold T
    rw [fderiv_sub ((smooth.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp))
      ((sw.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)),
      ContinuousLinearMap.sub_apply,velocity]
  have id : ξ^2*b =
      μ⁻¹ * (inner ℝ (fderiv ℝ H z u) (W z) - inner ℝ (H z) (fderiv ℝ T z u)) +
      (1/2:ℝ) * fderiv ℝ E z u - inner ℝ (fderiv ℝ (fderiv ℝ L) z u u) u := by
    change μ⁻¹ * inner ℝ (H z) N = ξ*b at pair
    change inner ℝ (fderiv ℝ (fderiv ℝ L) z u u) u =
      (1/2:ℝ) * fderiv ℝ E z u +
      μ⁻¹ * (inner ℝ (fderiv ℝ H z u) (W z) + inner ℝ (H z) (fderiv ℝ W z u)) at eqn
    rw [eqn,dt,inner_sub_right,real_inner_smul_right]
    linear_combination -ξ * pair
  have tv : ‖T z‖ ≤ R := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      rem.budget.2.2 0 (Nat.zero_le _) z (mem_singleton _)
  have wv : ‖W z‖ ≤ ‖V z‖ + R := by
    calc
      _ = ‖V z - T z‖ := by simp [T]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl tv)
  have tr : ‖fderiv ℝ T z‖ ≤ R / (δ:ℝ) := by
    apply (le_div_iff₀ δ.property).mpr
    rw [mul_comm]
    simpa only [pow_one,norm_iteratedFDeriv_one] using
      rem.budget.2.2 1 (by omega) z (mem_singleton _)
  have es : ‖fderiv ℝ E z‖ ≤ S / (δ:ℝ) := by
    apply (le_div_iff₀ δ.property).mpr
    rw [mul_comm]
    simpa only [pow_one,norm_iteratedFDeriv_one] using
      strain.budget.2.2 1 (by omega) z (mem_singleton _)
  have ld : ‖fderiv ℝ (fderiv ℝ L) z‖ ≤ «D» / (δ:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos δ.property 2)).mpr
    rw [mul_comm]
    have h := low.budget.2.2 2 grade z (mem_singleton _)
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h
  have subabs (a b : ℝ) : |a-b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  rw [id]
  refine (subabs _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((subabs _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left wv (norm_nonneg _))
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((fderiv ℝ T z).le_opNorm u).trans (mul_le_mul_of_nonneg_right tr (norm_nonneg _)))
        (norm_nonneg _))
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ E z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right es (norm_nonneg _))) (by norm_num)
  · let J := fderiv ℝ (fderiv ℝ L) z
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((J u).le_opNorm u).trans (mul_le_mul_of_nonneg_right
        ((J.le_opNorm u).trans (mul_le_mul_of_nonneg_right ld (norm_nonneg _)))
        (norm_nonneg _))) (norm_nonneg _))

#print axioms registered_recenter_test

set_option maxHeartbeats 5000000 in
theorem OriginalSpatialSiteRoom.registered_recenter_limit {q : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {L H₀ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (V W : X → Y) (u : X) (δ : Pos) (m : ℕ) (grade : 2 ≤ m)
    (O : Set X) (op : IsOpen O) (mem : z ∈ O) (sub : O ⊆ (site.chart i).target)
    (smooth : ContDiffOn ℝ ∞ V O) (fee gain D₀ D₁ : ℝ) :
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    let ξ := field.frequency p
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let G := (site.scale:ℝ)⁻¹ • F
    let μ := site.slope
    let H := fun y => fderiv ℝ (fderiv ℝ G) y u u
    fderiv ℝ V z u = -(ξ u) • field.angular.realGround 1 p →
    ForcingJet (m+1) δ O {z} (V-W) fee →
    ForcingJet m δ O {z} (fun y => μ⁻¹ * incrementsCoordinateMetricVariation G W y u u)
      (gain*(D₀*‖u‖*‖u‖)) →
    ForcingJet m δ O {z} (μ⁻¹ • primaryLowered G W) ((δ:ℝ)*gain*D₁) →
    |(ξ u)^2 * field.angular.right p 1 u| ≤
      |μ⁻¹| * (‖fderiv ℝ H z u‖ * (‖V z‖ + fee) + ‖H z‖ * (fee / (δ:ℝ) * ‖u‖)) +
      1/2 * (gain*(D₀*‖u‖*‖u‖) / (δ:ℝ) * ‖u‖) +
      (δ:ℝ)*gain*D₁ / (δ:ℝ)^2 * ‖u‖ * ‖u‖ * ‖u‖ := by
  intro field p ξ F G μ H vel rem strain low
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have reg : ContDiffOn ℝ ∞ F O :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn.mono sub
  have sg : ContDiffOn ℝ ∞ G O := contDiffOn_const.smul reg
  refine registered_recenter_test G V W z u μ (ξ u) (field.angular.right p 1 u)
    (field.angular.realGround 1 p) δ m grade O op mem sg smooth vel ?_ _ _ _ rem strain low
  have live : p ∈ field.angular.guard := R.packet.phasePoint_mem j θ z (R.subset hz)
  have scaled : fderiv ℝ G =ᶠ[𝓝 z] (fun y => (site.scale:ℝ)⁻¹ • fderiv ℝ F y) := by
    filter_upwards [op.mem_nhds mem] with y hy
    exact (((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul _).fderiv
  have dr := ((reg.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt
    (op.mem_nhds mem)).differentiableAt (by simp)
  rw [scaled.fderiv_eq,(dr.hasFDerivAt.const_smul (site.scale:ℝ)⁻¹).fderiv,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,real_inner_smul_left,← mul_assoc,
    show μ⁻¹*(site.scale:ℝ)⁻¹ = site.σ⁻¹ by change _ = ((site.scale:ℝ)*μ)⁻¹; rw [mul_inv_rev]]
  refine (field.angular.realGround_hessian_pairing 1 live u u).trans ?_
  change (1/2:ℝ)*(ξ u * field.angular.right p 1 u + ξ u * field.angular.right p 1 u) = _
  ring

#print axioms OriginalSpatialSiteRoom.registered_recenter_limit

section PolarizationCheck
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder

set_option maxHeartbeats 4000000 in
/-- Positivity of the true two-column Gram detects both polarizations.
No real rotation of the original sample can kill the imaginary covector. -/
theorem registered_native_polarizations
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {k : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Module.Basis (Fin n) ℝ X} {C : S →L[ℝ] CriticalEmbedding.E k}
    {«D» : X →L[ℝ] S →L[ℝ] CriticalEmbedding.E k}
    {ξ : StrongDual ℝ X} {b : Fin 2 → StrongDual ℝ X} {Q : Fin 2 → S}
    {H : Matrix (Fin n) (Fin n) ℂ}
    (physical : NativePhysicalSampleAt j metric e C «D» ξ b Q H) :
    ξ ≠ 0 ∧ ∀ r s : ℝ, r • b 0 + s • b 1 = 0 → r = 0 ∧ s = 0 := by
  let T := nativePhysicalPair j metric e C «D» ξ b Q
  let A := fun (i : Fin n) (w : StrongDual ℝ X) =>
    e.coord i (contractionKernelCovectorEval (j (Q 0)) w)
  let B := fun (i : Fin n) (w : StrongDual ℝ X) =>
    ξ (contractionKernelCovectorEval (j (metricRowRightInverse metric C («D» (e i) (Q 0)))) w)
  have first (i : Fin n) : T.1 i 0 = ⟨A i (b 0), A i (b 1)⟩ := by
    simp only [T,nativePhysicalPair,openedRightTable,physicalRightColumns,
      Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have second (i : Fin n) : T.2 i 0 = ⟨B i (b 0), B i (b 1)⟩ := by
    simp only [T,nativePhysicalPair,openedRightTable,physicalRightColumns,
      Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have obstruction (h : ∀ i, A i (b 0) * B i (b 1) = A i (b 1) * B i (b 0)) : False := by
    have gram : (phaseRowGram T.1 T.2).PosDef := physical.2.2.2.2.2.2.1
    apply (gram.diag_pos (i:=0)).ne'
    unfold phaseRowGram
    rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
    suffices (∑ i, T.1.conjTranspose 0 i * T.2 i 0) =
        (∑ i, T.2.conjTranspose 0 i * T.1 i 0) by rw [this,sub_self,smul_zero]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,first,second]
    apply Complex.ext
    · simp [Complex.mul_re] <;> ring
    · simp [Complex.mul_im] <;> linarith [h i]
  constructor
  · intro zero
    apply obstruction
    intro i
    simp [B,zero]
  intro r s lin
  have pair (i : Fin n) :
      r * A i (b 0) + s * A i (b 1) = 0 ∧ r * B i (b 0) + s * B i (b 1) = 0 := by
    have a := congrArg (A i) lin
    have g := congrArg (B i) lin
    constructor
    · simpa only [A,map_add,map_smul,map_zero,smul_eq_mul] using a
    · simpa only [B,map_add,map_smul,map_zero,smul_eq_mul] using g
  constructor
  · by_contra nr
    apply obstruction
    intro i
    apply mul_left_cancel₀ nr
    linear_combination B i (b 1) * (pair i).1 - A i (b 1) * (pair i).2
  · by_contra ns
    apply obstruction
    intro i
    apply mul_left_cancel₀ ns
    linear_combination A i (b 0) * (pair i).2 - B i (b 0) * (pair i).1

#print axioms registered_native_polarizations
end PolarizationCheck

theorem OriginalSpatialSiteRoom.registered_polarization_direction {q : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {L H₀ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active) :
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    ∃ u : X, 0 < |(field.frequency p u)^2 * field.angular.right p 1 u| := by
  intro field p
  have live : p ∈ field.angular.guard := R.packet.phasePoint_mem j θ z (R.subset hz)
  obtain ⟨nz,ind⟩ := registered_native_polarizations (field.angular.physical p live)
  let ξ := field.frequency p
  let b := field.angular.right p 1
  have nb : b ≠ 0 := by
    intro h
    exact one_ne_zero (ind 0 1 (by rw [zero_smul,zero_add,one_smul]; exact h)).2
  have pick (f : StrongDual ℝ X) (nf : f ≠ 0) : ∃ a, f a ≠ 0 := by
    by_contra! all
    exact nf (ContinuousLinearMap.ext fun a => all a)
  obtain ⟨a,ha⟩ := pick ξ nz
  obtain ⟨c,hc⟩ := pick b nb
  have joint : ∃ u, ξ u ≠ 0 ∧ b u ≠ 0 := by
    by_cases k : b a = 0
    · by_cases l : ξ c = 0
      · exact ⟨a+c,by rw [map_add,l,add_zero]; exact ha,by rw [map_add,k,zero_add]; exact hc⟩
      exact ⟨c,l,hc⟩
    exact ⟨a,ha,k⟩
  obtain ⟨u,fu,bu⟩ := joint
  exact ⟨u,abs_pos.mpr (mul_ne_zero (pow_ne_zero 2 fu) bu)⟩

#print axioms OriginalSpatialSiteRoom.registered_polarization_direction

end PaidSlowSource

end RadialGaussianSource

theorem ReachedGaussianPartition.registered_primary_grid_inputs
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage) (order p N m J : ℕ)
    (scalar : ℝ) (fees : ℕ → ℝ × ℝ) (w step : Pos)
    (within : Real.sqrt site.δ ≤ (w:ℝ))
    (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (rate value : ℝ) (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (mass sheet shape freq : ℝ≥0) (freqBound : value ≤ (freq:ℝ))
    (lawBound : ∀ i : ↥E₀.labels, (E₀.gaussian R order i).law₀.real univ ≤ (mass:ℝ))
    (sheets : ∀ (i : ↥E₀.labels) j, ((R i.val).packet.density j:ℝ) ≤ (sheet:ℝ))
    (prices : ∀ (i : ↥E₀.labels) j k, k ≤ p →
      WeightedJetBound (J-k) w (E₀.equation R i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z) (fees k).2)
    (fee : X → X → ℝ)
    (witness : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      ((R i.val).packet.commonBody) → FixedGaussianMaterial site → Prop) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rad := site.amplitude^P.β
    let jac := site.amplitude^((n:ℝ)*P.β)
    let key := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let center := fun i l => physicalLatticeSite (step:ℝ) (key i l).2.val
    let strength := fun (i : ↥E₀.labels) l => ((R i.val).packet.density (key i l).1:ℝ) *
      max 0 (E₀.actualStrength R order p scalar i (key i l).1 d (center i l))
    let mask := fun i : ↥E₀.labels => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let spec := fun (i : ↥E₀.labels) l θ (B : FixedGaussianMaterial site) =>
      B.source = owner i.val ∧ B.center = center i l ∧ B.width = d ∧
      B.frequency = (((E₀.gaussian R order i).menu (key i l).1).mark θ (d,center i l)).frequency ∧
      RegisteredForwardPrice (B.masked (mask i) ((E₀.amplitude_data R).2.2.1 i).1) rad N m shape fee ∧
      witness i l θ B
    (∀ i l, ∀ θ ∈ range (atoms i l).point, ∃ B, spec i l θ B) →
    ∃ (B : ∀ i l, Fin (atoms i l).count → FixedGaussianMaterial site)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ i l j, spec i l ((atoms i l).point j) (B i l j)) ∧
      (∀ i l j k, (atoms i l).point j = (atoms i l).point k → B i l j = B i l k) ∧
      (∀ (i : ↥E₀.labels) l j, ∀ x ∈ (site.chart (owner i.val)).target, ∀ u v : X,
        ((atoms i l).positions (prim i l)).chartMean (site.chart (owner i.val)) j x u v =
          ((atoms i l).weight j*(((step:ℝ)/(d:ℝ))^n*strength i l))*
            chargedMaskedGram (B i l j) (mask i) (primaryOffset (center i l) d x) u v) ∧
      let U := registeredPrimaryLattice atoms prim d
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let enum := (Fintype.equivFin layout).symm
      let room := E₀.chargedGridRoom R order step atoms
      let geometryAt := E₀.chargedGridPhaseData R order step d atoms
      let amount := fun a => (atoms (room a) (enum a).1.2).weight (enum a).2.2 * strength (room a) (enum a).1.2
      let scale := fun a => Real.sqrt jac * Real.sqrt (amount a)
      (∀ i, amount i ≤ (Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees))^2) ∧
      ∃ src : Fin U.weight.count → FixedGaussianMaterial site,
        (∀ i, (src i).width = d) ∧
        (∀ i, (src i).source = (geometryAt i).1 ∧ (src i).center = (geometryAt i).2.1 ∧
          (src i).frequency = (geometryAt i).2.2 ∧
          (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude R (room i)) ∧
          ∀ y ∈ (src i).body, ∀ j, |(y-(geometryAt i).2.1) j| ≤ (d:ℝ)*(3/rad)) ∧
        (∀ i, U.weight.realField i = scale i • (src i).onManifold (src i).nativeReal) ∧
        (∀ i, U.weight.imagField i = scale i • (src i).onManifold (src i).nativeImag) ∧
        (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
          ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
            ((src i).spatialSite.sourceProjection site.reference site.σ u v) (fee u v)) ∧
        ∃ data : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
            ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
            ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) N,
          (∀ i, (data i).profile ≤ shape) ∧ (∀ i, ‖(data i).frequency‖ ≤ freq) := by
  intro d rad jac key center strength mask spec buy
  have jp : 0 < jac := Real.rpow_pos_of_pos site.positive _
  have rp : 0 < rad := Real.rpow_pos_of_pos site.positive _
  have measure : ((step:ℝ)/(d:ℝ))^n = jac := by
    have den : (step:ℝ)/(d:ℝ) = rad := by
      rw [div_eq_iff d.property.ne',mul_comm]
      exact spacing
    rw [den]
    dsimp only [jac,rad]
    rw [mul_comm (n:ℝ),Real.rpow_mul_natCast site.positive.le]
  have strengthNN (i l) : 0 ≤ strength i l :=
    mul_nonneg ((R i.val).packet.density (key i l).1).property (le_max_left _ _)
  choose B prim paid consistent reads using fun i l =>
    registered_primary_marked_cell (site:=site) (atoms i l) (mask i) ((E₀.amplitude_data R).2.2.1 i).1
      jac (strength i l) jp.le (strengthNN i l) (spec i l) (buy i l)
  refine ⟨B,prim,paid,consistent,?_,?_⟩
  · intro i l j x hx u v
    have chartEq : (B i l j).chart = site.chart (owner i.val) := congrArg site.chart (paid i l j).1
    have hit : x ∈ (B i l j).chart.target := by rw [chartEq]; exact hx
    have eq := (reads i l j).2.2 x hit u v
    rw [chartEq,(paid i l j).2.1,(paid i l j).2.2.1] at eq
    rw [measure]
    exact eq
  intro U layout enum room geometryAt amount scale
  have inDomain (i l) : center i l ∈ (E₀.equation R i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (key i l).2.property
  refine ⟨?_,?_⟩
  · intro a
    let i := room a
    let l := (enum a).1.2
    exact E₀.charged_grid_atomic_intensity_le R order p J scalar i (key i l).1 d w within
      (center i l) (inDomain i l) fees (prices i (key i l).1) mass sheet (lawBound i)
      (sheets i (key i l).1) (atoms i l) (enum a).2.2
  let packet := fun a : Fin U.weight.count => B (room a) (enum a).1.2 (enum a).2.2
  have labels (a : Fin U.weight.count) :=
    paid (room a) (enum a).1.2 (enum a).2.2
  choose src hs hc hw hf live bound re im projection data fd prof using fun a =>
    E₀.registered_trim_at_room R (room a) (packet a) (labels a).1
      rad rp N m shape fee (labels a).2.2.2.2.1
  refine ⟨src,fun a => (hw a).trans (labels a).2.2.1,?_,?_,?_,projection,data,
    fun a => (prof a).le,?_⟩
  · intro a
    refine ⟨(hs a).trans (labels a).1,(hc a).trans (labels a).2.1,
      (hf a).trans (labels a).2.2.2.1,live a,?_⟩
    have ctr : (packet a).center = (geometryAt a).2.1 := (labels a).2.1
    have width : (packet a).width = d := (labels a).2.2.1
    have tight := bound a
    rw [ctr,width] at tight
    exact tight
  · intro a
    rw [re a]
    exact (reads (room a) (enum a).1.2 (enum a).2.2).1
  · intro a
    rw [im a]
    exact (reads (room a) (enum a).1.2 (enum a).2.2).2.1
  · intro a
    have same : (data a).frequency = (geometryAt a).2.2 := (fd a).trans (labels a).2.2.2.1
    rw [same]
    exact (E₀.chargedGridPhaseData_norm R order step d atoms rate value early a).trans freqBound

set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
/-- Use the actual trimmed lattice from registered_primary_grid_inputs.
The bound uses its radius three, including both real and imaginary supports.
A single choice of open sets works simultaneously for the two returns. -/
theorem ReachedGaussianPartition.registered_primary_return_windows {Cut : Type*} [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (scale : Fin U.weight.count → ℝ),
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ a, U.weight.realField a = scale a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = scale a • (src a).onManifold (src a).nativeImag) →
    let num := physicalMaterialOverlap (n:=n) M L*sheets*angles
    let T := site.amplitude^(-(P.β+P.β))
    let K := ⌊(num:ℝ)*(6*T+3)^n⌋₊
    let rate := primaryGridCountRate n num 2 2
    (K:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss*⟨P.β,P.beta_pos.le⟩:ℝ≥0):ℝ)) ∧
    ∃ V : M → Set M, (∀ x, IsOpen (V x) ∧ x ∈ V x) ∧
      ∀ (cells w₂ w₃ : Cut → Set M),
      (∀ c, ∃ x, cells c ⊆ V x ∧ w₂ c ⊆ V x ∧ w₃ c ⊆ V x) →
      ∀ c,
        let B := returnSourceRegion cells w₂ (returnSourceRegion cells w₃ (cells c))
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  classical
  intro d U room geometryAt src scale tagged re im num T K rate
  have hT : 1 ≤ T := registered_primary_amplitude site.positive site.small P.beta_pos.le
  have tp : 0 < T := zero_lt_one.trans_le hT
  constructor
  · refine (Nat.floor_le (by positivity : 0 ≤ (num:ℝ)*(6*T+3)^n)).trans ?_
    refine le_trans ?_ (registered_primary_count_price (n:=n) site.positive P.beta_pos.le num).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hT] : 6*T+3 ≤ 9*T) n) (Nat.cast_nonneg _)
  let C := fun a => (src a).chart.symm '' (src a).body
  have held (a) : tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) ⊆ C a := by
    rw [re a,im a]
    exact Set.union_subset
      ((tsupport_smul_subset_right (fun _ : M => scale a) _).trans (src a).real_spec.2.1)
      ((tsupport_smul_subset_right (fun _ : M => scale a) _).trans (src a).imag_spec.2.1)
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin layout).symm
  let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let angle := fun a => (enum a).2.2
  let sites (i : ↥E₀.labels) := physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  let idx := fun a => -(pick a).2.val
  have inj : Injective (fun a => (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩ := bumps
  let patch := fun i : ↥E₀.labels => materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
    (⟨(w:ℝ),hw⟩ : Pos)
  have scaled : (d:ℝ)*(3/site.amplitude^P.β) = (step:ℝ)*(3*T) := by
    rw [spacing]
    change Real.sqrt site.δ * (3/site.amplitude^P.β) =
      Real.sqrt site.δ * site.amplitude^P.β * (3 * site.amplitude^(-(P.β+P.β)))
    rw [show -(P.β+P.β) = (-P.β)+(-P.β) by ring,Real.rpow_add site.positive,
      Real.rpow_neg site.positive.le]
    field_simp [(Real.rpow_pos_of_pos site.positive P.β).ne'] <;> ring
  have count (x : M) : (Finset.univ.filter fun a ↦ x ∈ C a).card ≤ K := by
    let act := Finset.univ.filter fun a ↦ x ∈ C a
    let kept : Finset ↥E₀.labels := Finset.univ.filter fun i => x ∈ tsupport (patch i)
    have keeps (a) (ha : a ∈ act) : room a ∈ kept := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have agree : tsupport (E₀.amplitude R (room a)) = tsupport (patch (room a)) :=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
      rw [← agree]
      exact (tagged a).2.2.2.1 (Finset.mem_filter.mp ha).2
    let coord (i : ↥E₀.labels) : Fin n → ℝ :=
      fun j => ((step:ℝ)⁻¹ • ((site.chart (owner i.val)) x-(0:X))) j
    have close (a) (ha : a ∈ act) : ∀ j, |coord (room a) j-(idx a j:ℝ)| ≤ 3*T := by
      obtain ⟨y,hy,back⟩ := (Finset.mem_filter.mp ha).2
      have home : (src a).source = owner (room a).val := (tagged a).1
      have chartEq : (site.chart (owner (room a).val)) x = y := by
        rw [← back,← home]
        exact (src a).chart.right_inv ((src a).target hy)
      intro j
      change |((step:ℝ)⁻¹ • ((site.chart (owner (room a).val)) x-(0:X))) j-(idx a j:ℝ)| ≤ 3*T
      rw [chartEq]
      refine primaryGrid_coordinate_bound (0:X) y step (idx a) ?_ j
      intro k
      have grid : (geometryAt a).2.1 = nativeGridCenter (0:X) step (idx a) :=
        physicalLatticeSite_original step (pick a).2.val
      rw [← grid]
      exact ((tagged a).2.2.2.2 y hy k).trans_eq scaled
    have paid := registered_site_count act kept room (fun a => (pick a).1.val)
      (fun a => (angle a).val) idx inj (physicalMaterialOverlap (n:=n) M L)
      sheets angles (overlap x) keeps
      (fun a _ => (pick a).1.isLt.trans_le (sheetCap _))
      (fun a _ => (angle a).isLt.trans_le (angleCap _ _))
      coord (radius := 3*T) (by positivity) close
    rw [show (2:ℝ)*(3*T)+3 = 6*T+3 by ring] at paid
    exact Nat.le_floor paid
  obtain ⟨V,good,uniform⟩ := registered_primary_return_windows_of_closed (Cut:=Cut) U C
    (fun a => (src a).closedBody) held K count
  have orderOne : U.hasLetterOrder 1 := by
    intro a
    let key := (Sum.inl a.val : ℕ ⊕ ℕ)
    refine ⟨{key},integerPrimaryWords_of_letter ?_⟩
    exact (mem_integerPrimaryLetters {key} _).mpr
      (Or.inr ⟨key,Finset.mem_singleton_self _,Or.inl rfl⟩)
  refine ⟨V,good,?_⟩
  intro cells w₂ w₃ small c B
  have bound := uniform cells w₂ w₃ small c
  refine ⟨bound,?_⟩
  have one := U.occupiedLetters_bound orderOne B
  rw [Nat.mul_one] at one
  exact one.trans bound

#print axioms ReachedGaussianPartition.registered_primary_return_windows

end RegisteredForwardGrid

end RegisteredPrimaryReading

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
