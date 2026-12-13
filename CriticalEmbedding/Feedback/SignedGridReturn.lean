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

section SignedGridReturn

open Metric Installation.NativeAccelerationJets

variable (H₁ : ReachedGaussianTarget R E₀)

/-- Only the original strength is in the denominator. No clipping and
no square root is applied to the signed density. -/
def ReachedGaussianTarget.registeredSignedGrid (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (d : ℝ) (step : Pos) (u v z : X) : ℝ :=
  let K := closedBall (R i.val).center (E₀.width i.val)
  let e := site.chart (owner i.val)
  let μ := (E₀.gaussian R order i).law₀
  ∑ m ∈ physicalLatticeSites K (isCompact_closedBall _ _) step,
    let c := physicalLatticeSite (step:ℝ) m
    (H₁.densityRead R E₀ order 1 0 i a c / E₀.actualStrength R order p C i a d c) *
      ∫ θ, (E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n) c).chartMean e θ z u v ∂μ

def ReachedGaussianTarget.registeredSignedMenu (order : ℕ) (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) :=
  let G := E₀.gaussian R order i
  let c := H₁.coefficient R E₀ order 1 0 i a
  GaussianSourcePlan.angularMenu (G.menu a) c.raw c.smooth c.density c.smoothDensity
    ((R i.val).packet.commonBody ×ˢ ({(0:ℝ)} ×ˢ c.compactCenters))
    (G.compactAngle.prod (isCompact_singleton.prod c.compact))
    c.floor.choose c.floor.choose_spec.1 c.floor.choose_spec.2

private theorem registered_signed_grid_linear {T:Type*} [Fintype T]
    (U:Finset (Fin n→ℤ)) (c:(Fin n→ℤ)→X) (K:Set X) (ck:IsCompact K)
    (f:T→X→ℝ) (a:T→ℝ) (jac jac₁:ℝ) (con:∀t,Continuous (f t)) :
    jac*(∑m∈U,∑t:T,a t*f t (c m))-jac₁*(∫p in K,∑t:T,a t*f t p)=
      ∑t:T,a t*(jac*(∑m∈U,f t (c m))-jac₁*(∫p in K,f t p)) := by
  classical
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let μ:Measure K:=Measure.comap Subtype.val volume
  letI:IsFiniteMeasure μ:=by
    constructor
    rw [μ,Measure.comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  have integral:(∫p in K,∑t:T,a t*f t p)=∑t:T,a t*(∫p in K,f t p):=by
    rw [←integral_subtype_comap ck.measurableSet]
    change (∫p:K,∑t:T,a t*f t p.val ∂μ)=_
    rw [integral_finsetSum _ (fun t _=>by
      have hi:Integrable (fun p:K=>f t p.val) μ:=((con t).comp continuous_subtype_val).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
      exact hi.const_mul (a t))]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_const_mul,μ,integral_subtype_comap ck.measurableSet]
  rw [Finset.sum_comm,integral,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.mul_sum]
  ring

set_option maxHeartbeats 18000000 in
/-- Split the physical signed sum with the actual chart mask. The four
frozen lattice errors use the original finite Haar law. -/
theorem ReachedGaussianTarget.registered_signed_grid_difference
    (order p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (adm : E₀.admitsBand R order par x site.amplitude i a)
    (test : Fin n) (u v : X) (step : Pos) :
    let G := E₀.gaussian R order i
    let d := Real.sqrt (site.amplitude^x)
    let K := closedBall (R i.val).center (E₀.width i.val)
    let α₀ := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let row := H₁.coefficient R E₀ order 1 0 i a
    let V := fun s : Fin 4 => cutTranslatedPacketSlot (H₁.registeredSignedMenu R E₀ order i a)
      (maskedMomentSlot u v s) (site.amplitude^par.β)
    (∀ c ∈ K, 0 < E₀.actualStrength R order p C i a d c) →
    EqOn (H₁.registeredSignedGrid R E₀ order p C par band i a d step u v -
        finiteWidthMaskedSlot G a row α₀ u v d (site.amplitude^par.β))
      (fun z => ∑ s : Fin 4, d^(maskedMomentDegree s) *
        (maskedMomentMultiplier α₀ u v s z *
          frozenSourceGridError G.law₀ (V s) K (isCompact_closedBall _ _) step d z))
      (ball (R i.val).center (E₀.width i.val/2)) := by
  classical
  intro G d K α₀ row V floor z hz
  let packet := (R i.val).packet
  let ν := 2*par.β/x
  let ex := physical_band_radius par band
  let Q := powerGaussianFamily G ν ex.1 ex.2.1
  let unit := powerGaussianCoefficients G ν ex.1 ex.2.1 (E₀.unitPacket R order i a)
  let upg := powerGaussianCoefficients G ν ex.1 ex.2.1 row
  let α := E₀.amplitude R i
  let sm := ((E₀.amplitude_data R).1 i).1
  let e := site.chart (owner i.val)
  letI := G.law₀_finite
  letI : CompactSpace packet.commonBody := isCompact_iff_compactSpace.mp G.compactAngle
  let Θ := (l : Fin packet.count) → NativeMarkSource 96 (packet.arity l)
  let A := fun s : Fin 4 => d^(maskedMomentDegree s) * maskedMomentMultiplier α₀ u v s z
  let field := fun (s : Fin 4) (c : X) =>
    ∫ θ : packet.commonBody, V s ((θ.val,(d,c)),siteOffset d z c) ∂G.law₀
  let physical := fun (c : X) (θ : packet.commonBody) =>
    materialPlanHermitianRead Q a upg α sm u v d z (siteOffset d z c) θ
  let mean := fun c : X => ∫ θ : packet.commonBody, physical c θ ∂G.law₀
  have dd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  obtain ⟨track,cap⟩ := (E₀.admitsBand_iff R order par band site.positive i a).mp adm
  have legal : d ∈ Ioc (0:ℝ) (Q.plan a).cap := ⟨dd,cap⟩
  have into : K ⊆ (E₀.equation R i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have target : z ∈ e.target := (E₀.equation R i).inside (into (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz)))
  have ρ : Q.radius a d = site.amplitude^par.β := (ex.2.2 _ site.positive).1
  have smoothV (s : Fin 4) : ContDiff ℝ ∞ (V s) :=
    cutTranslatedPacketSlot_regular (H₁.registeredSignedMenu R E₀ order i a) test _ _
  have fieldCon (s : Fin 4) : Continuous (field s) := by
    let read := fun w : Θ × X => V s ((w.1,(d,w.2)),siteOffset d z w.2)
    have sr : ContDiff ℝ ∞ read := (smoothV s).comp (by dsimp [siteOffset]; fun_prop)
    exact (angularIntegral_smooth G.law₀ ((↑):packet.commonBody→Θ) continuous_subtype_val read sr).continuous
  have restore (c : X) : z - d • siteOffset d z c = c := by
    dsimp [siteOffset]
    rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]
    abel
  have table (c : X) (hc : c ∈ K) : mean c = ∑ s, A s * field s c := by
    let y := siteOffset d z c
    let profile := fun (s : Fin 4) (θ : packet.commonBody) => V s ((θ.val,(d,c)),y)
    have win : (d,c) ∈ upg.buffer :=
      (H₁.coefficient_material_slab R E₀ order 1 0 i a ν ex.2.1).buffer d
        (by rwa [abs_of_pos dd]) c hc
    have angular (θ : packet.commonBody) : physical c θ = ∑ s, A s * profile s θ := by
      have back : z - d • y = c := restore c
      have slots := materialPlanHermitianRead_slots Q a upg α sm test u v legal z y target
        (fun _ => by rwa [back]) θ
      dsimp only at slots
      change materialPlanHermitianRead Q a upg α sm u v d z y θ = _
      rw [slots]
      apply Finset.sum_congr rfl
      intro s _
      rw [ρ,back]
      exact (mul_assoc _ _ _).symm
    change (∫ θ : packet.commonBody, physical c θ ∂G.law₀) = _
    simp_rw [angular]
    rw [integral_finsetSum _ (fun s _ => by
      have cts : Continuous (profile s) := (smoothV s).continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
      exact (cts.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact).const_mul _)]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  let sites := physicalLatticeSites K (isCompact_closedBall _ _) step
  let loc := physicalLatticeSite (step:ℝ)
  let jac := ((step:ℝ)/d)^n
  have nonneg : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le dd.le) _
  have sampled : H₁.registeredSignedGrid R E₀ order p C par band i a d step u v z =
      jac * (∑ m ∈ sites, ∑ s, A s * field s (loc m)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hc : loc m ∈ K := (mem_physicalLatticeSites K (isCompact_closedBall _ _) step m).mp hm
    let c := loc m
    let y := siteOffset d z c
    let B := E₀.actualStrength R order p C i a d
    let coeff := H₁.densityRead R E₀ order 1 0 i a
    let U := E₀.chargedBandPrimary R order p C par band i a d jac c
    have hit : 0 < B c := floor c hc
    have back : z - d • y = c := restore c
    have readable (θ : packet.commonBody) : materialPlanHermitianRead Q a upg α sm u v d z y θ =
        coeff c * materialPlanHermitianRead Q a unit α sm u v d z y θ := by
      let mk := (Q.menu a).mark θ (d,z-d•y)
      let g := (materialAmplitudePrimary ((Q.plan a).family d (z-d•y)) α sm).chartMean e θ z u v
      change (coeff (z-d•y) * unit.density (θ.val,(d,z-d•y))) * mk.weight * g =
        coeff c * (unit.density (θ.val,(d,z-d•y)) * mk.weight * g)
      rw [back]
      ring
    change coeff c / B c * (∫ θ, U.chartMean e θ z u v ∂G.law₀) = _
    rw [← table _ hc]
    change _ = jac * (∫ θ : packet.commonBody, physical c θ ∂G.law₀)
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun θ => ?_)
    change _ * U.chartMean e θ z u v = jac * materialPlanHermitianRead Q a upg α sm u v d z y θ
    have eqn : U.chartMean e θ z u v = jac * reachedPositiveHermitianRead Q a unit B α sm u v d z y θ :=
      E₀.chargedBandPrimary_row R order p C par band i a d jac dd nonneg c (into hc) θ z u v
    rw [eqn,reachedPositiveHermitianRead_scale,back,max_eq_right hit.le,readable]
    field_simp [hit.ne'] <;> ring
  have outside (c : X) (hc : c ∉ K) : mean c = 0 := by
    have missed : (Q.radius a d) • siteOffset d z c ∉ tsupport (Q.menu a).cutoff := by
      intro live
      have offset : ‖d^ν • siteOffset d z c‖ ≤ materialCutoffBound G a :=
        materialCutoffBound_support G a _ live
      have centered := (H₁.coefficient_material_slab R E₀ order 1 0 i a ν ex.2.1).track d
        ⟨dd,track⟩ z (ball_subset_closedBall hz) _ offset d ⟨dd.le,le_rfl⟩
      rw [restore] at centered
      exact hc centered
    have none (θ : packet.commonBody) : physical c θ = 0 :=
      materialPlanHermitianRead_off Q a upg α sm test u v legal z _ target missed θ
    simp only [mean,none,integral_zero]
  have continuum : finiteWidthMaskedSlot G a row α₀ u v d (site.amplitude^par.β) z =
      (d^n)⁻¹ * (∫ c in K, ∑ s, A s * field s c) := by
    have powered := H₁.powered_mean_eq_slots R E₀ order 1 0 i a par band test u v site.positive adm hz
    let body := fun q : X × X =>
      ∫ θ, materialPlanHermitianRead Q a upg α sm u v d (q.1+d•q.2) q.2 θ ∂Q.law₀
    have slot (c : X) : c + d • siteOffset d z c = z := by
      simp only [siteOffset,smul_smul,mul_inv_cancel₀ dd.ne',one_smul]
      abel
    have shifted : bandHermitianMean G par band a row α sm u v d z =
        (d^n)⁻¹ • (∫ c : X, mean c) := by
      simpa only [bandHermitianMean,shiftedBanachSource,body,mean,physical,sub_add_cancel,slot]
        using shiftedBanachSource_original_volume body dd z
    refine Eq.trans powered.symm (Eq.trans shifted ?_)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero outside]
    exact congrArg ((d^n)⁻¹ * ·) (setIntegral_congr_fun (isCompact_closedBall _ _).measurableSet table)
  rw [Pi.sub_apply,sampled,continuum,registered_signed_grid_linear sites loc K
    (isCompact_closedBall _ _) field A jac ((d^n)⁻¹) fieldCon]
  exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _

#print axioms ReachedGaussianTarget.registered_signed_grid_difference


theorem registered_signed_mask_smooth (α:X→ℝ) (reg:ContDiff ℝ ∞ α) (u v:X) (i:Fin 4) :
    ContDiff ℝ ∞ (maskedMomentMultiplier α u v i) := by
  have df (w:X):ContDiff ℝ ∞ (fun x=>fderiv ℝ α x w):=
    (reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  fin_cases i <;> dsimp [maskedMomentMultiplier]
  · exact reg.pow 2
  · exact (contDiff_const.mul reg).mul (df u)
  · exact (contDiff_const.mul reg).mul (df v)
  · exact (df u).mul (df v)

theorem registered_signed_frozen_smooth {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω} (μ:Measure ↥Kθ) [IsFiniteMeasure μ]
    (angle:IsCompact Kθ) (V:((Ω×(ℝ×X))×X)→ℝ) (regular:ContDiff ℝ ∞ V)
    (K:Set X) (ck:IsCompact K) (step:{s:ℝ//0<s}) (d:ℝ) :
    ContDiff ℝ ∞ (frozenSourceGridError μ V K ck step d) := by
  classical
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp angle
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let μc:Measure K:=Measure.comap Subtype.val volume
  letI:IsFiniteMeasure μc:=by
    constructor
    rw [μc,Measure.comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  let G:=fun t:Ω×(X×X)=>V ((t.1,(d,t.2.1)),siteOffset d t.2.2 t.2.1)
  have sg:ContDiff ℝ ∞ G:=regular.comp (by dsimp [siteOffset];fun_prop)
  let H:=angularIntegral μ ((↑):Kθ→Ω) G
  have sh:ContDiff ℝ ∞ H:=angularIntegral_smooth μ _ continuous_subtype_val G sg
  let part:=fun c z:X=>H (c,z)
  have each(c:X):ContDiff ℝ ∞ (part c):=sh.comp (contDiff_const.prodMk contDiff_id)
  let total:=angularIntegral μc ((↑):K→X) H
  have st:ContDiff ℝ ∞ total:=angularIntegral_smooth μc _ continuous_subtype_val H sh
  let sites:=physicalLatticeSites K ck step
  let discrete:=fun z:X=>∑m∈sites,part (physicalLatticeSite (step:ℝ) m) z
  have sd:ContDiff ℝ ∞ discrete:=ContDiff.sum fun m _=>each _
  have eqn:frozenSourceGridError μ V K ck step d=(((step:ℝ)/d)^n) • discrete-(d^n)⁻¹ • total:=by
    funext z
    change _=_-((d^n)⁻¹*(∫c:K,H (c.val,z) ∂μc))
    rw [μc,integral_subtype_comap ck.measurableSet (fun c:X=>H (c,z))];rfl
  rw [eqn]
  exact (sd.const_smul _).sub (st.const_smul _)

set_option maxHeartbeats 20000000 in
/-- The signed return to one original room. The same grade-one density
pays the lattice error and the continuous Taylor error. No extra factor
of d is charged to this unscaled correction. -/
theorem ReachedGaussianTarget.registered_signed_grid_return
    (order p N q Ngrid : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate cap : ℝ) (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate cap)
    (test : Fin n) (u v : X) (w : Pos) (one : (w:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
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
      (d/(w:ℝ))^(maskedCutDerivativeCount s)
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
  let cut₁ := fun s => scaledMaskedMultiplier α (w:ℝ) u v s
  let f := fun s z => factor s • (cut₁ s z • field s z)
  let center := finiteWidthMaskedSlot G a row α u v d (site.amplitude^par.β)
  let discrete := H₁.registeredSignedGrid R E₀ order p C par band i a d step u v
  let poly := truncatedMaskedSlot G a row α u v (q+4) d
  have mk := E₀.selected_mask_prices R i w δ bumps within site.smallScale u v N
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
    have buy : factor s * (w:ℝ)^(maskedCutDerivativeCount s) = d^(maskedMomentDegree s) := by
      dsimp only [factor]
      rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne'),← pow_add,Nat.sub_add_cancel cnt]
    change d^(maskedMomentDegree s) * (maskedMomentMultiplier α u v s z * field s z) = f s z
    dsimp only [f,cut₁,scaledMaskedMultiplier,smul_eq_mul]
    rw [← buy]
    ring
  have physical : ContDiffOn ℝ N (center - poly) Z ∧ WeightedJetBound N w Z (center - poly) fee₂ :=
    H₁.paid_physical_position R E₀ order 1 0 i a cut par band rate cap positive early test u v
      N q w w one le_rfl bumps site.smallScale mass density joint mpos lawMass sheetMass paid gaussian
      site.amplitude site.positive adm
  have down := weighted_jet_scale_comparison (center - poly) Z w δ N physical.2
    (cap:=1) le_rfl (by rw [one_mul]; exact within)
  have part : JetBudget N δ Z Z (center - poly) fee₂ :=
    ⟨physical.1,by simpa only [one_pow,one_mul] using down⟩
  have sum := JetBudget.add isOpen_ball (Subset.rfl : Z ⊆ Z) grid.budget part
  rw [sub_add_sub_cancel] at sum
  exact sum

#print axioms ReachedGaussianTarget.registered_signed_grid_return

/-- Explicitly read every degree still present after the high-order
quadrature. Only degree zero is supplied by the leading observer. -/
theorem ReachedGaussianTarget.registered_signed_polynomial (order q : ℕ)
    (i : ↥E₀.labels) (p₀ p₁ : Fin n) (d : ℝ) (z : (E₀.equation R i).domain) :
    let G := E₀.gaussian R order i
    let e := site.chart (owner i.val)
    let α := materialChartPart e (E₀.amplitude R i)
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    let read := fun k => chartTensorField e (H₁.contribution R E₀ order 1 k 0 i).val z.val u v
    (∑ a, truncatedMaskedSlot G a (H₁.coefficient R E₀ order 1 0 i a) α u v q d z.val) -
      read 0 = ∑ k ∈ Finset.range q, d^(k+1) * read (k+1) := by
  intro G e α u v read
  let coeff := H₁.coefficient R E₀ order 1 0 i
  have each (k : ℕ) :
      (∑ a, originalMaskedCoefficient G a (coeff a) α u v k z.val) = read k :=
    (material_table_masked_coefficient G (E₀.energy R order i) coeff α p₀ p₁
      (H₁.thick R E₀ order 1 0 i) k z).trans (H₁.contribution_slot R E₀ order 1 k 0 i z p₀ p₁).symm
  have poly :
      (∑ a, truncatedMaskedSlot G a (coeff a) α u v q d z.val) =
        ∑ k ∈ Finset.range (q+1), d^k * read k := by
    simp_rw [truncatedMaskedSlot_coefficients]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum,each]
  change (∑ a, truncatedMaskedSlot G a (coeff a) α u v q d z.val) - read 0 = _
  rw [poly,Finset.sum_range_succ',pow_zero,one_mul]
  abel

#print axioms ReachedGaussianTarget.registered_signed_polynomial


set_option maxHeartbeats 20000000 in
/-- Pull the signed return from all purchased angular nodes back to the
original rooms. Outside the common amplitude support the complete block
vanishes, including the derivatives of the mask. -/
theorem ReachedGaussianTarget.registered_signed_observer
    (order p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) (u v : X) :
    let d := Real.sqrt (site.amplitude^x)
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let gain := fun i : I₀ => H₁.densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) /
      E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let signed := ∑ j : I₀, gain j • (atoms j.1 j.2).diagonal (frozen j.1 j.2) ob z
    let e := fun i : ↥E₀.labels => site.chart (owner i.val)
    let g := fun i => (e i : M → X) ∘ (ob.symm : X → M)
    let L₀ := fun i => fderiv ℝ (g i) z
    let angular := fun (i : ↥E₀.labels) l =>
      let U := frozen i l
      let y := g i z
      (atoms i l).diagonal U (e i) y (L₀ i u) (L₀ i v) -
        ∫ θ, U.chartMean (e i) θ y (L₀ i u) (L₀ i v) ∂(E₀.gaussian R order i).law₀
    (∀ i : ↥E₀.labels, ob.symm z ∈ tsupport (E₀.amplitude R i) →
      g i z ∈ ball (R i.val).center (E₀.width i.val/2)) ∧
    signed u v = ∑ i : ↥E₀.labels,
      if ob.symm z ∈ tsupport (E₀.amplitude R i) then
        (∑ l, gain ⟨i,l⟩ * angular i l) +
        ∑ a, H₁.registeredSignedGrid R E₀ order p C par band i a d step (L₀ i u) (L₀ i v) (g i z)
      else 0 := by
  classical
  intro d I₀ loc c gain frozen signed e g L₀ angular
  have inside (i : ↥E₀.labels) (live : ob.symm z ∈ tsupport (E₀.amplitude R i)) :
      ob.symm z ∈ (e i).source ∧ g i z ∈ ball (R i.val).center (E₀.width i.val/2) := by
    rw [((E₀.amplitude_data R).1 i).2.2.1] at live
    exact E₀.subordinate i live
  refine ⟨fun i live => (inside i live).2,?_⟩
  dsimp only [signed]
  rw [Fintype.sum_sigma]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases live : ob.symm z ∈ tsupport (E₀.amplitude R i)
  · rw [if_pos live]
    have own : e i ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
        (site.center (owner i.val)) site.scale
    let U := frozen i
    let Y₀ := g i z
    let b := L₀ i u
    let b' := L₀ i v
    let raw := fun l => ∫ θ, (U l).chartMean (e i) θ Y₀ b b' ∂(E₀.gaussian R order i).law₀
    have move (l) : (atoms i l).diagonal (U l) ob z u v = angular i l + raw l := by
      change _ = (atoms i l).diagonal (U l) (e i) Y₀ b b' - raw l + raw l
      rw [sub_add_cancel]
      let V := (atoms i l).positions (U l)
      simp only [OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      exact quarticPacketComponent_chart_transition (e i) ob own maximal
        (physicalHermitianMeanTensor (V.realPosition a) (V.imagPosition a)).val z u v hz (inside i live).1
    have reindex : (∑ l, gain ⟨i,l⟩ * raw l) =
        ∑ a, H₁.registeredSignedGrid R E₀ order p C par band i a d step b b' Y₀ := by
      let I := E₀.chargedGridIndex R i step
      let enum := (Fintype.equivFin I).symm
      let term := fun j : I =>
        let y := physicalLatticeSite (step:ℝ) j.2.val
        (H₁.densityRead R E₀ order 1 0 i j.1 y / E₀.actualStrength R order p C i j.1 d y) *
          ∫ θ, (E₀.chargedBandPrimary R order p C par band i j.1 d (((step:ℝ)/d)^n) y).chartMean
            (e i) θ Y₀ b b' ∂(E₀.gaussian R order i).law₀
      change (∑ l, term (enum l)) = _
      rw [enum.sum_comp]
      change (∑ j : Fin (R i.val).packet.count × ↥(physicalLatticeSites
        (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step), term j) = _
      rw [Fintype.sum_prod_type]
      simp only [term,Finset.sum_coe_sort,ReachedGaussianTarget.registeredSignedGrid,e]
    rw [← reindex,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    change gain ⟨i,l⟩ * (atoms i l).diagonal (U l) ob z u v = _
    rw [move,mul_add]
  · rw [if_neg live]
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
    apply Finset.sum_eq_zero
    intro l _
    have off (θ : (R i.val).packet.commonBody) : (frozen i l).chartMean ob θ z u v = 0 := by
      apply gone
      exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _)
        ((R i.val).packet.density _).property) (le_max_left _ _)
    rw [OriginalAngularAtoms.diagonal_eq_read]
    simp only [OriginalAngularAtoms.read, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, off, smul_zero, Finset.sum_const_zero, mul_zero]

#print axioms ReachedGaussianTarget.registered_signed_observer


set_option maxHeartbeats 13000000 in
/-- Charge each uncancelled positive Taylor degree at its actual width.
The first factor is d/w, regardless of the order of the lattice rule. -/
theorem ReachedGaussianTarget.registered_signed_tail_price
    (order q N : ℕ) (i : ↥E₀.labels)
    (count : ℕ) (counted : (R i.val).packet.count ≤ count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (p₀ p₁ : Fin n) (w : Pos) (one : (w:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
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
    let excess := fun z =>
      (∑ a, truncatedMaskedSlot G a (H₁.coefficient R E₀ order 1 0 i a) α u v q d z) - read 0 z
    G.law₀.real univ ≤ mass → (∀ a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ a, WeightedJetBound (N+q) w O (H₁.densityRead R E₀ order 1 0 i a) density) →
    (∀ U ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice (N+q) w U joint) →
    JetBudget N w O O excess (∑ k ∈ Finset.range q, |(d/(w:ℝ))^(k+1)| * cost (k+1)) := by
  intro e G O α u v amp mask cost read excess law sheets weights prices
  have op : IsOpen O := (E₀.equation R i).openDomain
  let part := fun (k : ℕ) z => d^(k+1) * read (k+1) z
  have each (k : ℕ) (hk : k ∈ Finset.range q) :
      JetBudget N w O O (part k) (|(d/(w:ℝ))^(k+1)| * cost (k+1)) := by
    have need : N+(k+1) ≤ N+q := by
      have low := Finset.mem_range.mp hk
      omega
    have shorter (a) : WeightedJetBound (N+(k+1)) w O
        (H₁.densityRead R E₀ order 1 0 i a) density :=
      ⟨(weights a).1,fun j hj => (weights a).2 j (hj.trans need)⟩
    have raw : ∀ U ⊆ (R i.val).packet.window,
        (R i.val).packet.JointCoefficientPrice (N+(k+1)) w U joint := by
      intro U hU label size orig same l
      have h := prices U hU label size orig same l
      exact ⟨h.1,fun j hj => h.2 j (hj.trans need)⟩
    have base := H₁.paid_contribution_slot R E₀ order 1 (k+1) 0 i count counted cut rate value
      positive early p₀ p₁ N w w le_rfl one O op Subset.rfl mass density joint mask mpos
      law sheets shorter raw (E₀.selected_mask_prices R i w w bumps le_rfl site.smallScale u v N)
    have same : part k = ((d/(w:ℝ))^(k+1)) • (fun z => (w:ℝ)^(k+1) * read (k+1) z) := by
      funext z
      dsimp only [part,Pi.smul_apply,smul_eq_mul]
      rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
    rw [same]
    exact JetBudget.const_smul op Subset.rfl _ base
  have same : EqOn excess (fun z => ∑ k ∈ Finset.range q, part k z) O :=
    fun z hz => H₁.registered_signed_polynomial R E₀ order q i p₀ p₁ d ⟨z,hz⟩
  refine ⟨(ContDiffOn.sum (s:=Finset.range q) (fun k hk => (each k hk).1)).congr same,
    Finset.sum_nonneg (fun k hk => (each k hk).2.1), ?_⟩
  intro l hl z hz
  rw [((same.eventuallyEq_of_mem (op.mem_nhds hz)).iteratedFDeriv ℝ l).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun k hk =>
      ((each k hk).1.contDiffAt (op.mem_nhds hz)).of_le (by exact_mod_cast hl))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le l)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => (each k hk).2.2 l hl z hz

#print axioms ReachedGaussianTarget.registered_signed_tail_price


variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

variable (Hᵣ : ReachedGaussianTarget Rᵣ Eᵣ)

/-- Each signed angular jet uses the same radial packet and finite
Haar law. The original positive strength cancels exactly. -/
theorem ReachedGaussianTarget.registered_signed_radial_price
    (order p:ℕ) (C:ℝ) (i:↥Eᵣ.labels) (a:Fin (Rᵣ i.val).packet.count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds (Rᵣ i.val).packet.samplingRadius rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:Eᵣ.admitsBand Rᵣ order par x h i a) (test:Fin n) (u v:X)
    (degree slots N:ℕ) (cost coord:ℝ) (paid:∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    (rule:RadialFixedMomentPacket arity degree slots)
    (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1) (space:ℝ) (snn:0≤space) :
    let P:=(Rᵣ i.val).packet
    let read:=radialMomentCommonRead P.sheet P.arity arity selected
    let d:=Real.sqrt (h^x)
    let ν:=2*par.β/x
    let strength:=Eᵣ.actualStrength Rᵣ order p C i a d
    let amplitude:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let μ:=radialMomentHaar arity
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
    let B:=∑s:Fin 4,2^N*mask*(∑k:Fin (N+1),|per s k.val|)
    ∀ c ∈ (Eᵣ.equation Rᵣ i).domain, 0 < strength c →
      ∀ y : X, c+d • y ∈ (site.chart (owner i.val)).target →
      let U := Eᵣ.chargedBandPrimary Rᵣ order p C par band i a d space c
      let e := site.chart (owner i.val)
      let Q := Eᵣ.radialSiteMomentAtoms Rᵣ order i arity selected rule
      let err := fun z => Q.diagonal U e z u v - ∫ θ : P.commonBody,
        U.chartMean e θ z u v ∂(Eᵣ.gaussian Rᵣ order i).law₀
      let gain := Hᵣ.densityRead Rᵣ Eᵣ order 1 0 i a c
      ∀ k ≤ N, (h^x)^k * ‖(gain / strength c) • iteratedFDeriv ℝ k err (c+d • y)‖ ≤
        d^k * (space * |gain| * B * P.samplingRadius^(degree+1) * Real.exp (-(rate/2)*‖y‖^2)) := by
  intro P read d ν strength amplitude mask μ per B c hc pos y target U e Q err gain k hk
  let f := fun z : X => rule.atoms.read (fun θ => U.chartMean e (read θ) z u v) -
    ∫ θ : P.commonBody, U.chartMean e θ z u v ∂(Eᵣ.gaussian Rᵣ order i).law₀
  have same : err = f := by
    funext z
    dsimp only [err,f]
    rw [Q.diagonal_eq_read]
    simp only [OriginalAngularAtoms.read, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply] <;> rfl
  have hit : (h^x)^k * ‖iteratedFDeriv ℝ k f (c+d • y)‖ ≤
      d^k * (space * max 0 (strength c) * B * P.samplingRadius^(degree+1) * Real.exp (-(rate/2)*‖y‖^2)) :=
    Eᵣ.charged_site_radial_moment_error Rᵣ order p C i a cut rate value positive early arity selected
      par band hp admitted test u v degree slots N cost coord paid one forward backward rule w within
      bumps siteSmall space snn c hc y target k hk
  rw [same, norm_smul,Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hit (div_nonneg (abs_nonneg gain) pos.le)).trans
  rw [max_eq_right pos.le]
  exact le_of_eq (by field_simp [pos.ne'] <;> ring)

#print axioms ReachedGaussianTarget.registered_signed_radial_price

end SignedGridReturn

section SignedMaterialColumns

open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

theorem signedObserverAtlas (i : L) :
    site.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
  nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale

private theorem signedTensorRegular {I : Type*} [Fintype I] (c : ℝ)
    (fields : I → SymmetricTensorSection (I:=IM) (M:=M)) (ob : OpenPartialHomeomorph M X)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensorField ob (fields i).val) ob.target) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialTensorSum c fields).val) ob.target :=
  ((ContDiffOn.sum (s:=Finset.univ) (fun i _ => smooth i)).const_smul c).congr
    (fun y _ => gaugeTensorSumChart c fields ob y)

variable (H₁ : ReachedGaussianTarget R E₀)

private def ReachedGaussianTarget.signedStep (order k : ℕ)
    (earlier : (m : ℕ) → m < k → ReachedGaussianTarget R E₀) :
    ReachedGaussianTarget R E₀ :=
  if hk : k = 0 then H₁ else
    let lower := fun j : Fin k => k-(j.val+1)
    let prev := fun j : Fin k => earlier (lower j) (by dsimp only [lower]; have := j.isLt; omega)
    let terms := fun j : Fin k => (prev j).totalCoefficient R E₀ order 1 (j.val+1) 0
    E₀.readTarget R (materialTensorSum (-1) terms) (fun e atlas =>
      signedTensorRegular (-1) terms e
        (fun j => (prev j).total_regular R E₀ order 1 (j.val+1) 0 e atlas))

/-- A signed column always uses zero broad offset. Every positive degree
is subtracted in the next intrinsic target before taking any room read. -/
def ReachedGaussianTarget.registeredSignedStage (order k : ℕ) : ReachedGaussianTarget R E₀ :=
  Nat.strongRecOn k (H₁.signedStep R E₀ order)

theorem ReachedGaussianTarget.registered_signed_zero (order : ℕ) :
    H₁.registeredSignedStage R E₀ order 0 = H₁ := by
  rw [ReachedGaussianTarget.registeredSignedStage,Nat.strongRecOn_eq]
  simp only [ReachedGaussianTarget.signedStep,dif_pos rfl]

theorem ReachedGaussianTarget.registered_signed_succ (order k : ℕ) :
    let stages := H₁.registeredSignedStage R E₀ order
    (stages (k+1)).tensorField = materialTensorSum (-1) (fun j : Fin (k+1) =>
      (stages (k+1-(j.val+1))).totalCoefficient R E₀ order 1 (j.val+1) 0) := by
  intro stages
  change (Nat.strongRecOn (k+1) (H₁.signedStep R E₀ order)).tensorField = _
  rw [Nat.strongRecOn_eq]
  simp only [ReachedGaussianTarget.signedStep,Nat.succ_ne_zero,dif_neg,ReachedGaussianPartition.readTarget] <;> rfl

theorem ReachedGaussianTarget.registered_signed_degree (order:ℕ) :
    let stages:=H₁.registeredSignedStage R E₀ order
    ∃P:ℕ→↥E₀.labels→QuarticMeanField n M,
      (∀k i,tsupport (P k i).field⊆tsupport (E₀.amplitude R i)) ∧
      (∀k,E₀.PlacedMaterialGerms R order 1 0 (stages k).tensorField (P k)) ∧
      ∀ (k:ℕ) (o:L),
        let ob:=site.chart o
        let read:=fun (T:TensorSection (I:=IM) (M:=M)) (z:X)=>
          integerFeedbackStressRead tensor (chartTensorField ob T z)
        let strain:=linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (P k)).field
        let diagonal:=fun z=>∑l:Fin (k+1),∑i:↥E₀.labels,read
          ((stages (k-l.val)).contribution R E₀ order 1 l.val 0 i).val z
        let lhs:=fun z=>read strain z+diagonal z
        let rhs:=fun z=>if k=0 then read H₁.tensorField.val z else 0
        EqOn lhs rhs ob.target ∧ ∀m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs ob.target)
          (iteratedFDerivWithin ℝ m rhs ob.target) ob.target := by
  classical
  intro stages
  choose P support germs field using fun k=>E₀.place_common_tensor_with_germs R order 1 0 (stages k).tensorField ((stages k).chart_regular R E₀)
  refine ⟨P,support,germs,?_⟩
  intro k o ob read strain diagonal lhs rhs
  have eqn:EqOn lhs rhs ob.target:=by
    intro z hz
    let F:=fun j l=>∑i:↥E₀.labels,read ((stages j).contribution R E₀ order 1 l 0 i).val z
    have place:read strain z+F k 0=read (stages k).tensorField.val z:=by
      have placed:=((field k) tensor ob (signedObserverAtlas (site:=site) o)).1 hz
      apply eq_of_sub_eq_zero
      have sub:read (stages k).tensorField.val z-read strain z=F k 0:=by
        apply placed.trans
        exact Finset.sum_congr rfl (fun i _=>((stages k).degree_zero_in_observer R E₀ order 1 0 i o hz).symm)
      rw [←sub]
      abel
    change read strain z+(∑l:Fin (k+1),F (k-l.val) l.val)=if k=0 then read H₁.tensorField.val z else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    rw [←add_assoc,place]
    cases k with
    | zero =>
      simp [stages,H₁.registered_signed_zero R E₀ order]
    | succ k =>
      have target:read (stages (k+1)).tensorField.val z=
          -(∑l:Fin (k+1),F (k+1-(l.val+1)) (l.val+1)):=by
        dsimp only [stages,read]
        rw [H₁.registered_signed_succ R E₀ order k,gaugeTensorSumChart]
        simp only [ReachedGaussianTarget.totalCoefficient,gaugeTensorSumChart,
          neg_one_smul,one_smul,map_neg,map_sum,F,read,stages]
      rw [target]
      simp
  exact ⟨eqn,fun m=>eqn.iteratedFDerivWithin (𝕜:=ℝ) m⟩

def registeredSignedMeanScale (b:ℝ) (P:QuarticMeanField n M) : QuarticMeanField n M :=
  ⟨b • P.field,P.smooth.const_smul b⟩

theorem signed_scaled_strain (b:ℝ) (P:QuarticMeanField n M)
    (ob:OpenPartialHomeomorph M X) (z:X) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (registeredSignedMeanScale b P).field) z=
      b • chartTensorField ob (linearStrain (I:=IM) site.σ site.reference P.field) z := by
  let x:=ob.symm z
  have vel:actualVelocity (I:=IM) (registeredSignedMeanScale b P).field x=
      b • actualVelocity (I:=IM) P.field x:=
    const_smul_mfderiv (P.smooth.mdifferentiable (by simp) x) b
  ext u v
  change site.σ⁻¹*(inner ℝ _ (actualVelocity (I:=IM) (registeredSignedMeanScale b P).field x
    (inverseChartTangent ob z v)) + inner ℝ (actualVelocity (I:=IM) (registeredSignedMeanScale b P).field x
    (inverseChartTangent ob z u)) _)=b*(_*(_+_))
  rw [vel]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem signed_strain_symmetric (P:QuarticMeanField n M)
    (ob:OpenPartialHomeomorph M X) (z u v:X) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference P.field) z u v=
      chartTensorField ob (linearStrain (I:=IM) site.σ site.reference P.field) z v u := by
  let a:=actualVelocity (I:=IM) site.reference (ob.symm z)
  let b:=actualVelocity (I:=IM) P.field (ob.symm z)
  let s:=inverseChartTangent ob z u
  let t:=inverseChartTangent ob z v
  change site.σ⁻¹*(inner ℝ (a s) (b t)+inner ℝ (b s) (a t))=
    site.σ⁻¹*(inner ℝ (a t) (b s)+inner ℝ (b t) (a s))
  rw [real_inner_comm (a t) (b s),real_inner_comm (b t) (a s),add_comm (inner ℝ (b s) (a t))]

private theorem signed_stress_injective (tensor:S≃ₗ[ℝ]SymmetricSquare X)
    {A B:ChartForm X} (a:∀u v,A u v=A v u) (b:∀u v,B u v=B v u)
    (same:integerFeedbackStressRead tensor A=integerFeedbackStressRead tensor B) : A=B := by
  ext u v
  have h:=congrArg (fun c:StrongDual ℝ S=>c (tensor.symm (symmetricSquareProduct X u v))) same
  simp only [integerFeedbackStressRead_product,a v u,b v u] at h
  linarith

theorem ReachedGaussianTarget.registered_signed_triangle (order p:ℕ) :
    let stages:=H₁.registeredSignedStage R E₀ order
    ∃P:Fin (p+1)→↥E₀.labels→QuarticMeanField n M,
      (∀j i,tsupport (P j i).field⊆tsupport (E₀.amplitude R i)) ∧
      (∀j,E₀.PlacedMaterialGerms R order 1 0 (stages j.val).tensorField (P j)) ∧
      ∀ (d:ℝ) (o:L),
        let ob:=site.chart o
        let means:=fun j:Fin (p+1)=>registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j))
        let target:=chartTensorField ob H₁.tensorField.val
        let strain:=chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (finiteNormalMean Finset.univ means).field)
        let tri:=fun z=>∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
          ∑i:↥E₀.labels,chartTensorField ob ((stages j.val).contribution R E₀ order 1 l 0 i).val z
        EqOn (target-strain) tri ob.target ∧ ∀k:ℕ,EqOn (iteratedFDerivWithin ℝ k (target-strain) ob.target)
          (iteratedFDerivWithin ℝ k tri ob.target) ob.target := by
  classical
  intro stages
  obtain ⟨P,support,germs,placed⟩:=H₁.registered_signed_degree R E₀ order
  refine ⟨fun j=>P j.val,fun j=>support j.val,fun j=>germs j.val,?_⟩
  intro d o ob means target strain tri
  have equal:EqOn (target-strain) tri ob.target:=by
    intro z hz
    let T:=target z
    let U:=fun k:ℕ=>finiteNormalMean Finset.univ (P k)
    let S₁:=fun k:ℕ=>chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (U k).field) z
    let F:=fun (j l:ℕ)=>∑i:↥E₀.labels,chartTensorField ob
      ((stages j).contribution R E₀ order 1 l 0 i).val z
    have diag (k:ℕ):S₁ k+(∑l:Fin (k+1),F (k-l.val) l.val)=if k=0 then T else 0:=by
      apply signed_stress_injective tensor
      · intro u v
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
        rw [signed_strain_symmetric (site:=site) (U k) ob z u v]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        simp only [F,ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl (fun i _=>(((stages (k-l.val)).contribution R E₀ order 1 l.val 0 i).property _).eq (inverseChartTangent ob z u) (inverseChartTangent ob z v))
      · intro u v
        split_ifs
        · exact (H₁.tensorField.property _).eq _ _
        · rfl
      · have law:=(placed k o).1 hz
        by_cases hk:k=0
        · simpa only [map_add,map_sum,F,S₁,U,T,stages,if_pos hk,Function.comp_apply] using law
        · simpa only [map_add,map_sum,map_zero,F,S₁,U,T,stages,if_neg hk,Function.comp_apply] using law
    have total:strain z=∑k:Fin (p+1),d^k.val • S₁ k.val:=by
      ext u v
      have law:=(finite_normal_mean_strain Finset.univ means site.reference site.σ).2
        (ob.symm z) (inverseChartTangent ob z u) (inverseChartTangent ob z v)
      apply law.trans
      simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun b:ChartForm X=>b u v) (signed_scaled_strain (site:=site)
        (d^k.val) (U k.val) ob z)
    have triangle:tri z=∑k:Fin (p+1),d^k.val • ∑l:Fin (k.val+1),F (k.val-l.val) l.val:=by
      let f:=fun j l:ℕ=>d^(j+l) • F j l
      calc
        _=∑j:Fin (p+1),∑l:Fin (p-j.val+1),f j.val l.val:=by
          apply Finset.sum_congr rfl
          intro j _
          rw [Fin.sum_univ_eq_sum_range,Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro l _
          simp only [f,pow_add,smul_smul]
        _=∑k:Fin (p+1),∑l:Fin (k.val+1),f (k.val-l.val) l.val:=material_triangle_by_degree p f
        _=_:=by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro l _
          have eqn:k.val-l.val+l.val=k.val:=Nat.sub_add_cancel (by have :=l.isLt; omega)
          simp only [f,eqn]
    change target z-strain z=_
    apply sub_eq_iff_eq_add.mpr
    rw [total,triangle,←Finset.sum_add_distrib]
    have paid:∀k:Fin (p+1),d^k.val • (∑l:Fin (k.val+1),F (k.val-l.val) l.val)+d^k.val • S₁ k.val=
        (if k.val=0 then T else 0):=by
      intro k
      rw [←smul_add,add_comm,diag]
      by_cases zero:k.val=0 <;> simp [zero]
    simp only [paid]
    rw [Fin.sum_univ_succ]
    simp [T]
  exact ⟨equal,fun k=>equal.iteratedFDerivWithin (𝕜:=ℝ) k⟩


/-- One column is one spatial sheet with all its original positive
angular masses. No gain is baked into either position. -/
def OriginalAngularAtoms.signedColumnTensor {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F : GlobalSamplingPrimary Θ n M) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  let G := Q.positions F
  materialTensorSum 1 (fun a : Fin Q.count =>
    physicalHermitianMeanTensor (G.realPosition a) (G.imagPosition a))

theorem signedColumnRead {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M X) :
    chartTensorField ob (registeredGaugeDelta (Q.signedColumnTensor F) (Q.signedColumnTensor G)).val =
      Q.diagonal F ob - Q.diagonal G ob := by
  change chartTensorField ob ((Q.signedColumnTensor F).val - (Q.signedColumnTensor G).val) = _
  rw [chartTensorField_sub]
  funext z
  simp only [Pi.sub_apply,OriginalAngularAtoms.signedColumnTensor,gaugeTensorSumChart,one_smul,
    OriginalAngularAtoms.diagonal,GlobalSamplingPrimary.chartMean]

def ReachedGaussianPartition.registeredSignedColumn {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M) :
    ReachedGaussianTarget R E₀ :=
  E₀.readTarget R (registeredGaugeDelta (Q.signedColumnTensor F) (Q.signedColumnTensor G)) (by
    intro ob atlas
    rw [signedColumnRead]
    exact (Q.diagonal_smooth F ob atlas).sub (Q.diagonal_smooth G ob atlas))

theorem ReachedGaussianPartition.registered_signed_column_read
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M X) :
    chartTensorField ob (E₀.registeredSignedColumn R Q F G).tensorField.val =
      Q.diagonal F ob - Q.diagonal G ob := signedColumnRead Q F G ob

theorem signedFeedbackIdentity {I : Type*} [Fintype I] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (p : ℕ) (d : ℝ) (density : I → ℕ → I → ℝ)
    (B u : I → ℝ) (prior measured normal : I → V) (polynomial : I → ℕ → V)
    (feedback : (∑ j, u j • measured j) = (∑ j, prior j) +
      ∑ j, u j • (measured j - prior j -
        ∑ i, (registeredSignedResponse p d density i j / B i) • prior i))
    (placement : ∀ j, prior j - measured j - normal j =
      ∑ m : Fin (p+1), d^m.val • polynomial j m.val) :
    ((∑ j, u j • measured j) - (∑ j, prior j)) + (∑ j, u j • normal j) =
      ∑ j, u j • ∑ m : Fin (p+1), d^m.val •
        ((∑ i, (density j m.val i / B i) • prior i) - polynomial j m.val) := by
  rw [feedback,add_sub_cancel_left,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have column :
      (∑ i, (registeredSignedResponse p d density i j / B i) • prior i) =
        -(∑ m : Fin (p+1), d^m.val • ∑ i, (density j m.val i / B i) • prior i) := by
    simp only [registeredSignedResponse,neg_div,neg_smul,Finset.sum_div,Finset.sum_smul,
      Finset.smul_sum,smul_smul,mul_div_assoc,Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [← smul_add,column]
  apply congrArg (fun x : V => u j • x)
  simp only [smul_sub,Finset.sum_sub_distrib]
  rw [← placement j]
  abel

theorem signedNormalRead {I : Type*} [Fintype I]
    (u : I → ℝ) (V : I → QuarticMeanField n M) (ob : OpenPartialHomeomorph M X) (z : X) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
      (finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (V j))).field) z =
      ∑ j, u j • chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (V j).field) z := by
  ext a b
  have law := (finite_normal_mean_strain Finset.univ (fun j => registeredSignedMeanScale (u j) (V j))
    site.reference site.σ).2 (ob.symm z) (inverseChartTangent ob z a) (inverseChartTangent ob z b)
  apply law.trans
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun f : ChartForm X => f a b) (signed_scaled_strain (site:=site) (u j) (V j) ob z)

private theorem registered_signed_variation {I : Type*} [Fintype I] (y w : I → ℝ)
    (minimizes : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      (∑ i, (y i)^2) ≤ ∑ i, (y i - t*w i)^2) :
    ∑ i, y i * w i ≤ 0 := by
  by_contra! pos
  let c := ∑ i, y i * w i
  let «D» := ∑ i, (w i)^2
  have hp : 0 < c := pos
  have nD : 0 ≤ «D» := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let t := min 1 (c/(«D»+1))
  have p : 0 < t := lt_min one_pos (div_pos hp (by linarith only [nD]))
  have bound : t * «D» ≤ c := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) p.le).trans ?_
    exact (le_div_iff₀ (by linarith only [nD] : 0 < «D»+1)).mp (min_le_right _ _)
  have strict : t^2 * «D» < 2 * t * c := by
    have u : t * «D» < 2*c := by linarith only [hp,bound]
    exact (show t^2 * «D» = t*(t*«D») by ring).trans_lt
      ((mul_lt_mul_of_pos_left u p).trans_eq (by ring))
  have eq : (∑ i, (y i - t*w i)^2) =
      (∑ i, (y i)^2) - 2*t*c + t^2*«D» := by
    dsimp only [c,«D»]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have low := minimizes t ⟨p.le,min_le_left _ _⟩
  rw [eq] at low
  linarith only [low,strict]

/-- On the actual finite sheet space we can test the transpose on just
one vector if the simultaneous bounded balance fails. -/
def RegisteredSignedSeparator {I : Type*} [Fintype I]
    (A : I → I → ℝ) (b : I → ℝ) (radius : ℝ) : Prop :=
  ∃ y : I → ℝ, radius * ∑ j, |∑ i, y i * A i j| < ∑ i, y i * b i

private theorem registered_signed_adjoint {I : Type*} [Fintype I] (A : I → I → ℝ)
    (x y : I → ℝ) :
    (∑ i, y i * (∑ j, A i j * x j)) = ∑ j, (∑ i, y i * A i j) * x j := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
/-- Minimize the squared residual on the closed cube. At a nonzero
minimum its own residual strictly separates the right hand side from
every allowed update. No invertibility condition on the matrix is used. -/
theorem registered_signed_box {I : Type*} [Fintype I] (A : I → I → ℝ)
    (b : I → ℝ) {radius : ℝ} (nn : 0 ≤ radius) :
    (∃ x : I → ℝ, (∀ j, |x j| ≤ radius) ∧ (∀ i, ∑ j, A i j * x j = b i)) ∨
      RegisteredSignedSeparator A b radius := by
  classical
  let «D» := Icc (fun _ : I => -radius) (fun _ : I => radius)
  let L := fun (v : I → ℝ) i => ∑ j, A i j * v j
  let f := fun v : I → ℝ => ∑ i, (b i - L v i)^2
  have cp : IsCompact «D» := isCompact_Icc
  have ne : «D».Nonempty := ⟨0,fun _ => neg_nonpos.mpr nn,fun _ => nn⟩
  have cont : Continuous f := by
    exact continuous_finset_sum _ fun i _ => (continuous_const.sub
      (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))).pow 2
  obtain ⟨x,hx,low⟩ := cp.exists_isMinOn ne cont.continuousOn
  by_cases ok : ∀ i, L x i = b i
  · exact Or.inl ⟨x,fun j => abs_le.mpr ⟨hx.1 j,hx.2 j⟩,ok⟩
  right
  let y := fun i => b i - L x i
  let c := fun j => ∑ i, y i * A i j
  let v := fun j => if c j < 0 then -radius else radius
  have hv : v ∈ «D» := by
    have h := neg_le_self nn
    constructor <;> intro j <;> dsimp only [v] <;> split <;> first | exact le_rfl | exact h
  let w := fun i => L v i - L x i
  have descent : (∑ i, y i * w i) ≤ 0 := by
    apply registered_signed_variation
    intro t ht
    let u := fun j => (1-t)*x j + t*v j
    have stay : u ∈ «D» := by
      have left := sub_nonneg.mpr ht.2
      constructor
      · intro j
        exact (show -radius = (1-t)*(-radius)+t*(-radius) by ring).trans_le
          (add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) left)
            (mul_le_mul_of_nonneg_left (hv.1 j) ht.1))
      · intro j
        exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) left)
          (mul_le_mul_of_nonneg_left (hv.2 j) ht.1)).trans_eq (by ring)
    refine (show f x ≤ f u from low stay).trans_eq ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    have line : L u i = (1-t)*L x i + t*L v i := by
      dsimp only [L,u]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (b i-L u i)^2 = _
    rw [line]
    dsimp only [y,w]
    ring
  have maxEq : (∑ i, y i * L v i) = radius * ∑ j, |c j| := by
    rw [show (∑ i, y i * L v i) = _ from registered_signed_adjoint A v y,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    change c j * v j = _
    dsimp only [v]
    split
    · rename_i h
      rw [abs_of_neg h]
      ring
    · rename_i h
      rw [abs_of_nonneg (not_lt.mp h),mul_comm]
  have smaller : (∑ i, y i * L v i) ≤ ∑ i, y i * L x i := by
    simp only [w,mul_sub,Finset.sum_sub_distrib] at descent
    exact sub_nonpos.mp descent
  have strict : 0 < ∑ i, (y i)^2 := by
    obtain ⟨i,hi⟩ := not_forall.mp ok
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))⟩
  refine ⟨y,maxEq.symm.trans_lt (smaller.trans_lt ?_)⟩
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  refine strict.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  dsimp only [y]
  ring

/-- The two outputs cannot both occur. -/
theorem registered_signed_box_exclusive {I : Type*} [Fintype I] (A : I → I → ℝ)
    (b : I → ℝ) {radius : ℝ} (x : I → ℝ) (small : ∀ j, |x j| ≤ radius)
    (solves : ∀ i, ∑ j, A i j * x j = b i) : ¬ RegisteredSignedSeparator A b radius := by
  rintro ⟨y,hy⟩
  refine hy.not_ge ?_
  simp_rw [← solves]
  rw [registered_signed_adjoint,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (small j) (abs_nonneg _)

#print axioms registered_signed_box
#print axioms registered_signed_box_exclusive

set_option maxHeartbeats 4000000 in
/-- Keep the signed diagonal and the signed row sum. Only the other
entries are charged separately in the estimate for the transpose. -/
theorem registered_signed_dominance {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → ℝ) (R : I → I → ℝ) {ρ : ℝ} (nn : 0 ≤ ρ)
    (rows : ∀ i, |∑ j, R i j| + ρ * (∑ j ∈ Finset.univ.erase i, |R i j|) ≤
      ρ * |B i + R i i|) :
    ¬ RegisteredSignedSeparator (fun i j => (if j = i then B i else 0) + R i j)
      (fun i => -(∑ j, R i j)) ρ := by
  rintro ⟨y,sep⟩
  refine sep.not_ge ?_
  let A := fun i j => (if j = i then B i else 0) + R i j
  let off := fun i j => if j = i then (0:ℝ) else y i * R i j
  have cost (i : I) : (∑ j, |off i j|) =
      |y i| * ∑ j ∈ Finset.univ.erase i, |R i j| := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => |off i j|) (Finset.mem_univ i),
      show |off i i| = 0 by simp [off],zero_add,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [show off i j = y i * R i j from if_neg (Finset.mem_erase.mp hj).1,abs_mul]
  have col (j : I) : |y j| * |B j + R j j| ≤
      |∑ i, y i * A i j| + ∑ i, |off i j| := by
    have entry (i : I) : y i * A i j =
        (if i = j then y i * (B i + R i i) else 0) + off i j := by
      by_cases h : i = j
      · subst i
        simp [A,off]
      · simp [A,off,h,Ne.symm h]
    have splitCol : (∑ i, y i * A i j) = y j * (B j + R j j) + ∑ i, off i j := by
      simp_rw [entry]
      rw [Finset.sum_add_distrib,Fintype.sum_ite_eq']
    have read : y j * (B j + R j j) = (∑ i, y i * A i j) - ∑ i, off i j := by
      rw [splitCol,add_sub_cancel_right]
    rw [← abs_mul,read]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have row (i : I) : y i * (-(∑ j, R i j)) + ρ * (∑ j, |off i j|) ≤
      ρ * |∑ k, y k * A k i| + ρ * (∑ k, |off k i|) := by
    rw [← mul_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (col i) nn)
    refine le_trans (add_le_add (le_abs_self _) le_rfl) ?_
    rw [abs_mul,abs_neg,cost]
    calc
      _ = |y i| * (|∑ j, R i j| + ρ * ∑ j ∈ Finset.univ.erase i, |R i j|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (rows i) (abs_nonneg (y i))).trans_eq
        (mul_left_comm _ _ _)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [Finset.sum_comm (f := fun i j => |off i j|)] at total
  exact le_of_add_le_add_right total

#print axioms registered_signed_dominance

/-- The matrix acts on the deviations of the weights from one. The right
hand side retains the sign of each total sheet response. -/
theorem registered_signed_bounded_balance {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → ℝ) (R : I → I → ℝ) {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2) :
    let ρ := η/(1-η)
    (∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ ρ) ∧ (∀ i, u i ≤ 2) ∧
      ∀ i, u i * B i = B i - ∑ j, u j * R i j) ∨
    RegisteredSignedSeparator (fun i j => (if j = i then B i else 0) + R i j)
      (fun i => -(∑ j, R i j)) ρ := by
  intro ρ
  have den : 0 < 1-η := by linarith only [small]
  have lt : ρ < 1 := (div_lt_one den).mpr (by linarith only [small])
  let A := fun i j => (if j = i then B i else 0) + R i j
  let b := fun i => -(∑ j, R i j)
  rcases registered_signed_box A b (div_nonneg nn den.le) with ⟨x,box,solve⟩ | sep
  · left
    let u := fun i => 1 + x i
    have close (i : I) : |u i - 1| ≤ ρ := by simpa only [u,add_sub_cancel_left] using box i
    refine ⟨u,fun i => ?_,close,fun i => ?_,?_⟩
    · linarith only [(abs_le.mp (close i)).1,lt]
    · linarith only [(abs_le.mp (close i)).2,lt]
    intro i
    have diag : (∑ j, A i j * x j) = B i*x i + ∑ j, R i j*x j := by
      simp only [A,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Fintype.sum_ite_eq']
    have shift : (∑ j, u j * R i j) = (∑ j, R i j) + ∑ j, R i j*x j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [u]; ring
    have eq : B i*x i + ∑ j, R i j*x j = -(∑ j, R i j) := diag.symm.trans (solve i)
    rw [shift]
    dsimp only [u]
    linarith only [eq]
  · exact Or.inr sep

#print axioms registered_signed_bounded_balance

private theorem signedSheetStrength (order p : ℕ) (C d₀ : ℝ) (step : Pos)
    (floor : ∀ i a (z : (E₀.equation R i).domain),
      0 < E₀.actualStrength R order p C i a d₀ z.val) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d₀ (c i)
    ∀ i : I₀, 0 < B i := by
  intro I₀ loc c B i
  have hit : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  exact floor i.1 (loc i).1 ⟨c i,hit⟩

set_option maxHeartbeats 30000000 in
/-- A positive solution on the given sheets determines the compensating normal
mean and all chart derivatives of the signed residual. -/
theorem ReachedGaussianPartition.registered_signed_upgrade_of_balance_at (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d₀ : ℝ) (u : E₀.registeredSheetIndex R step → ℝ) (pos : ∀ i, 0 < u i) :
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d₀ step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d₀ (c i)
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse q d₀ density
    (∀ i, u i * B i = B i - ∑ j, u j * response i j) →
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d₀ z.val) →
    ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
      (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
      (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
      let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
        registeredSignedMeanScale (d₀^m.val) (finiteNormalMean Finset.univ (P j m)))
      let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
      let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
      ∀ o : L,
        let ob := site.chart o
        let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
        let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
        let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
        let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
        let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
        let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), d₀^l •
          ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
        let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d₀^m.val •
          (signed j m.val y - poly j m.val y)
        EqOn (changed - base + strain) residual ob.target ∧
        ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
          (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  classical
  intro frozen I₀ loc c B seed Hⱼ density response solve floor
  have hp : ∀ i : I₀, 0 < B i := signedSheetStrength R E₀ order p C d₀ step floor
  let T := fun i j => response i j / B i
  have balance (i : I₀) : u i + ∑ j, T i j * u j = 1 := by
    apply mul_right_cancel₀ (hp i).ne'
    rw [add_mul,Finset.sum_mul,one_mul]
    refine Eq.trans ?_ (eq_sub_iff_add_eq.mp (solve i))
    apply congrArg (u i * B i + ·)
    apply Finset.sum_congr rfl
    intro j _
    change response i j / B i * u j * B i = u j * response i j
    rw [mul_right_comm,div_mul_cancel₀ _ (hp i).ne',mul_comm]
  choose P support germs placed using fun j : I₀ => (seed j).registered_signed_triangle R E₀ order q
  refine ⟨P,support,germs,?_⟩
  intro normal combined fresh o ob changed base strain prior signed poly residual
  have eq : EqOn (changed - base + strain) residual ob.target := by
    intro y hy
    let measured := fun j : I₀ => (atoms j.1 j.2).diagonal (prim j.1 j.2) ob y
    let column := fun j => chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (normal j).field) y
    have target (j : I₀) : prior y j - measured j - column j =
        ∑ m : Fin (q+1), d₀^m.val • poly j m.val y := by
      have h : chartTensorField ob (seed j).tensorField.val y - column j =
          ∑ m : Fin (q+1), d₀^m.val • poly j m.val y := (placed j d₀ o).1 hy
      have read : chartTensorField ob (seed j).tensorField.val y = prior y j - measured j :=
        congrFun (E₀.registered_signed_column_read R (atoms j.1 j.2) (frozen j.1 j.2)
          (prim j.1 j.2) ob) y
      rw [read] at h
      exact h
    have actual : changed y = ∑ j, u j • measured j :=
      E₀.registered_sheet_read R order step atoms prim u pos ob y
    have original : base y = ∑ i : I₀, prior y i := by
      dsimp only [base]
      rw [E₀.registered_grid_tensor_chart R order step atoms frozen ob, Fintype.sum_sigma]
    have sum : strain y = ∑ j, u j • column j :=
      signedNormalRead (site:=site) u normal ob y
    change changed y - base y + strain y = _
    rw [actual,original,sum]
    refine signedFeedbackIdentity q d₀ density B u (prior y) measured column
      (fun j m => poly j m y) ?_ target
    simpa only [T,response,one_smul] using
      corrected_cubature_readout T (fun _ => 1) u balance (prior y) measured
  exact ⟨eq,fun k => eq.iteratedFDerivWithin (𝕜:=ℝ) k⟩

#print axioms ReachedGaussianPartition.registered_signed_upgrade_of_balance_at

set_option maxHeartbeats 30000000 in
/-- Solve simultaneously on the original finite sheet set. The matrix
charges every retained degree of every column. After adding the physical
normal mean the only remaining terms are signed differences against
the matching truncated polynomials, with depth q-m at stage m. -/
theorem ReachedGaussianPartition.registered_signed_upgrade_at (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d₀ : ℝ) {η : ℝ} (small : η < 1/2) :
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d₀ step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d₀ (c i)
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse q d₀ density
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d₀ z.val) →
    (∀ i, ∑ j, |response i j| ≤ η * B i) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i ≤ 2) ∧
      (∀ i, u i * B i = B i + ∑ j, u j * (∑ m : Fin (q+1), d₀^m.val * density j m.val i)) ∧
      ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
        let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
          registeredSignedMeanScale (d₀^m.val) (finiteNormalMean Finset.univ (P j m)))
        let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
        let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
          let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
          let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
          let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), d₀^l •
            ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
          let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d₀^m.val •
            (signed j m.val y - poly j m.val y)
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  classical
  intro frozen I₀ loc c B seed Hⱼ density response floor rows
  have hp : ∀ i : I₀, 0 < B i := signedSheetStrength R E₀ order p C d₀ step floor
  obtain ⟨u,pos,close,solve,_⟩ := registered_slot_feedback B hp response small rows
  have limit : η/(1-η) ≤ 1 :=
    (div_le_one (by linarith only [small] : 0 < 1-η)).mpr (by linarith only [small])
  have upper (i) : u i ≤ 2 := by linarith only [(abs_le.mp (close i)).2,limit]
  refine ⟨u,pos,close,upper,?_,E₀.registered_signed_upgrade_of_balance_at R order step
    atoms prim p q C par band d₀ u pos solve floor⟩
  intro i
  simpa only [response,registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
    using solve i

#print axioms ReachedGaussianPartition.registered_signed_upgrade_at

set_option maxHeartbeats 30000000 in
/-- On these same packets, a positive simultaneous reweighting with all
its normal fields, or a separating functional on the actual finite signed
response. No absolute row budget is an input to this alternative. -/
theorem ReachedGaussianPartition.registered_signed_box_upgrade_at (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d₀ : ℝ) {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2) :
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d₀ step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d₀ (c i)
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse q d₀ density
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d₀ z.val) →
    (∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i ≤ 2) ∧
      (∀ i, u i * B i = B i + ∑ j, u j * (∑ m : Fin (q+1), d₀^m.val * density j m.val i)) ∧
      ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
        let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
          registeredSignedMeanScale (d₀^m.val) (finiteNormalMean Finset.univ (P j m)))
        let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
        let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
          let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
          let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
          let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), d₀^l •
            ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
          let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d₀^m.val •
            (signed j m.val y - poly j m.val y)
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∨
    RegisteredSignedSeparator (fun i j => (if j = i then B i else 0) + response i j)
      (fun i => -(∑ j, response i j)) (η/(1-η)) := by
  classical
  intro frozen I₀ loc c B seed Hⱼ density response floor
  rcases registered_signed_bounded_balance B response nn small with
    ⟨u,pos,close,upper,solve⟩ | sep
  · left
    refine ⟨u,pos,close,upper,?_,E₀.registered_signed_upgrade_of_balance_at R order step
      atoms prim p q C par band d₀ u pos solve floor⟩
    intro i
    simpa only [response,registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
      using solve i
  · exact Or.inr sep

#print axioms ReachedGaussianPartition.registered_signed_box_upgrade_at

set_option maxHeartbeats 30000000 in
/-- Recover the original width and the original result. -/
theorem ReachedGaussianPartition.registered_signed_upgrade (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    {η : ℝ} (small : η < 1/2) :
    let d := Real.sqrt (site.amplitude^x)
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := registeredSignedResponse q d density
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d z.val) →
    (∀ i, ∑ j, |response i j| ≤ η * B i) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i * B i = B i + ∑ j, u j * (∑ m : Fin (q+1), d^m.val * density j m.val i)) ∧
      ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
        let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
          registeredSignedMeanScale (d^m.val) (finiteNormalMean Finset.univ (P j m)))
        let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
        let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
          let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
          let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
          let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), d^l •
            ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
          let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
            (signed j m.val y - poly j m.val y)
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  intro d frozen I₀ loc c B seed Hⱼ density response floor rows
  obtain ⟨u,pos,close,_,rest⟩ := E₀.registered_signed_upgrade_at R order step atoms prim
    p q C par band d small floor rows
  exact ⟨u,pos,close,rest⟩

#print axioms ReachedGaussianTarget.registered_signed_triangle
#print axioms ReachedGaussianPartition.registered_signed_upgrade


/-- The initial coefficient is exactly the old signed slot response,
with the sign determined by the order of subtraction in the column. -/
theorem ReachedGaussianPartition.registered_signed_initial_response
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M) (order : ℕ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (E₀.equation R i).domain) :
    let H₀ := E₀.registeredSignedColumn R Q F G
    let e := site.chart (owner i.val)
    (H₀.registeredSignedStage R E₀ order 0).densityRead R E₀ order 1 0 i a z.val =
      E₀.actualResponse R order i a z.val (integerFeedbackStressRead (E₀.equation R i).stress
        (Q.diagonal F e z.val - Q.diagonal G e z.val)) := by
  intro H₀ e
  rw [H₀.registered_signed_zero R E₀ order]
  have hr := (E₀.registeredSignedColumn R Q F G).same i z.property
  rw [(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,
    E₀.registered_signed_column_read R Q F G] at hr
  simp only [ReachedGaussianTarget.densityRead,
    SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected, Nat.one_ne_zero, ite_false,
    zero_mul,zero_add,H₀,hr,ReachedGaussianPartition.actualResponse, Function.comp_apply, Pi.sub_apply,e]

/-- All additional rows are measured in the same prepaid width w.
The zeroth row can use its existing physical overlap calculation. -/
theorem registered_signed_normalized_row {I : Type*} [Fintype I] (p : ℕ) (d : ℝ) (w : Pos)
    (density : I → ℕ → I → ℝ) (i : I) :
    ∑ j, |registeredSignedResponse p d density i j| ≤ (∑ j, |density j 0 i|) +
      ∑ m : Fin p, |(d/(w:ℝ))^(m.val+1)| * ∑ j, |(w:ℝ)^(m.val+1) * density j (m.val+1) i| := by
  refine (registered_signed_response_row p d density i).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,abs_one,one_mul,Fin.val_succ]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro m _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← abs_mul,← abs_mul,← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]

#print axioms ReachedGaussianPartition.registered_signed_initial_response
#print axioms registered_signed_normalized_row

set_option maxHeartbeats 14000000 in

/-- Only the four padded degrees above p-m are omitted by the
triangular solve. This gives the exact fee for those degrees, including
the factor d^m of this column stage. -/
theorem ReachedGaussianTarget.registered_signed_upgrade_tail
    (order p m N : ℕ) (fit : m ≤ p) (i : ↥E₀.labels)
    (count : ℕ) (counted : (R i.val).packet.count ≤ count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (p₀ p₁ : Fin n) (w : Pos) (one : (w:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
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
      positive early p₀ p₁ N w w le_rfl one O op Subset.rfl mass density joint mask mpos
      law sheets shorter raw (E₀.selected_mask_prices R i w w bumps le_rfl site.smallScale u v N)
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

#print axioms ReachedGaussianTarget.registered_signed_upgrade_tail



/-- Factoring out w^m from the stage cost leaves at least p+1 powers
of the common ratio, even at the last retained stage. -/
theorem registered_signed_padding_fee (p m k : ℕ) (fit : m ≤ p)
    (d w : Pos) (within : (d : ℝ) ≤ w) (fee : ℝ) (nonneg : 0 ≤ fee) :
    |(d:ℝ)^m * ((d:ℝ)/(w:ℝ))^(p-m+1+k)| * fee ≤
      ((d:ℝ)/(w:ℝ))^(p+1) * ((w:ℝ)^m * fee) := by
  let t := (d:ℝ)/(w:ℝ)
  have pos : 0 < t := div_pos d.property w.property
  have one : t ≤ 1 := (div_le_one w.property).mpr within
  have eq : (d:ℝ)^m * t^(p-m+1+k) = t^(p+1) * (w:ℝ)^m * t^k := by
    calc
      _ = (t^m * (w:ℝ)^m) * t^(p-m+1+k) := by
        rw [← mul_pow,show t * (w:ℝ) = d from div_mul_cancel₀ _ w.property.ne']
      _ = t^(m+(p-m+1+k)) * (w:ℝ)^m := by rw [pow_add]; ring
      _ = _ := by rw [show m+(p-m+1+k) = p+1+k by omega,pow_add t (p+1) k]; ring
  change |(d:ℝ)^m * t^(p-m+1+k)| * fee ≤ t^(p+1) * ((w:ℝ)^m * fee)
  rw [abs_of_pos (mul_pos (pow_pos d.property _) (pow_pos pos _)),eq,← mul_assoc (t^(p+1)) ((w:ℝ)^m) fee]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg pos.le _) (pow_nonneg w.property.le _))
    (pow_le_one₀ pos.le one)) nonneg

#print axioms registered_signed_padding_fee


/-- A uniform normalized row charge A costs at most t/(1-t) times A
beyond the unaltered leading row, independently of the number of grades. -/
theorem registered_signed_row_gain {I : Type*} [Fintype I] (p : ℕ) (d w : Pos)
    (within : (d:ℝ) < w) (density : I → ℕ → I → ℝ) (i : I)
    (A : ℝ) (paid : 0 ≤ A)
    (rows : ∀ m : Fin p, ∑ j, |(w:ℝ)^(m.val+1) * density j (m.val+1) i| ≤ A) :
    ∑ j, |registeredSignedResponse p d density i j| ≤ (∑ j, |density j 0 i|) +
      ((d:ℝ)/(w:ℝ)) / (1-(d:ℝ)/(w:ℝ)) * A := by
  let t := (d:ℝ)/(w:ℝ)
  have pos : 0 < t := div_pos d.property w.property
  have one : t < 1 := (div_lt_one w.property).mpr within
  refine (registered_signed_normalized_row p d w density i).trans (add_le_add le_rfl ?_)
  have series (k : ℕ) : (∑ m ∈ Finset.range k, t^(m+1)) * (1-t) = t - t^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ t (k+1)]
      ring
  calc
    _ ≤ ∑ m : Fin p, t^(m.val+1) * A := by
      apply Finset.sum_le_sum
      intro m _
      change |t^(m.val+1)| * _ ≤ _
      rw [abs_of_pos (pow_pos pos _)]
      exact mul_le_mul_of_nonneg_left (rows m) (pow_nonneg pos.le _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range]
      apply mul_le_mul_of_nonneg_right _ paid
      exact (le_div_iff₀ (sub_pos.mpr one)).mpr
        ((series p).le.trans (sub_le_self _ (pow_nonneg pos.le _)))

#print axioms registered_signed_row_gain

end SignedMaterialColumns

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
