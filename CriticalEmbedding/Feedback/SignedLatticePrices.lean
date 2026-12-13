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
theorem ReachedGaussianTarget.registered_signed_grid_difference_fourth
    (order p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {h₀ : ℝ} (hp : 0 < h₀) (adm : E₀.admitsBand R order par x h₀ i a)
    (test : Fin n) (u v : X) (step : Pos) :
    let G := E₀.gaussian R order i
    let d := Real.sqrt (h₀^x)
    let K := closedBall (R i.val).center (E₀.width i.val)
    let α₀ := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let row := H₁.coefficient R E₀ order 1 0 i a
    let V := fun s : Fin 4 => cutTranslatedPacketSlot (H₁.registeredSignedMenu R E₀ order i a)
      (maskedMomentSlot u v s) (h₀^par.β)
    (∀ c ∈ K, 0 < E₀.actualStrength R order p C i a d c) →
    EqOn (H₁.registeredSignedGrid R E₀ order p C par band i a d step u v -
        finiteWidthMaskedSlot G a row α₀ u v d (h₀^par.β))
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
  have dd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  obtain ⟨track,cap⟩ := (E₀.admitsBand_iff R order par band hp i a).mp adm
  have legal : d ∈ Ioc (0:ℝ) (Q.plan a).cap := ⟨dd,cap⟩
  have into : K ⊆ (E₀.equation R i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have target : z ∈ e.target := (E₀.equation R i).inside (into (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz)))
  have ρ : Q.radius a d = h₀^par.β := (ex.2.2 _ hp).1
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
  have continuum : finiteWidthMaskedSlot G a row α₀ u v d (h₀^par.β) z =
      (d^n)⁻¹ * (∫ c in K, ∑ s, A s * field s c) := by
    have powered := H₁.powered_mean_eq_slots R E₀ order 1 0 i a par band test u v hp adm hz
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
  exact H₁.registered_signed_grid_difference_fourth R E₀ order p C par band i a site.positive adm test u v step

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

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
