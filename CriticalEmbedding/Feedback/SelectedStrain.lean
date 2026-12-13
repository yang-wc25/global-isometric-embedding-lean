import CriticalEmbedding.Feedback.ActualProfiles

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

set_option maxHeartbeats 4500000 in
/-- The linear readout uses the square root of the mesh Jacobian. Sum
only over the bodies present at the given observation, retaining the
gain of the reweighted real positions and the full observing price. -/
theorem registered_grid_live_price (site : Site) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage)
    {x : ℝ}
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^P.β)
    {N : ℕ} (src : Fin N → FixedGaussianMaterial site) (o : L) (z : X)
    (tags : ℕ) (radius : ℝ≥0) (t gain : Fin N → ℝ)
    (intensity : ∀ a, t a ≤ (radius:ℝ)^2) (bound : ∀ a, gain a ≤ 2)
    (count : ((activeIntegerPacketModes site.chart (fun a => (src a).source)
      (fun a => (src a).body) o z).card:ℝ) ≤
      (tags:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(P.β+P.β))+5)^n)
    (price : ℝ) :
    let h := site.amplitude
    let d := Real.sqrt (h^x)
    let jac := ((step:ℝ)/d)^n
    let magnitude := fun a => Real.sqrt (gain a)*(Real.sqrt jac*Real.sqrt (t a))
    let C := spatialPrimaryTotalPrice n tags 1 2 radius
    (∑ a, |magnitude a|*(if (site.chart o).symm z ∈ (src a).chart.symm '' (src a).body
      then price else 0)) ≤ C*(Real.sqrt 2*|price|)*h^(-spatialPrimaryLoss n P.β P.β) := by
  classical
  intro h d jac magnitude C
  have hp : 0 < h := site.positive
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have mesh : jac = h^((n:ℝ)*P.β) := by
    have ratio : (step:ℝ)/d = h^P.β :=
      (div_eq_iff dp.ne').mpr (spacing.trans (mul_comm _ _))
    dsimp only [jac]
    rw [ratio,mul_comm (n:ℝ),Real.rpow_mul_natCast hp.le]
  let active := activeIntegerPacketModes site.chart (fun a => (src a).source)
    (fun a => (src a).body) o z
  let v := Real.sqrt 2*|price|
  have pn := abs_nonneg price
  have vn : 0 ≤ v := mul_nonneg (Real.sqrt_nonneg _) pn
  have summed := spatialPrimary_counted_atom_sum (n:=n) active tags h P.β P.β
    hp site.small P.beta_pos.le P.beta_pos.le 2 radius t v vn intensity count
  calc
    _ = ∑ a ∈ active, |magnitude a|*price := by
      simp only [active,activeIntegerPacketModes,FixedGaussianMaterial.chart,
        Finset.sum_filter,mul_ite,mul_zero]
    _ ≤ ∑ a ∈ active, Real.sqrt (h^((n:ℝ)*P.β))*Real.sqrt (t a)*v := by
      apply Finset.sum_le_sum
      intro a _
      have nn := mul_nonneg (Real.sqrt_nonneg jac) (Real.sqrt_nonneg (t a))
      have mn : 0 ≤ magnitude a := mul_nonneg (Real.sqrt_nonneg _) nn
      rw [abs_of_nonneg mn]
      have enlarge := le_abs_self price
      refine (mul_le_mul_of_nonneg_left enlarge mn).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (bound a)) nn) pn).trans_eq ?_
      dsimp only [v]
      rw [mesh]
      ring
    _ ≤ C*(Real.sqrt 2*|price|)*h^(-spatialPrimaryLoss n P.β P.β) := summed

#print axioms registered_grid_live_price

set_option maxHeartbeats 4500000 in
/-- The linear readout uses the square root of the mesh Jacobian. Sum
only over the bodies present at the given observation, retaining the
gain of the reweighted real positions and the full projection price. -/
theorem registered_strain_live_power (site : Site) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage+2*P.β) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^P.β)
    {N : ℕ} (src : Fin N → FixedGaussianMaterial site) (o : L) (z : X)
    (tags : ℕ) (radius : ℝ≥0) (t gain : Fin N → ℝ)
    (intensity : ∀ a, t a ≤ (radius:ℝ)^2) (bound : ∀ a, gain a ≤ 2)
    (count : ((activeIntegerPacketModes site.chart (fun a => (src a).source)
      (fun a => (src a).body) o z).card:ℝ) ≤
      (tags:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(P.β+P.β))+5)^n)
    (k : ℕ) (fee : ℝ) :
    let h := site.amplitude
    let d := Real.sqrt (h^x)
    let jac := ((step:ℝ)/d)^n
    let ρ := 2*d/h^P.β
    let T := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
    let magnitude := fun a => Real.sqrt (gain a)*(Real.sqrt jac*Real.sqrt (t a))
    let C := spatialPrimaryTotalPrice n tags 1 2 radius*(4*Real.sqrt 2*(T*|fee|))
    let e := x-2*P.β-spatialPrimaryLoss n P.β P.β
    (∑ a, |magnitude a|*(if (site.chart o).symm z ∈ (src a).chart.symm '' (src a).body
      then T*(ρ^2*fee) else 0)) ≤ C*h^e := by
  classical
  intro h d jac ρ T magnitude C e
  have hp : 0 < h := site.positive
  have tn : 0 ≤ T := (gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside k).2.1
  have sq : ρ^2 = 4*h^(x-2*P.β) := (registered_strain_band_scale site P fine band).2
  have paid := registered_grid_live_price site P (x:=x) step spacing src o z tags radius t gain
    intensity bound count (T*(ρ^2*fee))
  refine paid.trans_eq ?_
  change spatialPrimaryTotalPrice n tags 1 2 radius*(Real.sqrt 2*|T*(ρ^2*fee)|)*
    h^(-spatialPrimaryLoss n P.β P.β) = C*h^e
  dsimp only [C,e]
  rw [abs_mul,abs_of_nonneg tn,abs_mul,abs_of_nonneg (sq_nonneg ρ),sq,
    show x-2*P.β-spatialPrimaryLoss n P.β P.β =
      x-2*P.β + -spatialPrimaryLoss n P.β P.β by ring,Real.rpow_add hp]
  ring

#print axioms registered_strain_live_power

set_option maxHeartbeats 9500000 in
/-- The component estimates control the actual field of this weight.
The chosen mean vanishes and no summands from an external grid enter. -/
theorem registered_strain_weight_field (site : Site) (W : Weight) (zero : W.weight.mean = 0)
    (k : ℕ) (o : L) (y : X) (hy : y ∈ site.obs o) (u v : X)
    (cost : Fin W.weight.count → ℝ) (cap : ℝ)
    (bound : (∑ a, cost a) ≤ cap)
    (paid : ∀ a, ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
      (site.chart o).target {y} (fun t => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
      (cost a*(‖u‖*‖v‖))) :
    ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
      (fun t => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
      (cap*(‖u‖*‖v‖)) := by
  let ob := site.chart o
  let P : Fin W.weight.count → QuarticMeanField n M :=
    fun a => ⟨W.weight.realField a,W.weight.realSmooth a⟩
  let row := fun a t => chartTensorField ob
    (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v
  have ht : y ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hy
  have inside := Set.singleton_subset_iff.mpr ht
  have total := ForcingJet.sum ob.open_target inside Finset.univ row
    (fun a => cost a*(‖u‖*‖v‖)) (fun a _ => paid a)
  rw [← Finset.sum_mul] at total
  apply ForcingJet.congr ob.open_target inside (total.increase
    (mul_le_mul_of_nonneg_right bound (mul_nonneg (norm_nonneg u) (norm_nonneg v))))
  intro t _
  have eq : W.weight.field = ∑ a, (P a).field := by
    rw [QuarticWeight.field,zero,zero_add] <;> rfl
  rw [eq]
  exact (finite_normal_mean_strain Finset.univ P site.reference site.σ).2 (ob.symm t)
    (inverseChartTangent ob t u) (inverseChartTangent ob t v)

#print axioms registered_strain_weight_field

/-- Square radius for the angular intensity. The square root of the
spatial Jacobian is deliberately left to the active count. -/
def registeredStrainRadius (mass sheet : ℝ≥0) (p : ℕ) (fees : ℕ → ℝ × ℝ) : ℝ≥0 :=
  ⟨Real.sqrt ((mass:ℝ)*((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees)),Real.sqrt_nonneg _⟩

set_option maxHeartbeats 7500000 in
theorem ReachedGaussianPartition.registered_strain_intensity
    (i : ↥E₀.labels) (order p J : ℕ) (scalar : ℝ) (a : Fin (R i.val).packet.count)
    (d w : Pos) (small : (d:ℝ) ≤ w) (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (fees : ℕ → ℝ × ℝ)
    (source : ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun y => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a y)
      (fees j).2)
    (mass sheet : ℝ≥0) (hm : (E₀.gaussian R order i).law₀.real univ ≤ mass)
    (hs : ((R i.val).packet.density a:ℝ) ≤ sheet)
    (Q : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin Q.count) :
    Q.weight j * (((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p scalar i a d z)) ≤
      (registeredStrainRadius mass sheet p fees:ℝ)^2 := by
  have strength := registered_placed_strength R E₀ i order p J scalar a d w small z hz fees source
  have nn : 0 ≤ physicalDensityPolynomialFee p 0 fees := (le_max_left _ _).trans strength
  have atom : Q.weight j ≤ mass := (Finset.single_le_sum (s:=Finset.univ)
    (fun t _ => (Q.positive t).le) (Finset.mem_univ j)).trans (Q.mass.le.trans hm)
  change _ ≤ (Real.sqrt ((mass:ℝ)*((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees)))^2
  rw [Real.sq_sqrt (mul_nonneg mass.property (mul_nonneg sheet.property nn))]
  exact mul_le_mul atom (mul_le_mul hs strength (le_max_left _ _) sheet.property)
    (mul_nonneg ((R i.val).packet.density a).property (le_max_left _ _)) mass.property

#print axioms ReachedGaussianPartition.registered_strain_intensity

/-- The least native price of an actual real position at one observation. -/
def registeredPrimaryPositionPrice (site : Site) (W : Weight) (m : ℕ)
    (o : L) (z : X) (j : Fin W.weight.count) : ℝ :=
  let e := site.chart o
  let f := W.weight.realField j
  max ‖f (e.symm z)‖ ((Finset.range (m+2+1)).sup' Finset.nonempty_range_add_one
    (fun i => site.δ^i * ‖iteratedFDerivWithin ℝ (i+1) (f ∘ (e.symm : X → M)) e.target z‖))

theorem registered_primary_position_price_le (site : Site) (W : Weight) (m : ℕ)
    (o : L) (z : X) (j : Fin W.weight.count) (c : ℝ) :
    registeredPrimaryPositionPrice site W m o z j ≤ c ↔
      NativePacketBound (site.chart o) z (m+2) site.δ (W.weight.realField j) c := by
  dsimp only [registeredPrimaryPositionPrice]
  rw [max_le_iff,Finset.sup'_le_iff]
  exact ⟨fun h => ⟨h.1,fun i hi => h.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩,
    fun h => ⟨h.1,fun i hi => h.2 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩⟩

/-- The carrier table underlying the lifted integer angles of the same weight. -/
abbrev registeredPrimaryCarrierTable (site : Site) (W : Weight) (o : L) :
    WeightCarrierTable W.weight :=
  WeightCarrierTable.integer W.weight W.label (site.phase o) (site.wavelength o)

theorem registered_primary_carrier_reads (site : Site) (W : Weight) (o : L)
    (j : Fin W.weight.count) (y : X) :
    (registeredPrimaryCarrierTable site W o).phase j y =
      Complex.exp (((W.carriers (site.phase o) (site.wavelength o)).angle y (W.label j) : ℂ) *
        Complex.I) :=
  (W.carriers (site.phase o) (site.wavelength o)).reads j y

theorem registered_primary_carrier_ne_zero (site : Site) (W : Weight) (o : L)
    (j : Fin W.weight.count) (y : X) :
    (registeredPrimaryCarrierTable site W o).phase j y ≠ 0 := by
  intro h
  have unit := (registeredPrimaryCarrierTable site W o).unit j y
  rw [h,norm_zero] at unit
  exact zero_ne_one unit

/-- Demodulate both installed first variations with their original integer phase. -/
def registeredPrimaryPrincipal (site : Site) (W : Weight) (o : L)
    (j : Fin W.weight.count) (u v y : X) : ℂ :=
  ((registeredPrimaryCarrierTable site W o).phase j y)⁻¹ *
    (((site.σ⁻¹ : ℝ) : ℂ) *
      ((primaryMetricSpeed site.reference (W.weight.realField j) (site.chart o) u v y : ℂ) +
        Complex.I * (primaryMetricSpeed site.reference (W.weight.imagField j) (site.chart o) u v y : ℂ)))

theorem registered_primary_principal_read (site : Site) (W : Weight) (o : L)
    (j : Fin W.weight.count) (u v y : X) :
    (registeredPrimaryCarrierTable site W o).phase j y * registeredPrimaryPrincipal site W o j u v y =
      ((site.σ⁻¹ : ℝ) : ℂ) *
        ((primaryMetricSpeed site.reference (W.weight.realField j) (site.chart o) u v y : ℂ) +
          Complex.I * (primaryMetricSpeed site.reference (W.weight.imagField j) (site.chart o) u v y : ℂ)) := by
  rw [registeredPrimaryPrincipal,← mul_assoc,
    mul_inv_cancel₀ (registered_primary_carrier_ne_zero site W o j y),one_mul]

theorem registered_primary_principal_real (site : Site) (W : Weight) (o : L)
    (j : Fin W.weight.count) (u v y : X) :
    ((registeredPrimaryCarrierTable site W o).phase j y * registeredPrimaryPrincipal site W o j u v y).re =
      quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField j)) y := by
  rw [registered_primary_principal_read]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  exact primaryMetricSpeed_divided site.reference (W.weight.realField j) site.smooth
    (W.weight.realSmooth j) (site.chart o) u v y site.σ

/-- The exact principal leaves zero transport at every wavelength. -/
theorem registered_primary_principal_germ (site : Site) (W : Weight) (o : L)
    (j : Fin W.weight.count) (u v z : X) (k : ℕ) :
    let V : QuarticModeField n M :=
      ⟨W.weight.realField j,W.weight.imagField j,W.weight.realSmooth j⟩
    Nonempty (QuarticModeGerm V site.reference (site.chart o) u v z k site.σ site.δ
      (W.weight.wavelength j) 0 ((registeredPrimaryCarrierTable site W o).phase j)
      (registeredPrimaryPrincipal site W o j u v)) := by
  intro V
  let a := (registeredPrimaryCarrierTable site W o).phase j
  let wave := W.weight.wavelength j
  let jet : QuarticComponentJet (fun y : X => wave*(a y * (0:ℂ)).re) z k site.δ 0 :=
    ⟨univ,isOpen_univ,mem_univ _,
      by simpa using (contDiffWithinAt_const : ContDiffWithinAt ℝ k (fun _ : X => (0:ℝ)) univ z),
      by
        have eq : (fun y : X => wave*(a y*(0:ℂ)).re) = (0 : X → ℝ) := by
          funext y
          simp
        rw [eq,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero] <;> exact le_rfl⟩
  refine ⟨⟨fun _ => 0,jet,fun y _ => registered_primary_carrier_ne_zero site W o j y,?_⟩⟩
  intro y _
  let s := (primaryMetricSpeed site.reference (W.weight.realField j) (site.chart o) u v y : ℂ) +
    Complex.I * (primaryMetricSpeed site.reference (W.weight.imagField j) (site.chart o) u v y : ℂ)
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  change (a y)⁻¹ * s = (site.σ:ℂ) * ((a y)⁻¹ * (((site.σ⁻¹:ℝ):ℂ)*s) + (wave:ℂ)*0)
  rw [mul_zero,add_zero,mul_left_comm (site.σ:ℂ) (a y)⁻¹,← mul_assoc (site.σ:ℂ),
    ← Complex.ofReal_mul,mul_inv_cancel₀ nz,Complex.ofReal_one,one_mul]

set_option maxHeartbeats 10000000 in
/-- The entire mean defect is the negative strain of the actual weight.
The finite sum is taken before differentiating the scalar error. -/
theorem registered_primary_mean_defect (site : Site) (W : Weight) (zero : W.weight.mean = 0)
    (o : L) (u v : X) :
    (fun y => quarticPacketComponent (site.chart o) u v (0 : TensorSection (I:=IM) (M:=M)) y -
      quarticPacketComponent (site.chart o) u v (linearStrain (I:=IM) site.σ site.reference W.weight.mean) y -
      ∑ j, ((registeredPrimaryCarrierTable site W o).phase j y *
        registeredPrimaryPrincipal site W o j u v y).re) =
      -(fun y => chartTensorField (site.chart o) (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v) := by
  let P := fun j => (⟨W.weight.realField j,W.weight.realSmooth j⟩ : QuarticMeanField n M)
  funext y
  have free : quarticPacketComponent (site.chart o) u v
      (linearStrain (I:=IM) site.σ site.reference W.weight.mean) y = 0 := by
    rw [zero]
    have empty := (finite_normal_mean_strain (∅ : Finset (Fin W.weight.count)) P
      site.reference site.σ).2 ((site.chart o).symm y) (inverseChartTangent (site.chart o) y u) (inverseChartTangent (site.chart o) y v)
    simp only [Finset.sum_empty] at empty
    exact empty
  have forcing : quarticPacketComponent (site.chart o) u v (0 : TensorSection (I:=IM) (M:=M)) y = 0 := rfl
  have total : chartTensorField (site.chart o) (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v =
      ∑ j, quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField j)) y := by
    rw [QuarticWeight.field,zero,zero_add]
    exact (finite_normal_mean_strain Finset.univ P site.reference site.σ).2
      ((site.chart o).symm y) (inverseChartTangent (site.chart o) y u) (inverseChartTangent (site.chart o) y v)
  simp only [Pi.neg_apply,forcing,free,sub_zero,zero_sub,registered_primary_principal_real,total]

private theorem registered_primary_rescale (site : Site) (q C r : ℝ)
    (bound : q ≤ C*site.amplitude^r) :
    |Real.sqrt site.amplitude|^((0:ℕ)+1)*q ≤ C*site.amplitude^((1:ℝ)/2+r) := by
  change |Real.sqrt site.amplitude|^(1:ℕ)*q ≤ _
  rw [pow_one,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,Real.rpow_add site.positive]
  exact (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg site.positive.le _)).trans_eq (by ring)

set_option maxHeartbeats 24000000 in
/-- The aggregate strain budget suffices for the same first weight,
including its labels and wavelengths. Movement uses the exact native
position prices. The comparison is charged only once, to the mean. -/
theorem registered_primary_with_carrier_of_aggregate_strain (site : Site) (W : Weight)
    (zero : W.weight.mean = 0) (m : ℕ) (K fee : ℝ) (cost : ℕ → ℝ)
    (strain : ∀ k ≤ m, ∀ o z, z ∈ site.obs o → ∀ u v : X,
      ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {z}
        (fun t => chartTensorField (site.chart o)
          (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
        (cost k*(‖u‖*‖v‖)))
    (move : ∀ o z, z ∈ site.obs o →
      (∑ j, registeredPrimaryPositionPrice site W m o z j) ≤ K*site.amplitude^(-1/40:ℝ))
    (compare : ∀ k ≤ m, cost k ≤ fee*site.amplitude^(13/8:ℝ)) :
    ∃ P : PrimaryFeedbackComponents site m K fee, P.selected = W ∧
      ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable site P.selected o).phase := by
  let mean : QuarticMeanField n M := ⟨W.weight.mean,W.weight.meanSmooth⟩
  let mode : Fin W.weight.count → QuarticModeField n M := fun j =>
    ⟨W.weight.realField j,W.weight.imagField j,W.weight.realSmooth j⟩
  let «D» : QuarticComponentData n L W.weight.count :=
    { wavelength := W.weight.wavelength
      carrier := fun o => (registeredPrimaryCarrierTable site W o).phase
      principal := registeredPrimaryPrincipal site W
      meanValue := fun _ _ => 0
      packetValue := registeredPrimaryPositionPrice site W m
      meanError := fun _ _ => cost
      packetError := fun _ _ _ _ => 0 }
  have meanReady : «D».MeanReady site.chart site.obs 0 site.reference site.σ site.δ m mean := by
    intro o z hz
    let e := site.chart o
    have hit : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
    refine ⟨?_,?_⟩
    · exact nativePacketBound_off_support W.weight.mean e z hit
        (by simp [zero,tsupport_zero]) (m+2) site.δ
    intro k hk u v
    have row := ForcingJet.neg e.open_target (Set.singleton_subset_iff.mpr hit) (strain k hk o z hz u v)
    have eq := registered_primary_mean_defect site W zero o u v
    change Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent e u v (0 : TensorSection (I:=IM) (M:=M)) y -
      quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference W.weight.mean) y -
      ∑ j, ((registeredPrimaryCarrierTable site W o).phase j y *
        registeredPrimaryPrincipal site W o j u v y).re) z k site.δ
        (cost k*(‖u‖*‖v‖)))
    rw [eq]
    refine ⟨⟨e.target,e.open_target,hit,(row.smooth z hit).of_le (by simp),?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k e.open_target hit]
    exact row.budget.2.2 k le_rfl z (Set.mem_singleton z)
  have modeReady : ∀ j, «D».ModeReady site.chart site.obs site.reference site.σ site.δ m j (mode j) := by
    intro j o z _hz
    refine ⟨(registered_primary_position_price_le site W m o z j _).mp le_rfl,?_⟩
    intro k _hk u v
    change Nonempty (QuarticModeGerm (mode j) site.reference (site.chart o) u v z k site.σ site.δ
      (W.weight.wavelength j) (0*(‖u‖*‖v‖)) ((registeredPrimaryCarrierTable site W o).phase j)
      (registeredPrimaryPrincipal site W o j u v))
    rw [zero_mul]
    exact registered_primary_principal_germ site W o j u v z k
  refine ⟨⟨W.weight.count,«D»,mean,mode,W.label,meanReady,modeReady,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro o z hz
    have paid := registered_primary_rescale site _ K (-1/40) (move o z hz)
    rw [show (-3*(0:ℝ)/2) = 0 by ring,Real.rpow_zero,mul_one,
      show ((0:ℝ)+1)/2-1/40 = 1/2+(-1/40) by ring]
    simpa only [«D»,zero_add] using paid
  · intro o z _hz k hk
    have paid := registered_primary_rescale site _ fee (13/8) (compare k hk)
    rw [show (2+1/8:ℝ) = 1/2+13/8 by ring]
    simpa only [«D»,Finset.sum_const_zero,add_zero] using paid

#print axioms registered_primary_position_price_le
#print axioms registered_primary_carrier_reads
#print axioms registered_primary_principal_read
#print axioms registered_primary_with_carrier_of_aggregate_strain
#print axioms registered_primary_principal_germ
#print axioms registered_primary_mean_defect

set_option maxHeartbeats 120000000 in
/-- Sum the actual reweighted primary on either grid. Both the packet
errors and the assembled real field are priced in the observing chart.
Only the original densities, the gain bound and the purchased support
overlap enter the count. The returned component data uses the installed
integer phases. Both fees are stated explicitly, before imposing any
threshold for a unit comparison price. -/
theorem RegisteredFailedStage.registered_grid_strain
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
      (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^P.β →
      ∀ (sheets angles : ℕ), (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ sheets) →
        (∀ i l, (atoms i l).count ≤ angles) →
      ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ mass) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ sheet) →
        (∀ (i : ↥part.labels) a j, j ≤ p → WeightedJetBound (J-j) w (part.equation rooms i).domain
          (fun t => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead rooms part order j scalar i a t)
          (fees j).2) →
      ∀ (gain : part.registeredSheetIndex rooms step → ℝ) (η : ℝ),
        η < 1/2 → (∀ i, |gain i-1| ≤ η/(1-η)) →
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
      let W : Weight := ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
      let tags := physicalMaterialOverlap (n:=n) M L*sheets*angles
      let radius := registeredStrainRadius mass sheet p fees
      let power := x-2*P.β-spatialPrimaryLoss n P.β P.β
      let total := spatialPrimaryTotalPrice n tags 1 2 radius
      let native := fun (N : ℕ) =>
        let profile := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
          value (K/α)
        packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile
      let coeff := fun (k : ℕ) =>
        let fee := registeredStrainTariff k (max 1 weightL)
          (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
        let T := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
        total*(4*Real.sqrt 2*(T*|fee|))
      (∀ m o y, y ∈ site.obs o →
        (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤
          total*(Real.sqrt 2*|native (m+2)|)*site.amplitude^(-spatialPrimaryLoss n P.β P.β)) ∧
      (∀ k < depth,
        let cap := coeff k*site.amplitude^power
        ∀ o y, y ∈ site.obs o →
          (∃ cost : Fin W.weight.count → ℝ, (∑ a, cost a) ≤ cap ∧
            ∀ (a : Fin W.weight.count) (u v : X),
              ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                (fun t => chartTensorField (site.chart o)
                  (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
                (cost a*(‖u‖*‖v‖))) ∧
          ∀ u v : X, ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
            (fun t => chartTensorField (site.chart o)
              (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
            (cap*(‖u‖*‖v‖))) ∧
      ∀ m < depth, ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let movement := total*(Real.sqrt 2*|native (m+2)|)*site.amplitude^(1/40-spatialPrimaryLoss n P.β P.β)
        let comparison := ((Finset.range (m+1)).sup' Finset.nonempty_range_add_one coeff)*
          site.amplitude^(power-13/8)
        ∃ primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m movement comparison,
          primary.selected = W ∧ ∀ o, primary.data.carrier o =
            (registeredPrimaryCarrierTable (site.withMaterialPhases phase wave) primary.selected o).phase := by
  classical
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid spacing sheets angles hsheets hangles
    J fees mass sheet hm hs prices gain η low close d fresh W tags radius power total native coeff
  let layout := Σ q : part.registeredSheetIndex rooms step, Fin 1 × Fin (atoms q.1 q.2).count
  let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let patch := fun a => (enum a).1.1
  let pick := fun a => (Fintype.equivFin (part.chargedGridIndex rooms (patch a) step)).symm (enum a).1.2
  let center := fun a => physicalLatticeSite (step:ℝ) (pick a).2.val
  let intensityAt := fun a => (atoms (patch a) (enum a).1.2).weight (enum a).2.2 *
    (((rooms (patch a).val).packet.density (pick a).1:ℝ) *
      max 0 (part.actualStrength rooms order p scalar (patch a) (pick a).1 d (center a)))
  let g₀ := fun a => gain (enum a).1
  obtain ⟨src,read⟩ := RegisteredFailedStage.registered_indexed_strain (h:=h) (tensor:=tensor)
    (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r) (aux:=aux)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source depth grade band (own:=own)
    rooms part seen width order p scalar step atoms w within bumps cut rate value positive early
    K ha right admitted prim F grid
  have count := part.registered_strain_active_count rooms order P (x:=x)
    step spacing w bumps sheets angles hsheets atoms hangles src (fun a => (read gain a).1)
    (fun a => (read gain a).2.2.2.1)
  have intensity (a : Fin W.weight.count) : intensityAt a ≤ (radius:ℝ)^2 := by
    have hz : center a ∈ (part.equation rooms (patch a)).domain := by
      apply (part.buffer (patch a).val).2.trans inter_subset_left
      exact (mem_physicalLatticeSites (Metric.closedBall (rooms (patch a).val).center
        (part.width (patch a).val)) (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact part.registered_strain_intensity rooms (patch a) order p J scalar (pick a).1 d w within
      (center a) hz fees (prices _ _) mass sheet (hm _) (hs _ _) (atoms (patch a) (enum a).1.2) (enum a).2.2
  have bounded (a : Fin W.weight.count) : g₀ a ≤ 2 := by
    have lim : η/(1-η) ≤ 1 := (div_le_one (by linarith : 0 < 1-η)).mpr (by linarith)
    have le : g₀ a - 1 ≤ 1 := ((le_abs_self _).trans (close (enum a).1)).trans lim
    linarith only [le]
  let jac := ((step:ℝ)/(d:ℝ))^n
  let magnitude := fun a => Real.sqrt (g₀ a)*(Real.sqrt jac*Real.sqrt (intensityAt a))
  have move (m : ℕ) (o : L) (y : X) (hy : y ∈ site.obs o) :
      (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤
        total*(Real.sqrt 2*|native (m+2)|)*site.amplitude^(-spatialPrimaryLoss n P.β P.β) := by
    have sum := registered_grid_live_price site P (x:=x) step spacing src o y tags radius
      intensityAt g₀ intensity bounded (count o y) (native (m+2))
    refine le_trans ?_ sum
    apply Finset.sum_le_sum
    intro a _
    have nn : 0 ≤ magnitude a := by dsimp only [magnitude]; positivity
    change registeredPrimaryPositionPrice site W m o y a ≤
      |magnitude a|*(if (site.chart o).symm y ∈ (src a).chart.symm '' (src a).body
        then native (m+2) else 0)
    rw [abs_of_nonneg nn]
    exact (registered_primary_position_price_le site W m o y a _).mpr
      ((read gain a).2.2.2.2.2.2.2.1 (m+2) o y hy)
  have rows : ∀ k < depth,
        let cap := coeff k*site.amplitude^power
        ∀ o y, y ∈ site.obs o →
          (∃ cost : Fin W.weight.count → ℝ, (∑ a, cost a) ≤ cap ∧
            ∀ (a : Fin W.weight.count) (u v : X),
              ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                (fun t => chartTensorField (site.chart o)
                  (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
                (cost a*(‖u‖*‖v‖))) ∧
          ∀ u v : X, ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
            (fun t => chartTensorField (site.chart o)
              (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
            (cap*(‖u‖*‖v‖)) := by
    intro k hk cap o y hy
    let fee := registeredStrainTariff k (max 1 weightL)
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
    let T := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
    let ρ := 2*(d:ℝ)/site.amplitude^P.β
    let charge := fun a => if (site.chart o).symm y ∈ (src a).chart.symm '' (src a).body
      then T*(ρ^2*fee) else 0
    let cost := fun a => |magnitude a|*charge a
    have bound : (∑ a, cost a) ≤ cap :=
      registered_strain_live_power site P rfl band step spacing src o y tags radius intensityAt g₀
        intensity bounded (count o y) k fee
    have paid (a : Fin W.weight.count) (u v : X) :
        ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
          (fun t => chartTensorField (site.chart o)
            (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
          (cost a*(‖u‖*‖v‖)) := by
      dsimp only [cost]
      rw [mul_assoc (|magnitude a|)]
      exact (read gain a).2.2.2.2.2.2.2.2 k hk o y hy u v
    exact ⟨⟨cost,bound,paid⟩,fun u v => registered_strain_weight_field site W rfl
      k o y hy u v cost cap bound (fun a => paid a u v)⟩
  refine ⟨move,rows,?_⟩
  intro m hm phase wave movement comparison
  exact registered_primary_with_carrier_of_aggregate_strain (site.withMaterialPhases phase wave)
    W rfl m movement comparison (fun k => coeff k*site.amplitude^power)
    (fun k hk o y hy => (rows k (hk.trans_lt hm) o y hy).2)
    (by
      intro o y hy
      refine (move m o y hy).trans_eq ?_
      change _ = movement*site.amplitude^(-1/40:ℝ)
      dsimp only [movement]
      rw [mul_assoc _ (site.amplitude^(1/40-spatialPrimaryLoss n P.β P.β)),← Real.rpow_add site.positive,
        show (1/40-spatialPrimaryLoss n P.β P.β)+(-1/40) = -spatialPrimaryLoss n P.β P.β by ring])
    (by
      intro k hk
      have cap : coeff k ≤ (Finset.range (m+1)).sup' Finset.nonempty_range_add_one coeff :=
        Finset.le_sup' coeff (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      refine (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg site.positive.le power)).trans_eq ?_
      change _ = comparison*site.amplitude^(13/8:ℝ)
      dsimp only [comparison]
      rw [mul_assoc _ (site.amplitude^(power-13/8)),← Real.rpow_add site.positive,
        show power-13/8+13/8 = power by ring])

#print axioms RegisteredFailedStage.registered_grid_strain

set_option maxHeartbeats 4500000 in
/-- Every primary pays the native position prices of its own selected modes.
The mean may be nonzero. Its native bound makes its charge nonnegative. -/
theorem registered_primary_movement_necessary {site : Site} {m : ℕ} {K fee : ℝ}
    (primary : PrimaryFeedbackComponents site m K fee) :
    ∀ o y, y ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site primary.selected m o y a) ≤
        K*site.amplitude^(-1/40:ℝ) := by
  intro o y hy
  have mean : 0 ≤ primary.data.meanValue o y :=
    (norm_nonneg (primary.mean.field ((site.chart o).symm y))).trans
      (primary.meanReady o y hy).1.1
  have paid := primary.movement o y hy
  change |Real.sqrt site.amplitude|^(1:ℕ) *
    (primary.data.meanValue o y + ∑ a, primary.data.packetValue o y a) ≤ _ at paid
  rw [pow_one,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    show -3*(0:ℝ)/2 = 0 by ring,Real.rpow_zero,mul_one,
    show ((0:ℝ)+1)/2-1/40 = 1/2+(-1/40) by ring,Real.rpow_add site.positive] at paid
  calc
    _ ≤ ∑ a : Fin primary.count, primary.data.packetValue o y a := by
      apply Finset.sum_le_sum
      intro a _
      exact (registered_primary_position_price_le site primary.selected m o y a
        (primary.data.packetValue o y a)).mpr (primary.modeReady a o y hy).1
    _ ≤ primary.data.meanValue o y + ∑ a, primary.data.packetValue o y a :=
      le_add_of_nonneg_left mean
    _ ≤ _ := (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos site.positive (1/2:ℝ))).mp
      (paid.trans_eq (mul_left_comm K _ _))

#print axioms registered_primary_movement_necessary

set_option maxHeartbeats 18000000 in
/-- Every primary with this selected weight pays its actual first variation
at every observation. Use the installed slot equation, including whatever
transport and mean its producer chose. -/
theorem registered_selected_strain_necessary (site : Site) {m : ℕ} {K fee : ℝ}
    (P : PrimaryFeedbackComponents site m K fee)
    (o : L) (y : X) (hy : y ∈ site.obs o) (u v : X) :
    ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
      (fun t => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference P.selected.weight.field) t u v)
      (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖)) := by
  let W := P.selected.weight
  let ob := site.chart o
  let weights : Fin 4 → QuarticWeight n M := fun _ => W
  let Q := QuarticPacketFamily.ofWeights weights
  let f := fun t => chartTensorField ob (linearStrain (I:=IM) site.σ site.reference W.field) t u v
  have he : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have target : y ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hy
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ W.field := Q.field_smooth 0
  have reg : ContDiffOn ℝ ∞ (chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference W.field)) ob.target := by
    change ContDiffOn ℝ ∞ (chartTensorField ob
      (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference W.field)) ob.target
    rw [chartTensorField_smul]
    exact (chartTensorField_metricCrossTerm_contDiffOn ob he _ _ site.smooth smooth).const_smul _
  have sf : ContDiffOn ℝ ∞ f ob.target :=
    (reg.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))
  obtain ⟨w,hw,pay⟩ := P.componentSolve.exists_weight
  have eq : w = P.selected.weight := hw
  subst w
  obtain ⟨p⟩ := pay o y hy
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have dp : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
  have size (j : ℕ) (hj : j ≤ m) : p.errorPrice j ≤ fee*site.amplitude^(13/8:ℝ) := by
    have h := p.error j hj
    change |Real.sqrt site.amplitude|^(1:ℕ)*p.errorPrice j ≤ fee*site.amplitude^(2+1/8:ℝ) at h
    rw [pow_one,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow] at h
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos site.positive (1/2:ℝ))).mp
    rw [mul_left_comm _ fee,← Real.rpow_add site.positive,show (1/2:ℝ)+13/8 = 2+1/8 by ring]
    exact h
  have bound (j : ℕ) (hj : j ≤ m) :
      site.δ^j * ‖iteratedFDeriv ℝ j f y‖ ≤ fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖) := by
    obtain ⟨slot⟩ := p.slot j hj u v
    have installed := QuarticWeightSlot.install weights site.demand site.reference site.σ
      site.δ ob 0 u v y j (p.errorPrice j) slot
    have b := installed.bound site.smooth nz dp target
    have ident : quarticPacketComponent ob u v
        (quarticDefectCoefficient site.σ site.demand site.reference
          (Q.field 0) (Q.field 1) (Q.field 2) (Q.field 3) 0) = -f := by
      funext t
      rfl
    rw [iteratedFDerivWithin_of_isOpen j ob.open_target target,ident,iteratedFDeriv_neg_apply,norm_neg] at b
    exact b.trans (mul_le_mul_of_nonneg_right (size j hj) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
  refine ⟨sf,sf.of_le (by simp),?_,?_⟩
  · exact (mul_nonneg (pow_nonneg dp 0) (norm_nonneg _)).trans (bound 0 (Nat.zero_le _))
  · intro j hj t ht
    have eq : t = y := Set.mem_singleton_iff.mp ht
    subst t
    exact bound j hj

#print axioms registered_selected_strain_necessary

set_option maxHeartbeats 16000000 in
/-- For the selected zero-mean grid, movement and the actual aggregate
strain are the exact two tests. Necessity permits arbitrary carrier data.
Sufficiency restores the original registered integer phases. -/
theorem registered_primary_selected_iff (site : Site) (W : Weight)
    (zero : W.weight.mean = 0) (m : ℕ) (K fee : ℝ) :
    (∃ P : PrimaryFeedbackComponents site m K fee, P.selected = W) ↔
      (∀ o y, y ∈ site.obs o →
        (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤ K*site.amplitude^(-1/40:ℝ)) ∧
      (∀ o y, y ∈ site.obs o → ∀ u v : X,
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
          (fun t => chartTensorField (site.chart o)
            (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
          (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖))) := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨registered_primary_movement_necessary P,registered_selected_strain_necessary site P⟩
  rintro ⟨move,strain⟩
  obtain ⟨P,sel,_⟩ := registered_primary_with_carrier_of_aggregate_strain site W zero m K fee
    (fun _ => fee*site.amplitude^(13/8:ℝ)) (by
      intro k hk o y hy u v
      have jet := strain o y hy u v
      exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun j hj => jet.budget.2.2 j (hj.trans hk)⟩) move (fun _ _ => le_rfl)
  exact ⟨P,sel⟩

#print axioms registered_primary_selected_iff

set_option maxHeartbeats 3200000 in
private theorem registered_masked_carrier_center
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ mask : X → ℝ) (sc : ContDiff ℝ ∞ χ) (unit : ∀ y, ‖y‖ < 1 → χ y = 1)
    (sm : ContDiff ℝ ∞ mask) (τ : ℝ) (d : Pos) (z : X) :
    let cut := fun y => mask (z+(d:ℝ) • y) * χ (τ • y)
    let c := registeredGroundCarrier m cut 1 d z false
    let s := registeredGroundCarrier m cut 1 d z true
    let δ := (d:ℝ)^2
    ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ s ∧ c z = mask z*δ ∧ s z = 0 ∧
      (∀ u, fderiv ℝ c z u = δ*fderiv ℝ mask z u) ∧
      (∀ u, fderiv ℝ s z u = mask z*m.frequency u) := by
  intro cut c s δ
  let a := registeredGroundCarrier m χ τ d z false
  let b := registeredGroundCarrier m χ τ d z true
  obtain ⟨sa,sb,az,bz,da,db⟩ := registered_ground_carrier m χ sc unit τ d z
  have factor (side : Bool) : registeredGroundCarrier m cut 1 d z side =
      fun x => mask x * registeredGroundCarrier m χ τ d z side x := by
    funext x
    have back : z+(d:ℝ) • GaussianPrimary.offset z d x = x := by
      rw [show (d:ℝ) • GaussianPrimary.offset z d x = x-z from smul_inv_smul₀ d.property.ne' _]
      abel
    simp only [registeredGroundCarrier,cut,one_smul,back]
    ring
  have rc : c = fun y => mask y * a y := factor false
  have rs : s = fun y => mask y * b y := factor true
  have dm := (sm.differentiable (by simp) z).hasFDerivAt
  have dr := dm.mul (sa.differentiable (by simp) z).hasFDerivAt
  have di := dm.mul (sb.differentiable (by simp) z).hasFDerivAt
  rw [rc,rs]
  refine ⟨sm.mul sa,sm.mul sb,by rw [show a z = δ from az],by rw [show b z = 0 from bz,mul_zero],?_,?_⟩
  · intro u
    change fderiv ℝ (fun y => mask y * registeredGroundCarrier m χ τ d z false y) z u = _
    rw [dr.fderiv]
    simp only [da,az,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.zero_apply,smul_eq_mul,δ]
    all_goals ring
  · intro u
    change fderiv ℝ (fun y => mask y * registeredGroundCarrier m χ τ d z true y) z u = _
    rw [di.fderiv]
    simp only [db,bz,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    all_goals ring

#print axioms registered_masked_carrier_center

set_option maxHeartbeats 15000000 in
/-- At the actual center both Taylor tails and the fast phase cancel.
The derivative of the partition mask is the exact surviving term. -/
theorem ReachedGaussianPartition.registered_actual_center_projection
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (d : Pos) (τ : ℝ)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (masked : T.cutoff = fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y))
    (home : T.source = owner i.val)
    (strain : E₀.RegisteredActualStrain R order i a z d θ T U) :
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a θ).val)
    let b := field.angular.right pt 1
    let P := U.spatialSite.sourceProjection site.reference site.σ
    (∀ u v : X, P u v z = (d:ℝ)^4 *
      (fderiv ℝ mask z u*b v + fderiv ℝ mask z v*b u)) ∧
    ((∀ u v : X, P u v z = 0) ↔ fderiv ℝ mask z = 0) := by
  intro mask field pt b P
  obtain ⟨src,_,_,_,_,_,_,_,_,read⟩ := strain
  have mem : z ∈ U.chart.target := by
    rw [FixedGaussianMaterial.chart,src,home]
    exact (interior_subset ((R i.val).source (subset_closure hz))).1
  let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
  let c := registeredGroundCarrier m T.cutoff 1 d z false
  let s := registeredGroundCarrier m T.cutoff 1 d z true
  let δ := (d:ℝ)^2
  have sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have center : c z = mask z*δ ∧ s z = 0 ∧
      (∀ u, fderiv ℝ c z u = δ*fderiv ℝ mask z u) ∧
      (∀ u, fderiv ℝ s z u = mask z*m.frequency u) := by
    dsimp only [c,s]
    rw [masked]
    exact (registered_masked_carrier_center m (R i.val).ground.cut mask
      (R i.val).ground.smoothCut (R i.val).ground.unitCut sm τ d z).2.2
  obtain ⟨cz,sz,dc,ds⟩ := center
  have eq (u v : X) : P u v z = (d:ℝ)^4 *
      (fderiv ℝ mask z u*b v + fderiv ℝ mask z v*b u) := by
    have row := read z mem u v
    change U.spatialSite.sourceProjection site.reference site.σ u v z = _
    rw [row]
    simp only [registeredGaugeTail,sub_self,map_zero,ContinuousLinearMap.zero_apply,
      sub_zero,inner_zero_left,zero_add,mul_zero]
    change (δ*fderiv ℝ c z u+s z*m.frequency u)*b v +
      (δ*fderiv ℝ s z u-c z*m.frequency u)*field.angular.right pt 0 v +
      ((δ*fderiv ℝ c z v+s z*m.frequency v)*b u +
      (δ*fderiv ℝ s z v-c z*m.frequency v)*field.angular.right pt 0 u) = _
    rw [dc u,dc v,ds u,ds v,cz,sz]
    dsimp only [δ]
    ring
  refine ⟨eq,?_,?_⟩
  · intro zero
    have live : pt ∈ field.angular.guard := (R i.val).packet.phasePoint_mem a θ z ((R i.val).subset hz)
    have ind := (registered_native_polarizations (field.angular.physical pt live)).2
    have bn : b ≠ 0 := by
      intro gone
      have h : field.angular.right pt 1 = 0 := gone
      exact one_ne_zero (ind 0 1 (by rw [zero_smul,zero_add,one_smul,h])).2
    obtain ⟨v,hv⟩ : ∃ v, b v ≠ 0 := by
      by_contra! h
      exact bn (ContinuousLinearMap.ext h)
    have both (u w : X) : fderiv ℝ mask z u*b w + fderiv ℝ mask z w*b u = 0 := by
      exact (mul_eq_zero.mp ((eq u w).symm.trans (zero u w))).resolve_left
        (pow_ne_zero _ d.property.ne')
    have vanish : fderiv ℝ mask z v = 0 := by
      have van : fderiv ℝ mask z v*b v = 0 := by linarith only [both v v]
      exact (mul_eq_zero.mp van).resolve_right hv
    apply ContinuousLinearMap.ext
    intro u
    have hu := both u v
    rw [vanish,zero_mul,add_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_right hv
  · intro flat u v
    rw [eq,flat]
    simp

#print axioms ReachedGaussianPartition.registered_actual_center_projection

set_option maxHeartbeats 8500000 in
/-- The LC, normal and phase readings at the central point of this same
material have a prescribed sum, even before any Taylor extension. -/
theorem ReachedGaussianPartition.registered_actual_center_transport
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (d : Pos) (τ : ℝ)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (masked : T.cutoff = fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y))
    (home : T.source = owner i.val)
    (strain : E₀.RegisteredActualStrain R order i a z d θ T U)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) :
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a θ).val)
    let b := field.angular.right pt 1
    ∀ u v : X, (∑ k, primaryGaussianTransportPiece U.spatialSite site.reference site.σ false k u v z) =
      (d:ℝ)^4*(fderiv ℝ mask z u*b v + fderiv ℝ mask z v*b u) := by
  intro mask field pt b u v
  have center := (E₀.registered_actual_center_projection R order i a z hz d τ θ T U
    masked home strain).1 u v
  obtain ⟨src,ctr,_⟩ := strain
  have chart : U.spatialSite.chart = site.chart (owner i.val) := congrArg site.chart (src.trans home)
  have mem : z ∈ U.spatialSite.chart.target := by
    rw [chart]
    exact (interior_subset ((R i.val).source (subset_closure hz))).1
  have imm : Injective (fderiv ℝ (site.reference ∘ (U.spatialSite.chart.symm : X → M)) z) := by
    rw [chart]
    let J := fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z
    intro l r eq
    change J l = J r at eq
    have bound : α * ‖l-r‖ ≤ ‖((site.scale:ℝ)⁻¹ • J) (l-r)‖ := floor.2 _
    rw [ContinuousLinearMap.smul_apply,map_sub,eq,sub_self,smul_zero,norm_zero] at bound
    by_contra ne
    exact (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  have read := primaryGaussianProjection_transport U.spatialSite site.reference
    site.smooth site.σ u v z mem imm
  have atCenter : U.spatialSite.center = z := ctr
  have phase : GaussianPrimary.phase U.spatialSite.covector U.spatialSite.center z /
      (U.spatialSite.width:ℝ)^2 = 0 := by simp [GaussianPrimary.phase,atCenter]
  refine Eq.trans ?_ center
  symm
  simpa only [phase,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,sub_zero] using read

#print axioms ReachedGaussianPartition.registered_actual_center_transport

set_option maxHeartbeats 8200000 in
/-- A necessary estimate for any full-support higher exponent on this
same material. It also covers a center outside the carrier support. -/
theorem ReachedGaussianPartition.registered_actual_center_test
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (d : Pos) (τ : ℝ)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (masked : T.cutoff = fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y))
    (home : T.source = owner i.val)
    (strain : E₀.RegisteredActualStrain R order i a z d θ T U)
    (x : ℝ) (width : (d:ℝ)^2 = site.amplitude^x)
    (u v : X) (k : ℕ) (δ : Pos) (r C : ℝ)
    (paid : ForcingJet k δ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) (site.amplitude^r*C)) :
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a θ).val)
    let b := field.angular.right pt 1
    |fderiv ℝ mask z u*b v + fderiv ℝ mask z v*b u| ≤ site.amplitude^(r-2*x)*C := by
  intro mask field pt b
  have center := (E₀.registered_actual_center_projection R order i a z hz d τ θ T U
    masked home strain).1 u v
  have value : |U.spatialSite.sourceProjection site.reference site.σ u v z| ≤ site.amplitude^r*C := by
    by_cases hit : z ∈ U.body
    · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        paid.budget.2.2 0 (Nat.zero_le _) z hit
    have mem : z ∈ U.chart.target := by
      rw [FixedGaussianMaterial.chart,strain.1,home]
      exact (interior_subset ((R i.val).source (subset_closure hz))).1
    obtain ⟨_,off,read⟩ := registered_joint_form_data U
    have gone : registeredJointForm U z = 0 := (off z hit).eq_of_nhds
    rw [read u v mem]
    change |registeredJointForm U z u v| ≤ _
    rw [gone,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,abs_zero]
    exact paid.budget.2.1
  have fourth : (d:ℝ)^4 = site.amplitude^(2*x) := by
    rw [show (2:ℝ)*x = x+x by ring,Real.rpow_add site.positive,← width]
    ring
  rw [center,abs_mul,abs_of_pos (pow_pos d.property 4),fourth] at value
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos site.positive (2*x))).mp
  rw [← mul_assoc,← Real.rpow_add site.positive,show 2*x+(r-2*x) = r by ring]
  exact value

#print axioms ReachedGaussianPartition.registered_actual_center_test

set_option maxHeartbeats 25000000 in
/-- A constant phase shift gives a constant real linear combination of the
two positions. For any nonzero pair of constant coefficients the central
strain vanishes exactly when the partition mask has zero derivative. -/
theorem ReachedGaussianPartition.registered_actual_center_rotation
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) (d : Pos) (τ : ℝ)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (masked : T.cutoff = fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y))
    (home : T.source = owner i.val)
    (strain : E₀.RegisteredActualStrain R order i a z d θ T U)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (p q : ℝ) (nz : p ≠ 0 ∨ q ≠ 0) :
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let field := (R i.val).packet.original a
    let pt := (z,field.offset z + (R i.val).packet.samplingRadius • ((R i.val).packet.key a θ).val)
    let b := field.angular.right pt
    let l := p • b 1 - q • b 0
    let J := fderiv ℝ (site.reference ∘ (U.chart.symm : X → M)) z
    let W := p • U.nativeReal + q • U.nativeImag
    let P := fun u v : X => site.σ⁻¹ *
      (inner ℝ (J v) (fderiv ℝ W z u) + inner ℝ (J u) (fderiv ℝ W z v))
    (∀ u v : X, P u v = (d:ℝ)^4 *
      (fderiv ℝ mask z u*l v + fderiv ℝ mask z v*l u)) ∧
    ((∀ u v : X, P u v = 0) ↔ fderiv ℝ mask z = 0) := by
  intro mask field pt b l J W P
  obtain ⟨src,_,_,_,_,_,re,im,_⟩ := strain
  let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
  let ξ := m.frequency
  let N := fun k => field.angular.realGround k pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  let δ := (d:ℝ)^2
  let c := registeredGroundCarrier m T.cutoff 1 d z false
  let s := registeredGroundCarrier m T.cutoff 1 d z true
  let g := p • c + q • s
  let f := p • s - q • c
  have maskSmooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have center : ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ s ∧ c z = mask z*δ ∧ s z = 0 ∧
      (∀ u, fderiv ℝ c z u = δ*fderiv ℝ mask z u) ∧
      (∀ u, fderiv ℝ s z u = mask z*ξ u) := by
    dsimp only [c,s]
    rw [masked]
    exact registered_masked_carrier_center m (R i.val).ground.cut mask
      (R i.val).ground.smoothCut (R i.val).ground.unitCut maskSmooth τ d z
  obtain ⟨sc,ss,cz,sz,dc,ds⟩ := center
  have live : pt ∈ field.angular.guard := (R i.val).packet.phasePoint_mem a θ z ((R i.val).subset hz)
  have chart : U.chart = site.chart (owner i.val) := congrArg site.chart (src.trans home)
  have orth (k : Fin 2) (w : X) : inner ℝ (J w) (N k) = 0 := by
    dsimp only [J]
    rw [chart]
    exact (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨w,rfl⟩
  have right (β : StrongDual ℝ X) (w : X) : site.σ⁻¹ * inner ℝ (J w) (lift β) = β w := by
    have ns : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    have eq : inner ℝ (J w) (lift β) = site.σ * β w := by
      dsimp only [J]
      rw [chart]
      exact (registered_slow_column (site:=site) (owner i.val) z β ha floor).2 w
    rw [eq,← mul_assoc,inv_mul_cancel₀ ns,one_mul]
  have same : W = registeredGaugeField g f z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁ := by
    let V := fun r t => registeredGaugeField r t z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    have vr : U.nativeReal = V c s := re
    have vi : U.nativeImag = V s (-c) := im
    dsimp only [W]
    rw [vr,vi]
    funext y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,V,g,f,
      registeredGaugeField,smul_eq_mul]
    module
  have cr := (sc.differentiable (by simp) z).hasFDerivAt
  have si := (ss.differentiable (by simp) z).hasFDerivAt
  have dg : HasFDerivAt g (p • fderiv ℝ c z + q • fderiv ℝ s z) z :=
    (cr.const_smul p).add (si.const_smul q)
  have df : HasFDerivAt f (p • fderiv ℝ s z - q • fderiv ℝ c z) z :=
    (si.const_smul p).sub (cr.const_smul q)
  have first (w : X) : δ*fderiv ℝ g z w + f z*ξ w = p*δ^2*fderiv ℝ mask z w := by
    rw [dg.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,f,
      Pi.sub_apply,Pi.smul_apply,dc,ds,cz,sz,smul_eq_mul]
    ring
  have second (w : X) : δ*fderiv ℝ f z w - g z*ξ w = -q*δ^2*fderiv ℝ mask z w := by
    rw [df.fderiv]
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,g,
      Pi.add_apply,Pi.smul_apply,dc,ds,cz,sz,smul_eq_mul]
    ring
  have eq (u v : X) : P u v = (d:ℝ)^4 *
      (fderiv ℝ mask z u*l v + fderiv ℝ mask z v*l u) := by
    have read := registered_gauge_strain J J 0 (N 0) (N 1) (C 0) (C 1) (lift ξ)
      ξ (b 0) (b 1) z z u v δ site.σ g f dg.differentiableAt df.differentiableAt
      (fun w => ⟨orth 0 w,orth 1 w⟩) (fun w => ⟨right _ w,right _ w,right _ w⟩)
      (fun w => by simp)
    dsimp only [P]
    rw [same,read]
    simp only [registeredGaugeTail,sub_self,sub_zero,ContinuousLinearMap.zero_apply,
      inner_zero_left,zero_add,mul_zero,first,second]
    simp only [l,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,δ]
    ring
  refine ⟨eq,?_,?_⟩
  · intro zero
    have ind := (registered_native_polarizations (field.angular.physical pt live)).2
    have ln : l ≠ 0 := by
      intro gone
      have h : (-q) • b 0 + p • b 1 = 0 := by rw [neg_smul,add_comm,← sub_eq_add_neg]; exact gone
      have cancel := ind (-q) p h
      exact nz.elim (fun hp => hp cancel.2) (fun hq => hq (neg_eq_zero.mp cancel.1))
    obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra! h
      exact ln (ContinuousLinearMap.ext h)
    have both (u w : X) : fderiv ℝ mask z u*l w + fderiv ℝ mask z w*l u = 0 :=
      (mul_eq_zero.mp ((eq u w).symm.trans (zero u w))).resolve_left (pow_ne_zero _ d.property.ne')
    have vanish : fderiv ℝ mask z v = 0 := by
      have van : fderiv ℝ mask z v*l v = 0 := by linarith only [both v v]
      exact (mul_eq_zero.mp van).resolve_right hv
    apply ContinuousLinearMap.ext
    intro u
    have hu := both u v
    rw [vanish,zero_mul,add_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_right hv
  · intro flat u v
    rw [eq,flat]
    simp

#print axioms ReachedGaussianPartition.registered_actual_center_rotation

set_option maxHeartbeats 18000000 in
/-- In the selected zero-mean field, the actual price constrains the
sum with all other centers. It does not constrain the magnitude of a
single material independently of this sum. -/
theorem registered_center_balance (site : Site) (W : Weight) (zero : W.weight.mean = 0)
    (a : Fin W.weight.count) (o : L) (z : X) (hz : z ∈ site.obs o)
    (u v : X) (center : ℝ)
    (eq : chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) z u v = center)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (m : ℕ) (K fee : ℝ)
    (selected : ∃ P : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K fee, P.selected = W) :
    let row := fun j => chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference (W.weight.realField j)) z u v
    |center + ∑ j ∈ Finset.univ.erase a, row j| ≤
      fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖) := by
  intro row
  let ob := site.chart o
  let F : Fin W.weight.count → QuarticMeanField n M :=
    fun j => ⟨W.weight.realField j,W.weight.realSmooth j⟩
  have jet := ((registered_primary_selected_iff (site.withMaterialPhases phase wave)
    W zero m K fee).mp selected).2 o z hz u v
  have full : |chartTensorField ob (linearStrain (I:=IM) site.σ site.reference W.weight.field) z u v| ≤
      fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖) := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      jet.budget.2.2 0 (Nat.zero_le _) z (Set.mem_singleton z)
  have sum : chartTensorField ob (linearStrain (I:=IM) site.σ site.reference W.weight.field) z u v =
      ∑ j, row j := by
    rw [QuarticWeight.field,zero,zero_add]
    exact (finite_normal_mean_strain Finset.univ F site.reference site.σ).2 (ob.symm z)
      (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  have centerEq : center = row a := eq.symm
  rw [centerEq,Finset.add_sum_erase Finset.univ row (Finset.mem_univ a),← sum]
  exact full

#print axioms registered_center_balance

set_option maxHeartbeats 55000000 in
/-- Test the physical sum at each lattice center, with the density,
angular mass and gain appearing in the actual position. All other
letters keep their signs and their original values at that center. -/
theorem ReachedGaussianPartition.registered_grid_center_balance
    (order p : ℕ) (scalar : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (step : Pos) (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band raw F)
    (seen : ∀ y, (R y).active ⊆ site.obs (owner y))
    (gain : E₀.registeredSheetIndex R step → ℝ) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (m : ℕ) (K fee : ℝ) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fresh := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let W : Weight := ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σ q : E₀.registeredSheetIndex R step, Fin 1 × Fin (atoms q.1 q.2).count
    let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
    (∃ P : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K fee, P.selected = W) →
    ∀ (a : Fin W.weight.count) (u v : X),
      let i := (enum a).1.1
      let l := (enum a).1.2
      let Q := atoms i l
      let j := (enum a).2.2
      let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let o := owner i.val
      let field := (R i.val).packet.original loc.1
      let pt := (z,field.offset z + (R i.val).packet.samplingRadius •
        ((R i.val).packet.key loc.1 (Q.point j)).val)
      let b := field.angular.right pt 1
      let mask := materialChartPart (site.chart o) (E₀.amplitude R i)
      let jac := ((step:ℝ)/(d:ℝ))^n
      let strength := ((R i.val).packet.density loc.1:ℝ)*max 0 (E₀.actualStrength R order p scalar i loc.1 d z)
      let magnitude := Real.sqrt (gain (enum a).1)*(Real.sqrt jac*Real.sqrt (Q.weight j*strength))
      let row := fun k => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField k)) z u v
      |magnitude*((d:ℝ)^4*(fderiv ℝ mask z u*b v + fderiv ℝ mask z v*b u)) +
        ∑ k ∈ Finset.univ.erase a, row k| ≤ fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖) := by
  intro d fresh W layout enum selected a u v i l Q j loc z o field pt b mask jac strength magnitude row
  have hz : z ∈ (E₀.equation R i).domain :=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step _).mp loc.2.property)
  obtain ⟨T,U,masked,_,info,strain⟩ := grid i l
  obtain ⟨src,_,home,_,_,_,_,re,im,_⟩ := info j
  have center := (E₀.registered_actual_center_projection R order i loc.1 z hz d (site.amplitude^par.β)
    (Q.point j) (T j) (U j) (masked j) home (strain j)).1 u v
  have scale := (Q.registered_reweighted_position (raw i l) j (U j) step d
    ((R i.val).packet.density loc.1) (E₀.actualStrength R order p scalar i loc.1 d z)
    (gain (enum a).1) re im).1
  have pos : W.weight.realField a = magnitude • (U j).onManifold (U j).nativeReal :=
    (E₀.registered_return_layout R order step d atoms raw gain a).1.trans scale
  have chart : (U j).spatialSite.chart = site.chart o := congrArg site.chart (src.trans home)
  have observed : z ∈ site.obs o := seen i.val hz
  have target : z ∈ (U j).spatialSite.chart.target := by
    rw [chart]
    exact nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale observed
  refine registered_center_balance site W rfl a o z observed u v _ ?_ phase wave m K fee selected
  rw [pos]
  refine (CriticalEmbedding.Endpoint.primary_strain_smul site.reference
    ((U j).onManifold (U j).nativeReal) (U j).real_spec.1 site.σ magnitude (site.chart o) u v z).trans ?_
  have pull := (U j).spatialSite.sourceProjection_eqOn site.reference site.σ u v target
  rw [chart] at pull
  exact congrArg (fun t : ℝ => magnitude*t) (pull.trans center)

#print axioms ReachedGaussianPartition.registered_grid_center_balance

/-- The least native price of the actual mean at one observation. -/
def registeredPrimaryMeanPrice (site : Site) (W : Weight) (m : ℕ)
    (o : L) (z : X) : ℝ :=
  let e := site.chart o
  let f := W.weight.mean
  max ‖f (e.symm z)‖ ((Finset.range (m+2+1)).sup' Finset.nonempty_range_add_one
    (fun i => site.δ^i * ‖iteratedFDerivWithin ℝ (i+1) (f ∘ (e.symm : X → M)) e.target z‖))

theorem registered_primary_mean_price_le (site : Site) (W : Weight) (m : ℕ)
    (o : L) (z : X) (c : ℝ) :
    registeredPrimaryMeanPrice site W m o z ≤ c ↔
      NativePacketBound (site.chart o) z (m+2) site.δ W.weight.mean c := by
  dsimp only [registeredPrimaryMeanPrice]
  rw [max_le_iff,Finset.sup'_le_iff]
  exact ⟨fun h => ⟨h.1,fun i hi => h.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩,
    fun h => ⟨h.1,fun i hi => h.2 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩⟩

theorem registered_primary_mean_price_zero (site : Site) (W : Weight)
    (zero : W.weight.mean = 0) (m : ℕ) (o : L) (y : X) (hy : y ∈ site.obs o) :
    registeredPrimaryMeanPrice site W m o y = 0 := by
  have hit : y ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hy
  apply le_antisymm
  · exact (registered_primary_mean_price_le site W m o y 0).mpr
      (nativePacketBound_off_support W.weight.mean (site.chart o) y hit
        (by simp [zero,tsupport_zero]) (m+2) site.δ)
  exact (norm_nonneg (W.weight.mean ((site.chart o).symm y))).trans (le_max_left _ _)

#print axioms registered_primary_mean_price_le
#print axioms registered_primary_mean_price_zero

set_option maxHeartbeats 10000000 in
/-- Place the actual mean in the first slot of the finite strain sum.
The remaining slots are exactly the installed real fields. -/
theorem registered_primary_any_mean_defect (site : Site) (W : Weight)
    (o : L) (u v : X) :
    (fun y => quarticPacketComponent (site.chart o) u v (0 : TensorSection (I:=IM) (M:=M)) y -
      quarticPacketComponent (site.chart o) u v (linearStrain (I:=IM) site.σ site.reference W.weight.mean) y -
      ∑ j, ((registeredPrimaryCarrierTable site W o).phase j y *
        registeredPrimaryPrincipal site W o j u v y).re) =
      -(fun y => chartTensorField (site.chart o) (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v) := by
  let P : Fin (W.weight.count+1) → QuarticMeanField n M :=
    Fin.cons (α:=fun _ => QuarticMeanField n M) ⟨W.weight.mean,W.weight.meanSmooth⟩
      (fun j => ⟨W.weight.realField j,W.weight.realSmooth j⟩)
  funext y
  have total : chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v =
      quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference W.weight.mean) y +
      ∑ j, quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField j)) y := by
    have sum := (finite_normal_mean_strain Finset.univ P site.reference site.σ).2
      ((site.chart o).symm y) (inverseChartTangent (site.chart o) y u)
      (inverseChartTangent (site.chart o) y v)
    simp only [Fin.sum_univ_succ,P,Fin.cons_zero,Fin.cons_succ] at sum
    exact sum
  have forcing : quarticPacketComponent (site.chart o) u v
      (0 : TensorSection (I:=IM) (M:=M)) y = 0 := rfl
  simp only [Pi.neg_apply,forcing,registered_primary_principal_real,total]
  abel

#print axioms registered_primary_any_mean_defect

set_option maxHeartbeats 24000000 in
/-- Construct the same selected weight with its installed carrier table.
Charge the mean and each real packet their own least native prices. -/
theorem registered_primary_any_mean_with_carrier_of_aggregate_strain (site : Site) (W : Weight)
    (m : ℕ) (K fee : ℝ) (cost : ℕ → ℝ)
    (strain : ∀ k ≤ m, ∀ o z, z ∈ site.obs o → ∀ u v : X,
      ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {z}
        (fun t => chartTensorField (site.chart o)
          (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
        (cost k*(‖u‖*‖v‖)))
    (move : ∀ o z, z ∈ site.obs o →
      registeredPrimaryMeanPrice site W m o z +
        (∑ j, registeredPrimaryPositionPrice site W m o z j) ≤ K*site.amplitude^(-1/40:ℝ))
    (compare : ∀ k ≤ m, cost k ≤ fee*site.amplitude^(13/8:ℝ)) :
    ∃ P : PrimaryFeedbackComponents site m K fee, P.selected = W ∧
      ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable site P.selected o).phase := by
  let mean : QuarticMeanField n M := ⟨W.weight.mean,W.weight.meanSmooth⟩
  let mode : Fin W.weight.count → QuarticModeField n M := fun j =>
    ⟨W.weight.realField j,W.weight.imagField j,W.weight.realSmooth j⟩
  let «D» : QuarticComponentData n L W.weight.count :=
    { wavelength := W.weight.wavelength
      carrier := fun o => (registeredPrimaryCarrierTable site W o).phase
      principal := registeredPrimaryPrincipal site W
      meanValue := registeredPrimaryMeanPrice site W m
      packetValue := registeredPrimaryPositionPrice site W m
      meanError := fun _ _ => cost
      packetError := fun _ _ _ _ => 0 }
  have meanReady : «D».MeanReady site.chart site.obs 0 site.reference site.σ site.δ m mean := by
    intro o z hz
    let e := site.chart o
    have hit : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
    refine ⟨(registered_primary_mean_price_le site W m o z _).mp le_rfl,?_⟩
    intro k hk u v
    have row := ForcingJet.neg e.open_target (Set.singleton_subset_iff.mpr hit) (strain k hk o z hz u v)
    have eq := registered_primary_any_mean_defect site W o u v
    change Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent e u v (0 : TensorSection (I:=IM) (M:=M)) y -
      quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference W.weight.mean) y -
      ∑ j, ((registeredPrimaryCarrierTable site W o).phase j y *
        registeredPrimaryPrincipal site W o j u v y).re) z k site.δ
        (cost k*(‖u‖*‖v‖)))
    rw [eq]
    refine ⟨⟨e.target,e.open_target,hit,(row.smooth z hit).of_le (by simp),?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k e.open_target hit]
    exact row.budget.2.2 k le_rfl z (Set.mem_singleton z)
  have modeReady : ∀ j, «D».ModeReady site.chart site.obs site.reference site.σ site.δ m j (mode j) := by
    intro j o z _hz
    refine ⟨(registered_primary_position_price_le site W m o z j _).mp le_rfl,?_⟩
    intro k _hk u v
    change Nonempty (QuarticModeGerm (mode j) site.reference (site.chart o) u v z k site.σ site.δ
      (W.weight.wavelength j) (0*(‖u‖*‖v‖)) ((registeredPrimaryCarrierTable site W o).phase j)
      (registeredPrimaryPrincipal site W o j u v))
    rw [zero_mul]
    exact registered_primary_principal_germ site W o j u v z k
  refine ⟨⟨W.weight.count,«D»,mean,mode,W.label,meanReady,modeReady,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro o z hz
    change |Real.sqrt site.amplitude|^(1:ℕ) *
      (registeredPrimaryMeanPrice site W m o z + ∑ j, registeredPrimaryPositionPrice site W m o z j) ≤ _
    rw [pow_one,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
      show -3*(0:ℝ)/2 = 0 by ring,Real.rpow_zero,mul_one,
      show ((0:ℝ)+1)/2-1/40 = 1/2+(-1/40) by ring,Real.rpow_add site.positive,
      mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (move o z hz) (Real.rpow_nonneg site.positive.le _)
  · intro o z _hz k hk
    change |Real.sqrt site.amplitude|^(1:ℕ) *
      (cost k + ∑ _j : Fin W.weight.count, (0:ℝ)) ≤ _
    rw [Finset.sum_const_zero,add_zero,pow_one,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow,show (2+1/8:ℝ) = 1/2+13/8 by ring,Real.rpow_add site.positive,
      mul_left_comm fee]
    exact mul_le_mul_of_nonneg_left (compare k hk) (Real.rpow_nonneg site.positive.le _)

#print axioms registered_primary_any_mean_with_carrier_of_aggregate_strain

set_option maxHeartbeats 5000000 in
/-- The installed table pays both parts even if the original producer
used a different demodulation or a nonzero transport. -/
theorem registered_primary_any_mean_movement_necessary {site : Site} {m : ℕ} {K fee : ℝ}
    (primary : PrimaryFeedbackComponents site m K fee) :
    ∀ o y, y ∈ site.obs o →
      registeredPrimaryMeanPrice site primary.selected m o y +
        (∑ a, registeredPrimaryPositionPrice site primary.selected m o y a) ≤
          K*site.amplitude^(-1/40:ℝ) := by
  intro o y hy
  have paid := primary.movement o y hy
  change |Real.sqrt site.amplitude|^(1:ℕ) *
    (primary.data.meanValue o y + ∑ a, primary.data.packetValue o y a) ≤ _ at paid
  rw [pow_one,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    show -3*(0:ℝ)/2 = 0 by ring,Real.rpow_zero,mul_one,
    show ((0:ℝ)+1)/2-1/40 = 1/2+(-1/40) by ring,Real.rpow_add site.positive] at paid
  calc
    _ ≤ primary.data.meanValue o y + ∑ a, primary.data.packetValue o y a := by
      refine add_le_add
        ((registered_primary_mean_price_le site primary.selected m o y _).mpr
          (primary.meanReady o y hy).1) ?_
      exact Finset.sum_le_sum fun a _ =>
        (registered_primary_position_price_le site primary.selected m o y a _).mpr
          (primary.modeReady a o y hy).1
    _ ≤ _ := (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos site.positive (1/2:ℝ))).mp
      (paid.trans_eq (mul_left_comm K _ _))

#print axioms registered_primary_any_mean_movement_necessary

set_option maxHeartbeats 16000000 in
/-- The exact numerical tests also suffice when the carrier of each
component is required to agree with the installed integer phase. -/
theorem registered_primary_any_mean_carrier_iff (site : Site) (W : Weight)
    (m : ℕ) (K fee : ℝ) :
    (∃ P : PrimaryFeedbackComponents site m K fee, P.selected = W ∧
      ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable site P.selected o).phase) ↔
      (∀ o y, y ∈ site.obs o →
        registeredPrimaryMeanPrice site W m o y +
          (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤ K*site.amplitude^(-1/40:ℝ)) ∧
      (∀ o y, y ∈ site.obs o → ∀ u v : X,
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
          (fun t => chartTensorField (site.chart o)
            (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
          (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖))) := by
  constructor
  · rintro ⟨P,rfl,_⟩
    exact ⟨registered_primary_any_mean_movement_necessary P,registered_selected_strain_necessary site P⟩
  rintro ⟨move,strain⟩
  exact registered_primary_any_mean_with_carrier_of_aggregate_strain site W m K fee
    (fun _ => fee*site.amplitude^(13/8:ℝ)) (by
      intro k hk o y hy u v
      have jet := strain o y hy u v
      exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun j hj => jet.budget.2.2 j (hj.trans hk)⟩) move (fun _ _ => le_rfl)

#print axioms registered_primary_any_mean_carrier_iff

set_option maxHeartbeats 8000000 in
/-- The exact movement and aggregate strain tests for any selected weight. -/
theorem registered_primary_any_mean_iff (site : Site) (W : Weight)
    (m : ℕ) (K fee : ℝ) :
    (∃ P : PrimaryFeedbackComponents site m K fee, P.selected = W) ↔
      (∀ o y, y ∈ site.obs o →
        registeredPrimaryMeanPrice site W m o y +
          (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤ K*site.amplitude^(-1/40:ℝ)) ∧
      (∀ o y, y ∈ site.obs o → ∀ u v : X,
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
          (fun t => chartTensorField (site.chart o)
            (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
          (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖))) := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨registered_primary_any_mean_movement_necessary P,registered_selected_strain_necessary site P⟩
  intro h
  obtain ⟨P,sel,_⟩ := (registered_primary_any_mean_carrier_iff site W m K fee).mpr h
  exact ⟨P,sel⟩

#print axioms registered_primary_any_mean_iff

set_option maxHeartbeats 5500000 in
/-- A fixed pair of slots commutes with every derivative of the actual
chart field. Taking the bilinear operator norm preserves the price. -/
theorem registered_chart_jet_of_components {m : ℕ} {δ : Pos} {C : ℝ}
    {U Z : Set X} (op : IsOpen U) (inside : Z ⊆ U)
    (F : X → X →L[ℝ] X →L[ℝ] ℝ) (regular : ContDiffOn ℝ ∞ F U) (hC : 0 ≤ C)
    (slots : ∀ u v : X, ForcingJet m δ U Z (fun y => F y u v) (C*(‖u‖*‖v‖))) :
    ForcingJet m δ U Z F C := by
  refine ⟨regular,regular.of_le (by simp),hC,?_⟩
  intro j hj x hx
  have atPoint : ContDiffAt ℝ j F x := (regular.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
  apply weighted_bilinear_jet_norm_le atPoint δ.property hC
  intro u v
  rw [mul_assoc C]
  exact (slots u v).budget.2.2 j hj x hx

/-- Recover the complete tensor at the observation with the same width,
order and constant, including the case of a zero price. -/
theorem registered_tensor_jet_of_components (e : OpenPartialHomeomorph M X)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    {m : ℕ} {δ : Pos} {z : X} {C : ℝ} (hz : z ∈ e.target)
    (regular : ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target) (hC : 0 ≤ C)
    (slots : ∀ u v : X, ForcingJet m δ e.target {z}
      (fun y => chartTensorField e T.val y u v) (C*(‖u‖*‖v‖))) :
    WeightedJetBound m δ {z} (chartTensorField e T.val) C :=
  (registered_chart_jet_of_components e.open_target (Set.singleton_subset_iff.mpr hz)
    (chartTensorField e T.val) regular hC slots).budget.2

/-- In positive dimension a unit coordinate already certifies the sign
of the price, so no sign hypothesis on the scalar budget is needed. -/
theorem registered_tensor_jet_of_components_pos_dim (hn : 0 < n)
    (e : OpenPartialHomeomorph M X) (T : SymmetricTensorSection (I:=IM) (M:=M))
    {m : ℕ} {δ : Pos} {z : X} {C : ℝ} (hz : z ∈ e.target)
    (regular : ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target)
    (slots : ∀ u v : X, ForcingJet m δ e.target {z}
      (fun y => chartTensorField e T.val y u v) (C*(‖u‖*‖v‖))) :
    WeightedJetBound m δ {z} (chartTensorField e T.val) C := by
  let u : X := EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1:ℝ)
  have hC : 0 ≤ C := by
    simpa only [u,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
      (slots u u).budget.2.1
  exact registered_tensor_jet_of_components e T hz regular hC slots

set_option maxHeartbeats 8000000 in
/-- The selected physical strain already has the required chart regularity.
All phases and the original mean enter the same field before evaluation. -/
theorem registered_strain_tensor_jet (site : Site) (W : Weight)
    {m : ℕ} {δ : Pos} {C : ℝ} (o : L) (z : X) (hz : z ∈ site.obs o) (hC : 0 ≤ C)
    (slots : ∀ u v : X, ForcingJet m δ (site.chart o).target {z}
      (fun y => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v)
      (C*(‖u‖*‖v‖))) :
    WeightedJetBound m δ {z} (chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference W.weight.field)) C := by
  let e := site.chart o
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ W.weight.field :=
    W.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField)
      (fun j _ => W.weight.realSmooth j))
  have reg : ContDiffOn ℝ ∞ (chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference W.weight.field)) e.target := by
    change ContDiffOn ℝ ∞ (chartTensorField e
      (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference W.weight.field)) e.target
    rw [chartTensorField_smul]
    exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth smooth).const_smul _
  exact (registered_chart_jet_of_components e.open_target (Set.singleton_subset_iff.mpr hit)
    _ reg hC slots).budget.2

#print axioms registered_chart_jet_of_components
#print axioms registered_tensor_jet_of_components
#print axioms registered_tensor_jet_of_components_pos_dim
#print axioms registered_strain_tensor_jet

/-- The negative first variation is the exact source for the normal part. -/
def registeredPrimaryOpposite (site : Site) (W : Weight) :
    SymmetricTensorSection (I:=IM) (M:=M) := by
  refine ⟨(-site.σ⁻¹) • metricCrossTerm (I:=IM) site.reference W.weight.field,?_⟩
  intro x
  constructor
  intro u v
  let a := actualVelocity (I:=IM) site.reference x
  let b := actualVelocity (I:=IM) W.weight.field x
  change -site.σ⁻¹*(inner ℝ (a u) (b v)+inner ℝ (b u) (a v)) =
    -site.σ⁻¹*(inner ℝ (a v) (b u)+inner ℝ (b v) (a u))
  rw [real_inner_comm (a v) (b u),real_inner_comm (b v) (a u),add_comm (inner ℝ (b u) (a v))]

theorem registered_primary_opposite_smooth (site : Site) (W : Weight)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField e (registeredPrimaryOpposite site W).val) e.target := by
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ W.weight.field :=
    W.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField)
      (fun j _ => W.weight.realSmooth j))
  change ContDiffOn ℝ ∞ (chartTensorField e
    ((-site.σ⁻¹) • metricCrossTerm (I:=IM) site.reference W.weight.field)) e.target
  rw [chartTensorField_smul]
  exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth smooth).const_smul _

/-- Change exactly the mean. Each registered position, quadrature, label
and wavelength is retained definitionally. -/
def registeredWithMean (W : Weight) (P : QuarticMeanField n M) : Weight :=
  ⟨{ W.weight with mean := P.field, meanSmooth := P.smooth },W.label⟩

set_option maxHeartbeats 9000000 in
theorem registered_primary_mean_add (site : Site) (W : Weight) (zero : W.weight.mean = 0)
    (P : QuarticMeanField n M) (e : OpenPartialHomeomorph M X) (z u v : X) :
    chartTensorField e (linearStrain (I:=IM) site.σ site.reference (registeredWithMean W P).weight.field) z u v =
      -(chartTensorField e (registeredPrimaryOpposite site W).val z u v -
        chartTensorField e (linearStrain (I:=IM) site.σ site.reference P.field) z u v) := by
  let Q : QuarticMeanField n M := ⟨W.weight.field,W.weight.meanSmooth.add
    (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.weight.realField) (fun j _ => W.weight.realSmooth j))⟩
  let pair : Fin 2 → QuarticMeanField n M := ![P,Q]
  have add := (finite_normal_mean_strain Finset.univ pair site.reference site.σ).2
    (e.symm z) (inverseChartTangent e z u) (inverseChartTangent e z v)
  simp only [Fin.sum_univ_two,pair,Matrix.cons_val_zero,Matrix.cons_val_one] at add
  have field : (registeredWithMean W P).weight.field = P.field + W.weight.field := by
    change P.field + ∑ j, W.weight.realField j = P.field + (W.weight.mean + ∑ j, W.weight.realField j)
    rw [zero,zero_add]
  have opposite : chartTensorField e (registeredPrimaryOpposite site W).val z u v =
      -chartTensorField e (linearStrain (I:=IM) site.σ site.reference W.weight.field) z u v :=
    neg_mul _ _
  rw [field,opposite]
  refine Eq.trans add ?_
  change chartTensorField e (linearStrain (I:=IM) site.σ site.reference P.field) z u v +
    chartTensorField e (linearStrain (I:=IM) site.σ site.reference W.weight.field) z u v = _
  abel

#print axioms registered_primary_opposite_smooth
#print axioms registered_primary_mean_add

/-- A velocity price requires one derivative beyond the native order.
This spends one inverse width and uses the exact maximum over orders. -/
theorem registered_primary_mean_price_of_jet (site : Site) (W : Weight)
    (m : ℕ) (a : L) (z : X) (hz : z ∈ (site.chart a).target)
    {d : Pos} (thin : site.δ ≤ (d:ℝ)) (small : (d:ℝ) ≤ 1) {C : ℝ}
    (jet : ForcingJet (m+3) d (site.chart a).target {z}
      (W.weight.mean ∘ ((site.chart a).symm : X → M)) C) :
    registeredPrimaryMeanPrice site W m a z ≤ C/(d:ℝ) := by
  let e := site.chart a
  let f := W.weight.mean ∘ (e.symm : X → M)
  have positive := d.property
  have dp : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
  apply (registered_primary_mean_price_le site W m a z _).mpr
  constructor
  · have value : ‖f z‖ ≤ C := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        jet.budget.2.2 0 (Nat.zero_le _) z (mem_singleton z)
    exact value.trans ((le_div_iff₀ positive).mpr (mul_le_of_le_one_right jet.budget.2.1 small))
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen (i+1) e.open_target hz]
  apply (le_div_iff₀ positive).mpr
  calc
    _ ≤ (d:ℝ)^i * ‖iteratedFDeriv ℝ (i+1) f z‖ * (d:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp thin i) (norm_nonneg _)) positive.le
    _ = (d:ℝ)^(i+1) * ‖iteratedFDeriv ℝ (i+1) f z‖ := by rw [pow_succ]; ring
    _ ≤ C := jet.budget.2.2 (i+1) (Nat.succ_le_succ hi) z (mem_singleton z)

#print axioms registered_primary_mean_price_of_jet

/-- This is the signed kernel remainder of the original primary, formed
with both tangent slots transported and the original squared masks. -/
def ReachedGaussianPartition.registeredPrimaryKernel (W : Weight) (a : L) (u v z : X) : ℝ :=
  -(∑ i, E₀.part i ((site.chart a).symm z) *
    normalKernelRead (registeredOwnerChart R E₀ i) (registeredPrimaryOpposite site W) (site.chart a) z u v)

set_option maxHeartbeats 35000000 in
/-- Choose a single normal field before receiving any observer, derivative
order, phase table or budget. Its sum with the original field has exactly
the residual kernel readings. Its first derivative is priced at the width
at which the source was bought. -/
theorem ReachedGaussianPartition.registered_primary_normal (W : Weight) (zero : W.weight.mean = 0) :
    let T := registeredPrimaryOpposite site W
    let A := fun i : ↥E₀.labels => normalTensorPosition (registeredOwnerChart R E₀ i) T (E₀.part i)
    ∃ P : QuarticMeanField n M, P.field = ∑ i, A i ∧
      (∀ i, tsupport (A i) ⊆ tsupport (E₀.part i : M → ℝ)) ∧
      (∀ a z, z ∈ (site.chart a).target →
        P.field ((site.chart a).symm z) ∈ Installation.PolarGap.firstJetNormal
          (fderiv ℝ (site.reference ∘ ((site.chart a).symm : X → M)) z)) ∧
      (∀ a u v, EqOn
        (fun z => chartTensorField (site.chart a) (linearStrain (I:=IM) site.σ site.reference
          (registeredWithMean W P).weight.field) z u v)
        (E₀.registeredPrimaryKernel R W a u v) (site.chart a).target) ∧
      ∀ a z, z ∈ CenteredGaussianMenu.sourceInterior site a →
      ∀ {J m : ℕ}, m+3 ≤ J → ∀ {d w : Pos}, site.δ ≤ (d:ℝ) → (d:ℝ) ≤ 1 → (d:ℝ) ≤ w →
      E₀.PhysicalBumps R w → ∀ {B K C t : ℝ}, (d:ℝ) ≤ 2*t →
      (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K) →
      WeightedJetBound (m+3) d {z} (chartTensorField (site.chart a) T.val) C →
      registeredPrimaryMeanPrice site (registeredWithMean W P) m a z ≤
        registeredFourthFieldPrice h (m+3) tensor site.atlas ⟨site.window,site.closed,site.inside⟩ B K C / (d:ℝ) := by
  intro T A
  obtain ⟨P,field,support,normal,eq,prices⟩ :=
    E₀.registered_normal_synthesis R T (registered_primary_opposite_smooth site W)
  refine ⟨P,field,support,normal,?_,?_⟩
  · intro a u v z hz
    exact (registered_primary_mean_add site W zero P (site.chart a) z u v).trans
      (congrArg Neg.neg (eq a z hz u v))
  intro a z hz J m high d w fine small thin bumps B K C t fit rows paid
  exact registered_primary_mean_price_of_jet site (registeredWithMean W P) m a z (interior_subset hz).1
    fine small (prices a z hz high small thin bumps fit rows paid)

#print axioms ReachedGaussianPartition.registered_primary_normal

set_option maxHeartbeats 38000000 in
/-- An exact test at the installed phases. The mean is the fixed normal
sum, so it cannot be chosen after inspecting the error. The movement
inequality includes its price in addition to all original mode prices. -/
theorem ReachedGaussianPartition.registered_primary_normal_test (W : Weight)
    (zero : W.weight.mean = 0) (P : QuarticMeanField n M)
    (placed : P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
      (registeredPrimaryOpposite site W) (E₀.part i))
    (phase : Key → M → ℝ) (wave : Key → ℝ) (m : ℕ) (K fee : ℝ) :
    let V := registeredWithMean W P
    let installed := site.withMaterialPhases phase wave
    (∃ p : PrimaryFeedbackComponents installed m K fee, p.selected = V ∧
      ∀ a, p.data.carrier a = (registeredPrimaryCarrierTable installed p.selected a).phase) ↔
    (∀ a z, z ∈ site.obs a →
      registeredPrimaryMeanPrice site V m a z +
        (∑ j, registeredPrimaryPositionPrice site W m a z j) ≤ K*site.amplitude^(-1/40:ℝ)) ∧
    (∀ a z, z ∈ site.obs a → ∀ u v, ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
      (site.chart a).target {z} (E₀.registeredPrimaryKernel R W a u v)
      (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖))) := by
  intro V installed
  obtain ⟨Q,field,_,_,eq,_⟩ := E₀.registered_primary_normal R W zero
  have same : P = Q := by
    have h : P.field = Q.field := placed.trans field.symm
    cases P
    cases Q
    dsimp only at h
    cases h
    rfl
  have read (a : L) (u v : X) : EqOn
      (fun y => chartTensorField (installed.chart a) (linearStrain (I:=IM) installed.σ installed.reference
        V.weight.field) y u v)
      (E₀.registeredPrimaryKernel R W a u v) (site.chart a).target := by
    dsimp only [V]
    rw [same]
    exact eq a u v
  have target (a : L) (z : X) (hz : z ∈ site.obs a) : ({z} : Set X) ⊆ (site.chart a).target :=
    singleton_subset_iff.mpr (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a)
      (site.center a) site.scale hz)
  rw [registered_primary_any_mean_carrier_iff installed V m K fee]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro bound a z hz u v
    exact ForcingJet.congr (site.chart a).open_target (target a z hz) (bound a z hz u v)
      (read a u v).symm
  intro bound a z hz u v
  exact ForcingJet.congr (site.chart a).open_target (target a z hz) (bound a z hz u v) (read a u v)

#print axioms ReachedGaussianPartition.registered_primary_normal_test

set_option maxHeartbeats 42000000 in
/-- Buy the actual mean displacement using the source component jets.
The last estimate tests only the signed sum of the residual kernel
readings. The carrier table is installed after fixing all fields. -/
theorem ReachedGaussianPartition.registered_primary_normal_payment (W : Weight)
    (zero : W.weight.mean = 0) (m J : ℕ) (high : m+3 ≤ J)
    (d w : Pos) (fine : site.δ ≤ (d:ℝ)) (small : (d:ℝ) ≤ 1) (thin : (d:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w) (B K t : ℝ) (fit : (d:ℝ) ≤ 2*t)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (inside : ∀ a, site.obs a ⊆ CenteredGaussianMenu.sourceInterior site a)
    (C : L → X → ℝ) (nonneg : ∀ a z, z ∈ site.obs a → 0 ≤ C a z)
    (source : ∀ a z, z ∈ site.obs a → ∀ u v : X, ForcingJet (m+3) d (site.chart a).target {z}
      (fun y => chartTensorField (site.chart a)
        (linearStrain (I:=IM) site.σ site.reference W.weight.field) y u v)
      (C a z*(‖u‖*‖v‖))) :
    let T := registeredPrimaryOpposite site W
    let price := fun a z => registeredFourthFieldPrice h (m+3) tensor site.atlas
      ⟨site.window,site.closed,site.inside⟩ B K (C a z) / (d:ℝ)
    ∃ P : QuarticMeanField n M,
      P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i) T (E₀.part i) ∧
      (∀ a z, z ∈ (site.chart a).target →
        P.field ((site.chart a).symm z) ∈ Installation.PolarGap.firstJetNormal
          (fderiv ℝ (site.reference ∘ ((site.chart a).symm : X → M)) z)) ∧
      (∀ a z, z ∈ site.obs a → registeredPrimaryMeanPrice site (registeredWithMean W P) m a z ≤ price a z) ∧
      ∀ M₀ fee : ℝ,
      (∀ a z, z ∈ site.obs a →
        price a z + (∑ j, registeredPrimaryPositionPrice site W m a z j) ≤ M₀*site.amplitude^(-1/40:ℝ)) →
      (∀ a z, z ∈ site.obs a → ∀ u v, ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
        (site.chart a).target {z} (E₀.registeredPrimaryKernel R W a u v)
        (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖))) →
      ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let installed := site.withMaterialPhases phase wave
        ∃ p : PrimaryFeedbackComponents installed m M₀ fee, p.selected = registeredWithMean W P ∧
          ∀ a, p.data.carrier a = (registeredPrimaryCarrierTable installed p.selected a).phase := by
  intro T price
  obtain ⟨P,field,_,normal,_,paid⟩ := E₀.registered_primary_normal R W zero
  have mean (a : L) (z : X) (hz : z ∈ site.obs a) :
      registeredPrimaryMeanPrice site (registeredWithMean W P) m a z ≤ price a z := by
    let e := site.chart a
    have hit : z ∈ e.target := (interior_subset (inside a hz)).1
    have he : e ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    refine paid a z (inside a hz) high fine small thin bumps fit rows
      (registered_tensor_jet_of_components e T hit (registered_primary_opposite_smooth site W e he)
        (nonneg a z hz) ?_)
    intro u v
    have neg := ForcingJet.neg e.open_target (singleton_subset_iff.mpr hit) (source a z hz u v)
    apply ForcingJet.congr e.open_target (singleton_subset_iff.mpr hit) neg
    intro y _
    exact neg_mul _ _
  refine ⟨P,field,normal,mean,?_⟩
  intro M₀ fee movement comparison phase wave installed
  refine (E₀.registered_primary_normal_test R W zero P field phase wave m M₀ fee).mpr ⟨?_,comparison⟩
  intro a z hz
  exact (add_le_add (mean a z hz) le_rfl).trans (movement a z hz)

#print axioms ReachedGaussianPartition.registered_primary_normal_payment

end GaugeNodeBudget
end GaugeFeedbackRows
end GaugeCubatureResolve
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
