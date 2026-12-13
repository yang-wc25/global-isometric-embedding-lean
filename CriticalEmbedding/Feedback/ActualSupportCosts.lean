import CriticalEmbedding.Feedback.GaugeNodeBudget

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

/-- The two Taylor remainders and the two slow channels of the gauge
identity, evaluated on the same support. -/
def registeredGaugeSupportPrice (N : ℕ) (Z : Set X)
    (F : X → X →L[ℝ] Y) (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (χ : X → ℝ)
    (d : Pos) (z : X) (b : Fin 2 → StrongDual ℝ X) (σ : ℝ) (u v : X) : ℝ :=
  let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  let h := fun x => x-z
  let c := registeredGroundCarrier m χ 1 d z false
  let s := registeredGroundCarrier m χ 1 d z true
  let r := registeredWindowCost N δ Z h
  let R₁ := registeredWindowCost N δ Z (fun x => F x-J)
  let R₂ := registeredWindowCost N δ Z (fun x => F x-J-H (h x))
  let «D» := registeredWindowCost (N+1) δ Z c
  let E := registeredWindowCost (N+1) δ Z s
  let K := fun i => registeredWindowCost (N+1) ⟨1,one_pos⟩ (GaussianPrimary.offset z d '' Z)
    (registeredGaugeSignal m χ i)
  let P := registeredGaugeTailCost N δ r R₁ R₂ «D» E A B C₀ C₁ L₀ L₁
  let W := fun w : X => (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖w‖*(K false+K true)
  let S := fun w t : X => |b 1 t| * W w + |b 0 t| * W w
  |σ⁻¹| * (P u v+P v u) + S u v + S v u

/-- The derivative of the reference map in the original chart is smooth
throughout the target of the corrected material. -/
theorem registered_reference_fderiv_on_target {site : Site} (T U : FixedGaussianMaterial site)
    (src : U.source = T.source) :
    ContDiffOn ℝ ∞ (fderiv ℝ (site.reference ∘ (T.chart.symm : X → M))) U.chart.target := by
  have charts : U.chart = T.chart := congrArg site.chart src
  have sf : ContDiffOn ℝ ∞ (site.reference ∘ (T.chart.symm : X → M)) T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  rw [charts]
  exact sf.fderiv_of_isOpen T.chart.open_target (m:=∞) (by simp)

/-- Evaluate the support price using the actual mark, the two original
normal vectors, the lifted covectors and the corrected support. -/
def ReachedGaussianPartition.registeredActualSupportPrice
    (order N : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (T U : FixedGaussianMaterial site) (u v : X) : ℝ :=
  let G := E₀.gaussian R order i
  let F := fderiv ℝ (site.reference ∘ (T.chart.symm : X → M))
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let normal := fun k => field.angular.realGround k pt
  let m := (G.menu a).mark θ ((d:ℝ),z)
  let ξ := m.frequency
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  registeredGaugeSupportPrice N U.body F (F z) (fderiv ℝ F z) (normal 0) (normal 1)
    (C 0) (C 1) L₀ L₁ m T.cutoff d z b site.σ u v

set_option maxHeartbeats 16000000 in
/-- The strain identity on the whole chart pays for the physical
projection on the entire corrected support at the squared width. -/
theorem ReachedGaussianPartition.registered_actual_support_cost
    (order N : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (T U : FixedGaussianMaterial site) (small : (d:ℝ) ≤ 1)
    (strain : E₀.RegisteredActualStrain R order i a z d θ T U) (u v : X) :
    ForcingJet N ⟨(d:ℝ)^2,pow_pos d.property _⟩ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v)
      (E₀.registeredActualSupportPrice R order N i a z d θ T U u v) := by
  obtain ⟨src,_,_,_,_,_,_,_,_,identity⟩ := strain
  let G := E₀.gaussian R order i
  let F := fderiv ℝ (site.reference ∘ (T.chart.symm : X → M))
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let normal := fun k => field.angular.realGround k pt
  let m := (G.menu a).mark θ ((d:ℝ),z)
  let ξ := m.frequency
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  exact registered_gauge_support_cost N U.chart.target U.body U.chart.open_target U.target
    (primaryCutoffBody_compact U.cutoff U.compact U.center U.width)
    F (registered_reference_fderiv_on_target T U src) (F z) (fderiv ℝ F z)
    (normal 0) (normal 1) (C 0) (C 1) L₀ L₁ m T.cutoff T.regular d small z u v b site.σ
    (U.spatialSite.sourceProjection site.reference site.σ u v) (fun y hy => identity y hy u v)

#print axioms ReachedGaussianPartition.registered_actual_support_cost

/-- A common price before the lattice points and angles are chosen. -/
def registeredStrainTariff (k : ℕ) (ref sig value P K σ : ℝ) : ℝ :=
  let fast := (2:ℝ)^(k+1)*(max 1 value)^(k+1)*(sig+sig)
  let slow := (2:ℝ)^k*(max 1 value)^k*(sig+sig)
  let tail := ((2:ℝ)^k)^2*fast*(ref*(value+value)+ref*(P+P+2*(value*P+value*P)))
  |σ⁻¹|*(tail+tail) + (K*slow+K*slow) + (K*slow+K*slow)

set_option maxHeartbeats 9500000 in
/-- Price both orders of the physical source row on the original mask. -/
theorem registered_gauge_support_price_le (N : ℕ) (O Z : Set X)
    (op : IsOpen O) (compact : IsCompact Z)
    (F : X → X →L[ℝ] Y) (sf : ContDiffOn ℝ ∞ F O)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (χ : X → ℝ) (regular : ContDiff ℝ ∞ χ)
    (d : Pos) (small : (d:ℝ) ≤ 1) (z : X) (b : Fin 2 → StrongDual ℝ X)
    (σ ρ ref sig value P K : ℝ) (wide : (d:ℝ) ≤ ρ)
    (cover : Z ⊆ Metric.closedBall z ρ) (inside : Metric.closedBall z ρ ⊆ O)
    (freq : ‖m.frequency‖ ≤ value) (n₀ : ‖A‖ ≤ value) (n₁ : ‖B‖ ≤ value)
    (p₀ : ‖C₀‖ ≤ P) (p₁ : ‖C₁‖ ≤ P) (l₀ : ‖L₀‖ ≤ value*P) (l₁ : ‖L₁‖ ≤ value*P)
    (price : max ‖b 0‖ ‖b 1‖ ≤ K)
    (signal : ∀ j, ForcingJet (N+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
      (registeredGaugeSignal m χ j) sig)
    (u v : X) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let ball := Metric.closedBall z ρ
    registeredWindowCost N δ ball (fderiv ℝ F) ≤ ref →
    registeredWindowCost N δ ball (fderiv ℝ (fderiv ℝ F)) ≤ ref →
    registeredGaugeSupportPrice N Z F (F z) (fderiv ℝ F z) A B C₀ C₁ L₀ L₁ m χ d z b σ u v ≤
      ρ^2 * registeredStrainTariff N ref sig value P K σ * (‖u‖*‖v‖) := by
  intro δ ball first second
  have dp : 0 < (d:ℝ) := d.property
  have rp := dp.le.trans wide
  have step : (δ:ℝ) ≤ ρ := by
    change (d:ℝ)^2 ≤ ρ
    rw [pow_two]
    exact (mul_le_of_le_one_right dp.le small).trans wide
  have rn := (registered_window_cost_nonneg N δ ball (fderiv ℝ F)).trans first
  have sn := (signal false).budget.2.1
  have k₀ : ‖b 0‖ ≤ K := (le_max_left _ _).trans price
  have k₁ : ‖b 1‖ ≤ K := (le_max_right _ _).trans price
  have kn : 0 ≤ K := (norm_nonneg (b 0)).trans k₀
  let fast := (2:ℝ)^(N+1)*(max 1 value)^(N+1)*(sig+sig)
  let slow := (2:ℝ)^N*(max 1 value)^N*(sig+sig)
  let tail := ((2:ℝ)^N)^2*fast*(ref*(value+value)+ref*(P+P+2*(value*P+value*P)))
  let κ (j : Bool) := registeredWindowCost (N+1) ⟨1,one_pos⟩ (GaussianPrimary.offset z d '' Z)
    (registeredGaugeSignal m χ j)
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset z d) := (contDiff_id.sub contDiff_const).const_smul _
  have cap (j : Bool) : κ j ≤ sig := (registered_window_jet (N+1) ⟨1,one_pos⟩
    (GaussianPrimary.offset z d '' Z) univ (registeredGaugeSignal m χ j)
    (compact.image so.continuous) isOpen_univ (subset_univ _) (signal j).smooth).2 sig (signal j)
  have κnn (j : Bool) : 0 ≤ κ j := registered_window_cost_nonneg (N+1) ⟨1,one_pos⟩
    (GaussianPrimary.offset z d '' Z) (registeredGaugeSignal m χ j)
  have knn := add_nonneg (κnn false) (κnn true)
  have fpos : (0:ℝ) ≤ max 1 ‖m.frequency‖ := zero_le_one.trans (le_max_left _ _)
  have vpos : (0:ℝ) ≤ max 1 value := zero_le_one.trans (le_max_left _ _)
  have p2 (k : ℕ) : (0:ℝ) ≤ 2^k := by positivity
  have scale (k : ℕ) :
      (2:ℝ)^k*(max 1 ‖m.frequency‖)^k*(κ false+κ true) ≤
        2^k*(max 1 value)^k*(sig+sig) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ fpos (max_le_max (le_refl (1:ℝ)) freq) k) (p2 k))
      (add_le_add (cap false) (cap true)) knn (mul_nonneg (p2 k) (pow_nonneg vpos k))
  have carrier (j : Bool) :
      registeredWindowCost (N+1) δ Z (registeredGroundCarrier m χ 1 d z j) ≤ (δ:ℝ)*fast :=
    (registered_gauge_carrier_cost m χ regular d small z Z compact (N+1) j).trans
      (mul_le_mul_of_nonneg_left (scale (N+1)) δ.property.le)
  have coord := registered_gauge_coordinate_cost N δ z ρ step Z compact cover
  obtain ⟨r₁,r₂⟩ := registered_gauge_reference_cost N δ z ρ step O Z op compact cover inside F sf
  have one := r₁.trans (mul_le_mul_of_nonneg_left first rp)
  have two := r₂.trans (mul_le_mul_of_nonneg_left second (sq_nonneg ρ))
  have tariff : registeredGaugeTailPrice N ref ref fast A B C₀ C₁ L₀ L₁ ≤ tail := by
    have fnn : 0 ≤ fast :=
      mul_nonneg (mul_nonneg (p2 (N+1)) (pow_nonneg vpos (N+1))) (add_nonneg sn sn)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add n₀ n₁) rn)
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add p₀ p₁)
          (mul_le_mul_of_nonneg_left (add_le_add l₀ l₁) (by norm_num : (0:ℝ) ≤ 2))) rn))
      (mul_nonneg (sq_nonneg ((2:ℝ)^N)) fnn)
  let radiusCost := registeredWindowCost N δ Z (fun x => x-z)
  let rem₁ := registeredWindowCost N δ Z (fun x => F x-F z)
  let rem₂ := registeredWindowCost N δ Z (fun x => F x-F z-fderiv ℝ F z (x-z))
  let fee (j : Bool) := registeredWindowCost (N+1) δ Z (registeredGroundCarrier m χ 1 d z j)
  have hr : 0 ≤ radiusCost := registered_window_cost_nonneg N δ Z (fun x => x-z)
  have h₁ : 0 ≤ rem₁ := registered_window_cost_nonneg N δ Z (fun x => F x-F z)
  have h₂ : 0 ≤ rem₂ := registered_window_cost_nonneg N δ Z
    (fun x => F x-F z-fderiv ℝ F z (x-z))
  have hfee (j : Bool) : 0 ≤ fee j :=
    registered_window_cost_nonneg (N+1) δ Z (registeredGroundCarrier m χ 1 d z j)
  let cost := registeredGaugeTailCost N δ radiusCost rem₁ rem₂ (fee false) (fee true)
    A B C₀ C₁ L₀ L₁
  have pay (w t : X) : cost w t ≤ ρ^2*tail*‖w‖*‖t‖ := by
    have raw := registered_gauge_tail_cost_le N δ ρ radiusCost rem₁ rem₂ (fee false) (fee true)
      ref ref fast A B C₀ C₁ L₀ L₁ w t step hr h₁ h₂ (hfee false) (hfee true)
      coord one two (carrier false) (carrier true)
    exact raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left tariff (sq_nonneg ρ)) (norm_nonneg w)) (norm_nonneg t))
  let W := fun w : X => (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖w‖*(κ false+κ true)
  have cube : (d:ℝ)^3 ≤ ρ^2 := by
    change (d:ℝ)^(2+1) ≤ ρ^2
    rw [pow_succ (d:ℝ) 2]
    exact (mul_le_of_le_one_right (sq_nonneg (d:ℝ)) small).trans (pow_le_pow_left₀ dp.le wide 2)
  let rawSlow := (2:ℝ)^N*(max 1 ‖m.frequency‖)^N*(κ false+κ true)
  have rawNN : 0 ≤ rawSlow :=
    mul_nonneg (mul_nonneg (p2 N) (pow_nonneg fpos N)) knn
  have row (w : X) : W w = (d:ℝ)^3*rawSlow*‖w‖ := by
    dsimp only [W,rawSlow]
    ring
  have slowCap (w : X) : W w ≤ ρ^2*slow*‖w‖ := by
    rw [row w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul cube (scale N) rawNN (sq_nonneg ρ))
      (norm_nonneg w)
  have channel (j : Fin 2) (hj : ‖b j‖ ≤ K) (w t : X) :
      |b j t| * W w ≤ (K*‖t‖)*(ρ^2*slow*‖w‖) := by
    have term : |b j t| ≤ K*‖t‖ := by
      rw [← Real.norm_eq_abs]
      exact ((b j).le_opNorm t).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg t))
    have wp : 0 ≤ W w := by
      rw [row w]
      exact mul_nonneg (mul_nonneg (pow_nonneg dp.le 3) rawNN) (norm_nonneg w)
    exact mul_le_mul term (slowCap w) wp (mul_nonneg kn (norm_nonneg t))
  have pair (w t : X) := add_le_add (channel 1 k₁ w t) (channel 0 k₀ w t)
  change |σ⁻¹|*(cost u v+cost v u) +
      (|b 1 v|*W u+|b 0 v|*W u) + (|b 1 u|*W v+|b 0 u|*W v) ≤
    ρ^2*(|σ⁻¹|*(tail+tail)+(K*slow+K*slow)+(K*slow+K*slow))*(‖u‖*‖v‖)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (pay u v) (pay v u)) (abs_nonneg σ⁻¹)) (pair u v)) (pair v u)).trans ?_
  exact le_of_eq (by ring)

#print axioms registered_gauge_support_price_le

/-- The scale used to recover the two reference derivatives cancels
against the physical normalization in the fast part of the tariff.
The two slow channels already have no scale factor. -/
theorem registered_strain_tariff_cancel (site : Site) (k : ℕ)
    (weightL sig value K α : ℝ) :
    registeredStrainTariff k ((site.scale:ℝ)*max 1 weightL) sig value (K/α) K site.σ =
      registeredStrainTariff k (max 1 weightL) sig value (K/α) K site.slope := by
  have cancel : |site.σ⁻¹| * (site.scale:ℝ) = |site.slope⁻¹| := by
    change |((site.scale:ℝ)*site.slope)⁻¹| * (site.scale:ℝ) = |site.slope⁻¹|
    rw [mul_inv_rev,abs_mul,abs_of_pos (inv_pos.mpr site.scale.property),
      mul_assoc,inv_mul_cancel₀ site.scale.property.ne',mul_one]
  have pair (p r u v : ℝ) :
      |site.σ⁻¹| * (p*((site.scale:ℝ)*r*u+(site.scale:ℝ)*r*v) +
        p*((site.scale:ℝ)*r*u+(site.scale:ℝ)*r*v)) =
      |site.slope⁻¹| * (p*(r*u+r*v)+p*(r*u+r*v)) := by
    rw [← cancel]
    ring
  dsimp only [registeredStrainTariff]
  rw [pair]

#print axioms registered_strain_tariff_cancel

/-- A common unit-width bound for the first two derivatives of the
reference differential over the fixed chart window. -/
def registeredStrainReferencePrice (site : Site) (o : L) (N : ℕ) : ℝ :=
  let F := fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))
  let W := (site.chart o) '' site.window o
  max (registeredWindowCost N ⟨1,one_pos⟩ W (fderiv ℝ F))
    (registeredWindowCost N ⟨1,one_pos⟩ W (fderiv ℝ (fderiv ℝ F)))

set_option maxHeartbeats 6000000 in
/-- Any closed ball in this window inherits both bounds at every
positive width at most one. -/
theorem registered_strain_reference_price (site : Site) (o : L) (N : ℕ) (δ : Pos)
    (small : (δ:ℝ) ≤ 1) (z : X) (ρ : ℝ)
    (inside : Metric.closedBall z ρ ⊆ (site.chart o) '' site.window o) :
    let F := fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))
    let B := Metric.closedBall z ρ
    registeredWindowCost N δ B (fderiv ℝ F) ≤ registeredStrainReferencePrice site o N ∧
      registeredWindowCost N δ B (fderiv ℝ (fderiv ℝ F)) ≤ registeredStrainReferencePrice site o N := by
  intro F B
  let W := (site.chart o) '' site.window o
  let O := (site.chart o).target
  let e : Pos := ⟨1,one_pos⟩
  have src : site.window o ⊆ (site.chart o).source := site.inside o
  have compact : IsCompact W :=
    (site.closed o).isCompact.image_of_continuousOn ((site.chart o).continuousOn.mono src)
  have sub : W ⊆ O := by
    rintro _ ⟨p,hp,rfl⟩
    exact (site.chart o).map_source (src hp)
  have op : IsOpen O := (site.chart o).open_target
  have atlas : (site.chart o) ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) O :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn
  have sf : ContDiffOn ℝ ∞ F O := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have s₁ := sf.fderiv_of_isOpen op (m:=∞) (by simp)
  have s₂ := s₁.fderiv_of_isOpen op (m:=∞) (by simp)
  have ratio : (δ:ℝ)/(e:ℝ) ≤ 1 := (div_le_one e.property).mpr small
  have bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g : X → V) (sg : ContDiffOn ℝ ∞ g O) :
      registeredWindowCost N δ B g ≤ registeredWindowCost N e W g := by
    have raw := (registered_window_jet N e W O g compact op sub sg).1
    apply (registered_window_jet N δ B O g (isCompact_closedBall z ρ) op (inside.trans sub) sg).2
    simpa only [max_eq_left ratio,one_pow,one_mul] using
      raw.change_width (v:=δ) (le_refl N) (Subset.refl O) inside
  exact ⟨(bound _ s₁).trans (le_max_left _ _), (bound _ s₂).trans (le_max_right _ _)⟩

#print axioms registered_strain_reference_price

set_option maxHeartbeats 12000000 in
/-- The actual mask can only reduce the physical cutoff body. Its radius
is the dilation of the original Euclidean cutoff, including the boundary. -/
theorem ReachedGaussianPartition.registered_masked_body_ball
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (T U : FixedGaussianMaterial site) (τ : ℝ) (tp : 0 < τ)
    (masked : T.cutoff = fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y))
    (strain : E₀.RegisteredActualStrain R order i a z d θ T U) :
    U.body ⊆ Metric.closedBall z (2*(d:ℝ)/τ) := by
  obtain ⟨_,ctr,wd,_,co,_⟩ := strain
  have sub : tsupport U.cutoff ⊆ tsupport (fun v => (R i.val).ground.cut (τ • v)) := by
    rw [co,masked]
    apply closure_mono
    intro v hv
    exact (mul_ne_zero_iff.mp hv).2
  change primaryCutoffBody U.cutoff U.center U.width ⊆ _
  rw [ctr,wd]
  rintro _ ⟨y,hy,rfl⟩
  have live : τ • y ∈ tsupport (R i.val).ground.cut :=
    tsupport_comp_subset_preimage (R i.val).ground.cut (continuous_const_smul τ) (sub hy)
  have bound := (R i.val).ground.cutSupport live
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos tp,mul_comm] at bound
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos d.property]
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ tp).mpr bound) d.property.le).trans_eq
    (by ring)

set_option maxHeartbeats 12000000 in
/-- The same admission used at placement moves the whole unmasked ball
inside the source chart and the image of its original physical window. -/
theorem ReachedGaussianPartition.registered_admitted_ball
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (admitted : E₀.admitsBand R order par x site.amplitude i a) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let B := Metric.closedBall z (2*(d:ℝ)/τ)
    let e := site.chart (owner i.val)
    B ⊆ e.target ∧ B ⊆ e '' site.window (owner i.val) := by
  intro d τ B e
  let G := E₀.gaussian R order i
  let q := (d:ℝ)/τ
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have qp : 0 < q := div_pos d.property tp
  have cap : |q| ≤ (G.plan a).tube.cap := by
    have actual : q = site.amplitude^(x/2-par.β) := par.growing_radius_identity site.positive
    rw [abs_of_pos qp,actual]
    exact admitted.2.2.1
  have active : z ∈ (G.plan a).tube.centerWindow := (G.plan a).tube.centers (subset_closure hz)
  have full : tsupport (G.menu a).cutoff = Metric.closedBall (0:X) 2 := by
    change tsupport (R i.val).ground.cut = _
    rw [cut]
    exact (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:X)).tsupport_eq
  have live : B ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val) := by
    intro y hy
    let v := q⁻¹ • (y-z)
    have support : v ∈ tsupport (G.menu a).cutoff := by
      rw [full,Metric.mem_closedBall,dist_zero_right]
      change ‖q⁻¹ • (y-z)‖ ≤ 2
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr qp),inv_mul_le_iff₀ qp]
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hy).trans_eq (by dsimp only [q]; ring)
    have hit := (G.plan a).tube.flight q cap z active v (Or.inl support)
    have back : z + q • v = y := by
      dsimp only [v]
      rw [smul_smul,mul_inv_cancel₀ qp.ne',one_smul,add_comm,sub_add_cancel]
    rw [back] at hit
    exact hit
  refine ⟨fun _ hy => (interior_subset (live hy)).1,?_⟩
  intro y hy
  have inside := interior_subset (live hy)
  exact ⟨e.symm y,inside.2,e.right_inv inside.1⟩

#print axioms ReachedGaussianPartition.registered_masked_body_ball
#print axioms ReachedGaussianPartition.registered_admitted_ball

set_option maxHeartbeats 45000000 in
/-- Price the same corrected field using the two reference bounds on its physical ball. -/
theorem ReachedGaussianPartition.registered_actual_strain_jet_of_reference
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
    (admitted : E₀.admitsBand R order par x site.amplitude i a)
    (w : Pos) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w) (M₀ : ℝ) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let ρ := 2*(d:ℝ)/τ
    let fee := registeredStrainTariff k M₀
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.σ
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let J := fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M))
    (registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ J) ≤ M₀ ∧
      registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ (fderiv ℝ J)) ≤ M₀) →
    T.cutoff = (fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y)) →
    T.source = owner i.val →
    E₀.RegisteredActualStrain R order i a z d θ T U →
    ∀ u v : X, ForcingJet k ⟨(d:ℝ)^2,pow_pos d.property _⟩ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) (ρ^2*fee*(‖u‖*‖v‖)) := by
  intro d τ ρ fee δ J refPaid masked home strain u v
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have small : (d:ℝ) ≤ 1 := admitted.1
  have wide : (d:ℝ) ≤ ρ := (le_div_iff₀ tp).mpr
    ((mul_le_of_le_one_right d.property.le tone).trans
      (le_mul_of_one_le_left d.property.le (by norm_num)))
  have cover := E₀.registered_masked_body_ball R order i a z d θ T U τ tp masked strain
  obtain ⟨inside,_⟩ := E₀.registered_admitted_ball R order i a z hz par cut admitted
  have charts : T.chart = site.chart (owner i.val) := congrArg site.chart home
  have source : U.source = T.source := by
    obtain ⟨src,_⟩ := strain
    exact src
  have same : U.chart = T.chart := congrArg site.chart source
  have into : Metric.closedBall z ρ ⊆ U.chart.target := by
    rw [same,charts]
    exact inside
  let F := fderiv ℝ (site.reference ∘ (T.chart.symm : X → M))
  have paidRef : registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ F) ≤ M₀ ∧
      registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ (fderiv ℝ F)) ≤ M₀ := by
    unfold F
    rw [charts]
    exact refPaid
  let Z := GaussianPrimary.offset z d '' U.body
  let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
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
  have ca : ‖N 0‖ ≤ value := by
    rw [← rc]
    exact size.2.2.2.1
  have cb : ‖N 1‖ ≤ value := by
    rw [← ic]
    exact size.2.2.2.2
  have price : max ‖b 0‖ ‖b 1‖ ≤ K := (right z (A.subset hz) a (A.packet.key a θ)).2
  apply (E₀.registered_actual_support_cost R order k i a z d θ T U small strain u v).increase
  exact registered_gauge_support_price_le k U.chart.target U.body U.chart.open_target
    (primaryCutoffBody_compact U.cutoff U.compact U.center U.width)
    F (registered_reference_fderiv_on_target T U source) (N 0) (N 1) (C 0) (C 1) L₀ L₁
    m T.cutoff T.regular d small z b site.σ ρ M₀
    (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K wide cover into
    size.1 ca cb (v₀.trans uniform) (v₁.trans uniform) (h₀.trans hn) (h₁.trans hn) price sig
    u v paidRef.1 paidRef.2

#print axioms ReachedGaussianPartition.registered_actual_strain_jet_of_reference

set_option maxHeartbeats 45000000 in
/-- A compact chart-window estimate for an arbitrary admitted placement. -/
theorem ReachedGaussianPartition.registered_actual_strain_jet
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
    (admitted : E₀.admitsBand R order par x site.amplitude i a)
    (w : Pos) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let ρ := 2*(d:ℝ)/τ
    let fee := registeredStrainTariff k (registeredStrainReferencePrice site (owner i.val) k)
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.σ
    T.cutoff = (fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y)) →
    T.source = owner i.val →
    E₀.RegisteredActualStrain R order i a z d θ T U →
    ∀ u v : X, ForcingJet k ⟨(d:ℝ)^2,pow_pos d.property _⟩ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) (ρ^2*fee*(‖u‖*‖v‖)) := by
  intro d τ ρ fee masked home strain u v
  let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  have tiny : (d:ℝ)^2 ≤ 1 := pow_le_one₀ d.property.le admitted.1
  have visible := (E₀.registered_admitted_ball R order i a z hz par cut admitted).2
  exact E₀.registered_actual_strain_jet_of_reference R order k i a z hz θ T U cut rate value
    positive early ha right floor par band admitted w within bumps
    (registeredStrainReferencePrice site (owner i.val) k)
    (registered_strain_reference_price site (owner i.val) k δ tiny z ρ visible) masked home strain u v

#print axioms ReachedGaussianPartition.registered_actual_strain_jet

/-- A constant quadrature amplitude multiplies the strain of the real
position once, on the full target of its placement chart. -/
theorem registered_strain_on_position {site : Site} (U : FixedGaussianMaterial site)
    (k : ℕ) (δ : Pos) (u v : X) (amp cost : ℝ) (f : M → Y)
    (real : f = amp • U.onManifold U.nativeReal)
    (jet : ForcingJet k δ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) cost) :
    ForcingJet k δ U.chart.target U.body
      (fun y => chartTensorField U.chart (linearStrain (I:=IM) site.σ site.reference f) y u v)
      (|amp|*cost) := by
  apply ForcingJet.congr U.chart.open_target U.target
    (ForcingJet.scale U.chart.open_target U.target amp jet)
  intro y hy
  rw [real]
  change chartTensorField U.chart (linearStrain (I:=IM) site.σ site.reference
    (amp • U.onManifold U.nativeReal)) y u v =
    amp * U.spatialSite.sourceProjection site.reference site.σ u v y
  rw [← U.spatialSite.sourceProjection_eqOn site.reference site.σ u v hy]
  exact CriticalEmbedding.Endpoint.primary_strain_smul site.reference
    (U.onManifold U.nativeReal) U.real_spec.1 site.σ amp U.chart u v y

#print axioms registered_strain_on_position

set_option maxHeartbeats 12000000 in
/-- In a half-radius grid the same band admission keeps the entire
reference ball in the observed active room. -/
theorem ReachedGaussianPartition.registered_admitted_ball_observed
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ Metric.closedBall (R i.val).center (E₀.width i.val))
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (admitted : E₀.admitsBand R order par x site.amplitude i a)
    (width : E₀.width i.val = (R i.val).radius/2)
    (seen : (R i.val).active ⊆ site.obs (owner i.val)) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    Metric.closedBall z (2*(d:ℝ)/τ) ⊆ site.obs (owner i.val) := by
  intro d τ y hy
  let G := E₀.gaussian R order i
  let q := (d:ℝ)/τ
  have qp : 0 < q := div_pos d.property (Real.rpow_pos_of_pos site.positive _)
  have cap : q * materialCutoffBound G a ≤ E₀.width i.val/2 := by
    have actual : q = site.amplitude^(x/2-par.β) := par.growing_radius_identity site.positive
    rw [actual]
    exact admitted.2.2.2
  have full : tsupport (G.menu a).cutoff = Metric.closedBall (0:X) 2 := by
    change tsupport (R i.val).ground.cut = _
    rw [cut]
    exact (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:X)).tsupport_eq
  have support : q⁻¹ • (y-z) ∈ tsupport (G.menu a).cutoff := by
    rw [full,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr qp),inv_mul_le_iff₀ qp,← dist_eq_norm]
    exact (Metric.mem_closedBall.mp hy).trans_eq (by dsimp only [q]; ring)
  have bound := materialCutoffBound_support G a _ support
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr qp),inv_mul_le_iff₀ qp,
    ← dist_eq_norm] at bound
  apply seen
  change dist y (R i.val).center < (R i.val).radius
  exact lt_of_le_of_lt (dist_triangle y z (R i.val).center)
    (lt_of_le_of_lt (add_le_add (bound.trans cap) (Metric.mem_closedBall.mp hz))
      (by linarith only [width,(E₀.buffer i.val).1]))

private theorem registered_strain_comparison_bound
    (f : X → Y) (B : Set X) (regular : ∀ y ∈ B, ContDiffAt ℝ ∞ f y)
    (e d : Pos) (b K : ℝ) (fits : (d:ℝ) ≤ b) (one : b ≤ 1)
    (N orderCap : ℕ) (enough : N+2 ≤ orderCap)
    (rows : ∀ y ∈ B, let G := (e:ℝ)⁻¹ • f
      (∀ l : ℕ, 1 ≤ l → l ≤ 3 → ‖iteratedFDeriv ℝ l G y‖ ≤ K) ∧
      ∀ l : ℕ, 3 ≤ l → l ≤ orderCap+1 → b^(l-2)*‖iteratedFDeriv ℝ l G y‖ ≤ 1) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let F := fderiv ℝ f
    registeredWindowCost N δ B (fderiv ℝ F) ≤ (e:ℝ)*max 1 K ∧
      registeredWindowCost N δ B (fderiv ℝ (fderiv ℝ F)) ≤ (e:ℝ)*max 1 K := by
  intro δ F
  have bp := d.property.le.trans fits
  have small : (d:ℝ)^2 ≤ 1 := pow_le_one₀ d.property.le (fits.trans one)
  have pay (k l : ℕ) (hk : k ≤ N) (lo : k+2 ≤ l) (hi : l ≤ k+3) (y : X) (hy : y ∈ B) :
      (δ:ℝ)^k * ‖iteratedFDeriv ℝ l f y‖ ≤ (e:ℝ)*max 1 K := by
    have scaled : (δ:ℝ)^k * ‖iteratedFDeriv ℝ l ((e:ℝ)⁻¹ • f) y‖ ≤ max 1 K := by
      by_cases low : l ≤ 3
      · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ δ.property.le small)).trans
          (((rows y hy).1 l (by omega) low).trans (le_max_right _ _))
      have compare : (δ:ℝ)^k ≤ b^(l-2) := by
        change ((d:ℝ)^2)^k ≤ _
        rw [← pow_mul]
        exact (pow_le_pow_left₀ d.property.le fits _).trans
          (pow_le_pow_of_le_one bp one (by omega))
      exact (mul_le_mul_of_nonneg_right compare (norm_nonneg _)).trans
        (((rows y hy).2 l (by omega) (by omega)).trans (le_max_left _ _))
    have smooth : ContDiffAt ℝ l f y := (regular y hy).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' smooth,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr e.property),mul_left_comm,inv_mul_le_iff₀ e.property] at scaled
    exact scaled
  have nn : 0 ≤ (e:ℝ)*max 1 K := mul_nonneg e.property.le (zero_le_one.trans (le_max_left _ _))
  constructor
  · unfold registeredWindowCost
    refine csSup_le ?_ ?_
    · exact ⟨0,Set.mem_insert _ _⟩
    intro t ht
    rcases ht with rfl | ⟨k,hk,y,hy,rfl⟩
    · exact nn
    · simp only [F,norm_iteratedFDeriv_fderiv]
      exact pay k (k+1+1) hk (by omega) (by omega) y hy
  · unfold registeredWindowCost
    refine csSup_le ?_ ?_
    · exact ⟨0,Set.mem_insert _ _⟩
    intro t ht
    rcases ht with rfl | ⟨k,hk,y,hy,rfl⟩
    · exact nn
    · simp only [F,norm_iteratedFDeriv_fderiv]
      exact pay k (k+1+1+1) hk (by omega) (by omega) y hy
set_option maxHeartbeats 16000000 in
/-- The two costs used in the strain Taylor estimate at the actual
squared width. The price retains the original chart scale. -/
theorem RegisteredFailedStage.registered_strain_comparison_price
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (N : ℕ) (enough : N+2 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    ∀ (o : L) (B : Set X), B ⊆ site.obs o →
    let F := fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))
    registeredWindowCost N δ B (fderiv ℝ F) ≤ (site.scale:ℝ)*max 1 weightL ∧
      registeredWindowCost N δ B (fderiv ℝ (fderiv ℝ F)) ≤ (site.scale:ℝ)*max 1 weightL := by
  intro site d δ o B seen F
  let f := site.reference ∘ ((site.chart o).symm : X → M)
  let b := failed.state.width*failed.state.amplitude^(chosen.block failed.stage).ε
  have windows := failed.standard.feedback_windows exp P (C:=1)
    (Δ:=failed.state.amplitude^P.detLoss) one_pos (by rw [one_mul]) band
  have fits : (d:ℝ) ≤ b := windows.2.2.1
  have one : b ≤ 1 := windows.2.2.2.1
  have target : site.obs o ⊆ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale
  have chart : (site.chart o) ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : ContDiffOn ℝ ∞ f (site.chart o).target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  refine registered_strain_comparison_bound f B (fun y hy =>
    reg.contDiffAt ((site.chart o).open_target.mem_nhds (target (seen hy))))
    site.scale d b weightL fits one N orderCap enough ?_
  intro y hy
  exact (source.global_comparison_jets small o y (seen hy)).2

#print axioms RegisteredFailedStage.registered_strain_comparison_price

#print axioms ReachedGaussianPartition.registered_admitted_ball_observed

set_option maxHeartbeats 55000000 in
/-- On the actual failed state, the same positions that realize the
mean and pay the Gram change also pay the source projection and the
linear strain of the weighted real position. No chart scale remains
in the tariff. No angular point or site is chosen again. -/
theorem RegisteredFailedStage.registered_masked_strain_rows
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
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
    ∀ (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step))),
      let Q := atoms i l
      let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
      let a := loc.1
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let strength := ((rooms i.val).packet.density a:ℝ)*max 0 (part.actualStrength rooms order p scalar i a d z)
      let frozen := part.chargedGridPrimary rooms order p scalar P band i d step l
      ∃ T U : Fin Q.count → FixedGaussianMaterial site,
        (∀ j, (T j).cutoff = fun y =>
          materialChartPart (site.chart (own i.val)) (part.amplitude rooms i) (z+(d:ℝ) • y) *
            (rooms i.val).ground.cut (site.amplitude^P.β • y)) ∧
        (∀ j k, Q.point j = Q.point k → U j = U k) ∧
        (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
          (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
          (T j).source = own i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (part.amplitude rooms i) ∧
          (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
          (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
          (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
          (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
          (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
          ∀ (k:ℕ) (u v:X),
            let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
            ForcingJet k d univ univ (raw (T j) - raw (U j))
              ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
        (∀ j, part.RegisteredActualStrain rooms order i a z d (Q.point j) (T j) (U j)) ∧
        ∀ (j : Fin Q.count) (k : ℕ), k+2 ≤ orderCap → ∀ u v : X,
          let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
          let ρ := 2*(d:ℝ)/site.amplitude^P.β
          let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
          let fee := registeredStrainTariff k (max 1 weightL)
            (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
          let cost := ρ^2*fee*(‖u‖*‖v‖)
          ForcingJet k δ (U j).chart.target (U j).body
            ((U j).spatialSite.sourceProjection site.reference site.σ u v) cost ∧
          ForcingJet k δ (U j).chart.target (U j).body
            (fun y => chartTensorField (U j).chart (linearStrain (I:=IM) site.σ site.reference
              ((Q.positions (prim i l)).realPosition j)) y u v) (|amp|*cost) := by
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid i l Q loc a z d jac strength frozen
  obtain ⟨T,U,masked,agree,info,strain⟩ := grid i l
  refine ⟨T,U,masked,agree,info,strain,?_⟩
  intro j k enough u v δ ρ amp fee cost
  have hzBall : z ∈ Metric.closedBall (rooms i.val).center (part.width i.val) :=
    (mem_physicalLatticeSites (Metric.closedBall (rooms i.val).center (part.width i.val))
      (isCompact_closedBall _ _) step _).mp loc.2.property
  have hz : z ∈ (part.equation rooms i).domain :=
    (part.buffer i.val).2.trans inter_subset_left hzBall
  have observed := part.registered_admitted_ball_observed rooms order i a z hzBall P (cut i)
    (admitted i a) (congrFun width i.val) (seen i.val)
  have floor := RegisteredFailedStage.radial_slow_floor_with_prices (aux:=aux) failed smooth
    hμ hμ₁ P geometry phase₀ wave₀ source (own i.val) z (seen i.val hz)
  have refs := RegisteredFailedStage.registered_strain_comparison_price (aux:=aux) failed smooth
    hμ hμ₁ P geometry phase₀ wave₀ exp source k enough band (own i.val) (Metric.closedBall z ρ) observed
  obtain ⟨_,_,home,_,_,_,_,re,_,_⟩ := info j
  have jet := part.registered_actual_strain_jet_of_reference rooms order k i a z hz
    (Q.point j) (T j) (U j) (cut i) rate value positive (early i) ha (right i) floor P band
    (admitted i a) w within bumps ((site.scale:ℝ)*max 1 weightL) refs (masked j) home (strain j) u v
  change ForcingJet k δ (U j).chart.target (U j).body
    ((U j).spatialSite.sourceProjection site.reference site.σ u v)
    (ρ^2*registeredStrainTariff k ((site.scale:ℝ)*max 1 weightL)
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.σ*(‖u‖*‖v‖)) at jet
  rw [registered_strain_tariff_cancel site k weightL _ value K α] at jet
  exact ⟨jet,registered_strain_on_position (U j) k δ u v amp cost
    ((Q.positions (prim i l)).realPosition j) re jet⟩

#print axioms RegisteredFailedStage.registered_masked_strain_rows

end GaugeNodeBudget
end GaugeFeedbackRows
end GaugeCubatureResolve
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
