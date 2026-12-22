import CriticalEmbedding.Coefficients.NativeChargedGridMeanAndCount

/-!
# Fixed-Site Moment Atoms & Quartic Stratum Joint Avoidance

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

section SlotHelpers

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

private theorem frozen_slot_price_mono (degree k:ℕ) (rate value ν μ gain mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (test:Fin n) (s:(Model×Model)⊕Option Model)
    (μpos:0≤μ) (μle:μ≤mass) (gainPos:0≤gain) (gainLe:gain≤max 1 mass) :
    |groundAngularSlotFee rate value positive ν hν test s degree k μ gain cost coord|≤
    |groundAngularSlotFee rate value positive ν hν test s degree k mass (max 1 mass) cost coord| := by
  let base:=groundAngularSlotFee rate value positive ν hν test s degree k 1 1 cost coord
  have fact (a b:ℝ):groundAngularSlotFee rate value positive ν hν test s degree k a b cost coord=a*b*base:=by
    dsimp only [base,groundAngularSlotFee]
    ring
  rw [fact μ gain,fact mass (max 1 mass),abs_mul (μ*gain),abs_mul (mass*max 1 mass),
    abs_of_nonneg (mul_nonneg μpos gainPos),abs_of_nonneg (mul_nonneg (μpos.trans μle)
      (zero_le_one.trans (le_max_left _ _)))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul μle gainLe gainPos (μpos.trans μle)) (abs_nonneg _)

private theorem angular_norm_from_slots (F:Model→ChartForm Model) (U:Set Model) (opened:IsOpen U)
    (smooth:ContDiffOn ℝ ∞ F U) (z:Model) (hz:z∈U) (δ:{t:ℝ//0<t}) (N:ℕ) (factor:ℝ) (nn:0≤factor)
    (fee:Fin n×Fin n→ℝ)
    (slot:∀b:Fin n×Fin n,∀k≤N,(δ:ℝ)^k*‖iteratedFDeriv ℝ k
      (fun q=>F q (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)) z‖≤factor*|fee b|) :
    ∀k≤N,(δ:ℝ)^k*‖iteratedFDeriv ℝ k F z‖≤factor*(‖materialSlotAssembler (n:=n)‖*∑b,|fee b|) := by
  let read:=fun (b:Fin n×Fin n) (q:Model)=>F q (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)
  have reg(b:Fin n×Fin n):ContDiffOn ℝ ∞ (read b) U:=(smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let B:=factor*∑b:Fin n×Fin n,|fee b|
  have hB:0≤B:=mul_nonneg nn (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have each(b:Fin n×Fin n):WeightedJetBound N δ ({z}:Set Model) (read b) B:=by
    refine ⟨hB,?_⟩
    intro k hk t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact (slot b k hk).trans (mul_le_mul_of_nonneg_left
      (material_fee_le_sum (fun j=>|fee j|) (fun _=>abs_nonneg _) b) nn)
  have inside:({z}:Set Model)⊆U:=Set.singleton_subset_iff.mpr hz
  have family:=weighted_jet_finite_family read opened reg inside δ N B hB each
  have all:=weighted_jet_linear_image materialSlotAssembler (fun q b=>read b q) opened
    (contDiffOn_pi.mpr reg) inside δ N le_rfl family
  have combine:(materialSlotAssembler (n:=n)) ∘ (fun q b=>read b q)=F:=by
    funext q
    apply chartForm_eq_of_slots
    intro a b
    have hma : materialSlotAssembler (n := n) (fun c => read c q) = materialSlotForm (fun c => read c q) := by
      simp only [materialSlotAssembler, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Function.comp_apply, hma]
    exact materialSlotForm_read (fun c => read c q) a b
  rw [combine] at all
  intro k hk
  exact (all.2 k hk z (mem_singleton z)).trans_eq (by dsimp only [B];ring)

end SlotHelpers

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The early coefficient for two named cotangent slots, before choosing a
room, a point of the lattice or the angles at that point. -/
def physicalMomentBasisFee (degree N:ℕ) (rate value ν amplitude mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (b:Fin n×Fin n) : ℝ :=
  let u:=nativeSlotBasis n b.1
  let v:=nativeSlotBasis n b.2
  let scale:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
  ∑s:Fin 4,2^N*scale*(∑k:Fin (N+1),|groundAngularSlotFee rate value positive ν hν
    b.1 (maskedMomentSlot u v s) degree k.val mass (max 1 mass) cost coord|)

/-- The joint angular and spatial error uses the original atlas and an upper bound for the occupied sheets. -/
def physicalMomentObserverFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N degree count:ℕ) (rate value ν mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (fees:ℕ→ℝ×ℝ) : ℝ :=
  let amp:=materialNativeAmplitudePrice base geometry (N+1)
  let A:=(compact_material_native_transition_price base.chart base.smoothChart geometry.window
    (fun l=>(geometry.closed l).isCompact) geometry.inside (N+1)).choose
  let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
  let basisFee:=physicalMomentBasisFee degree N rate value ν amp mass cost coord positive hν
  let localFee:=physicalDensityPolynomialFee p 0 fees*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
  (physicalMaterialOverlap (n:=n) M L₀:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))

def physicalMomentPairFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N degree count:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (rate value mass cost coord:ℝ) (positive:0<rate) (fees:ℕ→ℝ×ℝ) : ℝ :=
  let fee:=fun x (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)=>
    physicalMomentObserverFee base geometry p N degree count rate value (2*par.β/x) mass cost coord
      positive (physical_band_radius par band).1 fees
  max 1 (max (fee _ (Or.inl rfl)) (fee _ (Or.inr rfl)))

/-- For any separately corrected rule at each actual lattice site, the complete
observed angular error is bounded by the original angular radius to the prescribed
power. All factors on the other side are independent of the spatial grid. -/
theorem ReachedGaussianPartition.observer_moment_price_from_charged_sites
    (order p N J degree count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (lawMass:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,E₀.admitsBand R order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥E₀.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      (1/2:ℝ)≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z.val)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (paid:
      let d:=Real.sqrt (h₀^x)
      let ν:=2*par.β/x
      let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
      ∀i:↥E₀.labels,∀l:Fin (Fintype.card (E₀.chargedGridIndex R i step)),
        let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
        let a:=key.1
        let P:=(R i.val).packet
        let μ:=(E₀.gaussian R order i).law₀
        let c:=physicalLatticeSite (step:ℝ) key.2.val
        let e:=site.chart (owner i.val)
        let jac:=((step:ℝ)/d)^n
        let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
        c∈(E₀.equation R i).domain → ∀b:Fin n×Fin n,
          let u:=nativeSlotBasis n b.1
          let v:=nativeSlotBasis n b.2
          let msk:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
          let price:=fun s:Fin 4=>fun k:Fin (N+1)=>groundAngularSlotFee rate value positive ν
            (physical_band_radius par band).1 b.1 (maskedMomentSlot u v s) degree k.val (μ.real univ)
            (max 1 (P.density a:ℝ)) cost coord
          let Broom:=∑s:Fin 4,2^N*msk*∑j:Fin (N+1),|price s j|
          let err:=fun y:Model=>(atoms i l).read (fun θ=>U.chartMean e θ y u v)-∫θ,U.chartMean e θ y u v ∂μ
          ∀Y:Model,c+d•Y∈e.target → ∀k≤N,
            (h₀^x)^k*‖iteratedFDeriv ℝ k err (c+d•Y)‖≤
              d^k*(jac*max 0 (E₀.actualStrength R order p C i a d c)*Broom*r^(degree+1)*
                Real.exp (-(rate/2)*‖Y‖^2))) :
    let d:=Real.sqrt (h₀^x)
    let δ:{t:ℝ//0<t}:=⟨h₀^x,Real.rpow_pos_of_pos hp _⟩
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let basisFee:=physicalMomentBasisFee degree N rate value (2*par.β/x) amp mass cost coord positive (physical_band_radius par band).1
    let localFee:=physicalDensityPolynomialFee p 0 fee*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
    let total:=(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p C par band i d step
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid) (r^(degree+1)*total) := by
  classical
  intro d δ amp A lattice basisFee localFee total prim
  have dd:0<d:=Real.sqrt_pos.mpr δ.property
  have dOne:d≤1:=within.trans one
  have δone:(δ:ℝ)≤1:=by
    change h₀^x≤1
    rw [←Real.sq_sqrt (Real.rpow_nonneg hp.le x)]
    exact pow_le_one₀ dd.le dOne
  let rhoFee:=physicalDensityPolynomialFee p 0 fee
  have rhoNN:0≤rhoFee:=Finset.sum_nonneg fun _ _=>mul_nonneg (pow_nonneg (pow_nonneg (by norm_num:0≤(2:ℝ)) _) _) (abs_nonneg _)
  have priceNN:0≤localFee:=mul_nonneg rhoNN (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _))
  let phi:=fun Y:Model=>Real.exp (-(rate/2)*‖Y‖^2)
  have each(i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
      (z:Model)(inside:z∈ball (R i.val).center (E₀.width i.val/2)) :
      let c:=physicalLatticeSite (step:ℝ) (((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l).2.val)
      ∀k≤N,(h₀^x)^k*‖iteratedFDeriv ℝ k (chargedAngularDifference (atoms i l) (prim i l)
        (site.chart (owner i.val))) z‖≤((step:ℝ)/d)^n*(r^(degree+1)*localFee)*phi (siteOffset d z c) := by
    intro c
    let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let a:=key.1
    let P:=(R i.val).packet
    let μ:=(E₀.gaussian R order i).law₀
    let e:=site.chart (owner i.val)
    let U:=prim i l
    let F:=chargedAngularDifference (atoms i l) U e
    let Y:=siteOffset d z c
    let jac:=((step:ℝ)/d)^n
    have jacNN:0≤jac:=pow_nonneg (div_nonneg step.property.le dd.le) _
    have hc:c∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)
    have hz:z∈e.target:=(E₀.equation R i).inside (((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall inside))).1)
    have zEq:c+d • Y=z:=by dsimp only [Y,siteOffset];rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul];abel
    have sm:=E₀.charged_site_quadrature_regular R order p C par band hp i (admitted i) step l (atoms i l) e
      (original_mixed_chart_maximal (site:=site) _)
    have rho:=E₀.actualStrength_sqrt_jet R order p 0 J (by omega) C i a w fee ({d}:Set ℝ)
      (fun t ht=>by rw [Set.mem_singleton_iff.mp ht,abs_of_pos dd];exact within) (source i a)
      (fun t ht z=>by rw [Set.mem_singleton_iff.mp ht];exact floor i a z)
    have top:max 0 (E₀.actualStrength R order p C i a d c)≤rhoFee:=by
      rw [max_eq_right ((by norm_num:(0:ℝ)≤1/2).trans (floor i a ⟨c,hc⟩))]
      exact (le_abs_self _).trans (by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
          using rho.2.2.1.2 0 le_rfl (d,c) ⟨Set.mem_singleton _,hc⟩)
    let factor:=jac*r^(degree+1)*phi Y*rhoFee
    have factorNN:0≤factor:=
      mul_nonneg (mul_nonneg (mul_nonneg jacNN (pow_nonneg rr _)) (Real.exp_pos _).le) rhoNN
    have slotsPaid (b:Fin n×Fin n)(k:ℕ)(hk:k≤N):
        (δ:ℝ)^k*‖iteratedFDeriv ℝ k (fun q=>F q (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)) z‖≤
        factor*|basisFee b| := by
      let u:=nativeSlotBasis n b.1
      let v:=nativeSlotBasis n b.2
      let ν:=2*par.β/x
      let msk:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
      let localPrice:=fun s:Fin 4=>fun k:Fin (N+1)=>groundAngularSlotFee rate value positive ν
        (physical_band_radius par band).1 b.1 (maskedMomentSlot u v s) degree k.val (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
      let Broom:=∑s:Fin 4,2^N*msk*∑j:Fin (N+1),|localPrice s j|
      let err:=fun y:Model=>(atoms i l).read (fun θ=>U.chartMean e θ y u v)-∫θ,U.chartMean e θ y u v ∂μ
      have straight:(fun y=>F y u v)=ᶠ[𝓝 z] err:=by
        filter_upwards [e.open_target.mem_nhds hz] with y hy
        exact chargedAngularDifference_read (atoms i l) U e y u v
          (E₀.charged_site_angle_integrable R order p C par band hp i (admitted i) step l e
            (original_mixed_chart_maximal (site:=site) _) y hy)
      have actual:=paid i l hc b Y (zEq.symm ▸ hz) k hk
      rw [zEq] at actual
      have maskNN:0≤2^N*msk:=by
        change 0≤(2:ℝ)^N*((max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp))
        rw [mul_assoc (2^N) amp amp,←sq amp]
        exact mul_nonneg (pow_nonneg (by norm_num) _)
          (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)))
      have Bpos:0≤Broom:=Finset.sum_nonneg fun _ _=>mul_nonneg maskNN (Finset.sum_nonneg fun _ _=>abs_nonneg _)
      have Bfit:Broom≤|basisFee b|:=by
        apply le_trans _ (le_abs_self _)
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ maskNN
        apply Finset.sum_le_sum
        intro j _
        exact frozen_slot_price_mono degree j.val rate value ν (μ.real univ) (max 1 (P.density a:ℝ)) mass cost coord
          positive (physical_band_radius par band).1 b.1 (maskedMomentSlot u v s) ENNReal.toReal_nonneg
          (lawMass i) (zero_le_one.trans (le_max_left _ _)) (max_le_max_left _ (sheetMass i a))
      change (δ:ℝ)^k*‖iteratedFDeriv ℝ k err z‖≤
        d^k*(jac*max 0 (E₀.actualStrength R order p C i a d c)*Broom*r^(degree+1)*phi Y) at actual
      rw [(straight.iteratedFDeriv ℝ k).eq_of_nhds]
      apply actual.trans
      have replacement:=mul_le_mul top Bfit Bpos rhoNN
      have common:0≤jac*r^(degree+1)*phi Y:=mul_nonneg (mul_nonneg jacNN (pow_nonneg rr _)) (Real.exp_pos _).le
      calc
        _≤(1:ℝ)*(jac*max 0 (E₀.actualStrength R order p C i a d c)*Broom*r^(degree+1)*phi Y):=
          mul_le_mul_of_nonneg_right (pow_le_one₀ dd.le dOne)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg jacNN (le_max_left _ _)) Bpos) (pow_nonneg rr _)) (Real.exp_pos _).le)
        _=(jac*r^(degree+1)*phi Y)*(max 0 (E₀.actualStrength R order p C i a d c)*Broom):=by ring
        _≤(jac*r^(degree+1)*phi Y)*(rhoFee*|basisFee b|):=mul_le_mul_of_nonneg_left replacement common
        _=factor*|basisFee b|:=by dsimp only [factor];ring
    have assembled:=angular_norm_from_slots F e.target e.open_target sm z hz δ N factor factorNN basisFee slotsPaid
    intro k hk
    exact (assembled k hk).trans_eq (by dsimp only [factor,localFee,rhoFee]; ring)
  have totalBound:=E₀.fixed_moment_observer_jets R order p N C par band hp admitted w bumps siteSmall δone
    step fine count counted (rate/2) (r^(degree+1)*localFee) (half_pos positive)
    (mul_nonneg (pow_nonneg rr _) priceNN) atoms each
  intro o
  have hEq : (physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*(r^(degree+1)*localFee)*lattice)) =
      r^(degree+1)*total := by
    dsimp only [total]
    ring
  rw [←hEq]
  exact totalBound o

abbrev constMarkLaw {L₀ : Type*} (H₀ : L₀ → Type*) :
    ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k) :=
  fun _ _ k => (volume : Measure (NativeMarkSource 96 k))

abbrev constMarkBody {L₀ : Type*} (H₀ : L₀ → Type*) :
    ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k) :=
  fun _ _ k => nativeSamplingUnitBall k

abbrev constRadialLaw {L₀ : Type*} (H₀ : L₀ → Type*) :
    ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k) :=
  fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k)))

abbrev constRadialBody {L₀ : Type*} (H₀ : L₀ → Type*) :
    ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k) :=
  fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)

section FixedSiteMomentPacket

variable (R₀:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constMarkLaw H (owner xm)) (constMarkBody H (owner xm)) r xm)
    (E₁:ReachedGaussianPartition R₀)

/-- The selected polynomial rule is an atom table for precisely the Haar law used by
the original Gaussian sheet, including its total mass. -/
abbrev ReachedGaussianPartition.fixedSiteMomentAtoms (order degree slots:ℕ) (i:↥E₁.labels)
    (P:NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots) :
    OriginalAngularAtoms (E₁.gaussian R₀ order i).law₀ := P.atoms

theorem ReachedGaussianPartition.fixed_site_moment_observer_error
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥E₁.labels,(R₀ i.val).packet.count≤count)
    (cut:∀i:↥E₁.labels,(R₀ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥E₁.labels,(R₀ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥E₁.labels,(E₁.gaussian R₀ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥E₁.labels,∀a,((R₀ i.val).packet.density a:ℝ)≤mass)
    (responses:∀i:↥E₁.labels,∀m≤N,(R₀ i.val).packet.FrozenMomentResponses degree m cost coord)
    (w:{t:ℝ//0<t}) (bumps:E₁.PhysicalBumps R₀ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,E₁.admitsBand R₀ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥E₁.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (E₁.equation R₀ i).domain
      (fun z=>(w:ℝ)^k • (E₁.sharedTargets R₀ order C k).densityRead R₀ E₁ order k C i a z) (fee k).2)
    (floor:∀i:↥E₁.labels,∀a,∀z:(E₁.equation R₀ i).domain,
      (1/2:ℝ)≤E₁.actualStrength R₀ order p C i a (Real.sqrt (h₀^x)) z.val)
    (packets:∀i:↥E₁.labels,Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))→
      NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots) :
    let d:=Real.sqrt (h₀^x)
    let δ:{t:ℝ//0<t}:=⟨h₀^x,Real.rpow_pos_of_pos hp _⟩
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let basisFee:=physicalMomentBasisFee degree N rate value (2*par.β/x) amp mass cost coord positive (physical_band_radius par band).1
    let localFee:=physicalDensityPolynomialFee p 0 fee*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
    let total:=(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))
    let prim:=fun i:↥E₁.labels=>E₁.chargedGridPrimary R₀ order p C par band i d step
    let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packets i l)
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₁.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₁.labels,E₁.chargedGridObserverMean R₀ order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid) (r^(degree+1)*total) := by
  classical
  let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packets i l)
  refine E₁.observer_moment_price_from_charged_sites R₀ order p N J degree count fit C par band hp
    rate value mass cost coord positive rr counted lawMass sheetMass w bumps siteSmall step within one
    fine admitted fee source floor atoms ?_
  dsimp only
  intro i l hc b Y target k hk
  let key:=(Fintype.equivFin (E₁.chargedGridIndex R₀ i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let d:=Real.sqrt (h₀^x)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have actual:=E₁.charged_site_fixed_moment_error R₀ order p C i key.1 (cut i) rate value positive
    (by simpa only [(R₀ i.val).sample_eq] using early i) (fun θ=>θ.property)
    par band hp (admitted i key.1) b.1 (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)
    degree slots N cost coord (responses i) (packets i l) w within bumps siteSmall
    (((step:ℝ)/d)^n) (pow_nonneg (div_nonneg step.property.le dd.le) _) c hc Y target k hk
  dsimp only [key, c, d] at actual
  have hlaw : (E₁.gaussian R₀ order i).law₀ = nativeMomentHaar (R₀ i.val).packet.arity := rfl
  dsimp only [atoms, ReachedGaussianPartition.fixedSiteMomentAtoms]
  rw [hlaw]
  simpa only [(R₀ i.val).sample_eq, Subtype.eta] using actual


/-- Apply the original two-component return to the independently corrected nodes of every charged lattice site. -/
theorem ReachedGaussianPartition.fixed_site_moment_primary_return
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥E₁.labels,(R₀ i.val).packet.count≤count)
    (cut:∀i:↥E₁.labels,(R₀ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥E₁.labels,(R₀ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥E₁.labels,(E₁.gaussian R₀ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥E₁.labels,∀a,((R₀ i.val).packet.density a:ℝ)≤mass)
    (responses:∀i:↥E₁.labels,∀m≤N,(R₀ i.val).packet.FrozenMomentResponses degree m cost coord)
    (w:{t:ℝ//0<t}) (bumps:E₁.PhysicalBumps R₀ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,E₁.admitsBand R₀ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥E₁.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (E₁.equation R₀ i).domain
      (fun z=>(w:ℝ)^k • (E₁.sharedTargets R₀ order C k).densityRead R₀ E₁ order k C i a z) (fee k).2)
    (floor:∀i:↥E₁.labels,∀a,∀z:(E₁.equation R₀ i).domain,
      (1/2:ℝ)≤E₁.actualStrength R₀ order p C i a (Real.sqrt (h₀^x)) z.val)
    (observed:∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o)
    (angular leftFee rightFee:ℝ)
    (reserve:r^(degree+1)*physicalMomentPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N degree count par rate value mass cost coord positive fee≤angular)
    (transfer:E₁.SitewisePrimaryReturn R₀ order p N C par band h₀ (Real.sqrt (h₀^x)) step angular leftFee rightFee)
    (packets:∀i:↥E₁.labels,Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))→
      NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots) :
    let d:=Real.sqrt (h₀^x)
    let prim:=fun i:↥E₁.labels=>E₁.chargedGridPrimary R₀ order p C par band i d step
    let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packets i l)
    ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₁.labels,chartTensorField ob (E₁.integratedRoomTensor R₀ order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₁.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₁.triangleMean R₀ order p C d).field)
      ∀z∈site.obs o,∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h₀^x) (leftFee*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h₀^x) (rightFee*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  apply transfer atoms
  intro o ob sampled grid z hz k hk
  have row:=E₁.fixed_site_moment_observer_error R₀ order p N J degree slots count fit C par band hp rate value mass
    cost coord positive rr counted cut early lawMass sheetMass responses w bumps siteSmall step within one fine admitted fee source floor packets o
  apply (row.2 k hk z (observed o hz)).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rr _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N degree count rate value (2*par.β/x)
    mass cost coord positive (physical_band_radius par band).1 fee≤_
  unfold physicalMomentPairFee
  rcases band with h|h <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Select the angular nodes inside the original moment strata, with a separate excluded
set at each actual center, sheet and node. The node count and mass budget were fixed
before the finite register. The resulting physical cover uses these same positions. -/
theorem ReachedGaussianPartition.charged_grid_fixed_moment_cover [DecidableEq L]
    (order p degree slots sheets:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₁.PhysicalBumps R₀ w)
    (sheetBound:∀i:↥E₁.labels,(R₀ i.val).packet.count≤sheets)
    (admitted:∀i a,E₁.admitsBand R₀ order par x site.amplitude i a)
    (rejection:ℝ)
    (strata:∀i:↥E₁.labels,NativeMomentStrataAt (R₀ i.val).packet.arity degree slots rejection) :
    let sites:=fun i=>Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))
    let shape:=fun i:↥E₁.labels=>(R₀ i.val).packet.arity
    ∀bad:∀i:↥E₁.labels,sites i→Fin slots→Set (nativeMomentBody (shape i)),
      (∀i l j,nativeMomentHaar (shape i) (bad i l j)≤ENNReal.ofReal rejection) →
      ∃packet:∀i:↥E₁.labels,sites i→NativeFixedMomentPacket (shape i) degree slots,
        (∀i l j,(packet i l).rule.node j∉bad i l j) ∧
        ∀waves:(Σj:(Σi:↥E₁.labels,sites i),Fin slots)→ℝ,
          let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packet i l)
          let prim:=fun i=>E₁.chargedGridPrimary R₀ order p C par band i (Real.sqrt (site.amplitude^x)) step
          let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
          let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
          ∃cover:MixedPrimaryCover site U,cover.countRate=rate.coefficient ∧
            cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
            ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  classical
  intro sites shape bad «near»
  have buy (i:↥E₁.labels) (l:sites i) :
      ∃P:NativeFixedMomentPacket (shape i) degree slots,∀j,P.rule.node j∉bad i l j := by
    obtain ⟨windows,_,avoid,correct⟩:=strata i
    choose node inside outside using fun j=>avoid j (bad i l j) («near» i l j)
    obtain ⟨P,same⟩:=correct node inside
    refine ⟨P,?_⟩
    rw [same]
    exact outside
  choose packet misses using buy
  refine ⟨packet,misses,?_⟩
  intro waves atoms prim U rate
  exact E₁.charged_grid_sitewise_primary_cover R₀ order p C par band small step spacing w bumps
    sheets slots sheetBound admitted atoms (fun _ _=>le_rfl) waves

/-- Choose in the real order of a finite register. At a new slot only the
preceding, already accepted nodes enter the exceptional set. -/
private theorem ordered_window_selection {A : Type*} (rank : A → ℕ) (Θ : A → Type*)
    (window : ∀a, Set (Θ a)) (fallback : ∀a, Θ a)
    (bad : ∀a, ((b:A) → rank b < rank a → Θ b) → Set (Θ a))
    (buy : ∀a (prev : (b:A) → rank b < rank a → Θ b),
      (∀b (hb:rank b < rank a), prev b hb ∈ window b ∧
        prev b hb ∉ bad b (fun c hc => prev c (hc.trans hb))) →
      ∃ t ∈ window a, t ∉ bad a prev) :
    ∃node:∀a, Θ a, ∀a, node a ∈ window a ∧ node a ∉ bad a (fun b _ => node b) := by
  classical
  let rel:=measure rank
  let step (a:A) (prev:(b:A)→ rel.rel b a→Θ b) : Θ a :=
    if valid : ∀b (hb:rank b<rank a), prev b hb∈window b ∧
        prev b hb∉bad b (fun c hc=>prev c (hc.trans hb))
    then (buy a prev valid).choose else fallback a
  let node:=rel.wf.fix (C:=Θ) step
  refine ⟨node,?_⟩
  intro a
  induction a using rel.wf.induction with
  | h a ih =>
    have valid : ∀b (hb:rank b<rank a), node b∈window b ∧ node b∉bad b (fun c _=>node c) :=
      fun b hb=>ih b hb
    have same : node a = step a (fun b _=>node b) := WellFounded.fix_eq _ _ _
    have bought := (buy a (fun b _=>node b) valid).choose_spec
    rwa [same,show step a (fun b _=>node b)=(buy a (fun b _=>node b) valid).choose from
      dif_pos valid]

/-- The strata are chosen before the exclusions. Each exceptional set may see the
actual nodes in earlier rooms, sheets or sites. Moment correction at each site keeps
all these nodes, so the final packet still avoids each exceptional set at its own prefix. -/
theorem ReachedGaussianPartition.ordered_fixed_moment_sites (step:{s:ℝ//0<s})
    (degree slots:ℕ) {rejection:ℝ}
    (strata:∀i:↥E₁.labels,NativeMomentStrataAt (R₀ i.val).packet.arity degree slots rejection) :
    let SiteIx:=fun i=>Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))
    let Slot:=Σq:(Σi:↥E₁.labels,SiteIx i),Fin slots
    let rank:=fun a:Slot=>((Fintype.equivFin Slot) a).val
    let Θ:=fun a:Slot=> ↥(nativeMomentBody (R₀ a.1.1.val).packet.arity)
    let μ:=fun a:Slot=> nativeMomentHaar (R₀ a.1.1.val).packet.arity
    ∃window:∀a,Set (Θ a), (∀a,IsOpen (window a) ∧ 0<μ a (window a)) ∧
      ∀bad:∀a,((b:Slot)→ rank b<rank a→Θ b)→Set (Θ a),
        (∀a prev,(∀b (hb:rank b<rank a),prev b hb∈window b ∧
          prev b hb∉bad b (fun c hc=>prev c (hc.trans hb)))→μ a (bad a prev)≤ENNReal.ofReal rejection) →
        ∃P:∀i:↥E₁.labels,SiteIx i→NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots,
          let node:=fun a:Slot=>(P a.1.1 a.1.2).rule.node a.2
          ∀a,node a∈window a ∧ node a∉bad a (fun b _=>node b) := by
  classical
  intro SiteIx Slot rank Θ μ
  choose U opened chooseOne correct using strata
  let window (a:Slot):Set (Θ a):=U a.1.1 a.2
  refine ⟨window,fun a=>opened a.1.1 a.2,?_⟩
  intro bad budget
  have empty (a:Slot):μ a ∅≤ENNReal.ofReal rejection:=by simp
  let fallback (a:Slot):Θ a:=(chooseOne a.1.1 a.2 ∅ (empty a)).choose
  have buy (a:Slot) (prev:(b:Slot)→ rank b<rank a→Θ b)
      (prior:∀b (hb:rank b<rank a),prev b hb∈window b ∧
        prev b hb∉bad b (fun c hc=>prev c (hc.trans hb))) :
      ∃t∈window a,t∉bad a prev :=
    chooseOne a.1.1 a.2 (bad a prev) (budget a prev prior)
  obtain ⟨node,picked⟩:=ordered_window_selection rank Θ window fallback bad buy
  have rows (i:↥E₁.labels) (l:SiteIx i) :
      ∃P:NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots,
        P.rule.node=(fun j=>node ⟨⟨i,l⟩,j⟩) :=
    correct i (fun j=>node ⟨⟨i,l⟩,j⟩) (fun j=>(picked ⟨⟨i,l⟩,j⟩).1)
  choose P same using rows
  refine ⟨P,?_⟩
  intro realized
  have equal : realized=node := by
    funext a
    rcases a with ⟨⟨i,l⟩,j⟩
    exact congrFun (same i l) j
  rw [equal]
  exact picked

/-- A finite net on the unit model scale counts selected rooms meeting an enlarged
cluster, even when the cluster meets different bumps at different material points. -/
private theorem fixed_cluster_room_net {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ net : Finset X, ∀ origin x : X, ∀ w : ℝ, 0<w → dist x origin≤17*w →
      ∃ b∈net, dist (origin+w • b) x≤w := by
  classical
  obtain ⟨net,cover⟩ := (isCompact_closedBall (0:X) 17).elim_finite_subcover
    (fun x:X=>Metric.ball x 1) (fun _=>Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨net,?_⟩
  intro origin x w positive close
  let u:=w⁻¹ • (x-origin)
  have unit : u∈Metric.closedBall (0:X) 17 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos positive,←dist_eq_norm]
    calc
      _ ≤ w⁻¹*(17*w) := mul_le_mul_of_nonneg_left close (inv_nonneg.mpr positive.le)
      _ = 17 := by field_simp [positive.ne']
  obtain ⟨b,hb,inside⟩:=Set.mem_iUnion₂.mp (cover unit)
  have restore : w • u=x-origin := by simp [u,smul_smul,positive.ne']
  have diff : (origin+w • b)-x=w • (b-u) := by rw [smul_sub,restore]; abel
  refine ⟨b,hb,?_⟩
  rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,abs_of_pos positive,←dist_eq_norm,dist_comm b u]
  exact mul_le_of_le_one_right positive.le (Metric.mem_ball.mp inside).le

/-- The local room count depends on the fixed unit ball cover, the original
atlas cardinality and its purchased bump overlap. -/
noncomputable def materialClusterRoomPrice (M₀:Type*) [TopologicalSpace M₀] [ChartedSpace Model M₀]
    [T2Space M₀] [IsManifold IM ∞ M₀] [BoundarylessManifold IM M₀] [CompactSpace M₀]
    (L₀:Type*) [Fintype L₀] : ℕ :=
  (Fintype.card L₀*(fixed_cluster_room_net (X:=Model)).choose.card)*
    physicalMaterialOverlap (n:=n) M₀ L₀


/-- Both the number of sheets and the physical bump overlap are charged. The search
window may be centered anywhere in each original chart. Its radius is at most the
fixed material bump scale. -/
theorem ReachedGaussianPartition.enlarged_cluster_grid_count [DecidableEq L] :
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∀ w:ℝ,E₀.PhysicalBumps R w → (∀x,E₀.width x≤16*w) →
    ∀ (sheets slots:ℕ), (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
    ∀ (step:{s:ℝ//0<s}) (origin:L→Model) (halo:ℝ),0≤halo→ halo≤w →
      let labels:=Σi:↥E₀.labels,E₀.chargedGridIndex R i step × Fin slots
      let center:=fun a:labels=>physicalLatticeSite (step:ℝ) a.2.1.2.val
      let neighbors:Finset labels:=Finset.univ.filter (fun a=>dist (center a) (origin (owner a.1.val))≤halo)
      (neighbors.card:ℝ)≤((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step:ℝ))+5)^n := by
  classical
  intro roomCap
  let net:Finset Model:=(fixed_cluster_room_net (X:=Model)).choose
  have netCover:=(fixed_cluster_room_net (X:=Model)).choose_spec
  let K:=physicalMaterialOverlap (n:=n) M L
  intro w bumps widths sheets slots sheetBound step origin halo haloNN haloSmall labels center neighbors
  obtain ⟨hw,_,body,_,overlap,_,_⟩:=bumps
  let atTile (a:L×↥net):M := (site.chart a.1).symm (origin a.1+w • a.2.val)
  let tiles (a:L×↥net):Finset ↥E₀.labels := Finset.univ.filter (fun i =>
    atTile a∈tsupport (materialPhysicalBump (site.chart (owner i.val)) (R i.val).center ⟨w,hw⟩))
  let kept:=Finset.univ.biUnion tiles
  have cap : kept.card≤(Fintype.card L*net.card)*K := by
    have bound : kept.card ≤ (Finset.univ : Finset (L×↥net)).card*K := by
      apply Finset.card_biUnion_le_card_mul
      intro a _
      exact overlap (atTile a)
    simpa only [kept,Finset.card_univ,Fintype.card_prod,Fintype.card_coe] using bound
  have present (a:labels) (ha:a∈neighbors) : a.1∈kept := by
    let i:=a.1
    let own:=owner i.val
    have hc:=((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp a.2.1.2.property)
    have range : dist (R i.val).center (origin own)≤17*w :=
      (dist_triangle _ (center a) _).trans (by
        have c:dist (center a) (R i.val).center≤E₀.width i.val:=Metric.mem_closedBall.mp hc
        have aClose:= (Finset.mem_filter.mp ha).2
        rw [dist_comm (R i.val).center]
        change dist (center a) (origin own)≤halo at aClose
        linarith only [c,aClose,widths i.val,haloSmall])
    obtain ⟨b,hb,close⟩:=netCover (origin own) (R i.val).center w hw range
    let tile:L×↥net:=(own,⟨b,hb⟩)
    let z:=origin own+w • b
    have target:z∈(site.chart own).target :=
      (body i (Metric.mem_closedBall.mpr (by linarith only [close,hw] : dist z (R i.val).center≤4*w))).2
    have one:materialPhysicalBump (site.chart own) (R i.val).center ⟨w,hw⟩ (atTile tile)=1 := by
      apply materialPhysicalBump_one _ _ _ ((site.chart own).map_target target)
      change dist ((site.chart own) ((site.chart own).symm z)) (R i.val).center≤2*w
      rw [(site.chart own).right_inv target]
      linarith
    refine Finset.mem_biUnion.mpr ⟨tile,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    apply subset_tsupport
    exact one.trans_ne one_ne_zero
  let idx (a:labels):Fin n→ℤ:= -a.2.1.2.val
  have inj : Function.Injective (fun a:labels=>(a.1,a.2.1.1.val,a.2.2.val,idx a)) := by
    rintro ⟨i,⟨sh,m⟩,j⟩ ⟨i',⟨sh',m'⟩,j'⟩ eqn
    have pair : i=i' := congrArg Prod.fst eqn
    subst i'
    have shEq : sh=sh' := Fin.ext (congrArg (fun p=>p.2.1) eqn)
    have jEq : j=j' := Fin.ext (congrArg (fun p=>p.2.2.1) eqn)
    have mEq : m=m' := Subtype.ext (neg_injective (congrArg (fun p=>p.2.2.2) eqn))
    subst sh';subst m';subst j';rfl
  let coord:=fun i:↥E₀.labels=>fun k:Fin n=>((step:ℝ)⁻¹ • (origin (owner i.val)-(0:Model))) k
  apply active_gaussian_grid_count neighbors kept Sigma.fst (fun a=>a.2.1.1.val) (fun a=>a.2.2.val)
    idx inj _ sheets slots cap present (fun a _=>a.2.1.1.isLt.trans_le (sheetBound a.1))
    (fun a _=>a.2.2.isLt) coord (div_nonneg haloNN step.property.le)
  intro a ha k
  apply primaryGrid_coordinate_bound (0:Model) (origin (owner a.1.val)) step (idx a) _ k
  intro j
  rw [←show center a=nativeGridCenter (0:Model) step (idx a) from physicalLatticeSite_original step _]
  have close : dist (center a) (origin (owner a.1.val))≤halo := (Finset.mem_filter.mp ha).2
  have norm : ‖origin (owner a.1.val)-center a‖≤halo := by rw [←dist_eq_norm,dist_comm];exact close
  calc
    _ ≤ ‖origin (owner a.1.val)-center a‖ := PiLp.norm_apply_le _ _
    _ ≤ halo := norm
    _ = (step:ℝ)*(halo/(step:ℝ)) := by field_simp [step.property.ne']

/-- All signs through quartic weight, including a repeated or a deleted leaf.
The `none` tag is the one-label ordinary test. -/
abbrev QuarticStratumTest (Key : Type*) := Option (Fin 4 → Fin 3) × (Fin 4 → Key)

private def quarticStratumLeaves {Key : Type*} (e : QuarticStratumTest Key) : Finset Key :=
  Finset.univ.image e.2

/-- The deterministic reference and the allowed cluster only restrict which tests
are needed. After fixing one leaf, every other leaf lies in its original local menu. -/
private theorem incident_quartic_stratum_tests {Key : Type*} [Fintype Key]
    (tests : Finset (QuarticStratumTest Key)) (zone : Key → Finset Key)
    (within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j)) (a : Key) :
    (tests.filter (fun e => a ∈ quarticStratumLeaves e)).card ≤
      Fintype.card (Option (Fin 4 → Fin 3)) * (zone a).card ^ 4 := by
  classical
  let hits := tests.filter (fun e => a ∈ quarticStratumLeaves e)
  have localLeaf (e : ↥hits) (k : Fin 4) : e.val.2 k ∈ zone a := by
    have he := Finset.mem_filter.mp e.property
    obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp he.2
    exact eqn ▸ within e.val he.1 j k
  let encode (e : ↥hits) : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) :=
    (e.val.1, fun k => ⟨e.val.2 k, localLeaf e k⟩)
  have inj : Function.Injective encode := by
    intro e f eqn
    apply Subtype.ext
    have h1 := congrArg Prod.fst eqn
    refine Prod.ext h1 ?_
    funext k
    exact congrArg (fun v : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) => (v.2 k).val) eqn
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

/-- Joint avoidance on the independent raw strata. A test may read the same raw point
more than once. Only its distinct labels enter the dependency graph. -/
theorem quartic_stratum_joint_avoidance {Key : Type*} [Fintype Key]
    (Θ : Key → Type*) [mΘ : ∀ a, MeasurableSpace (Θ a)]
    (law : ∀ a, Measure (Θ a)) [∀ a, IsProbabilityMeasure (law a)]
    (tests : Finset (QuarticStratumTest Key)) (zone : Key → Finset Key)
    (within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j))
    (m : ℕ) (localCount : ∀ a, (zone a).card ≤ m)
    (bad : (e : QuarticStratumTest Key) → Set ((j : Fin 4) → Θ (e.2 j)))
    (meas : ∀ e ∈ tests, MeasurableSet (bad e)) (p : ℝ)
    (marginal : ∀ e ∈ tests, (Measure.pi law).real
      {ω₀ | (fun j => ω₀ (e.2 j)) ∈ bad e} ≤ p)
    (small : Real.exp 1 * p *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * m^4) : ℕ) + 1 : ℝ) < 1) :
    ∃ ω₀ : (a : Key) → Θ a, ∀ e ∈ tests, (fun j => ω₀ (e.2 j)) ∉ bad e := by
  classical
  let Ω := (a : Key) → Θ a
  let mu := Measure.pi law
  let source (a : Key) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω₀ : Ω => ω₀ a) (mΘ a)
  let leaves := @quarticStratumLeaves Key
  let hits (a : Key) := tests.filter (fun e => a ∈ leaves e)
  let A (e : QuarticStratumTest Key) : Set Ω := {ω₀ | (fun j => ω₀ (e.2 j)) ∈ bad e}
  have sourceMeas (a : Key) : source a ≤ (@MeasurableSpace.pi Key Θ mΘ) :=
    (measurable_iff_comap_le.mp (measurable_pi_apply a))
  have independent : ProbabilityTheory.iIndep source mu :=
    (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).mp
      (ProbabilityTheory.iIndepFun_pi (μ:=law) (X:=fun a => (id : Θ a → Θ a))
        (fun _ => measurable_id.aemeasurable))
  have readable (e : QuarticStratumTest Key) (he : e ∈ tests) :
      MeasurableSet[⨆ a ∈ (leaves e : Set Key), source a] (A e) := by
    let Z := ⨆ a ∈ (leaves e : Set Key), source a
    have single (a : Key) (ha : a ∈ leaves e) :
        @Measurable Ω (Θ a) Z (mΘ a) (fun ω₀ => ω₀ a) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le a ha le_rfl)
    have tuple : @Measurable Ω ((j : Fin 4) → Θ (e.2 j)) Z
        (@MeasurableSpace.pi (Fin 4) (fun j => Θ (e.2 j)) (fun j => mΘ (e.2 j)))
        (fun ω₀ j => ω₀ (e.2 j)) :=
      measurable_pi_iff.mpr (fun j => single _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact tuple (meas e he)
  have bounded (e : QuarticStratumTest Key) : (leaves e).card ≤ 4 := by
    simpa only [leaves, quarticStratumLeaves, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := e.2))
  let c := Fintype.card (Option (Fin 4 → Fin 3)) * m^4
  have incidence (e : QuarticStratumTest Key) (he : e ∈ tests) (a : Key) (ha : a ∈ leaves e) :
      e ∈ hits a ∧ (hits a).card ≤ c + 1 := by
    refine ⟨Finset.mem_filter.mpr ⟨he,ha⟩,?_⟩
    exact (incident_quartic_stratum_tests tests zone within a).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (localCount a) _)).trans (Nat.le_succ c))
  have mass := CompactParametrix.finite_local_lemma_avoidance_of_coordinate_incidence
    mu source sourceMeas independent tests A leaves hits 4 c p readable
    (fun e _ => bounded e) incidence marginal small
  have nz : mu (⋂ e ∈ tests, (A e)ᶜ) ≠ 0 := by
    intro zero
    rw [MeasureTheory.measureReal_def, zero, ENNReal.toReal_zero] at mass
    exact (not_le_of_gt (Real.exp_pos _)) mass
  obtain ⟨ω₀, good⟩ := nonempty_of_measure_ne_zero nz
  exact ⟨ω₀, fun e he => (Set.mem_iInter₂.mp good) e he⟩

/-- Normalize the original joint Haar measure on one of its chosen open strata. -/
noncomputable def nativeMomentStratumLaw {k : ℕ} (arity : Fin k → ℕ)
    (U : Set (nativeMomentBody arity)) : Measure U :=
  samplingProbability ((nativeMomentHaar arity).comap (Subtype.val :  U → nativeMomentBody arity))

theorem nativeMomentStratumLaw_probability {k : ℕ} (arity : Fin k → ℕ)
    (U : Set (nativeMomentBody arity)) (opened:IsOpen U) (positive:0<nativeMomentHaar arity U) :
    IsProbabilityMeasure (nativeMomentStratumLaw arity U) := by
  let μ:=nativeMomentHaar arity
  let fiber:=μ.comap (Subtype.val :  U → nativeMomentBody arity)
  have hon : fiber Set.univ=μ U := by
    rw [show fiber Set.univ = μ (Subtype.val '' (Set.univ:Set U)) from
      comap_subtype_coe_apply opened.measurableSet μ Set.univ]
    simp
  have compact : IsCompact (nativeMomentBody arity) :=
    isCompact_univ_pi (fun j => nativeSamplingUnitBall_compact (arity j))
  letI : IsFiniteMeasure μ := (compactMaterialHaar_spec _ _ compact).1
  letI : IsFiniteMeasure fiber := ⟨by rw [hon];exact measure_lt_top μ U⟩
  exact samplingProbability_univ fiber (hon.trans_ne positive.ne')

/-- One product probability law and one tuple elect both physical meshes. The
determinant and ratio tests see only the four named raw coordinates. Their input
probabilities are measured before the positive moment weights are fitted. -/
theorem ReachedGaussianPartition.joint_fixed_moment_grids [DecidableEq L]
    (w : ℝ) (bumps : E₁.PhysicalBumps R₀ w) (widths:∀x,E₁.width x≤16*w)
    (step : Fin 2 → {s:ℝ//0<s}) (degree slots sheets:ℕ) {rejection:ℝ}
    (sheetBound:∀i:↥E₁.labels,(R₀ i.val).packet.count≤sheets)
    (strata:∀i:↥E₁.labels,NativeMomentStrataAt (R₀ i.val).packet.arity degree slots rejection) :
    let Sites:=fun t:Fin 2=>Σi:↥E₁.labels,E₁.chargedGridIndex R₀ i (step t)
    let Bank:=fun t:Fin 2=>Σi:↥E₁.labels,E₁.chargedGridIndex R₀ i (step t) × Fin slots
    let Key:=Σt:Fin 2,Bank t
    let Θ:=fun (a:Key)=>↥(nativeMomentBody (R₀ a.2.1.val).packet.arity)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃ windows:∀a:Key,Set (nativeMomentBody (R₀ a.2.1.val).packet.arity),
      (∀a,IsOpen (windows a) ∧ 0 < nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a) ∧
        ENNReal.ofReal rejection<nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a)) ∧
      (∀a,IsProbabilityMeasure (nativeMomentStratumLaw (R₀ a.2.1.val).packet.arity (windows a))) ∧
      ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→ halo≤w →
      let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let zone:=fun a:Key=>Finset.univ.filter (fun b:Key =>
        dist (centers b) (origin a (owner b.2.1.val))≤halo)
      let localBound:=∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n
      let m:=⌈localBound⌉₊
      (∀a,(zone a).card≤m) ∧
      ∀tests:Finset (QuarticStratumTest Key),
      (∀e∈tests,∀j k, e.2 k∈zone (e.2 j)) →
      let law:=fun a:Key=>nativeMomentStratumLaw (R₀ a.2.1.val).packet.arity (windows a)
      ∀ (bad:(e:QuarticStratumTest Key)→Set ((j:Fin 4)→↥(windows (e.2 j)))),
        (∀e∈tests,MeasurableSet (bad e)) → ∀ p:ℝ,
        (∀e∈tests,(Measure.pi law).real {ω₀|(fun j=>ω₀ (e.2 j))∈bad e}≤p) →
        Real.exp 1*p*((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 →
        ∃packet:∀t:Fin 2,∀v:Sites t,NativeFixedMomentPacket (R₀ v.1.val).packet.arity degree slots,
          ∃raw:∀a:Key,↥(windows a),
          (∀a,(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2=(raw a).val) ∧
          ∀e∈tests,(fun j=>raw (e.2 j))∉bad e := by
  classical
  intro Sites Bank Key Θ roomCap
  have grid:=E₁.enlarged_cluster_grid_count R₀
  choose U opened reject correct using strata
  let windows (a:Key):Set (nativeMomentBody (R₀ a.2.1.val).packet.arity):=U a.2.1 a.2.2.2
  have win (a:Key):IsOpen (windows a) ∧
      0<nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a) ∧
      ENNReal.ofReal rejection<nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a) := by
    refine ⟨(opened _ _).1,(opened _ _).2,lt_of_not_ge (fun limited=>?_)⟩
    obtain ⟨v,within,out⟩:=reject a.2.1 a.2.2.2 (windows a) limited
    exact out within
  let law (a:Key):Measure ↥(windows a):=nativeMomentStratumLaw _ (windows a)
  letI prob : ∀a:Key,IsProbabilityMeasure (law a) := fun a=>
    nativeMomentStratumLaw_probability _ (windows a) (win a).1 (win a).2.1
  refine ⟨windows,win,prob,?_⟩
  intro origin halo nonneg small centers zone localBound m
  have bound (a:Key):(zone a).card≤m := by
    let row (t:Fin 2):Finset (Bank t):=Finset.univ.filter (fun b:Bank t=>
      dist (centers ⟨t,b⟩) (origin a (owner b.1.val))≤halo)
    have equal : zone a = (Finset.univ : Finset (Fin 2)).sigma row := by
      ext ⟨t, b⟩
      change (⟨t, b⟩ : Key) ∈ zone a ↔ (⟨t, b⟩ : Σ t, Bank t) ∈ Finset.univ.sigma row
      rw [Finset.mem_sigma]
      simp only [zone, row, Finset.mem_filter, Finset.mem_univ, true_and]
    have count (t:Fin 2) : ((row t).card:ℝ)≤
        ((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n :=
      grid w bumps widths sheets slots sheetBound (step t) (origin a) halo nonneg small
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      _ = ∑t:Fin 2,((row t).card:ℝ) := by
        rw [equal]
        change (((Finset.univ : Finset (Fin 2)).sigma row).card : ℝ) = _
        rw [Finset.card_sigma, Nat.cast_sum]
      _ ≤ localBound := Finset.sum_le_sum (fun t _=>count t)
      _ ≤ (m:ℝ) := Nat.le_ceil _
  refine ⟨bound,?_⟩
  intro tests within laws bad meas p marginal numeric
  obtain ⟨x, avoids⟩:=quartic_stratum_joint_avoidance (fun a:Key=>↥(windows a)) law
    tests zone within m bound bad meas p marginal numeric
  have solve (t:Fin 2) (v:Sites t):∃Q:NativeFixedMomentPacket (R₀ v.1.val).packet.arity degree slots,
      Q.rule.node=(fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).val) :=
    correct v.1 _ (fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).property)
  choose packet points using solve
  refine ⟨packet,x,?_,avoids⟩
  rintro ⟨t,i,l,j⟩
  exact congrFun (points t ⟨i,l⟩) j

/-- The coordinate change used by the physical grid is fixed by the
first radial arity election. Its individual coordinates still are the
original angular-radial samples of the moment rule. -/
def radialMomentCommonRead {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) :
    radialMomentBody old≃ᵐmaterialProductBody actual (fun j=>
      nativeRadialBodies (fun (_:H₀) k=>nativeSamplingUnitBall k) (sheet j) (actual j)) := by
  subst actual
  exact MeasurableEquiv.refl _

theorem radialMomentCommonRead_coordinate {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) (θ:radialMomentBody old) (j:Fin k) :
    ((radialMomentCommonRead sheet actual old selected θ).val j)=
      cast (congrArg (NativeMarkSource 96) (congrFun selected j).symm) (θ.val j) := by
  subst actual
  rfl

theorem radialMomentCommonRead_law {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) :
    let law:=nativeRadialLaws (H:=H₀) (fun _ k=>(volume:Measure (NativeMarkSource 96 k)))
    let K:=materialProductBody actual (fun j=>
      nativeRadialBodies (fun (_:H₀) k=>nativeSamplingUnitBall k) (sheet j) (actual j))
    MeasurePreserving (radialMomentCommonRead sheet actual old selected) (radialMomentHaar old)
      (compactMaterialHaar K (Measure.pi (fun j=>law (sheet j) (actual j)))) := by
  subst actual
  exact MeasurePreserving.id _

/-- Reading the original purchased sheet succession preserves the entire product
measure, including the independent radial interval in each selected sheet. -/
theorem radial_product_law_read {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) :
    let law:=nativeRadialLaws (H:=H₀) (fun _ k=>(volume:Measure (NativeMarkSource 96 k)))
    let body:=nativeRadialBodies (H:=H₀) (fun _ k=>nativeSamplingUnitBall k)
    let K:=materialProductBody actual (fun j=>body (sheet j) (actual j))
    ∃read:radialMomentBody old≃ᵐK,MeasurePreserving read (radialMomentHaar old)
      (compactMaterialHaar K (Measure.pi (fun j=>law (sheet j) (actual j)))) := by
  subst actual
  exact ⟨radialMomentCommonRead sheet _ old rfl,radialMomentCommonRead_law sheet _ old rfl⟩

noncomputable def radialMomentStratumLaw {k:ℕ} (arity:Fin k→ℕ)
    (U:Set (radialMomentBody arity)) : Measure U :=
  samplingProbability ((radialMomentHaar arity).comap (Subtype.val : U→ radialMomentBody arity))

theorem radialMomentStratumLaw_probability {k:ℕ} (arity:Fin k→ℕ)
    (U:Set (radialMomentBody arity)) (opened:IsOpen U) (positive:0<radialMomentHaar arity U) :
    IsProbabilityMeasure (radialMomentStratumLaw arity U) := by
  let μ:=radialMomentHaar arity
  let fiber:=μ.comap (Subtype.val : U→ radialMomentBody arity)
  have hon:fiber univ=μ U:=by
    rw [show fiber univ=μ (Subtype.val '' (univ:Set U)) from
      comap_subtype_coe_apply opened.measurableSet μ univ]
    simp
  have compact:IsCompact (radialMomentBody arity):=isCompact_univ_pi
    (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity j)))
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ compact).1
  letI:IsFiniteMeasure fiber:=⟨by rw [hon];exact measure_lt_top μ U⟩
  exact samplingProbability_univ fiber (hon.trans_ne positive.ne')

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
