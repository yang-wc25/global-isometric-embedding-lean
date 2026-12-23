import CriticalEmbedding.Coefficients.NativeChargedNativeVelocities

/-!
# Charged Sitewise Native Velocities & Observed Velocity Windows

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
set_option maxHeartbeats 800000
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
open scoped NativeRadialOperators
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The spatial Jacobian, each corrected angular mass, and the center strength all
have separate bounds on the same grid. This estimate uses only the zeroth-order
entries of the already funded coefficients and allows a zero density. -/
private theorem ReachedGaussianPartition.charged_grid_magnitude_bound (order p J:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (d w step:{t:ℝ//0<t}) (small:(d:ℝ)≤w) (mesh:(step:ℝ)≤d)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (fees:ℕ→ℝ×ℝ)
    (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (μcap sheetCap:ℝ≥0) (hm:(E₀.gaussian R order i).law₀.real univ≤μcap)
    (hs:((R i.val).packet.density a:ℝ)≤sheetCap)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let jac:=((step:ℝ)/(d:ℝ))^n
    Real.sqrt (atoms.weight l)*Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) ≤
      Real.sqrt μcap*Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees) := by
  intro jac
  have mass : atoms.weight l≤μcap := (Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>(atoms.positive j).le) (Finset.mem_univ l)).trans (atoms.mass.le.trans hm)
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order C j).densityRead R E₀ order j C i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val|≤(fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p C i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have space : jac≤1 := pow_le_one₀ (div_nonneg step.property.le d.property.le) ((div_le_one d.property).mpr mesh)
  have sheet : jac*((R i.val).packet.density a:ℝ)≤sheetCap :=
    (mul_le_of_le_one_left ((R i.val).packet.density a).property space).trans hs
  exact mul_le_mul (Real.sqrt_le_sqrt mass)
    (Real.sqrt_le_sqrt (mul_le_mul sheet (max_le nonneg strength) (le_max_left _ _) sheetCap.property))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- All observations of the actual primary fields, at their coarse and fine return
widths. The count and the velocity prices use the same finite register. Only active
supports contribute, and the zero Fourier mean carries zero velocity. -/
theorem ReachedGaussianPartition.charged_grid_observed_velocity_window_on_buffer [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  intro d prim U mass material tariff count wave
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac:=((step:ℝ)/(d:ℝ))^n
  let scalar := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
    Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
      max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hRoomData : ∀ a : Fin U.weight.count, E₀.chargedGridRoom R order step atoms a = (enum a).1.1 := fun a => by
    unfold ReachedGaussianPartition.chargedGridRoom
    refine congrArg (fun nd : layout => nd.1.1) ?_
    rfl
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteRealAt atoms prim) ?_)
    rfl
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteImagAt atoms prim) ?_)
    rfl
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    refine congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms) ?_
    rfl
  have hwReg : ∀ a : Fin U.weight.count,
      wave (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2 :=
    fun a => by simp only [wave, chargedWaveRegister, a.isLt, ↓reduceIte]; rfl
  obtain ⟨cover,countEq,lossEq,src,geom,_,letter⟩ := E₀.charged_sitewise_native_velocities_of_node R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms angleBound other wave prim U enum pick hPick hPrim
    (E₀.chargedGridPhaseData R order step d atoms)
    (E₀.chargedGridRoom R order step atoms) hRoomData inj hLabel hReal hImag hPhase hwReg
  refine ⟨src,?_⟩
  intro phase observed
  let originalCover : MixedPrimaryCover observed U :=
    ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
      cover.label,cover.countRate,cover.loss,cover.count⟩
  refine ⟨originalCover,countEq,lossEq,geom,?_⟩
  intro k grade chart chartBound y receiver o z hz v
  have mesh : (step:ℝ)≤d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le small par.beta_pos.le))
  have scalarCap (a:Fin U.weight.count) : scalar a≤(mass*material:ℝ≥0) := by
    have hc : center a∈(E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact E₀.charged_grid_magnitude_bound R order p J C (room a) (pick a).1 d w step within mesh
      (center a) hc fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
  let tab := fun t:L=>WeightCarrierTable.integer U.weight U.label (observed.phase t) (observed.wavelength t)
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let τ := par.β+par.η
  let sourceCap := ((mass*material:ℝ≥0):ℝ)*(tariff.toNNReal:ℝ)*(1+(2:ℝ)^N*(value.toNNReal:ℝ))
  let moved := site.amplitude^(-(N:ℝ)*τ)
  let eachFee := (chart:ℝ)*(moved*sourceCap)
  let list : Option (Fin U.weight.count) → ℝ := Option.elim' 0 (fun a=>if a∈active then eachFee else 0)
  have target : z∈(site.chart o).target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have y0 : 0≤y := by rcases receiver with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have smallV : (v:ℝ)≤1 := (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le small y0)).trans_eq Real.sqrt_one
  have mv : 0≤moved := Real.rpow_nonneg site.positive.le _
  have sc : 0≤sourceCap := by dsimp only [sourceCap]; positivity
  have ef : 0≤eachFee := mul_nonneg chart.property (mul_nonneg mv sc)
  have carried (a:Fin U.weight.count) (hit:a∈active) :
      ∃O:Set Model,IsOpen O ∧ z∈O ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) eachFee := by
    obtain ⟨_,_,_,_,freq,window,Ω,openΩ,marked,domain,re,im⟩ := letter a
    obtain ⟨p₀,hp₀,eqp⟩ := (Finset.mem_filter.mp hit).2
    let e := site.chart (cover.source a)
    have atSource : (site.chart o).symm z∈e.source := eqp ▸ e.map_target (domain (marked hp₀))
    have atP : e ((site.chart o).symm z)=p₀ := by rw [←eqp];exact e.right_inv (domain (marked hp₀))
    let rawFee := scalar a*tariff*(1+(2:ℝ)^N*‖(src a).frequency‖)
    let factor := (max 1 ((v:ℝ)/(d:ℝ)))^k
    have fr : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).1) (factor*rawFee) :=
      re.change_width grade Subset.rfl Subset.rfl
    have fi : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).2) (factor*rawFee) :=
      im.change_width grade Subset.rfl Subset.rfl
    have factorBound : factor≤moved :=
      (forcingSeed_width_ratio site.positive small par.beta_pos.le par.eta_pos.le band receiver k).trans
        (Real.rpow_le_rpow_of_exponent_ge site.positive small (by
          have kk:(k:ℝ)≤N:=by exact_mod_cast grade
          dsimp only [τ]
          nlinarith only [mul_le_mul_of_nonneg_right kk (add_nonneg par.beta_pos.le par.eta_pos.le)]))
    have rawCap : rawFee≤sourceCap := mul_le_mul
      (mul_le_mul (scalarCap a) (Real.le_coe_toNNReal _) (by
        dsimp only [tariff]
        have nn := E₀.physical_amplitude_observer R w bumps siteSmall (N+1) (owner (room a).val)
          (∅:Set Model) (empty_subset _)
        obtain ⟨_,q⟩:=nn
        exact mul_nonneg (mul_nonneg (by positivity) (q (room a)).1) (NNReal.coe_nonneg _))
        (NNReal.coe_nonneg _))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freq.trans (Real.le_coe_toNNReal _)) (by positivity)))
      (by positivity) (by positivity)
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    obtain ⟨V,op,mem,rr,ii⟩ := returnedVelocity_at_observer U site phase wave
      (cover.source a) o (some a) k v smallV Ω (cover.body a) openΩ z target atSource T (by exact_mod_cast tr.1)
      (by change e ((site.chart o).symm z)∈Ω;rw [atP];exact marked hp₀)
      (by change e ((site.chart o).symm z)∈cover.body a;rw [atP];exact hp₀)
      (fun l positive enough=>tr.2 site.center site.scale site.smallScale _ _ z hz
        (window ⟨p₀,hp₀,eqp⟩) l positive (by omega)) (factor*rawFee) ⟨fr,fi⟩
    have price : (returnedVelocityChartPrice T k:ℝ)*(factor*rawFee)≤eachFee :=
      mul_le_mul (by exact_mod_cast chartBound) (mul_le_mul factorBound rawCap re.budget.2.1 mv)
        fr.budget.2.1 chart.property
    exact ⟨V,op,mem,rr.increase price,ii.increase price⟩
  have off (a:Fin U.weight.count) (outside:a∉active) :
      (site.chart o).symm z∉tsupport (U.weight.realField a)∪tsupport (U.weight.imagField a) := by
    intro hit
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.elim (fun h => cover.realBody a h) (fun h => cover.imagBody a h)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab o) (site.chart o)
    (original_mixed_chart_maximal (site:=site) o) k v (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _:Model=>(0:PacketTarget)) y‖≤0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:PacketTarget),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,member,ins,table⟩ := exists_singleton_fullVelocityJetTable (tab o) (site.chart o) z target
    k v (site.chart o).target (site.chart o).open_target target active (fun _=>eachFee) 0 off mean carried
  refine ⟨O,list,op,member,ins,table,?_⟩
  have countPaid : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count o z hz).trans ?_⟩
    rw [countEq,lossEq]
    dsimp only [τ, count, ForcingSeedRate.value, NNReal.coe_mul]
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ count.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive small
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right par.eta_pos.le) (NNReal.coe_nonneg _))
  let word : ForcingSeedRate := ⟨chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal)),N⟩
  have single : word.Pays site.amplitude site.δ τ 0 eachFee := by
    refine ⟨ef,?_⟩
    dsimp only [word,eachFee,moved,sourceCap,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have total : (∑a,list a)=(active.card:ℝ)*eachFee := by
    rw [Fintype.sum_option]
    have restrict : (∑i,list (some i))=∑i∈active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi=>by simp [list,hi])).symm
    have constant : (∑i∈active,list (some i))=∑_i∈active,eachFee :=
      Finset.sum_congr rfl (fun i hi=>by simp [list,hi])
    rw [restrict,constant]
    simp [list,nsmul_eq_mul]
  rw [total]
  exact countPaid.mul site.positive (Real.rpow_pos_of_pos site.positive _) single

theorem ReachedGaussianPartition.charged_grid_observed_velocity_window_with_mark [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,hc,hl,geometry,price⟩:=E₀.charged_grid_observed_velocity_window_on_buffer R order p N J sheets angles C par band small step spacing
    w within bumps siteSmall sheetBound cut rate value positive early admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,cover,hc,hl,geometry.1,price⟩

theorem ReachedGaussianPartition.charged_grid_observed_velocity_window_and_cover [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,hc,hl,_,all⟩ := E₀.charged_grid_observed_velocity_window_with_mark R order p N J
    sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value positive
    early admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,cover,hc,hl,all⟩

/-- All observations of the actual primary fields, at their coarse and fine return
widths. The count and the velocity prices use the same finite register. Only active
supports contribute, and the zero Fourier mean carries zero velocity. -/
theorem ReachedGaussianPartition.charged_grid_observed_velocity_window [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  intro d prim U mass material tariff count wave
  obtain ⟨src,_,_,_,all⟩ := E₀.charged_grid_observed_velocity_window_and_cover R order p N J
    sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value positive
    early admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,all⟩

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
