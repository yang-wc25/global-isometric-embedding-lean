import CriticalEmbedding.Feedback.ActualBandVelocity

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredNativePriceRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section NativeBandLedger
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

/-- A single calibrated entry pays both original purchases. -/
theorem registered_pair_rate {h δ β η x y : ℝ} {first total : ForcingSeedRate}
    (hp : 0 < h) (small : h ≤ 1) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (coeff : 2*first.coefficient ≤ total.coefficient) (loss : first.loss ≤ total.loss)
    (left : first.Pays h δ β 0 x) (right : first.Pays h δ β 0 y) :
    total.Pays h δ (β+η) 0 (x+y) := by
  refine ⟨add_nonneg left.nonneg right.nonneg,(add_le_add left.bound right.bound).trans ?_⟩
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  rw [← two_mul,← mul_assoc]
  have cap : (2:ℝ)*(first.coefficient:ℝ) ≤ (total.coefficient:ℝ) := by exact_mod_cast coeff
  refine mul_le_mul cap (Real.rpow_le_rpow_of_exponent_ge hp small ?_)
    (Real.rpow_nonneg hp.le _) total.coefficient.property
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul (show (first.loss:ℝ) ≤ total.loss from loss)
    (le_add_of_nonneg_right ep) bp total.loss.property)

theorem registered_joined_at_rate
    (site : Site) (U : Fin 2 → Weight)
    (other : Letter → M → ℝ) (wv : Fin 2 → Letter → ℝ)
    (prior : ∀ t, Fin (U t).weight.count → FixedGaussianMaterial site)
    (geom : ∀ t, Fin (U t).weight.count → L × Model × StrongDual ℝ Model)
    (Q : ∀ t, MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)) (U t))
    (older : ∀ t, ChargedPhaseLayout (Q t) (prior t) (geom t))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (zero : ∀ t, (U t).weight.mean = 0)
    (o : L) (z : Model) (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (β η : ℝ)
    (total : ForcingSeedRate) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (coeff : 2*rate.coefficient ≤ total.coefficient) (loss : rate.loss ≤ total.loss)
    (observed : ∀ t, (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)).observedVelocityWindow
      (U t) o N ell rate β 0 z) :
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let picked := fun a => geom (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave : Letter → ℝ),
      let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P : MixedPrimaryCover A W, ChargedPhaseLayout P src picked →
        (∀ a, wave (Sum.inl a.val) = wv (read a).1 (Sum.inl (read a).2.val)) →
        A.observedVelocityWindow W o N ell total (β+η) 0 z := by
  intro W I read picked src wave A P layout waves
  choose O fee op member target table paid using observed
  let e := site.chart o
  let tab := WeightCarrierTable.integer W.weight W.label (A.phase o) (A.wavelength o)
  let region := ⋂ t, O t
  have opened : IsOpen region := isOpen_iInter_of_finite op
  have here : z ∈ region := Set.mem_iInter.mpr member
  have inside : ({z} : Set Model) ⊆ region := Set.singleton_subset_iff.mpr here
  have sub (t : Fin 2) : region ⊆ O t := Set.iInter_subset _ t
  have chart : region ⊆ e.target := (sub 0).trans (target 0)
  have mean : W.weight.mean = 0 := by
    change (U 0).weight.mean + (U 1).weight.mean = 0
    rw [zero,zero,add_zero]
  let cost := fun a => fee (read a).1 (some (read a).2)
  refine ⟨region,Option.elim' 0 cost,opened,here,chart,?_,?_⟩
  · apply fullVelocityJetTable_of_zero_mean_modes tab e
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) N ell region {z}
      opened inside chart mean cost
    intro a
    let t := (read a).1
    let k := (read a).2
    have modes := table t (some k)
    have eq (y : Model) (hy : y ∈ region) :=
      registered_velocity_slot P (Q t) layout (older t) other wave (wv t) a k rfl
        (by rw [named] <;> rfl) rfl rfl rfl (waves a) o y (chart hy) rfl rfl
    exact ⟨ForcingJet.congr opened inside (modes.1.restrict_domain (sub t))
        (fun y hy => congrArg Prod.fst (eq y hy)),
      ForcingJet.congr opened inside (modes.2.restrict_domain (sub t))
        (fun y hy => congrArg Prod.snd (eq y hy))⟩
  · let raw := fun p : I => fee p.1 (some p.2)
    have costSum : (∑ a, Option.elim' (0:ℝ) cost a) = ∑ t, ∑ k, fee t (some k) := by
      rw [Fintype.sum_option]
      change 0 + (∑ a, raw (read a)) = _
      rw [zero_add,read.sum_comp raw]
      dsimp only [I,raw]
      rw [Fintype.sum_sigma]
    have each (t : Fin 2) : rate.Pays site.amplitude site.δ β 0 (∑ k, fee t (some k)) := by
      refine (paid t).down (Finset.sum_nonneg (fun k _ => (table t (some k)).1.budget.2.1)) ?_
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (table t none).1.budget.2.1
    rw [costSum,Fin.sum_univ_two]
    exact registered_pair_rate site.positive site.small bp ep coeff loss (each 0) (each 1)

/-- The actual tag allowance includes the factor two in positive dimension. -/
theorem registered_native_count_factor (nPos : 0<n) (C sheets slots : ℕ) :
    let first := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
    let total := primaryGridCountRate n (registeredCoarseCount n C M L sheets*slots) 2 2
    2*first.coefficient ≤ total.coefficient := by
  intro first total
  have factor : 2 ≤ (2:ℕ)^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ n from nPos)
  have bound : 2*(physicalMaterialOverlap (n:=n) M L*sheets) ≤ registeredCoarseCount n C M L sheets :=
    (Nat.mul_le_mul_right _ factor).trans
      ((registeredReturnCount_bounds n M L sheets).1.trans (Nat.le_add_right _ _))
  have tags : 2*(physicalMaterialOverlap (n:=n) M L*sheets*slots) ≤ registeredCoarseCount n C M L sheets*slots := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  dsimp only [first,total,primaryGridCountRate]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tags) (zero_le _)

/-- After transferring both source observations to the requested
width, use the actual coarse tag allowance to join them. No further
increase of the velocity exponent is needed. -/
theorem registered_joined_reserved_width
    (site : Site) (U : Fin 2 → Weight)
    (other : Letter → M → ℝ) (wv : Fin 2 → Letter → ℝ)
    (prior : ∀ t, Fin (U t).weight.count → FixedGaussianMaterial site)
    (geom : ∀ t, Fin (U t).weight.count → L × Model × StrongDual ℝ Model)
    (Q : ∀ t, MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)) (U t))
    (older : ∀ t, ChargedPhaseLayout (Q t) (prior t) (geom t))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (zero : ∀ t, (U t).weight.mean = 0)
    (o : L) (z : Model) (N : ℕ) (ell : Pos) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 0 < n) (C sheets slots : ℕ) (sample shape freq chart : ℝ≥0) :
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
    let large := primaryGridCountRate n (registeredCoarseCount n C M L sheets*slots) 2 2
    let raw := registeredPrimaryWidthRate count sample shape freq chart N 0
    let total := registeredPrimaryWidthRate large sample shape freq chart N 0
    (∀ t, (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)).observedVelocityWindow
      (U t) o N ell raw (par.β+par.η) 0 z) →
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let picked := fun a => geom (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave : Letter → ℝ),
      let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P : MixedPrimaryCover A W, ChargedPhaseLayout P src picked →
        (∀ a, wave (Sum.inl a.val) = wv (read a).1 (Sum.inl (read a).2.val)) →
        A.observedVelocityWindow W o N ell total (par.β+par.η) 0 z := by
  intro count large raw total observed
  have factor : 2*count.coefficient ≤ large.coefficient :=
    registered_native_count_factor (M:=M) (L:=L) hn C sheets slots
  have coeff : 2*raw.coefficient ≤ total.coefficient := by
    let unit := chart*(sample*shape*(1+(2:ℝ≥0)^N*freq))
    change 2*(count.coefficient*unit) ≤ large.coefficient*unit
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right factor (zero_le _)
  have loss : raw.loss ≤ total.loss := le_rfl
  intro W I read picked src wave A P layout waves
  have joined := registered_joined_at_rate site U other wv prior geom Q older named zero o z N ell
    raw (par.β+par.η) 0 total (add_nonneg par.beta_pos.le par.eta_pos.le) le_rfl coeff loss
    observed src wave P layout waves
  rw [add_zero] at joined
  exact joined

#print axioms registered_joined_reserved_width

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- Every returned grade on the joined physical weight is charged to the
actual calibrated book. There is no additional amplitude gate. -/
theorem ReachedGaussianPartition.registered_two_band_at_native_price [DecidableEq L]
    (order p m J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (nPos : 0<n) (box : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos) (pre : ℝ)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,E₀.admitsBand R order par (x t) site.amplitude i a)
    (atoms:∀t:Fin 2,∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀t i l,(atoms t i l).count≤angles) (other:Letter→M→ℝ) (later:Letter→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackOrder m depth
    let d:=fun t:Fin 2=>(⟨Real.sqrt (site.amplitude^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let prim:=fun t i=>E₀.chargedGridPrimary R order p C par (band t) i (d t) (step t)
    let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage m
      (registeredCoarseCount n box M L sheets) angles det dv power pre mass material tariff.toNNReal value.toNNReal)
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let geometry := fun t => E₀.chargedGridPhaseData R order (step t) (d t) (atoms t)
    let picked := fun a => geometry (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave:Letter→ℝ),
      let live := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P:MixedPrimaryCover live W, ChargedPhaseLayout P src picked →
        (∀ l, W.weight.wavelength l = wave (Sum.inl l.val)) →
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W.observedGram W φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        (P.countRate = 2*count.coefficient → P.loss = count.loss*⟨par.β,par.beta_pos.le⟩ →
          P.countRate ≤ cost.primaryCount.coefficient ∧
          (P.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(par.β+par.η)) ∧
        ∀ j : Fin 3,
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          live.observedVelocityWindow W o (quarticFeedbackSourceOrder m depth j) v cost.primary (par.β+par.η) 0 z := by
  classical
  intro depth N d prim U mass material tariff count windows cost W I read geometry picked src wave live P layout wavelengths
  have smooth (t:Fin 2) (l:Fin (U t).weight.count) :
      ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l) := by
    let slots := Σ q:(Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))),Fin 1×Fin (atoms t q.1 q.2).count
    let a := (Fintype.equivFin slots).symm l
    exact ((atoms t a.1.1 a.1.2).positions (prim t a.1.1 a.1.2)).imagSmooth a.2.2
  constructor
  · intro φ waves e z u v
    apply (registered_joined_diagonal U (fun _ => rfl) smooth (fun _ => rfl) φ waves e z u v).trans
    apply Finset.sum_congr rfl
    intro t _
    simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using originalLatticeWeight_registered_zero
      (I₁:=Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t))))
      (angle:=fun j=>(R j.1.val).packet.commonBody)
      (law₁:=fun j=>(E₀.gaussian R order j.1).law₀) (points:=fun _=>1)
      (fun j=>atoms t j.1 j.2) (fun j _=>prim t j.1 j.2) (fun _=>(d t:ℝ)^2) φ waves e z u v
  have factor : 2*count.coefficient ≤ cost.primaryCount.coefficient :=
    registered_native_count_factor (M:=M) (L:=L) nPos box sheets angles
  have loss : count.loss ≤ cost.primaryCount.loss := by
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dv) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  constructor
  · intro amount spent
    rw [amount,spent,NNReal.coe_mul]
    exact ⟨factor,mul_le_mul (show (count.loss:ℝ) ≤ cost.primaryCount.loss from loss)
      (le_add_of_nonneg_right par.eta_pos.le) par.beta_pos.le cost.primaryCount.loss.property⟩
  intro j y yb o z hz width
  let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
  let k := quarticFeedbackSourceOrder m depth j
  have grade : k ≤ N := quarticFeedbackSourceOrder_le m depth j
  have cap := returnedVelocityAtlasBudget_covers site m depth j
  have selected (t:Fin 2) := E₀.registered_one_band_velocity R order p N J sheets angles C par
    (band t) site.small (step t) (spacing t) w (within t) bumps siteSmall sheetBound cut rate value
    positive early (admitted t) (atoms t) (angleBound t) other later fees μcap sheetCap lawBound sheetMass paid
  let prior := fun t => (selected t).choose
  let Q := fun t => (selected t).choose_spec.choose
  have both (t:Fin 2) := (selected t).choose_spec.choose_spec
  let wv := fun t => chargedWaveRegister (U t).weight.count (d t) later
  let raw := sampledPrimarySeedRate count (mass*material) tariff.toNNReal value.toNNReal chart N
  have coeff : 2*raw.coefficient ≤ cost.primary.coefficient := by
    let unit := chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal))
    change 2*(count.coefficient*unit) ≤ cost.primaryCount.coefficient*unit
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right factor (zero_le _)
  have price : raw.loss ≤ cost.primary.loss := add_le_add loss (le_refl (N:ℝ≥0))
  refine registered_joined_at_rate site U other wv prior geometry Q
    (fun t => (both t).2.2.1.1) (fun _ => rfl) (fun _ => rfl) o z k width raw par.β par.η
    cost.primary par.beta_pos.le par.eta_pos.le coeff price
    (fun t => (both t).2.2.2 k grade chart cap y yb o z hz) src wave P layout ?_
  intro l
  rw [← wavelengths l]
  change (d (read l).1:ℝ)^2 = _
  simp only [wv,chargedWaveRegister,if_pos (read l).2.isLt]

#print axioms ReachedGaussianPartition.registered_two_band_at_native_price

end NativeBandLedger
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredWidePriceRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section NativeBandRegions
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

theorem registered_band_box_sum {T : ℝ} (ht : 1 ≤ T)
    (C rooms sheets angles : ℕ) (np : 0<n) (cp : 1≤C) :
    2*(((rooms*sheets*angles:ℕ):ℝ) * (2*(2*T+(C:ℝ)*T)+1)^n) ≤
      (((C+1)^n*rooms*sheets*angles:ℕ):ℝ) * (9*T)^n := by
  have tp := zero_lt_one.trans_le ht
  have ex : T ≤ (C:ℝ)*T := le_mul_of_one_le_left tp.le (by exact_mod_cast cp)
  have width : 2*(2*(2*T+(C:ℝ)*T)+1) ≤ ((C:ℝ)+1)*(9*T) := by
    nlinarith only [ht,ex]
  have factor : (2:ℝ) ≤ 2^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1 ≤ n from np)
  calc
    _ ≤ (2:ℝ)^n*(((rooms*sheets*angles:ℕ):ℝ) * (2*(2*T+(C:ℝ)*T)+1)^n) :=
      mul_le_mul_of_nonneg_right factor (by positivity)
    _ = ((rooms*sheets*angles:ℕ):ℝ)*(2*(2*(2*T+(C:ℝ)*T)+1))^n := by rw [mul_pow]; ring
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ)*(((C:ℝ)+1)*(9*T))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) width n) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; push_cast; ring

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- Count the true compactly supported positions, including both real
and imaginary slots, before estimating the width of the lattice box. -/
theorem ReachedGaussianPartition.registered_raw_band_box [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (step:Pos) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (box : ℕ) (B : Set M) (anchor : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤
        (step:ℝ)*((box:ℝ)*site.amplitude^(-(par.β+par.β)))) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ v ∈ B, v ∈ tsupport (E₀.amplitude R i)
    let T := site.amplitude^(-(par.β+par.β))
    ((U.occupiedModes B).card:ℝ) ≤ ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n := by
  classical
  intro d prim U kept T
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac := ((step:ℝ)/(d:ℝ))^n
  let angle := fun a:Fin U.weight.count=>(enum a).2.2
  let sites (i:↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have hc (a:Fin U.weight.count) : center a∈(E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have bodies (a:Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,(angle a).val,-(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  let idx := fun a => -(pick a).2.val
  let coord := fun (i:↥E₀.labels) (k:Fin n) => ((step:ℝ)⁻¹ • (anchor (owner i.val)-(0:X))) k
  have inside (a) (ha:a∈U.occupiedModes B) :
      ∃ y ∈ E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a),
        (site.chart (owner (room a).val)).symm y ∈ B := by
    obtain ⟨_,v,hv,hit⟩ := Finset.mem_filter.mp ha
    have support : v ∈ (site.chart (owner (room a).val)).symm ''
        E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a) :=
      hit.elim (fun hr => (bodies a).2.2.1 hr) (fun hi => (bodies a).2.2.2.1 hi)
    obtain ⟨y,hy,rfl⟩ := support
    exact ⟨y,hy,hv⟩
  have active (a) (ha:a∈U.occupiedModes B) : room a ∈ kept := by
    obtain ⟨y,hy,hit⟩ := inside a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hit,(bodies a).2.2.2.2.1 ⟨y,hy,rfl⟩⟩
  have scaled : (d:ℝ)*(2/site.amplitude^par.β) = (step:ℝ)*(2*T) := by
    rw [spacing]
    change (d:ℝ)*(2/site.amplitude^par.β) =
      ((d:ℝ)*site.amplitude^par.β)*(2*site.amplitude^(-(par.β+par.β)))
    rw [show -(par.β+par.β)=(-par.β)+(-par.β) by ring,Real.rpow_add site.positive,
      Real.rpow_neg site.positive.le]
    field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne'] <;> ring
  have tp : 0 < T := Real.rpow_pos_of_pos site.positive _
  refine CriticalEmbedding.Convergence.registered_floor_site_count (U.occupiedModes B) kept room
    (fun a => (pick a).1.val) (fun a => (angle a).val) idx inj kept.card sheets angles le_rfl active
    (fun a _ => (pick a).1.isLt.trans_le (sheetBound _))
    (fun a _ => (angle a).isLt.trans_le (angleBound _ _)) coord (by positivity) ?_
  intro a ha
  obtain ⟨y,hy,hit⟩ := inside a ha
  let e := site.chart (owner (room a).val)
  have seen := spread (room a) (e.symm y) hit ((bodies a).2.2.2.2.1 ⟨y,hy,rfl⟩)
  rw [show site.chart (owner (room a).val) (e.symm y) = y from e.right_inv ((bodies a).2.1 hy),
    dist_eq_norm] at seen
  apply primaryGrid_coordinate_bound (0:X) (anchor (owner (room a).val)) step (idx a)
  intro j
  rw [←show center a=nativeGridCenter (0:X) step (idx a) from physicalLatticeSite_original step _]
  have split : anchor (owner (room a).val) - center a =
      (y - center a) + (anchor (owner (room a).val) - y) := by abel
  rw [split,PiLp.add_apply,mul_add]
  refine (abs_add_le _ _).trans (add_le_add (le_trans ?_ scaled.le) ?_)
  · apply (bodies a).2.2.2.2.2 (2:ℝ≥0) _ y hy j
    intro v hv k
    have q:v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
    exact (PiLp.norm_apply_le v k).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using q)
  · simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (anchor (owner (room a).val)-y) j).trans seen

/-- Both lattices are counted on the same coarse region. The second
count is absorbed before rounding by using the exact integer box width. -/
theorem ReachedGaussianPartition.registered_merged_lattice_price [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (bumps:E₀.PhysicalBumps R w)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀t i a,E₀.admitsBand R order par (x t) site.amplitude i a)
    (atoms:∀t:Fin 2,∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀t i l,(atoms t i l).count≤angles)
    (np : 0<n) (box : ℕ) (cp : 1≤box)
    (dv : ℕ) (power : Pos)
    (B : Set M) (anchor : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤
        (box:ℝ)*Real.sqrt (site.amplitude^(blockExponent stage)))
    (wide : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤ (box:ℝ)*(w:ℝ)) :
    let d:=fun t:Fin 2=>(⟨Real.sqrt (site.amplitude^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let prim:=fun t i=>E₀.chargedGridPrimary R order p C par (band t) i (d t) (step t)
    let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
    let tags := registeredCoarseCount n box M L sheets*angles
    let rate := samplingGridCountRate n tags 2 (fun _ : Unit => dv) (fun _ => power)
    let W := registered_band_weight U
    ∃ K : ℕ, (K:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss:ℝ)*(par.β+par.η))) ∧
      (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K := by
  classical
  intro d prim U tags rate W
  let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ v ∈ B, v ∈ tsupport (E₀.amplitude R i)
  let T := site.amplitude^(-(par.β+par.β))
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show -(par.β+par.β) ≤ (0:ℝ) by linarith only [par.beta_pos])
  have tp := zero_lt_one.trans_le ht
  have paid (t : Fin 2) : (((U t).occupiedModes B).card:ℝ) ≤
      ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n := by
    refine E₀.registered_raw_band_box R order p sheets angles C par (band t) (step t) (spacing t)
      sheetBound (admitted t) (atoms t) (angleBound t) box B anchor ?_
    intro i v hv hit
    apply (spread i v hv hit).trans
    have fine := registered_step_mul_scaled_return par (step:=Real.sqrt
      (site.amplitude^(blockExponent stage+2*par.β))*site.amplitude^par.β) site.positive rfl (box:ℝ)
    rw [← fine,spacing t]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small ?_))
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (Nat.cast_nonneg _) tp.le)
    rcases band t with h | h <;> rw [h] <;> linarith only [par.beta_pos]
  have pack := E₀.registered_wide_room_bound R box w bumps B anchor wide
  have funded : (box+1)^n*kept.card*sheets*angles ≤ tags :=
    Nat.mul_le_mul_right angles ((Nat.mul_le_mul_right sheets
      (Nat.mul_le_mul_left ((box+1)^n) pack)).trans (Nat.le_add_left _ (registeredReturnCount n M L sheets)))
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
  let pool := (Finset.univ : Finset (Fin 2)).sigma (fun t => (U t).occupiedModes B)
  have inside : W.occupiedModes B ⊆ pool.image read.symm := by
    intro a ha
    refine Finset.mem_image.mpr ⟨read a,?_,read.symm_apply_apply a⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩⟩
  have count := (Finset.card_le_card inside).trans Finset.card_image_le
  have ord : W.hasLetterOrder 1 := by
    intro l
    refine ⟨{Sum.inl l.val},integerPrimaryWords_of_letter ?_⟩
    exact (mem_integerPrimaryLetters _ _).mpr (Or.inr ⟨_,Finset.mem_singleton_self _,Or.inl rfl⟩)
  refine ⟨pool.card,?_,count,?_⟩
  · let basic := primaryGridCountRate n tags 2 2
    have bigger : basic.loss ≤ rate.loss := le_add_of_nonneg_right (zero_le _)
    have loss : ((basic.loss*⟨par.β,par.beta_pos.le⟩ : ℝ≥0):ℝ) ≤ (rate.loss:ℝ)*(par.β+par.η) := by
      rw [NNReal.coe_mul]
      exact mul_le_mul (show (basic.loss:ℝ) ≤ rate.loss from bigger)
        (le_add_of_nonneg_right par.eta_pos.le) par.beta_pos.le rate.loss.property
    calc
      _ = ∑ t : Fin 2, (((U t).occupiedModes B).card:ℝ) := by
        simp only [pool,Finset.card_sigma,Nat.cast_sum]
      _ ≤ ∑ _t : Fin 2, ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n :=
        Finset.sum_le_sum (fun t _ => paid t)
      _ = 2*(((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n) := by
        simp only [Fin.sum_univ_two,two_mul]
      _ ≤ _ := (registered_band_box_sum ht box kept.card sheets angles np cp).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr funded) (by positivity)).trans
          ((registered_primary_count_price (n:=n) site.positive par.beta_pos.le tags).le.trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg loss))
              rate.coefficient.property)))
  · exact (W.occupiedLetters_bound ord B).trans (by simpa only [mul_one] using count)

#print axioms ReachedGaussianPartition.registered_raw_band_box
#print axioms ReachedGaussianPartition.registered_merged_lattice_price

set_option maxHeartbeats 80000000 in
/-- The exact positions of the corrected table still lie in the original lattice boxes. -/
theorem ReachedGaussianPartition.registered_actual_band_box [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (box : ℕ) (B : Set M) (anchor : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤
        (step:ℝ)*((box:ℝ)*site.amplitude^(-(par.β+par.β)))) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ v ∈ B, v ∈ tsupport (E₀.amplitude R i)
    let T := site.amplitude^(-(par.β+par.β))
    ((U.occupiedModes B).card:ℝ) ≤ ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n := by
  classical
  intro d prim U kept T
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac := ((step:ℝ)/(d:ℝ))^n
  let angle := fun a:Fin U.weight.count=>(enum a).2.2
  let sites (i:↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have receipt (a:Fin U.weight.count) := E₀.registered_return_sampled R order p 0 sheets C
    par band small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted
    atoms raw F grid gain ha right floor (room a) (enum a).1.2 (angle a)
  choose src sourceEq centerEq widthEq frequencies wideBody inOriginal carried realSupp imagSupp
    f g data dataCenter dataWidth dataFreq freqCap profileEq realEq imagEq using receipt
  have hc (a:Fin U.weight.count) : center a∈(E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have bodies (a:Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,(angle a).val,-(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  let idx := fun a => -(pick a).2.val
  let coord := fun (i:↥E₀.labels) (k:Fin n) => ((step:ℝ)⁻¹ • (anchor (owner i.val)-(0:X))) k
  have inside (a) (ha:a∈U.occupiedModes B) :
      ∃ y ∈ E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a),
        (site.chart (owner (room a).val)).symm y ∈ B := by
    obtain ⟨_,v,hv,hit⟩ := Finset.mem_filter.mp ha
    have support : v ∈ (site.chart (owner (room a).val)).symm ''
        E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a) :=
      hit.elim (fun hr => realSupp a hr) (fun hi => imagSupp a hi)
    obtain ⟨y,hy,rfl⟩ := support
    exact ⟨y,hy,hv⟩
  have active (a) (ha:a∈U.occupiedModes B) : room a ∈ kept := by
    obtain ⟨y,hy,hit⟩ := inside a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hit,(bodies a).2.2.2.2.1 ⟨y,hy,rfl⟩⟩
  have scaled : (d:ℝ)*(2/site.amplitude^par.β) = (step:ℝ)*(2*T) := by
    rw [spacing]
    change (d:ℝ)*(2/site.amplitude^par.β) =
      ((d:ℝ)*site.amplitude^par.β)*(2*site.amplitude^(-(par.β+par.β)))
    rw [show -(par.β+par.β)=(-par.β)+(-par.β) by ring,Real.rpow_add site.positive,
      Real.rpow_neg site.positive.le]
    field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne'] <;> ring
  have tp : 0 < T := Real.rpow_pos_of_pos site.positive _
  refine CriticalEmbedding.Convergence.registered_floor_site_count (U.occupiedModes B) kept room
    (fun a => (pick a).1.val) (fun a => (angle a).val) idx inj kept.card sheets angles le_rfl active
    (fun a _ => (pick a).1.isLt.trans_le (sheetBound _))
    (fun a _ => (angle a).isLt.trans_le (angleBound _ _)) coord (by positivity) ?_
  intro a ha
  obtain ⟨y,hy,hit⟩ := inside a ha
  let e := site.chart (owner (room a).val)
  have seen := spread (room a) (e.symm y) hit ((bodies a).2.2.2.2.1 ⟨y,hy,rfl⟩)
  rw [show site.chart (owner (room a).val) (e.symm y) = y from e.right_inv ((bodies a).2.1 hy),
    dist_eq_norm] at seen
  apply primaryGrid_coordinate_bound (0:X) (anchor (owner (room a).val)) step (idx a)
  intro j
  rw [←show center a=nativeGridCenter (0:X) step (idx a) from physicalLatticeSite_original step _]
  have split : anchor (owner (room a).val) - center a =
      (y - center a) + (anchor (owner (room a).val) - y) := by abel
  rw [split,PiLp.add_apply,mul_add]
  refine (abs_add_le _ _).trans (add_le_add (le_trans ?_ scaled.le) ?_)
  · apply (bodies a).2.2.2.2.2 (2:ℝ≥0) _ y hy j
    intro v hv k
    have q:v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
    exact (PiLp.norm_apply_le v k).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using q)
  · simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (anchor (owner (room a).val)-y) j).trans seen

#print axioms ReachedGaussianPartition.registered_actual_band_box

set_option maxHeartbeats 80000000 in
/-- A single coarse count for both the nonzero modes and their letters. -/
theorem ReachedGaussianPartition.registered_actual_lattice_price [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (np : 0<n) (box : ℕ) (cp : 1≤box)
    (dv : ℕ) (power : Pos)
    (B : Set M) (anchor : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤
        (step:ℝ)*((box:ℝ)*site.amplitude^(-(par.β+par.β))))
    (wide : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤ (box:ℝ)*(w:ℝ)) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let tags := registeredCoarseCount n box M L sheets*angles
    let rate := samplingGridCountRate n tags 2 (fun _ : Unit => dv) (fun _ => power)
    ∃ K : ℕ, (K:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss:ℝ)*(par.β+par.η))) ∧
      (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  classical
  intro d prim U tags price
  let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ v ∈ B, v ∈ tsupport (E₀.amplitude R i)
  let T := site.amplitude^(-(par.β+par.β))
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show -(par.β+par.β) ≤ (0:ℝ) by linarith only [par.beta_pos])
  have tp := zero_lt_one.trans_le ht
  have paid : ((U.occupiedModes B).card:ℝ) ≤
      ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n :=
    E₀.registered_actual_band_box R order p sheets angles C par band small step spacing w within bumps siteSmall
      sheetBound cut rate value positive early admitted atoms raw F grid gain ha right floor angleBound box B anchor spread
  have pack := E₀.registered_wide_room_bound R box w bumps B anchor wide
  have funded : (box+1)^n*kept.card*sheets*angles ≤ tags :=
    Nat.mul_le_mul_right angles ((Nat.mul_le_mul_right sheets
      (Nat.mul_le_mul_left ((box+1)^n) pack)).trans (Nat.le_add_left _ (registeredReturnCount n M L sheets)))
  have ord : U.hasLetterOrder 1 := by
    intro l
    refine ⟨{Sum.inl l.val},integerPrimaryWords_of_letter ?_⟩
    exact (mem_integerPrimaryLetters _ _).mpr (Or.inr ⟨_,Finset.mem_singleton_self _,Or.inl rfl⟩)
  refine ⟨(U.occupiedModes B).card,?_,le_rfl,?_⟩
  · let basic := primaryGridCountRate n tags 2 2
    have bigger : basic.loss ≤ price.loss := le_add_of_nonneg_right (zero_le _)
    have loss : ((basic.loss*⟨par.β,par.beta_pos.le⟩ : ℝ≥0):ℝ) ≤ (price.loss:ℝ)*(par.β+par.η) := by
      rw [NNReal.coe_mul]
      exact mul_le_mul (show (basic.loss:ℝ) ≤ price.loss from bigger)
        (le_add_of_nonneg_right par.eta_pos.le) par.beta_pos.le price.loss.property
    calc
      _ ≤ ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n := paid
      _ ≤ 2*(((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := (registered_band_box_sum ht box kept.card sheets angles np cp).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr funded) (by positivity)).trans
          ((registered_primary_count_price (n:=n) site.positive par.beta_pos.le tags).le.trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg loss))
              price.coefficient.property)))
  · simpa only [mul_one] using U.occupiedLetters_bound ord B

#print axioms ReachedGaussianPartition.registered_actual_lattice_price

/-- A single natural number pays for both quadratures and both widths on
the actual twice-returned region, with the original calibrated rate. -/
theorem ReachedGaussianPartition.registered_joined_two_returns [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (bumps:E₀.PhysicalBumps R w)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀t i a,E₀.admitsBand R order par (x t) site.amplitude i a)
    (atoms:∀t:Fin 2,∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀t i l,(atoms t i l).count≤angles)
    (np : 0<n) (dv : ℕ) (power : Pos)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*par.β)
    {J : Type*} :
    let d:=fun t:Fin 2=>(⟨Real.sqrt (site.amplitude^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let prim:=fun t i=>E₀.chargedGridPrimary R order p C par (band t) i (d t) (step t)
    let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
    let box := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let tags := registeredCoarseCount n box M L sheets*angles
    let rate := samplingGridCountRate n tags 2 (fun _ : Unit => dv) (fun _ => power)
    let W := registered_band_weight U
    let legRadius := (2*((n:ℝ)+1))*Real.sqrt (site.amplitude^(blockExponent stage))
    ∀ (room w₂ w₃ : J → Set M),
    (∀ a, ∀ p ∈ room a, ∀ y ∈ room a, RegisteredMeshLeg site legRadius p y) →
    (∀ a, ∀ p ∈ room a, ∀ y ∈ w₂ a, RegisteredMeshLeg site legRadius p y) →
    (∀ a, ∀ p ∈ room a, ∀ y ∈ w₃ a, RegisteredMeshLeg site legRadius p y) →
    ∀ c : J,
    let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
    ∃ K : ℕ, (K:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss:ℝ)*(par.β+par.η))) ∧
      (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K := by
  classical
  intro d prim U box tags rate W legRadius room w₂ w₃ base second third c B
  let fineStep : Pos := ⟨Real.sqrt site.δ*site.amplitude^par.β,
    mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) (Real.rpow_pos_of_pos site.positive _)⟩
  obtain ⟨anchor,spread⟩ := E₀.registered_mesh_double_centers R par paid w bumps hw wide fine
    fineStep rfl room w₂ w₃ c (base c) second third
  let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  have pre := registered_atlas_mesh_price_spec site.atlas geo
  have four : 4 ≤ registeredAtlasMeshPrice site.atlas geo := by
    have dim : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
    have unit : (4:ℝ) ≤ 2*((n:ℝ)+1) := by linarith only [dim]
    have cap := (unit.trans (le_mul_of_one_le_left (by positivity) pre.1)).trans pre.2.1
    exact_mod_cast cap
  have twelve : 12 ≤ box := Nat.mul_le_mul_left 3 four
  refine E₀.registered_merged_lattice_price R order p sheets angles C par x band step spacing w bumps
    sheetBound admitted atoms angleBound np box (by omega) dv power B anchor ?_ ?_
  · intro i v hv hit
    exact (spread i v hv hit).2.trans_eq (registered_site_step_mul_scaled_return par site fine fineStep rfl (box:ℝ))
  · intro i v hv hit
    exact (spread i v hv hit).1.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast twelve) w.property.le)

#print axioms ReachedGaussianPartition.registered_joined_two_returns

end NativeBandRegions
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
