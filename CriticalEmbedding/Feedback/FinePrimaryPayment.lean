import CriticalEmbedding.Feedback.FineAngularTable

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredFineSharpRate
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter Convergence.Smoothing
open scoped Classical NNReal
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Reserve one copy of eta for a fixed coefficient, after paying the
bill's eta and all N changes of width. At coefficient zero, payment
is equivalent to vanishing of the actual charge. -/
theorem registered_fine_sharp_entry
    (rate : ForcingSeedRate) {C₀ η : ℝ} {N : ℕ} (ep : 0 < η) (two : 2 ≤ N)
    (loss : (rate.loss:ℝ) = C₀+(N:ℝ)) (K : ℝ) (kn : 0 ≤ K) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      ∀ β δ charge : ℝ, 0 ≤ charge →
      charge ≤ K*(h^(-(C₀*(β+η)))*((h^(-β))^N*h^(-η))) →
      (rate.Pays h δ (β+η) 0 charge ↔ ((rate.coefficient:ℝ) = 0 → charge = 0)) := by
  let c := (rate.coefficient:ℝ)
  have cn : 0 ≤ c := rate.coefficient.property
  have dn : 0 ≤ K/c := div_nonneg kn cn
  have cut := fixedSourceThreshold_spec dn ep one_pos
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro h hp entered β δ charge nonneg bound
  have small : h ≤ 1 := entered.trans cut.2.1.le
  have value : rate.value h δ (β+η) 0 = c*h^(-(rate.loss:ℝ)*(β+η)) := by
    simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    <;> rfl
  constructor
  · intro paid zero
    have le := paid.bound
    rw [value,show c = 0 from zero,zero_mul] at le
    exact le_antisymm le nonneg
  intro compatible
  refine ⟨nonneg,?_⟩
  rw [value]
  rcases cn.eq_or_lt with zero | pos
  · rw [compatible zero.symm,← zero,zero_mul] <;> exact le_rfl
  have spend : K/c*h^η ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      cut.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl (K/c) dn le_rfl
  have factor : K*h^η ≤ c := by
    rw [div_mul_eq_mul_div] at spend
    exact (div_le_one pos).mp spend
  have extra : (2:ℝ)*η ≤ (N:ℝ)*η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast two) ep.le
  apply bound.trans
  calc
    _ = K*h^(-(C₀*(β+η))+(-β*(N:ℝ)+ -η)) := by
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    _ ≤ K*h^(η + -(rate.loss:ℝ)*(β+η)) := by
      apply mul_le_mul_of_nonneg_left _ kn
      apply Real.rpow_le_rpow_of_exponent_ge hp small
      rw [loss]
      nlinarith only [extra]
    _ = K*h^η*h^(-(rate.loss:ℝ)*(β+η)) := by rw [Real.rpow_add hp,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg hp.le _)

#print axioms registered_fine_sharp_entry

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Use the count before inflating it to the fourfold exponent. The
threshold depends only on the fixed prices and the elected rate. -/
theorem registered_fine_sharp_price
    (rate : ForcingSeedRate) (slots : ℕ) (countFee chart : ℝ≥0) (fixed : ℝ)
    {C₀ β η : ℝ} {N : ℕ} (bp : 0 ≤ β) (ep : 0 < η) (two : 2 ≤ N)
    (loss : (rate.loss:ℝ) = C₀+(N:ℝ)) :
    let A := (slots:ℝ)*registeredClosedMultiplicity n (Fintype.card L)*8*(countFee:ℝ)
    ∃ cap : Pos, ∀ site : MixedPhysicalSite (ℕ⊕ℕ) L n M,
    site.amplitude ≤ (cap:ℝ) →
    ∀ (k : ℕ) (v w : Pos) (bill : ℝ) (active : ℕ),
      k ≤ N →
      returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart →
      (w:ℝ)/(v:ℝ) ≤ site.amplitude^(-β) →
      bill ≤ fixed*site.amplitude^(-η) →
      (active:ℝ) ≤ A*site.amplitude^(-(C₀*(β+η))) →
      let charge := (active:ℝ)*registeredFineObserverFee site k v w bill
      0 ≤ charge → ∀ δ : ℝ,
      (rate.Pays site.amplitude δ (β+η) 0 charge ↔ ((rate.coefficient:ℝ) = 0 → charge = 0)) := by
  intro A
  have an : 0 ≤ A := by unfold A registeredClosedMultiplicity; positivity
  let K := A*((chart:ℝ)*|fixed|)
  have kn : 0 ≤ K := mul_nonneg an (mul_nonneg chart.property (abs_nonneg _))
  obtain ⟨cap,spend⟩ := registered_fine_sharp_entry rate ep two loss K kn
  refine ⟨cap,?_⟩
  intro site entered k v w bill active grade chartBound ratio fee counted charge nonneg δ
  let h := site.amplitude
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let P := (returnedVelocityChartPrice T k:ℝ)
  let u := max 1 ((w:ℝ)/(v:ℝ))
  have hp : 0 < h := site.positive
  have one : 1 ≤ h^(-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp site.small (neg_nonpos.mpr bp)
  have un : 0 ≤ u := le_max_of_le_left zero_le_one
  have moved : u^k ≤ (h^(-β))^N :=
    (pow_le_pow_left₀ un (max_le one ratio) k).trans (pow_le_pow_right₀ one grade)
  have pn : 0 ≤ P := NNReal.coe_nonneg _
  have cf : P ≤ (chart:ℝ) := chartBound
  have limit : 0 ≤ |fixed|*h^(-η) := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.le _)
  have paid : u^k*bill ≤ (h^(-β))^N*(|fixed|*h^(-η)) := by
    have price : bill ≤ |fixed|*h^(-η) := fee.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _))
    exact (mul_le_mul_of_nonneg_left price (pow_nonneg un _)).trans
      (mul_le_mul_of_nonneg_right moved limit)
  have total : 0 ≤ (h^(-β))^N*(|fixed|*h^(-η)) :=
    mul_nonneg (pow_nonneg (Real.rpow_nonneg hp.le _) _) limit
  have each : P*(u^k*bill) ≤ (chart:ℝ)*((h^(-β))^N*(|fixed|*h^(-η))) :=
    (mul_le_mul_of_nonneg_left paid pn).trans (mul_le_mul_of_nonneg_right cf total)
  apply spend h hp entered β δ charge nonneg
  change (active:ℝ)*(P*(u^k*bill)) ≤ K*(h^(-(C₀*(β+η)))*((h^(-β))^N*h^(-η)))
  calc
    _ ≤ (active:ℝ)*((chart:ℝ)*((h^(-β))^N*(|fixed|*h^(-η)))) :=
      mul_le_mul_of_nonneg_left each (Nat.cast_nonneg _)
    _ ≤ (A*h^(-(C₀*(β+η))))*((chart:ℝ)*((h^(-β))^N*(|fixed|*h^(-η)))) :=
      mul_le_mul_of_nonneg_right counted (mul_nonneg chart.property total)
    _ = _ := by unfold K; ring

#print axioms registered_fine_sharp_price

/-- Pay the exact all-slot sum. In the positive-coefficient case the last
test follows from positivity alone. Zero can also be used when the charge
vanishes, for example when there are no active slots. -/
theorem registered_fine_sharp_window
    (rate : ForcingSeedRate) (slots : ℕ) (countFee chart : ℝ≥0) (fixed : ℝ)
    {C₀ β η : ℝ} {N : ℕ} (bp : 0 ≤ β) (ep : 0 < η) (two : 2 ≤ N)
    (loss : (rate.loss:ℝ) = C₀+(N:ℝ)) :
    ∃ cap : Pos, ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
      (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ),
    site.amplitude ≤ (cap:ℝ) →
    ∀ (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (zero : W.weight.mean = 0)
      (source : Fin W.weight.count → L) (F H : Fin W.weight.count → M → Y)
      (sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i)) {J : ℕ} {v : Pos} {bill : ℝ},
    RegisteredFineReplacementRows site phase wave W source F H sf J v bill →
    bill ≤ fixed*site.amplitude^(-η) →
    ∀ (k : ℕ), k+1 ≤ J → k ≤ N →
    returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart →
    ∀ (w : Pos), (w:ℝ) ≤ 1 → (w:ℝ)/(v:ℝ) ≤ site.amplitude^(-β) →
    ∀ o : L, ∀ z ∈ site.obs o,
    let actual := site.withMaterialPhases phase wave
    let R := registeredFineReplace W Finset.univ F H sf
    let active := registeredFineReplaceActive Finset.univ F H ((site.chart o).symm z)
    let charge := (active.card:ℝ)*registeredFineObserverFee site k v w bill
    (active.card:ℝ) ≤ (slots:ℝ)*registeredClosedMultiplicity n (Fintype.card L)*8*
      (countFee:ℝ)*site.amplitude^(-(C₀*(β+η))) →
    ((rate.coefficient:ℝ) = 0 → charge = 0) →
    rate.Pays site.amplitude site.δ (β+η) 0 charge ∧
      actual.observedVelocityWindow R o k w rate (β+η) 0 z := by
  obtain ⟨cap,usePrice⟩ := registered_fine_sharp_price (n:=n) (M:=M) (L:=L)
    rate slots countFee chart fixed bp ep two loss
  refine ⟨cap,?_⟩
  intro site phase wave entered W zero source F H sf J v bill rows bound
    k order grade chartBound w small ratio o z hz actual R active charge counted compatible
  obtain ⟨total,P,op,mem,inside,table⟩ :=
    registered_fine_replace_all W zero source F H sf rows k order w small o z hz
  let fees := registeredFineReplaceFees Finset.univ F H ((site.chart o).symm z) 0
    (registeredFineObserverFee site k v w bill)
  have nn : 0 ≤ ∑ t, fees t := Finset.sum_nonneg fun t _ => (table t).1.budget.2.1
  have nonneg : 0 ≤ charge := nn.trans_eq total
  have paid : rate.Pays site.amplitude site.δ (β+η) 0 charge :=
    (usePrice site entered k v w bill active.card grade chartBound ratio bound counted
      nonneg site.δ).mpr compatible
  exact ⟨paid,P,_,op,mem,inside,table,paid.down nn total.le⟩

#print axioms registered_fine_sharp_window

/-- The mean movement update leaves the sampled primary unchanged.
Its loss is the spectral count plus the full source order. Its coefficient
contains every physical factor and may be zero. -/
theorem registered_fine_sharp_schedule
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    (stage grade tags slots dim : ℕ) (power : Pos) (base : NativeGridSeedCosts)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots base dim power pre mass intensity shape frequency)
    let depth := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackOrder grade depth
    let count := samplingGridCountRate n (tags*slots) 2 (fun _ : Unit => dim) (fun _ => power)
    let chart := returnedVelocityAtlasBudget atlas geometry.window geometry.closed geometry.inside grade depth
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    cost.primaryCount = count ∧
    cost.primary = sampledPrimarySeedRate count (mass*intensity) shape frequency chart N ∧
    cost.primary.coefficient =
      count.coefficient*(chart*((mass*intensity)*shape*(1+(2:ℝ≥0)^N*frequency))) ∧
    (cost.primary.loss:ℝ) = C₀+(N:ℝ) ∧ 2 ≤ N := by
  intro cost depth N count chart C₀
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · change ((count.loss+(N:ℝ≥0):ℝ≥0):ℝ) = (count.loss:ℝ)+(N:ℝ)
    rw [NNReal.coe_add,NNReal.coe_natCast]
  · dsimp only [N,quarticFeedbackOrder]
    omega

#print axioms registered_fine_sharp_schedule

/-- A vanishing count or chart budget forces the charge itself to vanish.
For the remaining zero branch only the product of the three physical
factors needs to be checked. -/
theorem registered_fine_sharp_ready
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (rate : ForcingSeedRate)
    (countFee chart mass intensity shape frequency : ℝ≥0) (N k : ℕ) (v w : Pos)
    (bill : ℝ) (active : ℕ) {A t : ℝ}
    (formula : rate.coefficient =
      countFee*(chart*((mass*intensity)*shape*(1+(2:ℝ≥0)^N*frequency))))
    (counted : (active:ℝ) ≤ A*(countFee:ℝ)*t)
    (charts : returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart) :
    let charge := (active:ℝ)*registeredFineObserverFee site k v w bill
    ((mass*intensity)*shape = 0 → charge = 0) →
    0 < (rate.coefficient:ℝ) ∨ charge = 0 := by
  intro charge physical
  by_cases z : countFee = 0
  · rw [z,NNReal.coe_zero,mul_zero,zero_mul] at counted
    right
    dsimp only [charge]
    rw [le_antisymm counted (Nat.cast_nonneg _),zero_mul]
  by_cases c : chart = 0
  · rw [c] at charts
    have none := le_antisymm charts (zero_le _)
    right
    dsimp only [charge,registeredFineObserverFee]
    rw [none,NNReal.coe_zero,zero_mul,mul_zero]
  by_cases f : (mass*intensity)*shape = 0
  · exact Or.inr (physical f)
  have cp : 0 < countFee := lt_of_le_of_ne (zero_le _) (Ne.symm z)
  have ch : 0 < chart := lt_of_le_of_ne (zero_le _) (Ne.symm c)
  have fp : 0 < (mass*intensity)*shape := lt_of_le_of_ne (zero_le _) (Ne.symm f)
  have pp : 0 < rate.coefficient := by
    rw [formula]
    exact mul_pos cp (mul_pos ch (mul_pos fp (add_pos_of_pos_of_nonneg one_pos (zero_le _))))
  exact Or.inl pp

#print axioms registered_fine_sharp_ready

/-- Both real observation widths are available at the elected source
orders. One threshold works for all observers, all slots and both widths. -/
theorem registered_fine_sharp_actual
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (grade tags slots dim : ℕ) (power : Pos) (base : NativeGridSeedCosts)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) (fixed : ℝ) :
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots base dim power pre mass intensity shape frequency)
    let depth := nativeGridFeedbackDepth n stage
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    ∃ cap : Pos, ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
      (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ),
    site.atlas = atlas → site.window = geometry.window → site.amplitude ≤ (cap:ℝ) →
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let actual := site.withMaterialPhases phase wave
    ∀ (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (zero : W.weight.mean = 0)
      (cover : MixedPrimaryCover actual W), cover.countRate = cost.primaryCount.coefficient →
    ∀ (source : Fin W.weight.count → L) (F H : Fin W.weight.count → M → Y)
      (sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i)) {J : ℕ} {bill : ℝ},
    RegisteredFineReplacementRows site phase wave W source F H sf J v bill →
    bill ≤ fixed*h^(-par.η) →
    ∀ j : Fin 3, let k := quarticFeedbackSourceOrder grade depth j
      k+1 ≤ J →
      ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
      let w : Pos := ⟨Real.sqrt (h^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ o : L, ∀ z ∈ site.obs o,
      let R := registeredFineReplace W Finset.univ F H sf
      let active := registeredFineReplaceActive Finset.univ F H ((site.chart o).symm z)
      let charge := (active.card:ℝ)*registeredFineObserverFee site k v w bill
      (active.card:ℝ) ≤ (slots:ℝ)*registeredClosedMultiplicity n (Fintype.card L)*8*
        (cover.countRate:ℝ)*h^(-(C₀*(par.β+par.η))) →
      (0 < (cost.primary.coefficient:ℝ) ∨ charge = 0) →
      cost.primary.Pays h site.δ (par.β+par.η) 0 charge ∧
        actual.observedVelocityWindow R o k w cost.primary (par.β+par.η) 0 z := by
  intro cost depth C₀
  let N := quarticFeedbackOrder grade depth
  let chart := returnedVelocityAtlasBudget atlas geometry.window geometry.closed geometry.inside grade depth
  obtain ⟨_,_,_,loss,two⟩ := registered_fine_sharp_schedule geometry stage grade tags slots dim
    power base pre mass intensity shape frequency
  obtain ⟨cap,observe⟩ := registered_fine_sharp_window (n:=n) (M:=M) (L:=L)
    (N:=N) (C₀:=C₀) cost.primary slots cost.primaryCount.coefficient chart fixed
    par.beta_pos.le par.eta_pos two loss
  refine ⟨cap,?_⟩
  intro site phase wave same windows entered h v actual W zero cover count source F H sf J bill
    rows bound j k order y band w o z hz R active charge counted ready
  have fits (A : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry A)
      (eq : site.atlas = A) (win : site.window = geo.window) :
      returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤
        returnedVelocityAtlasBudget A geo.window geo.closed geo.inside grade depth := by
    subst A
    obtain ⟨window,closed,inside⟩ := geo
    change site.window = window at win
    subst window
    exact returnedVelocityAtlasBudget_covers site grade depth j
  have yn : 0 ≤ y := by
    rcases band with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have small : (w:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small yn)).trans_eq Real.sqrt_one
  have ratio : (w:ℝ)/(v:ℝ) ≤ h^(-par.β) := by
    change Real.sqrt (h^y)/Real.sqrt (h^(blockExponent stage+2*par.β)) ≤ h^(-par.β)
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_sub site.positive]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases band with rfl | rfl <;> linarith only [par.beta_pos]
  rw [count] at counted
  exact observe site phase wave entered W zero source F H sf rows bound k order
    (quarticFeedbackSourceOrder_le grade depth j) (fits atlas geometry same windows)
    w small ratio o z hz counted (fun eq => ready.resolve_left (fun pos => pos.ne' eq))

#print axioms registered_fine_sharp_actual

/-- The current J = first base + 3 covers both successor source reads. -/
theorem registered_fine_sharp_successor (grade depth : ℕ) (i : Fin 2) :
    quarticFeedbackSourceOrder grade depth i.succ + 1 ≤ quarticFeedbackBase grade depth 0 + 3 := by
  rw [← quarticFeedback_successive_orders]
  exact registered_fine_joint_grade grade depth i.castSucc

#print axioms registered_fine_sharp_successor

end RegisteredFineSharpRate

section RegisteredFineZeroShape
open Filter Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical MeasureTheory NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- For the actual return prices the two equal summands have a strictly
positive coefficient. Only the signal factor can kill the shape. -/
theorem registered_fine_shape_zero_iff (N : ℕ) (signal value K α : ℝ)
    (vn : 0 ≤ value) (kp : 0 < K) (ap : 0 < α) :
    (registeredReturnTariff N signal value (K/α)).toNNReal = 0 ↔ signal ≤ 0 := by
  let B := value+K/α+value*(K/α)*2
  have bp : 0 < B := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos vn (div_pos kp ap)) (by positivity)
  have powp : 0 < (2:ℝ)^(N+1) := by positivity
  constructor
  · intro zero
    by_contra! pos
    have half := mul_pos (mul_pos powp pos) bp
    have cost : 0 < registeredReturnTariff N signal value (K/α) := add_pos half half
    have bad := cost.trans_le (Real.le_coe_toNNReal _)
    rw [zero,NNReal.coe_zero] at bad
    exact (lt_irrefl _) bad
  intro nonpos
  have half := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos powp.le nonpos) bp.le
  exact Real.toNNReal_of_nonpos (add_nonpos half half)

#print axioms registered_fine_shape_zero_iff

variable {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
  {h : ℕ} {owner : M → L} {radius : ℝ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
  {Host : L → Type*} {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)}

/-- A point of the closed support need not have nonzero amplitude.
Choose an actual nonzero value in the same room, and evaluate the real
gauge at offset zero there. The existing jet pays for that value. -/
theorem registered_fine_signal_positive
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) site (owner p) tensor met
      (law (owner p)) (bodies (owner p)) radius p)
    (part : ReachedGaussianPartition rooms)
    (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
    (θ : (rooms i.val).packet.commonBody)
    (held : (tsupport (part.amplitude rooms i)).Nonempty)
    (w : Pos) (bumps : part.PhysicalBumps rooms w)
    (cut : (rooms i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (rp : 0 < rate)
    (early : (rooms i.val).packet.PolynomialGaussianBounds radius rate value)
    (N : ℕ) :
    0 < registeredNodeSignalPrice site rate value rp N := by
  obtain ⟨anchor,hit⟩ := held
  obtain ⟨y,hy⟩ : ∃ y : M, part.amplitude rooms i y ≠ 0 := by
    by_contra none
    have off : part.amplitude rooms i =ᶠ[𝓝 anchor] (0 : M → ℝ) := by
      apply Filter.Eventually.of_forall
      intro y
      change part.amplitude rooms i y = 0
      by_contra hy
      exact none ⟨y,hy⟩
    exact (notMem_tsupport_iff_eventuallyEq.mpr off) hit
  have support : y ∈ tsupport (part.amplitude rooms i) := subset_tsupport _ hy
  rw [((part.amplitude_data rooms).1 i).2.2.1] at support
  have inside := part.subordinate i support
  let e := site.chart (owner i.val)
  let c := e y
  have hc : c ∈ (part.equation rooms i).domain := ((part.buffer i.val).2
    (closedBall_subset_closedBall (half_le_self (part.buffer i.val).1.le)
      (ball_subset_closedBall inside.2))).1
  have mark : materialChartPart e (part.amplitude rooms i) c ≠ 0 := by
    change materialChartPart e (part.amplitude rooms i) (e y) ≠ 0
    rw [materialChartPart_on_source e (part.amplitude rooms i) inside.1]
    exact hy
  let d : Pos := ⟨min 1 (w:ℝ),lt_min one_pos w.property⟩
  have paid := part.registered_gauge_signal rooms 0 N i a cut rate value rp early d w
    (min_le_left _ _) (min_le_right _ _) bumps site.smallScale 0 ⟨le_rfl,zero_le_one⟩ c hc θ {0} false
  have row := paid.budget.2.2 0 (Nat.zero_le _) 0 (mem_singleton _)
  have unit : (rooms i.val).ground.cut 0 = 1 := (rooms i.val).ground.unitCut _ (by simp)
  have cap : ‖materialChartPart e (part.amplitude rooms i) c‖ ≤
      registeredNodeSignalPrice site rate value rp N := by
    simpa [pow_zero,norm_iteratedFDeriv_zero,registeredGaugeSignal,unit,
      e,registeredNodeSignalPrice] using row
  exact (norm_pos_iff.mpr mark).trans_le cap

#print axioms registered_fine_signal_positive

/-- An occupied unsigned slot supplies both a room contact and a genuine
angular sample. This tests the old tariff with the original geometry,
even when the spatial lattice point itself lies on a zero of the mask. -/
theorem registered_fine_shape_of_used
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner p)) site (owner p)
      tensor met (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius p)
    (part : ReachedGaussianPartition rooms)
    (w : Pos) (bumps : part.PhysicalBumps rooms w)
    (cut : ∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (rp : 0 < rate)
    (early : ∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate value)
    (K α : ℝ) (vn : 0 ≤ value) (kp : 0 < K) (ap : 0 < α) (N : ℕ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geo : Fin U.weight.count → L × X × StrongDual ℝ X}
    {groups : Fin U.weight.count → ↥part.labels}
    (layout : part.ChargedBufferedLayout rooms cover src geo groups)
    (named : ∀ t, U.label t = Finsupp.single (Sum.inl t.val) 1)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin c) (idx c))
    (step : Pos) {degree slots : ℕ}
    (number : (Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots) ≃
      Fin U.weight.count)
    (read : ∀ a, groups (number a) = a.1)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    (packets : ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    (p : registeredFineSlotsUsed G) :
    let signal := (2:ℝ)^(N+1) * materialNativeAmplitudePrice atlas geometry (N+1) *
      ((groundParameterMenu n rate value rp).positionPrice (N+1):ℝ)
    0 < (registeredReturnTariff N signal value (K/α)).toNNReal := by
  intro signal
  obtain ⟨anchor,_,_,_,both,_⟩ := registered_fine_group_anchor
    (site:=site) (phase:=phase) (wave:=wave) (owner:=owner) (tensor:=tensor) (met:=met)
    (Host:=Host) (law:=fun o => nativeRadialLaws (H:=Host o)
      (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=fun o => nativeRadialBodies (H:=Host o) (fun _ k => nativeSamplingUnitBall k))
    (radius:=radius) (h:=h)
    rooms part G cover layout named origins mesh idx body mask step slots number read
    p.val.1 p.val.2 p.property
  let node := number.symm p.val.2
  let i := node.1
  let loc := node.2.1
  let P := (rooms i.val).packet
  let θ := radialMomentCommonRead P.sheet P.arity (arity i) (selected i)
    ((packets ⟨i,loc⟩).rule.node node.2.2)
  have live : (tsupport (part.amplitude rooms i)).Nonempty := ⟨anchor,(both 0).2⟩
  have positive := registered_fine_signal_positive
    (site:=site) (owner:=owner) (tensor:=tensor) (met:=met)
    (Host:=Host) (law:=fun o => nativeRadialLaws (H:=Host o)
      (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=fun o => nativeRadialBodies (H:=Host o) (fun _ k => nativeSamplingUnitBall k))
    (radius:=radius) (h:=h)
    rooms part i loc.1 θ live w bumps (cut i) rate value rp (early i) (N+1)
  have pos : 0 < signal := by
    subst atlas
    obtain ⟨window,closed,inside⟩ := geometry
    change site.window = window at windows
    subst window
    exact positive
  exact lt_of_le_of_ne (zero_le _) (fun z => pos.not_ge
    ((registered_fine_shape_zero_iff N signal value K α vn kp ap).mp z.symm))

#print axioms registered_fine_shape_of_used

/-- If the original shape is zero, the angular table has no nonzero
position. This also covers empty spectra without choosing an element. -/
theorem registered_fine_zero_shape {d : ℕ} {Used : Type*} {shape : ℝ≥0}
    (F H : Fin d → M → Y)
    (hit : ∀ i, ∀ x ∈ tsupport (F i) ∪ tsupport (H i), Nonempty Used)
    (sample : Used → 0 < shape) (zero : shape = 0) :
    ∀ i, F i = 0 ∧ H i = 0 := by
  intro i
  have none (x : M) (hx : x ∈ tsupport (F i) ∪ tsupport (H i)) : False := by
    obtain ⟨p⟩ := hit i x hx
    exact (sample p).ne' zero
  constructor
  · funext x
    change F i x = 0
    by_contra hx
    exact none x (Or.inl (subset_tsupport _ hx))
  funext x
  change H i x = 0
  by_contra hx
  exact none x (Or.inr (subset_tsupport _ hx))

#print axioms registered_fine_zero_shape

/-- Close the compatibility premise of the two-band window directly
from the scheduled coefficient and the original count. The mass case
uses the slotwise conclusion of the physical gain estimate. -/
theorem registered_fine_sharp_ready_used
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (stage grade tags slots dim : ℕ) (power : Pos) (base : NativeGridSeedCosts)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0)
    {d : ℕ} {Used : Type*} (F H : Fin d → M → Y)
    (hit : ∀ i, ∀ x ∈ tsupport (F i) ∪ tsupport (H i), Nonempty Used)
    (sample : Used → 0 < shape)
    (massZero : mass*intensity = 0 → ∀ i, F i = 0 ∧ H i = 0) :
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots base dim power pre mass intensity shape frequency)
    let depth := nativeGridFeedbackDepth n stage
    ∀ (x : M) {A t : ℝ},
      let active := registeredFineReplaceActive Finset.univ F H x
      (active.card:ℝ) ≤ A*(cost.primaryCount.coefficient:ℝ)*t →
      ∀ (j : Fin 3) (v w : Pos) (bill : ℝ),
      let k := quarticFeedbackSourceOrder grade depth j
      (cost.primary.coefficient:ℝ) = 0 →
      (active.card:ℝ)*registeredFineObserverFee site k v w bill = 0 := by
  intro cost depth x A t active counted j v w bill k zero
  let N := quarticFeedbackOrder grade depth
  let chart := returnedVelocityAtlasBudget atlas geometry.window geometry.closed geometry.inside grade depth
  have fits : returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart := by
    subst atlas
    obtain ⟨window,closed,inside⟩ := geometry
    change site.window = window at windows
    subst window
    exact returnedVelocityAtlasBudget_covers site grade depth j
  have formula := (registered_fine_sharp_schedule geometry stage grade tags slots dim power
    base pre mass intensity shape frequency).2.2.1
  have ready := registered_fine_sharp_ready site cost.primary cost.primaryCount.coefficient
    chart mass intensity shape frequency N k v w bill active.card formula counted fits
  refine Or.resolve_left (ready ?_) (fun pos => pos.ne' zero)
  intro bad
  have fields : ∀ i, F i = 0 ∧ H i = 0 := by
    rcases mul_eq_zero.mp bad with off | off
    · exact massZero off
    exact registered_fine_zero_shape F H hit sample off
  exact (registered_fine_zero_active F H fields Finset.univ x).2.2 _

#print axioms registered_fine_sharp_ready_used

end RegisteredFineZeroShape

section RegisteredFineReadyWindow
open Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical MeasureTheory NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Keep the threshold chosen before the physical lattice. The payment of
the all-slot replacement is also the payment of the revised lattice itself,
for each of the three sources in both observation bands. A live support
supplies the witness for a positive shape, and the actual magnitude
bounds handle vanishing mass or intensity. -/
theorem registered_fine_ready_window
    {L : Type*} [Fintype L] [DecidableEq L]
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (grade tags slots dim : ℕ) (power : Pos) (base : NativeGridSeedCosts)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) (fixed : ℝ) :
    let cap := (registered_fine_sharp_actual geometry par grade tags slots dim power
      base pre mass intensity shape frequency fixed).choose
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots base dim power pre mass intensity shape frequency)
    let depth := nativeGridFeedbackDepth n stage
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
      (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ),
    site.atlas = atlas → site.window = geometry.window → site.amplitude ≤ (cap:ℝ) →
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let actual := site.withMaterialPhases phase wave
    ∀ {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
      {law : ∀ i, Measure (angle i)} {points : I → ℕ}
      (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
      (old revised : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M),
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms revised (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let F : Fin W.weight.count → M → Y := R.weight.realField
    let H : Fin W.weight.count → M → Y := R.weight.imagField
    ∀ cover : MixedPrimaryCover actual W, cover.countRate = cost.primaryCount.coefficient →
    ∀ (source : Fin W.weight.count → L) {J : ℕ} {bill : ℝ},
    let full := J+registeredFineMoments par
    RegisteredFineReplacementRows site phase wave W source F H R.weight.realSmooth full v bill →
    bill ≤ fixed*h^(-par.η) →
    (∀ j : Fin 3, quarticFeedbackSourceOrder grade depth j+1 ≤ full) →
    (∀ x : M,
      let active := registeredFineReplaceActive Finset.univ F H x
      (active.card:ℝ) ≤ (slots:ℝ)*registeredClosedMultiplicity n (Fintype.card L)*8*
        (cover.countRate:ℝ)*h^(-(C₀*(par.β+par.η)))) →
    ∀ {Cut : Type*} [Fintype Cut] (G : RegisteredGridSpectrum actual W W W 0 Cut),
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    (∀ i, ∀ x ∈ tsupport (F i) ∪ tsupport (H i), Nonempty Used) →
    (Used → 0 < shape) →
    (∀ i, ∃ (a : ℝ) (f g : M → Y),
      0 ≤ a ∧ a ≤ ((mass*intensity:ℝ≥0):ℝ) ∧ F i = a • f ∧ H i = a • g) →
    ∀ j : Fin 3,
    let k := quarticFeedbackSourceOrder grade depth j
    ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
    let w : Pos := ⟨Real.sqrt (h^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ o : L, ∀ z ∈ site.obs o,
      let active := registeredFineReplaceActive Finset.univ F H ((site.chart o).symm z)
      let charge := (active.card:ℝ)*registeredFineObserverFee site k v w bill
      cost.primary.Pays h site.δ (par.β+par.η) 0 charge ∧
        actual.observedVelocityWindow R o k w cost.primary (par.β+par.η) 0 z := by
  intro cap cost depth C₀ site phase wave same windows entered h v actual I finite angle msAngle
    law points atoms old revised W R F H cover count source J bill full rows bound orders counted
    Cut finiteCut G Used hit sample scaled j k y band w o z hz active charge
  let x := (site.chart o).symm z
  let A := (slots:ℝ)*registeredClosedMultiplicity n (Fintype.card L)*8
  let t := h^(-(C₀*(par.β+par.η)))
  have measured : (active.card:ℝ) ≤ A*(cost.primaryCount.coefficient:ℝ)*t := by
    rw [← count]
    exact counted x
  have massZero (zero : mass*intensity = 0) (i : Fin W.weight.count) :
      F i = 0 ∧ H i = 0 := by
    obtain ⟨a,f,g,nn,upper,re,im⟩ := scaled i
    rw [zero,NNReal.coe_zero] at upper
    refine ⟨re.trans ?_,im.trans ?_⟩ <;> rw [le_antisymm upper nn,zero_smul]
  have ready : 0 < (cost.primary.coefficient:ℝ) ∨ charge = 0 := by
    have nn : 0 ≤ (cost.primary.coefficient:ℝ) := cost.primary.coefficient.property
    rcases nn.eq_or_lt with zero | pos
    · exact Or.inr (registered_fine_sharp_ready_used (site:=site) (Used:=Used)
        geometry same windows stage grade tags slots dim power base pre
        mass intensity shape frequency F H hit sample massZero x (A:=A) (t:=t)
        measured j v w bill zero.symm)
    · exact Or.inl pos
  have paid : cost.primary.Pays h site.δ (par.β+par.η) 0 charge :=
    ((registered_fine_sharp_actual geometry par grade tags slots dim power base pre
      mass intensity shape frequency fixed).choose_spec site phase wave same windows entered
        W rfl cover count source F H R.weight.realSmooth rows bound
        j (orders j) y band o z hz (counted ((site.chart o).symm z)) ready).1
  have yn : 0 ≤ y := by
    rcases band with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have small : (w:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small yn)).trans_eq Real.sqrt_one
  have table := registered_fine_realized_table (I:=I) (angle:=angle) (law:=law) (points:=points)
    atoms old revised site phase wave full v bill source rows k (orders j) w small o z hz
  exact ⟨paid,table.2.2 cost.primary (par.β+par.η) 0 paid⟩

#print axioms registered_fine_ready_window

end RegisteredFineReadyWindow

section RegisteredFineWeightedEntry
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- A common threshold precedes the amplitude and the realized table.
One multiplicity is internal to a field and the other counts active
angular slots on the observation chart. -/
theorem registered_fine_weighted_entry (n : ℕ) (L : Type*) [Fintype L]
    {C₀ β η : ℝ} (cp : 0 < C₀) (ep : 0 < β+η)
    (rate : ℝ≥0) (slots : ℕ) (M₀ : ℝ≥0) :
    let B := registeredClosedMultiplicity n (Fintype.card L)
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      (M₀:ℝ)*B*((slots:ℝ)*B*8*(rate:ℝ)*h^(-(C₀*(β+η)))) ≤ h^(-(4*C₀*(β+η))) := by
  intro B
  let K := (M₀:ℝ)*B*((slots:ℝ)*B*8*(rate:ℝ))
  let gap := 3*C₀*(β+η)
  have nb : 0 ≤ B := by unfold B registeredClosedMultiplicity; positivity
  have nn : 0 ≤ K := mul_nonneg (mul_nonneg M₀.property nb)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nb) (by norm_num)) rate.property)
  have gp : 0 < gap := mul_pos (mul_pos (by norm_num) cp) ep
  have cut := fixedSourceThreshold_spec nn gp one_pos
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro h hp below
  have small : K*h^gap ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      cut.2.2 h 1 hp below one_pos le_rfl 1 le_rfl K nn le_rfl
  calc
    _ = K*h^(-(C₀*(β+η))) := by
      dsimp only [K]
      rw [mul_assoc ((M₀:ℝ)*B)]
    _ = (K*h^gap)*h^(-(4*C₀*(β+η))) := by
      rw [mul_assoc K (h^gap),← Real.rpow_add hp,
        show gap + -(4*C₀*(β+η)) = -(C₀*(β+η)) by unfold gap; ring]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) small

#print axioms registered_fine_weighted_entry

/-- The last projection of the primary gain estimate supplies both
the absolute bound for the velocity table and the per-slot joint budget. -/
theorem registered_fine_weighted_gain {I : Type*} (a : I → ℝ)
    {M₀ : ℝ≥0} {B count count' spatial : ℝ}
    (nb : 0 ≤ B) (nc : 0 ≤ count')
    (ticket : (M₀:ℝ)*B*count' ≤ count)
    (paid : ∀ i, 0 ≤ a i ∧ a i ≤ spatial*(M₀:ℝ) ∧ a i ≤ (M₀:ℝ)) :
    (∀ i, |a i| ≤ (M₀:ℝ)) ∧ ∀ i, |a i|*B*count' ≤ count := by
  have fit (i : I) : |a i| ≤ (M₀:ℝ) := by
    rw [abs_of_nonneg (paid i).1]
    exact (paid i).2.2
  exact ⟨fit,fun i => (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (fit i) nb) nc).trans ticket⟩

#print axioms registered_fine_weighted_gain

/-- Apply the gain estimate and the active count to the actual two
weighted sums, with the same coefficient bound available for the clock. -/
theorem registered_fine_weighted_joint
    {L : Type*} [Fintype L] {d : ℕ}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (F H : Fin d → M → Y)
    (sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i)) (sh : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (H i))
    (J : ℕ) (err : Pos) (a : Fin d → ℝ)
    {C₀ β η : ℝ} (rate : ℝ≥0) (slots : ℕ) (M₀ : ℝ≥0)
    {spatial : ℝ} (paid : ∀ i, 0 ≤ a i ∧ a i ≤ spatial*(M₀:ℝ) ∧ a i ≤ (M₀:ℝ)) :
    let B := registeredClosedMultiplicity n (Fintype.card L)
    let count := site.amplitude^(-(4*C₀*(β+η)))
    let count' := (slots:ℝ)*B*8*(rate:ℝ)*site.amplitude^(-(C₀*(β+η)))
    (M₀:ℝ)*B*count' ≤ count →
    (∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤ count') →
    (∀ i, RegisteredFineWeightedSlot site (F i) (H i) J err count (a i)) →
    (∀ i, |a i| ≤ (M₀:ℝ)) ∧
    ∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ i, F i) (∑ i, H i) (m+2) err := by
  intro B count count' ticket active rows
  have nb : 0 ≤ B := by unfold B registeredClosedMultiplicity; positivity
  have nc : 0 ≤ count' := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nb) (by norm_num)) rate.property)
    (Real.rpow_nonneg site.positive.le _)
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  obtain ⟨fit,budget⟩ := registered_fine_weighted_gain (M₀:=M₀) (spatial:=spatial) a nb nc ticket paid
  exact ⟨fit,registered_fine_all_weighted site F H sf sh J err a count count' cp active budget rows⟩

#print axioms registered_fine_weighted_joint

end RegisteredFineWeightedEntry

section RegisteredFineEntryQuote
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

/-- The actual table first pays the angular magnitude and then the
multiplicity of cells making up each angular field. -/
def registeredFineQuoteFixed (n charts : ℕ) (reply : RegisteredPhysicalQuote)
    (position : ℝ) : ℝ :=
  ((reply.mass*reply.intensity:ℝ≥0):ℝ)*(registeredClosedMultiplicity n charts*|position|)

theorem registered_fine_quote_bill (n charts : ℕ) (reply : RegisteredPhysicalQuote)
    (position h η : ℝ) :
    ((reply.mass*reply.intensity:ℝ≥0):ℝ)*
        (registeredClosedMultiplicity n charts*(|position|*h^(-η))) =
      registeredFineQuoteFixed n charts reply position*h^(-η) := by
  simp only [registeredFineQuoteFixed,mul_assoc]

#print axioms registeredFineQuoteFixed
#print axioms registered_fine_quote_bill

variable {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
  {stage : ℕ}

/-- Both charges use the original physical quote. The coarse tag count
is passed before multiplication by the number of angular slots. -/
def RegisteredFineQuotePaid (geometry : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (grade tags slots dim : ℕ)
    (power : Pos) (base : NativeGridSeedCosts) (reply : RegisteredPhysicalQuote)
    (position h : ℝ) : Prop :=
  let fixed := registeredFineQuoteFixed n (Fintype.card L) reply position
  let cap := (registered_fine_sharp_actual geometry par grade tags slots dim power base
    reply.pre reply.mass reply.intensity reply.shape reply.frequency fixed).choose
  let B := registeredClosedMultiplicity n (Fintype.card L)
  let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power)) : ℝ)
  let rate := (samplingGridCountRate n (tags*slots) 2 (fun _ : Unit => dim)
    (fun _ => power)).coefficient
  h ≤ (cap:ℝ) ∧
    ((reply.mass*reply.intensity:ℝ≥0):ℝ)*B*
      ((slots:ℝ)*B*8*(rate:ℝ)*h^(-(C₀*(par.β+par.η)))) ≤ h^(-(4*C₀*(par.β+par.η)))

#print axioms RegisteredFineQuotePaid

/-- Restrict a previously elected grid limit using only the early quote
and its position price. No site, angular rule or amplitude is used in the
choice of the new limit. -/
theorem registered_fine_entry_quote (geometry : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (hn : 0 < n) (grade tags slots dim : ℕ)
    (power : Pos) (base : NativeGridSeedCosts) (reply : RegisteredPhysicalQuote)
    (position : ℝ) (old : Pos) :
    ∃ cap : Pos, (cap:ℝ) ≤ (old:ℝ) ∧ ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      RegisteredFineQuotePaid geometry par grade tags slots dim power base reply position h := by
  let fixed := registeredFineQuoteFixed n (Fintype.card L) reply position
  let clock := (registered_fine_sharp_actual geometry par grade tags slots dim power base
    reply.pre reply.mass reply.intensity reply.shape reply.frequency fixed).choose
  let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power)) : ℝ)
  let rate := (samplingGridCountRate n (tags*slots) 2 (fun _ : Unit => dim)
    (fun _ => power)).coefficient
  have cp : 0 < C₀ := by
    dsimp only [C₀]
    rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    exact add_pos_of_pos_of_nonneg (mul_pos np (by norm_num))
      (finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power)).property
  obtain ⟨joint,applyJoint⟩ := registered_fine_weighted_entry n L
    (C₀:=C₀) (β:=par.β) (η:=par.η) cp (add_pos par.beta_pos par.eta_pos)
    rate slots (reply.mass*reply.intensity)
  refine ⟨⟨min (old:ℝ) (min (clock:ℝ) (joint:ℝ)),
    lt_min old.property (lt_min clock.property joint.property)⟩,min_le_left _ _,?_⟩
  intro h hp entered
  have both : h ≤ min (clock:ℝ) (joint:ℝ) := entered.trans (min_le_right _ _)
  exact ⟨both.trans (min_le_left _ _),applyJoint h hp (both.trans (min_le_right _ _))⟩

#print axioms registered_fine_entry_quote

end RegisteredFineEntryQuote

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
