import CriticalEmbedding.Feedback.ActualMirror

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
@[reducible] private local instance (priority := 2500) registeredActualTiltLabelsRiemannianENorm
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

section RegisteredMirrorSecond
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
set_option maxHeartbeats 38000000
set_option backward.isDefEq.respectTransparency false

/-- In the actual field the two half-energy copies have a cross tensor
equal to minus the entire old physical metric. -/
theorem registered_mirror_physical_cross (U : Weight) (zero : U.weight.mean = 0) :
    let c := Real.sqrt (1/2:ℝ)
    let A := c • (registeredMirrorPair U 0).weight.field
    let B := c • (registeredMirrorPair U 1).weight.field
    (registeredMirrorWeight U).weight.field = A+B ∧
      metricCrossTerm (I:=IM) A B = -inducedMetric (I:=IM) U.weight.field := by
  intro c A B
  let P := U.weight.field
  have smooth : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ P :=
    (QuarticPacketFamily.ofWeights (fun _ => U.weight)).field_smooth 0
  have pos : A = c • P := rfl
  have neg : B = (-c) • P := by
    have flip : (registeredMirrorPair U 1).weight.field = -P := by
      rw [show registeredMirrorPair U 1 = U.rescaledModes (fun _ => -1) by
        simp [registeredMirrorPair]]
      change (0 : M → PacketTarget) + (∑ i, (-1:ℝ) • U.weight.realField i) =
        -(U.weight.mean + ∑ i, U.weight.realField i)
      simp [zero,Finset.sum_neg_distrib]
    change c • (registeredMirrorPair U 1).weight.field = _
    rw [flip,smul_neg,neg_smul]
  rw [pos,neg]
  constructor
  · rw [registered_mirror_field U zero,neg_smul,add_neg_cancel]
  funext x
  ext a b
  have vel (r : ℝ) : actualVelocity (I:=IM) (r • P) x =
      r • actualVelocity (I:=IM) P x :=
    const_smul_mfderiv (smooth.mdifferentiable (by simp) x) r
  change inner ℝ (actualVelocity (I:=IM) (c • P) x a) (actualVelocity (I:=IM) ((-c) • P) x b) +
      inner ℝ (actualVelocity (I:=IM) ((-c) • P) x a) (actualVelocity (I:=IM) (c • P) x b) =
    -inner ℝ (actualVelocity (I:=IM) P x a) (actualVelocity (I:=IM) P x b)
  rw [vel c,vel (-c)]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  have sq : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  calc
    _ = -(2*c^2) * inner ℝ (actualVelocity (I:=IM) P x a)
        (actualVelocity (I:=IM) P x b) := by ring
    _ = _ := by rw [sq]; ring

#print axioms registered_mirror_physical_cross

theorem registered_flat_induced (W : Weight) (flat : W.weight.field = 0) :
    inducedMetric (I:=IM) W.weight.field = 0 := by
  rw [flat]
  funext x
  ext a b
  have off (v : TangentSpace IM x) : actualVelocity (I:=IM) (0 : M → PacketTarget) x v = 0 := by
    change (mfderiv IM 𝓘(ℝ,PacketTarget) (fun _ : M => (0 : PacketTarget)) x) v = 0
    simp
  change inner ℝ (actualVelocity (I:=IM) (0 : M → PacketTarget) x a)
    (actualVelocity (I:=IM) (0 : M → PacketTarget) x b) = 0
  rw [off,inner_zero_left]

#print axioms registered_flat_induced

theorem registered_flat_second_source (T : Site) (W V Z : Weight) (flat : W.weight.field = 0) :
    mixedLowerForcing T.demand W.weight V.weight Z.weight (0:Fin 2).castSucc = T.demand.val := by
  change T.demand.val - inducedMetric (I:=IM) W.weight.field = _
  rw [registered_flat_induced W flat,sub_zero]

#print axioms registered_flat_second_source

/-- The zero coefficient is minus the observed diagonal. At the installed
angle the complete signed table realizes zero, so its nonzero part has
exactly the size of the missing diagonal, with the opposite sign. -/
theorem registered_flat_second_read (T : Site) (W V Z : Weight) (flat : W.weight.field = 0)
    (b : L) (z u v : X) :
    let i := (0:Fin 2).castSucc
    let Q := mixedChartSelection T.demand W V Z T.phase T.wavelength i
    let mean := (mixedChartLift T W V Z i).formalMean b (T.chart b) u v z
    let g := W.observedGram W (T.phase b) (T.wavelength b) (T.chart b) z u v
    let f := T.forcing W V Z i b u v z
    let θ := materialIntegerAngle (T.phase b) (T.wavelength b) z
    Q.observed b (T.chart b) z u v = quarticPacketComponent (T.chart b) u v T.demand.val z ∧
      Q.observed b (T.chart b) z u v - mean = g ∧
      f.1 0 = -g ∧ trigRealize θ f = 0 := by
  intro i Q mean g f θ
  have actual : Q.observed b (T.chart b) z u v =
      quarticPacketComponent (T.chart b) u v T.demand.val z := by
    rw [← Q.observed_eq]
    change quarticPacketComponent (T.chart b) u v
      (mixedLowerForcing T.demand W.weight V.weight Z.weight (0:Fin 2).castSucc) z = _
    rw [registered_flat_second_source T W V Z flat]
  have gap : Q.observed b (T.chart b) z u v - mean = g := by
    rw [actual]
    change quarticPacketComponent (T.chart b) u v T.demand.val z -
      (quarticPacketComponent (T.chart b) u v T.demand.val z - g) = g
    ring
  have dc : f.1 0 = -g := by
    let k := W.carriers (T.phase b) (T.wavelength b)
    let G := physicalGramCoefficients k k (T.chart b) z u v
    change (-G).1 0 = -(G.1 0)
    rw [Prod.fst_neg,Finsupp.neg_apply]
  have osc : Q.observed b (T.chart b) z u v - mean = trigRealize θ f - f.1 0 :=
    mixedChartLift_oscillatory T W V Z i b z u v
  refine ⟨actual,gap,dc,?_⟩
  rw [gap,dc] at osc
  linarith only [osc]

#print axioms registered_flat_second_read

section PaidMirrorGrid

variable [DecidableEq L] {q : ℕ} {J F Cut : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype Cut]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {dual : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site}
    {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {stage grade : ℕ} {rates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U : Weight}

/-- Every actual partition reconstructs the old diagonal out of its
selected nonzero words, even after changing all the material phases.
The old Gram may be evaluated at arbitrary earlier chart phases. -/
theorem registered_mirror_grid_balance
    (ready : RegisteredMirrorFirst (q:=q) j dual basis site phase wave stage grade rates cost U)
    (V Z : Weight)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave)
      (registeredMirrorWeight U) V Z (0:Fin 2).castSucc Cut)
    (ψ : Letter → X → ℝ) (ω : Letter → ℝ)
    (b : L) (z u v : X) (hz : z ∈ (site.chart b).target) :
    let T := site.withMaterialPhases phase wave
    let W := registeredMirrorWeight U
    let mean := (mixedChartLift T W V Z (0:Fin 2).castSucc).formalMean b (T.chart b) u v z
    let g := U.observedGram U ψ ω (site.chart b) z u v
    (∑ a, G.entry a b z u v) = g ∧
      mean + (∑ a, G.entry a b z u v) = quarticPacketComponent (site.chart b) u v site.demand.val z ∧
      |g| ≤ ∑ a, |G.entry a b z u v| := by
  intro T W mean g
  let i := (0:Fin 2).castSucc
  let f := T.forcing W V Z i b u v z
  let θ := materialIntegerAngle (T.phase b) (T.wavelength b) z
  let Q := mixedChartSelection T.demand W V Z T.phase T.wavelength i
  let obs := Q.observed b (T.chart b) z u v
  have same : W.observedGram W (T.phase b) (T.wavelength b) (T.chart b) z u v = g :=
    ready.2.2.2.1 (T.phase b) ψ (T.wavelength b) ω (T.chart b) z u v
  have read : obs = quarticPacketComponent (site.chart b) u v site.demand.val z ∧
      obs - mean = g ∧ f.1 0 = -g ∧ trigRealize θ f = 0 := by
    rw [← same]
    exact registered_flat_second_read T W V Z ready.1 b z u v
  have grid : trigRealize θ f = f.1 0 + ∑ a, G.entry a b z u v :=
    mixedGrid_physical_fourier_sum site phase wave W V Z i G.origin G.palette G.body G.partition
      G.support G.carries b z u v hz
  rw [read.2.2.2,read.2.2.1] at grid
  have eq : (∑ a, G.entry a b z u v) = g := by linarith only [grid]
  refine ⟨eq,?_,?_⟩
  · rw [eq,← read.2.1,← read.1]
    ring
  · rw [← eq]
    exact Finset.abs_sum_le_sum_abs _ _

#print axioms registered_mirror_grid_balance

/-- Consequently any actual inverse data reading those words must
deliver all of the previous observed Gram in the second principal. -/
theorem registered_mirror_principal_balance
    (ready : RegisteredMirrorFirst (q:=q) j dual basis site phase wave stage grade rates cost U)
    (V Z : Weight)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave)
      (registeredMirrorWeight U) V Z (0:Fin 2).castSucc Cut)
    (data : QuarticComponentData n L G.count) (reads : ∀ a, G.reads data a)
    (ψ : Letter → X → ℝ) (ω : Letter → ℝ)
    (b : L) (z u v : X) (hz : z ∈ (site.chart b).target) :
    (∑ a, (data.carrier b a z * data.principal b a u v z).re) =
      U.observedGram U ψ ω (site.chart b) z u v := by
  let T := site.withMaterialPhases phase wave
  let W := registeredMirrorWeight U
  let i := (0:Fin 2).castSucc
  let Q := mixedChartSelection T.demand W V Z T.phase T.wavelength i
  let obs := Q.observed b (T.chart b) z u v
  let mean := (mixedChartLift T W V Z i).formalMean b (T.chart b) u v z
  have eq : obs - (∑ a, (data.carrier b a z * data.principal b a u v z).re) = mean :=
    RegisteredGridSpectrum.principal_sum site phase wave G data reads b z u v hz
  have gap : obs - mean = W.observedGram W (T.phase b) (T.wavelength b) (T.chart b) z u v :=
    (registered_flat_second_read T W V Z ready.1 b z u v).2.1
  calc
    _ = obs - mean := by rw [← eq]; ring
    _ = _ := gap.trans (ready.2.2.2.1 (T.phase b) ψ (T.wavelength b) ω (T.chart b) z u v)

#print axioms registered_mirror_principal_balance

end PaidMirrorGrid

/-- Necessary estimate on the actual second output, to its entire
purchased order. No estimate for a later weight enters the proof. -/
theorem registered_flat_second_paid {T : Site} {W V Z : Weight} {m : ℕ} {price : ℝ × ℝ}
    (flat : W.weight.field = 0)
    (paid : PaidQuarticStage T m W V Z (0:Fin 2).castSucc price)
    (b : L) (z : X) (hz : z ∈ T.obs b) (k : ℕ) (hk : k ≤ m) (u v : X) :
    T.amplitude * (T.δ^k * ‖iteratedFDerivWithin ℝ k (quarticPacketComponent (T.chart b) u v
      (T.demand.val - linearStrain (I:=IM) T.σ T.reference paid.output.weight.field))
        (T.chart b).target z‖) ≤ price.2 * T.amplitude^(2+1/8:ℝ) * (‖u‖*‖v‖) := by
  obtain ⟨prices⟩ := paid.weightPrices (fun no => by omega) (fun no => by omega) b z hz
  obtain ⟨slot⟩ := prices.slot k hk u v
  let weights : Fin 4 → QuarticWeight n M := ![W.weight,paid.output.weight,V.weight,Z.weight]
  have nz : T.σ ≠ 0 := mul_ne_zero T.scale.property.ne' T.slope_ne
  have hit : z ∈ (T.chart b).target :=
    nativeOuterCutoff_support_in_chart (T.atlas.supportCutoff b) (T.center b) T.scale hz
  have packet := QuarticWeightSlot.install weights T.demand T.reference T.σ T.δ (T.chart b)
    1 u v z k (prices.errorPrice k) slot
  have bound := packet.bound T.smooth nz (Real.rpow_nonneg T.positive.le _) hit
  change T.δ^k * ‖iteratedFDerivWithin ℝ k (quarticPacketComponent (T.chart b) u v
      (T.demand.val - (linearStrain (I:=IM) T.σ T.reference paid.output.weight.field +
        inducedMetric (I:=IM) W.weight.field))) (T.chart b).target z‖ ≤
      prices.errorPrice k * (‖u‖*‖v‖) at bound
  rw [registered_flat_induced W flat,add_zero] at bound
  have cap : |Real.sqrt T.amplitude|^2 * prices.errorPrice k ≤
      price.2 * T.amplitude^(2+1/8:ℝ) := prices.error k hk
  rw [sq_abs,Real.sq_sqrt T.positive.le] at cap
  refine (mul_le_mul_of_nonneg_left bound T.positive.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (mul_nonneg (norm_nonneg _) (norm_nonneg _))

#print axioms registered_flat_second_paid

/-- In particular the strain of the second field alone must supply the
original demand, up to the order-two error allocation. -/
theorem registered_flat_second_lower {T : Site} {W V Z : Weight} {m : ℕ} {price : ℝ × ℝ}
    (flat : W.weight.field = 0)
    (paid : PaidQuarticStage T m W V Z (0:Fin 2).castSucc price)
    (b : L) (z : X) (hz : z ∈ T.obs b) (u v : X) :
    T.amplitude * |quarticPacketComponent (T.chart b) u v T.demand.val z| ≤
      T.amplitude * |quarticPacketComponent (T.chart b) u v
        (linearStrain (I:=IM) T.σ T.reference paid.output.weight.field) z| +
      price.2 * T.amplitude^(2+1/8:ℝ) * (‖u‖*‖v‖) := by
  let d := quarticPacketComponent (T.chart b) u v T.demand.val z
  let a := quarticPacketComponent (T.chart b) u v
    (linearStrain (I:=IM) T.σ T.reference paid.output.weight.field) z
  have cap := registered_flat_second_paid flat paid b z hz 0 (Nat.zero_le _) u v
  rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at cap
  change T.amplitude * |d-a| ≤ _ at cap
  have bound : |d| ≤ |a| + |d-a| := by
    have h := abs_add_le a (d-a)
    rw [show a + (d-a) = d by ring] at h
    exact h
  have scaled := mul_le_mul_of_nonneg_left bound T.positive.le
  rw [mul_add] at scaled
  exact scaled.trans (add_le_add le_rfl cap)

#print axioms registered_flat_second_lower

end RegisteredMirrorSecond

section RegisteredMirrorRephase
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
set_option maxHeartbeats 38000000
set_option backward.isDefEq.respectTransparency false

/-- Replacing a carrier table leaves every remodulated velocity unchanged.
At order zero the demodulated velocity also has the same coordinate norm.
The multiplier relating the two slow readings is the ratio of carriers. -/
theorem registered_rephase_velocity (W : Weight) (A B : WeightCarrierTable W.weight)
    (e : OpenPartialHomeomorph M X) (s : Option (Fin W.weight.count))
    (z u : X) (l : Fin (criticalDim n)) :
    let a := weightPhaseSlot A.phase s z
    let b := weightPhaseSlot B.phase s z
    let f := weightFourierVelocity W.weight A.phase e s z u l
    let g := weightFourierVelocity W.weight B.phase e s z u l
    b*g = a*f ∧ g = (b⁻¹*a)*f ∧ ‖g‖ = ‖f‖ := by
  intro a b f g
  let R := weightChartVelocity e (weightRealSlot W.weight s) z u
  let I := weightChartVelocity e (weightImagSlot W.weight s) z u
  have equal : b*g = a*f :=
    (demodulatedVelocity_recovers (B.slot_ne_zero s z) R I l).trans
      (demodulatedVelocity_recovers (A.slot_ne_zero s z) R I l).symm
  have ratio : g = (b⁻¹*a)*f := by
    rw [mul_assoc,← equal,← mul_assoc,inv_mul_cancel₀ (show b ≠ 0 from B.slot_ne_zero s z),one_mul]
  refine ⟨equal,ratio,?_⟩
  rw [ratio,norm_mul,norm_mul,norm_inv,show ‖b‖ = 1 from B.slot_unit s z,
    show ‖a‖ = 1 from A.slot_unit s z,inv_one,one_mul,one_mul]

#print axioms registered_rephase_velocity

variable {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ}
local notation "MirrorWord" => MixedIntegerWord Letter L S F n q

/-- A difference word measures the difference of the two actual gradients
in common units. A phase offset alone does not enter this formula. -/
theorem registered_difference_xi (D : MirrorWord) (a b : Letter)
    (label : D.label = Finsupp.single a (1:ℤ) - Finsupp.single b (1:ℤ)) (w : ℝ) (y : X) :
    D.xi w y = (w / D.wavelength a) • fderiv ℝ (D.phase a) y -
      (w / D.wavelength b) • fderiv ℝ (D.phase b) y := by
  let read : (Letter →₀ ℤ) →+ StrongDual ℝ X :=
    { toFun := fun m => m.sum fun l k => ((k:ℝ)*(w / D.wavelength l)) • fderiv ℝ (D.phase l) y
      map_zero' := by simp
      map_add' := fun _ _ => Finsupp.sum_add_index'
        (fun _ => by simp) (fun _ _ _ => by simp [add_mul,add_smul]) }
  change read D.label = _
  rw [label,map_sub]
  simp [read]

#print axioms registered_difference_xi

/-- Exact homogeneity of the determinant in the measured normalized
frequency, on the very kernel chart of the physical word. -/
theorem registered_word_frequency_det (D : MirrorWord) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (w : ℝ) (y : X) (t : ℝ) (ξ : StrongDual ℝ X) (eq : D.xi w y = t • ξ) :
    D.kernelDet j dual basis w y = |t|^(Fintype.card J) *
      |Matrix.det (fun i l => coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)
        (dual l) (D.kernel.inclusion y (basis i)))| := by
  let mat := fun v : StrongDual ℝ X => (fun i l =>
    coordinatePencilOperator j v (ContinuousLinearMap.id ℝ S)
      (dual l) (D.kernel.inclusion y (basis i)) : Matrix J J ℝ)
  have scaled : mat (D.xi w y) = t • mat ξ := by
    rw [eq]
    ext i l
    change coordinatePencilOperator j (t • ξ) (ContinuousLinearMap.id ℝ S)
      (dual l) (D.kernel.inclusion y (basis i)) =
      t * coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)
        (dual l) (D.kernel.inclusion y (basis i))
    rw [coordinatePencilOperator_apply,coordinatePencilOperator_apply,
      mixedStressCovector_apply,mixedStressCovector_apply] <;> rfl
  change |(mat (D.xi w y)).det| = |t|^(Fintype.card J) * |(mat ξ).det|
  simp only [scaled,Matrix.det_smul,smul_eq_mul,abs_mul,abs_pow]

#print axioms registered_word_frequency_det

/-- No positive determinant receipt exists at even one sample where
the two normalized phase gradients coincide, in positive dimension. -/
theorem registered_difference_measured_ne [Nonempty J]
    {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    {P : MaterialWordPatch T j o F q}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {N : ℕ} (a b : Letter)
    (paid : P.Measured dual basis rates N (Finsupp.single a (1:ℤ) - Finsupp.single b (1:ℤ)))
    (y : X) (hy : y ∈ P.samples) :
    let w := T.amplitude^P.exponent
    (w / T.wavelength o a) • fderiv ℝ (T.phase o a) y ≠
      (w / T.wavelength o b) • fderiv ℝ (T.phase o b) y := by
  intro w same
  let label := Finsupp.single a (1:ℤ) - Finsupp.single b (1:ℤ)
  let D := P.cell label P.domain
  obtain ⟨_,_,_,_,pos,_,_,_,_,_,_,_,_,det,_⟩ := paid
  have gt : 0 < D.kernelDet j dual basis w y := pos.trans_le (det y hy)
  have zero : D.xi w y = (0:ℝ) • (0:StrongDual ℝ X) := by
    rw [registered_difference_xi D a b rfl,zero_smul]
    exact sub_eq_zero.mpr same
  rw [registered_word_frequency_det D j dual basis w y 0 0 zero,
    abs_zero,zero_pow (Fintype.card_pos.ne' : Fintype.card J ≠ 0),zero_mul] at gt
  exact lt_irrefl _ gt

#print axioms registered_difference_measured_ne

/-- Use the old minus new label for the ratio in the demodulated reading.
It is a real difference word of the material table. -/
theorem registered_word_ratio (D : MirrorWord) (old later : Letter →₀ ℤ)
    (label : D.label = old - later) (y : X) :
    D.carrier y = (materialIntegerPhase later D.phase D.wavelength y)⁻¹ *
      materialIntegerPhase old D.phase D.wavelength y := by
  change materialIntegerPhase D.label D.phase D.wavelength y = _
  rw [label,materialIntegerPhase_sub,
    Complex.inv_eq_conj (materialIntegerPhase_unit later D.phase D.wavelength y)]

/-- For the actual carrier, the derivative at the square-root radius
costs precisely the normalized frequency divided by that radius. -/
theorem registered_word_carrier_rate (D : MirrorWord) {w : ℝ} (hw : 0 < w)
    (fast : ∀ l ∈ D.label.support, w ≤ D.wavelength l) (y : X)
    (reg : ∀ l ∈ D.label.support, ContDiffAt ℝ ∞ (D.phase l) y) :
    DifferentiableAt ℝ D.carrier y ∧ ∀ u : X,
      Real.sqrt w * ‖fderiv ℝ D.carrier y u‖ = |D.xi w y u| / Real.sqrt w := by
  let angle := fun z => ∑ l ∈ D.label.support, (D.label l:ℝ)*D.phase l z/D.wavelength l
  have same : D.carrier = fun z => Complex.exp (Complex.I*(angle z:ℂ)) :=
    Correction.IntegerCarriers.integer_carrier_product_eq_exp D.label D.phase D.wavelength
  have ca : ContDiffAt ℝ ∞ angle y := by
    apply ContDiffAt.sum
    intro l hl
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (reg l hl)).mul contDiffAt_const
  have comp : DifferentiableAt ℝ (fun z => (angle z:ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y (ca.differentiableAt (by simp))
  refine ⟨by rw [same]; exact ((differentiableAt_const Complex.I).mul comp).cexp,?_⟩
  intro u
  have cov := (Correction.IntegerCarriers.normalized_carrier_fderiv_and_jet_bound
    D.label D.phase D.wavelength hw fast 0 y (fun l hl => (reg l hl).of_le (by simp))).1
  have read : (-Complex.I*(w:ℂ)*(D.carrier y)⁻¹)*fderiv ℝ D.carrier y u =
      ((D.xi w y u:ℝ):ℂ) := by
    rw [same]
    exact congrArg (fun L : X →L[ℝ] ℂ => L u) cov
  have unit : ‖D.carrier y‖ = 1 := materialIntegerPhase_unit D.label D.phase D.wavelength y
  have size := congrArg norm read
  simp only [norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
    norm_inv,unit,inv_one,mul_one,one_mul] at size
  apply (eq_div_iff (Real.sqrt_pos.mpr hw).ne').mpr
  calc
    _ = (Real.sqrt w)^2 * ‖fderiv ℝ D.carrier y u‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hw.le]; exact size

#print axioms registered_word_ratio
#print axioms registered_word_carrier_rate

/-- A derivative price for both demodulations must absorb this amount
on every common sample with nonzero velocity. This is a necessary bound
even when cancellations improve the estimates for the new derivative. -/
theorem registered_word_rephase_lower (D : MirrorWord) {w : ℝ} (hw : 0 < w)
    (fast : ∀ l ∈ D.label.support, w ≤ D.wavelength l) (y u : X)
    (reg : ∀ l ∈ D.label.support, ContDiffAt ℝ ∞ (D.phase l) y)
    (f : X → ℂ) (df : DifferentiableAt ℝ f y) :
    let g := fun z => D.carrier z * f z
    |D.xi w y u| / Real.sqrt w * ‖f y‖ ≤
      Real.sqrt w * ‖fderiv ℝ g y u‖ + Real.sqrt w * ‖fderiv ℝ f y u‖ := by
  intro g
  obtain ⟨dc,rate⟩ := registered_word_carrier_rate D hw fast y reg
  have diff : fderiv ℝ D.carrier y u * f y =
      fderiv ℝ g y u - D.carrier y * fderiv ℝ f y u := by
    dsimp only [g]
    rw [(dc.hasFDerivAt.mul df.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    <;> ring
  have unit : ‖D.carrier y‖ = 1 := materialIntegerPhase_unit D.label D.phase D.wavelength y
  rw [← rate u,mul_assoc,← norm_mul,diff,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,unit,one_mul])

#print axioms registered_word_rephase_lower

end RegisteredMirrorRephase

section RegisteredMirrorVelocityCosts
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

/-- Both projections use the actual direction and the same target
coordinate. The sine component of the real table is minus the imaginary
part of the demodulated velocity. -/
def registeredSlotRead (u : X) (l : Fin (criticalDim n)) :
    (X →L[ℝ] PacketTarget) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj l).comp (ContinuousLinearMap.apply ℝ PacketTarget u))

theorem registered_slot_full_jet (W : Weight) (A : WeightCarrierTable W.weight)
    (e : OpenPartialHomeomorph M X) {N : ℕ} {ell : Pos} {O Z : Set X}
    {fees : Option (Fin W.weight.count) → ℝ}
    (openO : IsOpen O) (inside : Z ⊆ O) (paid : FullVelocityJetTable A e N ell O Z fees)
    (s : Option (Fin W.weight.count)) (u : X) (l : Fin (criticalDim n)) :
    ForcingJet N ell O Z (fun y => weightFourierVelocity W.weight A.phase e s y u l)
      (‖registeredSlotRead u l‖ * fees s + ‖Complex.I • registeredSlotRead u l‖ * fees s) := by
  have real := ForcingJet.linear openO inside (registeredSlotRead u l) (paid s).1
  have imag := ForcingJet.linear openO inside (Complex.I • registeredSlotRead u l) (paid s).2
  apply ForcingJet.congr openO inside (ForcingJet.sub openO inside real imag)
  intro y _
  let v := weightFourierVelocity W.weight A.phase e s y u l
  have same := fullIntegerVelocityOperators_apply A e y u s
  have re := congrArg (fun p : PacketTarget × PacketTarget => p.1 l) same
  have im := congrArg (fun p : PacketTarget × PacketTarget => p.2 l) same
  change (fullIntegerVelocityOperators A e y s).1 u l = v.re at re
  change (fullIntegerVelocityOperators A e y s).2 u l = -v.im at im
  change v = (((fullIntegerVelocityOperators A e y s).1 u l : ℝ):ℂ) -
    Complex.I * (((fullIntegerVelocityOperators A e y s).2 u l : ℝ):ℂ)
  rw [re,im]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

#print axioms registered_slot_full_jet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}

/-- Necessary combined cost on the two purchased velocity tables for a
change of name on an unchanged position. The two buffers may differ.
Only one sample, one input direction and one target coordinate are used. -/
theorem registered_slot_rephase_cost (W : Weight) (e : OpenPartialHomeomorph M X)
    (D : MixedIntegerWord Letter L S F n q) (old later : Fin W.weight.count → Letter →₀ ℤ)
    (s : Fin W.weight.count) (label : D.label = old s - later s)
    {w : ℝ} (hw : 0 < w) (fast : ∀ k ∈ D.label.support, w ≤ D.wavelength k)
    (y d u : X) (l : Fin (criticalDim n))
    (reg : ∀ k ∈ D.label.support, ContDiffAt ℝ ∞ (D.phase k) y)
    {O P : Set X} (op : IsOpen O) (op' : IsOpen P) (hit : y ∈ O) (hit' : y ∈ P)
    {N : ℕ} (depth : 1 ≤ N) {p r : Option (Fin W.weight.count) → ℝ} :
    let ell : Pos := ⟨Real.sqrt w,Real.sqrt_pos.mpr hw⟩
    let A := WeightCarrierTable.integer W.weight old D.phase D.wavelength
    let B := WeightCarrierTable.integer W.weight later D.phase D.wavelength
    FullVelocityJetTable A e N ell O {y} p → FullVelocityJetTable B e N ell P {y} r →
    |D.xi w y d| / Real.sqrt w * ‖weightFourierVelocity W.weight A.phase e (some s) y u l‖ ≤
      (‖registeredSlotRead u l‖ + ‖Complex.I • registeredSlotRead u l‖) *
        (p (some s) + r (some s)) * ‖d‖ := by
  intro ell A B first second
  let f := fun z => weightFourierVelocity W.weight A.phase e (some s) z u l
  let g := fun z => weightFourierVelocity W.weight B.phase e (some s) z u l
  have relation : g = fun z => D.carrier z * f z := by
    funext z
    change g z = D.carrier z * f z
    rw [registered_word_ratio D (old s) (later s) label]
    exact (registered_rephase_velocity W A B e (some s) z u l).2.1
  have oldJet := registered_slot_full_jet W A e op (Set.singleton_subset_iff.mpr hit)
    first (some s) u l
  have newJet := registered_slot_full_jet W B e op' (Set.singleton_subset_iff.mpr hit')
    second (some s) u l
  have df : DifferentiableAt ℝ f y :=
    (oldJet.smooth.contDiffAt (op.mem_nhds hit)).differentiableAt (by simp)
  have gap : |D.xi w y d| / Real.sqrt w * ‖f y‖ ≤
      Real.sqrt w * ‖fderiv ℝ g y d‖ + Real.sqrt w * ‖fderiv ℝ f y d‖ := by
    rw [relation]
    exact registered_word_rephase_lower D hw fast y d reg f df
  have read {h : X → ℂ} {C : ℝ} {U : Set X} (paid : ForcingJet N ell U {y} h C) :
      Real.sqrt w * ‖fderiv ℝ h y d‖ ≤ C * ‖d‖ := by
    have one : Real.sqrt w * ‖fderiv ℝ h y‖ ≤ C := by
      simpa only [pow_one,norm_iteratedFDeriv_one] using paid.budget.2.2 1 depth y (Set.mem_singleton y)
    refine (mul_le_mul_of_nonneg_left ((fderiv ℝ h y).le_opNorm d) (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right one (norm_nonneg _)
  refine (gap.trans (add_le_add (read newJet) (read oldJet))).trans_eq ?_
  ring

#print axioms registered_slot_rephase_cost

end RegisteredMirrorVelocityCosts

section RegisteredMirrorDuplicatedKeys
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

/-- On the phase register used by the paired velocity purchase, every
key repeated at two slots gives a difference word with zero determinant
on its entire domain. In positive dimension its measurement can therefore
hold only on an empty sample set. This does not assume the word active. -/
theorem registered_charged_difference_empty
    {J F : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q k r : ℕ}
    {site : Site} (src : Fin k → FixedGaussianMaterial site) (key : Fin r → Fin k)
    (d : ℝ) (other : Letter → M → ℝ) (later : Letter → ℝ)
    (a b : Fin r) (same : key a = key b)
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {N : ℕ} :
    let phase := chargedPhaseRegister (site:=site) (src ∘ key) other
    let wave := chargedWaveRegister r d later
    let T := site.withMaterialPhases phase wave
    ∀ P : MaterialWordPatch T j o F q,
      P.Measured dual basis rates N (sampledPrimaryLabel a - sampledPrimaryLabel b) →
      P.samples = ∅ := by
  intro phase wave T P paid
  have phases : phase (Sum.inl a.val) = phase (Sum.inl b.val) := by
    simp [phase,chargedPhaseRegister,a.isLt,b.isLt,same]
  have waves : wave (Sum.inl a.val) = wave (Sum.inl b.val) := by
    simp [wave,chargedWaveRegister,a.isLt,b.isLt]
  have localEq : T.phase o (Sum.inl a.val) = T.phase o (Sum.inl b.val) :=
    congrArg (fun f : M → ℝ => f ∘ ((site.chart o).symm : X → M)) phases
  have localWave : T.wavelength o (Sum.inl a.val) = T.wavelength o (Sum.inl b.val) := waves
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  apply registered_difference_measured_ne (Sum.inl a.val) (Sum.inl b.val) paid y hy
  rw [localEq,localWave]

#print axioms registered_charged_difference_empty

/-- The repeated-key obstruction is present for every choice of the
back map when the initial alphabet is nonempty. -/
theorem registered_mirror_repeated_key (U : Weight) (nonempty : 0 < U.weight.count)
    (key : Fin (registeredMirrorWeight U).weight.count → Fin U.weight.count) :
    ∃ a b, a ≠ b ∧ key a = key b := by
  have size : (registeredMirrorWeight U).weight.count = U.weight.count + U.weight.count :=
    (registered_joined_position_layout (registeredMirrorPair U)).1
  by_contra absent
  have injective : Function.Injective key := by
    intro a b eq
    by_contra ne
    exact absent ⟨a,b,ne,eq⟩
  have bound := Fintype.card_le_of_injective key injective
  rw [Fintype.card_fin,Fintype.card_fin,size] at bound
  omega

#print axioms registered_mirror_repeated_key

end RegisteredMirrorDuplicatedKeys

section RegisteredQuadraticDifference
open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint CriticalEmbedding.Installation
open scoped Classical BigOperators
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false

/-- The ordered cosine and sine entries in the product-to-sum formula
at a difference of two letters, before the forcing sign is applied. -/
def registeredDifferenceCos {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (x y : Y × Y) : ℝ := (inner ℝ x.1 y.1 + inner ℝ x.2 y.2)/2

def registeredDifferenceSin {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (x y : Y × Y) : ℝ := (inner ℝ x.2 y.1 - inner ℝ x.1 y.2)/2

private theorem registered_difference_entries (W : Weight) (named : W.label = sampledPrimaryLabel)
    (i j : Fin W.weight.count) (ne : i ≠ j) :
    let m := W.label i - W.label j
    m (Sum.inl i.val) = 1 ∧ m (Sum.inl j.val) = -1 := by
  intro m
  have distinct : i.val ≠ j.val := fun h => ne (Fin.ext h)
  simp [m,named,sampledPrimaryLabel,Finsupp.single_apply,distinct,Ne.symm distinct]

/-- Only the indicated pair has this difference. No sum of two
unsigned letters, even allowing the zero slot, can have this label. -/
theorem registered_difference_unique (W : Weight) (named : W.label = sampledPrimaryLabel)
    (i j : Fin W.weight.count) (ne : i ≠ j) (φ : Letter → X → ℝ) (ω : Letter → ℝ) :
    let m := W.label i - W.label j
    let k := (W.carriers φ ω).slotLabel
    ∀ s t, (k s - k t = m ↔ s = some i ∧ t = some j) ∧ k s + k t ≠ m := by
  intro m k
  have coord (s : Option (Fin W.weight.count)) (a : Fin W.weight.count) :
      k s (Sum.inl a.val) = if s = some a then 1 else 0 := by
    cases s with
    | none =>
      change (0:ℤ) = _
      simp
    | some b =>
      change W.label b (Sum.inl a.val) = _
      by_cases h : b = a
      · subst b
        simp [named,sampledPrimaryLabel]
      have d : b.val ≠ a.val := fun e => h (Fin.ext e)
      simp [named,sampledPrimaryLabel,Finsupp.single_apply,h,d,Ne.symm d]
  have nn (s) (a : Fin W.weight.count) : 0 ≤ k s (Sum.inl a.val) := by
    rw [coord]
    split <;> norm_num
  have first : m (Sum.inl i.val) = 1 := (registered_difference_entries W named i j ne).1
  have last : m (Sum.inl j.val) = -1 := (registered_difference_entries W named i j ne).2
  intro s t
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro eq
    constructor
    · by_contra h
      have x := DFunLike.congr_fun eq (Sum.inl i.val)
      rw [Finsupp.sub_apply,first,coord s i,if_neg h] at x
      linarith only [x,nn t i]
    by_contra h
    have x := DFunLike.congr_fun eq (Sum.inl j.val)
    rw [Finsupp.sub_apply,last,coord t j,if_neg h] at x
    linarith only [x,nn s j]
  · rintro ⟨rfl,rfl⟩
    rfl
  intro eq
  have x := DFunLike.congr_fun eq (Sum.inl j.val)
  rw [Finsupp.add_apply,last] at x
  linarith only [x,nn s j,nn t j]

#print axioms registered_difference_unique

/-- At the signed difference there is exactly one ordered contribution
to the negative quadratic Gram. The field may have a nonzero mean. -/
theorem registered_difference_raw (T : Site) (W V Z : Weight)
    (named : W.label = sampledPrimaryLabel) (i j : Fin W.weight.count) (ne : i ≠ j)
    (o : L) (z u v : X) :
    let m := W.label i - W.label j
    let f := T.forcing W V Z 0 o u v z
    let slot := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z
    f.1 m = -registeredDifferenceCos (slot u i) (slot v j) ∧
    f.2 m = -registeredDifferenceSin (slot u i) (slot v j) := by
  classical
  intro m f slot
  let K := W.carriers (T.phase o) (T.wavelength o)
  let P := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
  let x := realVelocityCoefficients P (T.chart o) z u
  let y := realVelocityCoefficients P (T.chart o) z v
  let G := physicalGramCoefficients K K (T.chart o) z u v
  have uniq := registered_difference_unique W named i j ne (T.phase o) (T.wavelength o)
  have avoid (s t) : K.slotLabel s + K.slotLabel t ≠ m := (uniq s t).2
  have keep (F : Option (Fin W.weight.count) → Option (Fin W.weight.count) → ℝ) :
      (∑ s, ∑ t, if K.slotLabel s - K.slotLabel t = m then F s t else 0) =
        F (some i) (some j) := by
    rw [Finset.sum_eq_single (some i)]
    · rw [Finset.sum_eq_single (some j)]
      · exact if_pos ((uniq _ _).1.mpr ⟨rfl,rfl⟩)
      · intro t _ miss
        exact if_neg fun eq => miss (((uniq _ _).1.mp eq).2)
      exact fun h => (h (Finset.mem_univ _)).elim
    · intro s _ miss
      apply Finset.sum_eq_zero
      intro t _
      exact if_neg fun eq => miss (((uniq _ _).1.mp eq).1)
    exact fun h => (h (Finset.mem_univ _)).elim
  change (-G).1 m = -registeredDifferenceCos (x (some i)) (y (some j)) ∧
    (-G).2 m = -registeredDifferenceSin (x (some i)) (y (some j))
  simp only [Prod.fst_neg,Prod.snd_neg,Finsupp.neg_apply,neg_inj]
  constructor <;>
    simp only [G,physicalGramCoefficients,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
      Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply] <;>
    simp only [Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity,
      Sum.elim_inl,Sum.elim_inr,Prod.fst_zero,Prod.snd_zero,inner_zero_left,inner_zero_right,
      avoid,if_false,sub_zero,zero_div,ite_self,add_zero,zero_add,Finset.sum_const_zero]
  · exact keep (fun s t => registeredDifferenceCos (x s) (y t))
  · exact keep (fun s t => registeredDifferenceSin (x s) (y t))

#print axioms registered_difference_raw

/-- Folding adds the two cosine entries and subtracts the reversed sine
entry. The second sign includes the factor -I in foldedIntegerSource. -/
theorem registered_difference_source (T : Site) (W V Z : Weight)
    (named : W.label = sampledPrimaryLabel) (i j : Fin W.weight.count) (ne : i ≠ j)
    (o : L) (z u v : X) :
    let m := W.label i - W.label j
    let f := T.forcing W V Z 0 o u v z
    let slot := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z
    (foldedIntegerSource f m).re =
      -(registeredDifferenceCos (slot u i) (slot v j) + registeredDifferenceCos (slot u j) (slot v i)) ∧
    (foldedIntegerSource f m).im =
      registeredDifferenceSin (slot u i) (slot v j) - registeredDifferenceSin (slot u j) (slot v i) := by
  intro m f slot
  obtain ⟨c,s⟩ := registered_difference_raw T W V Z named i j ne o z u v
  obtain ⟨cr,sr⟩ := registered_difference_raw T W V Z named j i (Ne.symm ne) o z u v
  dsimp only [foldedIntegerSource,f,m]
  rw [neg_sub,c,s,cr,sr]
  constructor <;> simp [Complex.mul_re,Complex.mul_im,slot] <;> ring

#print axioms registered_difference_source

/-- The precise criterion for a detected signed difference at order
two. Only its two letters have to be in the palette. No assumption
on unrelated entries of the forcing table is needed. -/
theorem registered_difference_selected_iff (T : Site) (W V Z : Weight)
    (named : W.label = sampledPrimaryLabel) (i j : Fin W.weight.count) (ne : i ≠ j)
    (o : L) (P : Finset Letter) (O : Set X) :
    let m := W.label i - W.label j
    let f := T.forcing W V Z 0 o
    let slot := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o)
    (∃! a, a ∈ selectedReturnWordSet P 2 O f ∧ (m = a ∨ m = -a)) ↔
    Sum.inl i.val ∈ P ∧ Sum.inl j.val ∈ P ∧ ∃ z ∈ O, ∃ u v : X,
      registeredDifferenceCos (slot z u i) (slot z v j) + registeredDifferenceCos (slot z u j) (slot z v i) ≠ 0 ∨
      registeredDifferenceSin (slot z u i) (slot z v j) - registeredDifferenceSin (slot z u j) (slot z v i) ≠ 0 := by
  classical
  intro m f slot
  have read (z u v : X) :
      foldedIntegerSource (f u v z) m ≠ 0 ↔
      registeredDifferenceCos (slot z u i) (slot z v j) + registeredDifferenceCos (slot z u j) (slot z v i) ≠ 0 ∨
      registeredDifferenceSin (slot z u i) (slot z v j) - registeredDifferenceSin (slot z u j) (slot z v i) ≠ 0 := by
    obtain ⟨realPart,imagPart⟩ := registered_difference_source T W V Z named i j ne o z u v
    constructor
    · intro live
      by_contra h
      apply live
      apply Complex.ext
      · exact realPart.trans (neg_eq_zero.mpr (not_not.mp fun bad => h (Or.inl bad)))
      exact imagPart.trans (not_not.mp fun bad => h (Or.inr bad))
    intro live dead
    rcases live with h | h
    · exact h (neg_eq_zero.mp (realPart.symm.trans (congrArg Complex.re dead)))
    exact h (imagPart.symm.trans (congrArg Complex.im dead))
  have first : m (Sum.inl i.val) = 1 := (registered_difference_entries W named i j ne).1
  have last : m (Sum.inl j.val) = -1 := (registered_difference_entries W named i j ne).2
  constructor
  · rintro ⟨a,⟨ha,sign⟩,_⟩
    obtain ⟨_,sub,_,z,hz,u,v,seen⟩ := selectedReturnWordSet_spec ha
    have keep (l : Letter) (nz : m l ≠ 0) : l ∈ P := by
      apply sub
      apply Finsupp.mem_support_iff.mpr
      intro h
      apply nz
      rcases sign with eq | eq
      · rw [eq,h]
      rw [eq,Finsupp.neg_apply,h,neg_zero]
    refine ⟨keep _ (by rw [first]; norm_num),keep _ (by rw [last]; norm_num),
      z,hz,u,v,(read z u v).mp ?_⟩
    rcases sign with eq | eq
    · rw [eq]
      exact seen
    have back : a = -m := by rw [eq,neg_neg]
    rw [back,foldedIntegerSource_neg] at seen
    exact fun vanish => seen (by rw [vanish,map_zero])
  rintro ⟨pi,pj,z,hz,u,v,active⟩
  have letter (s : Fin W.weight.count) (hs : Sum.inl s.val ∈ P) : W.label s ∈ integerPrimaryWords P 1 :=
    integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨_,hs,Or.inl (by rw [named] <;> rfl)⟩))
  have word : m ∈ integerPrimaryWords P 2 := integerPrimaryWords_sub (letter i pi) (letter j pj)
  have nz : m ≠ 0 := by
    intro h
    rw [h,Finsupp.zero_apply] at first
    exact zero_ne_one first
  apply orientIntegerRows_complete
  apply Finset.mem_filter.mpr
  exact ⟨word,nz,(z,u,v),hz,(foldedIntegerSource_ne_zero_iff _ _).mp ((read z u v).mpr active)⟩

#print axioms registered_difference_selected_iff

end RegisteredQuadraticDifference

section RegisteredTiltLabels
set_option maxHeartbeats 36000000

def registeredTiltSlot (U : Weight) (a b : ℝ) (t : Fin 2) (i : Fin U.weight.count) :
    Fin (registeredTiltWeight U a b).weight.count :=
  Fintype.equivFin (Σ r : Fin 2, Fin (registeredTiltPair U a b r).weight.count) ⟨t,i⟩

def registeredTiltKey (U : Weight) (a b : ℝ) :
    Fin (registeredTiltWeight U a b).weight.count → Fin U.weight.count :=
  fun k => ((Fintype.equivFin
    (Σ r : Fin 2, Fin (registeredTiltPair U a b r).weight.count)).symm k).2

theorem registered_tilt_slot_key (U : Weight) (a b : ℝ) (t : Fin 2) (i : Fin U.weight.count) :
    registeredTiltKey U a b (registeredTiltSlot U a b t i) = i := by
  unfold registeredTiltKey registeredTiltSlot
  rw [Equiv.symm_apply_apply]

theorem registered_tilt_slot_ne (U : Weight) (a b : ℝ) (i : Fin U.weight.count) :
    registeredTiltSlot U a b 0 i ≠ registeredTiltSlot U a b 1 i := by
  let I := Σ r : Fin 2, Fin (registeredTiltPair U a b r).weight.count
  intro same
  have bad : (0:Fin 2) = 1 := congrArg (fun x : I => x.1) ((Fintype.equivFin I).injective same)
  exact zero_ne_one bad

#print axioms registered_tilt_slot_key
#print axioms registered_tilt_slot_ne

theorem registered_tilt_slot_position (U : Weight) (a b : ℝ) (t : Fin 2) (i : Fin U.weight.count) :
    let W := registeredTiltWeight U a b
    let k := registeredTiltSlot U a b t i
    let c := if t = 0 then a else b
    W.weight.realField k = c • U.weight.realField i ∧
      W.weight.imagField k = c • U.weight.imagField i := by

  intro W k c
  let D := registeredTiltPair U a b
  let I := Σ r : Fin 2, Fin (D r).weight.count
  let p : I := ⟨t,i⟩
  let realAt := fun q : I => (D q.1).weight.realField q.2
  let imagAt := fun q : I => (D q.1).weight.imagField q.2
  change realAt ((Fintype.equivFin I).symm (Fintype.equivFin I p)) = realAt p ∧
    imagAt ((Fintype.equivFin I).symm (Fintype.equivFin I p)) = imagAt p
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

#print axioms registered_tilt_slot_position

theorem registered_tilt_slot_velocity (U : Weight) (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (t : Fin 2) (i : Fin U.weight.count)
    (T B : Site)
    (o : L) (e : OpenPartialHomeomorph M X) (z u : X) :
    let W := registeredTiltWeight U a b
    let k := registeredTiltSlot U a b t i
    let c := if t = 0 then a else b
    T.phase o (Sum.inl k.val) z = B.phase o (Sum.inl i.val) z →
    T.wavelength o (Sum.inl k.val) = B.wavelength o (Sum.inl i.val) →
    W.observedSlot (T.phase o) (T.wavelength o) e z u k =
      c • U.observedSlot (B.phase o) (B.wavelength o) e z u i := by
  intro W k c phase freq
  let A := U.rescaledModes (fun _ => c)
  obtain ⟨re,im⟩ := registered_tilt_slot_position U a b t i

  have eqR : W.weight.realField k = A.weight.realField i := re
  have eqI : W.weight.imagField k = A.weight.imagField i := im
  have label : W.label k = Finsupp.single (Sum.inl k.val) 1 := rfl
  have base : A.label i = Finsupp.single (Sum.inl i.val) 1 :=
    congrFun named i
  let top := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
  let low := WeightCarrierTable.integer A.weight A.label (B.phase o) (B.wavelength o)
  have carrier : top.phase k z = low.phase i z := by
    change materialIntegerPhase (W.label k) (T.phase o) (T.wavelength o) z =
      materialIntegerPhase (A.label i) (B.phase o) (B.wavelength o) z
    rw [label,base]
    have support (j : ℕ) : (Finsupp.single (Sum.inl j : Letter) (1:ℤ)).support = {Sum.inl j} :=
      by simp
    simp only [materialIntegerPhase,Finsupp.prod,support,Finset.prod_singleton,phase,freq,Finsupp.single_eq_same]
  refine Eq.trans ?_ (U.rescaledModes_slot (fun _ => c) smooth (B.phase o) (B.wavelength o) e z u i)
  change realVelocityCoefficients top e z u (some k) = realVelocityCoefficients low e z u (some i)
  simp only [realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
    carrier,eqR,eqI]

#print axioms registered_tilt_slot_velocity

/-- Detect the original difference word on a true observation cell.
The diagonal read of either component is enough. -/
theorem registered_tilt_difference (U : Weight) (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X) :

    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let m := W.label (k 0) - W.label (k 1)
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    (∀ t, T.phase o (Sum.inl (k t).val) z = B.phase o (Sum.inl i.val) z ∧
      T.wavelength o (Sum.inl (k t).val) = B.wavelength o (Sum.inl i.val)) →
    let f := T.forcing W W W 0 o u u z
    (foldedIntegerSource f m).re = -(a*b)*(‖x.1‖^2+‖x.2‖^2) ∧
    (foldedIntegerSource f m).im = 0 := by
  intro W k m x same f
  let row := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z u
  have atRow (t) : row (k t) = (if t = 0 then a else b) • x :=
    registered_tilt_slot_velocity U named smooth a b t i T B o (T.chart o) z u
      (same t).1 (same t).2
  have left : row (k 0) = a • x := by simpa using atRow 0
  have right : row (k 1) = b • x := by simpa using atRow 1
  obtain ⟨c,s⟩ := registered_difference_source T W W W rfl (k 0) (k 1)
    (registered_tilt_slot_ne U a b i) o z u u
  constructor
  · refine c.trans ?_
    change -(registeredDifferenceCos (row (k 0)) (row (k 1)) +
      registeredDifferenceCos (row (k 1)) (row (k 0))) = _
    rw [left,right]
    simp only [registeredDifferenceCos,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  refine s.trans ?_
  change registeredDifferenceSin (row (k 0)) (row (k 1)) -
    registeredDifferenceSin (row (k 1)) (row (k 0)) = _
  rw [left,right]
  simp only [registeredDifferenceSin,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  ring

#print axioms registered_tilt_difference


/-- The orientation is chosen by the actual grid. If the old slot has
positive energy and the physical amplitude is strictly below one, then
the selected difference or its negative cannot be paid on any nonempty
sample set with the shared phase. -/
theorem registered_tilt_active_difference
    {J F : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (U : Weight) (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X)
    (palette : Finset Letter) (O : Set X) (hz : z ∈ O) :
    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let m := W.label (k 0) - W.label (k 1)
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    (∀ t, T.phase o (Sum.inl (k t).val) = B.phase o (Sum.inl i.val) ∧
      T.wavelength o (Sum.inl (k t).val) = B.wavelength o (Sum.inl i.val)) →
    (∀ t, Sum.inl (k t).val ∈ palette) →
    0 < ‖x.1‖^2+‖x.2‖^2 →

    (∃! l, l ∈ selectedReturnWordSet palette 2 O (T.forcing W W W 0 o) ∧ (m = l ∨ m = -l)) ∧
    ∀ (l : Letter →₀ ℤ), m = l ∨ m = -l →
      ∀ (rates : MixedInverseRates) (N : ℕ) (P : MaterialWordPatch T j o F q),
        P.Measured dual basis rates N l → P.samples = ∅ := by
  intro W k m x same active positive
  have clash (r s : Fin 2) (rates : MixedInverseRates) (N : ℕ) (P : MaterialWordPatch T j o F q)
      (paid : P.Measured dual basis rates N (W.label (k r) - W.label (k s))) :
      P.samples = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    apply registered_difference_measured_ne (Sum.inl (k r).val) (Sum.inl (k s).val) paid y hy
    rw [(same r).1,(same r).2,(same s).1,(same s).2]
  constructor
  · have ne := registered_tilt_slot_ne U a b i
    apply (registered_difference_selected_iff T W W W rfl (k 0) (k 1) ne o palette O).mpr
    refine ⟨active 0,active 1,z,hz,u,u,Or.inl ?_⟩
    have neg : a*b < 0 := by
      have bound := (sq_lt_sq₀ (abs_nonneg (a+b)) zero_le_one).mpr low
      rw [sq_abs] at bound
      nlinarith only [unit,bound]
    have heat := (registered_tilt_difference U named smooth a b i T B o z u
      (fun t => ⟨congrFun (same t).1 z,(same t).2⟩)).1
    have read := (registered_difference_source T W W W rfl (k 0) (k 1) ne o z u u).1

    have strict := mul_pos (neg_pos.mpr neg) positive
    intro vanish
    have posRead := lt_of_lt_of_eq strict (read.symm.trans heat).symm
    rw [vanish,neg_zero] at posRead
    exact (lt_irrefl _ posRead)
  intro l label rates N P paid
  rcases label with h | h
  · rw [← h] at paid
    exact clash 0 1 rates N P paid
  have rev : l = W.label (k 1) - W.label (k 0) := by
    calc
      _ = -m := by rw [h,neg_neg]
      _ = _ := neg_sub _ _
  rw [rev] at paid
  exact clash 1 0 rates N P paid

#print axioms registered_tilt_active_difference

end RegisteredTiltLabels

section RegisteredTiltOccupation
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Installation
open scoped Classical
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

/-- A positive observed Gram forces a nonzero slot on the actual chart.
The mean slot vanishes by the global zero-mean identity. No separation
of the remaining integer labels is required. -/
theorem registered_gram_positive_slot (U : Weight) (zero : U.weight.mean = 0)
    (φ : Letter → X → ℝ) (ω : Letter → ℝ) (e : OpenPartialHomeomorph M X)
    (z u : X) (positive : 0 < U.observedGram U φ ω e z u u) :
    ∃ i : Fin U.weight.count,
      let x := U.observedSlot φ ω e z u i
      0 < ‖x.1‖^2 + ‖x.2‖^2 := by
  by_contra absent
  let carrier := WeightCarrierTable.integer U.weight U.label φ ω
  have vanish (s : Option (Fin U.weight.count)) :
      realVelocityCoefficients carrier e z u s = 0 := by
    cases s with
    | none => exact realVelocityCoefficients_none_of_zero_mean carrier zero e z u
    | some i =>
      let x := U.observedSlot φ ω e z u i
      change x = 0
      apply Prod.ext
      · change x.1 = 0
        by_contra h
        exact absent ⟨i,add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) 2) (sq_nonneg _)⟩
      · change x.2 = 0
        by_contra h
        exact absent ⟨i,add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h) 2)⟩
  apply positive.ne'
  exact (physicalGram_zero_of_no_resonance (U.carriers φ ω) (U.carriers φ ω) e z u u 0
    (fun s _ active _ => (active (vanish s)).elim)).1

#print axioms registered_gram_positive_slot

/-- The same material point is in both closed mode supports. Transport
the two position fields before making any phase comparison. -/
theorem registered_tilt_slot_hit (U : Weight) (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X) :
    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    0 < ‖x.1‖^2 + ‖x.2‖^2 →
    ∀ t, (T.chart o).symm z ∈
      tsupport (W.weight.realField (k t)) ∪ tsupport (W.weight.imagField (k t)) := by
  intro W k x positive
  have old : (T.chart o).symm z ∈
      tsupport (U.weight.realField i) ∪ tsupport (U.weight.imagField i) := by
    by_contra off
    have dead : x = 0 := realVelocityCoefficients_zero_off_support
      (WeightCarrierTable.integer U.weight U.label (B.phase o) (B.wavelength o)) (T.chart o) z u i off
    simp [dead] at positive
  have neg : a*b < 0 := by
    have bound := (sq_lt_sq₀ (abs_nonneg (a+b)) zero_le_one).mpr low
    rw [sq_abs] at bound
    nlinarith only [unit,bound]
  intro t
  let c := if t = 0 then a else b
  have hc : c ≠ 0 := by
    dsimp only [c]
    split
    · exact fun h => neg.ne (by rw [h,zero_mul])
    · exact fun h => neg.ne (by rw [h,mul_zero])
  let A := U.rescaledModes (fun _ => c)
  obtain ⟨re,im⟩ := registered_tilt_slot_position U a b t i
  have eqR : W.weight.realField (k t) = A.weight.realField i := re
  have eqI : W.weight.imagField (k t) = A.weight.imagField i := im
  obtain ⟨r,s⟩ := U.rescaledModes_support_eq (fun _ => c) i hc
  have reSupport : tsupport (W.weight.realField (k t)) = tsupport (U.weight.realField i) :=
    (congrArg tsupport eqR).trans r
  have imSupport : tsupport (W.weight.imagField (k t)) = tsupport (U.weight.imagField i) :=
    (congrArg tsupport eqI).trans s
  rw [reSupport,imSupport]
  exact old

#print axioms registered_tilt_slot_hit

/-- Both letters really occur in the same physical room. -/
theorem registered_tilt_occupied (U : Weight) (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X) (room : Set M)
    (here : (T.chart o).symm z ∈ room) :
    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    0 < ‖x.1‖^2 + ‖x.2‖^2 →
    ∀ t, Sum.inl (k t).val ∈ occupiedFeedbackPalette W W W 0 room := by
  intro W k x positive t
  have hit := registered_tilt_slot_hit U a b unit low i T B o z u positive t
  have live : k t ∈ W.occupiedModes room :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(T.chart o).symm z,here,hit⟩
  have named : Sum.inl (k t).val ∈ (W.label (k t)).support := by
    apply Finsupp.mem_support_iff.mpr
    change Finsupp.single (Sum.inl (k t).val : Letter) (1:ℤ) (Sum.inl (k t).val) ≠ 0
    rw [Finsupp.single_eq_same]
    exact one_ne_zero
  have used : Sum.inl (k t).val ∈ W.occupiedLetters room :=
    Finset.mem_biUnion.mpr ⟨k t,live,named⟩
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl used)))

#print axioms registered_tilt_occupied

/-- A single witness in the observed cell places both true primary
letters in that cell's palette for any cover of the installed table. -/
theorem registered_tilt_cell_palette (U : Weight) (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X)
    (cover : MixedPrimaryCover T (registeredTiltWeight U a b)) (O : Set X) (hz : z ∈ O) :
    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    0 < ‖x.1‖^2 + ‖x.2‖^2 →
    ∀ t, Sum.inl (k t).val ∈ fourierCellPrimaryPalette T W cover o O := by
  intro W k x positive t
  have hit := registered_tilt_slot_hit U a b unit low i T B o z u positive t
  have body := hit.elim (fun h => cover.realBody (k t) h) (fun h => cover.imagBody (k t) h)
  have key : cover.primary (k t) = Sum.inl (k t).val := by
    by_contra other
    have label : (registeredTiltWeight U a b).label (k t) = Finsupp.single (Sum.inl (k t).val) 1 := rfl
    have tag : (registeredTiltWeight U a b).label (k t) (Sum.inl (k t).val) = 1 := by
      rw [label,Finsupp.single_eq_same]
    rcases cover.label (k t) with h | h <;>
      rw [h,Finsupp.single_eq_of_ne (Ne.symm other)] at tag <;> norm_num at tag
  exact Finset.mem_image.mpr ⟨k t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,body⟩,key⟩

#print axioms registered_tilt_cell_palette

end RegisteredTiltOccupation

section RegisteredTiltCell

set_option maxHeartbeats 34000000

/-- Exact occurrence on the cell of a positive diagonal reading. The
selected orientation is returned, so the test applies to the actual
word request independently of the choice of orientation. -/
theorem registered_tilt_cell_singular
    {J F : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (U : Weight) (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (site : Site) (src : Fin U.weight.count → FixedGaussianMaterial site)
    (d : ℝ) (other : Letter → M → ℝ) (later : Letter → ℝ)
    (o : L) (z u : X) (O : Set X) (hz : z ∈ O) :
    let W := registeredTiltWeight U a b
    let key := registeredTiltKey U a b
    let B := site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)
    let T := site.withMaterialPhases (chargedPhaseRegister (site:=site) (src ∘ key) other)
      (chargedWaveRegister W.weight.count d later)
    0 < U.observedGram U (B.phase o) (B.wavelength o) (site.chart o) z u u →
    ∀ (cover : MixedPrimaryCover T W) (Q : Set X), z ∈ Q →
    ∃ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette T W cover o Q) 2 O (T.forcing W W W 0 o),
      (∃ i : Fin U.weight.count,
        let m := W.label (registeredTiltSlot U a b 0 i) - W.label (registeredTiltSlot U a b 1 i)
        m = l ∨ m = -l) ∧
      ∀ (rates : MixedInverseRates) (N : ℕ) (P : MaterialWordPatch T j o F q),
        P.Measured dual basis rates N l → P.samples = ∅ := by
  intro W key B T positive cover Q seen
  obtain ⟨i,heat⟩ := registered_gram_positive_slot U zero (B.phase o) (B.wavelength o)
    (site.chart o) z u positive
  let k := fun t => registeredTiltSlot U a b t i
  have same (t) : T.phase o (Sum.inl (k t).val) = B.phase o (Sum.inl i.val) ∧
      T.wavelength o (Sum.inl (k t).val) = B.wavelength o (Sum.inl i.val) := by
    have e : key (k t) = i := registered_tilt_slot_key U a b t i
    have eq : chargedPhaseRegister (site:=site) (src ∘ key) other (Sum.inl (k t).val) =
        chargedPhaseRegister src other (Sum.inl i.val) := by
      simp [chargedPhaseRegister,(k t).isLt,i.isLt,e]
    refine ⟨congrArg (fun f : M → ℝ => f ∘ ((site.chart o).symm : X → M)) eq,?_⟩
    change chargedWaveRegister W.weight.count d later (Sum.inl (k t).val) =
      chargedWaveRegister U.weight.count d later (Sum.inl i.val)
    simp [chargedWaveRegister,(k t).isLt,i.isLt]
  have used := registered_tilt_cell_palette U a b unit low i T B o z u cover Q seen heat
  obtain ⟨⟨l,⟨active,sign⟩,_⟩,miss⟩ :=
    registered_tilt_active_difference (q:=q) j dual basis U named smooth a b unit low i T B o z u
      (fourierCellPrimaryPalette T W cover o Q) O hz same used heat
  exact ⟨l,active,⟨i,sign⟩,miss l sign⟩

#print axioms registered_tilt_cell_singular

end RegisteredTiltCell

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
