import CriticalEmbedding.Feedback.RescaledModes
import CriticalEmbedding.Feedback.BandCardinality
import CriticalEmbedding.Feedback.ActualBandVelocity
import CriticalEmbedding.Feedback.ActualRenewedFirst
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
@[reducible] private local instance (priority := 2500) registeredMirrorRiemannianENorm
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

section RegisteredMirrorPrimary

set_option maxHeartbeats 36000000

/-- Two real registers on precisely the same lattice, retaining all
wavelengths. The second register negates both fields, without changing
the prescribed integer names internal to each copy. -/
def registeredMirrorPair (U : Weight) : Fin 2 → Weight :=
  fun t => if t = 0 then U else U.rescaledModes (fun _ => -1)

/-- The joined table uses one fresh name per letter. Both copies have
half the old energy. Its physical field and its Fourier diagonal are
different quantities, and the physical field will vanish. -/
def registeredMirrorWeight (U : Weight) : Weight :=
  (registered_band_weight (registeredMirrorPair U)).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))

theorem registered_mirror_zero (U : Weight) (zero : U.weight.mean = 0) :
    ∀ t, (registeredMirrorPair U t).weight.mean = 0 := by
  intro t
  unfold registeredMirrorPair
  split
  · exact zero
  · rfl

theorem registered_mirror_field (U : Weight) (zero : U.weight.mean = 0) :
    (registeredMirrorWeight U).weight.field = 0 := by
  let V := registeredMirrorPair U
  have unscaled : (registered_band_weight V).weight.mean = 0 := by
    change (V 0).weight.mean + (V 1).weight.mean = 0
    rw [registered_mirror_zero U zero 0,registered_mirror_zero U zero 1,zero_add]
  have opposite : (V 1).weight.field = -(V 0).weight.field := by
    have same₀ : V 0 = U := by simp [V,registeredMirrorPair]
    have same₁ : V 1 = U.rescaledModes (fun _ => -1) := by simp [V,registeredMirrorPair]
    rw [same₁,same₀]
    change (0 : M → PacketTarget) + (∑ i, (-1:ℝ) • U.weight.realField i) =
      -(U.weight.mean + ∑ i, U.weight.realField i)
    simp [zero,Finset.sum_neg_distrib]
  exact (registered_half_band_field V unscaled).trans (by rw [opposite,add_neg_cancel,smul_zero])

#print axioms registered_mirror_zero
#print axioms registered_mirror_field


theorem registered_mirror_position (site : Site) (U : Weight) (m : ℕ)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (move : ∀ o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site U m o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) :
    let W := registeredMirrorWeight U
    let installed := site.withMaterialPhases phase wave
    ∀ o z, z ∈ installed.obs o →
      (∑ a, registeredPrimaryPositionPrice installed W m o z a) ≤
        (1/2:ℝ)*installed.amplitude^(-1/40:ℝ) := by
  intro W installed
  let c := Real.sqrt (1/2:ℝ)
  let V := registeredMirrorPair U
  have both (t : Fin 2) (o : L) (z : X) (hz : z ∈ site.obs o) :
      (∑ a, registeredPrimaryPositionPrice site (V t) m o z a) ≤
        (c/2)*site.amplitude^(-1/40:ℝ) := by
    by_cases first : t = 0
    · rw [show V t = U from if_pos first]
      exact move o z hz
    let B := U.rescaledModes (fun _ => -1)
    rw [show V t = B from if_neg first]
    refine le_trans ?_ (move o z hz)
    have hit : z ∈ (site.chart o).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
    apply Finset.sum_le_sum
    intro j _
    apply (registered_primary_position_price_le site B m o z j _).mpr
    have opp : B.weight.realField j = -U.weight.realField j := by
      change (-1:ℝ) • U.weight.realField j = _
      rw [neg_one_smul]
    rw [opp]
    exact ((registered_primary_position_price_le site U m o z j _).mp le_rfl).registered_neg hit

  have norm : c * (∑ _ : Fin 2, c/2) = 1/2 := by
    have square : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
    rw [Fin.sum_univ_two]
    nlinarith only [square]
  intro o z hz
  exact (registered_joined_position_le site V phase wave m (fun _ => c/2) both o z hz).trans_eq
    (congrArg (fun v : ℝ => v*installed.amplitude^(-1/40:ℝ)) norm)

#print axioms registered_mirror_position

/-- The aggregate comparison is exactly zero. This pays the selected
primary and the real carrier table. It does not assert that the nonconstant
quadratic sources of the two copies have been solved. -/
theorem registered_mirror_primary (site : Site) (U : Weight) (zero : U.weight.mean = 0)
    (m : ℕ) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (move : ∀ o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site U m o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) :
    let installed := site.withMaterialPhases phase wave
    let W := registeredMirrorWeight U
    (W.weight.field = 0) ∧ W.label = sampledPrimaryLabel ∧
    ∃ P : PrimaryFeedbackComponents installed m (1/2) 0, P.selected = W ∧
      ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase := by
  intro installed W
  have flat : W.weight.field = 0 := registered_mirror_field U zero
  refine ⟨flat,rfl,?_⟩
  refine registered_primary_with_carrier_of_aggregate_strain installed W rfl m (1/2) 0
    (fun _ => 0) ?_ (registered_mirror_position site U m phase wave move) (by simp)

  have vanish : linearStrain (I:=IM) installed.σ installed.reference W.weight.field = 0 := by
    rw [flat]
    funext x
    ext u v
    change installed.σ⁻¹ *
      metricCrossTerm (I:=IM) installed.reference (fun _ : M => (0:PacketTarget)) x u v = 0
    rw [← deriv_actual_metric_path installed.reference _ installed.smooth contMDiff_const]
    simp
  intro k hk o z hz u v
  rw [vanish,zero_mul]
  exact ForcingJet.zero

#print axioms registered_mirror_primary

end RegisteredMirrorPrimary


theorem registered_mirror_smooth (U : Weight)
    (smooth : ∀ l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField l)) :
    ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((registeredMirrorPair U t).weight.imagField l) := by
  intro t
  unfold registeredMirrorPair
  split
  · exact smooth
  · exact fun l => contMDiff_const_rescale _ (smooth l) (-1)

theorem registered_mirror_named (U : Weight) (named : U.label = sampledPrimaryLabel) :
    ∀ t, (registeredMirrorPair U t).label = sampledPrimaryLabel := by
  intro t
  unfold registeredMirrorPair
  split <;> exact named

#print axioms registered_mirror_smooth
#print axioms registered_mirror_named

theorem registered_mirror_normalized_primary (site : Site) (U : Weight) (zero : U.weight.mean = 0)
    (m : ℕ) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (move : ∀ o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site U m o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) :
    let installed := site.withMaterialPhases phase wave
    let W := registeredMirrorWeight U
    ∃ P : PrimaryFeedbackComponents installed m 1 1, P.selected = W ∧
      ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase := by
  intro installed W
  obtain ⟨_,_,P,sel,carrier⟩ := registered_mirror_primary site U zero m phase wave move
  let Q : PrimaryFeedbackComponents installed m 1 1 :=
    { count := P.count
      data := P.data
      mean := P.mean
      modes := P.modes
      label := P.label
      meanReady := P.meanReady
      modeReady := P.modeReady

      movement := fun o y hy => (P.movement o y hy).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 1)
          (mul_nonneg (Real.rpow_nonneg installed.positive.le _)
            (Real.rpow_nonneg (Real.rpow_pos_of_pos installed.positive _).le _)))
      comparison := fun o y hy k hk => (P.comparison o y hy k hk).trans
        (mul_le_mul_of_nonneg_right zero_le_one (Real.rpow_nonneg installed.positive.le _)) }
  exact ⟨Q,sel,carrier⟩

#print axioms registered_mirror_normalized_primary


section RegisteredMirrorMean
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
set_option maxHeartbeats 38000000
set_option backward.isDefEq.respectTransparency false

/-- The two occurrences have the original physical wavelength, but
different integer characters. This holds before choosing any phases. -/
theorem registered_mirror_occurrences (U : Weight) (j : Fin U.weight.count) :
    let W := registeredMirrorWeight U
    ∃ j₀ j₁ : Fin W.weight.count,
      W.label j₀ ≠ W.label j₁ ∧ W.weight.wavelength j₀ = U.weight.wavelength j ∧
        W.weight.wavelength j₁ = U.weight.wavelength j := by
  intro W
  let V := registeredMirrorPair U
  let I := Σ t : Fin 2, Fin (V t).weight.count
  let code : I ≃ Fin W.weight.count := Fintype.equivFin I
  let p : I := ⟨0,j⟩
  let q : I := ⟨1,j⟩
  have different : (code q).val ≠ (code p).val := by
    intro same
    have bad : (1:Fin 2) = 0 :=
      congrArg (fun t : I => t.1) (code.injective (Fin.ext same))
    exact (by decide : (1:Fin 2) ≠ 0) bad
  have wave (t : I) : W.weight.wavelength (code t) = (V t.1).weight.wavelength t.2 := by
    let read := fun a : I => (V a.1).weight.wavelength a.2
    change read (code.symm (code t)) = read t
    rw [code.symm_apply_apply]
  refine ⟨code p,code q,?_,wave p,wave q⟩
  intro same
  have atLeft := DFunLike.congr_fun same (Sum.inl (code p).val : Letter)
  change (Finsupp.single (Sum.inl (code p).val : Letter) (1:ℤ)) (Sum.inl (code p).val) =
    (Finsupp.single (Sum.inl (code q).val : Letter) (1:ℤ)) (Sum.inl (code p).val) at atLeft
  simp [Finsupp.single_apply,different,Ne.symm different] at atLeft

#print axioms registered_mirror_occurrences

/-- A simultaneous sign change preserves each physical Hermitian
diagonal, including the derivatives of the position envelopes. -/
theorem registered_mirror_signed_gram (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField j))
    (named : U.label = sampledPrimaryLabel)
    (φ : Letter → X → ℝ) (wave : Letter → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let B := U.rescaledModes (fun _ => -1)
    B.observedGram B φ wave e y u v = U.observedGram U φ wave e y u v := by
  intro B
  let x := e.symm y
  let a := inverseChartTangent e y u
  let b := inverseChartTangent e y v
  have sign (F : M → PacketTarget) (sf : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ F) :
      inducedMetric (I:=IM) ((-1:ℝ) • F) x a b = inducedMetric (I:=IM) F x a b := by
    have vel : actualVelocity (I:=IM) ((-1:ℝ) • F) x =
        (-1:ℝ) • actualVelocity (I:=IM) F x :=
      const_smul_mfderiv (sf.mdifferentiable (by simp) x) (-1:ℝ)
    change inner ℝ (actualVelocity (I:=IM) ((-1:ℝ) • F) x a)
      (actualVelocity (I:=IM) ((-1:ℝ) • F) x b) =
      inner ℝ (actualVelocity (I:=IM) F x a) (actualVelocity (I:=IM) F x b)
    rw [vel]
    simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    ring
  have neutral : B.weight.mean = U.weight.mean := zero.symm
  rw [registered_observed_real_fields B named,registered_observed_real_fields U named,neutral]
  apply congrArg (fun d : ℝ => chartTensorField e (inducedMetric (I:=IM) U.weight.mean) y u v + d)
  simp only [registeredRealFieldGram,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let G := fun F : M → PacketTarget => inducedMetric (I:=IM) F x a b
  change (1/2:ℝ) * (G ((-1:ℝ) • U.weight.realField i) + G ((-1:ℝ) • U.weight.imagField i)) =
    (1/2:ℝ) * (G (U.weight.realField i) + G (U.weight.imagField i))
  dsimp only [G]
  rw [sign _ (U.weight.realSmooth i),sign _ (smooth i)]

#print axioms registered_mirror_signed_gram

/-- One full original diagonal remains, independently of both the old
and the newly installed phases and wavelengths. -/
theorem registered_mirror_gram (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField j))
    (named : U.label = sampledPrimaryLabel)
    (φ ψ : Letter → X → ℝ) (wave later : Letter → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let W := registeredMirrorWeight U
    W.observedGram W φ wave e y u v = U.observedGram U ψ later e y u v := by
  intro W
  let V := registeredMirrorPair U
  let A := registered_band_weight V
  let I := Σ t : Fin 2, Fin (V t).weight.count
  let decode : Fin A.weight.count ≃ I := (Fintype.equivFin I).symm
  let g := fun T : Weight => T.observedGram T φ wave e y u v
  have both := registered_mirror_zero U zero
  have regular := registered_mirror_smooth U smooth
  have neutral : A.weight.mean = 0 := by
    change (V 0).weight.mean + (V 1).weight.mean = 0
    rw [both 0,both 1,zero_add]
  have factor : g W = (1/2:ℝ) * g A :=
    registered_rescaled_diagonal A neutral
      (fun j => regular (decode j).1 (decode j).2) rfl (1/2) (by norm_num) φ wave e y u v
  have sum : g A = ∑ t, g (V t) :=
    registered_joined_diagonal V both regular (registered_mirror_named U named) φ wave e y u v
  have pos : g (V 0) = g U := rfl
  have neg : g (V 1) = g U := registered_mirror_signed_gram U zero smooth named φ wave e y u v
  calc
    _ = g U := by
      change g W = g U
      rw [factor,sum,Fin.sum_univ_two,pos,neg]
      ring
    _ = _ := by
      dsimp only [g]
      rw [registered_observed_real_fields U named φ wave,registered_observed_real_fields U named ψ later]

#print axioms registered_mirror_gram

/-- Adding a common neutral field to the two registers preserves the
comparison. There is only one copy of its induced metric on either side. -/
theorem registered_mirror_first_shift (T : Site) (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField j))
    (named : U.label = sampledPrimaryLabel) (P : QuarticMeanField n M)
    (V Z : Weight) (o : L) (u v y : X) :
    (mixedChartLift T (registeredWithMean (registeredMirrorWeight U) P) V Z
      (0:Fin 2).castSucc).formalMean o (T.chart o) u v y =
    (mixedChartLift T (registeredWithMean U P) V Z
      (0:Fin 2).castSucc).formalMean o (T.chart o) u v y := by
  rw [registered_first_mean_shift T (registeredMirrorWeight U) rfl rfl,
    registered_first_mean_shift T U zero named]
  refine congrArg (fun d : ℝ => d -
    chartTensorField (T.chart o) (inducedMetric (I:=IM) P.field) y u v) ?_
  exact congrArg (fun d : ℝ => quarticPacketComponent (T.chart o) u v T.demand.val y - d)
    (registered_mirror_gram U zero smooth named (T.phase o) (T.phase o)
      (T.wavelength o) (T.wavelength o) (T.chart o) y u v)

#print axioms registered_mirror_first_shift

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}

/-- Keep the original finite list, continuum and both error prices.
Only the equality of the actual first reading is needed. In particular,
the old receipt may have been bought with different material phases. -/
def registeredMirrorFirstData (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel)
    (old : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost U U U (0:Fin 2).castSucc)
    (φ : Letter → M → ℝ) (ω : Letter → ℝ) (V Z : Weight) :
    MaterialGridMeanData (q:=q) j β basis site φ ω r m rates cost
      (registeredMirrorWeight U) V Z (0:Fin 2).castSucc := by
  let T := site.withMaterialPhases φ ω
  let A := site.withMaterialPhases phase wave
  refine ⟨old.count,old.summands,old.value,old.error,old.movement,?_,
    old.paidPosition,old.paidError,old.jets⟩
  intro o z hz k hk u v
  obtain ⟨O,read,f,c,d,op,mem,active,price,left,right⟩ := old.remaining o z hz k hk u v
  refine ⟨O,read,f,c,d,op,mem,active,price,?_,right⟩
  have same : (fun y =>
      (mixedChartLift T (registeredMirrorWeight U) V Z (0:Fin 2).castSucc).formalMean
        o (T.chart o) u v y - f y) =
      (fun y => (mixedChartLift A U U U (0:Fin 2).castSucc).formalMean
        o (A.chart o) u v y - f y) := by
    funext y
    exact congrArg (fun d : ℝ => quarticPacketComponent (site.chart o) u v site.demand.val y - d - f y)
      (registered_mirror_gram U zero smooth named (T.phase o) (A.phase o)
        (T.wavelength o) (A.wavelength o) (site.chart o) y u v)
  change Nonempty (QuarticComponentJet (fun y =>
    (mixedChartLift T (registeredMirrorWeight U) V Z (0:Fin 2).castSucc).formalMean
      o (T.chart o) u v y - f y) z k T.δ c)
  rw [same]
  exact left

#print axioms registeredMirrorFirstData

theorem registered_mirror_first (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel)
    (paid : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost
      U U U (0:Fin 2).castSucc)) (V Z : Weight) :
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost
      (registeredMirrorWeight U) V Z (0:Fin 2).castSucc) := by
  obtain ⟨old⟩ := paid
  exact ⟨registeredMirrorFirstData U zero smooth named old phase wave V Z⟩

#print axioms registered_mirror_first

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}

/-- The stored positions supply the imaginary smoothness, including
the selected real sheet gains and all repeated angular occurrences. -/
theorem registered_mirror_lattice_smooth
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (applied : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ) :
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied waves,sampledPrimaryLabel⟩
    ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i) := by
  intro U
  let B := Σ a : (Σ i : I, Fin (points i)), Fin 1 × Fin (atoms a.1 a.2).count
  let decode : Fin U.weight.count ≃ B := (Fintype.equivFin B).symm
  intro i
  let a := decode i
  exact ((atoms a.1.1 a.1.2).positions (applied a.1.1 a.1.2)).imagSmooth a.2.2

#print axioms registered_mirror_lattice_smooth

/-- The two-unit receipt from the elected lattice supplies both books.
The mirrored first data use the very same summands, at arbitrary later
weights and arbitrary installed phases. -/
theorem registered_mirror_lattice_first
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (applied : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (budget : 3 ≤ (cost.meanError 0:ℝ)) :
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied waves,sampledPrimaryLabel⟩
    (∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ),
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ ω r m rates
        (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) →
    ∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ) (V Z : Weight),
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ ω r m rates
        (registeredFirstMeanShare cost 2) (registeredMirrorWeight U) V Z (0:Fin 2).castSucc) ∧
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ ω r m rates
        cost (registeredMirrorWeight U) V Z (0:Fin 2).castSucc) := by
  intro U tight φ ω V Z
  have reserved := registered_mirror_first U rfl
    (registered_mirror_lattice_smooth atoms applied waves) rfl (tight φ ω) V Z
  exact ⟨reserved,registered_first_mean_forget_share (q:=q) (raw:=cost) (portion:=2)
    (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans budget) reserved⟩

#print axioms registered_mirror_lattice_first

end RegisteredMirrorMean


section RegisteredMirrorReceipts

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 42000000

/-- A single elected primary and its two first-mean budgets. The physical
zero is recorded explicitly, so later cross terms must still be purchased. -/
def RegisteredMirrorFirst (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U : Weight) : Prop :=
  let W := registeredMirrorWeight U
  let installed := site.withMaterialPhases phase wave
  W.weight.field = 0 ∧ W.label = sampledPrimaryLabel ∧
  (∀ i : Fin U.weight.count, ∃ j₀ j₁ : Fin W.weight.count, W.label j₀ ≠ W.label j₁ ∧
    W.weight.wavelength j₀ = U.weight.wavelength i ∧ W.weight.wavelength j₁ = U.weight.wavelength i) ∧
  (∀ (φ ψ : Letter → X → ℝ) (ω ω' : Letter → ℝ) (e : OpenPartialHomeomorph M X) (y u v : X),
    W.observedGram W φ ω e y u v = U.observedGram U ψ ω' e y u v) ∧
  (∃ P : PrimaryFeedbackComponents installed grade (1/2) 0, P.selected = W ∧
    ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
  (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
    ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧

  ∀ V Z : Weight,
    Nonempty (MaterialGridMeanData (q:=q) j dual basis site phase wave stage grade rates
      (registeredFirstMeanShare cost 2) W V Z (0:Fin 2).castSucc) ∧
    Nonempty (MaterialGridMeanData (q:=q) j dual basis site phase wave stage grade rates
      cost W V Z (0:Fin 2).castSucc)

theorem registered_mirror_acquire
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (applied : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ a : (Σ i : I, Fin (points i)), Fin (atoms a.1 a.2).count) → ℝ)
    (budget : 3 ≤ (cost.meanError 0:ℝ)) :
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied waves,sampledPrimaryLabel⟩
    (∀ o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site U grade o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) →
    (∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ), Nonempty (MaterialGridMeanData (q:=q)
       j dual basis site φ ω stage grade rates (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) →

    ∀ (phase : Letter → M → ℝ) (wave : Letter → ℝ),
      RegisteredMirrorFirst (q:=q) j dual basis site phase wave stage grade rates cost U := by
  intro U move tight phase wave
  have pos := registered_mirror_primary site U rfl grade phase wave move
  exact ⟨pos.1,pos.2.1,registered_mirror_occurrences U,
    registered_mirror_gram U rfl (registered_mirror_lattice_smooth atoms applied waves) rfl,
    pos.2.2,registered_mirror_normalized_primary site U rfl grade phase wave move,
    registered_mirror_lattice_first (q:=q) (cost:=cost) atoms applied waves budget tight phase wave⟩

#print axioms registered_mirror_acquire

end RegisteredMirrorReceipts


section RegisteredMirrorVelocity

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
set_option maxHeartbeats 125000000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 4096

/-- Reserve half of the coefficient, leaving every loss unchanged. -/
def registeredSplitHalf (rate : ForcingSeedRate) : ForcingSeedRate :=
  ⟨rate.coefficient / 2, rate.loss⟩

theorem registered_split_half_twice (rate : ForcingSeedRate) :
    (registeredSplitHalf rate).times (ForcingSeedRate.fixed 2) = rate := by
  cases rate
  simp [registeredSplitHalf,ForcingSeedRate.times,ForcingSeedRate.fixed,
    div_mul_cancel₀ _ (by norm_num : (2:ℝ≥0) ≠ 0)]

#print axioms registered_split_half_twice

/-- Reuse the physical cover of the very same gain. The uninflated count
pays for two disjoint lists of names. The phase, wave, and room of each
new name are read back from the original material. -/
theorem ReachedGaussianPartition.registered_pairwise_velocity [DecidableEq L]
    {site : Site} {owner : M → L} {r : ℝ}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {H : L → Type*} {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    (R : ∀ p : M, OriginalSpatialSiteRoom (h:=h) site (owner p) tensor metric
      (laws (owner p)) (bodies (owner p)) r p) (E₀ : ReachedGaussianPartition R)
    (U : Weight) (named : U.label = sampledPrimaryLabel) (zero : U.weight.mean = 0)
    (smooth : ∀ a, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField a))
    (src prior : Fin U.weight.count → FixedGaussianMaterial site)
    (geo : Fin U.weight.count → L × X × StrongDual ℝ X)
    (groups : Fin U.weight.count → ↥E₀.labels)
    (other : Letter → M → ℝ) (later : Letter → ℝ) (d : Pos)
    (old : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (held : E₀.ChargedBufferedLayout R old src geo groups)
    (Q : MixedPrimaryCover site U) (layout : E₀.ChargedBufferedLayout R Q prior geo groups)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 0 < n) (m cap sheets slots : ℕ) (base : NativeGridSeedCosts)
    (dim : ℕ) (power : Pos) (pre : ℝ) (mass intensity shape freq : ℝ≥0) :
    let depth := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackOrder m depth
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
    let chart := returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N
    let raw := registeredPrimaryWidthRate count (mass*intensity) shape freq chart N N
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom
      (atlas:=site.atlas) ⟨site.window,site.closed,site.inside⟩ stage m
      (registeredCoarseCount n cap M L sheets) slots base dim power pre mass intensity shape freq)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    Q.countRate = count.coefficient →
    Q.loss = count.loss*⟨par.β,par.beta_pos.le⟩ →
    (∀ o z, z ∈ site.obs o →
      (site.withMaterialPhases (chargedPhaseRegister src other)
        (chargedWaveRegister U.weight.count d later)).observedVelocityWindow
        U o N v raw (par.β+par.η) 0 z) →
    ∀ D : Fin 2 → Weight,
    (∀ t, D t = U ∨ ∃ s : ℝ, |s| ≤ 1 ∧ D t = U.rescaledModes (fun _ => s)) →
    let valid := fun W : Weight =>
      fun key : Fin W.weight.count → Fin U.weight.count =>
        let phase₁ := chargedPhaseRegister (site:=site) (src ∘ key) other
        let wave₁ := chargedWaveRegister W.weight.count d later
        let live := site.withMaterialPhases phase₁ wave₁
        (∀ a : Fin W.weight.count, phase₁ (Sum.inl a.val) = chargedPhaseRegister src other (Sum.inl (key a).val) ∧
          wave₁ (Sum.inl a.val) = chargedWaveRegister U.weight.count d later (Sum.inl (key a).val)) ∧
        ∃ P : MixedPrimaryCover live W,
          E₀.ChargedBufferedLayout R P (src ∘ key) (geo ∘ key) (groups ∘ key) ∧
          (∀ a, P.body a = Q.body (key a)) ∧
          P.countRate = cost.primaryCount.coefficient ∧
          (P.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
          ∀ j : Fin 3, ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
            ∀ o z, z ∈ site.obs o →
            let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr
              (Real.rpow_pos_of_pos site.positive _)⟩
            live.observedVelocityWindow W o (quarticFeedbackSourceOrder m depth j) w
              cost.primary (par.β+par.η) 0 z
    let combined := registered_band_weight D
    let combinedSlots := Σ t : Fin 2, Fin (D t).weight.count
    let decode : Fin combined.weight.count ≃ combinedSlots := (Fintype.equivFin combinedSlots).symm
    (∃ key, valid combined key) ∧
    (∃ key, valid (combined.rescaledModes (fun _ => Real.sqrt (1/2:ℝ))) key) ∧
    ∃ key : Fin combined.weight.count → Fin U.weight.count,
      (∀ l, (key l).val = (decode l).2.val) ∧ valid combined key ∧
      (2 ≤ n → ∀ o z, z ∈ site.obs o →
        (site.withMaterialPhases (chargedPhaseRegister (site:=site) (src ∘ key) other)
          (chargedWaveRegister combined.weight.count d later)).observedVelocityWindow combined o N v
            (registeredSplitHalf cost.primary) (par.β+par.η) 0 z) := by
  classical
  intro depth N count chart raw cost v amount loss speeds D pair valid A I read
  let phase := chargedPhaseRegister src other
  let wave := chargedWaveRegister U.weight.count d later
  let original := site.withMaterialPhases phase wave
  let originalCover : MixedPrimaryCover original U :=
    ⟨Q.source,Q.body,Q.primary,Q.closed,Q.realBody,Q.imagBody,Q.label,Q.countRate,Q.loss,Q.count⟩
  have keep : E₀.ChargedBufferedLayout R originalCover src geo groups := by
    constructor
    · intro a
      have hbody : (prior a).body = (src a).body :=
        (layout.2 a).2.1.trans (held.2 a).2.1.symm
      exact ⟨(layout.1 a).1,(held.2 a).1.trans ((layout.2 a).1.symm.trans (layout.1 a).2.1),
        (held.1 a).2.2.1,(held.1 a).2.2.2.1,by rw [← hbody]; exact (layout.1 a).2.2.2.2⟩
    intro a
    refine ⟨(held.2 a).1,(held.2 a).2.1,?_⟩
    change (site.chart (src a).source).symm '' Q.body a ⊆ _
    rw [(held.2 a).1,← (layout.2 a).1]
    exact (layout.2 a).2.2
  have size (t : Fin 2) : (D t).weight.count = U.weight.count := by
    rcases pair t with ht | ⟨s,_,ht⟩ <;> rw [ht] <;> rfl
  have tagged (t : Fin 2) : (D t).label = sampledPrimaryLabel := by
    rcases pair t with ht | ⟨s,_,ht⟩ <;> rw [ht] <;> exact named
  have zeroD (t : Fin 2) : (D t).weight.mean = 0 := by
    rcases pair t with ht | ⟨s,_,ht⟩
    · rw [ht]
      exact zero
    · rw [ht] <;> rfl
  have smoothD (t : Fin 2) :
      ∀ a, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((D t).weight.imagField a) := by
    rcases pair t with ht | ⟨s,_,ht⟩
    · rw [ht]
      exact smooth
    · rw [ht]
      exact fun a => contMDiff_const_rescale _ (smooth a) s
  have per (t : Fin 2) :
      ∀ same : (D t).weight.count = U.weight.count,
      let key := Fin.cast same
      let live := site.withMaterialPhases (chargedPhaseRegister (site:=site) (src ∘ key) other)
        (chargedWaveRegister (D t).weight.count d later)
      ∃ P : MixedPrimaryCover live (D t),
        P.countRate = count.coefficient ∧ P.loss = count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R P (src ∘ key) (geo ∘ key) (groups ∘ key) ∧
        (∀ a, P.body a = Q.body (key a)) ∧
        ∀ o z, z ∈ site.obs o → live.observedVelocityWindow (D t) o N v raw (par.β+par.η) 0 z := by
    rcases pair t with ht | ⟨s,hs,ht⟩
    · rw [ht]
      intro same
      exact ⟨originalCover,amount,loss,keep,fun _ => rfl,speeds⟩
    · rw [ht]
      intro same
      refine ⟨originalCover.rescaledModes (fun _ => s),amount,loss,keep,fun _ => rfl,?_⟩
      intro o z hz
      exact MixedPhysicalSite.observedVelocityWindow_rescaledModes (fun _ => s)
        (fun _ => hs) smooth (speeds o z hz)
  let back := fun t => Fin.cast (size t)
  let originals := fun t => src ∘ back t
  let geom := fun t => geo ∘ back t
  let rooms := fun t => groups ∘ back t
  let phases := fun t => chargedPhaseRegister (site:=site) (originals t) other
  let waves := fun t => chargedWaveRegister (D t).weight.count d later
  let covers := fun t => (per t (size t)).choose
  have each (t : Fin 2) := (per t (size t)).choose_spec
  let key := fun a => back (read a).1 (read a).2
  let phase₁ := chargedPhaseRegister (site:=site) (src ∘ key) other
  let wave₁ := chargedWaveRegister A.weight.count d later
  let live := site.withMaterialPhases phase₁ wave₁
  have letters (a : Fin A.weight.count) :
      phase₁ (Sum.inl a.val) = chargedPhaseRegister src other (Sum.inl (key a).val) ∧
      wave₁ (Sum.inl a.val) = chargedWaveRegister U.weight.count d later (Sum.inl (key a).val) := by
    simp [phase₁,wave₁,chargedPhaseRegister,chargedWaveRegister,a.isLt,(key a).isLt]
  obtain ⟨P,sourceEq,bodyEq,paid,spent,marked⟩ :=
    registered_band_cover R E₀ D originals geom rooms phases waves covers
      count.coefficient (count.loss*⟨par.β,par.beta_pos.le⟩)
      (fun t => ⟨(each t).1,(each t).2.1,(each t).2.2.1⟩) phase₁ wave₁
  have factor : 2*count.coefficient ≤ cost.primaryCount.coefficient :=
    registered_native_count_factor (M:=M) (L:=L) hn cap sheets slots
  have lossBound : count.loss ≤ cost.primaryCount.loss := by
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  let loss₁ : ℝ≥0 := cost.primaryCount.loss*⟨par.β+par.η,add_nonneg par.beta_pos.le par.eta_pos.le⟩
  have more : (P.loss:ℝ) ≤ (loss₁:ℝ) := by
    rw [spent,NNReal.coe_mul]
    exact mul_le_mul (show (count.loss:ℝ) ≤ cost.primaryCount.loss from lossBound)
      (le_add_of_nonneg_right par.eta_pos.le) par.beta_pos.le cost.primaryCount.loss.property
  let finalCover : MixedPrimaryCover live A :=
    { P with
      countRate := cost.primaryCount.coefficient
      loss := loss₁
      count := fun o z hz => (P.count o z hz).trans
        (mul_le_mul (by rw [paid]; exact_mod_cast factor)
          (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg more))
          (Real.rpow_nonneg site.positive.le _) cost.primaryCount.coefficient.property) }
  have sameBody (a : Fin A.weight.count) : P.body a = Q.body (key a) := by
    rw [bodyEq]
    exact (each (read a).1).2.2.2.1 (read a).2
  let ledger := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
  have fits : chart ≤ ledger := by
    have same : quarticFeedbackSourceOrder m depth 0 = N := (quarticFeedbackSourceOrder_values m depth).1
    dsimp only [chart]
    rw [← same]
    exact returnedVelocityAtlasBudget_covers site m depth 0
  have allowance (doubler : ℝ≥0) (limit : doubler*count.coefficient ≤ cost.primaryCount.coefficient) :
      doubler*raw.coefficient ≤ cost.primary.coefficient := by
    let unit := (mass*intensity)*shape*(1+(2:ℝ≥0)^N*freq)
    change doubler*(count.coefficient*(chart*unit)) ≤ cost.primaryCount.coefficient*(ledger*unit)
    rw [← mul_assoc]
    exact mul_le_mul limit (mul_le_mul_of_nonneg_right fits (zero_le _)) (zero_le _) (zero_le _)
  have growth : raw.loss ≤ cost.primary.loss := add_le_add lossBound (le_refl (N:ℝ≥0))
  have fullAt (fee : ForcingSeedRate) (bits : 2*raw.coefficient ≤ fee.coefficient)
      (expo : raw.loss ≤ fee.loss) (o : L) (z : X) (hz : z ∈ site.obs o) :
      live.observedVelocityWindow A o N v fee (par.β+par.η) 0 z := by
    have joined := registered_joined_at_rate site D other waves originals geom covers
      (fun t => (each t).2.2.1.1) tagged zeroD
      o z N v raw (par.β+par.η) 0 fee (add_nonneg par.beta_pos.le par.eta_pos.le)
      le_rfl bits expo (fun t => (each t).2.2.2.2 o z hz) (src ∘ key) wave₁ P marked.1 (by
        intro a
        simp only [wave₁,waves,chargedWaveRegister,if_pos a.isLt,if_pos (read a).2.isLt])
    rw [add_zero] at joined
    exact joined
  have full := fullAt cost.primary (allowance 2 factor) growth
  have low (j : Fin 3) (y : ℝ) (hy : y = blockExponent stage ∨ y = blockExponent stage+2*par.β)
      (o : L) (z : X) (hz : z ∈ site.obs o) :
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr
        (Real.rpow_pos_of_pos site.positive _)⟩
      live.observedVelocityWindow A o (quarticFeedbackSourceOrder m depth j) w
        cost.primary (par.β+par.η) 0 z := by
    intro w
    have le : blockExponent stage ≤ y := by rcases hy with rfl | rfl <;> linarith [par.beta_pos]
    exact registered_velocity_window_lower live A (full o z hz) (quarticFeedbackSourceOrder_le m depth j)
      (Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small le))
  have imag (a : Fin A.weight.count) : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (A.weight.imagField a) :=
    smoothD (read a).1 (read a).2
  let half := fun _ : Fin A.weight.count => Real.sqrt (1/2:ℝ)
  have paidPair : valid A key := ⟨letters,finalCover,marked,sameBody,rfl,rfl,low⟩
  refine ⟨⟨key,paidPair⟩,⟨key,letters,finalCover.rescaledModes half,marked,sameBody,rfl,rfl,?_⟩,
    key,fun _ => rfl,paidPair,?_⟩
  swap
  · intro big
    have spare : (2:ℝ≥0)^n*count.coefficient ≤ cost.primaryCount.coefficient :=
      registered_window_actual_count (M:=M) (L:=L) (n:=n) cap sheets slots
    have four : (4:ℝ≥0) ≤ 2^n := by
      calc
        (4:ℝ≥0) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) big
    have capacity := allowance 4 ((mul_le_mul_of_nonneg_right four (zero_le _)).trans spare)
    have bits : 2*raw.coefficient ≤ (registeredSplitHalf cost.primary).coefficient := by
      change 2*raw.coefficient ≤ cost.primary.coefficient/2
      rw [le_div_iff₀ (by norm_num : (0:ℝ≥0) < 2)]
      exact (show 2*raw.coefficient*2 = 4*raw.coefficient by ring).le.trans capacity
    exact fullAt (registeredSplitHalf cost.primary) bits growth
  intro j y hy o z hz w
  have small (a : Fin A.weight.count) : |half a| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ half a from Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq Real.sqrt_one
  exact MixedPhysicalSite.observedVelocityWindow_rescaledModes half small imag (low j y hy o z hz)

#print axioms ReachedGaussianPartition.registered_pairwise_velocity

theorem registered_mirror_pair_units (U : Weight) :
    ∀ t, registeredMirrorPair U t = U ∨
      ∃ s : ℝ, |s| ≤ 1 ∧ registeredMirrorPair U t = U.rescaledModes (fun _ => s) := by
  intro t
  by_cases ht : t = 0
  · exact Or.inl (by simp [registeredMirrorPair,ht])
  · exact Or.inr ⟨-1,by norm_num,by simp [registeredMirrorPair,ht]⟩

#print axioms registered_mirror_pair_units

end RegisteredMirrorVelocity

section RegisteredTilt

set_option maxHeartbeats 48000000

/-- Independent amplitudes on the two copies. The first physical field
need not vanish, while the total diagonal can be kept fixed. -/
def registeredTiltPair (U : Weight) (a b : ℝ) : Fin 2 → Weight :=
  fun t => U.rescaledModes (fun _ => if t = 0 then a else b)

def registeredTiltWeight (U : Weight) (a b : ℝ) : Weight :=
  registered_band_weight (registeredTiltPair U a b)

theorem registered_tilt_zero (U : Weight) (a b : ℝ) :
    ∀ t, (registeredTiltPair U a b t).weight.mean = 0 := fun _ => rfl

theorem registered_tilt_named (U : Weight) (named : U.label = sampledPrimaryLabel) (a b : ℝ) :
    ∀ t, (registeredTiltPair U a b t).label = sampledPrimaryLabel := fun _ => named

theorem registered_tilt_smooth (U : Weight)
    (smooth : ∀ l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField l)) (a b : ℝ) :
    ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((registeredTiltPair U a b t).weight.imagField l) :=
  fun t l => contMDiff_const_rescale _ (smooth l) (if t = 0 then a else b)

theorem registered_tilt_field (U : Weight) (zero : U.weight.mean = 0) (a b : ℝ) :
    (registeredTiltWeight U a b).weight.field = (a+b) • U.weight.field := by
  have rescale (s : ℝ) : (U.rescaledModes (fun _ => s)).weight.field = s • U.weight.field := by
    change (0 : M → PacketTarget) + (∑ i, s • U.weight.realField i) =
      s • (U.weight.mean + ∑ i, U.weight.realField i)
    simp only [zero,zero_add,Finset.smul_sum]

  unfold registeredTiltWeight
  rw [registered_band_weight_field,add_smul]
  simp only [registeredTiltPair,if_pos rfl,if_neg (by decide : (1:Fin 2) ≠ 0),rescale]

#print axioms registered_tilt_field

/-- Every physical amplitude from zero to the original one occurs at
exactly the original diagonal energy. -/
theorem registered_tilt_circle (t : ℝ) (ht : 0 ≤ t) (small : t ≤ 1) :
    let a := (t + Real.sqrt (2-t^2))/2
    let b := (t - Real.sqrt (2-t^2))/2
    a+b = t ∧ a^2+b^2 = 1 ∧ 0 ≤ a ∧ b ≤ 0 ∧ a ≤ 1 ∧ -1 ≤ b ∧
      (|a|+|b|)* (Real.sqrt (1/2:ℝ)/2) ≤ 1/2 := by
  intro a b
  have sq := Real.sq_sqrt (by nlinarith : 0 ≤ 2-t^2)
  have nn := Real.sqrt_nonneg (2-t^2)
  have low : t ≤ Real.sqrt (2-t^2) := by nlinarith
  have unit : a^2+b^2 = 1 := by dsimp only [a,b]; nlinarith only [sq]
  have ha : 0 ≤ a := by dsimp only [a]; linarith only [ht,nn]
  have hb : b ≤ 0 := by dsimp only [b]; linarith only [low]
  refine ⟨by dsimp only [a,b]; ring,unit,ha,hb,by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a],?_⟩
  rw [abs_of_nonneg ha,abs_of_nonpos hb]
  have cost : (a + -b)^2 ≤ 2 := by nlinarith only [unit,sq_nonneg (a+b)]

  have sm : ((a + -b)*Real.sqrt (1/2:ℝ))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [cost]
  nlinarith only [sm,sq_nonneg ((a + -b)*Real.sqrt (1/2:ℝ)-1)]

#print axioms registered_tilt_circle

theorem registered_tilt_position (site : Site) (U : Weight) (a b : ℝ)
    (cap : (|a|+|b|)*(Real.sqrt (1/2:ℝ)/2) ≤ 1/2)
    (m : ℕ) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (move : ∀ o z, z ∈ site.obs o →
      (∑ i, registeredPrimaryPositionPrice site U m o z i) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) :
    let W := registeredTiltWeight U a b
    let installed := site.withMaterialPhases phase wave
    ∀ o z, z ∈ site.obs o →
      (∑ i, registeredPrimaryPositionPrice installed W m o z i) ≤
        (1/2:ℝ)*site.amplitude^(-1/40:ℝ) := by
  intro W installed o z hz
  let D := registeredTiltPair U a b
  let r := fun t : Fin 2 => if t = 0 then a else b
  let I := Σ t : Fin 2, Fin (D t).weight.count
  let dec : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
  let charge := fun j => registeredPrimaryPositionPrice site U m o z j
  let fee := fun p : I => |r p.1| * charge p.2

  have atSlot (i : Fin W.weight.count) :
      registeredPrimaryPositionPrice installed W m o z i ≤ fee (dec i) := by
    let j : Fin U.weight.count := (dec i).2
    let s := r (dec i).1
    have e : W.weight.realField i = s • U.weight.realField j := rfl
    have atlas := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have hit : z ∈ (site.chart o).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
    have paid := nativePacketBound_nonnegative_smul (U.weight.realSmooth j) atlas hit (abs_nonneg s)
      ((registered_primary_position_price_le site U m o z j _).mp le_rfl)
    apply (registered_primary_position_price_le installed W m o z i _).mpr
    rw [e]
    rcases le_total 0 s with pos | neg
    · rw [show s • U.weight.realField j = |s| • U.weight.realField j by rw [abs_of_nonneg pos]]
      exact paid
    rw [show s • U.weight.realField j = -(|s| • U.weight.realField j) by
      rw [abs_of_nonpos neg,neg_smul,neg_neg]]
    exact paid.registered_neg hit
  calc
    _ ≤ ∑ i, fee (dec i) := Finset.sum_le_sum fun i _ => atSlot i
    _ = ∑ p, fee p := dec.sum_comp fee
    _ = (|a|+|b|)*(∑ j, charge j) := by
      rw [Fintype.sum_sigma,Fin.sum_univ_two]
      simp only [fee,r,if_pos rfl,if_neg (by decide : (1:Fin 2) ≠ 0),add_mul,Finset.mul_sum]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (move o z hz) (add_nonneg (abs_nonneg a) (abs_nonneg b))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg site.positive.le _)

#print axioms registered_tilt_position


/-- The cost belongs to the actual aggregate, after taking the signed
sum. There is no angular summation outside the derivative norm. -/
def registeredTiltCharge (site : Site) (U : Weight) (m : ℕ) : ℝ :=
  let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let T := linearStrain (I:=IM) site.σ site.reference U.weight.field
  sSup (insert 0 {p : ℝ | ∃ o, p = registeredWindowCost m d (site.obs o)
    (chartTensorField (site.chart o) T)})

theorem registered_tilt_charge (site : Site) (U : Weight) (m : ℕ) (C : ℝ) :
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let T := linearStrain (I:=IM) site.σ site.reference U.weight.field
    registeredTiltCharge site U m ≤ C ↔
      0 ≤ C ∧ ∀ o, ForcingJet m δ (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) T) C := by
  classical
  intro δ T
  let quote := fun o => registeredWindowCost m δ (site.obs o) (chartTensorField (site.chart o) T)
  let D := insert 0 {p : ℝ | ∃ o, p = quote o}
  have smooth : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ U.weight.field :=
    U.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=U.weight.realField)
      (fun j _ => U.weight.realSmooth j))
  have paid (o : L) :
      ForcingJet m δ (site.chart o).target (site.obs o) (chartTensorField (site.chart o) T) (quote o) ∧
      ∀ K : ℝ, ForcingJet m δ (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) T) K → quote o ≤ K := by

    let e := site.chart o
    have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have cp : IsCompact (site.obs o) :=
      nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale
    have sub : site.obs o ⊆ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale
    apply registered_window_jet m δ _ _ _ cp e.open_target sub
    change ContDiffOn ℝ ∞ (chartTensorField e
      (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference U.weight.field)) e.target
    rw [chartTensorField_smul]
    exact (chartTensorField_metricCrossTerm_contDiffOn e atlas _ _ site.smooth smooth).const_smul _
  have nn (o : L) : 0 ≤ quote o := (paid o).1.budget.2.1
  have bounded : BddAbove D := by
    refine ⟨∑ o, quote o,?_⟩
    intro p hp
    rcases hp with rfl | ⟨o,rfl⟩
    · exact Finset.sum_nonneg fun o _ => nn o
    exact Finset.single_le_sum (fun o _ => nn o) (Finset.mem_univ o)
  have zero : (0:ℝ) ∈ D := Set.mem_insert _ _
  change sSup D ≤ C ↔ _
  constructor
  · intro bound
    refine ⟨(le_csSup bounded zero).trans bound,fun o => (paid o).1.increase ?_⟩
    exact (le_csSup bounded (show quote o ∈ D from Or.inr ⟨o,rfl⟩)).trans bound
  rintro ⟨pos,ok⟩
  apply csSup_le ⟨0,zero⟩
  intro p hp
  rcases hp with rfl | ⟨o,rfl⟩
  · exact pos
  exact (paid o).2 C (ok o)

#print axioms registered_tilt_charge


theorem registered_tilt_tests (site : Site) (U : Weight) (m : ℕ) (C : ℝ) (pos : 0 ≤ C) :
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let T := linearStrain (I:=IM) site.σ site.reference U.weight.field
    registeredTiltCharge site U m ≤ C ↔
      ∀ o z, z ∈ site.obs o → ∀ u v : X,
        ForcingJet m δ (site.chart o).target {z}
          (fun y => chartTensorField (site.chart o) T y u v) (C*(‖u‖*‖v‖)) := by
  intro δ T
  have quote := (registered_tilt_charge site U m _).mp le_rfl
  rw [registered_tilt_charge]
  constructor
  · rintro ⟨_,ok⟩ o z hz u v
    have sub : site.obs o ⊆ (site.chart o).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale
    have jet := ForcingJet.bilinear_component (site.chart o).open_target sub (ok o) u v
    refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    exact jet.budget.2.2 k hk z hz
  intro slots
  refine ⟨pos,fun o => ⟨(quote.2 o).smooth,(quote.2 o).budget.1,pos,?_⟩⟩
  intro k hk z hz
  exact (registered_strain_tensor_jet site U o z hz pos (slots o z hz)).2 k hk z
    (Set.mem_singleton z)

#print axioms registered_tilt_tests


/-- Sharp homogeneity holds for the least aggregate charge. The zero
case uses the actual zero strain, without dividing by the amplitude. -/
theorem registered_tilt_scale_le (site : Site) (U W : Weight) (m : ℕ) (t : ℝ)
    (field : W.weight.field = t • U.weight.field) :
    registeredTiltCharge site W m ≤ |t| * registeredTiltCharge site U m := by
  let c := registeredTiltCharge site U m
  have n : 0 ≤ c := ((registered_tilt_charge site U m c).mp le_rfl).1
  have smooth : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ U.weight.field :=
    U.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=U.weight.realField)
      (fun j _ => U.weight.realSmooth j))
  apply (registered_tilt_tests site W m _ (mul_nonneg (abs_nonneg _) n)).mpr
  intro o z hz u v
  have hit : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ (site.chart o).target := singleton_subset_iff.mpr hit
  have jet := (registered_tilt_tests site U m c n).mp le_rfl o z hz u v
  have scaled := ForcingJet.scale (site.chart o).open_target sub t jet
  rw [← mul_assoc] at scaled
  apply ForcingJet.congr (site.chart o).open_target sub scaled
  intro y _
  rw [field]
  exact CriticalEmbedding.Endpoint.primary_strain_smul site.reference
    U.weight.field smooth site.σ t (site.chart o) u v y

#print axioms registered_tilt_scale_le

theorem registered_tilt_scale (site : Site) (U W : Weight) (m : ℕ) (t : ℝ)
    (field : W.weight.field = t • U.weight.field) :
    registeredTiltCharge site W m = |t| * registeredTiltCharge site U m := by

  refine le_antisymm (registered_tilt_scale_le site U W m t field) ?_
  by_cases h : t = 0
  · rw [h,abs_zero,zero_mul]
    exact ((registered_tilt_charge site W m _).mp le_rfl).1
  have back := registered_tilt_scale_le site W U m t⁻¹ (by rw [field,inv_smul_smul₀ h])
  exact (mul_le_mul_of_nonneg_left back (abs_nonneg t)).trans_eq
    (by rw [abs_inv,← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr h),one_mul])

#print axioms registered_tilt_scale

def registeredTiltLimit (site : Site) (U : Weight) (m : ℕ) : ℝ :=
  let C := registeredTiltCharge site U m
  if C = 0 then 1 else min 1 (site.amplitude^(13/8:ℝ)/C)

theorem registered_tilt_limit (site : Site) (U : Weight) (m : ℕ) :
    let r := registeredTiltLimit site U m
    0 < r ∧ r ≤ 1 ∧ ∀ t : ℝ, t ≤ r ↔
      t ≤ 1 ∧ t*registeredTiltCharge site U m ≤ site.amplitude^(13/8:ℝ) := by
  intro r
  have pos := Real.rpow_pos_of_pos site.positive (13/8:ℝ)
  let C := registeredTiltCharge site U m
  by_cases free : C = 0
  · have limit : r = 1 := if_pos free
    rw [limit]
    change 0 < (1:ℝ) ∧ 1 ≤ (1:ℝ) ∧ ∀ t : ℝ, t ≤ 1 ↔ t ≤ 1 ∧ t*C ≤ _
    simp [free,pos.le]
  have cp : 0 < C := lt_of_le_of_ne ((registered_tilt_charge site U m C).mp le_rfl).1
    (Ne.symm free)

  have limit : r = min 1 (site.amplitude^(13/8:ℝ)/C) := if_neg free
  rw [limit]
  exact ⟨lt_min zero_lt_one (div_pos pos cp),min_le_left _ _,
    fun t => le_min_iff.trans (and_congr Iff.rfl (le_div_iff₀ cp))⟩

#print axioms registered_tilt_limit

/-- At every allowed amplitude the first primary can be installed
with its own labels. Conversely, no alternative carrier table for this
selected weight can exceed the measured cap. -/
theorem registered_tilt_primary (site : Site) (U : Weight) (zero : U.weight.mean = 0)
    (m : ℕ) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (move : ∀ o z, z ∈ site.obs o →
      (∑ i, registeredPrimaryPositionPrice site U m o z i) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ))
    (t : ℝ) (ht : 0 ≤ t) (small : t ≤ 1) :
    let a := (t + Real.sqrt (2-t^2))/2
    let b := (t - Real.sqrt (2-t^2))/2
    let A := site.withMaterialPhases phase wave
    let W := registeredTiltWeight U a b
    ((∃ P : PrimaryFeedbackComponents A m 1 1, P.selected = W) →
      t ≤ registeredTiltLimit site U m) ∧
    (t ≤ registeredTiltLimit site U m →
      ∃ P : PrimaryFeedbackComponents A m 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable A P.selected o).phase) := by
  intro a b A W
  have h := registered_tilt_circle t ht small
  have nz : W.weight.mean = 0 := by
    change (0 : M → PacketTarget) + 0 = 0
    exact zero_add _

  have field : W.weight.field = t • U.weight.field := by
    exact (registered_tilt_field U zero a b).trans (congrArg (fun s : ℝ => s • U.weight.field) h.1)
  have cost : registeredTiltCharge site W m = t*registeredTiltCharge site U m :=
    (registered_tilt_scale site U W m t field).trans (by rw [abs_of_nonneg ht])
  have test := registered_tilt_tests site W m (1*site.amplitude^(13/8:ℝ))
    (mul_nonneg zero_le_one (Real.rpow_nonneg site.positive.le _))
  have limit := (registered_tilt_limit site U m).2.2 t
  constructor
  · intro ok
    have exactPrice := test.mpr ((registered_primary_selected_iff A W nz m 1 1).mp ok).2
    rw [cost,one_mul] at exactPrice
    exact limit.mpr ⟨small,exactPrice⟩
  intro affordable
  have slot := test.mp (by rw [cost,one_mul]; exact (limit.mp affordable).2)
  refine registered_primary_with_carrier_of_aggregate_strain A W nz m 1 1
    (fun _ => 1*site.amplitude^(13/8:ℝ)) ?_ ?_ (fun _ _ => le_rfl)
  · intro k hk o z hz u v
    have jet := slot o z hz u v
    exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
      fun j hj => jet.budget.2.2 j (hj.trans hk)⟩
  intro o z hz
  exact (registered_tilt_position site U a b h.2.2.2.2.2.2 m phase wave move o z hz).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg site.positive.le _))

#print axioms registered_tilt_primary

end RegisteredTilt


section RegisteredTiltMean
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
set_option maxHeartbeats 38000000
set_option backward.isDefEq.respectTransparency false

/-- The sign of a uniform scalar does not affect the Hermitian diagonal.
Compare the two real position tables before reading the old diagonal. -/
theorem registered_tilt_scaled_gram (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (c : ℝ)
    (φ : Letter → X → ℝ) (wave : Letter → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let A := U.rescaledModes (fun _ => c)
    A.observedGram A φ wave e y u v = c^2 * U.observedGram U φ wave e y u v := by
  intro A
  let s := Real.sqrt (c^2)
  let B := U.rescaledModes (fun _ => s)
  let x := e.symm y
  let z := inverseChartTangent e y u
  let w := inverseChartTangent e y v
  let G := fun F : M → PacketTarget => inducedMetric (I:=IM) F x z w
  have scale (F : M → PacketTarget) (sf : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ F) (r : ℝ) :
      G (r • F) = r^2 * G F := by
    have vel : actualVelocity (I:=IM) (r • F) x = r • actualVelocity (I:=IM) F x :=
      const_smul_mfderiv (sf.mdifferentiable (by simp) x) r
    change inner ℝ (actualVelocity (I:=IM) (r • F) x z) (actualVelocity (I:=IM) (r • F) x w) =
      r^2 * inner ℝ (actualVelocity (I:=IM) F x z) (actualVelocity (I:=IM) F x w)
    rw [vel]
    simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    ring
  have same (F : M → PacketTarget) (sf : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ F) :
      G (c • F) = G (s • F) := by
    rw [scale F sf c,scale F sf s,show s^2 = c^2 from Real.sq_sqrt (sq_nonneg c)]
  have diagonal : B.observedGram B φ wave e y u v = c^2 * U.observedGram U φ wave e y u v :=
    registered_rescaled_diagonal U zero smooth named (c^2) (sq_nonneg c) φ wave e y u v
  refine Eq.trans ?_ diagonal
  rw [registered_observed_real_fields A named,registered_observed_real_fields B named]
  apply congrArg (fun d : ℝ => chartTensorField e (inducedMetric (I:=IM) A.weight.mean) y u v + d)
  simp only [registeredRealFieldGram,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (1/2:ℝ) * (G (c • U.weight.realField i) + G (c • U.weight.imagField i)) =
    (1/2:ℝ) * (G (s • U.weight.realField i) + G (s • U.weight.imagField i))
  rw [same _ (U.weight.realSmooth i),same _ (smooth i)]

#print axioms registered_tilt_scaled_gram

/-- For any signed unit pair the two distinct integer alphabets retain
the full measured diagonal. The physical sum may be nonzero. -/
theorem registered_tilt_gram (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (a b : ℝ) (unit : a^2+b^2 = 1)
    (φ ψ : Letter → X → ℝ) (wave later : Letter → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let W := registeredTiltWeight U a b
    W.observedGram W φ wave e y u v = U.observedGram U ψ later e y u v := by
  intro W
  let V := registeredTiltPair U a b
  let g := fun T : Weight => T.observedGram T φ wave e y u v
  have joined : g W = ∑ t, g (V t) :=
    registered_joined_diagonal V (registered_tilt_zero U a b)
      (registered_tilt_smooth U smooth a b) (registered_tilt_named U named a b) φ wave e y u v
  have left : g (V 0) = a^2 * g U :=
    registered_tilt_scaled_gram U zero smooth named a φ wave e y u v
  have right : g (V 1) = b^2 * g U :=
    registered_tilt_scaled_gram U zero smooth named b φ wave e y u v
  calc
    _ = g U := by
      change g W = g U
      rw [joined,Fin.sum_univ_two,left,right,← add_mul,unit,one_mul]
    _ = _ := by
      dsimp only [g]
      rw [registered_observed_real_fields U named φ wave,registered_observed_real_fields U named ψ later]

#print axioms registered_tilt_gram

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}

/-- Transfer the purchased list and all its prices without enlarging
any comparison. The new installation is arbitrary. -/
def registeredTiltFirstData (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (a b : ℝ) (unit : a^2+b^2 = 1)
    (old : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost U U U (0:Fin 2).castSucc)
    (φ : Letter → M → ℝ) (ω : Letter → ℝ) (V Z : Weight) :
    MaterialGridMeanData (q:=q) j β basis site φ ω r m rates cost
      (registeredTiltWeight U a b) V Z (0:Fin 2).castSucc := by
  let T := site.withMaterialPhases φ ω
  let A := site.withMaterialPhases phase wave
  refine ⟨old.count,old.summands,old.value,old.error,old.movement,?_,
    old.paidPosition,old.paidError,old.jets⟩
  intro o z hz k hk u v
  obtain ⟨O,read,f,c,d,op,mem,active,price,left,right⟩ := old.remaining o z hz k hk u v
  refine ⟨O,read,f,c,d,op,mem,active,price,?_,right⟩
  have same : (fun y =>
      (mixedChartLift T (registeredTiltWeight U a b) V Z (0:Fin 2).castSucc).formalMean
        o (T.chart o) u v y - f y) =
      (fun y => (mixedChartLift A U U U (0:Fin 2).castSucc).formalMean
        o (A.chart o) u v y - f y) := by
    funext y
    exact congrArg (fun d : ℝ => quarticPacketComponent (site.chart o) u v site.demand.val y - d - f y)
      (registered_tilt_gram U zero smooth named a b unit (T.phase o) (A.phase o)
        (T.wavelength o) (A.wavelength o) (site.chart o) y u v)
  change Nonempty (QuarticComponentJet (fun y =>
    (mixedChartLift T (registeredTiltWeight U a b) V Z (0:Fin 2).castSucc).formalMean
      o (T.chart o) u v y - f y) z k T.δ c)
  rw [same]
  exact left

#print axioms registeredTiltFirstData

theorem registered_tilt_first (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (a b : ℝ) (unit : a^2+b^2 = 1)
    (paid : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost
      U U U (0:Fin 2).castSucc)) (V Z : Weight) :
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost
      (registeredTiltWeight U a b) V Z (0:Fin 2).castSucc) := by
  obtain ⟨old⟩ := paid
  exact ⟨registeredTiltFirstData U zero smooth named a b unit old phase wave V Z⟩

#print axioms registered_tilt_first

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}

theorem registered_tilt_lattice_first
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (applied : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ i : (Σ t : I, Fin (points t)), Fin (atoms i.1 i.2).count) → ℝ)
    (a b : ℝ) (unit : a^2+b^2 = 1) (budget : 3 ≤ (cost.meanError 0:ℝ)) :
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied waves,sampledPrimaryLabel⟩
    (∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ),
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ ω r m rates
        (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) →
    ∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ) (V Z : Weight),
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ ω r m rates
        (registeredFirstMeanShare cost 2) (registeredTiltWeight U a b) V Z (0:Fin 2).castSucc) ∧
      Nonempty (MaterialGridMeanData (q:=q) j β basis site φ ω r m rates
        cost (registeredTiltWeight U a b) V Z (0:Fin 2).castSucc) := by
  intro U tight φ ω V Z
  have reserved := registered_tilt_first U rfl
    (registered_mirror_lattice_smooth atoms applied waves) rfl a b unit (tight φ ω) V Z
  exact ⟨reserved,registered_first_mean_forget_share (q:=q) (raw:=cost) (portion:=2)
    (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans budget) reserved⟩

#print axioms registered_tilt_lattice_first

end RegisteredTiltMean

/-- The same unscaled velocity and cover receipt applies even if a
coefficient vanishes. Zero modes retain their assigned integer names. -/
theorem registered_tilt_pair_units (U : Weight) (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∀ t, registeredTiltPair U a b t = U ∨
      ∃ s : ℝ, |s| ≤ 1 ∧ registeredTiltPair U a b t = U.rescaledModes (fun _ => s) := by
  intro t
  refine Or.inr ⟨if t = 0 then a else b,?_,rfl⟩
  split
  · exact ha
  · exact hb

#print axioms registered_tilt_pair_units

section RegisteredTiltRead
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false

/-- Exact nonconstant payment at the first receiver. A reduced physical
amplitude t leaves a contribution (1-t²) times the old formal Gram,
even though the first formal mean and its comparison prices agree. -/
theorem registered_tilt_nonconstant (T : Site) (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (a b : ℝ) (unit : a^2+b^2 = 1)
    (V Z : Weight) (o : L) (u v y : X) :
    let W := registeredTiltWeight U a b
    let θ := materialIntegerAngle (T.phase o) (T.wavelength o) y
    let read := fun A : Weight =>
      let f := T.forcing A V Z 0 o u v y
      trigRealize θ f - f.1 0
    read W = (a+b)^2 * read U + (1-(a+b)^2) *
      U.observedGram U (T.phase o) (T.wavelength o) (T.chart o) y u v := by
  intro W θ read
  let e := T.chart o
  let φ := T.phase o
  let ω := T.wavelength o
  let g := fun A : Weight => A.observedGram A φ ω e y u v
  let h := fun A : Weight => inner ℝ (weightChartVelocity e A.weight.field y u)
    (weightChartVelocity e A.weight.field y v)
  have exactRead (A : Weight) : read A = g A - h A := by
    let k := A.carriers φ ω
    let G := physicalGramCoefficients k k e y u v
    have ev : trigRealize θ G = h A := by
      have full := physicalGramCoefficients_realize k k e y u v rfl
      rw [weightFourierPairing_eq] at full
      exact full
    change trigRealize θ (-G) - (-G).1 0 = G.1 0 - h A
    rw [map_neg,ev,Prod.fst_neg,Finsupp.neg_apply]
    ring
  have gram : g W = g U := registered_tilt_gram U zero smooth named a b unit φ φ ω ω e y u v
  have reg : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ U.weight.field :=
    U.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=U.weight.realField)
      (fun i _ => U.weight.realSmooth i))
  have vel (d : X) : weightChartVelocity e W.weight.field y d =
      (a+b) • weightChartVelocity e U.weight.field y d := by
    have actual : actualVelocity (I:=IM) W.weight.field (e.symm y) =
        (a+b) • actualVelocity (I:=IM) U.weight.field (e.symm y) := by
      rw [show W.weight.field = (a+b) • U.weight.field from registered_tilt_field U zero a b]
      exact const_smul_mfderiv (reg.mdifferentiable (by simp) (e.symm y)) (a+b)
    exact congrArg (fun D => D (inverseChartTangent e y d)) actual
  have metric : h W = (a+b)^2 * h U := by
    dsimp only [h]
    rw [vel u,vel v,real_inner_smul_left,real_inner_smul_right]
    ring
  change read W = (a+b)^2 * read U + (1-(a+b)^2) * g U
  rw [exactRead W,exactRead U,gram,metric]
  ring

#print axioms registered_tilt_nonconstant

end RegisteredTiltRead


section RegisteredTiltReceipts

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 42000000

/-- On this very lattice, before choosing the new carrier phases, we
can select the largest physical amplitude compatible with the initial
comparison. The original signed response and neutral reading are kept.
All amplitudes down to zero are available on the same table. -/
def RegisteredTiltFirst (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U : Weight) : Prop :=
  let cap := registeredTiltLimit site U grade
  0 < cap ∧ cap ≤ 1 ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
  let a := (t + Real.sqrt (2-t^2))/2
  let b := (t - Real.sqrt (2-t^2))/2
  let W := registeredTiltWeight U a b
  a + b = t ∧ a^2+b^2 = 1 ∧ |a| ≤ 1 ∧ |b| ≤ 1 ∧
  W.weight.field = t • U.weight.field ∧ W.label = sampledPrimaryLabel ∧
  (W.weight.field = 0 ↔ t = 0 ∨ U.weight.field = 0) ∧
  (∀ (φ ψ : Letter → X → ℝ) (ω ω' : Letter → ℝ) (e : OpenPartialHomeomorph M X) (y u v : X),
    W.observedGram W φ ω e y u v = U.observedGram U ψ ω' e y u v) ∧
  ∀ (phase : Letter → M → ℝ) (wave : Letter → ℝ),
  let installed := site.withMaterialPhases phase wave

  ((∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W) → t ≤ cap) ∧
  (t ≤ cap →
  (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
    ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧

  ∀ V Z : Weight,
    Nonempty (MaterialGridMeanData (q:=q) j dual basis site phase wave stage grade rates
      (registeredFirstMeanShare cost 2) W V Z (0:Fin 2).castSucc) ∧
    Nonempty (MaterialGridMeanData (q:=q) j dual basis site phase wave stage grade rates
      cost W V Z (0:Fin 2).castSucc))

theorem registered_tilt_acquire
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (applied : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ a : (Σ i : I, Fin (points i)), Fin (atoms a.1 a.2).count) → ℝ)
    (budget : 3 ≤ (cost.meanError 0:ℝ)) :
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied waves,sampledPrimaryLabel⟩
    (∀ o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site U grade o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) →
    (∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ), Nonempty (MaterialGridMeanData (q:=q)
       j dual basis site φ ω stage grade rates (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) →

    RegisteredTiltFirst (q:=q) j dual basis site stage grade rates cost U := by
  intro U move tight
  have limit := registered_tilt_limit site U grade
  refine ⟨limit.1,limit.2.1,?_⟩
  intro t ht small a b W
  obtain ⟨sum,unit,ap,bn,ah,bl,_⟩ := registered_tilt_circle t ht small
  have physical : W.weight.field = t • U.weight.field :=
    (registered_tilt_field U rfl a b).trans (congrArg (fun s : ℝ => s • U.weight.field) sum)
  have ha : |a| ≤ 1 := (abs_of_nonneg ap).le.trans ah
  have hb : |b| ≤ 1 := (abs_of_nonpos bn).le.trans (by linarith only [bl])
  have smooth := registered_mirror_lattice_smooth atoms applied waves
  refine ⟨sum,unit,ha,hb,physical,rfl,by rw [physical,smul_eq_zero],
    registered_tilt_gram U rfl smooth rfl a b unit,?_⟩
  intro phase wave installed
  have primary := registered_tilt_primary site U rfl grade phase wave move t ht small
  exact ⟨primary.1,fun ok => ⟨primary.2 ok,
    registered_tilt_lattice_first (q:=q) (cost:=cost) atoms applied waves a b unit budget tight phase wave⟩⟩

#print axioms registered_tilt_acquire

end RegisteredTiltReceipts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
