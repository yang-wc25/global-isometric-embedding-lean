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
@[reducible] private local instance (priority := 2500) registeredActualTiltTestsRiemannianENorm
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

section RegisteredTiltFront
open CriticalEmbedding.Installation CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Paper GlobalEmbedding.Offline Set
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false

/-- A directional measurement of the realized first forcing. Order
zero includes every value reading. No chart direction is suppressed. -/
structure RegisteredTiltProbe (T : Site) (N : ℕ) where
  o : L
  z : X
  inside : z ∈ T.obs o
  u : X
  v : X
  k : ℕ
  order : k ≤ N
  d : Fin k → X

variable {N : ℕ}

def registeredTiltJet (T : Site) (p : RegisteredTiltProbe T N) (f : X → ℝ) : ℝ :=
  T.δ^p.k * (iteratedFDeriv ℝ p.k f p.z) p.d

def registeredTiltG (T : Site) (U : Weight) (p : RegisteredTiltProbe T N) : ℝ :=
  registeredTiltJet T p (fun y =>
    U.observedGram U (T.phase p.o) (T.wavelength p.o) (T.chart p.o) y p.u p.v)

def registeredTiltQ (T : Site) (U : Weight) (p : RegisteredTiltProbe T N) : ℝ :=
  registeredTiltJet T p (chartBilinCoefficient (T.chart p.o)
    (inducedMetric (I:=IM) U.weight.field) p.u p.v)

def registeredTiltR (T : Site) (W V Z : Weight) (p : RegisteredTiltProbe T N) : ℝ :=
  registeredTiltJet T p (fun y =>
    let f := T.forcing W V Z 0 p.o p.u p.v y
    trigRealize (materialIntegerAngle (T.phase p.o) (T.wavelength p.o) y) f - f.1 0)

/-- Both the scalar and its derivatives use the actual finite Fourier
forcing at the observation point. The phase array need not be smooth,
since the realized and the diagonal readings are physical tensors. -/
theorem registered_tilt_jet_eq (T : Site) (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (a b : ℝ) (unit : a^2+b^2 = 1)
    (V Z : Weight) (p : RegisteredTiltProbe T N) :
    registeredTiltR T (registeredTiltWeight U a b) V Z p =
      registeredTiltG T U p - (a+b)^2 * registeredTiltQ T U p := by
  let W := registeredTiltWeight U a b
  let e := T.chart p.o
  let φ := T.phase p.o
  let ω := T.wavelength p.o
  let metric := fun F : M → PacketTarget =>
    chartBilinCoefficient e (inducedMetric (I:=IM) F) p.u p.v
  let g := fun y => U.observedGram U φ ω e y p.u p.v
  let h := metric U.weight.field
  let read := fun (A : Weight) (y : X) =>
    let f := T.forcing A V Z 0 p.o p.u p.v y
    trigRealize (materialIntegerAngle φ ω y) f - f.1 0
  have raw (y : X) : read U y = g y - h y := by
    let k := U.carriers φ ω
    let G := physicalGramCoefficients k k e y p.u p.v
    let θ := materialIntegerAngle φ ω y
    have ev : trigRealize θ G = h y := by
      have full := physicalGramCoefficients_realize k k e y p.u p.v rfl
      rw [weightFourierPairing_eq] at full
      exact full
    change trigRealize θ (-G) - (-G).1 0 = G.1 0 - h y
    rw [map_neg,ev,Prod.fst_neg,Finsupp.neg_apply]
    ring
  have affine : read W = g - (a+b)^2 • h := by
    funext y
    have val : read W y = (a+b)^2 * read U y + (1-(a+b)^2)*g y :=
      registered_tilt_nonconstant T U zero smooth named a b unit V Z p.o p.u p.v y
    change read W y = g y - (a+b)^2 * h y
    rw [val,raw]
    ring
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (T.atlas.smoothChart p.o) (T.center p.o) T.scale
  have mem : p.z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (T.atlas.supportCutoff p.o) (T.center p.o) T.scale p.inside
  have reg (F : M → PacketTarget) (sf : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ F) :
      ContDiffAt ℝ p.k (metric F) p.z :=
    ((inducedMetric_chart_contDiffOn e atlas F sf p.u p.v).contDiffAt
      (e.open_target.mem_nhds mem)).of_le (by simp)
  have rh : ContDiffAt ℝ p.k h p.z :=
    reg U.weight.field (U.weight.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ)
      (f:=U.weight.realField) (fun i _ => U.weight.realSmooth i)))
  have rg : ContDiffAt ℝ p.k g p.z := by
    let mode := fun i => (1/2:ℝ) • (metric (U.weight.realField i) + metric (U.weight.imagField i))
    have eq : g = metric U.weight.mean + (fun y => ∑ i, mode i y) := by
      funext y
      have val := registered_observed_real_fields U named φ ω e y p.u p.v
      simp only [registeredRealFieldGram,ContinuousLinearMap.sum_apply] at val
      exact val
    rw [eq]
    refine (reg _ U.weight.meanSmooth).add ?_
    apply ContDiffAt.sum
    intro i _
    exact ((reg _ (U.weight.realSmooth i)).add (reg _ (smooth i))).const_smul (1/2:ℝ)
  change registeredTiltJet T p (read W) = registeredTiltJet T p g - (a+b)^2 * registeredTiltJet T p h
  unfold registeredTiltJet
  rw [affine,iteratedFDeriv_sub_apply rg (rh.const_smul ((a+b)^2)),
    iteratedFDeriv_const_smul_apply' rh]
  change T.δ^p.k * ((iteratedFDeriv ℝ p.k g p.z) p.d -
    (a+b)^2 * (iteratedFDeriv ℝ p.k h p.z) p.d) =
    T.δ^p.k * (iteratedFDeriv ℝ p.k g p.z) p.d -
      (a+b)^2 * (T.δ^p.k * (iteratedFDeriv ℝ p.k h p.z) p.d)
  ring

#print axioms registered_tilt_jet_eq

/-- Intersect a single scalar test with the prepaid interval [0,H].
For a zero slope, a failed constant test gives the empty interval. -/
def registeredTiltLo (g q fee : ℝ) : ℝ :=
  max 0 (if 0 < q then (g-fee)/q else if q < 0 then (g+fee)/q
    else if |g| ≤ fee then 0 else 1)

def registeredTiltHi (H g q fee : ℝ) : ℝ :=
  min H (if 0 < q then (g+fee)/q else if q < 0 then (g-fee)/q
    else if |g| ≤ fee then H else 0)

theorem registered_tilt_interval (H g q fee x : ℝ) :
    x ∈ Set.Icc (registeredTiltLo g q fee) (registeredTiltHi H g q fee) ↔
      x ∈ Set.Icc 0 H ∧ |g-x*q| ≤ fee := by
  unfold registeredTiltLo registeredTiltHi
  simp only [Set.mem_Icc,max_le_iff,le_min_iff]
  rcases lt_trichotomy 0 q with pos | eq | neg
  · rw [if_pos pos,if_pos pos,div_le_iff₀ pos,le_div_iff₀ pos,abs_le]
    constructor
    · rintro ⟨⟨nn,lo⟩,up,hi⟩
      exact ⟨⟨nn,up⟩,by linarith only [hi],by linarith only [lo]⟩
    rintro ⟨⟨nn,up⟩,lo,hi⟩
    exact ⟨⟨nn,by linarith only [hi]⟩,up,by linarith only [lo]⟩
  · subst q
    simp only [lt_self_iff_false,if_false,mul_zero,sub_zero]
    by_cases ok : |g| ≤ fee
    · rw [if_pos ok,if_pos ok]
      exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,ok⟩,fun h => ⟨⟨h.1.1,h.1.1⟩,h.1.2,h.1.2⟩⟩
    rw [if_neg ok,if_neg ok]
    exact ⟨fun h => (not_le_of_gt (zero_lt_one : (0:ℝ)<1) (h.1.2.trans h.2.2)).elim,
      fun h => (ok h.2).elim⟩
  · rw [if_neg neg.not_gt,if_neg neg.not_gt,if_pos neg,if_pos neg,
      div_le_iff_of_neg neg,le_div_iff_of_neg neg,abs_le]
    constructor
    · rintro ⟨⟨nn,lo⟩,up,hi⟩
      exact ⟨⟨nn,up⟩,by linarith only [lo],by linarith only [hi]⟩
    rintro ⟨⟨nn,up⟩,lo,hi⟩
    exact ⟨⟨nn,by linarith only [lo]⟩,up,by linarith only [hi]⟩

#print axioms registered_tilt_interval

def registeredTiltChoice (U : Weight) (t : ℝ) : Weight :=
  registeredTiltWeight U ((t + Real.sqrt (2-t^2))/2) ((t - Real.sqrt (2-t^2))/2)

/-- The first restriction is paid on the chosen actual field. All
later weights and all admitted directional measurements are quantified. -/
def RegisteredTiltFeasible (T : Site) (U : Weight) (m : ℕ)
    (fee : RegisteredTiltProbe T N → ℝ) (t : ℝ) : Prop :=
  t ∈ Set.Icc (0:ℝ) 1 ∧
  registeredTiltCharge T (registeredTiltChoice U t) m ≤ T.amplitude^(13/8:ℝ) ∧
  ∀ (V Z : Weight) (p : RegisteredTiltProbe T N), |registeredTiltR T (registeredTiltChoice U t) V Z p| ≤ fee p

/-- Exact intersection criterion for one common amplitude. The cap is
included separately so an empty family of observations is allowed. -/
theorem registered_tilt_feasible_iff (T : Site) (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (m : ℕ)
    (fee : RegisteredTiltProbe T N → ℝ) (t : ℝ) :
    let L₀ := registeredTiltLimit T U m
    let lo := fun p : RegisteredTiltProbe T N => registeredTiltLo (registeredTiltG T U p) (registeredTiltQ T U p) (fee p)
    let hi := fun p : RegisteredTiltProbe T N => registeredTiltHi (L₀^2) (registeredTiltG T U p) (registeredTiltQ T U p) (fee p)
    RegisteredTiltFeasible T U m fee t ↔
      t ∈ Set.Icc (0:ℝ) L₀ ∧ ∀ p, t^2 ∈ Set.Icc (lo p) (hi p) := by
  intro L₀ lo hi
  obtain ⟨lp,one,limit⟩ := registered_tilt_limit T U m
  by_cases ok : t ∈ Set.Icc (0:ℝ) 1
  · let a := (t + Real.sqrt (2-t^2))/2
    let b := (t - Real.sqrt (2-t^2))/2
    have circ := registered_tilt_circle t ok.1 ok.2
    have sum : a+b = t := circ.1
    have unit : a^2+b^2 = 1 := circ.2.1
    have charge : registeredTiltCharge T (registeredTiltChoice U t) m = t * registeredTiltCharge T U m := by
      rw [registered_tilt_scale T U (registeredTiltChoice U t) m t (by
        change (registeredTiltWeight U a b).weight.field = _
        rw [registered_tilt_field U zero,sum]),abs_of_nonneg ok.1]
    have read (V Z : Weight) (p : RegisteredTiltProbe T N) :
        registeredTiltR T (registeredTiltChoice U t) V Z p =
        registeredTiltG T U p - t^2 * registeredTiltQ T U p := by
      have e := registered_tilt_jet_eq T U zero smooth named a b unit V Z p
      rw [sum] at e
      exact e
    have test (p : RegisteredTiltProbe T N) :
        t^2 ∈ Set.Icc (lo p) (hi p) ↔
          t^2 ∈ Set.Icc 0 (L₀^2) ∧ |registeredTiltG T U p - t^2 * registeredTiltQ T U p| ≤ fee p :=
      registered_tilt_interval _ _ _ _ _
    constructor
    · rintro ⟨_,paid,all⟩
      rw [charge] at paid
      have bound : t ≤ L₀ := (limit t).mpr ⟨ok.2,paid⟩
      refine ⟨⟨ok.1,bound⟩,fun p => (test p).mpr ⟨⟨sq_nonneg t,(sq_le_sq₀ ok.1 lp.le).mpr bound⟩,?_⟩⟩
      rw [← read U U p]
      exact all U U p
    rintro ⟨range,each⟩
    refine ⟨ok,charge.trans_le ((limit t).mp range.2).2,?_⟩
    intro V Z p
    rw [read V Z p]
    exact ((test p).mp (each p)).2
  constructor
  · exact fun h => (ok h.1).elim
  exact fun h => (ok ⟨h.1.1,h.1.2.trans one⟩).elim

#print axioms registered_tilt_feasible_iff

/-- The infimum of all upper endpoints is attainable exactly when all
lower endpoints are below all upper endpoints. A strict violation uses
at most two physical probes, which may coincide. -/
theorem registered_tilt_front (T : Site) (U : Weight) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (named : U.label = sampledPrimaryLabel) (m : ℕ)
    (fee : RegisteredTiltProbe T N → ℝ) :
    let L₀ := registeredTiltLimit T U m
    let lo := fun p : RegisteredTiltProbe T N => registeredTiltLo (registeredTiltG T U p) (registeredTiltQ T U p) (fee p)
    let hi := fun p : RegisteredTiltProbe T N => registeredTiltHi (L₀^2) (registeredTiltG T U p) (registeredTiltQ T U p) (fee p)
    let top := Real.sqrt (sInf (insert (L₀^2) (Set.range hi)))
    ((∀ p q, lo p ≤ hi q) ∧ IsGreatest {t | RegisteredTiltFeasible T U m fee t} top) ∨
    ((∃ p q, hi q < lo p) ∧ ¬ ∃ t, RegisteredTiltFeasible T U m fee t) := by
  classical
  intro L₀ lo hi top
  have lp : 0 ≤ L₀ := (registered_tilt_limit T U m).1.le
  have low (p) : 0 ≤ lo p := le_max_left _ _
  have high (p) : hi p ≤ L₀^2 := min_le_left _ _
  have exactTest (t : ℝ) : RegisteredTiltFeasible T U m fee t ↔
      t ∈ Set.Icc (0:ℝ) L₀ ∧ ∀ p, t^2 ∈ Set.Icc (lo p) (hi p) :=
    registered_tilt_feasible_iff T U zero smooth named m fee t
  by_cases consistent : ∀ p q, lo p ≤ hi q
  · let D := insert (L₀^2) (Set.range hi)
    have cap : L₀^2 ∈ D := Set.mem_insert _ _
    have point (p) : hi p ∈ D := Or.inr ⟨p,rfl⟩
    have lower : ∀ y ∈ D, 0 ≤ y := by
      rintro y (rfl | ⟨q,rfl⟩)
      · exact sq_nonneg _
      exact (low q).trans (consistent q q)
    have bounded : BddBelow D := ⟨0,lower⟩
    have positive : 0 ≤ sInf D := le_csInf ⟨_,cap⟩ lower
    have sq : top^2 = sInf D := Real.sq_sqrt positive
    have nn : 0 ≤ top := Real.sqrt_nonneg _
    have topRange : top ≤ L₀ := (sq_le_sq₀ nn lp).mp (sq.trans_le (csInf_le bounded cap))
    refine Or.inl ⟨consistent,?_,?_⟩
    · apply (exactTest top).mpr
      refine ⟨⟨nn,topRange⟩,?_⟩
      intro p
      rw [sq]
      refine ⟨le_csInf ⟨_,cap⟩ ?_,csInf_le bounded (point p)⟩
      rintro y (rfl | ⟨q,rfl⟩)
      · exact (consistent p p).trans (high p)
      exact consistent p q
    intro t feasible
    obtain ⟨ht,all⟩ := (exactTest t).mp feasible
    apply (sq_le_sq₀ ht.1 nn).mp
    rw [sq]
    apply le_csInf ⟨_,cap⟩
    rintro y (rfl | ⟨q,rfl⟩)
    · exact (sq_le_sq₀ ht.1 lp).mpr ht.2
    exact (all q).2
  obtain ⟨p,fail⟩ := not_forall.mp consistent
  obtain ⟨q,miss⟩ := not_forall.mp fail
  have strict := lt_of_not_ge miss
  refine Or.inr ⟨⟨p,q,strict⟩,?_⟩
  rintro ⟨t,feasible⟩
  have all := ((exactTest t).mp feasible).2
  exact strict.not_ge ((all p).1.trans (all q).2)

#print axioms registered_tilt_front

/-- A single operator-norm charge is recovered from its directional
tests with no dimensional loss, also at order zero. -/
theorem registered_tilt_jet_norm_iff (T : Site) (W V Z : Weight)
    (p : RegisteredTiltProbe T N) (fee : ℝ) :
    let f := fun y : X =>
      let F := T.forcing W V Z 0 p.o p.u p.v y
      trigRealize (materialIntegerAngle (T.phase p.o) (T.wavelength p.o) y) F - F.1 0
    T.δ^p.k * ‖iteratedFDeriv ℝ p.k f p.z‖ ≤ fee ↔
      0 ≤ fee ∧ ∀ d : Fin p.k → X,
        |registeredTiltR T W V Z {p with d := d}| ≤ fee * ∏ i, ‖d i‖ := by
  intro f
  let A := T.δ^p.k • (iteratedFDeriv ℝ p.k f p.z)
  have nn : 0 ≤ T.δ^p.k := pow_nonneg (Real.rpow_nonneg T.positive.le _) _
  have norm : ‖A‖ = T.δ^p.k * ‖iteratedFDeriv ℝ p.k f p.z‖ := by
    dsimp only [A]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
  have value (d : Fin p.k → X) : ‖A d‖ = |registeredTiltR T W V Z {p with d := d}| :=
    Real.norm_eq_abs _
  rw [← norm]
  constructor
  · intro bound
    refine ⟨(norm_nonneg A).trans bound,?_⟩
    intro d
    rw [← value d]
    exact (A.le_opNorm d).trans (mul_le_mul_of_nonneg_right bound (by positivity))
  rintro ⟨pos,all⟩
  apply ContinuousMultilinearMap.opNorm_le_bound pos
  intro d
  exact (value d).trans_le (all d)

#print axioms registered_tilt_jet_norm_iff

end RegisteredTiltFront

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
