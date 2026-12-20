import CriticalEmbedding.Installation.TerminalPrepaidAggregateHelpers

/-!
# Flat low-parameter helpers for `TerminalPrepaidTemplateColumns` (Stage 3: actual tables & exact nodes)

Isolates `column`, `family`, `schedule`, `sampled`, `withWeights`, `sampledMean`, and `exactNodes`
as standalone low-parameter `theorem`s with ZERO outer `NativeSignedUnitCellBook` / `nativePairedMenu`
parameters.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
  CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

section PrepaidActualHelpers

variable {S : Type} {k : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀ : M → CriticalEmbedding.E (criticalDim n)}
  {amp : ℝ} (upd : NormalMeanChart (n := n) S k F₀ ep amp)

/-- Flat `column` integral match inside `actual`. -/
theorem prepaid_actual_column_step
    {d_dim : ℕ} {srcBody : Set (NativeMarkSource 96 d_dim)}
    {sourceLaw : Measure (NativeMarkSource 96 d_dim)}
    (P : CenteredGaussianMenu srcBody n) (hSize : P.size = 1)
    (T₀ : GrowingPrimaryMenu (Fin 1) (ℝ × (Model × NativeMarkSource 96 d_dim)) n)
    (track : srcBody → Model × NativeMarkSource 96 d_dim)
    (x : Model) (d : ℝ) (sites : srcBody → FixedGaussianSite n M)
    (rowsCol : StrongDual ℝ S)
    (hRead : (∫ θ : srcBody, let m := T₀.mark (d, track θ)
      (nativeGaussianMass m.damping * (1 / 2 : ℝ) * (‖m.realCoeff 0‖ ^ 2 + ‖m.imagCoeff 0‖ ^ 2)) •
        mixedStressCovector upd.stress m.frequency m.frequency ∂compactMaterialHaar srcBody sourceLaw) = rowsCol)
    (hMarkEq : ∀ θ : srcBody,
      let m := P.mark θ (d, x)
      let g := T₀.mark (d, track θ)
      m.frequency = g.frequency ∧ m.damping = g.damping ∧
        ∀ i, m.realCoeff i = g.realCoeff 0 ∧ m.imagCoeff i = g.imagCoeff 0)
    (hCov : ∀ θ : srcBody, (sites θ).covector = (P.mark θ (d, x)).frequency) :
    let j : Fin P.size := ⟨0, by simpa only [hSize] using (one_pos : 0 < (1 : ℕ))⟩
    (∫ θ : srcBody, let m := P.mark θ (d, x)
      (nativeGaussianMass m.damping * (1 / 2 : ℝ) * (‖m.realCoeff j‖ ^ 2 + ‖m.imagCoeff j‖ ^ 2)) •
        mixedStressCovector upd.stress (sites θ).covector (sites θ).covector
          ∂compactMaterialHaar srcBody sourceLaw) = rowsCol := by
  intro j
  apply Eq.trans ?_ hRead
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  have eq := hMarkEq θ
  dsimp only
  rw [hCov θ, eq.1, eq.2.1, (eq.2.2 j).1, (eq.2.2 j).2]

/-- Flat `family` assembly inside `actual`. -/
theorem prepaid_actual_family_step
    {Ω : Type*} (sites : Ω → FixedGaussianSite n M) (coreRoom : Set Model)
    (hSupp : ∀ θ : Ω, tsupport (sites θ).realPosition ⊆ ep.symm '' coreRoom ∧
      tsupport (sites θ).imagPosition ⊆ ep.symm '' coreRoom) :
    ∃ F : GlobalSamplingPrimary Ω n M, ∀ θ,
      F.realPosition θ = (sites θ).realPosition ∧ F.imagPosition θ = (sites θ).imagPosition ∧
        tsupport (F.realPosition θ) ⊆ ep.symm '' coreRoom ∧ tsupport (F.imagPosition θ) ⊆ ep.symm '' coreRoom :=
  ⟨fixedGaussianPrimary sites, fun θ => ⟨rfl, rfl, (hSupp θ).1, (hSupp θ).2⟩⟩

/-- Direct envelope jet transport for `native_sampled_fixed_source` without `SampledFixedGaussianSource` wrapper drift. -/
theorem prepaid_actual_sampled_jets
    {d_dim : ℕ} {srcBody : Set (NativeMarkSource 96 d_dim)}
    (P : CenteredGaussianMenu srcBody n) (T₀ : GrowingPrimaryMenu (Fin 1) (ℝ × (Model × NativeMarkSource 96 d_dim)) n)
    (hSize : P.size = 1) (hCut : P.cutoff = T₀.cutoff)
    (hGradP : ∀ j, P.grade j = 0 ∧ ∀ l, P.multi j l = 0)
    (hGradT : ∀ j, T₀.grade j = 0 ∧ ∀ l, T₀.powers j l = 0)
    (x : Model) (θ : srcBody) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (J : ℕ)
    (track : Model × NativeMarkSource 96 d_dim)
    (hDamp : (P.mark θ (d, x)).damping = (T₀.mark (d, track)).damping)
    (hChirp : (P.mark θ (d, x)).chirp = (T₀.mark (d, track)).chirp)
    (hCoeff : ∀ i, (P.mark θ (d, x)).realCoeff i = (T₀.mark (d, track)).realCoeff 0 ∧
      (P.mark θ (d, x)).imagCoeff i = (T₀.mark (d, track)).imagCoeff 0)
    (S₀ : FixedGaussianSite n M)
    (hRe : S₀.realProfile = (P.mark θ (d, x)).chartAmplitude P.cutoff P.coordinate P.grade P.multi true false ρ)
    (hIm : S₀.imagProfile = (P.mark θ (d, x)).chartAmplitude P.cutoff P.coordinate P.grade P.multi true true ρ)
    (hJets : ∀ cut im : Bool,
      ForcingJet (J + 1) (⟨1, one_pos⟩ : {s : ℝ // 0 < s}) univ (GaussianPrimary.offset S₀.center S₀.width '' S₀.footprint)
        (growingPrimaryProfile (T₀.mark (d, track)) T₀.cutoff T₀.coordinate T₀.grade T₀.powers cut im ρ)
        (T₀.positionPrice (J + 1))) :
    ForcingJet (J + 1) (⟨1, one_pos⟩ : {s : ℝ // 0 < s}) univ (GaussianPrimary.offset S₀.center S₀.width '' S₀.footprint)
      (fun u => GaussianPrimary.envelope u • S₀.realProfile u) (T₀.positionPrice (J + 1)) ∧
    ForcingJet (J + 1) (⟨1, one_pos⟩ : {s : ℝ // 0 < s}) univ (GaussianPrimary.offset S₀.center S₀.width '' S₀.footprint)
      (fun u => GaussianPrimary.envelope u • S₀.imagProfile u) (T₀.positionPrice (J + 1)) := by
  have shape (im : Bool) := native_single_ground_profile (p := P.mark θ (d, x)) hSize P.coordinate T₀.coordinate
    P.grade T₀.grade P.multi T₀.powers hCut hGradP hGradT hDamp hChirp hCoeff im ρ
  let multiply := fun (f : Model → CriticalEmbedding.E (criticalDim n)) (u : Model) =>
    GaussianPrimary.envelope u • f u
  have re : multiply S₀.realProfile = growingPrimaryProfile (T₀.mark (d, track)) T₀.cutoff T₀.coordinate T₀.grade T₀.powers true false ρ :=
    (congrArg multiply hRe).trans (shape false)
  have im : multiply S₀.imagProfile = growingPrimaryProfile (T₀.mark (d, track)) T₀.cutoff T₀.coordinate T₀.grade T₀.powers true true ρ :=
    (congrArg multiply hIm).trans (shape true)
  exact ⟨by simpa only [multiply, re] using hJets true false, by simpa only [multiply, im] using hJets true true⟩

/-- Flat `sampledMean` diagonal quadrature error bound (`error ∧ kernel`) inside `actual`. -/
theorem prepaid_actual_sampledMean_step
    {P : Type*} [Fintype P] {T : P → Type*} [∀ s, Fintype (T s)]
    {y x : Model} {amps : P → Model → ℝ}
    (rows : ∀ s : P, NativeSiteForcing upd (T s) y (amps s))
    (sample : ∀ s : P, T s → StrongDual ℝ S)
    (a : ℝ) (C : ℝ)
    (magnitude0 : ∀ s : P, T s → ℝ) (hMagNN : ∀ s t, 0 ≤ magnitude0 s t)
    (hWeight : ∀ s t, |(rows s).intensity C x t| ≤ magnitude0 s t)
    (lip : ∀ s : P, T s → ℝ) (massReal : ∀ s : P, T s → ℝ)
    (hMargin : ∀ s t, ‖sample s t - (rows s).column x t‖ ≤ (2 * lip s t * a) * massReal s t)
    (hFullKer : ∀ v ∈ (upd.row x).ker,
      (∑ s : P, ∑ t, (rows s).intensity C x t • (rows s).column x t) v = upd.forcing x v) :
    let selected := ∑ s : P, ∑ t, (rows s).intensity C x t • sample s t
    let tot := ∑ s : P, ∑ t, (rows s).intensity C x t • (rows s).column x t
    let totalPrice := ∑ s : P, ∑ t, magnitude0 s t * ((2 * lip s t) * massReal s t)
    ‖selected - tot‖ ≤ a * totalPrice ∧
      ∀ v ∈ (upd.row x).ker, |selected v - upd.forcing x v| ≤ (a * totalPrice) * ‖v‖ := by
  intro selected tot totalPrice
  have bounded (s : P) (t : T s) :
      ‖(rows s).intensity C x t • (sample s t - (rows s).column x t)‖ ≤
        a * (magnitude0 s t * ((2 * lip s t) * massReal s t)) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |(rows s).intensity C x t| * ‖sample s t - (rows s).column x t‖ ≤
          magnitude0 s t * ((2 * lip s t * a) * massReal s t) :=
        mul_le_mul (hWeight s t) (hMargin s t) (norm_nonneg _) (hMagNN s t)
      _ = a * (magnitude0 s t * ((2 * lip s t) * massReal s t)) := by ring
  have error : ‖selected - tot‖ ≤ a * totalPrice := by
    have accord : selected - tot =
        ∑ s : P, ∑ t, (rows s).intensity C x t • (sample s t - (rows s).column x t) := by
      simp only [smul_sub, Finset.sum_sub_distrib, selected, tot]
    rw [accord]
    calc
      ‖∑ s : P, ∑ t, (rows s).intensity C x t • (sample s t - (rows s).column x t)‖ ≤
          ∑ s : P, ‖∑ t, (rows s).intensity C x t • (sample s t - (rows s).column x t)‖ := norm_sum_le _ _
      _ ≤ ∑ s : P, ∑ t, a * (magnitude0 s t * ((2 * lip s t) * massReal s t)) := by
            apply Finset.sum_le_sum
            intro s _
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => bounded s t))
      _ = a * totalPrice := by simp only [totalPrice, Finset.mul_sum]
  refine ⟨error, fun v hv => ?_⟩
  rw [← hFullKer v hv]
  change ‖(selected - tot) v‖ ≤ _
  exact ((selected - tot).le_opNorm v).trans (mul_le_mul_of_nonneg_right error (norm_nonneg _))

/-- Clean flat `exactNodes` kernel recovery and row completion from `native_exact_positive_node_weights`. -/
theorem prepaid_actual_exactNodes_step
    {m : ℕ} [Nonempty (Fin m)] {x : Model} (hxD : x ∈ upd.domain)
    (H : Fin m → StrongDual ℝ S)
    (signs : ∀ u, u ≠ 0 → ∃ i : Fin m, 0 < inner ℝ
      ((stdOrthonormalBasis ℝ (upd.row x).ker).repr.toContinuousLinearEquiv (upd.projectMean x hxD (H i))) u) :
    let fiber := (upd.row x).ker
    let coord := (stdOrthonormalBasis ℝ fiber).repr.toContinuousLinearEquiv
    let vector := fun i : Fin m => coord (upd.projectMean x hxD (H i))
    let target := coord (upd.projectMean x hxD (upd.forcing x))
    let z₀ := matrixExponentialMomentInverse vector (target - ∑ i, vector i)
    let weight := fun i : Fin m => 1 + Real.exp (inner ℝ (vector i) z₀)
    let diag := ∑ i, weight i • H i
    (∀ v ∈ fiber, diag v = upd.forcing x v) ∧
    (∀ v : S, metricRowCoefficient (upd.metric x) (upd.row x) (upd.forcing x - diag) (upd.row x v) +
      diag v = upd.forcing x v) := by
  intro fiber coord vector target z₀ weight diag
  have solved := native_exact_positive_node_weights vector signs target
  have recovery : upd.projectMean x hxD (diag - upd.forcing x) = 0 := by
    rw [map_sub]
    apply sub_eq_zero.mpr
    apply coord.injective
    simpa only [diag, map_sum, map_smul] using solved.2.1
  have reading (v : S) (hv : v ∈ fiber) : diag v = upd.forcing x v :=
    sub_eq_zero.mp (upd.annihilates_of_projectMean_zero x hxD _ recovery v hv)
  refine ⟨reading, fun v => ?_⟩
  have zero (q : S) (hq : q ∈ fiber) : (upd.forcing x - diag) q = 0 :=
    sub_eq_zero.mpr (reading q hq).symm
  have identity := metricRowCoefficient_comp (upd.metric x) (upd.positive x hxD) (upd.row x)
    (upd.onto x hxD) _ zero
  exact eq_sub_iff_add_eq.mp (congrArg (fun f : StrongDual ℝ S => f v) identity)

#print axioms prepaid_actual_column_step
#print axioms prepaid_actual_family_step
#print axioms prepaid_actual_sampled_jets
#print axioms prepaid_actual_sampledMean_step
#print axioms prepaid_actual_exactNodes_step

end PrepaidActualHelpers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
