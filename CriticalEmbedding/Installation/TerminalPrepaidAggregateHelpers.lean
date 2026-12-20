import CriticalEmbedding.Installation.TerminalPrepaidSiteHelpers

/-!
# Flat low-parameter helpers for `TerminalPrepaidTemplateColumns` (Stage 2: aggregate, covers, ground)

Isolates `full`, `correction`, `commonPositive`, `covers`, and `ground` floor bounds as standalone
`theorem`s with ZERO outer `NativeSignedUnitCellBook` / `nativePairedMenu` parameters.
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

section PrepaidAggregateHelpers

variable {S : Type} {k : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀ : M → CriticalEmbedding.E (criticalDim n)}
  {amp : ℝ} (upd : NormalMeanChart (n := n) S k F₀ ep amp)

/-- Flat `full` forcing smoothness & kernel reading across participating sites. -/
theorem prepaid_aggregate_full_step
    {P : Type*} [Fintype P] {T : P → Type*} [∀ s, Fintype (T s)]
    {y : Model} {amps : P → Model → ℝ}
    (rows : ∀ s : P, NativeSiteForcing upd (T s) y (amps s))
    (neighborhood : Set Model)
    (subWindow : ∀ s : P, neighborhood ⊆ (rows s).window)
    (activeSquares : ∀ x ∈ neighborhood, (∑ s : P, (amps s x) ^ 2) = 1) :
    ∀ C : P → ℝ,
      ContDiffOn ℝ ∞ (fun x => ∑ s : P, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t) neighborhood ∧
      ∀ x ∈ neighborhood, ∀ v ∈ (upd.row x).ker,
        (∑ s : P, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t) v = upd.forcing x v := by
  intro C
  refine ⟨?_, ?_⟩
  · apply ContDiffOn.sum
    intro s _
    apply ContDiffOn.sum
    intro t _
    exact (((rows s).intensity_smooth (C s) t).mono (subWindow s)).smul
      (((rows s).column_smooth t).mono (subWindow s))
  · intro x hx v hv
    calc
      (∑ s : P, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t) v =
          ∑ s : P, (∑ t, (rows s).intensity (C s) x t • (rows s).column x t) v := by
            rw [ContinuousLinearMap.sum_apply]
      _ = ∑ s : P, (amps s x) ^ 2 * upd.forcing x v :=
            Finset.sum_congr rfl (fun s _ => (rows s).reading x (subWindow s hx) (C s) v hv)
      _ = upd.forcing x v := by rw [← Finset.sum_mul, activeSquares x hx, one_mul]

/-- Flat `correction` row-completion identity from `full`. -/
theorem prepaid_aggregate_correction_step
    {P : Type*} [Fintype P] {T : P → Type*} [∀ s, Fintype (T s)]
    {y : Model} {amps : P → Model → ℝ}
    (rows : ∀ s : P, NativeSiteForcing upd (T s) y (amps s))
    (neighborhood : Set Model) (onD : neighborhood ⊆ upd.domain)
    (fullRead : ∀ (C : P → ℝ) x, x ∈ neighborhood → ∀ v ∈ (upd.row x).ker,
      (∑ s : P, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t) v = upd.forcing x v)
    (C : P → ℝ) (x : Model) (hx : x ∈ neighborhood) (q : S) :
    let tot := ∑ s : P, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t
    metricRowCoefficient (upd.metric x) (upd.row x) (upd.forcing x - tot) (upd.row x q) +
      tot q = upd.forcing x q := by
  intro tot
  let rem := upd.forcing x - tot
  have zero (v : S) (hv : v ∈ (upd.row x).ker) : rem v = 0 := by
    change upd.forcing x v - tot v = 0
    rw [fullRead C x hx v hv, sub_self]
  have atX := onD hx
  have read := metricRowCoefficient_comp (upd.metric x) (upd.positive x atX) (upd.row x)
    (upd.onto x atX) rem zero
  have atQ := congrArg (fun F : StrongDual ℝ S => F q) read
  change metricRowCoefficient (upd.metric x) (upd.row x) rem (upd.row x q) = upd.forcing x q - tot q at atQ
  exact eq_sub_iff_add_eq.mp atQ

/-- Flat `commonPositive` joint positivity threshold & smooth square-root window across sites. -/
theorem prepaid_aggregate_commonPositive_step
    {P : Type*} [Fintype P] {T : P → Type*} [∀ s, Fintype (T s)]
    {y : Model} {amps : P → Model → ℝ}
    (rows : ∀ s : P, NativeSiteForcing upd (T s) y (amps s))
    (neighborhood : Set Model) (opened : IsOpen neighborhood) (centerIn : y ∈ neighborhood)
    (subWindow : ∀ s : P, neighborhood ⊆ (rows s).window)
    (fullRead : ∀ (C : P → ℝ) x, x ∈ neighborhood → ∀ v ∈ (upd.row x).ker,
      (∑ s : P, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t) v = upd.forcing x v) :
    ∃ C₀ > 0, ∃ B : Set Model, IsOpen B ∧ y ∈ B ∧ B ⊆ neighborhood ∧ ∀ C ≥ C₀,
      (∀ s : P, ∀ t, ∀ x ∈ B, 1 < (rows s).intensity C x t) ∧
      (∀ s : P, ∀ t, ContDiffOn ℝ ∞ (fun x => Real.sqrt ((rows s).intensity C x t)) B) ∧
      (∀ K : Set Model, IsCompact K → K ⊆ B → ∀ J : ℕ, ∃ P₀ ≥ 0, ∀ s : P, ∀ t k, k ≤ J →
        ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun z => (rows s).intensity C z t) x‖ ≤ P₀) ∧
      ∀ x ∈ B, ∀ v ∈ (upd.row x).ker,
        (∑ s : P, ∑ t, (Real.sqrt ((rows s).intensity C x t)) ^ 2 • (rows s).column x t) v = upd.forcing x v := by
  let threshold := fun s : P => (rows s).positive.choose
  let localRoom := fun s : P => (rows s).positive.choose_spec.2
  let C₀ := 1 + ∑ s : P, threshold s
  have pc (s : P) : 0 < threshold s := (rows s).positive.choose_spec.1
  have nn : 0 ≤ ∑ s : P, threshold s := Finset.sum_nonneg (fun s _ => (pc s).le)
  have below (s : P) : threshold s ≤ C₀ :=
    (Finset.single_le_sum (s := Finset.univ) (f := threshold) (fun i _ => (pc i).le) (Finset.mem_univ s)).trans
      (le_add_of_nonneg_left zero_le_one)
  let B := neighborhood ∩ (⋂ s : P, (localRoom s).choose)
  have sub (s : P) : B ⊆ (localRoom s).choose := fun _ h => mem_iInter.mp h.2 s
  have opB : IsOpen B := opened.inter (isOpen_iInter_of_finite fun s => (localRoom s).choose_spec.1)
  refine ⟨C₀, add_pos_of_pos_of_nonneg zero_lt_one nn, B, opB,
    ⟨centerIn, mem_iInter.mpr fun s => (localRoom s).choose_spec.2.1⟩, inter_subset_left, ?_⟩
  intro C hC
  let spent := fun s : P => (localRoom s).choose_spec.2.2.2 C ((below s).trans hC)
  have pos (s : P) (t : T s) (x : Model) (hx : x ∈ B) :
      1 < (rows s).intensity C x t := (spent s).1 x (sub s hx) t
  refine ⟨pos, ?_, ?_, ?_⟩
  · intro s t x hx
    have base := (rows s).intensity_smooth C t
    exact ((Real.contDiffAt_sqrt (zero_lt_one.trans (pos s t x hx)).ne').comp x
      (base.contDiffAt ((rows s).opened.mem_nhds (subWindow s hx.1)))).contDiffWithinAt
  · intro K compactK inK J
    choose P₀ nonneg price using fun s : P => (spent s).2 K compactK (inK.trans (sub s)) J
    exact ⟨∑ s, P₀ s, Finset.sum_nonneg (fun s _ => nonneg s), fun s t k hk x hx =>
      (price s t k hk x hx).trans (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ s))⟩
  · intro x hx v hv
    have sq (s : P) (t : T s) : (Real.sqrt ((rows s).intensity C x t)) ^ 2 = (rows s).intensity C x t :=
      Real.sq_sqrt (zero_lt_one.trans (pos s t x hx)).le
    simp_rw [sq]
    exact fullRead (fun _ => C) x hx.1 v hv

/-- Flat `covers` step (`size`, `same`, `positive`) at a point `x ∈ neighborhood` without outer `bought` context. -/
theorem prepaid_covers_step
    {P : Type*} [Fintype P] {T : P → Type*} [∀ s, Fintype (T s)]
    {Source : P → Type*} [∀ s, MeasurableSpace (Source s)]
    {y x : Model} {hxD : x ∈ upd.domain} {amps : P → Model → ℝ}
    (rows : ∀ s : P, NativeSiteForcing upd (T s) y (amps s))
    (Q : ∀ s : P, PhysicalMeanMenu upd x hxD (Source s))
    (signed : ∀ s : P, (Q s).Signed)
    (label : ∀ s : P, Fin (Q s).count ≃ T s)
    (col : ∀ s j, (Q s).column j = (rows s).column x (label s j))
    (weight : ∀ s b j, (Q s).intensity b (amps s x) (upd.forcing x) j = (rows s).intensity b x (label s j))
    (countEq : (∑ s : P, (Q s).count) = ∑ s : P, Fintype.card (T s))
    (activeSq : (∑ s : P, (amps s x) ^ 2) = 1)
    {C₀ : ℝ} {B : Set Model}
    (hPosB : ∀ C ≥ C₀, ∀ s : P, ∀ t, ∀ z ∈ B, 1 < (rows s).intensity C z t) :
    let cover := fun gate : P → ℝ => native_supported_mean_cover upd hxD Q signed (fun s => amps s x) gate activeSq
    (∀ gate : P → ℝ,
      ((∑ i, ((cover gate).choose.menu i).count) = ∑ s : P, Fintype.card (T s)) ∧
      ∀ (order : ℕ) (C : ℝ),
        (cover gate).choose.leading ((cover gate).choose.selected order C (upd.forcing x)) =
          ∑ s : P, ∑ t, (rows s).intensity (if order = 0 then C * (gate s) ^ 2 else 0) x t • (rows s).column x t) ∧
    (x ∈ B → ∀ C ≥ C₀, ∀ i j, 1 < (cover (fun _ => 1)).choose.selected 0 C (upd.forcing x) i j) := by
  intro cover
  refine ⟨fun gate => ⟨?_, ?_⟩, ?_⟩
  · let index := (cover gate).choose_spec.2.choose
    calc
      (∑ i, ((cover gate).choose.menu i).count) = ∑ i, (Q (index i)).count :=
        Finset.sum_congr rfl (fun i _ => ((cover gate).choose_spec.2.choose_spec.1 i).2.2.2.2.choose)
      _ = ∑ s : P, Fintype.card (T s) := (index.sum_comp (fun s => (Q s).count)).trans countEq
  · intro order C
    rw [((cover gate).choose_spec.2.choose_spec.2 order C (upd.forcing x)).1]
    apply Finset.sum_congr rfl
    intro s _
    let b := if order = 0 then C * (gate s) ^ 2 else 0
    calc
      (Q s).fullMean ((Q s).intensity b (amps s x) (upd.forcing x)) =
          ∑ j, (rows s).intensity b x (label s j) • (rows s).column x (label s j) := by
            change (∑ j : Fin (Q s).count, (Q s).intensity b (amps s x) (upd.forcing x) j • (Q s).column j) = _
            apply Finset.sum_congr rfl
            intro j _
            rw [weight s b j, col s j]
      _ = ∑ t, (rows s).intensity b x t • (rows s).column x t :=
            (label s).sum_comp (fun t => (rows s).intensity b x t • (rows s).column x t)
  · intro inside C paid i j
    let A := (cover (fun _ => 1)).choose
    let index := (cover (fun _ => 1)).choose_spec.2.choose
    let site := (cover (fun _ => 1)).choose_spec.2.choose_spec.1 i
    let slots := site.2.2.2.2
    let k₀ := Fin.cast slots.choose j
    have hit := ((slots.choose_spec j).2.2.2.2 C (amps (index i) x) (upd.forcing x)).trans
      (weight (index i) C k₀)
    change 1 < (A.menu i).intensity (if (0 : ℕ) = 0 then C * (A.guard i) ^ 2 else 0) (A.mask i) (upd.forcing x) j
    rw [if_pos rfl, site.2.1, one_pow, mul_one, site.1, hit]
    exact hPosB C paid (index i) (label (index i) k₀) x inside

/-- Flat uniform damping floor across finite `(s, t)` slots. -/
theorem prepaid_ground_floor_step
    {P : Type*} [Fintype P] {T : P → Type*} [∀ s, Fintype (T s)]
    (damping : ∀ s : P, T s → ℝ) (posDamp : ∀ s t, 0 < damping s t) :
    let floor := (1 + ∑ s : P, ∑ t : T s, (damping s t)⁻¹)⁻¹
    0 < floor ∧ ∀ s t, floor ≤ damping s t := by
  intro floor
  have costNN (s : P) : 0 ≤ ∑ t : T s, (damping s t)⁻¹ :=
    Finset.sum_nonneg (fun t _ => (inv_pos.mpr (posDamp s t)).le)
  have floorPos : 0 < floor :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun s _ => costNN s)))
  refine ⟨floorPos, fun s t => ?_⟩
  have slotBound : (damping s t)⁻¹ ≤ ∑ t' : T s, (damping s t')⁻¹ :=
    Finset.single_le_sum (fun t' _ => (inv_pos.mpr (posDamp s t')).le) (Finset.mem_univ t)
  have budget : (damping s t)⁻¹ ≤ 1 + ∑ s' : P, ∑ t' : T s', (damping s' t')⁻¹ :=
    (slotBound.trans (Finset.single_le_sum (fun s' _ => costNN s') (Finset.mem_univ s))).trans
      (le_add_of_nonneg_left zero_le_one)
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (posDamp s t)) budget

#print axioms prepaid_aggregate_full_step
#print axioms prepaid_aggregate_correction_step
#print axioms prepaid_aggregate_commonPositive_step
#print axioms prepaid_covers_step
#print axioms prepaid_ground_floor_step

end PrepaidAggregateHelpers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
