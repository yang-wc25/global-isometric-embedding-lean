import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Endpoint.GaussianPacketBounds
import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection

/-!
# Round 2 (Seam #2 / Blocker #3): Primary Margin (`Stage0MarginPrices`), Right-Register
`PhysicalBand` Packaging, and Two-Scale `RegisteredSplitStage` ↔ `FeedbackComponentWeights`
/ `PhysicalQuarticPacketSolve` Glue

This module builds directly on `CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly` and
closes both remaining Seam #2 gaps without modifying any file on `origin/main`:

1. **Section 1 — Right-Register (`Sum.inr`) Primary Packaging & Smooth `imagField`**:
   - Unconditional `imagField` smoothness (`sampledPrimary_imagSmooth`,
     `physicalBand_total_imagSmooth`) and zero mean for `SampledPrimaryCosts` and
     `PhysicalBand.total`.
   - `sampledPrimaryRightLabel`, `relabelToRight`, `SampledPrimaryCosts.componentsRight`
     (placing any sampled primary cleanly on `Sum.inr` with `HasSomeRightLabel`).
   - Exact right-register Hermitian diagonal `sampled_registered_zero_coefficient_right` and
     `physicalBand_diagonal_right`, plus the exact zero-loss transfer
     `materialGridMeanData_stage0_relabelToRight` converting `PhysicalBand.first_mean_by_refinement`
     outputs from `Sum.inl` to `Sum.inr`.

2. **Section 2 — Gap A (`Stage0MarginPrices` for Actual Primary Builders)**:
   - General `PrimaryFeedbackComponents` upgrades (`stage0MarginPrices_of_primaryFeedbackComponents`,
     `stage0MarginPrices_of_discounted_primaryFeedbackComponents`) and `SampledPrimaryCosts`
     upgrade (`stage0MarginPrices_of_sampledPrimaryCosts`).
   - **Unconditional `ε₀ = 0`** for `GaussianAtlasMarks.primaryCosts_of_source`
     (`stage0MarginPrices_of_gaussian_primaryCosts`).
   - **Unconditional `ε₀ = spatialPrimaryLoss n δ ν = n * (δ/2 + ν)`** for
     `spatialPrimaryCosts_of_counted_atoms_direct`, `spatialPrimaryCosts_of_counted_atoms`, and
     `spatialPrimaryCosts_of_reconstruction`.
   - Direct right-register `SampledPrimaryCosts` + `PrimaryFeedbackComponents` +
     `Stage0MarginPrices` constructor for `PhysicalBand.total family s`
     (`physicalBand_total_primaryCosts_and_margin`).

3. **Section 3 — Choice B (`A_tight = C_A * δ^(-3) * h^(-2 * L_A * τ)`) Arithmetic & Bridges**:
   - Exact algebraic/exponent lemmas (`sqrt_tightTwoScaleAmplitude`,
     `sqrt_tightTwoScaleAmplitude_pays_rate`, `sqrt_mul_sqrt_tightTwoScaleAmplitude_le`,
     `mul_tightTwoScaleAmplitude_le`).
   - Direct Choice-B Stage-1 promotion (`quarticWeightPrices_stage1_of_tightAmplitude`) and
     one-shot Stage-2 mean closure from right-relabeled `PhysicalBand.total`
     (`materialGridMeanData_stage2_of_tight_right_bands`).

4. **Section 4 — Gap B Core (`RegisteredSplitStage` → `QuarticWeightPrices` &
   `QuarticComponentSolve` Superposition / Stage-1 Promotion)**:
   - `quarticWeightPrices_of_quarticComponentSolve` and
     `quarticWeightPrices_of_registeredSplitStage`.
   - Full additive superposition `quarticComponentSolve_append` for arbitrary stage `i : Fin 4`
     and arbitrary forcings `H₁, H₂`.
   - Homogeneous Stage-0 → Stage-1 promotion `quarticComponentSolve_stage1_of_primary_margin`
     and Choice-B specialization `quarticComponentSolve_stage1_of_primary_tight`.

5. **Section 5 — End-to-End Two-Scale `FeedbackComponentWeights` & `PhysicalQuarticPacketSolve`
   from `RegisteredSplitStage`s (with Separate Tier Books `cost_Y, cost_Z, cost_R, cost_U`)**:
   - `feedbackComponentWeights_of_twoScale_splitStages` (general `c_scale`) and
     `feedbackComponentWeights_of_twoScale_splitStages_tight` (Choice B `A_tight`).
   - `feedbackComponentWeights_on_original_windows_of_twoScale_splitStages_tight` (plugs
     directly into `reached_priced_quartic_weights_of_components`).
   - `physicalQuarticPacketSolve_of_twoScale_splitStages_tight` (at `sampling.β`),
     `physicalQuarticPacketSolve_of_twoScale_splitStages_tight_16book`, and
     `physicalQuarticPacketSolve_of_twoScale_splitStages_exitWidth_tight`
     (at `blockExponent r / 8192`).
-/

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

open Set Function Metric Filter MeasureTheory Manifold IsManifold Bundle
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2PrimarySplitGlue

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.Neon2TwoScale

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

private local instance glueFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N ↦ (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-! ## Section 1: Right-Register (`Sum.inr`) Primary Packaging & Smooth `imagField` -/

section RightRegisterPrimaries

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Site" => MixedPhysicalSite Reg «ι» n M

/-- Singleton right-register integer label `Sum.inr j.val` for fresh fine primary modes `P₀`. -/
def sampledPrimaryRightLabel {N : ℕ} (j : Fin N) : Reg →₀ ℤ :=
  Finsupp.single (.inr j.val) 1

/-- Relabel any `MixedPhysicalWeight` onto the fresh right register `Sum.inr`, leaving the
underlying `QuarticWeight` (positions, velocities, wavelengths) completely unchanged. -/
def relabelToRight (W : MixedPhysicalWeight Reg n M) : MixedPhysicalWeight Reg n M :=
  ⟨W.weight, sampledPrimaryRightLabel⟩

@[simp] theorem relabelToRight_weight (W : MixedPhysicalWeight Reg n M) :
    (relabelToRight W).weight = W.weight := rfl

theorem relabelToRight_hasSomeRightLabel (W : MixedPhysicalWeight Reg n M) :
    HasSomeRightLabel (relabelToRight W) := by
  intro j
  exact ⟨j.val, by simp [relabelToRight, sampledPrimaryRightLabel]⟩

theorem relabelToRight_hasOnlyRightLabels (W : MixedPhysicalWeight Reg n M) :
    HasOnlyRightLabels (relabelToRight W) := by
  intro j k
  simp [relabelToRight, sampledPrimaryRightLabel]

theorem relabelToRight_mean_zero (W : MixedPhysicalWeight Reg n M) (hm : W.weight.mean = 0) :
    (relabelToRight W).weight.mean = 0 := hm

/-- Every `MeanSamplingCells.weightField` (used by all `SampledPrimaryCosts` and
`PhysicalBand.total` constructions) unconditionally has smooth `imagField` and zero mean. -/
theorem sampledPrimary_imagSmooth {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    (j : Fin (cells.weightField law pick G wave).count) :
    ContMDiff IM IY ∞ ((cells.weightField law pick G wave).imagField j) :=
  (cells.positions law pick G).imagSmooth j

theorem sampledPrimary_mean_zero {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ) :
    (cells.weightField law pick G wave).mean = 0 := rfl

/-- Every `PhysicalBand.total family s` unconditionally has smooth `imagField` and zero mean. -/
theorem physicalBand_total_imagSmooth {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ)
    (j : Fin (PhysicalBand.total family s).weight.count) :
    ContMDiff IM IY ∞ ((PhysicalBand.total family s).weight.imagField j) :=
  ((fixedLabelCells (Fintype.card (PhysicalBand.Label family))).positions
    (primaryAtomicLaw (PhysicalBand.mass family s)) id (PhysicalBand.raw family)).imagSmooth j

theorem physicalBand_total_mean_zero {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) :
    (PhysicalBand.total family s).weight.mean = 0 := rfl

private theorem primary_zero_native_glue (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp, ?_⟩
  intro j _
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (fun _ : X ↦ (0 : Y)) e.target z‖ ≤ 0
  simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

private theorem primary_zero_strain_glue (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) :
    linearStrain (I := IM) σ F (0 : M → Y) = 0 := by
  funext x; ext u v
  change σ⁻¹ * metricCrossTerm (I := IM) F (fun _ : M ↦ (0 : Y)) x u v = 0
  rw [← deriv_actual_metric_path F _ smooth contMDiff_const]
  simp

private theorem primary_zero_jet_glue (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X ↦ (0 : ℝ)) z k δ 0) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, contDiffWithinAt_const, ?_⟩⟩
  cases k with
  | zero => simp
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

/-- Right-register (`Sum.inr`) counterpart of `SampledPrimaryCosts.components`.
Since `SampledPrimaryCosts` is register-agnostic, any sampled primary immediately installs
onto `Sum.inr` with `HasSomeRightLabel`, zero mean, smooth `imagField`, and the exact same
`QuarticWeight`. -/
def sampledPrimaryCosts_componentsRight {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) :
    PrimaryFeedbackComponents site m K fee := by
  let W := cells.positions law pick G
  let mode (i : Fin cells.count) : QuarticModeField n M :=
    ⟨W.realPosition i, W.imagPosition i, W.realSmooth i⟩
  let zeroMean : QuarticMeanField n M := ⟨0, contMDiff_const⟩
  let «D» : QuarticComponentData n «ι» cells.count :=
    { wavelength := wave
      carrier := fun b a ↦ materialIntegerPhase (sampledPrimaryRightLabel a) (site.phase b) (site.wavelength b)
      principal := fun _ _ _ _ _ ↦ 0
      meanValue := fun _ _ ↦ 0
      packetValue := cost.value
      meanError := fun _ _ _ ↦ 0
      packetError := cost.error }
  have grades : m + 2 ≤ quarticFeedbackOrder m d := by unfold quarticFeedbackOrder; omega
  refine ⟨cells.count, «D», zeroMean, mode, sampledPrimaryRightLabel, ?_, ?_, ?_, ?_⟩
  · intro b z hz
    refine ⟨primary_zero_native_glue _ _ _ _, ?_⟩
    intro k hk u v
    have eq : (fun y ↦ quarticPacketComponent (site.chart b) u v (0 : Tensor) y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference zeroMean.field) y -
        ∑ a, («D».carrier b a y * «D».principal b a u v y).re) = fun _ : X ↦ (0 : ℝ) := by
      funext y
      simp [zeroMean, «D», primary_zero_strain_glue site.reference site.smooth site.σ,
        quarticPacketComponent]
    rw [eq]
    simpa only [«D», zero_mul] using primary_zero_jet_glue z k site.δ
  · intro a b z hz
    refine ⟨(cost.native b z hz a).1.lower_order grades, ?_⟩
    intro k hk u v
    exact primaryModeGerm_of_homogeneous_strain (mode a) site.reference site.smooth (site.chart b) u v z k
      site.σ site.δ (wave a) _ (mul_ne_zero site.scale.property.ne' site.slope_ne) (cost.wave_ne a) («D».carrier b a)
      (fun y ↦ norm_ne_zero_iff.mp (by rw [show ‖«D».carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num))
      (cost.homogeneous b z hz a k hk u v).some
  · intro b z hz
    simpa only [«D», zero_add] using cost.movement b z hz
  · intro b z hz k hk
    simpa only [«D», zero_add] using cost.comparison b z hz k hk

@[simp] theorem sampledPrimaryCosts_componentsRight_weight {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) :
    (sampledPrimaryCosts_componentsRight cells law pick G wave cost).selected.weight =
      cells.weightField law pick G wave := rfl

@[simp] theorem sampledPrimaryCosts_componentsRight_selected {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) :
    (sampledPrimaryCosts_componentsRight cells law pick G wave cost).selected =
      relabelToRight (cost.components cells law pick G wave).selected := rfl

theorem sampledPrimaryCosts_componentsRight_hasSomeRightLabel {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) :
    HasSomeRightLabel (sampledPrimaryCosts_componentsRight cells law pick G wave cost).selected :=
  relabelToRight_hasSomeRightLabel (cost.components cells law pick G wave).selected

theorem sampledPrimaryCosts_componentsRight_imagSmooth {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee)
    (j : Fin (sampledPrimaryCosts_componentsRight cells law pick G wave cost).count) :
    ContMDiff IM IY ∞ (((sampledPrimaryCosts_componentsRight cells law pick G wave cost).modes j).imagField) :=
  (cells.positions law pick G).imagSmooth j

/-- Embedding of `Fin N ⊕ Fin Q` placing primary slots in the right register `Sum.inr`. -/
def sampleRightRegister (N Q : ℕ) : (Fin N ⊕ Fin Q) ↪ Reg :=
  ⟨fun | .inl i => .inr i.val | .inr j => .inl j.val, by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr (Fin.ext h)⟩

/-- Exact right-register Hermitian diagonal identity: relabeling a sampled primary onto
`Sum.inr` produces the exact same zero-frequency (DC) self-Gram `∑ j, chartMean e j y u v`. -/
theorem sampled_registered_zero_coefficient_right {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    (φ : Reg → X → ℝ) («λ₀» : Reg → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let W := cells.weightField law pick G wave
    let K := LiftedWeightCarriers.integer W sampledPrimaryRightLabel φ «λ₀»
    formalTrigMean (physicalGramCoefficients K K e y u v) =
      ∑ j, (cells.positions law pick G).chartMean e j y u v := by
  classical
  intro W K
  let P := cells.oldPhaseLabels (J := Fin 0) law pick G wave
  let f : PhaseExponent (Fin cells.count) (Fin 0) →+ (Reg →₀ ℤ) :=
    (Finsupp.embDomain.addMonoidHom (sampleRightRegister cells.count 0)).comp
      phaseExponentEquiv.symm.toAddMonoidHom
  have inj : Injective f := (Finsupp.embDomain_injective _).comp phaseExponentEquiv.symm.injective
  have name (i : Fin cells.count) : K.label i = f (P.label i) := by
    let raw : (Fin cells.count ⊕ Fin 0) →₀ ℤ := Finsupp.single (.inl i) 1
    have old := congrFun (sampledIntegerLift_labels cells law pick G wave
      (fun (_ : Fin cells.count ⊕ Fin 0) (_ : X) ↦ (0 : ℝ)) (fun _ ↦ 1)) i
    change phaseExponentEquiv raw = P.label i at old
    rw [← old]
    change sampledPrimaryRightLabel i = (phaseExponentEquiv.symm (phaseExponentEquiv raw)).embDomain _
    rw [AddEquiv.symm_apply_apply]
    simp [raw, sampledPrimaryRightLabel, sampleRightRegister]
  let a : LiftedWeightCarriers (WeightCarrierTable.integer W sampledPrimaryRightLabel φ «λ₀»)
      (PhaseExponent (Fin cells.count) (Fin 0)) := {
    label := P.label
    angle := fun z ↦ (K.angle z).comp f
    reads := fun i z ↦ by rw [K.reads i z, name i]; rfl }
  calc
    formalTrigMean (physicalGramCoefficients K K e y u v)
        = formalTrigMean (physicalGramCoefficients a a e y u v) :=
          registered_self_gram_mean a K f inj name e y u v
    _ = quarticPhaseAverage (Fin cells.count) (Fin 0) (fun d ↦ quarticPacketComponent e u v
          (inducedMetric (I := IM) (P.rephase d).field) y) :=
          (rephased_gram_formalMean P P a a rfl rfl (by decide) e y u v rfl).symm
    _ = ∑ j, (cells.positions law pick G).chartMean e j y u v :=
          selected_primary_phase_diagonal cells law pick G wave e y u v

/-- Exact right-register counterpart of `PhysicalBand.diagonal`: relabeling
`PhysicalBand.total family s` onto `Sum.inr` preserves the exact Hermitian diagonal energy
`∑ i, s i * (family i).energy e z u v`. -/
theorem physicalBand_diagonal_right {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) (positive : ∀ i, 0 ≤ s i)
    (φ : Reg → X → ℝ) (tune : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    let A := relabelToRight (PhysicalBand.total family s)
    A.observedGram A φ tune e z u v = ∑ i, s i * (family i).energy e z u v := by
  intro A
  let term := fun p : PhysicalBand.Label family ↦
    s p.1 * (family p.1).primary.chartMean e p.2 z u v
  have exactMean := sampled_registered_zero_coefficient_right
    (fixedLabelCells (Fintype.card (PhysicalBand.Label family)))
    (primaryAtomicLaw (PhysicalBand.mass family s)) id
    (PhysicalBand.raw family) (PhysicalBand.wave family) φ tune e z u v
  dsimp only at exactMean
  rw [PhysicalBand.positions family s positive] at exactMean
  calc
    A.observedGram A φ tune e z u v
        = ∑ i, ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).chartMean e i z u v :=
          exactMean
    _ = ∑ i, term (PhysicalBand.read family i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg (fun T : ChartForm X ↦ T u v)
            ((PhysicalBand.raw family).chartMean_reweight (PhysicalBand.mass family s)
              (fun _ ↦ positive _) e i z)
    _ = ∑ p : PhysicalBand.Label family, term p := (PhysicalBand.read family).sum_comp term
    _ = ∑ i, s i * (family i).energy e z u v := by
          unfold PhysicalBand.Label
          rw [Fintype.sum_sigma]
          simp only [term, PhysicalBand.energy, Finset.mul_sum]

/-- **Zero-loss Stage-0 `MaterialGridMeanData` transfer from `Sum.inl` to `Sum.inr`** for
`PhysicalBand.total family s`. Directly upgrades the output of `PhysicalBand.first_mean_by_refinement`
/ `installed_grid_mean_at` onto `Sum.inr` without changing any summands, values, errors, or jets! -/
def materialGridMeanData_stage0_relabelToRight
    {I J F : Type*} {S : Type} {q : ℕ} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq «ι»]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (βb : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (family : I → PhysicalBand n M) (s : I → ℝ) (positive : ∀ i, 0 ≤ s i)
    (V₀ Z₀ : MixedPhysicalWeight Reg n M)
    (mean₀ : MaterialGridMeanData (q := q) j βb basis site phase wave r m rawRates rawCost
      (PhysicalBand.total family s) V₀ Z₀ 0) :
    MaterialGridMeanData (q := q) j βb basis site phase wave r m rawRates rawCost
      (relabelToRight (PhysicalBand.total family s)) V₀ Z₀ 0 where
  count := mean₀.count
  summands := mean₀.summands
  value := mean₀.value
  error := mean₀.error
  movement := mean₀.movement
  remaining := by
    intro a z hz k hk u v
    let live := site.withMaterialPhases phase wave
    have hmeanEq :
        (mixedChartLift live (relabelToRight (PhysicalBand.total family s)) V₀ Z₀ 0).formalMean
            a (live.chart a) u v =
        (mixedChartLift live (PhysicalBand.total family s) V₀ Z₀ 0).formalMean
            a (live.chart a) u v := by
      funext y
      have hdiagR := physicalBand_diagonal_right family s positive
        (live.phase a) (live.wavelength a) (live.chart a) y u v
      have hdiagL := PhysicalBand.diagonal family s positive
        (live.phase a) (live.wavelength a) (live.chart a) y u v
      have hgram :
          formalTrigMean (physicalGramCoefficients
            ((relabelToRight (PhysicalBand.total family s)).carriers (live.phase a) (live.wavelength a))
            ((relabelToRight (PhysicalBand.total family s)).carriers (live.phase a) (live.wavelength a))
            (live.chart a) y u v) =
          formalTrigMean (physicalGramCoefficients
            ((PhysicalBand.total family s).carriers (live.phase a) (live.wavelength a))
            ((PhysicalBand.total family s).carriers (live.phase a) (live.wavelength a))
            (live.chart a) y u v) :=
        hdiagR.trans hdiagL.symm
      change chartBilinCoefficient (live.chart a) live.demand.val u v y -
          formalTrigMean (physicalGramCoefficients
            ((relabelToRight (PhysicalBand.total family s)).carriers (live.phase a) (live.wavelength a))
            ((relabelToRight (PhysicalBand.total family s)).carriers (live.phase a) (live.wavelength a))
            (live.chart a) y u v) =
        chartBilinCoefficient (live.chart a) live.demand.val u v y -
          formalTrigMean (physicalGramCoefficients
            ((PhysicalBand.total family s).carriers (live.phase a) (live.wavelength a))
            ((PhysicalBand.total family s).carriers (live.phase a) (live.wavelength a))
            (live.chart a) y u v)
      rw [hgram]
    obtain ⟨O, read, continuum, left, right, hO, hzO, hread, hle, hjetL, hjetR⟩ :=
      mean₀.remaining a z hz k hk u v
    refine ⟨O, read, continuum, left, right, hO, hzO, hread, hle, ?_, hjetR⟩
    change Nonempty (QuarticComponentJet (fun x ↦
      (mixedChartLift live (relabelToRight (PhysicalBand.total family s)) V₀ Z₀ 0).formalMean
        a (live.chart a) u v x - continuum x) z k live.δ left)
    rw [hmeanEq]
    exact hjetL
  paidPosition := mean₀.paidPosition
  paidError := mean₀.paidError
  jets := mean₀.jets

end RightRegisterPrimaries

/-! ## Section 2: Gap A — `Stage0MarginPrices` for Actual Primary Builders -/

section PrimaryMarginGapA

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Site" => MixedPhysicalSite Reg «ι» n M

/-- **Gap A (General `PrimaryFeedbackComponents` → `Stage0MarginPrices`)**:
Upgrades ANY `PrimaryFeedbackComponents site m K₀ L₀` whose movement sum has spare exponent
margin `ε₀` (`√h * (meanValue + ∑ packetValue) ≤ K₀ * h^(1/2 - ε₀)`) into `Stage0MarginPrices`
at every observation point `z ∈ site.obs b`. -/
def stage0MarginPrices_of_primaryFeedbackComponents
    {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ «ι» n M}
    {m : ℕ} {K₀ L₀ ε₀ : ℝ}
    (P : PrimaryFeedbackComponents site m K₀ L₀)
    (hMarginMove : ∀ b z, z ∈ site.obs b →
      Real.sqrt site.amplitude * (P.data.meanValue b z + ∑ a, P.data.packetValue b z a) ≤
        K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀))
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    Stage0MarginPrices P.selected.weight site.reference (site.chart b) z m
      site.σ site.amplitude site.δ K₀ L₀ ε₀ where
  meanPrice := P.data.meanValue b z
  packetPrice := P.data.packetValue b z
  errorPrice := fun k ↦ P.data.meanError b z k + ∑ a, P.data.packetError b z k a
  mean := (P.meanReady b z hz).1
  packet := fun a ↦ (P.modeReady a b z hz).1
  degree := hMarginMove b z hz
  error := fun k hk ↦ by
    have h := P.comparison b z hz k hk
    rwa [zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  slot := fun k hk u v ↦ ⟨quarticWeightSlot_of_componentGerms P.data b (0 : Tensor) site.reference
    (site.chart b) site.σ site.δ u v z k P.mean P.modes
    ((P.meanReady b z hz).2 k hk u v).some (fun a ↦ ((P.modeReady a b z hz).2 k hk u v).some)⟩

/-- **Zero-extra-hypothesis upgrade for discounted `PrimaryFeedbackComponents`**:
If a primary is quoted with movement coefficient `K₀ * h ^ (1/40 - ε₀)`, its existing
`P.movement` bound automatically yields `Stage0MarginPrices` with margin `ε₀`. -/
def stage0MarginPrices_of_discounted_primaryFeedbackComponents
    {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ «ι» n M}
    {m : ℕ} {K₀ L₀ ε₀ : ℝ}
    (P : PrimaryFeedbackComponents site m (K₀ * site.amplitude ^ ((1 : ℝ) / 40 - ε₀)) L₀)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    Stage0MarginPrices P.selected.weight site.reference (site.chart b) z m
      site.σ site.amplitude site.δ K₀ L₀ ε₀ where
  meanPrice := P.data.meanValue b z
  packetPrice := P.data.packetValue b z
  errorPrice := fun k ↦ P.data.meanError b z k + ∑ a, P.data.packetError b z k a
  mean := (P.meanReady b z hz).1
  packet := fun a ↦ (P.modeReady a b z hz).1
  degree := by
    have hm := P.movement b z hz
    rw [zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg _)] at hm
    have hrhs :
        K₀ * site.amplitude ^ ((1 : ℝ) / 40 - ε₀) *
          (site.amplitude ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (0 : ℝ) / 2)) =
        K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀) := by
      have hδ0 : site.δ ^ (-3 * (0 : ℝ) / 2) = 1 := by simp
      rw [hδ0, mul_one, mul_assoc, ← Real.rpow_add site.positive]
      congr 2
      ring
    rwa [hrhs] at hm
  error := fun k hk ↦ by
    have h := P.comparison b z hz k hk
    rwa [zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  slot := fun k hk u v ↦ ⟨quarticWeightSlot_of_componentGerms P.data b (0 : Tensor) site.reference
    (site.chart b) site.σ site.δ u v z k P.mean P.modes
    ((P.meanReady b z hz).2 k hk u v).some (fun a ↦ ((P.modeReady a b z hz).2 k hk u v).some)⟩

/-- **Gap A (General `SampledPrimaryCosts` → `Stage0MarginPrices`)**:
Upgrades ANY `SampledPrimaryCosts` whose value sum satisfies `∑ a, cost.value b z a ≤ K₀ * h^(-ε₀)`
to `Stage0MarginPrices (cells.weightField law pick G wave)` at every `z ∈ site.obs b`.
Applies identically to both `cost.components` (`Sum.inl`) and `sampledPrimaryCosts_componentsRight`
(`Sum.inr`). -/
def stage0MarginPrices_of_sampledPrimaryCosts
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] {rad : ℝ}
    (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    {site : Site} {m d : ℕ} {K₀ L₀ ε₀ : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K₀ L₀)
    (hVal : ∀ b z, z ∈ site.obs b → ∑ a, cost.value b z a ≤ K₀ * site.amplitude ^ (-ε₀))
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    Stage0MarginPrices (cells.weightField law pick G wave) site.reference (site.chart b) z m
      site.σ site.amplitude site.δ K₀ L₀ ε₀ := by
  let P := cost.components cells law pick G wave
  refine stage0MarginPrices_of_primaryFeedbackComponents P ?_ b z hz
  intro b' z' hz'
  change Real.sqrt site.amplitude * (0 + ∑ a, cost.value b' z' a) ≤ K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀)
  rw [zero_add]
  calc
    Real.sqrt site.amplitude * ∑ a, cost.value b' z' a
        ≤ Real.sqrt site.amplitude * (K₀ * site.amplitude ^ (-ε₀)) :=
          mul_le_mul_of_nonneg_left (hVal b' z' hz') (Real.sqrt_nonneg _)
    _ = K₀ * (site.amplitude ^ (1 / 2 : ℝ) * site.amplitude ^ (-ε₀)) := by
          rw [Real.sqrt_eq_rpow]; ring
    _ = K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀) := by
          rw [← Real.rpow_add site.positive, sub_eq_add_neg]

/-- **Gap A (UNCONDITIONAL `ε₀ = 0` for `GaussianAtlasMarks.primaryCosts_of_source`)**:
Every Gaussian primary constructed on `origin/main` via `primaryCosts_of_source` (hence also
`primaryCostsAndCover`, `primaryCostsAndCover_of_reconstruction`, `physicalGaussianPrimaryAt`,
and `chirped_primary_window_of_reconstruction`) ALREADY has **zero velocity loss (`ε₀ = 0`)**
with zero additional hypotheses! -/
def stage0MarginPrices_of_gaussian_primaryCosts
    {P Θ V : Type*} [T2Space M]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μlaw : Measure Θ} {φ : Θ → V} {N : ℕ}
    {G : GaussianPacketModel n P} {L : Site}
    («D» : GaussianAtlasMarks G L Θ) (R : PositiveMomentRule μlaw φ N)
    (m depth : ℕ) (A : G.AtlasPrice L.atlas L.window (quarticFeedbackOrder m depth))
    (wide : ∀ i, L.δ ≤ («D».width (R.node i) : ℝ) ^ 2) (E : ℝ) (hE : 0 ≤ E)
    (solved : «D».ProjectedResidual R m E)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let B := gaussianProjectionFactor L.atlas L.window L.closed L.inside m
    Stage0MarginPrices
      ((fixedLabelCells N).weightField R.indexMass id ((fixedGaussianPrimary «D».material).select R.node)
        (sampledGaussianWave R «D».material))
      L.reference (L.chart b) z m L.σ L.amplitude L.δ (Real.sqrt N * A.price) (Real.sqrt N * (B * E)) 0 := by
  intro B
  let cost := «D».primaryCosts_of_source R m depth A wide E hE solved
  refine stage0MarginPrices_of_sampledPrimaryCosts (fixedLabelCells N) R.indexMass id
    ((fixedGaussianPrimary «D».material).select R.node) (sampledGaussianWave R «D».material)
    cost ?_ b z hz
  intro b' z' _
  change (∑ a : Fin N, Real.sqrt (R.weight a) * A.price) ≤ (Real.sqrt N * A.price) * L.amplitude ^ (-(0 : ℝ))
  simp only [neg_zero, Real.rpow_zero, mul_one]
  exact R.sqrt_weight_budget A.positive.le (fun _ ↦ le_rfl)

/-- **Gap A (UNCONDITIONAL `ε₀ = spatialPrimaryLoss n δ ν = n * (δ/2 + ν)` for
`spatialPrimaryCosts_of_counted_atoms_direct`)**:
The actual counted-atom spatial primary constructor on `origin/main` ALREADY achieves exact
velocity loss `spatialPrimaryLoss n δ ν` (with zero extra hypotheses). -/
def stage0MarginPrices_of_counted_atoms_direct
    [T2Space M] {N : ℕ}
    (L : Site) (B : Fin N → FixedGaussianMaterial L)
    (t : Fin N → ℝ) (law : Measure (Fin N)) [IsFiniteMeasure law]
    (G : GlobalSamplingPrimary (Fin N) n M)
    (m depth S : ℕ) (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (reserve : spatialPrimaryLoss n δ ν ≤ 1 / 40)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius : ℝ) ^ 2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeIntegerPacketModes L.chart (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b z).card : ℝ) ≤
        (tags : ℝ) * (2 * (halo : ℝ) * L.amplitude ^ (-(δ + ν)) + 5) ^ n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (((B a).width : ℝ) ^ 2) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width : ℝ) ≤ 1) (band : ∀ a, L.δ ≤ ((B a).width : ℝ) ^ 2)
    (buffer : Pos)
    (sourceGain : ∀ a : Fin N, (((B a).width : ℝ) ^ 2) * (((B a).width : ℝ) / buffer) ^ S ≤ L.amplitude ^ (2 : ℝ))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((((B a).width : ℝ) ^ 2) * (((B a).width : ℝ) / buffer) ^ S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ ^ k * ‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E : ℝ) * ‖u‖ * ‖v‖)
    (realEq : ∀ a, ((fixedLabelCells N).positions law id G).realPosition a =
      Real.sqrt (L.amplitude ^ ((n : ℝ) * δ)) • (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, ((fixedLabelCells N).positions law id G).imagPosition a =
      Real.sqrt (L.amplitude ^ ((n : ℝ) * δ)) • (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag))
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g * spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m * E
    Stage0MarginPrices
      ((fixedLabelCells N).weightField law id G (fun a : Fin N ↦ ((B a).width : ℝ) ^ 2))
      L.reference (L.chart b) z m L.σ L.amplitude L.δ (A * P) (A * Q) (spatialPrimaryLoss n δ ν) := by
  intro A g P Q
  let cost := spatialPrimaryCosts_of_counted_atoms_direct L B t law G m depth S δ ν hδ hν reserve
    tags halo radius freq shape E intensity count raw profile frequency small band buffer sourceGain
    row reconstructed regular jet realEq imagEq
  refine stage0MarginPrices_of_sampledPrimaryCosts (fixedLabelCells N) law id G
    (fun a : Fin N ↦ ((B a).width : ℝ) ^ 2) cost ?_ b z hz
  intro b' z' hz'
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g :=
      zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g).1
    unfold packetTransitionPrice; positivity
  have hP0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have hsum :
      (∑ a : Fin N, cost.value b' z' a) =
        ∑ a ∈ activeIntegerPacketModes L.chart (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b' z',
          Real.sqrt (L.amplitude ^ ((n : ℝ) * δ)) * Real.sqrt (t a) * P := by
    change (∑ a : Fin N, (Real.sqrt (L.amplitude ^ ((n : ℝ) * δ)) * Real.sqrt (t a)) *
        (if a ∈ activeIntegerPacketModes L.chart (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b' z'
          then P else 0)) = _
    simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  exact hsum.trans_le (spatialPrimary_counted_atom_sum (n := n)
    (activeIntegerPacketModes L.chart (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b' z')
    tags L.amplitude δ ν L.positive L.small hδ hν halo radius t P hP0 intensity (count b' z' hz'))

/-- **Gap A (UNCONDITIONAL `ε₀ = spatialPrimaryLoss n δ ν = n * (δ/2 + ν)` for
`spatialPrimaryCosts_of_reconstruction`, the underlying builder of `spatialCollaredPrimaryCosts`)**:
Achieves exact velocity loss `spatialPrimaryLoss n δ ν` with zero extra hypotheses. -/
def stage0MarginPrices_of_spatial_reconstruction
    [T2Space M] {C Θ V J : Type*} [Fintype C] [Fintype J] [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : C → Measure Θ} {φ : C → Θ → V} {N : ℕ}
    (L : Site) (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
    (original : C → Θ → FixedGaussianMaterial L) (t : C → Θ → ℝ)
    (m depth r S : ℕ) (depthPaid : nativeGridFeedbackDepth n r + 1 ≤ S)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1 / 40)
    (tag : C → J) (index : C → Fin n → ℤ) (unique : Injective (fun c ↦ (tag c, index c)))
    (coordinate : «ι» → X → J → Fin n → ℝ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin (Fintype.card (C × Fin N)),
      t (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2) ≤
        (radius : ℝ) ^ 2)
    («near» : ∀ b z, z ∈ L.obs b →
      ∀ a ∈ activeIntegerPacketModes L.chart
        (fun a : Fin (Fintype.card (C × Fin N)) ↦
          (original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).source)
        (fun a ↦
          (original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).body)
        b z,
      ∀ j, |coordinate b z (tag (spatialPrimaryIndex C N a).1) j - (index (spatialPrimaryIndex C N a).1 j : ℝ)| ≤
        (halo : ℝ) * L.amplitude ^ (-(δ + ν)))
    (raw : ∀ a : Fin (Fintype.card (C × Fin N)),
      let mat := original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)
      SampledGaussianMaterial mat.chart mat.body (mat.onManifold mat.nativeReal) (mat.onManifold mat.nativeImag)
        (mat.extension.phase ∘ (mat.chart.symm : X → M)) ((mat.width : ℝ) ^ 2) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin (Fintype.card (C × Fin N)),
      ((original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).width : ℝ) ≤ 1)
    (band : ∀ a : Fin (Fintype.card (C × Fin N)),
      L.δ ≤ ((original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).width : ℝ) ^ 2)
    (buffer : Pos)
    (bufferRatio : ∀ a : Fin (Fintype.card (C × Fin N)),
      ((original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).width : ℝ) / buffer ≤
        L.amplitude ^ (physicalFeedbackMargin r))
    (row : Fin (Fintype.card (C × Fin N)) → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin (Fintype.card (C × Fin N)),
      let mat := original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)
      ∀ x ∈ mat.body, ∀ u v, mat.spatialSite.sourceProjection L.reference L.σ u v =ᶠ[𝓝 x]
        (((mat.width : ℝ) ^ 2) * ((mat.width : ℝ) / buffer) ^ S) • row a u v)
    (regular : ∀ a : Fin (Fintype.card (C × Fin N)),
      let mat := original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)
      ∀ x ∈ mat.body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin (Fintype.card (C × Fin N)),
      let mat := original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)
      ∀ x ∈ mat.body, ∀ k ≤ m, ∀ u v, L.δ ^ k * ‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E : ℝ) * ‖u‖ * ‖v‖)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let space := fun _ : C ↦ L.amplitude ^ ((n : ℝ) * δ)
    let A := spatialPrimaryTotalPrice n (Fintype.card J) N halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g * spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m * E
    let Gₚ := fun c ↦ (spatialGaussianOriginal original c).reweight (t c)
    let waveₚ := fun a : Fin (Fintype.card (C × Fin N)) ↦
      ((original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).width : ℝ) ^ 2
    Stage0MarginPrices
      ((fixedLabelCells (Fintype.card (C × Fin N))).weightField (spatialPrimaryLaw R space) id
        (spatialPrimaryRaw R Gₚ) waveₚ)
      L.reference (L.chart b) z m L.σ L.amplitude L.δ (A * P) (A * Q) (spatialPrimaryLoss n δ ν) := by
  intro space A g P Q Gₚ waveₚ
  let cost := spatialPrimaryCosts_of_reconstruction L R original t m depth r S depthPaid δ ν hδ hν reserve
    tag index unique coordinate halo radius freq shape E intensity «near» raw profile frequency small band
    buffer bufferRatio row reconstructed regular jet
  refine stage0MarginPrices_of_sampledPrimaryCosts (fixedLabelCells (Fintype.card (C × Fin N)))
    (spatialPrimaryLaw R space) id (spatialPrimaryRaw R Gₚ) waveₚ cost ?_ b z hz
  intro b' z' hz'
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g :=
      zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g).1
    unfold packetTransitionPrice; positivity
  have hP0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  let cap : ℝ≥0 := ⟨P, hP0⟩
  let occ := activeIntegerPacketModes L.chart
    (fun a : Fin (Fintype.card (C × Fin N)) ↦
      (original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).source)
    (fun a ↦
      (original (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)).body)
    b' z'
  have hsum :
      (∑ a : Fin (Fintype.card (C × Fin N)), cost.value b' z' a) =
        ∑ a ∈ occ, Real.sqrt (spatialPrimaryMass R space a) *
          Real.sqrt (t (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2)) * P := by
    change (∑ a : Fin (Fintype.card (C × Fin N)),
        (Real.sqrt (spatialPrimaryMass R space a) *
          Real.sqrt (t (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2))) *
        (if a ∈ occ then P else 0)) = _
    simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  exact hsum.trans_le (spatialPrimary_grid_fee R occ tag index unique (coordinate b' z') L.amplitude δ ν L.positive L.small
    hδ hν halo radius cap
    (fun a ↦ t (spatialPrimaryIndex C N a).1 ((R (spatialPrimaryIndex C N a).1).node (spatialPrimaryIndex C N a).2))
    (fun _ ↦ P) (fun a _ ↦ intensity a) (fun _ _ ↦ le_rfl) («near» b' z' hz'))

/-- **Gap A (Direct Right-Register `PhysicalBand.total` Primary + Margin Builder)**:
Given a `PhysicalBand` refinement family `family : I → PhysicalBand n M` with weights `s : I → ℝ`
and per-mode native/strain bounds whose active sum satisfies `∑ value ≤ K₀ * h^(-ε₀)`
(with `ε₀ ≤ 1/40`) and `∑ error ≤ L₀ * h^(13/8)`, directly constructs:
1. `SampledPrimaryCosts` for `PhysicalBand.total family s`,
2. Right-register `PrimaryFeedbackComponents` on `Sum.inr` (`HasSomeRightLabel`, `mean = 0`,
   smooth `imagField`), AND
3. `Stage0MarginPrices` at exact margin `ε₀`! -/
def physicalBand_total_primaryCosts_and_margin
    {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ)
    (site : Site) (m d : ℕ) {K₀ L₀ ε₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hε₀ : ε₀ ≤ 1 / 40)
    (value : «ι» → X → Fin (Fintype.card (PhysicalBand.Label family)) → ℝ)
    (error : «ι» → X → ℕ → Fin (Fintype.card (PhysicalBand.Label family)) → ℝ)
    (wave_ne : ∀ a, PhysicalBand.wave family a ≠ 0)
    (native : ∀ b z, z ∈ site.obs b → ∀ a,
      NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ
        ((PhysicalBand.total family s).weight.realField a) (value b z a) ∧
      NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ
        ((PhysicalBand.total family s).weight.imagField a) (value b z a))
    (homogeneous : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference ((PhysicalBand.total family s).weight.realField a)) y)
        z k site.δ (error b z k a * (‖u‖ * ‖v‖))))
    (hVal : ∀ b z, z ∈ site.obs b → ∑ a, value b z a ≤ K₀ * site.amplitude ^ (-ε₀))
    (hErr : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∑ a, error b z k a ≤ L₀ * site.amplitude ^ (13 / 8 : ℝ)) :
    Σ' (P : PrimaryFeedbackComponents site m K₀ L₀),
      P.selected = relabelToRight (PhysicalBand.total family s) ∧
      HasSomeRightLabel P.selected ∧
      P.selected.weight.mean = 0 ∧
      (∀ j, ContMDiff IM IY ∞ (P.modes j).imagField) ∧
      (∀ b z, z ∈ site.obs b →
        Real.sqrt site.amplitude * (P.data.meanValue b z + ∑ a, P.data.packetValue b z a) ≤
          K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀)) ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (Stage0MarginPrices P.selected.weight site.reference (site.chart b) z m
          site.σ site.amplitude site.δ K₀ L₀ ε₀)) := by
  let cells := fixedLabelCells (Fintype.card (PhysicalBand.Label family))
  let law := primaryAtomicLaw (PhysicalBand.mass family s)
  let raw := PhysicalBand.raw family
  let wv := PhysicalBand.wave family
  have hpos := site.positive
  have h1 := site.small
  have hmoveMargin (b : «ι») (z : X) (hz : z ∈ site.obs b) :
      Real.sqrt site.amplitude * ∑ a, value b z a ≤ K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀) := by
    calc
      Real.sqrt site.amplitude * ∑ a, value b z a
          ≤ Real.sqrt site.amplitude * (K₀ * site.amplitude ^ (-ε₀)) :=
            mul_le_mul_of_nonneg_left (hVal b z hz) (Real.sqrt_nonneg _)
      _ = K₀ * (site.amplitude ^ (1 / 2 : ℝ) * site.amplitude ^ (-ε₀)) := by
            rw [Real.sqrt_eq_rpow]; ring
      _ = K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀) := by
            rw [← Real.rpow_add hpos, sub_eq_add_neg]
  let cost : SampledPrimaryCosts cells law id raw wv site m d K₀ L₀ :=
    { value := value
      error := error
      wave_ne := wave_ne
      native := native
      homogeneous := homogeneous
      movement := by
        intro b z hz
        rw [pow_one, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hδ0 : site.δ ^ (-3 * (0 : ℝ) / 2) = 1 := by simp
        rw [hδ0, mul_one, zero_add]
        exact (hmoveMargin b z hz).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hpos h1 (by linarith)) hK₀)
      comparison := by
        intro b z hz k hk
        rw [pow_one, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc
          Real.sqrt site.amplitude * ∑ a, error b z k a
              ≤ Real.sqrt site.amplitude * (L₀ * site.amplitude ^ (13 / 8 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hErr b z hz k hk) (Real.sqrt_nonneg _)
          _ = L₀ * (site.amplitude ^ (1 / 2 : ℝ) * site.amplitude ^ (13 / 8 : ℝ)) := by
                rw [Real.sqrt_eq_rpow]; ring
          _ = L₀ * site.amplitude ^ (2 + 1 / 8 : ℝ) := by
                rw [← Real.rpow_add hpos]; congr 2; norm_num }
  let P := sampledPrimaryCosts_componentsRight cells law id raw wv cost
  refine ⟨P, rfl, sampledPrimaryCosts_componentsRight_hasSomeRightLabel cells law id raw wv cost,
    rfl, sampledPrimaryCosts_componentsRight_imagSmooth cells law id raw wv cost, ?_, ?_⟩
  · intro b z hz
    change Real.sqrt site.amplitude * (0 + ∑ a, value b z a) ≤ K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀)
    rw [zero_add]
    exact hmoveMargin b z hz
  · intro b z hz
    exact ⟨stage0MarginPrices_of_sampledPrimaryCosts cells law id raw wv cost hVal b z hz⟩

end PrimaryMarginGapA

/-! ## Section 3: Choice B (`A_tight = C_A * δ^(-3) * h^(-2 * L_A * τ)`) Arithmetic & Bridges -/

section ChoiceBTightAmplitude

/-- **Choice B (`τ`-scaled) two-scale fine amplitude** `A_tight = C_A * δ^(-3) * h^(-2 * L_A * τ)`.
Simultaneously compatible with:
1. Native `prepaidGridBook` `observedVelocityWindow` at `prior = 1` (`|√A_tight| ≤ ⟨√C_A, L_A⟩.value h δ τ 1`),
2. Stage-1 `QuarticWeightPrices 1 0 (√A_tight • P₀)` (`ε₀ + L_A * τ ≤ 1/40`, `3/2 * e_δ + L_A * τ ≤ 1/2`),
3. Stage-2 `MaterialGridMeanData ... 2` (`ε_m + 2 * L_A * τ ≤ 1/40`, `3 * e_δ + 2 * L_A * τ ≤ 1`). -/
def tightTwoScaleAmplitude (C_A h δ τ L_A : ℝ) : ℝ :=
  C_A * δ ^ (-3 : ℝ) * h ^ (-2 * L_A * τ)

theorem tightTwoScaleAmplitude_pos {C_A h δ τ L_A : ℝ}
    (hC : 0 < C_A) (hh : 0 < h) (hδ : 0 < δ) :
    0 < tightTwoScaleAmplitude C_A h δ τ L_A := by
  unfold tightTwoScaleAmplitude
  exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hδ _)) (Real.rpow_pos_of_pos hh _)

theorem tightTwoScaleAmplitude_nonneg {C_A h δ τ L_A : ℝ}
    (hC : 0 ≤ C_A) (hh : 0 ≤ h) (hδ : 0 ≤ δ) :
    0 ≤ tightTwoScaleAmplitude C_A h δ τ L_A := by
  unfold tightTwoScaleAmplitude
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hδ _)) (Real.rpow_nonneg hh _)

theorem sqrt_tightTwoScaleAmplitude {C_A h δ τ L_A : ℝ}
    (hC : 0 ≤ C_A) (hh : 0 < h) (hδ : 0 < δ) :
    Real.sqrt (tightTwoScaleAmplitude C_A h δ τ L_A) =
      Real.sqrt C_A * h ^ (-(L_A * τ)) * δ ^ (-3 / 2 : ℝ) := by
  unfold tightTwoScaleAmplitude
  rw [Real.sqrt_mul (mul_nonneg hC (Real.rpow_nonneg hδ.le _)), Real.sqrt_mul hC,
    Real.sqrt_eq_rpow (δ ^ (-3 : ℝ)), Real.sqrt_eq_rpow (h ^ (-2 * L_A * τ)),
    ← Real.rpow_mul hδ.le, ← Real.rpow_mul hh.le]
  have h1 : (-3 : ℝ) * (1 / 2 : ℝ) = -3 / 2 := by ring
  have h2 : (-2 * L_A * τ) * (1 / 2 : ℝ) = -(L_A * τ) := by ring
  rw [h1, h2]
  ring

/-- `√A_tight` natively pays `ForcingSeedRate.value h δ τ 1` for rate `⟨√C_A, L_A⟩`, directly
feeding `observedVelocityWindow_scale_promote`! -/
theorem sqrt_tightTwoScaleAmplitude_pays_rate {C_A : ℝ≥0} {L_A : ℝ≥0} {h δ τ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    let rate_c : ForcingSeedRate := ⟨⟨Real.sqrt (C_A : ℝ), Real.sqrt_nonneg _⟩, L_A⟩
    |Real.sqrt (tightTwoScaleAmplitude C_A h δ τ L_A)| ≤ rate_c.value h δ τ 1 := by
  intro rate_c
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    sqrt_tightTwoScaleAmplitude (NNReal.coe_nonneg C_A) hh hδ]
  unfold ForcingSeedRate.value
  simp only [rate_c, Nat.cast_one, mul_one]
  exact le_of_eq (by rw [neg_mul]; rfl)

/-- Automatic error-factor bound `√h * √A_tight ≤ √C_A` whenever `δ = h ^ e_δ` and
`3 / 2 * e_δ + L_A * τ ≤ 1 / 2` (holds with huge slack since `e_δ ≈ blockExponent r ≤ 1/32768`). -/
theorem sqrt_mul_sqrt_tightTwoScaleAmplitude_le {C_A h e_δ τ L_A : ℝ}
    (hC : 0 ≤ C_A) (hh : 0 < h) (h1 : h ≤ 1)
    (hExp : 3 / 2 * e_δ + L_A * τ ≤ 1 / 2) :
    Real.sqrt h * Real.sqrt (tightTwoScaleAmplitude C_A h (h ^ e_δ) τ L_A) ≤ Real.sqrt C_A := by
  have hδ : 0 < h ^ e_δ := Real.rpow_pos_of_pos hh _
  rw [sqrt_tightTwoScaleAmplitude hC hh hδ, ← Real.rpow_mul hh.le, Real.sqrt_eq_rpow h]
  have hcombine :
      h ^ (1 / 2 : ℝ) * (Real.sqrt C_A * h ^ (-(L_A * τ)) * h ^ (e_δ * (-3 / 2 : ℝ))) =
        Real.sqrt C_A * h ^ (1 / 2 - (3 / 2 * e_δ + L_A * τ)) := by
    have hpow : h ^ (1 / 2 : ℝ) * h ^ (-(L_A * τ)) * h ^ (e_δ * (-3 / 2 : ℝ)) =
        h ^ (1 / 2 - (3 / 2 * e_δ + L_A * τ)) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1; ring
    calc
      h ^ (1 / 2 : ℝ) * (Real.sqrt C_A * h ^ (-(L_A * τ)) * h ^ (e_δ * (-3 / 2 : ℝ)))
          = Real.sqrt C_A * (h ^ (1 / 2 : ℝ) * h ^ (-(L_A * τ)) * h ^ (e_δ * (-3 / 2 : ℝ))) := by ring
      _ = Real.sqrt C_A * h ^ (1 / 2 - (3 / 2 * e_δ + L_A * τ)) := by rw [hpow]
  rw [hcombine]
  have hle1 : h ^ (1 / 2 - (3 / 2 * e_δ + L_A * τ)) ≤ 1 :=
    Real.rpow_le_one hh.le h1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Automatic Stage-2 mean error-factor bound `h * A_tight ≤ C_A` whenever `δ = h ^ e_δ` and
`3 * e_δ + 2 * L_A * τ ≤ 1`. -/
theorem mul_tightTwoScaleAmplitude_le {C_A h e_δ τ L_A : ℝ}
    (hC : 0 ≤ C_A) (hh : 0 < h) (h1 : h ≤ 1)
    (hExp : 3 * e_δ + 2 * L_A * τ ≤ 1) :
    h * tightTwoScaleAmplitude C_A h (h ^ e_δ) τ L_A ≤ C_A := by
  unfold tightTwoScaleAmplitude
  rw [← Real.rpow_mul hh.le]
  have hpow : h * (h ^ (e_δ * (-3 : ℝ)) * h ^ (-2 * L_A * τ)) =
      h ^ (1 - (3 * e_δ + 2 * L_A * τ)) := by
    calc
      h * (h ^ (e_δ * (-3 : ℝ)) * h ^ (-2 * L_A * τ))
          = h ^ (1 : ℝ) * h ^ (e_δ * (-3 : ℝ)) * h ^ (-2 * L_A * τ) := by
            rw [Real.rpow_one]; ring
      _ = h ^ ((1 : ℝ) + e_δ * (-3 : ℝ) + (-2 * L_A * τ)) := by
            rw [← Real.rpow_add hh, ← Real.rpow_add hh]
      _ = h ^ (1 - (3 * e_δ + 2 * L_A * τ)) := by congr 1; ring
  have hcombine :
      h * (C_A * h ^ (e_δ * (-3 : ℝ)) * h ^ (-2 * L_A * τ)) =
        C_A * h ^ (1 - (3 * e_δ + 2 * L_A * τ)) := by
    calc
      h * (C_A * h ^ (e_δ * (-3 : ℝ)) * h ^ (-2 * L_A * τ))
          = C_A * (h * (h ^ (e_δ * (-3 : ℝ)) * h ^ (-2 * L_A * τ))) := by ring
      _ = C_A * h ^ (1 - (3 * e_δ + 2 * L_A * τ)) := by rw [hpow]
  rw [hcombine]
  have hle1 : h ^ (1 - (3 * e_δ + 2 * L_A * τ)) ≤ 1 :=
    Real.rpow_le_one hh.le h1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hle1 hC).trans_eq (mul_one _)

section ChoiceBPromotions

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Site" => MixedPhysicalSite Reg «ι» n M

/-- **Choice-B Stage-0 → Stage-1 `QuarticWeightPrices` promotion** for `P = √A_tight • P₀`. -/
def quarticWeightPrices_stage1_of_tightAmplitude
    {P₀ : QuarticWeight n M} (hImag : ∀ j, ContMDiff IM IY ∞ (P₀.imagField j))
    {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {σ h e_δ τ L_A C_A K₀ L₀ ε₀ : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hC : 0 ≤ C_A) (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀)
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * e_δ + L_A * τ ≤ 1 / 2)
    (p₀ : Stage0MarginPrices P₀ F e z m σ h (h ^ e_δ) K₀ L₀ ε₀) :
    QuarticWeightPrices 1 (0 : Tensor)
      (scaleQuarticWeight P₀ (Real.sqrt (tightTwoScaleAmplitude C_A h (h ^ e_δ) τ L_A)))
      F e z m (Real.sqrt h) σ h (h ^ e_δ) (Real.sqrt C_A * K₀) (Real.sqrt C_A * L₀) := by
  have hδ : 0 < h ^ e_δ := Real.rpow_pos_of_pos hh _
  have habs : |Real.sqrt (tightTwoScaleAmplitude C_A h (h ^ e_δ) τ L_A)| =
      Real.sqrt (tightTwoScaleAmplitude C_A h (h ^ e_δ) τ L_A) :=
    abs_of_nonneg (Real.sqrt_nonneg _)
  refine quarticWeightPrices_stage1_of_stage0_scale hImag hF he hz hh h1 hδ hK₀ hL₀
    (Real.sqrt_nonneg _) ?_ hMargin ?_ p₀
  · rw [habs]
    exact le_of_eq (sqrt_tightTwoScaleAmplitude hC hh hδ)
  · rw [habs]
    exact sqrt_mul_sqrt_tightTwoScaleAmplitude_le hC hh h1 hExp

/-- **One-Shot Choice-B Stage-2 `MaterialGridMeanData` Closure from `PhysicalBand.total`**.
Directly bridges a Stage-0 `MaterialGridMeanData` for `PhysicalBand.total family s` (such as
produced by `PhysicalBand.first_mean_by_refinement` on the rescaled demand
`A_tight⁻¹ • mixedFourthZeroTensor live A B C`) to Stage-2 `MaterialGridMeanData` on the
two-scale family `(A, B + √A_tight • relabelToRight (total family s), C + R)`! -/
def materialGridMeanData_stage2_of_tight_right_bands
    {I J F : Type*} {S : Type} {q : ℕ} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq «ι»]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (βb : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost rawCost₀ : NativeGridSeedCosts)
    (A B C R V₀ Z₀ : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (hR : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    (family : I → PhysicalBand n M) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    {C_A τ L_A C₀ ε_m : ℝ}
    (hC : 0 < C_A) (hC₀ : 0 ≤ C₀)
    (hMargin : ε_m + 2 * L_A * τ ≤ 1 / 40)
    (hExp : 3 * site.exponent + 2 * L_A * τ ≤ 1)
    (hMoveCap : C_A * C₀ ≤ (rawCost.meanMovement 2 : ℝ))
    (hErrCap : C_A * (rawCost₀.meanError 0 : ℝ) ≤ (rawCost.meanError 2 : ℝ))
    (mean₀ : MaterialGridMeanData (q := q) j βb basis
      ({ site with
          demand := smulSymTensor
            (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A)⁻¹
            (mixedFourthZeroTensor (site.withMaterialPhases phase wave) A B C) } : Site)
      phase wave r m rawRates rawCost₀ (PhysicalBand.total family s) V₀ Z₀ 0)
    (hval₀ : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      site.amplitude * mean₀.value a z ≤ C₀ * (site.amplitude ^ (1 - ε_m) * site.δ ^ (-3 / 2 : ℝ))) :
    let P₀ := relabelToRight (PhysicalBand.total family s)
    let A_tight := tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A
    MaterialGridMeanData (q := q) j βb basis site phase wave r m rawRates rawCost
      A (appendMixedWeight B (scaleMixedWeight P₀ (Real.sqrt A_tight))) (appendMixedWeight C R) 2 := by
  intro P₀ A_tight
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hApos : 0 < A_tight := tightTwoScaleAmplitude_pos hC site.positive hδpos
  let auxSite : Site :=
    { site with
        demand := smulSymTensor A_tight⁻¹
          (mixedFourthZeroTensor (site.withMaterialPhases phase wave) A B C) }
  let meanRight : MaterialGridMeanData (q := q) j βb basis auxSite phase wave r m rawRates rawCost₀
      P₀ V₀ Z₀ 0 :=
    materialGridMeanData_stage0_relabelToRight j βb basis auxSite phase wave r m rawRates rawCost₀
      family s hs V₀ Z₀ mean₀
  have hAvel : A_tight ≤ C_A * site.amplitude ^ (-(2 * L_A * τ)) * site.δ ^ (-3 : ℝ) := by
    unfold A_tight tightTwoScaleAmplitude
    have hneg : -2 * L_A * τ = -(2 * L_A * τ) := by ring
    rw [hneg]
    exact le_of_eq (by ring)
  have hAerr : site.amplitude * A_tight ≤ C_A :=
    mul_tightTwoScaleAmplitude_le hC.le site.positive site.small hExp
  exact materialGridMeanData_stage2_of_aux_stage0_data j βb basis site phase wave r m rawRates
    rawCost rawCost₀ A B P₀ C R V₀ Z₀ hA hB (relabelToRight_hasSomeRightLabel _)
    (physicalBand_total_mean_zero family s) (physicalBand_total_imagSmooth family s)
    hR hRmean hApos hC.le hC₀ hAvel hAerr hMargin hMoveCap hErrCap meanRight hval₀

end ChoiceBPromotions
end ChoiceBTightAmplitude

/-! ## Section 4: Gap B Core — `RegisteredSplitStage` → `QuarticWeightPrices` &
`QuarticComponentSolve` Superposition / Stage-1 Promotion -/

section ComponentSolveGlue

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- **Direct singleton `QuarticComponentSolve` → pointwise `QuarticWeightPrices` bridge.** -/
theorem quarticWeightPrices_of_quarticComponentSolve
    {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X}
    {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ} {t σ h v K L : ℝ}
    {W : QuarticWeight n M}
    (raw : QuarticComponentSolve chart obs i H F m t σ h v K L {W})
    (b : «ι») (z : X) (hz : z ∈ obs b) :
    Nonempty (QuarticWeightPrices i H W F (chart b) z m t σ h v K L) := by
  obtain ⟨W', hmem, hprices⟩ := QuarticComponentSolve.exists_weight raw
  have hEq : W' = W := hmem
  subst hEq
  exact hprices b z hz

/-- **Direct `RegisteredSplitStage` → pointwise `QuarticWeightPrices` bridge** at price `(5, 5)`. -/
theorem quarticWeightPrices_of_registeredSplitStage
    {κ J S F Cut : Type*} {q : ℕ} [DecidableEq κ] [Fintype J] [DecidableEq J] [Fintype Cut]
    [T2Space M] [CompactSpace M] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost U V Z i Cut)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    Nonempty (QuarticWeightPrices i.succ
      (mixedLowerForcing (site.withMaterialPhases phase wave).demand U.weight V.weight Z.weight i)
      A.output.weight (site.withMaterialPhases phase wave).reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5) :=
  quarticWeightPrices_of_quarticComponentSolve A.solve b z hz

/-! ### Private local analytic primitives for `QuarticComponentSolve` superposition & scaling -/

private theorem linearStrain_add_glue (σ : ℝ) (F P Q : M → Y)
    (hP : ContMDiff IM IY ∞ P) (hQ : ContMDiff IM IY ∞ Q) (x : M) (u v : TangentSpace IM x) :
    linearStrain (I := IM) σ F (P + Q) x u v =
      linearStrain (I := IM) σ F P x u v + linearStrain (I := IM) σ F Q x u v := by
  have hadd : actualVelocity (I := IM) (P + Q) x =
      actualVelocity (I := IM) P x + actualVelocity (I := IM) Q x := by
    unfold actualVelocity
    exact ambientDerivative_add P Q hP hQ x
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (P + Q) x v) +
      inner ℝ (actualVelocity (I := IM) (P + Q) x u) (actualVelocity (I := IM) F x v)) =
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) P x v) +
      inner ℝ (actualVelocity (I := IM) P x u) (actualVelocity (I := IM) F x v)) +
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) Q x v) +
      inner ℝ (actualVelocity (I := IM) Q x u) (actualVelocity (I := IM) F x v))
  rw [hadd]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

private theorem linearStrain_smul_glue (σ c : ℝ) (F P : M → Y)
    (hP : ContMDiff IM IY ∞ P) (x : M) (u v : TangentSpace IM x) :
    linearStrain (I := IM) σ F (c • P) x u v = c * linearStrain (I := IM) σ F P x u v := by
  have hsmul : actualVelocity (I := IM) (c • P) x = c • actualVelocity (I := IM) P x :=
    ambientDerivative_const_rescale P hP c x
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (c • P) x v) +
      inner ℝ (actualVelocity (I := IM) (c • P) x u) (actualVelocity (I := IM) F x v)) =
    c * (σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) P x v) +
      inner ℝ (actualVelocity (I := IM) P x u) (actualVelocity (I := IM) F x v)))
  rw [hsmul]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem quartic_path_deriv_smul_glue (F P : M → Y) (hF : ContMDiff IM IY ∞ F)
    (hP : ContMDiff IM IY ∞ P) (e : OpenPartialHomeomorph M X) (a d y : X) (c : ℝ) :
    deriv (fun t : ℝ ↦ quarticPacketComponent e a d
        (inducedMetric (I := IM) (fun x ↦ F x + t • (c • P) x)) y) 0 =
      c * deriv (fun t : ℝ ↦ quarticPacketComponent e a d
        (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y) 0 := by
  have h1 := deriv_actual_metric_path F (c • P) hF (contMDiff_const_rescale P hP c)
    (e.symm y) (inverseChartTangent e y a) (inverseChartTangent e y d)
  have h2 := deriv_actual_metric_path F P hF hP
    (e.symm y) (inverseChartTangent e y a) (inverseChartTangent e y d)
  change deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ F x + t • (c • P) x)
      (e.symm y) (inverseChartTangent e y a) (inverseChartTangent e y d)) 0 =
    c * deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ F x + t • P x)
      (e.symm y) (inverseChartTangent e y a) (inverseChartTangent e y d)) 0
  rw [h1, h2]
  have hsmul : actualVelocity (I := IM) (c • P) (e.symm y) =
      c • actualVelocity (I := IM) P (e.symm y) :=
    ambientDerivative_const_rescale P hP c (e.symm y)
  change inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
      (actualVelocity (I := IM) (c • P) (e.symm y) (inverseChartTangent e y d)) +
    inner ℝ (actualVelocity (I := IM) (c • P) (e.symm y) (inverseChartTangent e y a))
      (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d)) =
    c * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
      (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y d)) +
    inner ℝ (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y a))
      (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d)))
  rw [hsmul]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem nativePacketBound_add_glue
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) (m : ℕ) {δ C₁ C₂ : ℝ} (hδ : 0 ≤ δ)
    {f₁ f₂ : M → Y} (hf₁ : ContMDiff IM IY ∞ f₁) (hf₂ : ContMDiff IM IY ∞ f₂)
    (b₁ : NativePacketBound e z m δ f₁ C₁) (b₂ : NativePacketBound e z m δ f₂ C₂) :
    NativePacketBound e z m δ (f₁ + f₂) (C₁ + C₂) := by
  refine ⟨(norm_add_le (f₁ (e.symm z)) (f₂ (e.symm z))).trans (add_le_add b₁.1 b₂.1), ?_⟩
  intro k hk
  have reg₁ := ((hf₁.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
    (show ((k + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have reg₂ := ((hf₂.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
    (show ((k + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  change δ ^ k * ‖iteratedFDerivWithin ℝ (k + 1)
    ((f₁ ∘ (e.symm : X → M)) + (f₂ ∘ (e.symm : X → M))) e.target z‖ ≤ C₁ + C₂
  rw [iteratedFDerivWithin_add_apply reg₁ reg₂ e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)).trans
    ((mul_add _ _ _).le.trans (add_le_add (b₁.2 k hk) (b₂.2 k hk)))

private theorem nativePacketBound_smul_glue
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) (m : ℕ) {δ C : ℝ} (c : ℝ)
    {f : M → Y} (hf : ContMDiff IM IY ∞ f)
    (b : NativePacketBound e z m δ f C) :
    NativePacketBound e z m δ (c • f) (|c| * C) := by
  refine ⟨?_, ?_⟩
  · change ‖c • f (e.symm z)‖ ≤ |c| * C
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left b.1 (abs_nonneg c)
  · intro k hk
    have reg := ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
      (show ((k + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    change δ ^ k * ‖iteratedFDerivWithin ℝ (k + 1) (c • (f ∘ (e.symm : X → M))) e.target z‖ ≤ |c| * C
    rw [iteratedFDerivWithin_const_smul_apply reg e.open_target.uniqueDiffOn hz,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ k * (|c| * ‖iteratedFDerivWithin ℝ (k + 1) (f ∘ (e.symm : X → M)) e.target z‖)
          = |c| * (δ ^ k * ‖iteratedFDerivWithin ℝ (k + 1) (f ∘ (e.symm : X → M)) e.target z‖) := by ring
      _ ≤ |c| * C := mul_le_mul_of_nonneg_left (b.2 k hk) (abs_nonneg c)

private def quarticComponentJet_add {f₁ f₂ : X → ℝ} {z : X} {k : ℕ} {δ fee₁ fee₂ : ℝ}
    (hδ : 0 ≤ δ) (j₁ : QuarticComponentJet f₁ z k δ fee₁) (j₂ : QuarticComponentJet f₂ z k δ fee₂) :
    QuarticComponentJet (fun y ↦ f₁ y + f₂ y) z k δ (fee₁ + fee₂) := by
  let O := j₁.window ∩ j₂.window
  have hO : IsOpen O := j₁.isOpen.inter j₂.isOpen
  have hz : z ∈ O := ⟨j₁.mem, j₂.mem⟩
  have r₁ : ContDiffWithinAt ℝ k f₁ O z := j₁.reg.mono Set.inter_subset_left
  have r₂ : ContDiffWithinAt ℝ k f₂ O z := j₂.reg.mono Set.inter_subset_right
  refine ⟨O, hO, hz, r₁.add r₂, ?_⟩
  change δ ^ k * ‖iteratedFDerivWithin ℝ k (f₁ + f₂) O z‖ ≤ fee₁ + fee₂
  rw [iteratedFDerivWithin_add_apply r₁ r₂ hO.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)).trans
    ((mul_add _ _ _).le.trans (add_le_add (j₁.restrict_bound hO hz) (j₂.restrict_bound hO hz)))

private def quarticComponentJet_scale_glue {f : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (c : ℝ) (j : QuarticComponentJet f z k δ fee) :
    QuarticComponentJet (fun y ↦ c * f y) z k δ (|c| * fee) := by
  refine ⟨j.window, j.isOpen, j.mem, j.reg.const_smul c, ?_⟩
  change δ ^ k * ‖iteratedFDerivWithin ℝ k (c • f) j.window z‖ ≤ |c| * fee
  rw [iteratedFDerivWithin_const_smul_apply j.reg j.isOpen.uniqueDiffOn j.mem,
    norm_smul, Real.norm_eq_abs]
  calc
    δ ^ k * (|c| * ‖iteratedFDerivWithin ℝ k f j.window z‖)
        = |c| * (δ ^ k * ‖iteratedFDerivWithin ℝ k f j.window z‖) := by ring
    _ ≤ |c| * fee := mul_le_mul_of_nonneg_left j.bound (abs_nonneg c)

private def quarticComponentJet_congr_eq {f g : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (h : ∀ y, f y = g y) (j : QuarticComponentJet f z k δ fee) :
    QuarticComponentJet g z k δ fee where
  window := j.window
  isOpen := j.isOpen
  mem := j.mem
  reg := (funext h : f = g) ▸ j.reg
  bound := (funext h : f = g) ▸ j.bound

/-- **Component-data additive superposition** of `D₁` and `D₂` across `Fin (N₁ + N₂)`. -/
def appendQuarticComponentData {N₁ N₂ : ℕ}
    (D₁ : QuarticComponentData n «ι» N₁) (D₂ : QuarticComponentData n «ι» N₂) :
    QuarticComponentData n «ι» (N₁ + N₂) where
  wavelength a := Sum.elim D₁.wavelength D₂.wavelength (finSumFinEquiv.symm a)
  carrier b a := Sum.elim (D₁.carrier b) (D₂.carrier b) (finSumFinEquiv.symm a)
  principal b a := Sum.elim (D₁.principal b) (D₂.principal b) (finSumFinEquiv.symm a)
  meanValue b z := D₁.meanValue b z + D₂.meanValue b z
  packetValue b z a := Sum.elim (D₁.packetValue b z) (D₂.packetValue b z) (finSumFinEquiv.symm a)
  meanError b z k := D₁.meanError b z k + D₂.meanError b z k
  packetError b z k a := Sum.elim (D₁.packetError b z k) (D₂.packetError b z k) (finSumFinEquiv.symm a)

private theorem quarticWeight_ext_sameCount {N : ℕ}
    {m₁ m₂ : M → Y} {r₁ r₂ i₁ i₂ : Fin N → M → Y}
    {ms₁ ms₂} {rs₁ rs₂} {w₁ w₂ : Fin N → ℝ}
    (hm : m₁ = m₂) (hr : r₁ = r₂) (hi : i₁ = i₂) (hw : w₁ = w₂) :
    (⟨N, m₁, r₁, i₁, ms₁, rs₁, w₁⟩ : QuarticWeight n M) = ⟨N, m₂, r₂, i₂, ms₂, rs₂, w₂⟩ := by
  subst hm hr hi hw; rfl

/-- **Gap B Core: Full Additive Superposition of Singleton `QuarticComponentSolve`**
for ANY stage `i : Fin 4` and ANY forcings `H₁, H₂ : TensorSection`:
combines `(H₁, K₁, L₁, {W₁})` + `(H₂, K₂, L₂, {W₂})` into
`(H₁ + H₂, K₁ + K₂, L₁ + L₂, {appendQuarticWeight W₁ W₂})`. -/
theorem quarticComponentSolve_append
    {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X}
    (he : ∀ b, chart b ∈ IsManifold.maximalAtlas IM ∞ M)
    (hobs : ∀ b, obs b ⊆ (chart b).target)
    {i : Fin 4} {H₁ H₂ : Tensor} {F : M → Y}
    {m : ℕ} {t σ h v K₁ L₁ K₂ L₂ : ℝ} (hv : 0 ≤ v)
    {W₁ W₂ : QuarticWeight n M}
    (raw₁ : QuarticComponentSolve chart obs i H₁ F m t σ h v K₁ L₁ {W₁})
    (raw₂ : QuarticComponentSolve chart obs i H₂ F m t σ h v K₂ L₂ {W₂}) :
    QuarticComponentSolve chart obs i (H₁ + H₂) F m t σ h v (K₁ + K₂) (L₁ + L₂)
      {appendQuarticWeight W₁ W₂} := by
  classical
  obtain ⟨N₁, D₁, means₁, modes₁, hsub₁, hdeg₁, herr₁, ⟨P₁, hP₁, hmean₁⟩, hmod₁⟩ := raw₁
  obtain ⟨N₂, D₂, means₂, modes₂, hsub₂, hdeg₂, herr₂, ⟨P₂, hP₂, hmean₂⟩, hmod₂⟩ := raw₂
  choose V₁ hV₁ hmode₁ using hmod₁ P₁ hP₁ hmean₁
  choose V₂ hV₂ hmode₂ using hmod₂ P₂ hP₂ hmean₂
  have hW₁ : QuarticWeight.fromComponents D₁.wavelength P₁ V₁ = W₁ :=
    hsub₁ ⟨P₁, hP₁, V₁, hV₁, rfl⟩
  have hW₂ : QuarticWeight.fromComponents D₂.wavelength P₂ V₂ = W₂ :=
    hsub₂ ⟨P₂, hP₂, V₂, hV₂, rfl⟩
  let P : QuarticMeanField n M := ⟨P₁.field + P₂.field, P₁.smooth.add P₂.smooth⟩
  let V : Fin (N₁ + N₂) → QuarticModeField n M :=
    fun a ↦ Sum.elim V₁ V₂ (finSumFinEquiv.symm a)
  let «D» : QuarticComponentData n «ι» (N₁ + N₂) := appendQuarticComponentData D₁ D₂
  have hW : QuarticWeight.fromComponents «D».wavelength P V = appendQuarticWeight W₁ W₂ := by
    subst hW₁ hW₂
    refine quarticWeight_ext_sameCount rfl ?_ ?_ rfl
    · funext a; dsimp only [V]; cases finSumFinEquiv.symm a <;> rfl
    · funext a; dsimp only [V]; cases finSumFinEquiv.symm a <;> rfl
  refine ⟨N₁ + N₂, «D», {P}, fun _ a ↦ {V a}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro W ⟨P', hP', V', hV', rfl⟩
    have eP : P' = P := hP'
    have eV : V' = V := funext fun a ↦ hV' a
    subst eP eV
    exact hW
  · intro b z hz
    have hsum : (∑ a : Fin (N₁ + N₂), «D».packetValue b z a) =
        (∑ a : Fin N₁, D₁.packetValue b z a) + ∑ a : Fin N₂, D₂.packetValue b z a := by
      dsimp only [«D», appendQuarticComponentData]
      rw [finSumFinEquiv.symm.sum_comp (Sum.elim (D₁.packetValue b z) (D₂.packetValue b z)),
        Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
    change |t| ^ (i.val + 1) * ((D₁.meanValue b z + D₂.meanValue b z) + ∑ a, «D».packetValue b z a) ≤ _
    rw [hsum]
    calc
      |t| ^ (i.val + 1) * ((D₁.meanValue b z + D₂.meanValue b z) +
          ((∑ a, D₁.packetValue b z a) + ∑ a, D₂.packetValue b z a))
          = |t| ^ (i.val + 1) * (D₁.meanValue b z + ∑ a, D₁.packetValue b z a) +
            |t| ^ (i.val + 1) * (D₂.meanValue b z + ∑ a, D₂.packetValue b z a) := by ring
      _ ≤ K₁ * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2)) +
          K₂ * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2)) :=
            add_le_add (hdeg₁ b z hz) (hdeg₂ b z hz)
      _ = (K₁ + K₂) * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2)) := by ring
  · intro b z hz k hk
    have hsum : (∑ a : Fin (N₁ + N₂), «D».packetError b z k a) =
        (∑ a : Fin N₁, D₁.packetError b z k a) + ∑ a : Fin N₂, D₂.packetError b z k a := by
      dsimp only [«D», appendQuarticComponentData]
      rw [finSumFinEquiv.symm.sum_comp (Sum.elim (D₁.packetError b z k) (D₂.packetError b z k)),
        Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
    change |t| ^ (i.val + 1) * ((D₁.meanError b z k + D₂.meanError b z k) + ∑ a, «D».packetError b z k a) ≤ _
    rw [hsum]
    calc
      |t| ^ (i.val + 1) * ((D₁.meanError b z k + D₂.meanError b z k) +
          ((∑ a, D₁.packetError b z k a) + ∑ a, D₂.packetError b z k a))
          = |t| ^ (i.val + 1) * (D₁.meanError b z k + ∑ a, D₁.packetError b z k a) +
            |t| ^ (i.val + 1) * (D₂.meanError b z k + ∑ a, D₂.packetError b z k a) := by ring
      _ ≤ L₁ * h ^ (2 + 1 / 8 : ℝ) + L₂ * h ^ (2 + 1 / 8 : ℝ) :=
            add_le_add (herr₁ b z hz k hk) (herr₂ b z hz k hk)
      _ = (L₁ + L₂) * h ^ (2 + 1 / 8 : ℝ) := by ring
  · intro b z hz
    refine ⟨nativePacketBound_add_glue (chart b) (he b) (hobs b hz) (m + 2) hv
      P₁.smooth P₂.smooth (hmean₁ b z hz).1 (hmean₂ b z hz).1, ?_⟩
    intro k hk a d
    obtain ⟨j₁⟩ := (hmean₁ b z hz).2 k hk a d
    obtain ⟨j₂⟩ := (hmean₂ b z hz).2 k hk a d
    have hadd := quarticComponentJet_add hv j₁ j₂
    have hfun (y : X) :
        (quarticPacketComponent (chart b) a d H₁ y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₁.field) y -
          ∑ j, (D₁.carrier b j y * D₁.principal b j a d y).re) +
        (quarticPacketComponent (chart b) a d H₂ y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₂.field) y -
          ∑ j, (D₂.carrier b j y * D₂.principal b j a d y).re) =
        quarticPacketComponent (chart b) a d (H₁ + H₂) y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P.field) y -
          ∑ j, («D».carrier b j y * «D».principal b j a d y).re := by
      have hH : quarticPacketComponent (chart b) a d (H₁ + H₂) y =
          quarticPacketComponent (chart b) a d H₁ y + quarticPacketComponent (chart b) a d H₂ y :=
        quarticPacketComponent_add (chart b) a d H₁ H₂ y
      have hS : quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P.field) y =
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₁.field) y +
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₂.field) y :=
        linearStrain_add_glue σ F P₁.field P₂.field P₁.smooth P₂.smooth
          ((chart b).symm y) (inverseChartTangent (chart b) y a) (inverseChartTangent (chart b) y d)
      have hP : (∑ j : Fin (N₁ + N₂), («D».carrier b j y * «D».principal b j a d y).re) =
          (∑ j : Fin N₁, (D₁.carrier b j y * D₁.principal b j a d y).re) +
          (∑ j : Fin N₂, (D₂.carrier b j y * D₂.principal b j a d y).re) := by
        dsimp only [«D», appendQuarticComponentData]
        rw [finSumFinEquiv.symm.sum_comp (fun x : Fin N₁ ⊕ Fin N₂ ↦
          (Sum.elim (D₁.carrier b) (D₂.carrier b) x y *
            Sum.elim (D₁.principal b) (D₂.principal b) x a d y).re),
          Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hH, hS, hP]
      ring
    have hfee : D₁.meanError b z k * (‖a‖ * ‖d‖) + D₂.meanError b z k * (‖a‖ * ‖d‖) =
        «D».meanError b z k * (‖a‖ * ‖d‖) := by
      change D₁.meanError b z k * (‖a‖ * ‖d‖) + D₂.meanError b z k * (‖a‖ * ‖d‖) =
        (D₁.meanError b z k + D₂.meanError b z k) * (‖a‖ * ‖d‖)
      ring
    exact ⟨hfee ▸ quarticComponentJet_congr_eq hfun hadd⟩
  · intro _ _ _ a
    refine ⟨V a, rfl, ?_⟩
    intro b z hz
    dsimp only [V, «D», appendQuarticComponentData]
    cases ha : finSumFinEquiv.symm a with
    | inl a₁ =>
      simp only [Sum.elim_inl]
      exact hmode₁ a₁ b z hz
    | inr a₂ =>
      simp only [Sum.elim_inr]
      exact hmode₂ a₂ b z hz

/-- **Component-data constant rescaling** by `c : ℝ` (for homogeneous Stage-0 → Stage-1 promotion). -/
def scaleQuarticComponentData {N : ℕ} («D» : QuarticComponentData n «ι» N) (c : ℝ) :
    QuarticComponentData n «ι» N where
  wavelength := «D».wavelength
  carrier := «D».carrier
  principal b j u v y := (c : ℂ) * «D».principal b j u v y
  meanValue b z := |c| * «D».meanValue b z
  packetValue b z j := |c| * «D».packetValue b z j
  meanError b z k := |c| * «D».meanError b z k
  packetError b z k j := |c| * «D».packetError b z k j

/-- Scale a `QuarticModeField` by `c : ℝ`. -/
def scaleModeField (V : QuarticModeField n M) (c : ℝ) : QuarticModeField n M where
  realField := c • V.realField
  imagField := c • V.imagField
  realSmooth := contMDiff_const_rescale _ V.realSmooth c

private def quarticModeGerm_scale {V : QuarticModeField n M} (hImag : ContMDiff IM IY ∞ V.imagField)
    {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {e : OpenPartialHomeomorph M X} {a d z : X} {k : ℕ} {σ δ wavelength fee : ℝ}
    {carrier principal : X → ℂ} (c : ℝ)
    (g : QuarticModeGerm V F e a d z k σ δ wavelength fee carrier principal) :
    QuarticModeGerm (scaleModeField V c) F e a d z k σ δ wavelength (|c| * fee)
      carrier (fun y ↦ (c : ℂ) * principal y) := by
  let transport' : X → ℂ := fun y ↦ (c : ℂ) * g.transport y
  have hjetEq (y : X) :
      c * (wavelength * (carrier y * g.transport y).re) =
        wavelength * (carrier y * transport' y).re := by
    dsimp only [transport']
    have hmul : carrier y * ((c : ℂ) * g.transport y) = (c : ℂ) * (carrier y * g.transport y) := by ring
    rw [hmul, Complex.re_ofReal_mul]
    ring
  let jet' := quarticComponentJet_congr_eq hjetEq (quarticComponentJet_scale_glue c g.jet)
  refine ⟨transport', jet', g.nonzero, ?_⟩
  intro y hy
  have hdR := quartic_path_deriv_smul_glue F V.realField hF V.realSmooth e a d y c
  have hdI := quartic_path_deriv_smul_glue F V.imagField hF hImag e a d y c
  have hdem := g.demodulated y hy
  dsimp only [scaleModeField, transport'] at hdR hdI ⊢
  rw [hdR, hdI]
  simp only [Complex.ofReal_mul]
  calc
    (carrier y)⁻¹ * ((c : ℂ) * Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
          (inducedMetric (I := IM) (fun x ↦ F x + t • V.realField x)) y) 0) +
        Complex.I * ((c : ℂ) * Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
          (inducedMetric (I := IM) (fun x ↦ F x + t • V.imagField x)) y) 0)))
        = (c : ℂ) * ((carrier y)⁻¹ * (Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
            (inducedMetric (I := IM) (fun x ↦ F x + t • V.realField x)) y) 0) +
          Complex.I * Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
            (inducedMetric (I := IM) (fun x ↦ F x + t • V.imagField x)) y) 0))) := by ring
    _ = (c : ℂ) * ((σ : ℂ) * (principal y + (wavelength : ℂ) * g.transport y)) := by rw [hdem]
    _ = (σ : ℂ) * ((c : ℂ) * principal y + (wavelength : ℂ) * ((c : ℂ) * g.transport y)) := by ring

/-- **Gap B Core: Homogeneous Stage-0 → Stage-1 `QuarticComponentSolve` Promotion** for
`P = scaleQuarticWeight P₀.selected.weight c` from a `PrimaryFeedbackComponents` with explicit
margin `ε₀`. Directly plugs into `quarticComponentSolve_append` and `FeedbackComponentWeights`! -/
theorem quarticComponentSolve_stage1_of_primary_margin
    {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ «ι» n M}
    {m : ℕ} {K₀ L₀ ε₀ c B_vel loss_c B_err : ℝ}
    (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀) (hBvel : 0 ≤ B_vel)
    (P₀ : PrimaryFeedbackComponents site m K₀ L₀)
    (hImag : ∀ a, ContMDiff IM IY ∞ (P₀.modes a).imagField)
    (hMarginMove : ∀ b z, z ∈ site.obs b →
      Real.sqrt site.amplitude * (P₀.data.meanValue b z + ∑ a, P₀.data.packetValue b z a) ≤
        K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀))
    (hcVel : |c| ≤ B_vel * site.amplitude ^ (-loss_c) * site.δ ^ (-3 / 2 : ℝ))
    (hMargin : ε₀ + loss_c ≤ 1 / 40)
    (hcErr : Real.sqrt site.amplitude * |c| ≤ B_err) :
    QuarticComponentSolve site.chart site.obs 1 (0 : Tensor) site.reference m
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ (B_vel * K₀) (B_err * L₀)
      {scaleQuarticWeight P₀.selected.weight c} := by
  let h := site.amplitude
  let v := site.δ
  have hh : 0 < h := site.positive
  have h1 : h ≤ 1 := site.small
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hsqrt : |Real.sqrt site.amplitude| = Real.sqrt site.amplitude :=
    abs_of_nonneg (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt site.amplitude) ^ (1 + 1) = h := by
    change (Real.sqrt site.amplitude) ^ 2 = site.amplitude
    exact Real.sq_sqrt hh.le
  let P_mean : QuarticMeanField n M := scaleMeanField P₀.mean c
  let P_modes : Fin P₀.count → QuarticModeField n M := fun a ↦ scaleModeField (P₀.modes a) c
  let «D» : QuarticComponentData n «ι» P₀.count := scaleQuarticComponentData P₀.data c
  have hW : QuarticWeight.fromComponents «D».wavelength P_mean P_modes =
      scaleQuarticWeight P₀.selected.weight c := rfl
  refine ⟨P₀.count, «D», {P_mean}, fun _ a ↦ {P_modes a}, ?_, ?_, ?_, ⟨P_mean, rfl, ?_⟩, ?_⟩
  · rintro W ⟨P', hP', V', hV', rfl⟩
    have eP : P' = P_mean := hP'
    have eV : V' = P_modes := funext fun a ↦ hV' a
    subst eP eV
    exact hW
  · intro b z hz
    dsimp only [«D», scaleQuarticComponentData]
    simp only [Fin.val_one, Nat.cast_one, hsqrt, hsq]
    rw [← Finset.mul_sum, ← mul_add]
    have hexp1 : Real.sqrt h * (h ^ (-loss_c) * h ^ ((1 : ℝ) / 2 - ε₀)) = h ^ (1 - (ε₀ + loss_c)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1; ring
    have hexp2 : h ^ (1 - (ε₀ + loss_c)) ≤ h ^ (((1 : ℝ) + 1) / 2 - 1 / 40) :=
      Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
    have hvexp : v ^ (-3 / 2 : ℝ) = v ^ (-3 * (1 : ℝ) / 2) := by norm_num
    calc
      h * (|c| * (P₀.data.meanValue b z + ∑ j, P₀.data.packetValue b z j))
          = (Real.sqrt h * Real.sqrt h) * (|c| * (P₀.data.meanValue b z + ∑ j, P₀.data.packetValue b z j)) := by
            rw [Real.mul_self_sqrt hh.le]
      _ = (Real.sqrt h * |c|) * (Real.sqrt h * (P₀.data.meanValue b z + ∑ j, P₀.data.packetValue b z j)) := by ring
      _ ≤ (Real.sqrt h * |c|) * (K₀ * h ^ ((1 : ℝ) / 2 - ε₀)) :=
            mul_le_mul_of_nonneg_left (hMarginMove b z hz) (mul_nonneg (Real.sqrt_nonneg h) (abs_nonneg c))
      _ ≤ (Real.sqrt h * (B_vel * h ^ (-loss_c) * v ^ (-3 / 2 : ℝ))) * (K₀ * h ^ ((1 : ℝ) / 2 - ε₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcVel (Real.sqrt_nonneg h))
              (mul_nonneg hK₀ (Real.rpow_nonneg hh.le _))
      _ = (B_vel * K₀) * ((Real.sqrt h * (h ^ (-loss_c) * h ^ ((1 : ℝ) / 2 - ε₀))) * v ^ (-3 / 2 : ℝ)) := by ring
      _ = (B_vel * K₀) * (h ^ (1 - (ε₀ + loss_c)) * v ^ (-3 * (1 : ℝ) / 2)) := by rw [hexp1, hvexp]
      _ ≤ (B_vel * K₀) * (h ^ (((1 : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp2 (Real.rpow_nonneg hv.le _))
              (mul_nonneg hBvel hK₀)
  · intro b z hz k hk
    dsimp only [«D», scaleQuarticComponentData]
    simp only [Fin.val_one, hsqrt, hsq]
    rw [← Finset.mul_sum, ← mul_add]
    have hcomp := P₀.comparison b z hz k hk
    rw [zero_add, pow_one, hsqrt] at hcomp
    calc
      h * (|c| * (P₀.data.meanError b z k + ∑ j, P₀.data.packetError b z k j))
          = (Real.sqrt h * Real.sqrt h) * (|c| * (P₀.data.meanError b z k + ∑ j, P₀.data.packetError b z k j)) := by
            rw [Real.mul_self_sqrt hh.le]
      _ = (Real.sqrt h * |c|) * (Real.sqrt h * (P₀.data.meanError b z k + ∑ j, P₀.data.packetError b z k j)) := by ring
      _ ≤ (Real.sqrt h * |c|) * (L₀ * h ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcomp (mul_nonneg (Real.sqrt_nonneg h) (abs_nonneg c))
      _ ≤ B_err * (L₀ * h ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcErr (mul_nonneg hL₀ (Real.rpow_nonneg hh.le _))
      _ = (B_err * L₀) * h ^ (2 + 1 / 8 : ℝ) := by ring
  · intro b z hz
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have hzt := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    refine ⟨nativePacketBound_smul_glue (site.chart b) he hzt (m + 2) c P₀.mean.smooth
      (P₀.meanReady b z hz).1, ?_⟩
    intro k hk a d
    obtain ⟨j₀⟩ := (P₀.meanReady b z hz).2 k hk a d
    have hsc := quarticComponentJet_scale_glue c j₀
    have hfun (y : X) :
        c * (quarticPacketComponent (site.chart b) a d (0 : Tensor) y -
          quarticPacketComponent (site.chart b) a d (linearStrain (I := IM) site.σ site.reference P₀.mean.field) y -
          ∑ j, (P₀.data.carrier b j y * P₀.data.principal b j a d y).re) =
        quarticPacketComponent (site.chart b) a d (0 : Tensor) y -
          quarticPacketComponent (site.chart b) a d (linearStrain (I := IM) site.σ site.reference P_mean.field) y -
          ∑ j, («D».carrier b j y * «D».principal b j a d y).re := by
      have h0 : quarticPacketComponent (site.chart b) a d (0 : Tensor) y = 0 :=
        quarticPacketComponent_zero (site.chart b) a d y
      have hS : quarticPacketComponent (site.chart b) a d (linearStrain (I := IM) site.σ site.reference P_mean.field) y =
          c * quarticPacketComponent (site.chart b) a d (linearStrain (I := IM) site.σ site.reference P₀.mean.field) y :=
        linearStrain_smul_glue site.σ c site.reference P₀.mean.field P₀.mean.smooth
          ((site.chart b).symm y) (inverseChartTangent (site.chart b) y a) (inverseChartTangent (site.chart b) y d)
      have hP : (∑ j, («D».carrier b j y * «D».principal b j a d y).re) =
          c * ∑ j, (P₀.data.carrier b j y * P₀.data.principal b j a d y).re := by
        dsimp only [«D», scaleQuarticComponentData]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        have hm : P₀.data.carrier b j y * ((c : ℂ) * P₀.data.principal b j a d y) =
            (c : ℂ) * (P₀.data.carrier b j y * P₀.data.principal b j a d y) := by ring
        rw [hm, Complex.re_ofReal_mul]
      rw [h0, hS, hP]
      ring
    have hfee : |c| * (P₀.data.meanError b z k * (‖a‖ * ‖d‖)) =
        «D».meanError b z k * (‖a‖ * ‖d‖) := by
      dsimp only [«D», scaleQuarticComponentData]; ring
    exact ⟨hfee ▸ quarticComponentJet_congr_eq hfun hsc⟩
  · intro _ _ _ a
    refine ⟨P_modes a, rfl, ?_⟩
    intro b z hz
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have hzt := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    refine ⟨nativePacketBound_smul_glue (site.chart b) he hzt (m + 2) c (P₀.modes a).realSmooth
      (P₀.modeReady a b z hz).1, ?_⟩
    intro k hk u w
    obtain ⟨g⟩ := (P₀.modeReady a b z hz).2 k hk u w
    have hfee : |c| * (P₀.data.packetError b z k a * (‖u‖ * ‖w‖)) =
        «D».packetError b z k a * (‖u‖ * ‖w‖) := by
      dsimp only [«D», scaleQuarticComponentData]; ring
    exact ⟨hfee ▸ quarticModeGerm_scale (hImag a) site.smooth c g⟩

/-- **Choice-B specialization of `quarticComponentSolve_stage1_of_primary_margin`** for
`A_tight = C_A * δ^(-3) * h^(-2 * L_A * τ)`. -/
theorem quarticComponentSolve_stage1_of_primary_tight
    {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ «ι» n M}
    {m : ℕ} {C_A τ L_A K₀ L₀ ε₀ : ℝ}
    (hC : 0 ≤ C_A) (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀)
    (P₀ : PrimaryFeedbackComponents site m K₀ L₀)
    (hImag : ∀ a, ContMDiff IM IY ∞ (P₀.modes a).imagField)
    (hMarginMove : ∀ b z, z ∈ site.obs b →
      Real.sqrt site.amplitude * (P₀.data.meanValue b z + ∑ a, P₀.data.packetValue b z a) ≤
        K₀ * site.amplitude ^ ((1 : ℝ) / 2 - ε₀))
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * site.exponent + L_A * τ ≤ 1 / 2) :
    let A_tight := tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A
    QuarticComponentSolve site.chart site.obs 1 (0 : Tensor) site.reference m
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
      (Real.sqrt C_A * K₀) (Real.sqrt C_A * L₀)
      {scaleQuarticWeight P₀.selected.weight (Real.sqrt A_tight)} := by
  intro A_tight
  have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have habs : |Real.sqrt A_tight| = Real.sqrt A_tight := abs_of_nonneg (Real.sqrt_nonneg _)
  refine quarticComponentSolve_stage1_of_primary_margin hK₀ hL₀ (Real.sqrt_nonneg _) P₀ hImag
    hMarginMove ?_ hMargin ?_
  · rw [habs]
    exact le_of_eq (sqrt_tightTwoScaleAmplitude hC site.positive hδ)
  · rw [habs]
    exact sqrt_mul_sqrt_tightTwoScaleAmplitude_le hC site.positive site.small hExp

end ComponentSolveGlue

/-! ## Section 5: End-to-End Two-Scale `FeedbackComponentWeights` & `PhysicalQuarticPacketSolve`
from `RegisteredSplitStage`s (with Separate Tier Books) -/

section TwoScaleSplitStageAssembly

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- **Two-Scale `FeedbackComponentWeights` from `RegisteredSplitStage`s (General `c_scale`,
Separate Books `cost_Y, cost_Z, cost_R, cost_U`)**:
Directly constructs `FeedbackComponentWeights (site.withMaterialPhases phase wave) m K fee`
whose 4 weights are LITERALLY
`![X.weight, appendQuarticWeight A_Y.output.weight P.weight, appendQuarticWeight A_Z.output.weight A_R.output.weight, A_U.output.weight]`.
Notice each `RegisteredSplitStage` may use its OWN `NativeGridSeedCosts` book (`cost_Y, cost_Z,
cost_R, cost_U`) and cut type (`C_Y, C_Z, C_R, C_U`) — matching two-tier unified budgets directly! -/
theorem feedbackComponentWeights_of_twoScale_splitStages
    {κ J S F C_Y C_Z C_R C_U : Type*} {q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J]
    [Fintype C_Y] [Fintype C_Z] [Fintype C_R] [Fintype C_U]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (cost_Y cost_Z cost_R cost_U : NativeGridSeedCosts)
    {K_X L_X K_P0 L_P0 ε₀ c_scale B_vel loss_c B_err : ℝ}
    (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0) (hBvel : 0 ≤ B_vel)
    (X_primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K_X L_X)
    (P₀_primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K_P0 L_P0)
    (hP₀imag : ∀ a, ContMDiff IM IY ∞ (P₀_primary.modes a).imagField)
    (hP₀Margin : ∀ b z, z ∈ site.obs b →
      Real.sqrt site.amplitude * (P₀_primary.data.meanValue b z + ∑ a, P₀_primary.data.packetValue b z a) ≤
        K_P0 * site.amplitude ^ ((1 : ℝ) / 2 - ε₀))
    (hcVel : |c_scale| ≤ B_vel * site.amplitude ^ (-loss_c) * site.δ ^ (-3 / 2 : ℝ))
    (hMargin : ε₀ + loss_c ≤ 1 / 40)
    (hcErr : Real.sqrt site.amplitude * |c_scale| ≤ B_err)
    (A_Y : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Y
      X_primary.selected X_primary.selected X_primary.selected 0 C_Y)
    (A_Z : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Z
      X_primary.selected A_Y.output X_primary.selected 1 C_Z)
    (A_R : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_R
      X_primary.selected (scaleMixedWeight P₀_primary.selected c_scale) X_primary.selected 1 C_R)
    (A_U : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_U
      X_primary.selected
      (appendMixedWeight A_Y.output (scaleMixedWeight P₀_primary.selected c_scale))
      (appendMixedWeight A_Z.output A_R.output) 2 C_U)
    {K fee : Fin 4 → ℝ≥0}
    (hK : K_X ≤ (K 0 : ℝ) ∧ 5 + B_vel * K_P0 ≤ (K 1 : ℝ) ∧ (10 : ℝ) ≤ (K 2 : ℝ) ∧ (5 : ℝ) ≤ (K 3 : ℝ))
    (hfee : L_X ≤ (fee 0 : ℝ) ∧ 5 + B_err * L_P0 ≤ (fee 1 : ℝ) ∧ (10 : ℝ) ≤ (fee 2 : ℝ) ∧ (5 : ℝ) ≤ (fee 3 : ℝ)) :
    let live := site.withMaterialPhases phase wave
    let P_fine := scaleQuarticWeight P₀_primary.selected.weight c_scale
    ∃ parts : FeedbackComponentWeights live m K fee,
      parts.weights = ![X_primary.selected.weight,
        appendQuarticWeight A_Y.output.weight P_fine,
        appendQuarticWeight A_Z.output.weight A_R.output.weight,
        A_U.output.weight] := by
  intro live P_fine
  let W : Fin 4 → QuarticWeight n M :=
    ![X_primary.selected.weight,
      appendQuarticWeight A_Y.output.weight P_fine,
      appendQuarticWeight A_Z.output.weight A_R.output.weight,
      A_U.output.weight]
  have hδ0 : 0 ≤ live.δ := Real.rpow_nonneg site.positive.le _
  have he (b : «ι») : live.chart b ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hobs (b : «ι») : live.obs b ⊆ (live.chart b).target :=
    fun z hz ↦ nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have hPsolve :
      QuarticComponentSolve live.chart live.obs 1 (0 : Tensor) live.reference m
        (Real.sqrt live.amplitude) live.σ live.amplitude live.δ (B_vel * K_P0) (B_err * L_P0)
        {P_fine} :=
    quarticComponentSolve_stage1_of_primary_margin hKP0 hLP0 hBvel P₀_primary hP₀imag
      hP₀Margin hcVel hMargin hcErr
  have hStage1 :
      QuarticComponentSolve live.chart live.obs 1
        (quarticSecondForcing live.demand X_primary.selected.weight) live.reference m
        (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
        (5 + B_vel * K_P0) (5 + B_err * L_P0)
        {appendQuarticWeight A_Y.output.weight P_fine} := by
    have hadd := quarticComponentSolve_append he hobs hδ0 A_Y.solve hPsolve
    have hF : mixedLowerForcing live.demand X_primary.selected.weight X_primary.selected.weight
        X_primary.selected.weight 0 + (0 : Tensor) =
        quarticSecondForcing live.demand X_primary.selected.weight := add_zero _
    rwa [hF] at hadd
  have hStage2 :
      QuarticComponentSolve live.chart live.obs 2
        (quarticThirdForcing X_primary.selected.weight (appendQuarticWeight A_Y.output.weight P_fine))
        live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ 10 10
        {appendQuarticWeight A_Z.output.weight A_R.output.weight} := by
    have hadd := quarticComponentSolve_append he hobs hδ0 A_Z.solve A_R.solve
    have hF :
        mixedLowerForcing live.demand X_primary.selected.weight A_Y.output.weight X_primary.selected.weight 1 +
        mixedLowerForcing live.demand X_primary.selected.weight (scaleMixedWeight P₀_primary.selected c_scale).weight
          X_primary.selected.weight 1 =
        quarticThirdForcing X_primary.selected.weight (appendQuarticWeight A_Y.output.weight P_fine) :=
      (quarticThirdForcing_append_right X_primary.selected.weight A_Y.output.weight P_fine).symm
    have h10 : (5 : ℝ) + 5 = 10 := by norm_num
    rw [hF, h10] at hadd
    exact hadd
  apply feedbackComponents_of_fixed_weights W
  intro i
  fin_cases i
  · exact quarticComponentSolve_retain_field X_primary.componentSolve le_rfl site.positive.le hδ0
      hK.1 hfee.1 rfl
  · exact quarticComponentSolve_retain_field hStage1 le_rfl site.positive.le hδ0
      hK.2.1 hfee.2.1 rfl
  · exact quarticComponentSolve_retain_field hStage2 le_rfl site.positive.le hδ0
      hK.2.2.1 hfee.2.2.1 rfl
  · exact quarticComponentSolve_retain_field A_U.solve le_rfl site.positive.le hδ0
      hK.2.2.2 hfee.2.2.2 rfl

/-- **Choice-B Two-Scale `FeedbackComponentWeights` from `RegisteredSplitStage`s** at
`A_tight = C_A * δ^(-3) * h^(-2 * L_A * τ)`. -/
theorem feedbackComponentWeights_of_twoScale_splitStages_tight
    {κ J S F C_Y C_Z C_R C_U : Type*} {q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J]
    [Fintype C_Y] [Fintype C_Z] [Fintype C_R] [Fintype C_U]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (cost_Y cost_Z cost_R cost_U : NativeGridSeedCosts)
    {C_A τ L_A K_X L_X K_P0 L_P0 ε₀ : ℝ}
    (hC : 0 ≤ C_A) (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0)
    (X_primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K_X L_X)
    (P₀_primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K_P0 L_P0)
    (hP₀imag : ∀ a, ContMDiff IM IY ∞ (P₀_primary.modes a).imagField)
    (hP₀Margin : ∀ b z, z ∈ site.obs b →
      Real.sqrt site.amplitude * (P₀_primary.data.meanValue b z + ∑ a, P₀_primary.data.packetValue b z a) ≤
        K_P0 * site.amplitude ^ ((1 : ℝ) / 2 - ε₀))
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * site.exponent + L_A * τ ≤ 1 / 2)
    (A_Y : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Y
      X_primary.selected X_primary.selected X_primary.selected 0 C_Y)
    (A_Z : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Z
      X_primary.selected A_Y.output X_primary.selected 1 C_Z)
    (A_R : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_R
      X_primary.selected
      (scaleMixedWeight P₀_primary.selected (Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A)))
      X_primary.selected 1 C_R)
    (A_U : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_U
      X_primary.selected
      (appendMixedWeight A_Y.output
        (scaleMixedWeight P₀_primary.selected (Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A))))
      (appendMixedWeight A_Z.output A_R.output) 2 C_U)
    {K fee : Fin 4 → ℝ≥0}
    (hK : K_X ≤ (K 0 : ℝ) ∧ 5 + Real.sqrt C_A * K_P0 ≤ (K 1 : ℝ) ∧ (10 : ℝ) ≤ (K 2 : ℝ) ∧ (5 : ℝ) ≤ (K 3 : ℝ))
    (hfee : L_X ≤ (fee 0 : ℝ) ∧ 5 + Real.sqrt C_A * L_P0 ≤ (fee 1 : ℝ) ∧ (10 : ℝ) ≤ (fee 2 : ℝ) ∧ (5 : ℝ) ≤ (fee 3 : ℝ)) :
    let live := site.withMaterialPhases phase wave
    let P_fine := scaleQuarticWeight P₀_primary.selected.weight
      (Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A))
    ∃ parts : FeedbackComponentWeights live m K fee,
      parts.weights = ![X_primary.selected.weight,
        appendQuarticWeight A_Y.output.weight P_fine,
        appendQuarticWeight A_Z.output.weight A_R.output.weight,
        A_U.output.weight] := by
  have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have habs : |Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A)| =
      Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A) :=
    abs_of_nonneg (Real.sqrt_nonneg _)
  refine feedbackComponentWeights_of_twoScale_splitStages j dual basis site phase wave r m raw
    cost_Y cost_Z cost_R cost_U hKP0 hLP0 (Real.sqrt_nonneg _) X_primary P₀_primary hP₀imag
    hP₀Margin ?_ hMargin ?_ A_Y A_Z A_R A_U hK hfee
  · rw [habs]
    exact le_of_eq (sqrt_tightTwoScaleAmplitude hC site.positive hδ)
  · rw [habs]
    exact sqrt_mul_sqrt_tightTwoScaleAmplitude_le hC site.positive site.small hExp

/-- **Original-window `FeedbackComponentWeights`** (before material phase installation),
plugging directly into `reached_priced_quartic_weights_of_components`. -/
theorem feedbackComponentWeights_on_original_windows_of_twoScale_splitStages_tight
    {κ J S F C_Y C_Z C_R C_U : Type*} {q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J]
    [Fintype C_Y] [Fintype C_Z] [Fintype C_R] [Fintype C_U]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (cost_Y cost_Z cost_R cost_U : NativeGridSeedCosts)
    {C_A τ L_A K_X L_X K_P0 L_P0 ε₀ : ℝ}
    (hC : 0 ≤ C_A) (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0)
    (X_primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K_X L_X)
    (P₀_primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K_P0 L_P0)
    (hP₀imag : ∀ a, ContMDiff IM IY ∞ (P₀_primary.modes a).imagField)
    (hP₀Margin : ∀ b z, z ∈ site.obs b →
      Real.sqrt site.amplitude * (P₀_primary.data.meanValue b z + ∑ a, P₀_primary.data.packetValue b z a) ≤
        K_P0 * site.amplitude ^ ((1 : ℝ) / 2 - ε₀))
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * site.exponent + L_A * τ ≤ 1 / 2)
    (A_Y : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Y
      X_primary.selected X_primary.selected X_primary.selected 0 C_Y)
    (A_Z : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Z
      X_primary.selected A_Y.output X_primary.selected 1 C_Z)
    (A_R : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_R
      X_primary.selected
      (scaleMixedWeight P₀_primary.selected (Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A)))
      X_primary.selected 1 C_R)
    (A_U : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_U
      X_primary.selected
      (appendMixedWeight A_Y.output
        (scaleMixedWeight P₀_primary.selected (Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A))))
      (appendMixedWeight A_Z.output A_R.output) 2 C_U)
    {K fee : Fin 4 → ℝ≥0}
    (hK : K_X ≤ (K 0 : ℝ) ∧ 5 + Real.sqrt C_A * K_P0 ≤ (K 1 : ℝ) ∧ (10 : ℝ) ≤ (K 2 : ℝ) ∧ (5 : ℝ) ≤ (K 3 : ℝ))
    (hfee : L_X ≤ (fee 0 : ℝ) ∧ 5 + Real.sqrt C_A * L_P0 ≤ (fee 1 : ℝ) ∧ (10 : ℝ) ≤ (fee 2 : ℝ) ∧ (5 : ℝ) ≤ (fee 3 : ℝ)) :
    let P_fine := scaleQuarticWeight P₀_primary.selected.weight
      (Real.sqrt (tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A))
    ∃ parts : FeedbackComponentWeights site m K fee,
      parts.weights = ![X_primary.selected.weight,
        appendQuarticWeight A_Y.output.weight P_fine,
        appendQuarticWeight A_Z.output.weight A_R.output.weight,
        A_U.output.weight] := by
  obtain ⟨parts, hw⟩ := feedbackComponentWeights_of_twoScale_splitStages_tight j dual basis
    site phase wave r m raw cost_Y cost_Z cost_R cost_U hC hKP0 hLP0 X_primary P₀_primary
    hP₀imag hP₀Margin hMargin hExp A_Y A_Z A_R A_U hK hfee
  exact ⟨⟨parts.count, parts.data, parts.mean, parts.modes, parts.meanReady, parts.modeReady,
    parts.movement, parts.comparison⟩, hw⟩

/-- **End-to-End Two-Scale `PhysicalQuarticPacketSolve` at `sampling.β`** directly from
`X_primary`, `P₀_primary` (with margin `ε₀`), and the 4 `RegisteredSplitStage`s `(A_Y, A_Z, A_R, A_U)`
at Choice-B amplitude `A_tight = C_A * δ^(-3) * h^(-2 * L_A * τ)` (with separate tier books!). -/
theorem physicalQuarticPacketSolve_of_twoScale_splitStages_tight
    {κ J S F C_Y C_Z C_R C_U : Type*} {q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J]
    [Fintype C_Y] [Fintype C_Z] [Fintype C_R] [Fintype C_U]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (sampling : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost_Y cost_Z cost_R cost_U : NativeGridSeedCosts)
    {C_A τ L_A K_X L_X K_P0 L_P0 ε₀ : ℝ} {K_tot E_tot : ℝ≥0}
    (hC : 0 ≤ C_A) (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0)
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * (blockExponent r + 2 * sampling.β) + L_A * τ ≤ 1 / 2)
    (hKcaps : K_X ≤ (K_tot : ℝ) ∧ 5 + Real.sqrt C_A * K_P0 ≤ (K_tot : ℝ) ∧ (10 : ℝ) ≤ (K_tot : ℝ))
    (hEcaps : L_X ≤ (E_tot : ℝ) ∧ 5 + Real.sqrt C_A * L_P0 ≤ (E_tot : ℝ) ∧ (10 : ℝ) ≤ (E_tot : ℝ))
    (hBlockBudget : 4 * (K_tot : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * (E_tot : ℝ) + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * (K_tot : ℝ) ^ 2) ≤
        (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let m := (B.block (r + 1)).grade
    let live := site.withMaterialPhases phase wave
    let A_tight := tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A
    ∀ (X_primary : PrimaryFeedbackComponents live m K_X L_X)
      (P₀_primary : PrimaryFeedbackComponents live m K_P0 L_P0),
      (∀ a, ContMDiff IM IY ∞ (P₀_primary.modes a).imagField) →
      (∀ b z, z ∈ site.obs b →
        Real.sqrt site.amplitude * (P₀_primary.data.meanValue b z + ∑ a, P₀_primary.data.packetValue b z a) ≤
          K_P0 * site.amplitude ^ ((1 : ℝ) / 2 - ε₀)) →
      ∀ (A_Y : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Y
          X_primary.selected X_primary.selected X_primary.selected 0 C_Y)
        (A_Z : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Z
          X_primary.selected A_Y.output X_primary.selected 1 C_Z)
        (A_R : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_R
          X_primary.selected (scaleMixedWeight P₀_primary.selected (Real.sqrt A_tight))
          X_primary.selected 1 C_R),
        RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_U
          X_primary.selected
          (appendMixedWeight A_Y.output (scaleMixedWeight P₀_primary.selected (Real.sqrt A_tight)))
          (appendMixedWeight A_Z.output A_R.output) 2 C_U →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r sampling.β p := by
  intro site m live A_tight X_primary P₀_primary hP₀imag hP₀Margin A_Y A_Z A_R A_U
  have h5K : (5 : ℝ) ≤ (K_tot : ℝ) := by linarith only [hKcaps.2.2]
  have h5E : (5 : ℝ) ≤ (E_tot : ℝ) := by linarith only [hEcaps.2.2]
  obtain ⟨parts, _⟩ := feedbackComponentWeights_of_twoScale_splitStages_tight j dual basis
    site phase wave r m raw cost_Y cost_Z cost_R cost_U hC hKP0 hLP0 X_primary P₀_primary
    hP₀imag hP₀Margin hMargin hExp A_Y A_Z A_R A_U (K := fun _ ↦ K_tot) (fee := fun _ ↦ E_tot)
    ⟨hKcaps.1, hKcaps.2.1, hKcaps.2.2, h5K⟩ ⟨hEcaps.1, hEcaps.2.1, hEcaps.2.2, h5E⟩
  refine ⟨QuarticPacketFamily.ofWeights parts.weights, ?_⟩
  intro b z hz
  change z ∈ live.obs b at hz
  refine ⟨quarticPacketPrices_of_weightPrices parts.weights live.demand live.reference
    (live.chart b) z (B.block r) m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
    K_tot E_tot K_tot.property hBlockBudget.1 hBlockBudget.2 ?_⟩
  intro i
  exact (parts.prices i b z hz).some

/-- **16-Book Corollary (`K_tot = E_tot = 16`, fitting Seat 06's `QuarticBlockPrices`)**:
Whenever `K_X, L_X ≤ 1`, `√C_A * K_P0 ≤ 11`, `√C_A * L_P0 ≤ 11`, `ε₀ + L_A * τ ≤ 1/40`, and
`3/2 * (blockExponent r + 2 * sampling.β) + L_A * τ ≤ 1/2`, the two-scale split stages directly
satisfy `PhysicalQuarticPacketSolve` at `sampling.β` inside a `16`-book! -/
theorem physicalQuarticPacketSolve_of_twoScale_splitStages_tight_16book
    {κ J S F C_Y C_Z C_R C_U : Type*} {q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J]
    [Fintype C_Y] [Fintype C_Z] [Fintype C_R] [Fintype C_U]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (sampling : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost_Y cost_Z cost_R cost_U : NativeGridSeedCosts)
    {C_A τ L_A K_P0 L_P0 ε₀ : ℝ}
    (hC : 0 ≤ C_A) (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0)
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * (blockExponent r + 2 * sampling.β) + L_A * τ ≤ 1 / 2)
    (hP0K : Real.sqrt C_A * K_P0 ≤ 11) (hP0L : Real.sqrt C_A * L_P0 ≤ 11)
    (hBlockBudget : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let m := (B.block (r + 1)).grade
    let live := site.withMaterialPhases phase wave
    let A_tight := tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A
    ∀ (X_primary : PrimaryFeedbackComponents live m 1 1)
      (P₀_primary : PrimaryFeedbackComponents live m K_P0 L_P0),
      (∀ a, ContMDiff IM IY ∞ (P₀_primary.modes a).imagField) →
      (∀ b z, z ∈ site.obs b →
        Real.sqrt site.amplitude * (P₀_primary.data.meanValue b z + ∑ a, P₀_primary.data.packetValue b z a) ≤
          K_P0 * site.amplitude ^ ((1 : ℝ) / 2 - ε₀)) →
      ∀ (A_Y : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Y
          X_primary.selected X_primary.selected X_primary.selected 0 C_Y)
        (A_Z : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Z
          X_primary.selected A_Y.output X_primary.selected 1 C_Z)
        (A_R : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_R
          X_primary.selected (scaleMixedWeight P₀_primary.selected (Real.sqrt A_tight))
          X_primary.selected 1 C_R),
        RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_U
          X_primary.selected
          (appendMixedWeight A_Y.output (scaleMixedWeight P₀_primary.selected (Real.sqrt A_tight)))
          (appendMixedWeight A_Z.output A_R.output) 2 C_U →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r sampling.β p :=
  physicalQuarticPacketSolve_of_twoScale_splitStages_tight j dual basis A B centers s hs g Fstar
    smooth μ hμ hμ₁ r sampling p windows phase wave raw cost_Y cost_Z cost_R cost_U
    (K_tot := 16) (E_tot := 16) hC hKP0 hLP0 hMargin hExp
    ⟨by norm_num, by push_cast; linarith only [hP0K], by norm_num⟩
    ⟨by norm_num, by push_cast; linarith only [hP0L], by norm_num⟩ hBlockBudget

private def quarticWeightPrices_narrow_width
    {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v w K L : ℝ}
    (cost : QuarticWeightPrices i H W F e z m t σ h v K L)
    (hh : 0 ≤ h) (hw : 0 < w) (fit : w ≤ v) (hK : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h w K L := by
  have jet {j : ℕ} {a b : ℝ} (ha : 0 ≤ a) (paid : v ^ j * a ≤ b) : w ^ j * a ≤ b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fit j) ha).trans paid
  have native {f : M → Y} {b : ℝ} (paid : NativePacketBound e z (m + 2) v f b) :
      NativePacketBound e z (m + 2) w f b :=
    ⟨paid.1, fun j hj ↦ jet (norm_nonneg _) (paid.2 j hj)⟩
  have fee : v ^ (-3 * (i.val : ℝ) / 2) ≤ w ^ (-3 * (i.val : ℝ) / 2) := by
    rw [neg_mul, neg_div, Real.rpow_neg hw.le, Real.rpow_neg (hw.le.trans fit)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fit (by positivity))
  refine ⟨cost.meanPrice, cost.packetPrice, cost.errorPrice, native cost.mean,
    fun j ↦ native (cost.packet j), ?_, cost.error, ?_⟩
  · exact cost.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fee (Real.rpow_nonneg hh _)) hK)
  · intro k hk a d
    obtain ⟨slot⟩ := cost.slot k hk a d
    exact ⟨⟨slot.window, slot.isOpen, slot.mem, slot.carrier, slot.principal, slot.transport,
      slot.nonzero, slot.demodulated, slot.meanFee, slot.transportFee, slot.meanRegular,
      slot.transportRegular, jet (norm_nonneg _) slot.meanBound,
      fun j ↦ jet (norm_nonneg _) (slot.transportBound j), slot.total⟩⟩

/-- **Exit-Width (`blockExponent r / 8192`) Two-Scale `PhysicalQuarticPacketSolve`**
directly matching `physicalQuarticPacketSolve_of_two_widths`: narrows all four stages from
`sampling.β` to the canonical exit width `blockExponent r / 8192` using `sampling.fine_width`. -/
theorem physicalQuarticPacketSolve_of_twoScale_splitStages_exitWidth_tight
    {κ J S F C_Y C_Z C_R C_U : Type*} {q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J]
    [Fintype C_Y] [Fintype C_Z] [Fintype C_R] [Fintype C_U]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (sampling : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost_Y cost_Z cost_R cost_U : NativeGridSeedCosts)
    {C_A τ L_A K_X L_X K_P0 L_P0 ε₀ : ℝ} {K_tot E_tot : ℝ≥0}
    (hC : 0 ≤ C_A) (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0)
    (hMargin : ε₀ + L_A * τ ≤ 1 / 40)
    (hExp : 3 / 2 * (blockExponent r + 2 * sampling.β) + L_A * τ ≤ 1 / 2)
    (hKcaps : K_X ≤ (K_tot : ℝ) ∧ 5 + Real.sqrt C_A * K_P0 ≤ (K_tot : ℝ) ∧ (10 : ℝ) ≤ (K_tot : ℝ))
    (hEcaps : L_X ≤ (E_tot : ℝ) ∧ 5 + Real.sqrt C_A * L_P0 ≤ (E_tot : ℝ) ∧ (10 : ℝ) ≤ (E_tot : ℝ))
    (hBlockBudget : 4 * (K_tot : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * (E_tot : ℝ) + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * (K_tot : ℝ) ^ 2) ≤
        (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let m := (B.block (r + 1)).grade
    let live := site.withMaterialPhases phase wave
    let A_tight := tightTwoScaleAmplitude C_A site.amplitude site.δ τ L_A
    ∀ (X_primary : PrimaryFeedbackComponents live m K_X L_X)
      (P₀_primary : PrimaryFeedbackComponents live m K_P0 L_P0),
      (∀ a, ContMDiff IM IY ∞ (P₀_primary.modes a).imagField) →
      (∀ b z, z ∈ site.obs b →
        Real.sqrt site.amplitude * (P₀_primary.data.meanValue b z + ∑ a, P₀_primary.data.packetValue b z a) ≤
          K_P0 * site.amplitude ^ ((1 : ℝ) / 2 - ε₀)) →
      ∀ (A_Y : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Y
          X_primary.selected X_primary.selected X_primary.selected 0 C_Y)
        (A_Z : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_Z
          X_primary.selected A_Y.output X_primary.selected 1 C_Z)
        (A_R : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_R
          X_primary.selected (scaleMixedWeight P₀_primary.selected (Real.sqrt A_tight))
          X_primary.selected 1 C_R),
        RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost_U
          X_primary.selected
          (appendMixedWeight A_Y.output (scaleMixedWeight P₀_primary.selected (Real.sqrt A_tight)))
          (appendMixedWeight A_Z.output A_R.output) 2 C_U →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r
          (blockExponent r / 8192) p := by
  intro site m live A_tight X_primary P₀_primary hP₀imag hP₀Margin A_Y A_Z A_R A_U
  have h5K : (5 : ℝ) ≤ (K_tot : ℝ) := by linarith only [hKcaps.2.2]
  have h5E : (5 : ℝ) ≤ (E_tot : ℝ) := by linarith only [hEcaps.2.2]
  obtain ⟨parts, _⟩ := feedbackComponentWeights_of_twoScale_splitStages_tight j dual basis
    site phase wave r m raw cost_Y cost_Z cost_R cost_U hC hKP0 hLP0 X_primary P₀_primary
    hP₀imag hP₀Margin hMargin hExp A_Y A_Z A_R A_U (K := fun _ ↦ K_tot) (fee := fun _ ↦ E_tot)
    ⟨hKcaps.1, hKcaps.2.1, hKcaps.2.2, h5K⟩ ⟨hEcaps.1, hEcaps.2.1, hEcaps.2.2, h5E⟩
  let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have hfit : w ≤ live.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [sampling.fine_width])
  refine ⟨QuarticPacketFamily.ofWeights parts.weights, ?_⟩
  intro b z hz
  change z ∈ live.obs b at hz
  refine ⟨quarticPacketPrices_of_weightPrices parts.weights live.demand live.reference
    (live.chart b) z (B.block r) m (Real.sqrt live.amplitude) live.σ live.amplitude w
    K_tot E_tot K_tot.property hBlockBudget.1 hBlockBudget.2 ?_⟩
  intro i
  exact quarticWeightPrices_narrow_width (parts.prices i b z hz).some
    site.positive.le hw hfit K_tot.property

end TwoScaleSplitStageAssembly

#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.sampledPrimary_imagSmooth
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.physicalBand_total_imagSmooth
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.sampledPrimaryCosts_componentsRight
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.sampled_registered_zero_coefficient_right
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.physicalBand_diagonal_right
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.materialGridMeanData_stage0_relabelToRight
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.stage0MarginPrices_of_primaryFeedbackComponents
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.stage0MarginPrices_of_discounted_primaryFeedbackComponents
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.stage0MarginPrices_of_sampledPrimaryCosts
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.stage0MarginPrices_of_gaussian_primaryCosts
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.stage0MarginPrices_of_counted_atoms_direct
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.stage0MarginPrices_of_spatial_reconstruction
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.physicalBand_total_primaryCosts_and_margin
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.sqrt_tightTwoScaleAmplitude_pays_rate
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.quarticWeightPrices_stage1_of_tightAmplitude
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.materialGridMeanData_stage2_of_tight_right_bands
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.quarticWeightPrices_of_quarticComponentSolve
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.quarticWeightPrices_of_registeredSplitStage
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.quarticComponentSolve_append
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.quarticComponentSolve_stage1_of_primary_margin
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.quarticComponentSolve_stage1_of_primary_tight
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.feedbackComponentWeights_of_twoScale_splitStages
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.feedbackComponentWeights_of_twoScale_splitStages_tight
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.feedbackComponentWeights_on_original_windows_of_twoScale_splitStages_tight
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.physicalQuarticPacketSolve_of_twoScale_splitStages_tight
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.physicalQuarticPacketSolve_of_twoScale_splitStages_tight_16book
#print axioms CriticalEmbedding.Feedback.Neon2PrimarySplitGlue.physicalQuarticPacketSolve_of_twoScale_splitStages_exitWidth_tight

end CriticalEmbedding.Feedback.Neon2PrimarySplitGlue
