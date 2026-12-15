import CriticalEmbedding.Feedback.NeonRootTargetClosure
import CriticalEmbedding.Feedback.NeonOriginalMeasuredBridge
import CriticalEmbedding.Feedback.NeonCubicStageElimination

/-!
# Unconditional installation-free root dichotomy for `PrescribedMetricTarget`

Combines:
- `CriticalEmbedding.Feedback.NeonOriginalMeasuredBridge` (unconditional atlas,
  reserve, blocks with pre-chosen `16`-book `QuarticBlockPrices` and
  `CorrectionSourceObservation`, aligned schedules, smooth closed embedding
  `(Fstar, s)`, and same-state radial failure dichotomy with constant-3 forcing
  Hessian jets through any pre-chosen `order r` on the full smoothing buffer for
  every `8 ≤ n` and every smooth metric `g`),
- `CriticalEmbedding.Feedback.NeonRootTargetClosure` (exact universe-polymorphic
  `PrescribedMetricTarget.{u}` reduction, `16`-book extraction,
  `exitPolarizationExponent`, and three-displaced-quadratic polarization), and
- `CriticalEmbedding.Feedback.NeonCubicStageElimination` (2-point cubic
  elimination, 5-point quadratic collapse, and grand collapse to a single
  quadratic `MixedStageInput` oracle on smooth mean shifts)

to prove root-level target theorems for `CriticalEmbedding.PrescribedMetricTarget.{u}`
with the ENTIRE installation existence hypothesis eliminated.
-/

noncomputable section

open Set Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence Installation Correction.Phase1 Convergence.Smoothing Reference

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonDichotomyFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonDichotomyFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonDichotomyMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonDichotomyMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonDichotomyMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonDichotomyMapNorm neonDichotomyMapSeminorm neonDichotomyMapSpace

private abbrev neonDichotomyMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonDichotomyMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonDichotomyMapNorm A B
  infer_instance

attribute [local instance 2300] neonDichotomyMapOpNorm neonDichotomyMapTopology

private abbrev neonDichotomyLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonDichotomyLinearSeminorm

private abbrev neonDichotomySecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonDichotomySecondSeminorm

universe u v w

section UnconditionalDichotomy

local notation "Pos" => {x : ℝ // 0 < x}

/-- Exact data unconditionally delivered at the single least failed positive state
`(r, p)` by `original_metric_same_state_radial_failure_dichotomy` at exponent
`β r = blockExponent r / 8192` with pre-chosen `16`-book block prices,
source observation through `max (sourceOrder r) (blocks.block (r + 1)).grade`,
and slope-independent constant-3 forcing Hessian jets through `order r` on the
full smoothing buffer `b`. -/
structure UnconditionalFailedRadialState
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {I : Finset M} (atlas : BufferedScalarAtlas I n M)
    (guard : ℝ) (hg : 0 < guard)
    (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0)
    (blocks : PhysicalTransferBlocks atlas)
    (request common request' common' : ℕ → ℝ)
    (req' : ∀ k, 0 < request' k) (pos' : ∀ k, 0 < common' k)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (s : Pos) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ))
    (adjusted : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M))
    (W : Fin 4 → QuarticWeight n M)
    (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)) : Prop where
  prices : QuarticBlockPrices blocks
    (fun k ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (k + 1)))
      (K k) (fee k))
    (fun k ↦ quarticBlockVelocityPrice (K k))
  book : ∀ k, 4 * (16 : ℝ) ≤ (blocks.block k).velocityPrice ∧
    4 * 16 + (2 : ℝ) ^ (blocks.block (k + 1)).grade * (10 * 16 ^ 2) ≤
      (blocks.block k).comparisonPrice
  sourceObs : ∀ k, CorrectionSourceObservation atlas (blocks.block k)
    (max (sourceOrder k) (blocks.block (k + 1)).grade)
  request_le : ∀ k, request' k ≤ request k
  common_le : ∀ k, common' k ≤ common k
  adjusted_bounds : ∀ k, 0 < adjusted k ∧
    adjusted k ≤ nativeFirstGridBudget atlas blocks request' common' guard hg k
  adjusted_eq_paid : ∀ k, k ≤ 1 →
    adjusted k = nativeFirstGridBudget atlas blocks request' common' guard hg k
  first_weights :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    PricedQuarticWeights atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) 0
      (exitPolarizationExponent 0) start (K 0) (fee 0) W
  first_packet :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    PricedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) 0
      (exitPolarizationExponent 0) start (QuarticPacketFamily.ofWeights W)
  first_move :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h)
  first_raw :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent cap guard
    sys.raw 0 start first
  first_pass :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent cap guard
    passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first
  first_reached :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent cap guard
    let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      K fee exitPolarizationExponent
    sys.Reached weights start 1 first
  pos_block : 0 < r
  eligible :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent cap guard
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent
    let trace := prescribedFirstEdge packet start first
    sys.Reached trace start r p ∧ sys.standard r p ∧
      p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
  reached_packet :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent cap guard
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent
    sys.Reached packet start r p
  reached_adjusted :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent
    (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent (finiteExitCap atlas blocks adjusted guard hg) guard).Reached
      packet start r p
  amplitude_le_request : p.amplitude ≤ request r
  amplitude_le_common : p.amplitude ≤ common r
  amplitude_le_initial :
    p.amplitude ≤ installedQuarticAmplitude atlas blocks
      (nativeFirstGridBudget atlas blocks request' common' guard hg) guard hg
  minimal :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent cap guard
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      exitPolarizationExponent
    let trace := prescribedFirstEdge packet start first
    ∀ i, 0 < i → i < r → ∀ x : PhysicalIterationState (n := n) (M := M),
      sys.Reached trace start i x → sys.standard i x →
      x.amplitude ≤ h ^ (65 / 32 : ℝ) → x.amplitude ≤ cap i → ‖x.low atlas c s‖ < guard →
      PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) i
        (exitPolarizationExponent i) x
  sqrt_le_d :
    Real.sqrt (p.amplitude ^ (blockExponent r)) ≤
      33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
  d_le_b :
    33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) ≤
      p.width * p.amplitude ^ (blocks.block r).ε
  b_le_one : p.width * p.amplitude ^ (blocks.block r).ε ≤ 1
  hessian_jets :
    let b := p.width * p.amplitude ^ (blocks.block r).ε
    let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
      smooth μ hμ hμ₁ r (exitPolarizationExponent r)
      (exitPolarizationExponent_nonneg r) (exitPolarizationExponent_fine r) p
      windows.phase windows.wavelength
    ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
      let current := (site.scale : ℝ)⁻¹ •
        (site.reference ∘ ((site.chart i).symm : E n → M))
      let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
      ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
      ∀ j, j + 1 ≤ order r →
        ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
        ∀ (center : E n) (body : Set (E n)) (radius : ℝ), (ell : ℝ) ≤ radius →
          (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
          (∀ y ∈ body, ‖y - center‖ ≤ radius) →
          ForcingJet (j + 1) ell (site.chart i).target body
            (Hessian - fun _ ↦ Hessian center) (3 * radius)

/-- Five-point quadratic collapse input at a reached state `(r, p)` (one primary
solve `A` plus five quadratic `i = 1` solves `B, Up, Um, Vp, Vm`), directly
matching `NeonCubicElimination.physical_packet_of_five_quadratic_responses`. -/
def FiveQuadraticResponsesAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  ∃ (sampling : PhysicalFeedbackParameters n r)
    (windows' : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)),
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows'
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let solve := fun (i : Fin 4) (H : TensorSection (I := 𝓘(ℝ, E n)) (M := M))
      (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∃ A B Up Um : QuarticWeight n M,
      solve 0 0 1 {A} ∧
      solve 1 (quarticSecondForcing L.demand A) 5 {B} ∧
      solve 1 (NeonCubicElimination.quadSource L.demand
        (NeonCubicElimination.cubicPlus (2 * Real.sqrt (L.δ ^ 3)) A B)) 5 {Up} ∧
      solve 1 (NeonCubicElimination.quadSource L.demand
        (NeonCubicElimination.cubicMinus (2 * Real.sqrt (L.δ ^ 3)) A B)) 5 {Um} ∧
      let C := NeonCubicElimination.cubicWeight (2 * Real.sqrt (L.δ ^ 3)) Up Um
      solve 1 (NeonCubicElimination.quadSource L.demand
        (NeonCubicElimination.cubicPlus (2 * L.δ ^ 3) A C)) 5 univ ∧
      solve 1 (NeonCubicElimination.quadSource L.demand
        (NeonCubicElimination.cubicMinus (2 * L.δ ^ 3) A C)) 5 univ

/-- Grand collapse input at a reached state `(r, p)`: a single primary `U` with
`MixedPrimaryCover` plus a single quadratic (`i = 0`) `MixedStageInput` oracle on
smooth mean shifts `shiftMean U W`, directly matching
`NeonCubicElimination.physical_packet_of_quadratic_stage_oracle`. -/
def QuadraticStageOracleAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  ∃ (q : ℕ) (κ Cut : Type w) (J S F : Type)
    (hκ : DecidableEq κ) (hCut : DecidableEq Cut)
    (hJfin : Fintype J) (hJdec : DecidableEq J)
    (hSn : NormedAddCommGroup S) (hSi : InnerProductSpace ℝ S) (hSf : FiniteDimensional ℝ S)
    (hFn : NormedAddCommGroup F) (hFs : NormedSpace ℝ F),
    letI := hκ; letI := hCut; letI := hJfin; letI := hJdec
    letI := hSn; letI := hSi; letI := hSf; letI := hFn; letI := hFs
    ∃ (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
      (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
      (basis : Module.Basis J ℝ F)
      (sampling : PhysicalFeedbackParameters n r)
      (windows' : FeedbackMaterialWindows ag κ),
      let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows'
      let m := (blocks.block (r + 1)).grade
      let h := L.amplitude
      ∃ (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover L U)
        (native : U.Native L.chart L.obs (m + 2) L.δ),
        QuarticComponentSolve L.chart L.obs 0 0 L.reference m (Real.sqrt h) L.σ h L.δ 1 1 {U.weight} ∧
        ∀ (W : M → E (criticalDim n)) (hW : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ W),
          let V := NeonCubicElimination.shiftMean U W hW
          ∀ P : V.Native L.chart L.obs (m + 2) L.δ, P.wordPrice = native.wordPrice →
            (∀ b z, P.meanPrice b z = native.meanPrice b z + 10 * h ^ (-(1 / 40 : ℝ))) →
            ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ),
              let prices := mixedChainPrices (q := q) j dual basis L R rate m d 2 cover.countRate
              prices.1 ≤ 5 ∧ prices.2 ≤ 5 ∧
              Nonempty (MixedStageInput (Cut := Cut) (q := q) j dual basis L R rate m d V V V 0
                (NeonCubicElimination.shiftMeanCover cover W hW))

/-- Bridge `ThreeDisplacedQuadraticSolvesAt` + `16`-book bounds directly to
`PhysicalQuarticPacketSolve` at `β r = blockExponent r / 8192`. -/
theorem physicalQuarticPacketSolve_of_threeDisplacedQuadraticSolvesAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M))
    (hbook : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (hsol : ThreeDisplacedQuadraticSolvesAt ag blocks c s hs g Fstar smooth μ hμ hμ₁ r p) :
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
      (blockExponent r / 8192) p := by
  obtain ⟨windows', β_in, hβ₀, hβ, U, V, Z, K₀, L₀, K₁, L₁, K₂, L₂, Kq, Lq,
    hK₀, hL₀, hK₁, hL₁, hK₂, hL₂, hKq, hLq, τ, hτ, out₁, out₂, out₃,
    sU, sV, sZ, q₁, q₂, q₃⟩ := hsol
  exact physicalQuarticPacketSolve_of_three_displaced_quadratics ag blocks c s hs g Fstar smooth
    μ hμ hμ₁ r β_in hβ₀ hβ p windows' U V Z hK₀ hL₀ hK₁ hL₁ hK₂ hL₂ hKq hLq hbook hτ
    sU sV sZ q₁ q₂ q₃

/-- Bridge `FiveQuadraticResponsesAt` + `16`-book bounds directly to
`PhysicalQuarticPacketSolve` at `β r = blockExponent r / 8192`. -/
theorem physicalQuarticPacketSolve_of_fiveQuadraticResponsesAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M))
    (hbook : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (hsol : FiveQuadraticResponsesAt ag blocks c s hs g Fstar smooth μ hμ hμ₁ r p) :
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
      (blockExponent r / 8192) p := by
  obtain ⟨sampling, windows', A, B, Up, Um, hA, hB, hUp, hUm, hVp, hVm⟩ := hsol
  exact NeonCubicElimination.physical_packet_of_five_quadratic_responses blocks smooth μ hμ hμ₁
    sampling windows' hbook A B Up Um hA hB hUp hUm hVp hVm

/-- Bridge `QuadraticStageOracleAt` + `16`-book bounds directly to
`PhysicalQuarticPacketSolve` at `β r = blockExponent r / 8192`. -/
theorem physicalQuarticPacketSolve_of_quadraticStageOracleAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M))
    (hbook : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (hsol : QuadraticStageOracleAt.{u, v, w} ag blocks c s hs g Fstar smooth μ hμ hμ₁ r p) :
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
      (blockExponent r / 8192) p := by
  obtain ⟨q, κ, Cut, J, S, F, hκ, hCut, hJfin, hJdec, hSn, hSi, hSf, hFn, hFs, hrest⟩ := hsol
  let _ := hκ; let _ := hCut; let _ := hJfin; let _ := hJdec
  let _ := hSn; let _ := hSi; let _ := hSf; let _ := hFn; let _ := hFs
  obtain ⟨j, dual, basis, sampling, windows', U, cover, native, hfirst, horacle⟩ := hrest
  exact NeonCubicElimination.physical_packet_of_quadratic_stage_oracle (Cut := Cut) (q := q)
    j dual basis blocks smooth μ hμ hμ₁ sampling windows' hbook U cover native hfirst horacle

/-- Per-manifold unconditional same-state radial failure dichotomy with explicit
`16`-book block bounds and exponent `β r = blockExponent r / 8192` for every
`8 ≤ n` and every smooth metric `g` on a compact smooth Hausdorff `n`-manifold
`M : Type u` (zero installation hypotheses!). -/
theorem unconditional_same_state_radial_dichotomy_with_book
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 8 ≤ n) (g : Reference.Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (reserve : ℝ), 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0),
      (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) → (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) →
      0 < (fee 0 1 : ℝ) →
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
        4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
          (blocks.block r).comparisonPrice) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧ (∀ r, common' r ≤ common r) ∧
    ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
      (s : Pos), (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
      ((∃ F : M → E (criticalDim n), PrescribedMetricWitness g F) ∨
        ∀ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
          ∃ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            UnconditionalFailedRadialState atlas guard hg order sourceOrder K fee blocks
              request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
              c windows adjusted first W r p ∧
            ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r
                (blockExponent r / 8192) p) := by
  obtain ⟨I, atlas, cut, reserve, hres, atGuard⟩ :=
    original_metric_same_state_radial_failure_dichotomy hn g
  refine ⟨I, atlas, cut, reserve, hres, ?_⟩
  intro guard hg hguard order sourceOrder K fee hK hL hfee01
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ :=
    atGuard guard hg hguard order sourceOrder K fee hfee01
  have hbook : ∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice :=
    fun r ↦ quarticBlockPrices_book_bounds_of_sum prices r (hK r) (hL r)
  refine ⟨blocks, prices, hbook, sourceObs, ?_⟩
  intro request common req pos
  obtain ⟨request', common', req', pos', hreq_le, hcomm_le, atSlope⟩ :=
    atSchedules request common req pos
  refine ⟨request', common', req', pos', hreq_le, hcomm_le, ?_⟩
  intro μ hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, atBeta⟩ := atSlope μ hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  rcases atBeta exitPolarizationExponent exitPolarizationExponent_nonneg
      exitPolarizationExponent_fine with hWitness | hFail
  · exact Or.inl hWitness
  · right
    intro c windows
    obtain ⟨hs, atWin⟩ := hFail c
    obtain ⟨first, W, hW, hP, hMove, atTail⟩ := atWin windows
    obtain ⟨htail, ht0, ht1⟩ :=
      nativeFirstGridBudget_self_tail atlas blocks request' common' req' pos' guard hg
    obtain ⟨adjusted, hadj, hret, hraw, hpass, hreachW, r, p, hrpos, helig, hreachP,
      hreachAdj, hampReq, hampComm, hampH, hnoSolve, hmin, hd1, hd2, hb1, hjets⟩ :=
      atTail _ htail ht0 ht1
    refine ⟨hs, adjusted, first, W, r, p, ?_, hnoSolve⟩
    exact ⟨prices, hbook, sourceObs, hreq_le, hcomm_le, hadj, hret, hW, hP, hMove,
      hraw, hpass, hreachW, hrpos, helig, hreachP, hreachAdj, hampReq, hampComm, hampH,
      fun i hi hir x h1 h2 h3 h4 h5 ↦ hmin i hi hir x ⟨h1, h2, h3, h4, h5⟩,
      hd1, hd2, hb1, hjets⟩

/-- Flexible installation-free root target theorem for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: eliminates the entire
installation (`I, atlas, cut, reserve, blocks, prices, 16-book bounds,
sourceObs, aligned schedules, Fstar, smooth, s, MeasuredRadialExecution,
constant-3 forcing Hessian jets`). The caller chooses legal-order schedules
`(guard ≤ reserve, order, sourceOrder, 16-book K/fee)`, post-block
`(request, common)`, `(μ ∈ (0, 1], upper > 0)`, and `(c, windows)`, and solves
`PhysicalQuarticPacketSolve` at the single resulting least failed positive
state `(r, p)`. -/
theorem prescribedMetricTarget_of_flexible_same_state_radial_packet_solve (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          0 < (fee 0 1 : ℝ) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) → (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  UnconditionalFailedRadialState atlas guard hg order sourceOrder K fee blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r
                    (blockExponent r / 8192) p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_connected_draft_witnesses.{u} (max 8 n₀) ?_
  intro n hn M _ _ _ _ _ _ _ g
  obtain ⟨I, atlas, cut, reserve, hres, atGuard⟩ :=
    unconditional_same_state_radial_dichotomy_with_book (le_trans (le_max_left 8 n₀) hn) g
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, atBlocks⟩ :=
    hclosed n hn M g I atlas cut reserve hres
  obtain ⟨blocks, prices, hbook, sourceObs, atSchedules⟩ :=
    atGuard guard hg hguard order sourceOrder K fee hK hL hfee01
  obtain ⟨request, common, req, pos, atAligned⟩ := atBlocks blocks prices hbook sourceObs
  obtain ⟨request', common', req', pos', hreq_le, hcomm_le, atSlope⟩ :=
    atSchedules request common req pos
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hcomm_le
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, hdich⟩ := atSlope μ hμ hμ₁ upper hupper
  rcases hdich with hWitness | hFail
  · exact hWitness
  · exfalso
    obtain ⟨c, windows, hsolve⟩ := atEmbedding Fstar smooth s hs_upper hs₁
    obtain ⟨hs, adjusted, first, W, r, p, hstate, hnoSolve⟩ := hFail c windows
    exact hnoSolve (hsolve hs adjusted first W r p hstate)

/-- Canonical installation-free root target theorem 1 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: fixes `guard = reserve`,
`K = fee = 4` (giving `16`-book block bounds), `μ = 1`, `upper = 1`, `c = 0`,
`windows = canonicalFeedbackMaterialWindows atlas`, and
`β r = blockExponent r / 8192`. The caller supplies ONLY legal-order schedules
`(order, sourceOrder)` before `blocks`, `(request, common)` after `blocks`, and
`PhysicalQuarticPacketSolve` at the single resulting least failed positive state
`(r, p)` (carrying constant-3 forcing Hessian jets through `order r` on the full
smoothing buffer). -/
theorem prescribedMetricTarget_of_same_state_radial_packet_solve (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            UnconditionalFailedRadialState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (canonicalFeedbackMaterialWindows atlas) adjusted first W r p →
            PhysicalQuarticPacketSolve atlas (fun _ ↦ 0) s hs blocks.block g Fstar
              ((s : ℝ) * 1) r (blockExponent r / 8192) p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨order, sourceOrder, atBlocks⟩ := hclosed n hn M g I atlas cut reserve hres
  have h16 : (16 : ℝ≥0) ≤ ∑ _ : Fin 4, (4 : ℝ≥0) := by
    apply le_of_eq
    apply NNReal.coe_injective
    push_cast
    simp only [Fin.sum_univ_four]
    norm_num
  refine ⟨reserve, hres, le_rfl, order, sourceOrder, fun _ _ ↦ 4, fun _ _ ↦ 4,
    fun _ ↦ h16, fun _ ↦ h16, by norm_num, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' _ _
  refine ⟨1, zero_lt_one, le_rfl, 1, zero_lt_one, ?_⟩
  intro Fstar smooth s _ _
  refine ⟨fun _ ↦ 0, canonicalFeedbackMaterialWindows atlas, ?_⟩
  intro hs adjusted first W r p hstate
  exact atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate

/-- Flexible installation-free root target theorem for
`CriticalEmbedding.PrescribedMetricTarget.{u}` taking
`ThreeDisplacedQuadraticSolvesAt` (Primary `U`, Quadratic `V`, Cubic `Z`, and
three displaced quadratic solves with prices `≤ 8`) at the single least failed
positive state `(r, p)`. -/
theorem prescribedMetricTarget_of_flexible_three_displaced_solves (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          0 < (fee 0 1 : ℝ) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) → (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  UnconditionalFailedRadialState atlas guard hg order sourceOrder K fee blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  ThreeDisplacedQuadraticSolvesAt atlas blocks c s hs g Fstar smooth
                    μ hμ hμ₁ r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, atBlocks⟩ :=
    hclosed n hn M g I atlas cut reserve hres
  refine ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atAligned⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' hreq_le hcomm_le
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hcomm_le
  refine ⟨μ, hμ, hμ₁, upper, hupper, ?_⟩
  intro Fstar smooth s hs_upper hs₁
  obtain ⟨c, windows, hsolve⟩ := atEmbedding Fstar smooth s hs_upper hs₁
  refine ⟨c, windows, ?_⟩
  intro hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_threeDisplacedQuadraticSolvesAt atlas blocks c s hs g Fstar
    smooth μ hμ hμ₁ r p (hstate.book r) (hsolve hs adjusted first W r p hstate)

/-- Canonical installation-free root target theorem 2 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: takes ONLY legal-order schedules
`(order, sourceOrder)` before `blocks`, `(request, common)` after `blocks`, and
`ThreeDisplacedQuadraticSolvesAt` at the single resulting least failed positive
state `(r, p)`. -/
theorem prescribedMetricTarget_of_same_state_three_displaced_solves (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            UnconditionalFailedRadialState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (canonicalFeedbackMaterialWindows atlas) adjusted first W r p →
            ThreeDisplacedQuadraticSolvesAt atlas blocks (fun _ ↦ 0) s hs g Fstar smooth
              1 zero_lt_one le_rfl r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨order, sourceOrder, atBlocks⟩ := hclosed n hn M g I atlas cut reserve hres
  refine ⟨order, sourceOrder, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_threeDisplacedQuadraticSolvesAt atlas blocks (fun _ ↦ 0) s hs
    g Fstar smooth 1 zero_lt_one le_rfl r p (hstate.book r)
    (atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate)

/-- Flexible installation-free root target theorem for
`CriticalEmbedding.PrescribedMetricTarget.{u}` using the 5-point quadratic
collapse (`FiveQuadraticResponsesAt`: 1 primary + 5 quadratic solves) at the
single least failed positive state `(r, p)`. -/
theorem prescribedMetricTarget_of_flexible_five_quadratic_responses (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          0 < (fee 0 1 : ℝ) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) → (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  UnconditionalFailedRadialState atlas guard hg order sourceOrder K fee blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  FiveQuadraticResponsesAt atlas blocks c s hs g Fstar smooth μ hμ hμ₁ r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, atBlocks⟩ :=
    hclosed n hn M g I atlas cut reserve hres
  refine ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atAligned⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' hreq_le hcomm_le
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hcomm_le
  refine ⟨μ, hμ, hμ₁, upper, hupper, ?_⟩
  intro Fstar smooth s hs_upper hs₁
  obtain ⟨c, windows, hsolve⟩ := atEmbedding Fstar smooth s hs_upper hs₁
  refine ⟨c, windows, ?_⟩
  intro hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_fiveQuadraticResponsesAt atlas blocks c s hs g Fstar
    smooth μ hμ hμ₁ r p (hstate.book r) (hsolve hs adjusted first W r p hstate)

/-- Canonical installation-free root target theorem 3 for
`CriticalEmbedding.PrescribedMetricTarget.{u}` using the 5-point quadratic
collapse (`FiveQuadraticResponsesAt`: 1 primary + 5 quadratic solves, ZERO cubic
or quartic stage input) at the single least failed positive state `(r, p)`. -/
theorem prescribedMetricTarget_of_same_state_five_quadratic_responses (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            UnconditionalFailedRadialState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (canonicalFeedbackMaterialWindows atlas) adjusted first W r p →
            FiveQuadraticResponsesAt atlas blocks (fun _ ↦ 0) s hs g Fstar smooth
              1 zero_lt_one le_rfl r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨order, sourceOrder, atBlocks⟩ := hclosed n hn M g I atlas cut reserve hres
  refine ⟨order, sourceOrder, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_fiveQuadraticResponsesAt atlas blocks (fun _ ↦ 0) s hs
    g Fstar smooth 1 zero_lt_one le_rfl r p (hstate.book r)
    (atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate)

/-- Flexible installation-free Grand Collapse root target theorem for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: reduces the entire global
isometric embedding problem to a single primary `U` with `MixedPrimaryCover`
plus a single quadratic (`i = 0`) `MixedStageInput` oracle on smooth mean shifts
`shiftMean U W` at the single least failed positive state `(r, p)`. -/
theorem prescribedMetricTarget_of_flexible_quadratic_stage_oracle (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          0 < (fee 0 1 : ℝ) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) → (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  UnconditionalFailedRadialState atlas guard hg order sourceOrder K fee blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  QuadraticStageOracleAt.{u, u, w} atlas blocks c s hs g Fstar smooth
                    μ hμ hμ₁ r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, atBlocks⟩ :=
    hclosed n hn M g I atlas cut reserve hres
  refine ⟨guard, hg, hguard, order, sourceOrder, K, fee, hK, hL, hfee01, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atAligned⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' hreq_le hcomm_le
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hcomm_le
  refine ⟨μ, hμ, hμ₁, upper, hupper, ?_⟩
  intro Fstar smooth s hs_upper hs₁
  obtain ⟨c, windows, hsolve⟩ := atEmbedding Fstar smooth s hs_upper hs₁
  refine ⟨c, windows, ?_⟩
  intro hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_quadraticStageOracleAt.{u, u, w} atlas blocks c s hs g Fstar
    smooth μ hμ hμ₁ r p (hstate.book r) (hsolve hs adjusted first W r p hstate)

/-- Canonical installation-free Grand Collapse root target theorem 4 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: takes ONLY legal-order schedules
`(order, sourceOrder)` before `blocks`, `(request, common)` after `blocks`, and
`QuadraticStageOracleAt` (a single primary `U` + a single quadratic `i = 0`
`MixedStageInput` oracle on smooth mean shifts) at the single resulting least
failed positive state `(r, p)`. -/
theorem prescribedMetricTarget_of_same_state_quadratic_stage_oracle (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            UnconditionalFailedRadialState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (canonicalFeedbackMaterialWindows atlas) adjusted first W r p →
            QuadraticStageOracleAt.{u, u, w} atlas blocks (fun _ ↦ 0) s hs g Fstar smooth
              1 zero_lt_one le_rfl r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_same_state_radial_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas cut reserve hres
  obtain ⟨order, sourceOrder, atBlocks⟩ := hclosed n hn M g I atlas cut reserve hres
  refine ⟨order, sourceOrder, ?_⟩
  intro blocks prices hbook sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_quadraticStageOracleAt.{u, u, w} atlas blocks (fun _ ↦ 0) s hs
    g Fstar smooth 1 zero_lt_one le_rfl r p (hstate.book r)
    (atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate)

end UnconditionalDichotomy

end CriticalEmbedding.Endpoint
