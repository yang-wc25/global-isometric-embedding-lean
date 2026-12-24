import CriticalEmbedding.Feedback.Neon2Stage2UniformReserve

/-!
# Stage-2 Sign-Free Intensity Floor & Band-1 Density Floor

Modular zero-blocker slice extracted from `Neon2TwoBandStage2Bridge.lean`:
imports `Neon2Stage2UniformReserve` (`exists_stage2_single_count_reserve`,
`stage2UniformReserve`, `stage2UniformReserve_pos`) and establishes
`stage2_zero_intensity_floor` and `stage2_band1_density_floor_and_jets`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev floorDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] floorDualSeminorm

private abbrev floorFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev floorFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] floorFormNorm floorFormSeminorm

private abbrev floorFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] floorFormSpace

private abbrev floorReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] floorReaderNorm

section Stage2Band1Floor

/-- **Sign-Free Stage-2 Zeroth Intensity Floor**:
For **ANY** smooth symmetric tensor `T_unit` with `‖chartTensorField (site.chart o) T_unit.val z‖ ≤ 1`
on `site.obs o` (**no positivity assumption on `T_unit`!**), choosing
`scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ * (1 + ‖integerFeedbackStressRead tensor‖)`
guarantees `1 ≤ (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities ...` everywhere! -/
theorem stage2_zero_intensity_floor {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site₂ (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) r xm}
    (E₀₂ : ReachedGaussianPartition R₂)
    (order sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ)
    (m₀ : ↥E₀₂.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hsize : ∀ i, m₀ i ≤ sheets)
    (hobs : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hnorm : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slots i) z‖ ≤ M₀)
    (hmargin : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slots i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hUnit : ∀ o : L, ∀ z ∈ site₂.obs o, ‖chartTensorField (site₂.chart o) site₂.demand.val z‖ ≤ 1) :
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead tensor‖)
    let G₂ := E₀₂.gaussian R₂ order
    ∀ (i : ↥E₀₂.labels) (a : Fin (R₂ i.val).packet.count) (z : (E₀₂.equation R₂ i).domain),
      (1 : ℝ) ≤ (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
        ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 := by
  classical
  intro scalar₂ G₂ i a z
  have hcntPos : 0 < m₀ i := by
    have hcard := Fintype.card_congr (slots i)
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    rw [hcard]
    exact (R₂ i.val).packet.positiveCount
  have hcsLt : m₀ i - 1 < sheets := by have := hsize i; omega
  let cIdx : Fin sheets := ⟨m₀ i - 1, hcsLt⟩
  have hcEq : cIdx.val + 1 = m₀ i := by dsimp only [cIdx]; omega
  let part := materialChartPart (site₂.chart (own i.val)) (E₀₂.part i)
  let Nd := (R₂ i.val).dividedEquation part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1
  let Ad := (R₂ i.val).dividedCover part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1
  let Gd := (R₂ i.val).dividedGaussian part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1 order
  let readings := (R₂ i.val).divided_template_readings part (E₀₂.charts i).1 (E₀₂.charts i).2.1
    (E₀₂.charts i).2.2.1 (slots i) order
  let a₀ : Fin (m₀ i) := (slots i).symm a
  have ha₀ : slots i a₀ = a := (slots i).apply_symm_apply a
  let H : StrongDual ℝ S := (E₀₂.equation R₂ i).readGlobalMeanTensor site₂.demand z.val
  have hReadEq : (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 =
      (Ad z).selected 0 scalar₂ H (Gd.labels z (slots i a₀)).1 (Gd.labels z (slots i a₀)).2 := by
    have hzero := E₀₂.sharedTargets_zero R₂ order scalar₂
    have htab := ((R₂ i.val).divided_table_reads part (E₀₂.charts i).1 (E₀₂.charts i).2.1
      (E₀₂.charts i).2.2.1 order scalar₂).1 z 0 H
    change (E₀₂.cover R₂ i z).selected 0 scalar₂
      ((E₀₂.equation R₂ i).readGlobalMeanTensor (E₀₂.sharedTargets R₂ order scalar₂ 0).tensorField z.val)
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 = _
    rw [hzero, ha₀]
    exact congrFun (congrFun htab.symm ((Gd.labels z a).1)) ((Gd.labels z a).2)
  rw [hReadEq]
  let Q := (Ad z).menu (Gd.labels z (slots i a₀)).1
  let raw := (R₂ i.val).packet.templateRaw (slots i) z.val a₀
  let p : Fin (m₀ i) → E n := fun j => raw.2.1 (raw.1 j)
  have hQeq : (Ad z).selected 0 scalar₂ H (Gd.labels z (slots i a₀)).1 (Gd.labels z (slots i a₀)).2 =
      scalar₂ * Real.exp (inner ℝ (p a₀) (matrixExponentialMomentInverse p 0)) +
        inner ℝ (p a₀) ((matrixExponentialHessian p 0).inverse (raw.2.1 H)) := by
    have hcol : ∀ j : Fin (m₀ i),
        readings.coordinate z (Nd.projectMean z.val z.property (Q.column (readings.enumeration z a₀ j))) = p j := by
      intro j
      rw [← readings.column z a₀ j, ← readings.read z a₀]
    have hformula := Q.intensity_eq_in_coordinates ((Ad z).signed (Gd.labels z (slots i a₀)).1)
      (readings.enumeration z a₀) (readings.coordinate z)
      (scalar₂ * ((Ad z).guard (Gd.labels z (slots i a₀)).1) ^ 2)
      ((Ad z).mask (Gd.labels z (slots i a₀)).1) H a₀
    have hguard : (Ad z).guard (Gd.labels z (slots i a₀)).1 = 1 := (readings.guard z a₀).symm
    have hmask : (Ad z).mask (Gd.labels z (slots i a₀)).1 = 1 := (readings.mask z a₀).symm
    have hlbl : readings.enumeration z a₀ a₀ = (Gd.labels z (slots i a₀)).2 := readings.label z a₀
    have hreadH : readings.coordinate z (Nd.projectMean z.val z.property H) = raw.2.1 H :=
      (readings.read z a₀ H).symm
    have hfun : (fun j => readings.coordinate z
        (Nd.projectMean z.val z.property (Q.column (readings.enumeration z a₀ j)))) = p :=
      funext hcol
    change Q.intensity (if (0 : ℕ) = 0 then scalar₂ * ((Ad z).guard (Gd.labels z (slots i a₀)).1) ^ 2 else 0)
      ((Ad z).mask (Gd.labels z (slots i a₀)).1) H (Gd.labels z (slots i a₀)).2 = _
    rw [if_pos rfl, ← hlbl, hformula, hfun, hguard, hmask, hreadH]
    ring
  rw [hQeq]
  have hRawN : ‖raw‖ ≤ M₀ := (norm_le_pi_norm ((R₂ i.val).packet.templateRaw (slots i) z.val) a₀).trans
    (hnorm i z.val z.property)
  have hOpN : ‖raw.2.1‖ ≤ M₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hRawN)
  have hColN (j : Fin (m₀ i)) : ‖raw.1 j‖ ≤ M₀ :=
    (norm_le_pi_norm raw.1 j).trans ((le_max_left _ _).trans hRawN)
  have hpNorm (j : Fin (m₀ i)) : ‖p j‖ ≤ M₀ ^ 2 := by
    calc ‖raw.2.1 (raw.1 j)‖ ≤ ‖raw.2.1‖ * ‖raw.1 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * M₀ := mul_le_mul hOpN (hColN j) (norm_nonneg _) hM₀
      _ = M₀ ^ 2 := (sq M₀).symm
  have hHNorm : ‖H‖ ≤ ‖integerFeedbackStressRead tensor‖ := by
    have hread := congrFun ((E₀₂.equation R₂ i).readGlobalMeanTensor_eq_fixedStressRead site₂.demand) z.val
    have hstr : (E₀₂.equation R₂ i).stress = tensor := (R₂ i.val).tensor_eq
    change ‖(E₀₂.equation R₂ i).readGlobalMeanTensor site₂.demand z.val‖ ≤ _
    rw [hread, Function.comp_apply, hstr]
    calc ‖integerFeedbackStressRead tensor (chartTensorField (site₂.chart (own i.val)) site₂.demand.val z.val)‖
        ≤ ‖integerFeedbackStressRead tensor‖ *
            ‖chartTensorField (site₂.chart (own i.val)) site₂.demand.val z.val‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖integerFeedbackStressRead tensor‖ * 1 :=
          mul_le_mul_of_nonneg_left (hUnit (own i.val) z.val (hobs i z.property))
            (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead tensor))
      _ = ‖integerFeedbackStressRead tensor‖ := mul_one _
  have hvHNorm : ‖raw.2.1 H‖ ≤ M₀ * ‖integerFeedbackStressRead tensor‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hOpN hHNorm (norm_nonneg _) hM₀)
  have hResLe : (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
      M₀ γ hM₀ hγ).choose ≤ stage2UniformReserve n sheets M₀ γ hM₀ hγ := by
    have hle := Finset.single_le_sum
      (f := fun c : Fin sheets =>
        (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose)
      (fun c _ => (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose_spec.1.le)
      (Finset.mem_univ cIdx)
    unfold stage2UniformReserve
    linarith
  have hSpec := (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
    M₀ γ hM₀ hγ).choose_spec.2
  have hCge : (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
      M₀ γ hM₀ hγ).choose * (1 + ‖integerFeedbackStressRead tensor‖) ≤ scalar₂ :=
    mul_le_mul_of_nonneg_right hResLe
      (add_nonneg zero_le_one (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead tensor)))
  -- Reindex `p : Fin (m₀ i) → E n` along `hcEq : cIdx.val + 1 = m₀ i`.
  let eFin : Fin (cIdx.val + 1) ≃ Fin (m₀ i) := finCongr hcEq
  let p' : Fin (cIdx.val + 1) → E n := p ∘ eFin
  have hp'N : ∀ j, ‖p' j‖ ≤ M₀ ^ 2 := fun j => hpNorm (eFin j)
  have hp'M : ∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p' j) u := fun u hu => by
    obtain ⟨j, hj⟩ := hmargin i z.val z.property a₀ u hu
    exact ⟨eFin.symm j, by simpa only [p', Function.comp_apply, Equiv.apply_symm_apply] using hj⟩
  have hApply := hSpec p' hp'N hp'M (eFin.symm a₀) ‖integerFeedbackStressRead tensor‖ scalar₂
    (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead tensor)) hCge (raw.2.1 H) hvHNorm
  have hSame :
      scalar₂ * Real.exp (inner ℝ (p' (eFin.symm a₀)) (matrixExponentialMomentInverse p' 0)) +
        inner ℝ (p' (eFin.symm a₀)) ((matrixExponentialHessian p' 0).inverse (raw.2.1 H)) =
      scalar₂ * Real.exp (inner ℝ (p a₀) (matrixExponentialMomentInverse p 0)) +
        inner ℝ (p a₀) ((matrixExponentialHessian p 0).inverse (raw.2.1 H)) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (f : Fin k₂ → E n) (b : Fin k₂),
        let ef := finCongr hk
        scalar₂ * Real.exp (inner ℝ ((f ∘ ef) (ef.symm b)) (matrixExponentialMomentInverse (f ∘ ef) 0)) +
          inner ℝ ((f ∘ ef) (ef.symm b)) ((matrixExponentialHessian (f ∘ ef) 0).inverse (raw.2.1 H)) =
        scalar₂ * Real.exp (inner ℝ (f b) (matrixExponentialMomentInverse f 0)) +
          inner ℝ (f b) ((matrixExponentialHessian f 0).inverse (raw.2.1 H)) := by
      rintro k₁ k₂ rfl f b
      rfl
    exact hAux _ _ hcEq p a₀
  rwa [← hSame]

/-- **Stage-2 Coarse `sharedTargets` Jets & Band-1 Intensity Floor**:
Given `ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o) (chartTensorField ... T_unit) 1`,
calls `E₀₂.paid_shared_source_jets` at `(w := d₀, v := d₀)` and proves the Band-1 (`d₁ = √(site.δ)`)
intensity floor `1/2 ≤ ∑ k : Fin (p₂ + 1), d₁^k * intensities₂ k` whenever
`site.amplitude ^ par.β * (1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|) ≤ 1 / 2`! -/
theorem stage2_band1_density_floor_and_jets {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site₂ (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) r xm}
    (E₀₂ : ReachedGaussianPartition R₂)
    (stage order p₂ J₂ sheets : ℕ) (hp₂ : p₂ ≤ J₂)
    (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site₂.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site₂.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (bumps : E₀₂.PhysicalBumps R₂ d₀) (siteSmall : (site₂.scale : ℝ) ≤ 1)
    (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀₂.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hsize : ∀ i, m₀ i ≤ sheets)
    (hcut : ∀ i : ↥E₀₂.labels, (R₂ i.val).ground.cut = physicalGroundCutoff n)
    (hdamping : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.PolynomialGaussianBounds r rate value)
    (hangular : ∀ i : ↥E₀₂.labels, (E₀₂.gaussian R₂ order i).law₀.real Set.univ ≤ mass)
    (hdensity : ∀ (i : ↥E₀₂.labels) a, ((R₂ i.val).packet.density a : ℝ) ≤ mass)
    (hobs : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hnorm : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slots i) z‖ ≤ M₀)
    (hmargin : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slots i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hraw : ∀ i : ↥E₀₂.labels,
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slots i)) slow)
    (hgauss : ∀ (i : ↥E₀₂.labels) K, K ⊆ (R₂ i.val).packet.window →
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hDemandJet : ∀ o : L, ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o)
      (chartTensorField (site₂.chart o) site₂.demand.val) 1) :
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead tensor‖)
    let fees₂ := physicalSolvedSourcePrices site₂.atlas ⟨site₂.window, site₂.closed, site₂.inside⟩
      tensor J₂ sheets (‖integerFeedbackStressRead tensor‖ * 1) mass joint rate value M₀ γ slow
      scalar₂ positive hγ
    let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
    let target₂ := E₀₂.sharedTargets R₂ order scalar₂
    let G₂ := E₀₂.gaussian R₂ order
    (∀ k ≤ J₂, ∀ i : ↥E₀₂.labels,
      WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (target₂ k).chartRead i z) (fees₂ k).1 ∧
      ∀ a, WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (target₂ k).densityRead R₂ E₀₂ order k scalar₂ i a z)
        (fees₂ k).2) ∧
    (site₂.amplitude ^ par.β * tail₂ ≤ 1 / 2 →
      ∀ (i : ↥E₀₂.labels) a (z : (E₀₂.equation R₂ i).domain),
        (1 / 2 : ℝ) ≤ ∑ k : Fin (p₂ + 1), (Real.sqrt site₂.δ) ^ k.val *
          (target₂ k.val).intensities R₂ E₀₂ k.val scalar₂ i z
            ((G₂ i).labels z a).1 ((G₂ i).labels z a).2) := by
  classical
  intro scalar₂ fees₂ tail₂ target₂ G₂
  have hfirst := E₀₂.initial_from_physical_demand R₂ order J₂ scalar₂ d₀ 1 hobs hDemandJet
  have hpaid := E₀₂.paid_shared_source_jets R₂ order J₂ scalar₂
    (‖integerFeedbackStressRead tensor‖ * 1) d₀ d₀ le_rfl hd₀One bumps siteSmall sheets
    rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots hsize hcut hdamping
    hangular hdensity hnorm hmargin hraw hgauss hfirst
  refine ⟨hpaid, ?_⟩
  intro hTail i a z
  have hUnit : ∀ o : L, ∀ y ∈ site₂.obs o,
      ‖chartTensorField (site₂.chart o) site₂.demand.val y‖ ≤ 1 := fun o y hy => by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      (hDemandJet o).2.2.2 0 (Nat.zero_le _) y hy
  have hFloor0 : (1 : ℝ) ≤ (target₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 :=
    stage2_zero_intensity_floor E₀₂ order sheets M₀ γ hM₀ hγ m₀ slots hsize hobs hnorm hmargin hUnit i a z
  let d₁ : ℝ := Real.sqrt site₂.δ
  have hd₁NN : 0 ≤ d₁ := Real.sqrt_nonneg _
  have hRatioEq : d₁ / (d₀ : ℝ) = site₂.amplitude ^ par.β := by
    dsimp only [d₁]
    rw [hd₀Eq]
    have hδeq : site₂.δ = site₂.amplitude ^ blockExponent stage * (site₂.amplitude ^ par.β) ^ 2 := by
      change site₂.amplitude ^ site₂.exponent = _
      rw [hsiteExp, Real.rpow_add site₂.positive, mul_comm (2 : ℝ) par.β,
        Real.rpow_mul site₂.positive.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hδeq, Real.sqrt_mul (Real.rpow_nonneg site₂.positive.le _),
      Real.sqrt_sq (Real.rpow_nonneg site₂.positive.le _)]
    have hd₀Pos : 0 < Real.sqrt (site₂.amplitude ^ blockExponent stage) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)
    field_simp [hd₀Pos.ne']
  have hRatioNN : 0 ≤ d₁ / (d₀ : ℝ) := by
    rw [hRatioEq]; exact Real.rpow_nonneg site₂.positive.le _
  have hRatioLe1 : d₁ / (d₀ : ℝ) ≤ 1 := by
    rw [hRatioEq]; exact Real.rpow_le_one site₂.positive.le site₂.small par.beta_pos.le
  let q := fun k : ℕ => (target₂ k).intensities R₂ E₀₂ k scalar₂ i z
    ((G₂ i).labels z a).1 ((G₂ i).labels z a).2
  have hTerm (s : Fin p₂) : |d₁ ^ (s.val + 1) * q (s.val + 1)| ≤
      site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| := by
    have hle : s.val + 1 ≤ J₂ := (Nat.succ_le_of_lt s.isLt).trans hp₂
    have hval := ((target₂ (s.val + 1)).densityRead_spec R₂ E₀₂ order (s.val + 1) scalar₂ i a).2 z
    have hnormK : (d₀ : ℝ) ^ (s.val + 1) * |q (s.val + 1)| ≤ (fees₂ (s.val + 1)).2 := by
      have h0 := ((hpaid (s.val + 1) hle i).2 a).2 0 (Nat.zero_le _) z.val z.property
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (pow_nonneg d₀.property.le _)] at h0
      change (d₀ : ℝ) ^ (s.val + 1) *
          |(target₂ (s.val + 1)).densityRead R₂ E₀₂ order (s.val + 1) scalar₂ i a z.val| ≤
          (fees₂ (s.val + 1)).2 at h0
      rw [hval] at h0
      exact h0
    have hpow : (d₁ / (d₀ : ℝ)) ^ (s.val + 1) ≤ site₂.amplitude ^ par.β := by
      rw [pow_succ, ← hRatioEq]
      exact mul_le_of_le_one_left hRatioNN (pow_le_one₀ hRatioNN hRatioLe1)
    calc |d₁ ^ (s.val + 1) * q (s.val + 1)|
        = (d₁ / (d₀ : ℝ)) ^ (s.val + 1) * ((d₀ : ℝ) ^ (s.val + 1) * |q (s.val + 1)|) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hd₁NN _), div_pow]
          field_simp [pow_ne_zero _ d₀.property.ne']
      _ ≤ site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| :=
          mul_le_mul hpow (hnormK.trans (le_abs_self _))
            (mul_nonneg (pow_nonneg d₀.property.le _) (abs_nonneg _))
            (Real.rpow_nonneg site₂.positive.le _)
  have hSumLe : |∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)| ≤ 1 / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)‖
        ≤ ∑ s : Fin p₂, ‖d₁ ^ (s.val + 1) * q (s.val + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ s : Fin p₂, site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| :=
          Finset.sum_le_sum fun s _ => by simpa only [Real.norm_eq_abs] using hTerm s
      _ = site₂.amplitude ^ par.β * ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2| := (Finset.mul_sum ..).symm
      _ ≤ site₂.amplitude ^ par.β * tail₂ :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (Real.rpow_nonneg site₂.positive.le _)
      _ ≤ 1 / 2 := hTail
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  change (1 / 2 : ℝ) ≤ q 0 + ∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)
  linarith only [(abs_le.mp hSumLe).1, hFloor0]

end Stage2Band1Floor

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
