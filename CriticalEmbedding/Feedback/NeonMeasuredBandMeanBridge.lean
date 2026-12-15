import CriticalEmbedding.Feedback.NeonOriginalMeasuredFailureInputs
import CriticalEmbedding.Feedback.PhysicalOrderMean
import CriticalEmbedding.Feedback.PhysicalPrepaidLayer
import CriticalEmbedding.Feedback.PhysicalOwnerLayer
import CriticalEmbedding.Feedback.PhysicalNativeFamily
import CriticalEmbedding.Feedback.PhysicalJointApplication

/-!
# Original-metric failure dichotomy wired to `PhysicalOrderMean.installed_grid_mean_at`

Connect the Round 1–2 original-metric failure dichotomy directly into
`PhysicalOrderMean.installed_grid_mean_at` on the **very same** installation
`(atlas, collar, blocks, Fstar, s, μ)` and **very same** least failed positive
state `(r, p)`, while also providing parameter-stripped room/column assembly
helpers chaining `PhysicalPrepaidLayer.prepaid_realize_columns_with`,
`PhysicalNativeFamily.physical_native_family`, `PhysicalJointApplication.realize_joint_room`,
and `PhysicalOwnerLayer.physical_owner_layer`.

Key construction points (strict legal quantifier order):
1. On `atlas` and `g` (BEFORE `guard`, `blocks`, `request`, `Fstar`), elect:
   - `collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window`,
   - `(L, α, lowCap)` from `exists_prepaid_physicalComparison_low_jets g atlas (1 / 2)`,
   - `ellipticCap` from `exists_standard_physical_ellipticity atlas g`,
   - `limit_mean r` from `installed_grid_mean_at` for every stage `r`.
2. Pass expanded orders `order' r := max (order r) (Q r)` and
   `sourceOrder' r := max (sourceOrder r) (Q r)` to `original_metric_measured_radial_dichotomy`.
   The installed divided-curvature table then supplies `NativeReferenceSecondThird atlas c s (1/2) Fstar`
   AND all stage-1 reference rows `≤ 1/2` through `Q 1` automatically.
3. Gate `request r` against `demandValueEntry atlas r (ε r)`, `limit_mean r`, `ellipticCap`,
   and (at `r = 1`) the pre-installation perturbation cap `moveCap₁` BEFORE `Fstar` and `s`.
4. After `(Fstar, s, c)` are fixed, choose the admissible tail `tail 0 = paid 0`, `tail 1 = paid 1`,
   `tail (k + 2) = min (paid (k + 2)) (arrayCap (k + 2))` using `exists_physicalComparisonFirstArray_cap`.
   Then at the least failed positive state `(r, p)` (`0 < r`), `PhysicalCorrectionOrderAt` holds
   at order `Q r` for EVERY `r ≥ 1`, unlocking `installed_grid_mean_at` directly alongside all
   Round 2 `(a)–(e)` observables.
-/

noncomputable section
set_option autoImplicit false

open Set Function Metric Filter MeasureTheory Manifold Bundle Topology
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Installation Correction.Phase1
  Convergence.Smoothing Reference
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
  RealizedNormalMean

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonBandFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonBandFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonBandMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonBandMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonBandMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonBandMapNorm neonBandMapSeminorm neonBandMapSpace

private abbrev neonBandMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonBandMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonBandMapNorm A B
  infer_instance

attribute [local instance 2300] neonBandMapOpNorm neonBandMapTopology

private abbrev neonBandLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonBandLinearSeminorm

private abbrev neonBandSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonBandSecondSeminorm

private abbrev neonBandShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] neonBandShapeAdd

universe u v w

variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)

/-- Pure order-monotonicity of `ForcingJet`, stripping all manifold/site context. -/
private theorem forcingJet_lower_order {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} {ell : Pos} {U Z : Set X} {f : X → V} {C : ℝ}
    (h : ForcingJet N₂ ell U Z f C) (hle : N₁ ≤ N₂) :
    ForcingJet N₁ ell U Z f C :=
  ⟨h.smooth, h.smooth.of_le (by simp), h.budget.2.1,
    fun k hk z hz ↦ h.budget.2.2 k (hk.trans hle) z hz⟩

/-- Pure divided-curvature zero-zero helper for `MeasuredRadialExecution`. -/
private theorem divided_curvature_zero_zero_band {k : ℕ} {val : ℝ} (hv : val ≤ 1 / 2) :
    val ≤ (0 : ℝ) + 1 + (if k = 0 then (0 : ℝ) else 1) := by
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]
    linarith only [hv]
  · simp only [h0, ↓reduceIte]
    linarith only [hv]

/-- Monotonicity of the block smoothing grade along the geometric schedule `blockExponent`. -/
private theorem outputGrade_blockExponent_mono (r : ℕ) :
    Checks.outputGrade (blockExponent r) ≤ Checks.outputGrade (blockExponent (r + 1)) := by
  dsimp only [Checks.outputGrade]
  refine Nat.add_le_add_right (Nat.ceil_mono ?_) 3
  have hpos : 0 < blockExponent (r + 1) := blockExponent_pos (r + 1)
  have hle : blockExponent (r + 1) ≤ blockExponent r := by
    rw [blockExponent_succ]
    linarith only [blockExponent_pos r]
  exact div_le_div_of_nonneg_left (by norm_num) hpos hle

omit [T2Space M] [CompactSpace M] in
/-- Extract both `NativeReferenceSecondThird` and the weighted stage-1 reference
rows `≤ 1/2` through order `Q₁` from the installed divided-curvature table. -/
private theorem secondThird_and_stage1_rows_of_divided [Fintype idx]
    {atlas : BufferedScalarAtlas idx n M} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {c : idx → X} {s : Pos} {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {Q₁ : ℕ}
    (hdiv : ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ max 1 Q₁,
      ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
        (nativePosition (Fstar ∘ ((atlas.chart i).symm : X → M)) (c i) s) z‖ ≤ 1 / 2) :
    NativeReferenceSecondThird atlas c s (1 / 2) Fstar ∧
    ∀ (b : ℝ), 0 < b → b ≤ 1 → ∀ i, ∀ j, 2 ≤ j → j ≤ Q₁ → ∀ z ∈ atlas.observationSet c s i,
      b ^ (j - 1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c s Fstar i)) z‖ ≤
        1 / 2 := by
  have unscaled (i : idx) (z : X) (hz : z ∈ atlas.observationSet c s i) (k : ℕ)
      (hk : k ≤ max 1 Q₁) :
      ‖iteratedFDeriv ℝ (k + 2)
        (nativePosition (Fstar ∘ ((atlas.chart i).symm : X → M)) (c i) s) z‖ ≤ 1 / 2 := by
    have h := hdiv i z hz k hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), inv_mul_eq_div] at h
    exact ((div_le_iff₀ hμ).mp h).trans (mul_le_of_le_one_right (by norm_num) hμ₁)
  refine ⟨fun i z hz ↦ ⟨unscaled i z hz 0 (Nat.zero_le _), unscaled i z hz 1 (le_max_left _ _)⟩, ?_⟩
  intro b hb hb1 i j hj₁ hj₂ z hz
  have hpow : b ^ (j - 1) ≤ 1 := pow_le_one₀ hb.le hb1
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hjet :
      ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ (nativeReferenceMap atlas c s Fstar i)) z‖ ≤ 1 / 2 := by
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet atlas c s Fstar smooth i z hz (k + 2) (by omega)]
    exact unscaled i z hz k ((by omega : k ≤ Q₁).trans (le_max_right 1 Q₁))
  exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans hjet

omit [T2Space M] [CompactSpace M] in
/-- Assemble `PhysicalCorrectionOrderAt` at a single state `(r, p)` from its
ellipticity, low-jet guard, source observation, and high first-array bound. -/
private theorem physicalCorrectionOrderAt_of_failed_state [Fintype idx]
    {atlas : BufferedScalarAtlas idx n M} (cut : ∀ i z, |atlas.cutoff i z| ≤ 1)
    {blocks : PhysicalTransferBlocks atlas} {g : Draft.Metric n M}
    {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {c : idx → X} {s : Pos} {hs : (s : ℝ) ≤ 1}
    {μ L α lowCap guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    (hguardLow : guard ≤ lowCap)
    {clipped : ℕ → ℝ} {r Qr : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r p)
    (refElliptic : CurrentPhysicalEllipticity g Fstar)
    (currElliptic : CurrentPhysicalEllipticity g (installedPosition Fstar p.position ((s : ℝ) * μ)))
    (lowJets : UniformPhysicalComparisonLowJets g atlas (1 / 2) L α lowCap)
    (secondThird : NativeReferenceSecondThird atlas c s (1 / 2) Fstar)
    (entry : p.amplitude ≤ finiteExitCap atlas blocks clipped guard hg r)
    (low : ‖p.low atlas c s‖ ≤ guard)
    (hgradeMono : (blocks.block r).grade ≤ (blocks.block (r + 1)).grade)
    (hgradeQ : (blocks.block (r + 1)).grade ≤ Qr)
    (obs : CorrectionSourceObservation atlas (blocks.block r) Qr)
    (highFirstArray : ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j, 2 ≤ j → j ≤ Qr →
      (p.width * p.amplitude ^ (blocks.block r).ε) ^ (j - 1) *
        ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks.block r).grade
          (p.width * p.amplitude ^ (blocks.block r).ε) μ Fstar p.position
          (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
            ((s : ℝ) * μ) p.amplitude) i) z‖ ≤ 1) :
    PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar μ L α guard r Qr p := by
  have entryU : p.amplitude ≤ physicalUniformThreshold atlas blocks.block clipped guard hg r :=
    entry.trans (finiteExitCap_le_uniform atlas blocks clipped guard hg r)
  have exitPaid := entryU.trans (physicalUniformThreshold_native atlas blocks.block clipped guard hg c s hs r).2
  have hLow := lowJets.at_state Fstar smooth refElliptic.relative c s hs secondThird
    blocks.block clipped guard hg hguardLow r p μ hμ hμ₁ entryU low
  refine ⟨⟨currElliptic, hLow, ?_⟩, ?_⟩
  · intro i z hz
    refine ⟨?_, fun j hj hJ ↦ highFirstArray i z hz j hj (hJ.trans hgradeQ)⟩
    exact nativeComparisonDemand_high_jets atlas cut c s hs (blocks.block r)
      (blocks.block (r + 1)).grade hgradeMono g Fstar p.position smooth p.smooth μ
      p.amplitude p.width guard p.positive p.width_pos p.width_le_one hg.le exitPaid
      std.1 low i z hz ((obs c s hs i z hz).lower_grade hgradeQ)
  · intro i z hz
    refine ⟨highFirstArray i z hz, ?_⟩
    exact nativeComparisonDemand_high_jets atlas cut c s hs (blocks.block r) Qr
      (hgradeMono.trans hgradeQ) g Fstar p.position smooth p.smooth μ
      p.amplitude p.width guard p.positive p.width_pos p.width_le_one hg.le exitPaid
      std.1 low i z hz (obs c s hs i z hz)

omit [T2Space M] [CompactSpace M] in
/-- Build the post-installation admissible tail retaining slots `0` and `1`
literally while capping every stage `r ≥ 2` at its `exists_physicalComparisonFirstArray_cap`. -/
private theorem post_installation_tail_for_correction_orders [Fintype idx]
    (atlas : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks atlas)
    (g : Draft.Metric n M)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard)
    (c : idx → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (Q : ℕ → ℕ) :
    let paid := nativeFirstGridBudget atlas blocks request common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    ∃ tail : ℕ → ℝ,
      (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ tail 0 = paid 0 ∧ tail 1 = paid 1 ∧
      h ≤ tail 0 ∧ h ≤ tail 1 ∧
      ∀ (r : ℕ), 2 ≤ r →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (p : PhysicalIterationState (n := n) (M := M)),
        p.amplitude ≤ tail r → ‖p.low atlas c s‖ ≤ guard →
        ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j, 2 ≤ j → j ≤ Q r →
          (p.width * p.amplitude ^ (blocks.block r).ε) ^ (j - 1) *
            ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks.block r).grade
              (p.width * p.amplitude ^ (blocks.block r).ε) μ Fstar p.position
              (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
                ((s : ℝ) * μ) p.amplitude) i) z‖ ≤ 1 := by
  intro paid h
  choose arrayCap hCapPos _ hCapRows using fun r : ℕ ↦
    exists_physicalComparisonFirstArray_cap atlas c s hs Fstar smooth
      (blocks.block r).grade (Q r) (blocks.block r).ε_pos hg.le
  have hbounds := nativeFirstGridBudget_bounds atlas blocks request common req pos guard hg
  have hspec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
  let tail : ℕ → ℝ := fun r ↦
    match r with
    | 0 => paid 0
    | 1 => paid 1
    | r' + 2 => min (paid (r' + 2)) (arrayCap (r' + 2))
  refine ⟨tail, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro r
    match r with
    | 0 => exact ⟨(hbounds 0).1, le_rfl⟩
    | 1 => exact ⟨(hbounds 1).1, le_rfl⟩
    | r' + 2 => exact ⟨lt_min (hbounds (r' + 2)).1 (hCapPos (r' + 2)), min_le_left _ _⟩
  · exact hspec.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 0).trans (min_le_left _ _))
  · exact hspec.2.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 1).trans (min_le_left _ _))
  · intro r hr μ hμ hμ₁ p hp low i z hz j hj₁ hj₂
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    have hpCap : p.amplitude ≤ arrayCap (r' + 2) := hp.trans (min_le_right _ _)
    exact hCapRows (r' + 2) p.amplitude p.width p.positive hpCap p.width_pos p.width_le_one
      μ hμ.le hμ₁ p.position p.smooth low _ j hj₁ hj₂ i z hz

omit [CompactSpace M] in
/-- Atomic single-state failure observables at `(r, p)` under `maxPurchaseExponent`,
matching Round 2 `(b)–(d)` cleanly inside Round 3 proofs. -/
private theorem failed_state_round2_observables [Fintype idx] [DecidableEq idx]
    {atlas : BufferedScalarAtlas idx n M} (cut : ∀ i z, |atlas.cutoff i z| ≤ 1)
    {blocks : PhysicalTransferBlocks atlas}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    {g : Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {c : idx → X} {s : Pos} {hs : (s : ℝ) ≤ 1}
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard) {budget : ℕ → ℝ}
    {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r p)
    (entry : p.amplitude ≤ finiteExitCap atlas blocks budget guard hg r)
    (windows : FeedbackMaterialWindows atlas Key)
    (εr : Pos) (small : p.amplitude ≤ (demandValueEntry atlas r εr : ℝ))
    (slot : (εr : ℝ) ≤ (fee r 1 : ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      r (maxPurchaseExponent r) p) :
    (∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
      ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r β' p) ∧
    (∀ Q : QuarticPacketFamily n M,
      let ta := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
      let d := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
        ((s : ℝ) * μ) p.amplitude
      let pair := smoothedCorrectionPair (blocks.block r).grade
        (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
      ∃ i z, z ∈ atlas.observationSet c s i ∧
        ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
          ¬ Nonempty (QuarticPacketPrices Q pair.2
            (installedPosition Fstar pair.1 ((s : ℝ) * μ)) (ta.chart i) z (blocks.block r)
            (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) ((s : ℝ) * μ) p.amplitude
            (p.amplitude ^ (blockExponent r + 2 * β')))) ∧
    (∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
      let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
        smooth μ hμ hμ₁ r β' hβ' hf' p windows.phase windows.wavelength
      let B := (demandValueAllowance atlas r εr : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
      ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
        B < ‖chartTensorField (site.chart i) site.demand.val z‖ ∧
        GridSecondForcingAt atlas c s site.demand i z B) ∧
    (let P := physicalTaylorMetricBounds atlas g
     let A := (originalDemandValueAllowance atlas r εr : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
     let Fn := installedPosition Fstar p.position ((s : ℝ) * μ)
     ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧ v ≠ 0 ∧
       A * ‖v‖ ^ 2 < |chartHistoryTensor g ((s : ℝ) * μ) Fn (atlas.nativeCharts c s i) z v v| ∧
       let y := c i + (s : ℝ) • z
       let x := (atlas.chart i).symm y
       let u := inverseChartTangent (atlas.chart i) y v
       let error := |originalResidual g Fn x u u| / g.inner x u u
       y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
         u ≠ 0 ∧ 0 < g.inner x u u ∧
         μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧ error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude) := by
  have allExp : ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
      ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r β' p :=
    fun β' hf' ↦ packet_failure_at_all_purchase_exponents missing β' hf'
  refine ⟨allExp, fun Q ↦ packet_observation_blocked_at_all_widths missing Q, ?_, ?_⟩
  · intro β' hβ' hf' site B
    obtain ⟨i, z, inside, heavy⟩ :=
      PhysicalIterationStandard.taylor_value_of_packet_failure
        (ag := atlas) (blocks := blocks) (budget := budget) (hg := hg)
        K fee prices smooth hμ hμ₁ std entry β' hβ' hf' windows εr small slot (allExp β' hf')
    have nonnegB : 0 ≤ B :=
      mul_nonneg (demandValueAllowance atlas r εr).property.le (Real.rpow_nonneg p.positive.le _)
    exact ⟨i, z, inside, heavy,
      grid_second_forcing_of_taylor_value atlas c s hs site.demand i z inside nonnegB heavy⟩
  · exact PhysicalIterationStandard.physical_metric_value_of_packet_failure
      (ag := atlas) (blocks := blocks) (budget := budget) (hg := hg)
      cut K fee prices smooth hμ hμ₁ std entry (maxPurchaseExponent r)
      (maxPurchaseExponent_nonneg r) (maxPurchaseExponent_fine r) windows εr small slot missing

/-- Main Round 3 bridge: starting from ONLY `hn : 8 ≤ n`, `g : Draft.Metric n M`
on a compact smooth Hausdorff boundaryless `n`-manifold `M`, and finite-dimensional
stress/basis coordinates `(stress, dual, basis)`, elect `(atlas, collar, L, α, reserve)`
in strict legal quantifier order, gate `request` against `demandValueEntry` and
`installed_grid_mean_at`'s pre-installation `limit` BEFORE `Fstar` and `s`, and
deliver either `∃ F, PrescribedMetricWitness g F` OR a single least failed positive
state `(r, p)` carrying simultaneously:
- `collar` + all Round 2 `(a)–(e)` observables (all-exponent & all-width blocking,
  `GridSecondForcingAt`, `physical_metric_value_of_packet_failure`, constant-`3`
  `ForcingJet (order r)`),
- `PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar μ L α guard r Q_r p`,
- `p.amplitude ≤ pricedGridAmplitudeCap ... (compactPhysicalBook cost) (fraction r)`, and
- the full `PhysicalOrderMean.installed_grid_mean_at` single-band ->
  `Nonempty (MaterialGridMeanData ... (compactPhysicalBook cost) U V Z 0)` consumer! -/
theorem original_metric_band_mean_dichotomy
    [BoundarylessManifold IM M]
    (hn : 8 ≤ n) (g : Draft.Metric n M)
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (_collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window)
      (L α reserve : ℝ), 0 < L ∧ 0 < α ∧ 0 < reserve ∧
    ∀ [DecidableEq I] (win : MixedPriceGeometry atlas)
      (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder m : ℕ → ℕ) (need : ℕ → ℕ → ℕ)
      (rates : ℕ → Fin 3 → MixedInverseRates) (raw : ℕ → NativeGridSeedCosts)
      (fraction : ℕ → Pos)
      (quote : ∀ r, Fin (refinement_depth r).choose → ℝ)
      (radius C : ℕ → ℝ), (∀ r, 0 ≤ C r) →
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos), (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) →
    let depth := fun r ↦ (refinement_depth r).choose
    let N := fun r ↦ quarticFeedbackBase (m r) (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let cost := fun r ↦ historyFirstBook (N r) (raw r)
    let grade := fun r ↦ historyGrade (depth r) (N r) (need r)
    let ord := fun r ↦ max (order r) (grade r 0)
    let Q := fun r ↦ max (ord r) (Checks.outputGrade (blockExponent (r + 1)))
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧
      (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) ∧
      (∀ r, request' r ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        r (m r) (rates r) (compactPhysicalBook (cost r)) (fraction r)) ∧
      (∀ r, common' r ≤ common r) ∧
    ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (s : Pos),
      (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
      ((∃ F : M → Y, PrescribedMetricWitness g F) ∨
       let β := maxPurchaseExponent
       let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
       let h := installedQuarticAmplitude atlas blocks paid guard hg
       let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
       let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
       let σ := (s : ℝ) * μ
       ∀ (c : I → X) (phase : I → Key → X → ℝ) (tune : I → Key → ℝ),
         ∃ hs : (s : ℝ) ≤ 1,
         let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
         let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar σ K fee β
         ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M)
           (adjusted : ℕ → ℝ),
           (∀ r, 0 < adjusted r ∧ adjusted r ≤ paid r) ∧
           (∀ r, r ≤ 1 → adjusted r = paid r) ∧
           PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
           PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
             (QuarticPacketFamily.ofWeights W) ∧
           start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
           let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
           let cap := finiteExitCap atlas blocks clipped guard hg
           let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
           let trace := prescribedFirstEdge packet start first
           let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
             sys.Reached trace start r p ∧ sys.standard r p ∧
             p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
           sys.raw 0 start first ∧
           passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
           sys.Reached weights start 1 first ∧
           ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
             (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
               (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
             p.amplitude ≤ request r ∧ p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) ∧
             p.amplitude ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
               r (m r) (rates r) (compactPhysicalBook (cost r)) (fraction r) ∧
             p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
             ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
             (∀ i, 0 < i → i < r → ∀ x, eligible i x →
               PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
             (∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
               ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r β' p) ∧
             (∀ Qp : QuarticPacketFamily n M,
               let ta := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
               let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
               let pair := smoothedCorrectionPair (blocks.block r).grade
                 (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
               ∃ i z, z ∈ atlas.observationSet c s i ∧
                 ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
                   ¬ Nonempty (QuarticPacketPrices Qp pair.2
                     (installedPosition Fstar pair.1 σ) (ta.chart i) z (blocks.block r)
                     (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) σ p.amplitude
                     (p.amplitude ^ (blockExponent r + 2 * β')))) ∧
             (∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
               let site' := physicalMixedSite atlas win c s hs (blocks.block r) g Fstar
                 smooth μ hμ hμ₁ r β' hβ' hf' p phase tune
               let B := (demandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
               ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                 B < ‖chartTensorField (site'.chart i) site'.demand.val z‖ ∧
                 GridSecondForcingAt atlas c s site'.demand i z B) ∧
             (let P := physicalTaylorMetricBounds atlas g
              let A := (originalDemandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
              let Fn := installedPosition Fstar p.position σ
              ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                v ≠ 0 ∧
                A * ‖v‖ ^ 2 < |chartHistoryTensor g σ Fn (atlas.nativeCharts c s i) z v v| ∧
                let y := c i + (s : ℝ) • z
                let x := (atlas.chart i).symm y
                let u := inverseChartTangent (atlas.chart i) y v
                let error := |originalResidual g Fn x u u| / g.inner x u u
                y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
                  u ≠ 0 ∧ 0 < g.inner x u u ∧
                  μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧
                  error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude) ∧
             PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar μ L α guard r (Q r) p ∧
             let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win
               r (m r) (rates r) (cost r)
             let site := physicalMixedSite atlas win c s hs (blocks.block r) g Fstar
               smooth μ hμ hμ₁ r par.β par.beta_pos.le par.fine_width p phase tune
             let d_buf := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
             let b_buf := p.width * p.amplitude ^ (blocks.block r).ε
             (Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d_buf ∧ d_buf ≤ b_buf ∧ b_buf ≤ 1 ∧
              ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b_buf →
                let current := (site.scale : ℝ)⁻¹ •
                  (site.reference ∘ ((site.chart i).symm : X → M))
                let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
                ∀ j, j + 1 ≤ order r →
                  ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                  ∀ (center : X) (body : Set X) (radiusB : ℝ), (ell : ℝ) ≤ radiusB →
                    (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                    (∀ y ∈ body, ‖y - center‖ ≤ radiusB) →
                    ForcingJet (j + 1) ell (site.chart i).target body
                      (Hessian - fun _ ↦ Hessian center) (3 * radiusB)) ∧
             let initial := max 0 (exitGainPrice (n := n) (blocks.block r) (Q r) guard)
             let stepR := p.amplitude ^ (blockExponent r / 4096)
             let scales := fun i : Fin (depth r) ↦ stepR ^ i.val
             let v : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
               Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
             let d_grid := fun i : Fin (depth r + 1) ↦ (⟨bandWidth par (depth r) p.amplitude i.val,
               Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩ : Pos)
             ∀ (keep : Fin (depth r) → Tensor → PhysicalBand n M → Prop),
               (∀ i : Fin (depth r), N r + 3 ≤ grade r i.castSucc →
                 need r (grade r i.succ) ≤ grade r i.castSucc →
                 8 * (grade r i.succ + 1) + 1 + 1 ≤ ord r → grade r i.castSucc ≤ ord r →
                 ∀ T : Tensor, Priced site T (grade r i.castSucc) (d_grid i.castSucc)
                   (if i.val = 0 then initial else 1) →
                 ∃ P : PhysicalBand n M, keep i T P ∧
                   Nonempty (LocalNormals S site P (N r + 2) v ((((cost r).mean 0).coefficient : ℝ) / 2)) ∧
                   SolvedGrid.{0, _, _, 0} S par (grade r i.succ) (ord r) (radius r) (C r)
                     L α (quote r i) site T (d_grid i.succ) P) →
               ∃ T : Fin (depth r + 1) → Tensor, ∃ family : Fin (depth r) → PhysicalBand n M,
                 T 0 = site.demand ∧
                 (∀ i : Fin (depth r), keep i (T i.castSucc) (family i)) ∧
                 (∀ i : Fin (depth r), T i.succ = renormalize ((family i).defect site (T i.castSucc)) stepR) ∧
                 let U := PhysicalBand.total family scales
                 ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : MixedPhysicalWeight Key n M),
                   Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
                     r (m r) (rates r) (compactPhysicalBook (cost r)) U V Z (0 : Fin 2).castSucc)) := by
  classical
  obtain ⟨I, atlas, cut, _, _, _, _, _, reserve₀, _, _, _, _, hres₀, _, _, atGuard₀⟩ :=
    original_metric_measured_radial_dichotomy hn g
  obtain ⟨collar⟩ := exists_materialPhaseCollar atlas
    (spatialObservedPriceGeometry atlas).window
    (spatialObservedPriceGeometry atlas).closed
    (spatialObservedPriceGeometry atlas).inside
  obtain ⟨L, α, lowCap, hL, hα, hlowCap, _, lowJets⟩ :=
    exists_prepaid_physicalComparison_low_jets g atlas (1 / 2)
  obtain ⟨_, ellipticCap, _, hElliptic, _, elliptic⟩ :=
    exists_standard_physical_ellipticity atlas g
  let reserve := min reserve₀ lowCap
  have hres : 0 < reserve := lt_min hres₀ hlowCap
  refine ⟨I, atlas, cut, collar, L, α, reserve, hL, hα, hres, ?_⟩
  intro _ win guard hg hguard order sourceOrder m need rates raw fraction quote radius C cn
    K fee ε hslot depth N cost grade ord Q
  have hguardRes : guard ≤ reserve₀ := hguard.trans (min_le_left _ _)
  have hguardLow : guard ≤ lowCap := hguard.trans (min_le_right _ _)
  obtain ⟨_, _, atOrder⟩ := atGuard₀ guard hg hguardRes
  let order' : ℕ → ℕ := fun r ↦ max (order r) (Q r)
  let sourceOrder' : ℕ → ℕ := fun r ↦ max (sourceOrder r) (Q r)
  obtain ⟨_, _, atPrices⟩ := atOrder order' sourceOrder'
  have hfee0 : 0 < (fee 0 1 : ℝ) := (ε 0).property.trans_le (hslot 0)
  obtain ⟨blocks, prices, sourceObs', atSchedules⟩ := atPrices K fee hfee0
  have sourceObs : ∀ r, CorrectionSourceObservation atlas (blocks.block r)
      (max (sourceOrder r) (blocks.block (r + 1)).grade) := by
    intro r c s hs i z hz
    exact (sourceObs' r c s hs i z hz).lower_grade
      (max_le_max (le_max_left _ _) le_rfl)
  have sourceObsQ : ∀ r, CorrectionSourceObservation atlas (blocks.block r) (Q r) := by
    intro r c s hs i z hz
    exact (sourceObs' r c s hs i z hz).lower_grade
      ((le_max_right (sourceOrder r) (Q r)).trans (le_max_left _ _))
  have hgradeMono (r : ℕ) : (blocks.block r).grade ≤ (blocks.block (r + 1)).grade := by
    rw [(prices r).1, (prices (r + 1)).1]
    exact outputGrade_blockExponent_mono r
  have hgradeQ (r : ℕ) : (blocks.block (r + 1)).grade ≤ Q r := by
    rw [(prices (r + 1)).1]
    exact le_max_right _ _
  choose limitMean _ hLimitCompact hMeanRun using fun r : ℕ ↦
    installed_grid_mean_at (stage := r) (m := m r) (q := q)
      stress dual basis atlas win (rates r) (raw r) (fraction r) (need r) (quote r)
      (radius r) (C r) (cn r)
  obtain ⟨_, moveCap₁, _, hMove₁, _, perturb₁⟩ :=
    exists_physicalComparisonFirstArray_perturbation_cap atlas (blocks.block 1).grade (Q 1)
      (blocks.block 1).ε_pos hg.le
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro request common req pos
  let stageGate : ℕ → ℝ := fun r ↦
    min (min (demandValueEntry atlas r (ε r) : ℝ) (limitMean r : ℝ))
      (if r = 1 then min ellipticCap moveCap₁ else ellipticCap)
  have hStageGatePos (r : ℕ) : 0 < stageGate r := by
    dsimp only [stageGate]
    refine lt_min (lt_min (demandValueEntry atlas r (ε r)).property (limitMean r).property) ?_
    by_cases hr : r = 1
    · simp only [hr, ↓reduceIte]
      exact lt_min hElliptic hMove₁
    · simp only [hr, ↓reduceIte]
      exact hElliptic
  let gated : ℕ → ℝ := fun r ↦ min (request r) (stageGate r)
  have hgatedPos (r : ℕ) : 0 < gated r := lt_min (req r) (hStageGatePos r)
  obtain ⟨request', common', req', pos', hreq'_le, hcomm'_le, _, _, _, _, atSlope⟩ :=
    atSchedules gated common hgatedPos pos
  have hreq'_req (r : ℕ) : request' r ≤ request r := (hreq'_le r).trans (min_le_left _ _)
  have hreq'_gate (r : ℕ) : request' r ≤ stageGate r := (hreq'_le r).trans (min_le_right _ _)
  have hreq'_entry (r : ℕ) : request' r ≤ (demandValueEntry atlas r (ε r) : ℝ) :=
    (hreq'_gate r).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hreq'_limit (r : ℕ) : request' r ≤ (limitMean r : ℝ) :=
    (hreq'_gate r).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hreq'_ell (r : ℕ) : request' r ≤ ellipticCap := by
    have h := (hreq'_gate r).trans (min_le_right _ _)
    rcases eq_or_ne r 1 with rfl | hr
    · simp only [↓reduceIte] at h
      exact h.trans (min_le_left _ _)
    · simp only [hr, ↓reduceIte] at h
      exact h
  have hreq'_move1 : request' 1 ≤ moveCap₁ := by
    have h := (hreq'_gate 1).trans (min_le_right _ _)
    simp only [↓reduceIte] at h
    exact h.trans (min_le_right _ _)
  refine ⟨request', common', req', pos', hreq'_req, hreq'_entry,
    fun r ↦ (hreq'_limit r).trans (hLimitCompact r), hcomm'_le, ?_⟩
  intro μ hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, _, _, _, _, hdiv, atBeta⟩ :=
    atSlope μ hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  by_cases hWitness : ∃ F : M → Y, PrescribedMetricWitness g F
  · exact Or.inl hWitness
  · right
    have hrad := (atBeta maxPurchaseExponent maxPurchaseExponent_nonneg maxPurchaseExponent_fine).2
    intro β paid h spec start σ c phase tune
    let windows : FeedbackMaterialWindows atlas Key := ⟨win, phase, tune⟩
    obtain ⟨hs, atWin⟩ := hrad c
    refine ⟨hs, ?_⟩
    intro packet weights
    obtain ⟨first, W, hW, hP, hMove, _, atTail⟩ := atWin windows
    obtain ⟨tail, htail, ht0eq, ht1eq, ht0, ht1, hTailRows⟩ :=
      post_installation_tail_for_correction_orders atlas blocks g request' common' req' pos'
        guard hg c s hs Fstar smooth Q
    obtain ⟨adjusted, hadj, hret, hraw, hpass, hreachW, hfail⟩ := atTail tail htail ht0 ht1
    refine ⟨first, W, adjusted,
      fun r ↦ ⟨(hadj r).1, (hadj r).2.trans (htail r).2⟩,
      fun r hr ↦ by
        rw [hret r hr]
        have htr : r = 0 ∨ r = 1 := by omega
        rcases htr with rfl | rfl
        · exact ht0eq
        · exact ht1eq,
      hW, hP, hMove, ?_⟩
    intro clipped cap sys trace eligible
    obtain ⟨r, p, hrpos, helig, hreachP, hreachAdj, hampReq', hampComm', hampH, hnoSolve, hmin,
      _, hsharper⟩ := hfail hWitness
    have hampReq : p.amplitude ≤ request r := hampReq'.trans (hreq'_req r)
    have hampEntry : p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) :=
      hampReq'.trans (hreq'_entry r)
    have hampLimit : p.amplitude ≤ (limitMean r : ℝ) := hampReq'.trans (hreq'_limit r)
    have hampCompact : p.amplitude ≤ pricedGridAmplitudeCap (κ := Key) (q := q)
        stress dual basis atlas win r (m r) (rates r) (compactPhysicalBook (cost r)) (fraction r) :=
      hampLimit.trans (hLimitCompact r)
    have hampComm : p.amplitude ≤ common r := hampComm'.trans (hcomm'_le r)
    have hampEll : p.amplitude ≤ ellipticCap := hampReq'.trans (hreq'_ell r)
    have h0Ell : h ≤ ellipticCap := by
      have hh0 : h ≤ request' 0 :=
        spec.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 0).trans
          ((min_le_left _ _).trans
            (nativeFirstGridBudget_bounds atlas blocks request' common' req' pos' guard hg 0).2.1))
      exact hh0.trans (hreq'_ell 0)
    have hRefElliptic : CurrentPhysicalEllipticity g Fstar := by
      have h0 := (elliptic c s hs (blocks.block 0) Fstar 0 μ h start.width hμ spec.1 hraw.input.1).2
        hμ₁ h0Ell
      simpa only [installedPosition, smul_zero, add_zero] using h0
    have hCurrElliptic : CurrentPhysicalEllipticity g (installedPosition Fstar p.position σ) :=
      (elliptic c s hs (blocks.block r) Fstar p.position μ p.amplitude p.width hμ p.positive
        helig.2.1.1).2 hμ₁ hampEll
    have hdivQ1 : ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ max 1 (Q 1),
        ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
          (nativePosition (Fstar ∘ ((atlas.chart i).symm : X → M)) (c i) s) z‖ ≤ 1 / 2 :=
      fun i z hz k hk ↦ hdiv c i z hz k
        (hk.trans (max_le_max le_rfl (le_max_right (order 1) (Q 1))))
    obtain ⟨hSecondThird, hStage1Rows⟩ := secondThird_and_stage1_rows_of_divided smooth hμ hμ₁ hdivQ1
    have hHighFirstArray : ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j, 2 ≤ j → j ≤ Q r →
        (p.width * p.amplitude ^ (blocks.block r).ε) ^ (j - 1) *
          ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks.block r).grade
            (p.width * p.amplitude ^ (blocks.block r).ε) μ Fstar p.position
            (originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude) i) z‖ ≤ 1 := by
      rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
      · have hp1 : p.amplitude ≤ moveCap₁ := hampReq'.trans hreq'_move1
        obtain ⟨hbPos, hb1, _, hPert⟩ := perturb₁ p.amplitude p.width p.positive hp1 p.width_pos p.width_le_one
        intro i z hz j hj₁ hj₂
        exact (hPert c s hs μ hμ.le hμ₁ p.position p.smooth helig.2.2.2.2.le).2 Fstar smooth _ i j
          hj₁ hj₂ z hz (hStage1Rows _ hbPos hb1 i j hj₁ hj₂ z hz)
      · have hClippedTail : p.amplitude ≤ tail r := by
          have h1 : p.amplitude ≤ clipped r :=
            helig.2.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks clipped guard hg r).trans (min_le_left _ _))
          exact h1.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (hadj r).2)
        exact hTailRows r hr2 μ hμ hμ₁ p hClippedTail helig.2.2.2.2.le
    have hCorrOrder : PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar μ L α guard r (Q r) p :=
      physicalCorrectionOrderAt_of_failed_state cut smooth hμ hμ₁ hg hguardLow
        helig.2.1 hRefElliptic hCurrElliptic lowJets hSecondThird helig.2.2.2.1
        helig.2.2.2.2.le (hgradeMono r) (hgradeQ r) (sourceObsQ r) hHighFirstArray
    obtain ⟨hAllExp, hAllWidths, hGridForcing, hMetricVal⟩ :=
      failed_state_round2_observables cut K fee prices smooth hμ hμ₁ hg helig.2.1
        helig.2.2.2.1 windows (ε r) hampEntry (hslot r) hnoSolve
    have hcurv : ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ max 1 (order' 1),
        ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
          (nativePosition (Fstar ∘ ((atlas.chart i).symm : X → M)) (c i) s) z‖ ≤
          (0 : ℝ) + 1 + (if k = 0 then (0 : ℝ) else 1) :=
      fun i z hz k hk ↦ divided_curvature_zero_zero_band (hdiv c i z hz k hk)
    obtain ⟨hd1, hd2, hb1, hjets⟩ := hsharper 0 0 le_rfl hcurv
    have hc1 : (0 : ℝ) + 2 + 1 + max 0 (0 : ℝ) = 3 := by norm_num
    have hc2 : (0 : ℝ) + 2 + 1 = 3 := by norm_num
    refine ⟨hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampEntry, hampCompact, hampComm, hampH, hnoSolve, hmin,
      hAllExp, hAllWidths, fun β' hβ' hf' ↦ ?_, hMetricVal, hCorrOrder, ?_⟩
    · obtain ⟨i, z, hin, hheavy, hgsf⟩ := hGridForcing β' hβ' hf'
      exact ⟨i, z, hin, hheavy, hgsf⟩
    · intro par site d_buf b_buf
      refine ⟨⟨hd1, hd2, hb1, ?_⟩, ?_⟩
      · intro i ell hell current Hessian
        obtain ⟨hH, hDeriv⟩ := hjets i ell hell
        rw [hc1] at hH
        refine ⟨forcingJet_lower_order hH (le_max_left (order r) (Q r)), ?_⟩
        intro j hj
        obtain ⟨hdH, hDiff⟩ := hDeriv j (hj.trans (le_max_left (order r) (Q r)))
        rw [hc2] at hdH
        refine ⟨hdH, ?_⟩
        intro center body radiusB hrad' hseg hball
        have hD := hDiff center body radiusB hrad' hseg hball
        rwa [hc2] at hD
      · exact hMeanRun r c s hs blocks.block g Fstar smooth μ L α guard hμ hμ₁ hα p phase tune
          (Q r) hCorrOrder (ord r) (le_max_left _ _) helig.2.1 (prices r).2.1 hampLimit
          (le_max_right _ _)

/-- Clean single-stage room/column consumer chaining `PhysicalPrepaidLayer.prepaid_realize_columns_with`
directly into `PhysicalOrderMean.installed_grid_mean_at`: discharges BOTH `LocalNormals`
and `SolvedGrid` automatically from per-band finite `PhysicalSampleRoom`/`NormalPlan`
data and per-point `SolvedColumn` witnesses! -/
theorem single_band_of_prepaid_rooms_and_columns
    [Fintype idx] [DecidableEq idx] [BoundarylessManifold IM M]
    {stage m q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (need : ℕ → ℕ)
    (sizes sheetLimit angleLimit : Fin (refinement_depth stage).choose → ℕ)
    (bill reach weightLimit error normal ratio : Fin (refinement_depth stage).choose → ℝ)
    (ratioPositive : ∀ i, 0 < ratio i)
    (old : Fin (refinement_depth stage).choose → Pos)
    (radius C : ℝ) (cn : 0 ≤ C) :
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m rates cost
    let grade := historyGrade depth N need
    ∃ limit : Pos,
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        stage m rates cost fraction ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        stage m rates (compactPhysicalBook cost) fraction ∧
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1), 0 < α →
      ∀ (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit
        stage par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let initial := max 0 (exitGainPrice (n := n) (blocks stage) Q ρ)
      let stepR := h ^ (blockExponent stage / 4096)
      let scales := fun i : Fin depth ↦ stepR ^ i.val
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d := fun i : Fin (depth + 1) ↦ (⟨bandWidth par depth h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let u_room := 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
      grade 0 ≤ order →
      (∀ t : Fin depth, N + 3 ≤ grade t.castSucc → need (grade t.succ) ≤ grade t.castSucc →
        8 * (grade t.succ + 1) + 1 + 1 ≤ order → grade t.castSucc ≤ order →
        let step : Pos := ⟨(d t.succ : ℝ) * h ^ par.β,
          mul_pos (d t.succ).property (Real.rpow_pos_of_pos site.positive _)⟩
        h ≤ 1 → h ≤ (old t : ℝ) →
        (d t.succ : ℝ) / (d t.castSucc : ℝ) ≤ ratio t →
        ((d t.succ : ℝ) ≤ (d t.castSucc : ℝ) ∧ (d t.castSucc : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ 1 ∧
          (v : ℝ) ≤ u_room ∧ (d t.succ : ℝ) * (2 / h ^ par.β) ≤ u_room ∧
          (d t.succ : ℝ) / h ^ par.β ≤ u_room ∧ (step : ℝ) ≤ (d t.succ : ℝ)) →
        ∀ T : Tensor, Priced site T (grade t.castSucc) (d t.castSucc)
          (if t.val = 0 then initial else 1) →
        ∃ (cnt : ℕ) (rooms : Fin cnt → PhysicalSampleRoom.{_, 0} n M)
          (P : Fin cnt → NormalPlan.{_, _, 0} S site T (N + 2) v (d t.succ)),
          (∀ i, Injective (rooms i).code ∧ ∀ pt : (rooms i).Point,
            ((rooms i).code pt).1 < sheetLimit t ∧ ((rooms i).code pt).2.1 < angleLimit t) ∧
          (∀ i, ∀ pt : (rooms i).Point,
            let z := physicalLatticeSite (step : ℝ) ((rooms i).code pt).2.2
            (rooms i).mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / (d t.succ : ℝ)) ^ n * weightLimit t) ∧
            IsClosed ((rooms i).body pt) ∧ (rooms i).body pt ⊆ (P i).region ∧
            tsupport ((rooms i).positions.realPosition pt) ⊆ (rooms i).body pt ∧
            tsupport ((rooms i).positions.imagPosition pt) ⊆ (rooms i).body pt ∧
            ∀ x ∈ (rooms i).body pt,
              ‖site.chart (P i).owner x - z‖ ≤ (d t.succ : ℝ) * (reach t / h ^ par.β)) ∧
          0 ≤ reach t ∧ 0 ≤ weightLimit t ∧
          (∀ x, (∑ i, (P i).mask x) = 1) ∧
          (∀ x : M, (Finset.univ.filter fun i ↦ x ∈ (P i).region).card ≤ sizes t) ∧
          (∀ (i : Fin cnt) (pt : (rooms i).Point), ∃ u v' : M → Y,
            ContMDiff IM IY ∞ u ∧ ContMDiff IM IY ∞ v' ∧
            tsupport u ⊆ (rooms i).body pt ∧ tsupport v' ⊆ (rooms i).body pt ∧
            ∀ (W A : QuarticWeight n M) (j : Fin W.count) (l : Fin A.count),
              W.realField j = (rooms i).positions.realPosition pt →
              W.imagField j = (rooms i).positions.imagPosition pt →
              A.realField l = u → A.imagField l = v' →
              SolvedColumn.{_, _, _, 0} (W := W) (T := A) S par (grade t.succ) order
                radius C L α (bill t) site (d t.succ) (P i).owner j l ((rooms i).body pt)) ∧
          (∀ i, (earlyNormalChartPrice atlas win (N + 2) : ℝ) * (P i).price ≤
            |normal t| * h ^ (-par.η)) ∧
          (∀ i, ForcingJet (grade t.succ) (d t.succ) (P i).chart.domain (P i).chart.support
            ((P i).nominal - (rooms i).reading (site.chart (P i).owner))
            (error t * h ^ (3 * blockExponent stage / 8192)))) →
      ∃ T : Fin (depth + 1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
        T 0 = site.demand ∧
        (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) stepR) ∧
        let U := PhysicalBand.total family scales
        ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : MixedPhysicalWeight Key n M),
          Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
            stage m rates (compactPhysicalBook cost) U V Z (0 : Fin 2).castSucc) := by
  intro depth N cost par grade
  let quote := fun i : Fin depth ↦
    earlyLayerQuote atlas win (grade i.succ) (bill i) (sizes i) (sheetLimit i)
      (angleLimit i) (reach i) (weightLimit i) (error i)
  have hDepthPos : 0 < depth := (refinement_depth stage).choose_spec.1
  have hAngle : par.η < blockExponent stage / 400000 :=
    (history_priced_reserve (κ := Key) (q := q) stress dual basis atlas win stage m rates cost).1
  have hFeePos : ∀ _ : Fin depth, 0 < ((cost.mean 0).coefficient : ℝ) / 2 := fun _ ↦ by
    have h1 := (history_first_book N raw).2.2.2.1
    linarith only [h1]
  obtain ⟨limitMean, hCap1, hCap2, hRunMean⟩ :=
    installed_grid_mean_at (stage := stage) (m := m) (q := q)
      stress dual basis atlas win rates raw fraction need quote radius C cn
  obtain ⟨limitLayer, hEntryLayer⟩ :=
    prepaid_realize_columns_with.{0, 0, 0} atlas win par N hDepthPos hAngle
      (fun i : Fin depth ↦ grade i.succ) sizes sheetLimit angleLimit
      bill reach weightLimit error normal (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2)
      ratio hFeePos ratioPositive old
  refine ⟨⟨min (limitMean : ℝ) (limitLayer : ℝ), lt_min limitMean.property limitLayer.property⟩,
    (min_le_left _ _).trans hCap1, (min_le_left _ _).trans hCap2, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune Q source order le
    std exp small site h initial stepR scales v d u_room start hRooms
  have hleMean : p.amplitude ≤ (limitMean : ℝ) := small.trans (min_le_left _ _)
  have hleLayer : p.amplitude ≤ (limitLayer : ℝ) := small.trans (min_le_right _ _)
  have hAtSite := hEntryLayer site rfl rfl rfl hleLayer
  obtain ⟨T, family, hT0, _, hTstep, hMean⟩ :=
    hRunMean centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune
      Q source order le std exp hleMean start (fun _ _ _ ↦ True) (fun t hN hneed hord hcarry T hT ↦ by
        have ht := hAtSite.2.2 t
        obtain ⟨cnt, rooms, P, hNames, hRows, hReach, hAtom, hPart, hOverlap, hCols, hPaid, hApprox⟩ :=
          hRooms t hN hneed hord hcarry hAtSite.1 ht.1 ht.2.1 ht.2.2.2.1 T hT
        have hSmoothT : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target :=
          fun i ↦ (hT i).smooth
        obtain ⟨U, _, fields, _, hNorm, hGrid⟩ :=
          ht.2.2.2.2 rooms P order radius C L α hNames hRows hReach hAtom hPart hOverlap
            (fun _ _ _ _ ↦ True)
            (fun i pt ↦ by
              obtain ⟨u, v', hu, hv', hsu, hsv', hcol⟩ := hCols i pt
              exact ⟨u, v', hu, hv', hsu, hsv', trivial, hcol⟩)
            hPaid hSmoothT hApprox
        exact ⟨_, trivial, hNorm, hGrid⟩)
  exact ⟨T, family, hT0, hTstep, hMean⟩

set_option backward.isDefEq.respectTransparency false in
/-- Clean room-realization helper chaining `SpatialGaussianFamily.physical_native_family`
directly into `PhysicalBand.realize_joint_room`, automatically discharging `G`,
`EnergyAgreement`, `G.law₀`, `(G.plan a).cap`, `G.radius`, `G.transport`, and all
five `G.menu` identities (`size = 1`, `cutoff = physicalGroundCutoff n`, `coordinate`,
`grade = 0`, `multi = 0`). -/
theorem joint_room_of_native_angular_family
    {k stage depth N : ℕ} {P I S : Type} [Fintype idx] [DecidableEq idx] [Fintype I]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} {site : MixedPhysicalSite Key idx n M} {i : idx}
    (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 Kθ)
    (labels : ∀ z : R.domain, I ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count))
    (haar : Measure P) [haar.IsAddHaarMeasure] (compact : IsCompact Kθ)
    (density : I → ℝ≥0)
    (law : ∀ z : R.domain, ∀ a : I,
      ((A z).menu (labels z a).1).law (labels z a).2 =
        (compactMaterialHaar Kθ haar).withDensity (fun _ ↦ (density a : ℝ≥0∞)))
    {Zang : I → Type} [∀ a, NormedAddCommGroup (Zang a)] [∀ a, NormedSpace ℝ (Zang a)]
    [∀ a, FiniteDimensional ℝ (Zang a)] [∀ a, MeasurableSpace (Zang a)] [∀ a, BorelSpace (Zang a)]
    {N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
    {basis : Module.Basis (Fin n) ℝ X}
    {ξ : ∀ a, X × Zang a → StrongDual ℝ X} {anchor : ∀ a, X × Zang a}
    (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
    (shift : ∀ a, X → Zang a) (read : ∀ a, P →L[ℝ] Zang a)
    (window : Set X) (op : IsOpen window) (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) window)
    (ρ : ℝ) (inside : ∀ a, ∀ x ∈ window, ∀ θ : Kθ, (x, shift a x + ρ • read a θ.val) ∈ (field a).guard)
    (gate : X → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ window)
    (one : ∀ z ∈ R.domain, gate z = 1)
    (ground : ∀ z ∈ R.domain, N₁.groundVector z = R.groundVector z)
    (column : ∀ z : R.domain, ∀ a, ∀ θ : Kθ,
      let pt := (z.1, shift a z.1 + ρ • read a θ.val)
      let β := (field a).right pt
      ((A z).menu (labels z a).1).mark (labels z a).2 θ =
        R.complexColumnMark z.1 (ξ a pt) (β 0) (β 1)
          (nativeGaussianMass (markHessianForm ((field a).hessian pt)
            (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)))
    (par : PhysicalFeedbackParameters n stage)
    (enough : ((N + 3 : ℕ) : ℝ) * par.β ≤ par.η) (positive : 0 < depth)
    (small : site.amplitude ≤ 1) (l : Fin depth)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : R.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : Tensor) (J q degree grade order count cap L : ℕ) (u : Pos)
    (sufficient : max (J + q + n + 1) (N + 3) + degree ≤ grade) (long : q ≤ degree + 1)
    (high : N + 3 ≤ order) (size : Fintype.card I ≤ count) (slots : L ≤ cap)
    (seen : R.domain ⊆ site.obs i)
    (source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial R₀ mass initial floor : ℝ) (hc : 0 < c)
    (hl : (compactMaterialHaar Kθ haar).real univ ≤ mass) (ft : targetFee ≤ initial)
    (geometry : PurchasedNormalRowBounds R metric order R.domain (128 * (u : ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (regMask : ContMDiff IM 𝓘(ℝ, ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4 * (u : ℝ)))
    (outer : R.support = closedBall center (8 * (u : ℝ)))
    (collarDom : closedBall center (16 * (u : ℝ)) ⊆ R.domain)
    (subDom : R.domain ⊆ ball center (32 * (u : ℝ)))
    (collarSrc : closedBall center (64 * (u : ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smoothCut : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N + 3) u univ cut cutFee)
    (angular Rad cost total atom price : ℝ) (priceLe : price ≤ total)
    (draw : FixedJointHaarEstimate.{v, 0} (M := M) depth par q haar Kθ
      c hc J N degree count tensor initial floor R₀ mass angular spatial Rad cost price)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (compactDomain : IsCompact (closure R.domain)) (insideTarget : closure R.domain ⊆ (site.chart i).target)
    (plateau : ∀ (z : R.domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guardA : ∀ (z : R.domain) b, ((A z).guard b) ^ 2 ≤ 1)
    (weightA : ∀ (z : R.domain) b j, ((A z).menu b).positiveWeight j ∈ Icc floor (count : ℝ))
    (cutPrice : WeightedJetBound (J + 1) u univ cut cost)
    (rangeCut : ∀ x, cut x ∈ Icc (0 : ℝ) 1) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J + q + n + 1) (N + 3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let sampling := J + q + n + 1
    let ratio := historyPurchaseRatio tensor degree m count c spatial R₀ mass initial floor hc
    let B := max 1 ‖(euclidean P).symm.toContinuousLinearMap‖
    let densityBill := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree + 1) ↦ fee j.val)
    let bound := max (max 1 densityBill) (max spatial (angular * B ^ sampling))
    let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
      (count : ℝ) * (mass * total)
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    (compactMaterialHaar Kθ haar).real univ * bound ≤ atom →
    (d : ℝ) ≤ w → (w : ℝ) ≤ v → (v : ℝ) ≤ 1 → (v : ℝ) ≤ u →
    (d : ℝ) * (2 / h ^ par.β) ≤ (u : ℝ) → (d : ℝ) / h ^ par.β ≤ (u : ℝ) →
    (d : ℝ) / (w : ℝ) ≤ ratio → Priced site T grade w targetFee →
    0 ≤ ρ → ρ ≤ Rad * h ^ par.β →
    ∃ (G : SpatialGaussianFamily A I)
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (hSize : ∀ a, (G.menu a).size = 1),
      G.law₀ = compactMaterialHaar Kθ haar ∧
      ∀ (unit : ∀ a, G.Coefficients a unitIntensity)
        (geo : ∀ a, G.SelectedLabelGeometry a),
        (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' R.domain) →
        (∀ a, (unit a).density = fun _ ↦ (density a : ℝ)) →
        (∀ a, 0 < (density a : ℝ)) → (∀ a, |(density a : ℝ)| ≤ mass) →
        (∀ a, closure R.domain ⊆ interior (unit a).compactCenters) →
        (∀ a, ForcingJet (m + degree) w R.domain R.domain (geo a).offset R₀) →
        (∀ a, ForcingJet (m + degree) w R.domain R.domain (geo a).response R₀) →
        (∀ a, ‖read a‖ ≤ 1) →
        (∀ a, (unit a).compactCenters ⊆ window) →
        let shape := fun a ↦ (field a).physicalShape (shift a)
        (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ d₁ : ℝ,
          (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
            fun t ↦ nativeSheetEntry (G.menu a).size t.2.1 (shape a t.2.2 (ρ • read a t.1))) →
        (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ sampling,
          ‖iteratedFDeriv ℝ j (shape a x) (t • read a θ.val)‖ ≤ angular) →
        (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
          c * ‖y‖ ^ 2 ≤ (shape a x (t • read a θ.val)).2.1 y y) →
        (∀ a, WeightedJetBound (m + degree) w {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ R.domain}
          (flightRawShape (⟨0, (hSize a).symm ▸ Nat.zero_lt_one⟩ : Fin (G.menu a).size)
            (unit a).raw) spatial) →
        let χ := flightWindow center u
        let compactχ := flight_window_compact center u
        let sites := physicalLatticeSites (tsupport χ) compactχ r
        ∀ node : I → ↥sites → Fin L → Kθ,
          (∀ z ∈ tsupport χ, cut z ≠ 0 → z ∈ closedBall center (4 * (u : ℝ))) ∧
          (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) ∧
          (∀ (z : R.domain) b j, (A z).guard b = 1 →
            1 / 2 ≤ G.historyIntensity pol T C degree d z b j) ∧
          ∀ rule : I → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
            (polynomialMoments (polynomialMomentExponent (σ := Axes P) q) (coords Kθ)) L,
            (∀ a j, (rule a j).node = node a j) →
            let family := fun a ↦ PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compactχ (rule a)
            let room := G.activeRoom pol T C degree r d cut family
            (∀ a j, (rule a j).node = node a j) ∧
            (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ := Axes P) q) (coords Kθ)
              (∑ t, G.law₀.real univ * (rule a j).weight t) = G.law₀.real univ ∧
              (∑ t, (G.law₀.real univ * (rule a j).weight t) • φ ((rule a j).node t)) =
                ∫ θ, φ θ ∂G.law₀) ∧
            (∀ pt : room.Point, cut (physicalLatticeSite (r : ℝ) (room.code pt).2.2) ≠ 0) ∧
            ∃ plan : NormalPlan.{_, _, 0} S site T (N + 2) v d,
              plan.owner = i ∧ plan.mask = mask ∧ plan.region = (site.chart i).symm '' R.support ∧
              (earlyNormalChartPrice atlas win (N + 2) : ℝ) * plan.price ≤ |bill| * h ^ (-par.η) ∧
              (Injective room.code ∧ ∀ pt : room.Point,
                (room.code pt).1 < count ∧ (room.code pt).2.1 < cap) ∧
              (∀ pt : room.Point,
                let z := physicalLatticeSite (r : ℝ) (room.code pt).2.2
                room.mass pt ∈ Ioc (0 : ℝ) (((r : ℝ) / d) ^ n * atom) ∧
                IsClosed (room.body pt) ∧ room.body pt ⊆ plan.region ∧
                tsupport (room.positions.realPosition pt) ⊆ room.body pt ∧
                tsupport (room.positions.imagPosition pt) ⊆ room.body pt ∧
                ∀ x ∈ room.body pt, ‖site.chart plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
              ForcingJet J d plan.chart.domain plan.chart.support
                (plan.nominal - room.reading (site.chart plan.owner))
                (error * h ^ (3 * blockExponent stage / 8192)) := by
  intro h v w d r m C fee sampling ratio B densityBill bound error bill
    hAtom dw wv hv1 width narrow tube ratioLe paid hρ0 hρRad
  have hRadMem : h ^ par.β ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos site.positive _, Real.rpow_le_one site.positive.le small par.beta_pos.le⟩
  obtain ⟨G, pol, hMenu, _, hLaw, _, hProps⟩ :=
    physical_native_family labels haar inferInstance compact density law field shift read
      window op reg ρ inside gate sg gs one ground column center u subDom collarSrc d
      (h ^ par.β) hRadMem tube order
  have hSize : ∀ a, (G.menu a).size = 1 := fun a ↦ by rw [hMenu]; rfl
  refine ⟨G, pol, hSize, hLaw, ?_⟩
  intro unit geo hbuf hdens hposd hcapd hthick hgeoOff hgeoResp hread hcompWin shape
    hgerm hAng hDamp hSpat χ compactχ sites node
  have hCut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n := fun a ↦ by rw [hMenu]; rfl
  have hCoord : ∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate :=
    fun a ↦ by rw [hMenu]; rfl
  have hGrade : ∀ a, (G.menu a).grade = fun _ ↦ 0 := fun a ↦ by rw [hMenu]; rfl
  have hMulti : ∀ a, (G.menu a).multi = fun _ _ ↦ 0 := fun a ↦ by rw [hMenu]; rfl
  exact realize_joint_room R A G pol par enough positive small l tensor stress atlas win
    sameAtlas sameWindow T J q degree grade order count cap L u sufficient long high size slots
    seen source metric fixed rowFee inverseFee cutFee targetFee ni c spatial R₀ mass initial floor
    hc (hLaw.symm ▸ hl) ft geometry mask regMask center subordinate outer collarDom cut agree
    smoothCut jet haar hLaw angular Rad cost total atom price priceLe draw roomWidth
    compactDomain insideTarget plateau guardA weightA cutPrice rangeCut
    (hLaw.symm ▸ hAtom) dw wv hv1 width narrow ratioLe paid (fun a ↦ (hProps a).1.ge)
    ρ hρ0 hρRad (fun a ↦ (⟨0, (hSize a).symm ▸ Nat.zero_lt_one⟩ : Fin (G.menu a).size))
    hSize hCut hCoord hGrade hMulti
    (fun a ↦ (hProps a).2.2.1) unit (fun a ↦ (density a : ℝ)) geo hbuf hdens hposd hcapd hthick
    (fun a ↦ (hProps a).2.2.2.2.2.1) hgeoOff hgeoResp Zang read N₁ basis ξ anchor field shift window
    hread op hcompWin reg inside hgerm hAng hDamp hSpat node

set_option backward.isDefEq.respectTransparency false in
/-- Parameter-stripped owner-layer normal-projection bound at a single `MixedPhysicalSite`,
matching the conclusion of `PhysicalOwnerLayer.physical_owner_layer` cleanly. -/
def OwnerLayerNormalBoundAt
    [Fintype idx] [DecidableEq idx]
    {k r ℓ : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n r) (order : ℕ)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (L α row inverse freq right : ℝ)
    (fee solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ) (gradeOwner : ℕ → ℕ)
    (damping atom : ℝ) (first second : ℕ)
    (site : MixedPhysicalSite Key idx n M) : Prop :=
  let h := site.amplitude
  let costNormal := 2 * (64 * max L 1 / α)
  let τ := 33 * h ^ (blockExponent r / 2 - blockExponent r / 640)
  ∀ (i : idx) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (Z : Set X) (c : X) (u w step : Pos),
  let O := ball c (8 * (τ / 128))
  let ob := site.chart i
  let loc := (ob.symm : X → M)
  let d_prim := registeredPrimaryWidth w
  let vals := registeredFineValues fee h par.η (7 * (blockExponent r / 5120)) initialOwner
  let sites := physicalLatticeSites (tsupport (flightWindow c u)) (flight_window_compact c u) step
  (u : ℝ) = τ / 128 → (w : ℝ) ≤ Real.sqrt (h ^ blockExponent r) →
  (step : ℝ) = (w : ℝ) * h ^ par.β → N.stress = stress →
  O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i →
  PurchasedNormalRowBounds N met order Z τ row inverse →
  ∀ {I : Type w} [Fintype I] {sheets slots : ℕ}, sheets ≤ first → slots ≤ second →
  ∀ (tag : I ↪ Fin sheets × ↥sites × Fin slots) (layer : PhysicalBand n M)
    (place : I → Fin layer.count) (mass : I → ℝ)
    (mark : I → PolynomialMark (Fin 1) n (criticalDim n))
    (coord : I → Fin n → StrongDual ℝ X) (f₀ g₀ f g' : I → M → Y)
    (trace : I → (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X (StrongDual ℝ X)) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
  let z := fun j ↦ physicalLatticeSite (step : ℝ) (tag j).2.1.val
  (∀ j, N.metric (z j) = met ∧ z j ∈ closedBall c (4 * (u : ℝ)) ∧
    mass j ∈ Ioc (0 : ℝ) (((step : ℝ) / w) ^ n * atom) ∧
    layer.primary.realPosition (place j) = Real.sqrt (mass j) • f j ∧
    layer.primary.imagPosition (place j) = Real.sqrt (mass j) • g' j ∧
    NominalCompanion ob (site.window i) (z j) w (h ^ par.β) damping freq (mark j) (coord j)
      (f₀ j) (g₀ j) (f j) (g' j) ∧
    PlacedReturn (site := site) (i := i) N ℓ (h ^ par.β) O (z j) w (mark j) (trace j) (f j) (g' j)) →
  (∀ j β A D₁ a b, trace j β A D₁ a b → ‖β‖ ≤ right ∧
    ∀ l : Fin (ℓ + 1), ∀ q' ≤ gradeOwner l.val, RegisteredProfileCosts (gradeOwner l.val) q'
      (A l.val) (D₁ l.val) (a l.val) (b l.val)
      (solution l * h ^ (-par.η) * ((d_prim : ℝ) ^ 3 * vals l.val))) →
  ∀ (K : Submodule ℝ Y),
  (∀ z' ∈ ball c (32 * (u : ℝ)),
    ‖(firstJetNormal (fderiv ℝ (site.G ∘ loc) z')).starProjection - K.starProjection‖ ≤
      costNormal * h ^ (blockExponent r / 640)) →
  ∀ x ∈ ob.target, ∀ e : X, ‖e‖ ≤ 1 →
  ∀ a b : I → ℝ, (∀ j, |a j| ≤ h ^ (-par.η)) → (∀ j, |b j| ≤ h ^ (-par.η)) →
  let vel := fun G : M → Y ↦ fderiv ℝ (G ∘ loc) x e
  let out := ∑ j, (a j • vel (layer.primary.realPosition (place j)) +
    b j • vel (layer.primary.imagPosition (place j)))
  ‖out - K.starProjection out‖ ≤ 2 * h ^ (blockExponent r / 8192)

set_option backward.isDefEq.respectTransparency false in
/-- Joint stage gate pairing `PhysicalOrderMean.installed_grid_mean_at` with
`PhysicalOwnerLayer.physical_owner_layer` at a single pre-installation amplitude `limit`:
at any reached/failed state `(r, p)` carrying `PhysicalCorrectionOrderAt` and
`PhysicalIterationStandard` below `limit`, BOTH the `MaterialGridMeanData` band assembly
AND `OwnerLayerNormalBoundAt` fire simultaneously on the very same `site`. -/
theorem owner_layer_normal_bound_at_failed_state
    [Fintype idx] [DecidableEq idx] [BoundarylessManifold IM M]
    {k r m q ℓ : ℕ} {Jbasis F : Type*} {S : Type} [Fintype Jbasis] [DecidableEq Jbasis]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Jbasis ℝ (StrongDual ℝ X)) (basis : Module.Basis Jbasis ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (needGrid : ℕ → ℕ) (quote : Fin (refinement_depth r).choose → ℝ)
    (radius C : ℝ) (cn : 0 ≤ C)
    (J order needOwner moments : ℕ) (ord : J + 1 + 1 ≤ order)
    (L α row inverse freq right : ℝ) (floor : 0 < α)
    (fee solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (startOwner : 0 ≤ initialOwner)
    (gradeOwner : ℕ → ℕ) (hi : ∀ a, J + 1 ≤ gradeOwner a) (low : ∀ a, gradeOwner a ≤ needOwner)
    (damping atom : ℝ) (cp : 0 < damping) (nn : 0 ≤ atom)
    (many : blockExponent r / 1024 ≤
      2 * (pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win r m rates
        (historyFirstBook (quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc) raw)).β *
        (moments : ℝ))
    (first second : ℕ) :
    let depth := (refinement_depth r).choose
    let N₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let costBook := historyFirstBook N₀ raw
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win r m rates costBook
    let gradeGrid := historyGrade depth N₀ needGrid
    ∃ limit : Pos,
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        r m rates costBook fraction ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        r m rates (compactPhysicalBook costBook) fraction ∧
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p →
      order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) r p →
      (blocks r).ε = blockExponent r / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ mp unit r
        par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let initial := max 0 (exitGainPrice (n := n) (blocks r) Q ρ)
      let stepR := h ^ (blockExponent r / 4096)
      let scales := fun i : Fin depth ↦ stepR ^ i.val
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d_grid := fun i : Fin (depth + 1) ↦ (⟨bandWidth par depth h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      (gradeGrid 0 ≤ order →
        ∀ (keep : Fin depth → Tensor → PhysicalBand n M → Prop),
          (∀ i : Fin depth, N₀ + 3 ≤ gradeGrid i.castSucc →
            needGrid (gradeGrid i.succ) ≤ gradeGrid i.castSucc →
            8 * (gradeGrid i.succ + 1) + 1 + 1 ≤ order → gradeGrid i.castSucc ≤ order →
            ∀ T : Tensor, Priced site T (gradeGrid i.castSucc) (d_grid i.castSucc)
              (if i.val = 0 then initial else 1) →
            ∃ P : PhysicalBand n M, keep i T P ∧
              Nonempty (LocalNormals S site P (N₀ + 2) v (((costBook.mean 0).coefficient : ℝ) / 2)) ∧
              SolvedGrid.{0, _, _, 0} S par (gradeGrid i.succ) order radius C L α (quote i)
                site T (d_grid i.succ) P) →
          ∃ T : Fin (depth + 1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
            T 0 = site.demand ∧
            (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
            (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) stepR) ∧
            let U := PhysicalBand.total family scales
            ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : MixedPhysicalWeight Key n M),
              Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
                r m rates (compactPhysicalBook costBook) U V Z (0 : Fin 2).castSucc)) ∧
      OwnerLayerNormalBoundAt.{u, v, w} (k := k) par order stress L α row inverse freq right
        fee solution initialOwner gradeOwner damping atom first second site := by
  intro depth N₀ costBook par gradeGrid
  have hAngle : par.η < blockExponent r / 400000 :=
    (history_priced_reserve (κ := Key) (q := q) stress dual basis atlas win r m rates costBook).1
  obtain ⟨limitMean, hCap1, hCap2, hMean⟩ :=
    installed_grid_mean_at (stage := r) (m := m) (q := q)
      stress dual basis atlas win rates raw fraction needGrid quote radius C cn
  obtain ⟨limitOwner, hOwner⟩ :=
    physical_owner_layer (M := M) (ι₀ := idx) (k := k) par hAngle J order needOwner moments ord
      stress L α row inverse freq right floor fee solution initialOwner nf ns startOwner
      gradeOwner hi low damping atom cp nn many first second
  refine ⟨⟨min (limitMean : ℝ) (limitOwner : ℝ), lt_min limitMean.property limitOwner.property⟩,
    (min_le_left _ _).trans hCap1, (min_le_left _ _).trans hCap2, ?_⟩
  intro centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std exp small
  exact ⟨hMean centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune Q source
      order le std exp (small.trans (min_le_left _ _)),
    hOwner atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std exp
      (small.trans (min_le_right _ _))⟩

end CriticalEmbedding.Endpoint
end
