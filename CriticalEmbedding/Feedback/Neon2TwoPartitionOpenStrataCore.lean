import CriticalEmbedding.Feedback.Neon2TwoPartitionJointStrata

/-!
# Zero-Blocker Open-Strata, Degree-0 Sub-Ball Adapter & Pre-State Sampling Entry (`Neon2TwoPartitionOpenStrataCore`)

Cleanly factored zero-blocker core depending ONLY on `Neon2TwoPartitionJointStrata`:
1. `Neon2TwoPartitionJointLLL.{exists_twoPartition_sampling_entry, calibrated_twoPartition_cluster_entry}`
2. `Neon2TwoPartitionSubBallBridge.{radialMomentHaar_univ_pos, radialFixedMomentPacket_of_subBall_weights,
   radialFixedMomentPacket_of_subBall_weights_node, radialFixedMomentPacket_of_subBall_weights_weight,
   originalAngularAtoms_eq, radialSiteMomentAtoms_of_subBall_weights_spec,
   radialSiteMomentAtoms_eq_of_subBall_atoms, twoPartition_open_strata_subzones}`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 5: Pre-State Two-Partition Sampling Entry (`exists_twoPartition_sampling_entry`) -/

section TwoPartitionSamplingEntry

/-- **Two-Partition Band-0 ⊕ Band-1 Sampling Entry**:
Pays `Real.exp 1 * p * (4 * 82 * cap^4 + 1) < 1` for Band 0 (`w₀ = 33 * h^(e/2 - e/640) / 128`,
`step₀ = d₀ * h^par.β`) ⊕ Band 1 (`w₁ = d₀ = √(h^e)`, `step₁ = d₁ * h^par.β = d₀ * h^(2*par.β)`)
under the **EXACT EXISTING `par` GAP** `12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`!
Notice how `halo / d₀ = span * h^(-par.β)` and `16 * d₀ / step₁ = 16 * h^(-2*par.β)` multiply to
`O(h^(-3*n*par.β))` with exact cancellation of `d₀`. -/
theorem exists_twoPartition_sampling_entry {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (c : ℝ) (dv roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ : ℕ)
    (span ordinary mixed : ℝ≥0)
    (gap : 12 * (n : ℝ) * (par.β + par.β + par.β) <
      min (par.η - par.β) (c * par.η - 2 * (dv : ℝ) * par.β)) :
    let e := blockExponent stage
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w₀ := 33 * h ^ (e / 2 - e / 640) / 128
      let d₀ := Real.sqrt (h ^ e)
      let d₁ := Real.sqrt (h ^ (e + 2 * par.β))
      let step₀ := d₀ * h ^ par.β
      let step₁ := d₁ * h ^ par.β
      let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
      let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
        (2 * (16 * d₀ / step₁) + 5) ^ n
      let cap := ⌈bound₀ + bound₁⌉₊
      let p := (ordinary : ℝ) * h ^ (par.η - par.β) +
        (mixed : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)
      0 ≤ halo ∧ halo ≤ w₀ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < step₀ ∧ 0 < step₁ ∧
        Real.exp 1 * p *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro e
  let tags₀ : ℕ := roomCap₀ * sheets₀ * slots₀
  let tags₁ : ℕ := roomBase₁ * sheets₁ * slots₁
  let shapes : ℕ := Fintype.card (Option (Fin 4 → Fin 3))
  let C₀ : ℝ≥0 := (tags₀ : ℝ≥0) * (2 * span + 5) ^ n
  let C₁ : ℝ≥0 := (tags₁ : ℝ≥0) * (2 * ((n : ℝ≥0) + 1) * (span + 16) + 5) ^ n * 37 ^ n
  let C : ℝ≥0 := C₀ + C₁ + 1
  let dep : ℝ≥0 := 4 * (shapes : ℝ≥0) * C ^ 4
  let weight : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos _).le⟩
  obtain ⟨cap₀, pos, small, paid⟩ :=
    exists_sampling_power_cap par c dv gap (weight * ordinary) (weight * mixed) dep
  have gain : 0 < e / 640 - par.β := by
    have bounds := par.fine_width
    have ep := blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds, ep]
  let flight := fixedSourceThreshold (128 * (span : ℝ)) (e / 640 - par.β) 33
  have bought := fixedSourceThreshold_spec (show 0 ≤ 128 * (span : ℝ) by positivity)
    gain (by norm_num : (0 : ℝ) < 33)
  refine ⟨min cap₀ flight, lt_min pos bought.1, (min_le_left _ _).trans small.le, ?_⟩
  intro h hp under halo w₀ d₀ d₁ step₀ step₁ bound₀ bound₁ cap p
  have h1 : h ≤ 1 := (under.trans (min_le_left _ _)).trans small.le
  have first := bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128 * (span : ℝ)) (by positivity) le_rfl
  have absorb : h ^ (e / 640 - par.β) * (128 * (span : ℝ)) ≤ 33 := by
    simpa only [mul_one, one_mul, pow_one] using first
  have partialPow : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have haloSmall : halo ≤ w₀ := by
    dsimp only [halo, w₀]
    rw [partialPow]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e / 2 - e / 640))]
  have hHaloNN : 0 ≤ halo := mul_nonneg span.property (Real.rpow_nonneg hp.le _)
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
  have hd₁Eq : d₁ = h ^ (e / 2 + par.β) := by
    dsimp only [d₁]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
  have hd₀Pos : 0 < d₀ := hd₀Eq ▸ Real.rpow_pos_of_pos hp _
  have hd₁Pos : 0 < d₁ := hd₁Eq ▸ Real.rpow_pos_of_pos hp _
  have hStep₀Eq : step₀ = h ^ (e / 2 + par.β) := by
    dsimp only [step₀]
    rw [hd₀Eq, ← Real.rpow_add hp]
  have hStep₁Eq : step₁ = h ^ (e / 2 + 2 * par.β) := by
    dsimp only [step₁]
    rw [hd₁Eq, ← Real.rpow_add hp]; congr 1; ring
  have hStep₀Pos : 0 < step₀ := mul_pos hd₀Pos (Real.rpow_pos_of_pos hp _)
  have hStep₁Pos : 0 < step₁ := mul_pos hd₁Pos (Real.rpow_pos_of_pos hp _)
  let A₁ : ℝ := h ^ (-par.β)
  let A₂ : ℝ := h ^ (-(2 * par.β))
  let A : ℝ := h ^ (-(par.β + par.β + par.β))
  have hA₁One : 1 ≤ A₁ := by
    simpa only [A₁, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -par.β ≤ 0 by linarith only [par.beta_pos])
  have hA₂One : 1 ≤ A₂ := by
    simpa only [A₂, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(2 * par.β) ≤ 0 by linarith only [par.beta_pos])
  have hAOne : 1 ≤ A := by
    simpa only [A, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β + par.β + par.β) ≤ 0 by linarith only [par.beta_pos])
  have hA₂LeA : A₂ ≤ A := Real.rpow_le_rpow_of_exponent_ge hp h1
    (by linarith only [par.beta_pos])
  have hAMul : A₁ * A₂ = A := by
    dsimp only [A₁, A₂, A]
    rw [← Real.rpow_add hp]; congr 1; ring
  have hRatio₀ : halo / step₀ = (span : ℝ) * A₂ := by
    dsimp only [halo, A₂]
    rw [hStep₀Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hBound₀ : bound₀ ≤ (C₀ : ℝ) * A ^ n := by
    have hBase : 2 * (halo / step₀) + 5 ≤ (2 * (span : ℝ) + 5) * A := by
      rw [hRatio₀]
      nlinarith only [hA₂LeA, hAOne, span.property]
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (halo / step₀) + 5) hBase n
    rw [mul_pow] at hPow
    dsimp only [bound₀, C₀, tags₀]
    push_cast
    calc
      (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * (2 * (halo / step₀) + 5) ^ n
          ≤ (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * ((2 * (span : ℝ) + 5) ^ n * A ^ n) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * (2 * (span : ℝ) + 5) ^ n * A ^ n := by ring
  have hRatio₁a : halo / d₀ = (span : ℝ) * A₁ := by
    dsimp only [halo, A₁]
    rw [hd₀Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hRatio₁b : 16 * d₀ / step₁ = 16 * A₂ := by
    dsimp only [A₂]
    rw [hd₀Eq, hStep₁Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hBound₁ : bound₁ ≤ (C₁ : ℝ) * A ^ n := by
    have hF1 : 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5 ≤
        (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) * A₁ := by
      rw [hRatio₁a]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      nlinarith only [hA₁One, hn1, span.property]
    have hF2 : 2 * (16 * d₀ / step₁) + 5 ≤ 37 * A₂ := by
      rw [hRatio₁b]
      nlinarith only [hA₂One]
    have hP1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) hF1 n
    have hP2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (16 * d₀ / step₁) + 5) hF2 n
    rw [mul_pow] at hP1 hP2
    have hProd := mul_le_mul hP1 hP2 (by positivity) (by positivity)
    have hApow : A₁ ^ n * A₂ ^ n = A ^ n := by rw [← mul_pow, hAMul]
    dsimp only [bound₁, C₁, tags₁]
    push_cast
    calc
      (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n
          = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
              ((2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n) := by ring
      _ ≤ (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (((2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * A₁ ^ n) * (37 ^ n * A₂ ^ n)) :=
          mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * 37 ^ n * (A₁ ^ n * A₂ ^ n) := by ring
      _ = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * 37 ^ n * A ^ n := by rw [hApow]
  have hSumNN : 0 ≤ bound₀ + bound₁ := by dsimp only [bound₀, bound₁]; positivity
  have hAn : 1 ≤ A ^ n := one_le_pow₀ hAOne
  have hCapLe : (cap : ℝ) ≤ (C : ℝ) * A ^ n := by
    have hCeil : (cap : ℝ) ≤ bound₀ + bound₁ + 1 := (Nat.ceil_lt_add_one hSumNN).le
    have hCcast : (C : ℝ) = (C₀ : ℝ) + (C₁ : ℝ) + 1 := by dsimp only [C]; push_cast; ring
    rw [hCcast]
    linarith only [hCeil, hBound₀, hBound₁, hAn]
  have coarse : (A ^ n) ^ 4 ≤ (A ^ n) ^ 12 := pow_le_pow_right₀ hAn (by norm_num)
  have power : (A ^ n) ^ 12 = h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have neighbor : ((4 * (shapes * cap ^ 4) : ℕ) : ℝ) ≤
      (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    have lift := pow_le_pow_left₀ (Nat.cast_nonneg cap) hCapLe 4
    rw [mul_pow] at lift
    have lift12 := lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _))
    rw [power] at lift12
    have hmul := mul_le_mul_of_nonneg_left lift12 (show (0 : ℝ) ≤ 4 * (shapes : ℝ) by positivity)
    dsimp only [dep]
    push_cast at hmul ⊢
    linarith only [hmul]
  refine ⟨hHaloNN, haloSmall, hd₀Pos, hd₁Pos, hStep₀Pos, hStep₁Pos, ?_⟩
  have pNN : 0 ≤ p := add_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _))
    (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _))
  have reserve := paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1 * p *
      (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) ≤ 1 / 4 := by
    calc
      _ = (((weight * ordinary : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
          ((weight * mixed : ℝ≥0) : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)) *
          (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) := by
        have hw : (weight : ℝ) = Real.exp 1 := rfl
        dsimp only [p]
        rw [NNReal.coe_mul weight ordinary, NNReal.coe_mul weight mixed, hw]
        ring
      _ ≤ 1 / 4 := reserve
  apply lt_of_le_of_lt _ (by norm_num : (1 / 4 : ℝ) < 1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le pNN)).trans spend
  simpa only [add_comm] using add_le_add neighbor (le_refl (1 : ℝ))

/-- **Calibrated Two-Partition Cluster Entry (matching `calibrated_quartic_cluster_entry`)**:
Combines `calibratedSpatialMomentGaussianSeedCosts` parameter invariance, `h ^ (par.η / 2) < ε₀`,
and `exists_twoPartition_sampling_entry` with `reserve := min reserve₀ reserve₁`, ready to plug
directly into `exists_twoPartition_charged_mixed_grid_packets`! -/
theorem calibrated_twoPartition_cluster_entry
    {n codim₁ : ℕ} {M : Type u} {L : Type v} {S : Type} {JIdx F₁ : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [Fintype JIdx] [DecidableEq JIdx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis JIdx ℝ (StrongDual ℝ (E n))) (normal : Basis JIdx ℝ F₁)
    (atlas : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry atlas)
    (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates)
    (costs : NativeGridSeedCosts) (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v})
    (ε₀ : ℝ) (thin : 0 < ε₀)
    (roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ : ℕ)
    (span single pair reserve₀ reserve₁ : ℝ≥0) (pos₀ : 0 < reserve₀) (pos₁ : 0 < reserve₁) :
    let dim := fun _ : Unit => dᵥ
    let power := fun _ : Unit => exponent
    let start := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade 1 1 dim power 1 1 1 1
    let par := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates start
    let reserve : ℝ≥0 := min reserve₀ reserve₁
    (∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade N nodes
        dim power mass intensity shape frequency
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates actual = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w₀ := 33 * h ^ (e / 2 - e / 640) / 128
      let d₀ := Real.sqrt (h ^ e)
      let d₁ := Real.sqrt (h ^ (e + 2 * par.β))
      let step₀ := d₀ * h ^ par.β
      let step₁ := d₁ * h ^ par.β
      let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
      let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
        (2 * (16 * d₀ / step₁) + 5) ^ n
      let cap := ⌈bound₀ + bound₁⌉₊
      let cost₁ := (single : ℝ) * h ^ (par.η - par.β)
      let cost₂ := (pair : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β)
      h ^ (par.η / 2) < ε₀ ∧ 0 < reserve ∧ 0 ≤ halo ∧ halo ≤ w₀ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < step₀ ∧ 0 < step₁ ∧
        Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro dim power start par reserve
  have calibrated := original_calibrated_spatial_moment_window (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap := calibrated.2.2.2.2 ()
  obtain ⟨cluster, pos, unit, buy⟩ := exists_twoPartition_sampling_entry par exponent dᵥ
    roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ span (single / reserve) (pair / reserve ^ 2) gap
  obtain ⟨tube, good, _, atTube⟩ := exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_, min cluster tube, lt_min pos good, (min_le_left _ _).trans unit, ?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _ => rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w₀ d₀ d₁ step₀ step₁ bound₀ bound₁ cap cost₁ cost₂
    obtain ⟨nonneg, width, hd₀, hd₁, hs₀, hs₁, ok⟩ := buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1, lt_min pos₀ pos₁,
      nonneg, width, hd₀, hd₁, hs₀, hs₁, ?_⟩
    have hEq : cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2 =
        ((single / reserve : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
        ((pair / reserve ^ 2 : ℝ≥0) : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β) := by
      dsimp only [cost₁, cost₂]
      rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_pow]
      ring
    rw [hEq]
    exact ok

end TwoPartitionSamplingEntry


end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Degree-0 `RadialFixedMomentPacket` & `OriginalAngularAtoms` Sub-Ball Adapter -/

section SubBallAtomsAdapter

private theorem polynomialMomentIndex_zero_isEmpty (σ : Type*) [Fintype σ] :
    IsEmpty (PolynomialMomentIndex σ 0) := by
  refine ⟨fun ⟨v, hv⟩ => hv ?_⟩
  ext j
  rw [boundedMomentExponent_apply, Finsupp.zero_apply, Fin.eq_zero (v j)]
  rfl

/-- Total radial-moment Haar mass of `radialMomentBody arity` is strictly positive for every arity. -/
theorem radialMomentHaar_univ_pos {k : ℕ} (arity : Fin k → ℕ) :
    0 < (radialMomentHaar arity).real univ := by
  let K := radialMomentBody arity
  let law := fun j : Fin k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (i : ℕ) : (volume : Measure (NativeMarkSource 96 i)).IsAddHaarMeasure := nativeMark_volume_haar i
  letI (j : Fin k) : (law j).IsAddHaarMeasure := nativeRadialLaw_haar _
  have compact : IsCompact K := (radial_moment_body_geometry arity).1
  letI : IsFiniteMeasure (radialMomentHaar arity) :=
    (compactMaterialHaar_spec K (Measure.pi law) compact).1
  have hZeroInt : (0 : radialMomentAmbient arity) ∈ interior K :=
    (radial_moment_body_geometry arity).2.2
  have hMass : 0 < (Measure.pi law) K :=
    (isOpen_interior.measure_pos (Measure.pi law) ⟨0, hZeroInt⟩).trans_le (measure_mono interior_subset)
  have hPush := congrArg (fun ν : Measure (radialMomentAmbient arity) => ν univ)
    (compactMaterialHaar_spec K (Measure.pi law) compact).2
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hPush
  have hNeZero : radialMomentHaar arity univ ≠ 0 :=
    hPush.trans_ne hMass.ne'
  exact ENNReal.toReal_pos hNeZero (measure_ne_top _ _)

/-- Wrap ANY positive weight rule `(node, weight)` (`0 < slots`, `∀ j, 0 < weight j`,
`∑ j, weight j = 1`) on `radialMomentBody arity` as a genuine `RadialFixedMomentPacket arity 0 slots`
whose `.rule.node = node` and `.rule.weight = weight` definitionally. -/
def radialFixedMomentPacket_of_subBall_weights {k slots : ℕ} {arity : Fin k → ℕ}
    (hslots : 0 < slots)
    (node : Fin slots → radialMomentBody arity)
    (weight : Fin slots → ℝ)
    (hpos : ∀ i, 0 < weight i)
    (htot : ∑ i, weight i = 1) :
    RadialFixedMomentPacket arity 0 slots where
  rule :=
    { node := node
      weight := weight
      positive := hpos
      total := htot
      moment := by
        apply PiLp.ext
        intro idx
        exact (polynomialMomentIndex_zero_isEmpty _).elim idx }
  full := by
    intro ⟨r, y⟩
    refine ⟨fun i => if i = ⟨0, hslots⟩ then r else 0, ?_⟩
    apply Prod.ext
    · simp
    · apply PiLp.ext
      intro idx
      exact (polynomialMomentIndex_zero_isEmpty _).elim idx
  exact_polynomial := by
    intro p hp
    have hEval (x : Fin (Module.finrank ℝ (radialMomentAmbient arity)) → ℝ) :
        MvPolynomial.eval x p = p.coeff 0 := by
      have h := polynomialPrecision_eval 0 p (polynomialPrecision_of_totalDegree 0 p hp) x
      haveI := polynomialMomentIndex_zero_isEmpty (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
      simpa only [Fintype.sum_empty, add_zero] using h
    simp_rw [hEval]
    rw [MeasureTheory.integral_const, smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, htot, mul_one]
  positive := radialMomentHaar_univ_pos arity

theorem radialFixedMomentPacket_of_subBall_weights_node {k slots : ℕ} {arity : Fin k → ℕ}
    (hslots : 0 < slots) (node : Fin slots → radialMomentBody arity)
    (weight : Fin slots → ℝ) (hpos : ∀ i, 0 < weight i) (htot : ∑ i, weight i = 1) :
    (radialFixedMomentPacket_of_subBall_weights hslots node weight hpos htot).rule.node = node :=
  rfl

theorem radialFixedMomentPacket_of_subBall_weights_weight {k slots : ℕ} {arity : Fin k → ℕ}
    (hslots : 0 < slots) (node : Fin slots → radialMomentBody arity)
    (weight : Fin slots → ℝ) (hpos : ∀ i, 0 < weight i) (htot : ∑ i, weight i = 1) :
    (radialFixedMomentPacket_of_subBall_weights hslots node weight hpos htot).rule.weight = weight :=
  rfl

/-- Extensionality for `OriginalAngularAtoms` up to count equality. -/
theorem originalAngularAtoms_eq {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {A B : OriginalAngularAtoms ν}
    (hc : A.count = B.count)
    (hp : ∀ j : Fin A.count, A.point j = B.point (Fin.cast hc j))
    (hw : ∀ j : Fin A.count, A.weight j = B.weight (Fin.cast hc j)) :
    A = B := by
  rcases A with ⟨cA, pA, wA, posA, massA⟩
  rcases B with ⟨cB, pB, wB, posB, massB⟩
  dsimp only at hc hp hw
  subst hc
  have hp' : pA = pB := funext hp
  have hw' : wA = wB := funext hw
  subst hp'
  subst hw'
  rfl

/-- `radialSiteMomentAtoms` of `radialFixedMomentPacket_of_subBall_weights` reproduces the exact
`count = slots`, `point = read ∘ node`, and `weight = law₀.real univ * weight`. -/
theorem radialSiteMomentAtoms_of_subBall_weights_spec
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := Hh (owner xm)) site (owner xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r xm)
    (E₀ : ReachedGaussianPartition (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R)
    (order : ℕ) (i : ↥E₀.labels)
    (arity : Fin (R i.val).packet.count → ℕ)
    (shape : (R i.val).packet.arity = fun j => arity j + 1)
    {slots : ℕ} (hslots : 0 < slots)
    (node : Fin slots → radialMomentBody arity)
    (weight : Fin slots → ℝ) (hpos : ∀ j, 0 < weight j) (htot : ∑ j, weight j = 1) :
    let A := ReachedGaussianPartition.radialSiteMomentAtoms (H := Hh) (owner := owner) R E₀ order i arity shape
      (radialFixedMomentPacket_of_subBall_weights hslots node weight hpos htot)
    A.count = slots ∧
    (∀ j : Fin slots, A.point j =
      radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity arity shape (node j)) ∧
    (∀ j : Fin slots, A.weight j = (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ * weight j) := by
  intro A
  refine ⟨rfl, fun _ => rfl, fun j => ?_⟩
  have same : MeasurePreserving
      (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity arity shape)
      (radialMomentHaar arity) (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
        (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀ :=
    radialMomentCommonRead_law (R i.val).packet.sheet (R i.val).packet.arity arity shape
  have hUniv : (radialMomentHaar arity).real univ = (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ := by
    change ((radialMomentHaar arity) univ).toReal = (((ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀) univ).toReal
    rw [← same.map_eq, Measure.map_apply same.measurable MeasurableSet.univ, Set.preimage_univ]
  change (radialMomentHaar arity).real univ * weight j = (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ * weight j
  rw [hUniv]

/-- Any `OriginalAngularAtoms (E₀.gaussian R order i).law₀` whose support points come from
`radialMomentCommonRead ... (node j)` is **strictly equal** to `E₀.radialSiteMomentAtoms` of a
degree-0 `RadialFixedMomentPacket` with `.rule.node = node`. -/
theorem radialSiteMomentAtoms_eq_of_subBall_atoms
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := Hh (owner xm)) site (owner xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r xm)
    (E₀ : ReachedGaussianPartition (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R)
    (order : ℕ) (i : ↥E₀.labels)
    (arity : Fin (R i.val).packet.count → ℕ)
    (shape : (R i.val).packet.arity = fun j => arity j + 1)
    {slots : ℕ} (hslots : 0 < slots)
    (node : Fin slots → radialMomentBody arity)
    (atoms : OriginalAngularAtoms (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀)
    (hCount : atoms.count = slots)
    (hPoint : ∀ j : Fin slots, atoms.point (Fin.cast hCount.symm j) =
      radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity arity shape (node j)) :
    ∃ P : RadialFixedMomentPacket arity 0 slots,
      P.rule.node = node ∧
      ReachedGaussianPartition.radialSiteMomentAtoms (H := Hh) (owner := owner) R E₀ order i arity shape P = atoms := by
  have same : MeasurePreserving
      (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity arity shape)
      (radialMomentHaar arity) (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
        (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀ :=
    radialMomentCommonRead_law (R i.val).packet.sheet (R i.val).packet.arity arity shape
  have hUniv : (radialMomentHaar arity).real univ = (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ := by
    change ((radialMomentHaar arity) univ).toReal = (((ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀) univ).toReal
    rw [← same.map_eq, Measure.map_apply same.measurable MeasurableSet.univ, Set.preimage_univ]
  have hLawPos : 0 < (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ := by
    rw [← hUniv]
    exact radialMomentHaar_univ_pos arity
  let w : Fin slots → ℝ := fun j => atoms.weight (Fin.cast hCount.symm j) / (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
      (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ
  have hwPos (j : Fin slots) : 0 < w j := div_pos (atoms.positive _) hLawPos
  have hwTot : ∑ j : Fin slots, w j = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hSum : ∑ j : Fin slots, atoms.weight (Fin.cast hCount.symm j) = ∑ j : Fin atoms.count, atoms.weight j :=
      Fintype.sum_equiv (finCongr hCount.symm) _ _ (fun _ => rfl)
    rw [hSum, atoms.mass, div_self hLawPos.ne']
  let P := radialFixedMomentPacket_of_subBall_weights hslots node w hwPos hwTot
  refine ⟨P, rfl, ?_⟩
  have hSpec := radialSiteMomentAtoms_of_subBall_weights_spec R E₀ order i arity shape hslots node w hwPos hwTot
  apply originalAngularAtoms_eq hCount.symm
  · intro j
    exact (hSpec.2.1 j).trans (hPoint j).symm
  · intro j
    calc
      (ReachedGaussianPartition.radialSiteMomentAtoms (H := Hh) (owner := owner) R E₀ order i arity shape P).weight j
          = (ReachedGaussianPartition.gaussian (H := Hh) (owner := owner)
              (law := constRadialLaw Hh) (body := constRadialBody Hh) R E₀ order i).law₀.real univ * w j := hSpec.2.2 j
      _ = atoms.weight (Fin.cast hCount.symm j) := mul_div_cancel₀ _ hLawPos.ne'

end SubBallAtomsAdapter

/-! ## Section 2: Explicit Open-Strata Two-Partition Joint-LLL Election (Band 0 ⊕ Band 1) -/

section OpenStrataJointLLL

/-- **Open-Strata Two-Partition Joint Subzone Election (Band 0 ⊕ Band 1)**:
Runs ONE joint conditioned-stratum LLL draw on explicit open subsets `U₀, U₁` of
`radialMomentBody` (with positive Haar reserve `reserve₀, reserve₁` — NO `RadialMomentStrata`
or polynomial degree required!), returning `(node₀, node₁)` with **explicit stratum membership**
`∀ v j, node₀ v j ∈ U₀ v.1 j` and `∀ v j, node₁ v j ∈ U₁ v.1 j`, avoiding ALL ordinary spectral
failures and ALL mixed quartic determinant failures. -/
theorem twoPartition_open_strata_subzones
    {n h₀ h₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type} {I : Type*}
    [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ} {owner₀ owner₁ : M → L}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) (Hh := H₀ (owner₀ xm)) site (owner₀ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₀ xm)
    (E₀ : ReachedGaussianPartition (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) (Hh := H₁ (owner₁ xm)) site (owner₁ xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁)
    (w₀ : ℝ) (bumps₀ : ReachedGaussianPartition.PhysicalBumps (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
    (w₁ : ℝ) (bumps₁ : ReachedGaussianPartition.PhysicalBumps (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (slots₀ sheets₀ : ℕ) (reserve₀ : ℝ≥0)
    (slots₁ sheets₁ : ℕ) (reserve₁ : ℝ≥0)
    (sheetBound₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (sheetBound₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (pos₀ : 0 < reserve₀) (pos₁ : 0 < reserve₁)
    (U₀ : ∀ i : ↥E₀.labels, Fin slots₀ → Set ↥(radialMomentBody (arity₀ i)))
    (U₁ : ∀ i : ↥E₁.labels, Fin slots₁ → Set ↥(radialMomentBody (arity₁ i)))
    (hU₀ : ∀ i j, IsOpen (U₀ i j) ∧ ENNReal.ofReal (reserve₀ : ℝ) ≤ radialMomentHaar (arity₀ i) (U₀ i j))
    (hU₁ : ∀ i j, IsOpen (U₁ i j) ∧ ENNReal.ofReal (reserve₁ : ℝ) ≤ radialMomentHaar (arity₁ i) (U₁ i j)) :
    let grid₀ : ↥E₀.labels → Type := fun i =>
      ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ i step₀
    let grid₁ : ↥E₁.labels → Type := fun i =>
      ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ i step₁
    let Sites₀ := Σ i : ↥E₀.labels, grid₀ i
    let Sites₁ := Σ i : ↥E₁.labels, grid₁ i
    let Bank₀ := Σ i : ↥E₀.labels, grid₀ i × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, grid₁ i × Fin slots₁
    let Key := Bank₀ ⊕ Bank₁
    let arityAt : Key → (Σ k : ℕ, Fin k → ℕ) := Sum.elim
      (fun a : Bank₀ => ⟨_, arity₀ a.1⟩) (fun b : Bank₁ => ⟨_, arity₁ b.1⟩)
    let Θ : Key → Type _ := fun a => ↥(radialMomentBody (arityAt a).2)
    let μ : ∀ a : Key, Measure (Θ a) := fun a => radialMomentHaar (arityAt a).2
    let roomCap₀ := materialClusterRoomPrice (n := n) M L
    let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
    let centers : Key → E n := Sum.elim
      (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
    let owner : Key → L := Sum.elim (fun a => owner₀ a.1.val) (fun b => owner₁ b.1.val)
    let reserve : ℝ≥0 := min reserve₀ reserve₁
    ∀ (origin : Key → L → E n) (halo : ℝ), 0 ≤ halo → halo ≤ w₀ →
    let parent := fun a : Key =>
      Finset.univ.filter (fun b : Key => dist (centers b) (origin a (owner b)) ≤ halo)
    ∀ (zone : Key → Finset Key), (∀ a, zone a ⊆ parent a) →
    let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
    let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
      (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
      (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
    let cap := ⌈bound₀ + bound₁⌉₊
    ∀ (basis : QuarticStratumTest Key → I → StrongDual ℝ (E n))
      (rows : QuarticStratumTest Key → I → S)
      (ratio : ∀ a, Θ a → ℝ)
      (freq : ∀ e : QuarticStratumTest Key, ∀ a, Θ a → StrongDual ℝ (E n))
      (wave : Key → ℝ) (fast : QuarticStratumTest Key → ℝ)
      (ordinary mixed : ℝ) (one two : ℝ≥0),
      (∀ e a, Measurable (freq e a)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ordinary) ≤ one) →
      (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
        let e : QuarticStratumTest Key := (some s, l)
        let m := quarticOccurrenceWord s l
        let c := fun i => (m i : ℝ) * (fast e / wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
          ((μ a).prod (μ b)).real {x : Θ a × Θ b |
            |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (shift + c a • freq e a x.1 + c b • freq e b x.2)).det| ≤ mixed} ≤ two) →
      Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
        ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
      ∃ (node₀ : ∀ v : Sites₀, Fin slots₀ → ↥(radialMomentBody (arity₀ v.1)))
        (node₁ : ∀ v : Sites₁, Fin slots₁ → ↥(radialMomentBody (arity₁ v.1))),
        (∀ v j, node₀ v j ∈ U₀ v.1 j) ∧
        (∀ v j, node₁ v j ∈ U₁ v.1 j) ∧
        let draw : ∀ a : Key, Θ a := Sum.rec (motive := fun k => Θ k)
          (fun a : Bank₀ => node₀ ⟨a.1, a.2.1⟩ a.2.2)
          (fun b : Bank₁ => node₁ ⟨b.1, b.2.1⟩ b.2.2)
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ordinary) ∧
        (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
          let e : QuarticStratumTest Key := (some s, l)
          let m := quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det|) ∧
        ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 →
          (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
          ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key, quarticOccurrenceWord s l = m ∧
            let e : QuarticStratumTest Key := (some s, l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
  classical
  intro grid₀ grid₁ Sites₀ Sites₁ Bank₀ Bank₁ Key arityAt Θ μ roomCap₀ roomBase₁ centers owner reserve
    origin halo haloNN haloSmall₀ parent zone hSub bound₀ bound₁ cap basis rows ratio freq wave fast
    ordinary mixed one two freqMeas ordPaid mixedPaid numeric
  have hResPos : 0 < reserve := lt_min pos₀ pos₁
  let windows : ∀ a : Key, Set (Θ a) := Sum.rec (motive := fun k => Set (Θ k))
    (fun a : Bank₀ => U₀ a.1 a.2.2)
    (fun b : Bank₁ => U₁ b.1 b.2.2)
  have hWinOpen (a : Key) : IsOpen (windows a) := by
    cases a with
    | inl a => exact (hU₀ a.1 a.2.2).1
    | inr b => exact (hU₁ b.1 b.2.2).1
  have hFloor (a : Key) : (reserve : ℝ≥0∞) ≤ μ a (windows a) := by
    cases a with
    | inl a =>
      have h0 : (reserve₀ : ℝ≥0∞) ≤ μ (.inl a) (windows (.inl a)) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using! (hU₀ a.1 a.2.2).2
      exact (ENNReal.coe_le_coe.mpr (min_le_left reserve₀ reserve₁)).trans h0
    | inr b =>
      have h1 : (reserve₁ : ℝ≥0∞) ≤ μ (.inr b) (windows (.inr b)) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using! (hU₁ b.1 b.2.2).2
      exact (ENNReal.coe_le_coe.mpr (min_le_right reserve₀ reserve₁)).trans h1
  have hPosMass (a : Key) : 0 < μ a (windows a) :=
    (show (0 : ℝ≥0∞) < reserve by exact_mod_cast hResPos).trans_le (hFloor a)
  letI (a : Key) : IsFiniteMeasure (μ a) := by
    letI (k : ℕ) : (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
      nativeMark_volume_haar k
    letI (j : Fin (arityAt a).1) :
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 ((arityAt a).2 j)))).IsAddHaarMeasure :=
      nativeRadialLaw_haar _
    exact (compactMaterialHaar_spec _ _ (radial_moment_body_geometry (arityAt a).2).1).1
  let law (a : Key) : Measure ↥(windows a) :=
    radialMomentStratumLaw (arityAt a).2 (windows a)
  letI (a : Key) : IsProbabilityMeasure (law a) :=
    radialMomentStratumLaw_probability (arityAt a).2 (windows a) (hWinOpen a) (hPosMass a)
  have hCapBound (a : Key) : (parent a).card ≤ cap := by
    let z₀ : Finset Bank₀ := Finset.univ.filter fun b => Sum.inl b ∈ parent a
    let z₁ : Finset Bank₁ := Finset.univ.filter fun b => Sum.inr b ∈ parent a
    let iL : Bank₀ ↪ Key := ⟨Sum.inl, Sum.inl_injective⟩
    let iR : Bank₁ ↪ Key := ⟨Sum.inr, Sum.inr_injective⟩
    have hEq : parent a = z₀.map iL ∪ z₁.map iR := by
      ext x
      cases x with
      | inl b => simp [z₀, iL, iR]
      | inr b => simp [z₁, iL, iR]
    have hDisj : Disjoint (z₀.map iL) (z₁.map iR) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      simp only [Finset.mem_map, iL, iR, Function.Embedding.coeFn_mk] at hxL hxR
      rcases hxL with ⟨b, _, rfl⟩
      rcases hxR with ⟨c, _, hc⟩
      cases hc
    have hCard0 : (z₀.card : ℝ) ≤ bound₀ := by
      have hz0Eq : z₀ = Finset.univ.filter (fun b : Bank₀ =>
          dist (physicalLatticeSite (step₀ : ℝ) b.2.1.2.val) (origin a (owner₀ b.1.val)) ≤ halo) := by
        ext b
        simp [z₀, parent, centers, owner]
      rw [hz0Eq]
      exact ReachedGaussianPartition.enlarged_cluster_grid_count (H := H₀) (owner := owner₀) (h := h₀) (site := site) (r := r₀) (tensor := tensor) (metric := metric)
        (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀ E₀ w₀ bumps₀ widths₀ sheets₀ slots₀ sheetBound₀
        step₀ (origin a) halo haloNN haloSmall₀
    have hCard1 : (z₁.card : ℝ) ≤ bound₁ := by
      have hz1Eq : z₁ = Finset.univ.filter (fun b : Bank₁ =>
          dist (physicalLatticeSite (step₁ : ℝ) b.2.1.2.val) (origin a (owner₁ b.1.val)) ≤ halo) := by
        ext b
        simp [z₁, parent, centers, owner]
      rw [hz1Eq]
      exact enlarged_cluster_grid_count_any_halo (Hh := H₁) (owner := owner₁) (h := h₁) (site := site) (r := r₁) (tensor := tensor) (metric := metric)
        (laws := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
        (bodies := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁ E₁ w₁ bumps₁ widths₁ sheets₁ slots₁ sheetBound₁
        step₁ (origin a) halo haloNN
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      ((parent a).card : ℝ) = (z₀.card : ℝ) + (z₁.card : ℝ) := by
        rw [hEq, Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_map, Nat.cast_add]
      _ ≤ bound₀ + bound₁ := add_le_add hCard0 hCard1
      _ ≤ (cap : ℝ) := Nat.le_ceil _
  let tests := registeredClusterTests zone
  let bad := fun e : QuarticStratumTest Key =>
    (fun x : (j : Fin 4) → ↥(windows (e.2 j)) => fun j => (x j).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e
        (fun a => toMeasurable (μ a) (spectralFailure (ratio a) ordinary))
  have hWithin : ∀ e ∈ tests, ∀ j k, e.2 k ∈ parent (e.2 j) := fun e he j k =>
    hSub _ ((Finset.mem_filter.mp he).2.1 j k)
  have prices := registered_quartic_test_prices Θ μ windows (fun a => (hWinOpen a).measurableSet)
    reserve hResPos hFloor tensor basis rows ratio freq wave fast ordinary mixed zone
    freqMeas one two ordPaid mixedPaid
  obtain ⟨pick, avoid⟩ := quartic_stratum_joint_avoidance (fun a : Key => ↥(windows a)) law
    tests parent hWithin cap hCapBound bad (fun e _ => prices.1 e)
    ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) prices.2 numeric
  let node₀ : ∀ v : Sites₀, Fin slots₀ → ↥(radialMomentBody (arity₀ v.1)) :=
    fun v j => (pick (.inl ⟨v.1, v.2, j⟩)).val
  let node₁ : ∀ v : Sites₁, Fin slots₁ → ↥(radialMomentBody (arity₁ v.1)) :=
    fun v j => (pick (.inr ⟨v.1, v.2, j⟩)).val
  refine ⟨node₀, node₁, fun v j => (pick (.inl ⟨v.1, v.2, j⟩)).property,
    fun v j => (pick (.inr ⟨v.1, v.2, j⟩)).property, ?_⟩
  intro draw
  have hSame (a : Key) : draw a = (pick a).val := by
    cases a with
    | inl a => rfl
    | inr b => rfl
  have hPassed (s : Fin 4 → Fin 3) (l : Fin 4 → Key) (tested : (some s, l) ∈ tests) :
      let e : QuarticStratumTest Key := (some s, l)
      let m := quarticOccurrenceWord s l
      mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
    intro e m
    apply lt_of_not_ge
    intro failure
    apply avoid e tested
    apply (registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ordinary mixed s l
      (fun a => (pick a).val)).mpr
    refine ⟨(Finset.mem_filter.mp tested).2.2, ?_⟩
    simpa only [hSame] using failure
  refine ⟨?_, hPassed, ?_⟩
  · intro a self failure
    let e : QuarticStratumTest Key := (none, fun _ => a)
    have tested : e ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fun _ _ => self), fun _ => rfl⟩
    exact avoid e tested ((subset_toMeasurable _ _) (by simpa only [hSame] using failure))
  · intro m multiple mass nearby
    obtain ⟨s, l, contained, eqn, _⟩ := registeredClusterTests_complete zone m multiple mass nearby
    exact ⟨s, l, eqn, by simpa only [eqn] using hPassed s l contained⟩


end OpenStrataJointLLL

end CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
