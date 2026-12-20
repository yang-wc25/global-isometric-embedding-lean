import CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
import CriticalEmbedding.Endpoint.GaussianGrowingTail
import CriticalEmbedding.Feedback.DivideNormalChart

/-!
# Weighted `c = c_pkt` Single-Letter Hermite Closure & Attenuated Band-0/Band-1 Receipts

Closes the `c = c_pkt` Schwartz-moment weighted single-letter Hermite pipeline cleanly on top of
`Neon2DelayedHermiteSlotSolver` (ZERO `Coefficients/` imports beyond what `Neon2DelayedHermiteSlotSolver`
already imports; ZERO modifications to verified Round 1–4 files):

1. **Section 1 — `GaussianPrimary.envelope` Schwartz Decay & Pointwise Attenuated Primary Jets**:
   - `gaussianPrimaryEnvelopeSchwartz` & `gaussian_primary_envelope_decay`: arbitrary polynomial
     moment decay `(1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l GaussianPrimary.envelope y‖ ≤ C`.
   - `gaussian_envelope_poly_smul_forcingJet_at_point` & `gaussian_envelope_offset_poly_smul_forcingJet_at_point`:
     discharges `(1 + dist z c / d) ^ (-P)` pointwise attenuated `ForcingJet` bounds for Gaussian
     primary packets `U` (Band 0) and `P` (Band 1) even with polynomial transport amplitudes!
2. **Section 2 — Weighted Folded-Source Seed & Finite Delayed Hermite Iteration**:
   - `exists_seed_from_weighted_folded_rows`: given pointwise `(1 + dist x c / d_key) ^ (-P_ord)`
     attenuated folded-source jets at `{x}` and `d_key ≤ C_du * u`, cancels `‖Y‖ ^ p` identically
     to produce `RegisteredFineReading rect tests seed (C_seed_w * M_w)` with **ZERO `h ^ (-2 * η)`
     loss**, **ZERO `hmoment`**, and **ZERO `hbeta_eta`**!
   - `exists_finite_delayed_hermite_iteration_weighted`: connects `exists_seed_from_weighted_folded_rows`
     to `exists_single_step_hermite_solver` at arbitrary `G_ord` (covering both `grade_hi + 3` AND
     downstream attenuation moment `P_out`!).
3. **Section 3 — Pointwise Attenuated `SlowPair` (`U_z := O ∩ ball z (min (u/2) (d_key/2))`)**:
   - `homogeneous_edge_slowPair_attenuated_at_point`: uses `CovectorJets.registered_fine_covector_jets`
     at moment `P_out` on `U_z` to extract `(4 : ℝ) ^ P_out / (1 + dist z c / u) ^ P_out` decay
     on the **same** placed homogeneous fields `(U, V)`!
   - `forced_normal_zero_covector_slowPair_attenuated_at_point` & `driven_terminal_sum_slowPair_raw_attenuated`:
     produces `(6 : ℝ) ^ P_out / (1 + dist z c / d_key) ^ P_out` attenuated `SlowPair` for the
     **same** total mode `posMode` at every `z ∈ O`!
4. **Section 4 — Unified `c = c_pkt` Weighted Nested Gates & Master Single-Letter Closure**:
   - `slot_nested_gates_and_clock_weighted`: uses `w_g := 4 * R_supp * d₀` (`ρ := h ^ par.β`),
     giving `bχ ≤ 8 * R_supp * d₀ * h ^ (-par.β)`, plateau covering `closedBall c (R_supp * d₀ * h ^ (-par.β))`,
     and `(u / R_ann) ^ M_ann ≤ h ^ (7 * e / 5120)` for **BOTH Band-0 AND Stage-2 Band-1**
     with **ZERO `d₁`-subpartition needed**!
   - `WeightedRawDrivenOwnerSolve` & `raw_driven_weighted_ownerSolve_of_room_and_folded_source` (`i : Fin 3`):
     instantiates `RawDrivenOwnerSolve` + `pointwiseSlowEnvelope` across ALL 3 stages and BOTH bands.
   - `weighted_driven_harmonic_complete_split_package`: feeds `EnlargedDrivenStage` directly for
     ALL 3 stages & BOTH bands (`C_sub = 1, sub_exp = 0`).
   - `weighted_driven_enlarged_band0_attenuated_receipts`: matches `EnlargedBand0AttenuatedHarmonicReceipts`
     definitionally at arbitrary `J_target ≤ grade_hi + 2` and `P_out`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical ComplexConjugate

universe uM uHost

namespace CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.NewBatch08
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: `GaussianPrimary.envelope` Schwartz Decay & Attenuated Primary Jets -/

section GaussianEnvelopeDecay

/-- The isotropic Gaussian envelope `y ↦ exp(-(1/2) * ‖y‖^2)` as a `SchwartzMap (E n) ℝ`. -/
def gaussianPrimaryEnvelopeSchwartz (n : ℕ) : SchwartzMap (CriticalEmbedding.E n) ℝ :=
  GaussianPrimary.polynomialGaussian
    (fun _ : CriticalEmbedding.E n ↦ (1 : ℝ))
    (fun y : CriticalEmbedding.E n ↦ (1 / 2 : ℝ) * inner ℝ y y)
    (Function.HasTemperateGrowth.const (1 : ℝ))
    ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul
      ((innerSL ℝ).bilinear_hasTemperateGrowth
        (ContinuousLinearMap.id ℝ (CriticalEmbedding.E n)).hasTemperateGrowth
        (ContinuousLinearMap.id ℝ (CriticalEmbedding.E n)).hasTemperateGrowth))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y ↦ by rw [real_inner_self_eq_norm_sq])

theorem gaussianPrimaryEnvelopeSchwartz_apply (n : ℕ) (y : CriticalEmbedding.E n) :
    gaussianPrimaryEnvelopeSchwartz n y = GaussianPrimary.envelope y := by
  change (1 : ℝ) * Real.exp (-((1 / 2 : ℝ) * inner ℝ y y)) = Real.exp ((-(1 / 2 : ℝ)) * ‖y‖ ^ 2)
  rw [one_mul, real_inner_self_eq_norm_sq]
  congr 1
  ring

/-- Arbitrary polynomial-moment decay `(1 + ‖y‖) ^ P` of all derivatives `l ≤ L` of
`GaussianPrimary.envelope` on `E n`. -/
theorem gaussian_primary_envelope_decay (n P L : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ l ≤ L, ∀ y : CriticalEmbedding.E n,
        (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l (GaussianPrimary.envelope (n := n)) y‖ ≤ C := by
  let g : SchwartzMap (CriticalEmbedding.E n) ℝ := gaussianPrimaryEnvelopeSchwartz n
  have hg_eq : (g : CriticalEmbedding.E n → ℝ) = GaussianPrimary.envelope :=
    funext (gaussianPrimaryEnvelopeSchwartz_apply n)
  let C : ℝ := 1 + (2 : ℝ) ^ P *
    ∑ l ∈ Finset.range (L + 1), (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (L + 1),
      (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g) :=
    Finset.sum_nonneg fun l _ ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun l hl y ↦ ?_⟩
  have h1p : (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) := by
    by_cases hy : ‖y‖ ≤ 1
    · calc
        (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) P)) (by positivity)
    · push Not at hy
      calc
        (1 + ‖y‖) ^ P ≤ (2 * ‖y‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * ‖y‖ ^ P := mul_pow 2 ‖y‖ P
        _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h0 : ‖iteratedFDeriv ℝ l (g : CriticalEmbedding.E n → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ 0 l g := by
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 l g y
  have hP : ‖y‖ ^ P * ‖iteratedFDeriv ℝ l (g : CriticalEmbedding.E n → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ P l g :=
    SchwartzMap.le_seminorm ℝ P l g y
  have hmem : l ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  have hle_sum : SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g ≤
      ∑ j ∈ Finset.range (L + 1), (SchwartzMap.seminorm ℝ 0 j g + SchwartzMap.seminorm ℝ P j g) :=
    Finset.single_le_sum (fun j _ ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hmem
  rw [← hg_eq]
  calc
    (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l (g : CriticalEmbedding.E n → ℝ) y‖
        ≤ ((2 : ℝ) ^ P * (1 + ‖y‖ ^ P)) * ‖iteratedFDeriv ℝ l (g : CriticalEmbedding.E n → ℝ) y‖ :=
          mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
    _ = (2 : ℝ) ^ P * (‖iteratedFDeriv ℝ l (g : CriticalEmbedding.E n → ℝ) y‖ +
          ‖y‖ ^ P * ‖iteratedFDeriv ℝ l (g : CriticalEmbedding.E n → ℝ) y‖) := by ring
    _ ≤ (2 : ℝ) ^ P * (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hP) (by positivity)
    _ ≤ (2 : ℝ) ^ P * ∑ j ∈ Finset.range (L + 1),
          (SchwartzMap.seminorm ℝ 0 j g + SchwartzMap.seminorm ℝ P j g) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
    _ ≤ C := by dsimp only [C]; linarith

/-- Pointwise `(1 + ‖y‖) ^ (-P)` attenuated `ForcingJet` at `{y}` for `GaussianPrimary.envelope • f`
when `f` has polynomial derivative growth `(1 + ‖y‖) ^ D_deg`. -/
theorem gaussian_envelope_poly_smul_forcingJet_at_point (n P D_deg L : ℕ) :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {U : Set (CriticalEmbedding.E n)} (_opU : IsOpen U) {y : CriticalEmbedding.E n} (_hy : y ∈ U)
        {f : CriticalEmbedding.E n → V} (_hf_sm : ContDiffOn ℝ ∞ f U)
        {C_f : ℝ} (_hCf0 : 0 ≤ C_f)
        (_hf : ∀ k ≤ L, ‖iteratedFDeriv ℝ k f y‖ ≤ C_f * (1 + ‖y‖) ^ D_deg),
        ForcingJet L ⟨1, one_pos⟩ U {y} (fun t ↦ GaussianPrimary.envelope t • f t)
          (C_dec * C_f / (1 + ‖y‖) ^ P) := by
  obtain ⟨C_e, hCe_pos, hCe⟩ := gaussian_primary_envelope_decay n (P + D_deg) L
  refine ⟨(2 : ℝ) ^ L * C_e, by positivity, ?_⟩
  intro V _ _ U opU y hy f hf_sm C_f hCf0 hf
  have h1y_pos : 0 < 1 + ‖y‖ := by positivity
  have hEnv : ForcingJet L ⟨1, one_pos⟩ U {y} (GaussianPrimary.envelope (n := n))
      (C_e / (1 + ‖y‖) ^ (P + D_deg)) := by
    refine ⟨GaussianPrimary.envelope_smooth.contDiffOn,
      GaussianPrimary.envelope_smooth.contDiffOn.of_le (by simp), by positivity, ?_⟩
    intro k hk x hx
    rw [mem_singleton_iff.mp hx, one_pow, one_mul]
    exact (le_div_iff₀ (pow_pos h1y_pos (P + D_deg))).mpr
      ((mul_comm _ _).trans_le (hCe k hk y))
  have hfJet : ForcingJet L ⟨1, one_pos⟩ U {y} f (C_f * (1 + ‖y‖) ^ D_deg) := by
    refine ⟨hf_sm, hf_sm.of_le (by simp), by positivity, ?_⟩
    intro k hk x hx
    rw [mem_singleton_iff.mp hx, one_pow, one_mul]
    exact hf k hk
  have hprod := ForcingJet.product opU (singleton_subset_iff.mpr hy) hEnv hfJet
  refine hprod.increase (le_of_eq ?_)
  rw [pow_add]
  have h1 : (1 + ‖y‖) ^ P ≠ 0 := (pow_pos h1y_pos P).ne'
  have h2 : (1 + ‖y‖) ^ D_deg ≠ 0 := (pow_pos h1y_pos D_deg).ne'
  field_simp [h1, h2]

/-- Physical-scale (`offset c d x = d⁻¹ • (x - c)`) pointwise `(1 + dist z c / d) ^ (-P)`
attenuated `ForcingJet` at `{z}` for `x ↦ GaussianPrimary.envelope (offset c d x) • f (offset c d x)`. -/
theorem gaussian_envelope_offset_poly_smul_forcingJet_at_point (n P D_deg L : ℕ) :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (c : CriticalEmbedding.E n) (d : Pos)
        {O : Set (CriticalEmbedding.E n)} (_opO : IsOpen O) {z : CriticalEmbedding.E n} (_hz : z ∈ O)
        {f : CriticalEmbedding.E n → V} (_hf_sm : ContDiff ℝ ∞ f)
        {C_f : ℝ} (_hCf0 : 0 ≤ C_f)
        (_hf : ∀ k ≤ L,
          ‖iteratedFDeriv ℝ k f (GaussianPrimary.offset c (d : ℝ) z)‖ ≤
            C_f * (1 + ‖GaussianPrimary.offset c (d : ℝ) z‖) ^ D_deg),
        ForcingJet L d O {z}
          (fun x ↦ GaussianPrimary.envelope (GaussianPrimary.offset c (d : ℝ) x) •
            f (GaussianPrimary.offset c (d : ℝ) x))
          (C_dec * C_f / (1 + dist z c / (d : ℝ)) ^ P) := by
  obtain ⟨C_dec, hCdec_pos, hunit⟩ := gaussian_envelope_poly_smul_forcingJet_at_point n P D_deg L
  refine ⟨C_dec, hCdec_pos, ?_⟩
  intro V _ _ c d O opO z hz f hf_sm C_f hCf0 hf
  let y₀ : CriticalEmbedding.E n := GaussianPrimary.offset c (d : ℝ) z
  let g : CriticalEmbedding.E n → V := fun t ↦ GaussianPrimary.envelope t • f t
  have hg_sm : ContDiff ℝ ∞ g := GaussianPrimary.envelope_smooth.smul hf_sm
  let G_phys : CriticalEmbedding.E n → V := fun x ↦ g (GaussianPrimary.offset c (d : ℝ) x)
  have hG_sm : ContDiff ℝ ∞ G_phys :=
    hg_sm.comp ((contDiff_id.sub contDiff_const).const_smul (d : ℝ)⁻¹)
  have hback : c + (d : ℝ) • y₀ = z := by
    dsimp only [y₀, GaussianPrimary.offset]
    rw [smul_inv_smul₀ d.property.ne', add_comm, sub_add_cancel]
  have hcomp_eq : (fun w : CriticalEmbedding.E n ↦ G_phys (c + (d : ℝ) • w)) = g := by
    funext w
    dsimp only [G_phys]
    rw [GaussianPrimary.offset_centered d.property.ne' c w]
  have hnorm_y₀ : ‖y₀‖ = dist z c / (d : ℝ) := by
    dsimp only [y₀, GaussianPrimary.offset]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le), ← dist_eq_norm, div_eq_inv_mul]
  have hjet_g := hunit isOpen_univ (mem_univ y₀) hf_sm.contDiffOn hCf0 hf
  rw [hnorm_y₀] at hjet_g
  refine ⟨hG_sm.contDiffOn, hG_sm.contDiffOn.of_le (by simp), hjet_g.budget.2.1, ?_⟩
  intro k hk x hx
  rw [mem_singleton_iff.mp hx]
  have hdil := local_dilatedJet (n := n) isOpen_univ G_phys hG_sm.contDiffOn c (d : ℝ) d.property.le k y₀ (mem_univ _)
  rw [hcomp_eq, hback] at hdil
  rw [← hdil]
  simpa only [one_pow, one_mul] using hjet_g.budget.2.2 k hk y₀ (mem_singleton _)

end GaussianEnvelopeDecay

/-! ## Section 2: Weighted Folded-Source Seed & Finite Delayed Hermite Iteration -/

section WeightedHermiteIteration

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "Stress0" => StressCoordinateModel n
local notation "qDim" => criticalDim n - n

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- **Weighted Seed Construction (`exists_seed_from_weighted_folded_rows`)**:
Given pointwise `(1 + dist x c / d_key) ^ (-P_ord)` attenuated folded-source jets at every
`x ∈ tsupport mask` and `(d_key : ℝ) ≤ C_du * (u : ℝ)` (`1 ≤ C_du`, e.g. `√2`), cancels `‖Y‖ ^ p`
identically and produces `RegisteredFineReading rect tests seed (C_seed_w * M_w)` with:
- **ZERO `h ^ (-2 * η)` loss**,
- **ZERO `hmoment` radius hypothesis**,
- **ZERO `hbeta_eta` constraint**! -/
theorem exists_seed_from_weighted_folded_rows
    (B_row I_row C_du : ℝ) (hCdu1 : 1 ≤ C_du)
    (rect : Finset (ℕ × ℕ)) :
    let P_ord := rect.sup Prod.fst
    let L_ord := rect.sup Prod.snd
    ∃ C_seed_w : ℝ, 0 ≤ C_seed_w ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc),
        N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n) →
        ∀ (c : X), c ∈ P.window →
        ∀ {ord : ℕ} {t_row : ℝ}, L_ord ≤ ord →
        PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row →
        ∀ (b u d_key : Pos), (b : ℝ) ≤ 2 * t_row → (b : ℝ) ≤ 1 → (u : ℝ) ≤ b →
        (d_key : ℝ) ≤ C_du * (u : ℝ) →
        ∀ {R_ball : ℝ}, closedBall c R_ball ⊆ P.window ∩ chart.target →
        ∀ {O_dom : Set X}, IsOpen O_dom → O_dom ⊆ P.window ∩ chart.target →
        ∀ (mask : X → ℝ), tsupport mask ⊆ closedBall c R_ball →
        tsupport mask ⊆ O_dom →
        ∀ (R_row I_row_f : X → StrongDual ℝ Stress0),
        ContDiffOn ℝ ∞ R_row (P.window ∩ chart.target) →
        ContDiffOn ℝ ∞ I_row_f (P.window ∩ chart.target) →
        (∀ x, mask x = 0 → R_row x = 0 ∧ I_row_f x = 0) →
        ∀ {M_w : ℝ}, 0 ≤ M_w →
        (∀ x ∈ tsupport mask,
          ForcingJet L_ord u O_dom {x} R_row (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_ord)) →
        (∀ x ∈ tsupport mask,
          ForcingJet L_ord u O_dom {x} I_row_f (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_ord)) →
        ∀ (tests : Fin 2 → (N₁.row c).ker),
        ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
          (∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            seed y q = ((R_row x kv : ℂ) + Complex.I * (I_row_f x kv : ℂ)) / 2) ∧
          (∀ y, mask (c + (u : ℝ) • y) = 0 → seed y = 0) ∧
          RegisteredFineReading rect tests seed (C_seed_w * M_w) := by
  classical
  intro P_ord L_ord
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hmet_pos I_row B_row L_ord
  have hCdu0 : 0 ≤ C_du := zero_le_one.trans hCdu1
  let C_seed_w : ℝ := max 1 (n : ℝ) * (C_du ^ P_ord * ((2 : ℝ) ^ L_ord * C_proj))
  refine ⟨C_seed_w, by positivity, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P hmet c hc ord t_row hord paid b u d_key hfit hb1 hub hdu
    R_ball hball O_dom opO hO_sub mask hmask_supp hmask_O R_row I_row_f hRsm hIsm hmaskZero
    M_w hM0 hRjet_pt hIjet_pt tests
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R_ball ⊆ P.window := hball.trans inter_subset_left
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, met, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hmet_pos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  have hfinrank_K : Module.finrank ℝ (N₁.row c).ker = n := by
    have h1 := (P.slotKerEquiv c hc).toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    linarith
  obtain ⟨_, hder_w, _⟩ := paid.2 b hfit (closedBall c R_ball) hKwin
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ L_ord → ∀ z ∈ closedBall c R_ball,
      (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i N₁.row z‖ ≤ B_row := by
    intro i hi1 hiL z hz
    cases i with
    | zero => omega
    | succ m =>
      have hm : m ≤ ord := by omega
      have hd := hder_w.2 m hm z hz
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (mul_nonneg (pow_nonneg b.property.le m) (norm_nonneg _)) zero_le_one
        _ = B_row := one_mul _
  have hinv_row : ∀ z ∈ closedBall c R_ball, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (N₁.row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row := by
    intro z hz
    refine ⟨metricRowRightInverse met (N₁.row z), ?_, (paid.1 z (hKwin hz)).2.2.1⟩
    exact ContinuousLinearMap.ext fun w ↦ (paid.1 z (hKwin hz)).2.1 w
  have hproj_jet_b : ForcingJet L_ord b Ω (closedBall c R_ball) proj C_proj :=
    hproj_fee b Ω (closedBall c R_ball) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos hinv_row
  let evalSeed : (N₁.row c).ker → X → ℂ := fun q y ↦
    let x := c + (u : ℝ) • y
    ((R_row x (proj x q.val) : ℂ) + Complex.I * (I_row_f x (proj x q.val) : ℂ)) / 2
  have hlin_add (q₁ q₂ : (N₁.row c).ker) (y : X) : evalSeed (q₁ + q₂) y = evalSeed q₁ y + evalSeed q₂ y := by
    simp only [evalSeed, Submodule.coe_add, map_add, Complex.ofReal_add]; ring
  have hlin_smul (a : ℝ) (q : (N₁.row c).ker) (y : X) : evalSeed (a • q) y = (a : ℂ) * evalSeed q y := by
    simp only [evalSeed, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul]; ring
  have hzero_off (q : (N₁.row c).ker) (y : X) (hy : c + (u : ℝ) • y ∉ tsupport mask) :
      evalSeed q =ᶠ[𝓝 y] 0 := by
    have hop : IsOpen (tsupport mask)ᶜ := (isClosed_tsupport mask).isOpen_compl
    filter_upwards [((continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt).preimage_mem_nhds
      (hop.mem_nhds hy)] with z hz
    have hm0 : mask (c + (u : ℝ) • z) = 0 := image_eq_zero_of_notMem_tsupport hz
    obtain ⟨h1, h2⟩ := hmaskZero _ hm0
    simp [evalSeed, h1, h2]
  have hsm_eval (q : (N₁.row c).ker) : ContDiff ℝ ∞ (evalSeed q) := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : c + (u : ℝ) • y ∈ Ω
    · have haff : ContDiffAt ℝ ∞ (fun z : X ↦ c + (u : ℝ) • z) y :=
        contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ))
      have hpr0 : ContDiffAt ℝ ∞ (fun x : X ↦ proj x q.val) (c + (u : ℝ) • y) :=
        (hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply (contDiffAt_const (c := q.val))
      have hpr : ContDiffAt ℝ ∞ (fun z : X ↦ proj (c + (u : ℝ) • z) q.val) y :=
        ContDiffAt.comp (g := fun x : X ↦ proj x q.val) (f := fun z : X ↦ c + (u : ℝ) • z) y hpr0 haff
      have hR' := Complex.ofRealCLM.contDiff.contDiffAt.comp y
        (((hRsm.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff).clm_apply hpr)
      have hI' := Complex.ofRealCLM.contDiff.contDiffAt.comp y
        (((hIsm.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff).clm_apply hpr)
      exact (hR'.add (contDiffAt_const.mul hI')).div_const 2
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero_off q y fun h ↦ hy (hball (hmask_supp h)))
  let S_comp : Set X := (fun y ↦ c + (u : ℝ) • y) ⁻¹' closedBall c R_ball
  have hcompS : IsCompact S_comp := by
    have hpre : S_comp = closedBall (0 : X) (R_ball / (u : ℝ)) := by
      ext y
      simp only [S_comp, Set.mem_preimage, mem_closedBall, dist_self_add_left, dist_zero_right,
        norm_smul, Real.norm_of_nonneg u.property.le]
      rw [le_div_iff₀ u.property, mul_comm]
    rw [hpre]
    exact isCompact_closedBall (0 : X) (R_ball / (u : ℝ))
  have hsupp_eval (q : (N₁.row c).ker) : tsupport (evalSeed q) ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy; by_contra hout
    exact hy (hzero_off q y fun hm ↦ hout (hmask_supp hm)).eq_of_nhds
  obtain ⟨seed, hseedEq, _, hseedRead⟩ :=
    schwartz_and_reading_of_kernel_eval evalSeed hlin_add hlin_smul hsm_eval hcompS hsupp_eval
  have hseedEq' : ∀ y (q : (N₁.row c).ker),
      seed y q = ((R_row (c + (u : ℝ) • y) (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
        Complex.I * (I_row_f (c + (u : ℝ) • y) (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ)) / 2 := by
    intro y q; rw [hseedEq y q]; simp only [evalSeed, hproj_eq]
  have hseedZero : ∀ y, mask (c + (u : ℝ) • y) = 0 → seed y = 0 := by
    intro y hy; ext q; rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hmaskZero _ hy
    simp [evalSeed, h1, h2]
  let M_eval : ℝ := C_du ^ P_ord * ((2 : ℝ) ^ L_ord * C_proj) * M_w
  have hread := hseedRead rect tests M_eval (by positivity) (by
    intro q z hz Y
    let x₀ : X := c + (u : ℝ) • Y
    by_cases hit : x₀ ∈ tsupport mask
    · have hY_O : x₀ ∈ O_dom := hmask_O hit
      have hY_sing : ({x₀} : Set X) ⊆ O_dom := singleton_subset_iff.mpr hY_O
      have hp : z.1 ≤ P_ord := Finset.le_sup (f := Prod.fst) hz
      have hl : z.2 ≤ L_ord := Finset.le_sup (f := Prod.snd) hz
      let w_att : ℝ := 1 + dist x₀ c / (d_key : ℝ)
      have hw1 : 1 ≤ w_att := le_add_of_nonneg_right (div_nonneg dist_nonneg d_key.property.le)
      have hw_pos : 0 < w_att := zero_lt_one.trans_le hw1
      have hdist_eq : dist x₀ c = (u : ℝ) * ‖Y‖ := by
        dsimp only [x₀]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.property.le]
      have hY_le_w : ‖Y‖ ≤ C_du * w_att := by
        have h1 : ‖Y‖ = ((d_key : ℝ) / (u : ℝ)) * (dist x₀ c / (d_key : ℝ)) := by
          rw [hdist_eq]; field_simp [u.property.ne', d_key.property.ne']
        have h2 : (d_key : ℝ) / (u : ℝ) ≤ C_du := (div_le_iff₀ u.property).mpr hdu
        calc
          ‖Y‖ = ((d_key : ℝ) / (u : ℝ)) * (dist x₀ c / (d_key : ℝ)) := h1
          _ ≤ C_du * (dist x₀ c / (d_key : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (div_nonneg dist_nonneg d_key.property.le)
          _ ≤ C_du * w_att := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hCdu0
      have hYp : ‖Y‖ ^ z.1 ≤ C_du ^ P_ord * w_att ^ P_ord := by
        calc
          ‖Y‖ ^ z.1 ≤ (C_du * w_att) ^ z.1 := pow_le_pow_left₀ (norm_nonneg _) hY_le_w z.1
          _ = C_du ^ z.1 * w_att ^ z.1 := mul_pow C_du w_att z.1
          _ ≤ C_du ^ P_ord * w_att ^ P_ord :=
              mul_le_mul (pow_le_pow_right₀ hCdu1 hp) (pow_le_pow_right₀ hw1 hp)
                (pow_nonneg hw_pos.le _) (pow_nonneg hCdu0 _)
      have hproj_u : ForcingJet L_ord u O_dom {x₀} proj C_proj := by
        simpa only [max_eq_left ((div_le_one b.property).mpr hub), one_pow, one_mul] using
          hproj_jet_b.change_width (v := u) le_rfl hO_sub (singleton_subset_iff.mpr (hmask_supp hit))
      have hproj_q : ForcingJet L_ord u O_dom {x₀} (fun x ↦ proj x q.val) (C_proj * ‖q.val‖) := by
        have hev := ForcingJet.linear opO hY_sing (ContinuousLinearMap.apply ℝ Stress0 q.val) hproj_u
        refine hev.increase ?_
        have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q.val‖ ≤ ‖q.val‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
            (T.le_opNorm q.val).trans_eq (mul_comm _ _)
        rw [mul_comm C_proj]; exact mul_le_mul_of_nonneg_right hn hCp0
      have hR_eval := ForcingJet.bilinear opO hY_sing (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
        ContinuousLinearMap.norm_id_le (hRjet_pt x₀ hit) hproj_q
      have hI_eval := ForcingJet.bilinear opO hY_sing (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
        ContinuousLinearMap.norm_id_le (hIjet_pt x₀ hit) hproj_q
      let F_x := fun x : X ↦ ((R_row x (proj x q.val) : ℂ) + Complex.I * (I_row_f x (proj x q.val) : ℂ)) / 2
      have hF_jet : ForcingJet L_ord u O_dom {x₀} F_x
          ((2 : ℝ) ^ L_ord * C_proj * (M_w / w_att ^ P_ord) * ‖q.val‖) := by
        have h1 := (ForcingJet.linear opO hY_sing Complex.ofRealCLM hR_eval).increase
          (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp))
        have h2 := (ForcingJet.linear opO hY_sing (Complex.I • Complex.ofRealCLM) hI_eval).increase
          (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
            change ‖Complex.I * (t : ℂ)‖ ≤ 1 * ‖t‖
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, one_mul]))
        have hsum := ForcingJet.add opO hY_sing h1 h2
        have hdiv := ForcingJet.linear opO hY_sing (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) hsum
        have hdn : ‖(((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)‖ ≤ 1 / 2 := by
          apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
          intro w; change ‖(((1 / 2 : ℝ) : ℂ)) * w‖ ≤ (1 / 2 : ℝ) * ‖w‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        refine ForcingJet.congr opO hY_sing (hdiv.increase ?_) (fun x _ ↦ by simp [F_x, div_eq_inv_mul])
        calc
          ‖(((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)‖ *
              ((2 : ℝ) ^ L_ord * (M_w / w_att ^ P_ord) * (C_proj * ‖q.val‖) +
               (2 : ℝ) ^ L_ord * (M_w / w_att ^ P_ord) * (C_proj * ‖q.val‖))
            ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ L_ord * (M_w / w_att ^ P_ord) * (C_proj * ‖q.val‖) +
               (2 : ℝ) ^ L_ord * (M_w / w_att ^ P_ord) * (C_proj * ‖q.val‖)) :=
              mul_le_mul_of_nonneg_right hdn (by positivity)
          _ = (2 : ℝ) ^ L_ord * C_proj * (M_w / w_att ^ P_ord) * ‖q.val‖ := by ring
      have hev_eq : evalSeed q = fun w ↦ F_x (c + (u : ℝ) • w) := rfl
      rw [hev_eq, local_dilatedJet opO F_x hF_jet.smooth c u u.property.le z.2 Y hY_O]
      have hd_bd := hF_jet.budget.2.2 z.2 hl x₀ (mem_singleton _)
      have hwp_ne : w_att ^ P_ord ≠ 0 := (pow_pos hw_pos P_ord).ne'
      calc
        ‖Y‖ ^ z.1 * ((u : ℝ) ^ z.2 * ‖iteratedFDeriv ℝ z.2 F_x x₀‖)
          ≤ (C_du ^ P_ord * w_att ^ P_ord) * ((2 : ℝ) ^ L_ord * C_proj * (M_w / w_att ^ P_ord) * ‖q.val‖) :=
            mul_le_mul hYp hd_bd (mul_nonneg (pow_nonneg u.property.le _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hCdu0 _) (pow_nonneg hw_pos.le _))
        _ = M_eval * ‖q.val‖ := by
            dsimp only [M_eval]; field_simp [hwp_ne]
    · rw [((hzero_off q Y hit).iteratedFDeriv ℝ z.2).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      positivity)
  rw [hfinrank_K] at hread
  refine ⟨seed, hseedEq', hseedZero, hread.increase (le_of_eq ?_)⟩
  dsimp only [M_eval, C_seed_w]; ring

omit [BoundarylessManifold IM M] [CompactSpace M] in
/-- **Weighted Finite Delayed Hermite Iteration (`exists_finite_delayed_hermite_iteration_weighted`)**:
Connects `exists_seed_from_weighted_folded_rows` (at `C_du = √2`) with `exists_single_step_hermite_solver`,
eliminating `hmoment` and `hbeta_eta` completely! -/
theorem exists_finite_delayed_hermite_iteration_weighted
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (stage depth N_ord M_ann G_ord : ℕ) (hdepth : 2 ≤ depth)
    (hN7 : 7 ≤ N_ord) (hMN : M_ann ≤ N_ord) (hG1 : 1 ≤ G_ord)
    (floor cap B_row I_row freq Bβ cG G₀ Cχ B_gram B_comp B_left C_ratio : ℝ)
    (hfloor : 0 < floor) (hcap : 0 ≤ cap)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrat0 : 0 ≤ C_ratio) :
    let dbl := exists_slot_double_rows_rectangle.{uM, uHost} (n := n) (M := M) (qFrame := qDim) (Vg := Stress0)
      floor cap hfloor hcap
    let grid : ℕ → ℕ → Finset (ℕ × ℕ) := dbl.choose
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let P_ord := (rect ⟨2, by omega⟩).sup Prod.fst
    let L_ord := (rect ⟨2, by omega⟩).sup Prod.snd
    ∃ (cost_d feed_d : Fin (depth + 1) → ℝ) (C_prof_max : ℝ),
      (∀ m, 0 ≤ cost_d m) ∧ (∀ m, 0 ≤ feed_d m) ∧ 0 ≤ C_prof_max ∧
      ∀ (par : PhysicalFeedbackParameters n stage)
        {Host : Type uHost} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc),
        N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n) → N₁.stress = j_st →
        ∀ (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
          (t : body (P.sheet j_slot) (P.arity j_slot))
          {h : ℝ}, 0 < h → h ≤ 1 →
        SlotInverseConditioning P j_slot c hc t (h ^ par.η) floor cap B_gram B_comp B_left →
        ∀ {ord : ℕ} {t_row : ℝ}, hgrade 0 + 1 ≤ ord →
        PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row →
        ∀ (b bχ u d_key R_ann : Pos), (b : ℝ) ≤ 2 * t_row → (b : ℝ) ≤ 1 →
        (u : ℝ) ≤ b → (u : ℝ) ≤ bχ → (u : ℝ) ≤ 1 →
        (d_key : ℝ) ≤ Real.sqrt 2 * (u : ℝ) →
        (u : ℝ) / (b : ℝ) ≤ C_ratio * h ^ (7 * (blockExponent stage / 5120)) →
        ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ C_ratio * h ^ (7 * (blockExponent stage / 5120)) →
        ∀ {R_ball Δ R₀ R_B F₀ E₀ : ℝ}, closedBall c R_ball ⊆ P.window ∩ chart.target →
        PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R_ball) b Δ (hgrade 0 + 1) cG G₀ R₀ R_B F₀ E₀ →
        ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq →
        ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ →
        ∀ (gate : ℕ → X → ℝ),
        (∀ m, ContDiff ℝ ∞ (gate m)) →
        (∀ m, HasCompactSupport (gate m)) →
        (∀ m, tsupport (gate m) ⊆ closedBall c R_ball) →
        (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) →
        (∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ) →
        (∀ m : Fin (depth + 1), ∀ x ∈ tsupport (fderiv ℝ (gate m.val)), (R_ann : ℝ) ≤ dist x c) →
        ∀ {O_dom : Set X}, IsOpen O_dom → O_dom ⊆ P.window ∩ chart.target →
        ∀ (mask : X → ℝ), tsupport mask ⊆ closedBall c R_ball →
        tsupport mask ⊆ O_dom →
        (∀ m, ∀ x ∈ tsupport mask, gate m x = 1) →
        ∀ (R_row I_row_f : X → StrongDual ℝ Stress0),
        ContDiffOn ℝ ∞ R_row (P.window ∩ chart.target) →
        ContDiffOn ℝ ∞ I_row_f (P.window ∩ chart.target) →
        (∀ x, mask x = 0 → R_row x = 0 ∧ I_row_f x = 0) →
        ∀ {M_w : ℝ}, 0 ≤ M_w →
        (∀ x ∈ tsupport mask,
          ForcingJet L_ord u O_dom {x} R_row (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_ord)) →
        (∀ x ∈ tsupport mask,
          ForcingJet L_ord u O_dom {x} I_row_f (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_ord)) →
        ∀ {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ), 0 < k_harm →
        ∀ (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X),
        (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key →
        (∀ x ∈ closedBall c R_ball, φ l_key =ᶠ[𝓝 x] fun z ↦
          (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph)) →
        let field := P.original j_slot
        let pt := (c, field.offset c + P.samplingRadius • t.val)
        let phys := field.angular.physical pt (field.inside c hc t)
        let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
        let G_map := F₁ ∘ (chart.symm : X → M)
        let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
        let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
        let feed_M := fun m : Fin (depth + 1) ↦ feed_d m * M_w
        let unit_M := registeredTerminalDrive cost_d feed_M
        ∃ (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (A B : Fin (depth + 1) → SchwartzMap X ℂ)
          (a_cov b_cov : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X)),
          let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
          seed = ∑ m ∈ Finset.range (depth + 1), inc m ∧
          balance 0 = 0 ∧
          inc (depth - 1) = 0 ∧
          inc depth = 0 ∧
          (∀ y (q : (N₁.row c).ker), seed y q =
            ((R_row (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) : ℂ) +
              Complex.I * (I_row_f (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) : ℂ)) / 2) ∧
          (∀ y, mask (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0) ∧
          (∀ m : Fin (depth + 1),
            tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
              (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) ∧
          (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier (A m) (B m) (a_cov m) (b_cov m)
            let kv := proj x q.val
            (homogeneousStress N₁.stress G_map (fun z ↦ gate m.val z • (cov z).1) x kv : ℂ) +
              Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ gate m.val z • (cov z).2) x kv : ℂ) =
              carrier x * (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) ∧
          (∀ m : Fin (depth + 1),
            RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
              (feed_M m * h ^ (registeredTerminalDriveExponent par m.val))) ∧
          (∀ m : Fin (depth + 1), ∀ value : ℝ,
            RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
            RegisteredFineReading (rect m.succ) tests (balance m.succ)
              (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) ∧
          (∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
            RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a_cov m) (b_cov m)
              (C_prof_max * (unit_M m.val + feed_M m) * h ^ (-(3 : ℝ) * par.η))) := by
  classical
  intro dbl grid hgrade rect P_ord L_ord
  obtain ⟨_, hcap_ord, hstep_ord⟩ :=
    registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1)
  have hge_G (s : ℕ) (hs : s ≤ depth + 1) : G_ord ≤ hgrade s := by
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord k + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (k + 1) := by
        simpa using hst.2.2.2
      omega
    have h0 := hmono (Nat.zero_le (depth + 1 - s))
    simpa [hgrade, registeredPrimaryOrder] using h0
  have hgrade_ge1 (m : Fin (depth + 1)) : 1 ≤ hgrade m.val := hG1.trans (hge_G m.val (by omega))
  have hstep_all := exists_single_step_hermite_solver.{uM, uHost, _} (M := M) j_st floor cap B_row I_row freq Bβ
    cG G₀ Cχ B_gram B_comp B_left hfloor hcap hB0 hI0 hf0 hβ0 hcG hG₀ hCχ0 hBg0 hBc0 hBl0
  choose C_prof_fn C_step_fn hCp_nn hCs_nn hsolve_step using fun m : Fin (depth + 1) ↦
    hstep_all (hgrade m.val) (hgrade_ge1 m)
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨C_seed_w, hCseed0, hseed_make⟩ := exists_seed_from_weighted_folded_rows (n := n) (M := M)
    B_row I_row (Real.sqrt 2) hs2_ge1 (rect ⟨2, by omega⟩)
  let cost_d : Fin (depth + 1) → ℝ := fun m ↦ C_step_fn m * C_ratio
  let feed_d : Fin (depth + 1) → ℝ := fun m ↦ if m.val = 2 then C_seed_w else 0
  let C_prof_max : ℝ := ∑ m : Fin (depth + 1), C_prof_fn m
  have hnc : ∀ m, 0 ≤ cost_d m := fun m ↦ mul_nonneg (hCs_nn m) hCrat0
  have hnf : ∀ m, 0 ≤ feed_d m := fun m ↦ by dsimp only [feed_d]; split_ifs <;> [exact hCseed0; exact le_rfl]
  have hCpmax0 : 0 ≤ C_prof_max := Finset.sum_nonneg fun m _ ↦ hCp_nn m
  refine ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, ?_⟩
  intro par Host law body F₁ chart σ₁ N₁ yc P hmet hstress j_slot c hc t h hh hh1 cond ord t_row hord
    paid b bχ u d_key R_ann hfit_b hb1 hub hubχ hu1 hdu hrat_b hrat_χ R_ball Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ
    gate hgateReg hgateComp hgateSupp hgateNested hgateJet hgateAnn O_dom opO hO_sub mask hmask_supp hmask_O
    hgateFlat R_row I_row_f hRsm hIsm hmaskZero M_w hM0 hRjet_pt hIjet_pt
    κ _ l_key k_harm hk_pos φ wave center_ph hpulse haff
    field pt phys tests G_map carrier proj feed_M unit_M
  have hL2_ord : L_ord ≤ ord := by
    have hst1 := hstep_ord 1 (by omega)
    have hreq2 : rect ⟨2, by omega⟩ =
        registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade 2) := by
      dsimp only [rect, registeredPrimaryRectangles, hgrade]
    dsimp only [L_ord]
    rw [hreq2]
    exact (hst1.2.1.trans (hcap_ord 1)).trans (Nat.le_of_succ_le hord)
  obtain ⟨seed, hseedEq, hseedZero, hseedRead_raw⟩ := hseed_make P hmet c hc hL2_ord paid b u d_key
    hfit_b hb1 hub hdu hball opO hO_sub mask hmask_supp hmask_O R_row I_row_f hRsm hIsm hmaskZero
    hM0 hRjet_pt hIjet_pt tests
  have h2η_ge1 : (1 : ℝ) ≤ h ^ (-(2 : ℝ) * par.η) := by
    rw [neg_mul, Real.rpow_neg hh.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hh _)).mpr
      (Real.rpow_le_one hh.le hh1 (mul_nonneg (by norm_num) par.eta_pos.le))
  have hseedRead : RegisteredFineReading (rect ⟨2, by omega⟩) tests seed
      (C_seed_w * M_w * h ^ (-(2 : ℝ) * par.η)) :=
    hseedRead_raw.increase (le_mul_of_one_le_right (mul_nonneg hCseed0 hM0) h2η_ge1)
  let inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) := fun k ↦ if k = 0 then seed else 0
  have hseedSum : seed = ∑ m ∈ Finset.range (depth + 1), inc m := by
    have h0 : 0 ∈ Finset.range (depth + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0]
    · simp [inc]
    · intro k _ hk; simp [inc, hk]
    · intro h0'; exact absurd h0 h0'
  have hinc_tail1 : inc (depth - 1) = 0 := by simp [inc, show depth - 1 ≠ 0 by omega]
  have hinc_tail2 : inc depth = 0 := by simp [inc, show depth ≠ 0 by omega]
  let pref : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) :=
    fun m ↦ registeredDelayedPrefix inc m.val
  have hdelta_eq (m : Fin (depth + 1)) : pref m.succ - pref m.castSucc = if m.val = 2 then seed else 0 := by
    change registeredDelayedPrefix inc (m.val + 1) - registeredDelayedPrefix inc m.val = _
    rw [registered_delayed_prefix_step inc m.val]
    by_cases hm : m.val = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, ite_eq_left_iff.mpr fun h ↦ absurd hm h]; simp [inc, hm]
    · by_cases h2 : 2 ≤ m.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        simp [inc, show m.val - 2 ≠ 0 by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hprefZero : ∀ y, mask (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy m
    change (∑ k ∈ Finset.range (m.val - 2), inc k) y = 0
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    dsimp only [inc]; split_ifs
    · exact hseedZero y hy
    · rfl
  have hinject : ∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed_M m * h ^ (registeredTerminalDriveExponent par m.val)) := by
    intro m
    rw [hdelta_eq m]
    by_cases hm : m.val = 2
    · have hm_eq : m.castSucc = ⟨2, by omega⟩ := Fin.ext hm
      have hexp : registeredTerminalDriveExponent par m.val = -(2 : ℝ) * par.η := by
        unfold registeredTerminalDriveExponent; rw [hm]; simp
      have hfm : feed_M m = C_seed_w * M_w := by simp [feed_M, feed_d, hm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hm_eq, hexp, hfm]
      exact hseedRead
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hfm0 : feed_M m = 0 := by simp [feed_M, feed_d, hm]
      rw [hfm0, zero_mul]
      refine ⟨le_rfl, fun j ↦ ?_, ?_, ?_⟩ <;> · rw [map_zero, map_zero, mul_zero]
  have hε_pos : 0 < h ^ par.η := Real.rpow_pos_of_pos hh _
  have hε1 : h ^ par.η ≤ 1 := Real.rpow_le_one hh.le hh1 par.eta_pos.le
  have hεinv_eq : (h ^ par.η)⁻¹ = h ^ (-par.η) := (Real.rpow_neg hh.le par.η).symm
  have hratio_le : max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) ≤
      C_ratio * h ^ (7 * (blockExponent stage / 5120)) := max_le hrat_b hrat_χ
  have hdrive_all := registered_terminal_driven_balance par cost_d feed_M hnc
    (fun m ↦ mul_nonneg (hnf m) hM0)
  have hunit_nn : ∀ i, 0 ≤ unit_M i := hdrive_all.1
  let rate := registeredTerminalDriveExponent par
  let StepData (k : ℕ) (hk : k ≤ depth + 1) : Type _ :=
    { dat :
        (Fin (k + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) ×
        (Fin k → SchwartzMap X ℂ) ×
        (Fin k → SchwartzMap X ℂ) ×
        (Fin k → SchwartzMap X (StrongDual ℝ X)) ×
        (Fin k → SchwartzMap X (StrongDual ℝ X)) //
      let bal := dat.1
      let A_k := dat.2.1
      let B_k := dat.2.2.1
      let a_k := dat.2.2.2.1
      let b_k := dat.2.2.2.2
      bal 0 = 0 ∧
      (∀ i : Fin (k + 1), RegisteredFineReading (rect ⟨i.val, by omega⟩) tests (bal i)
        (unit_M i.val * h ^ (rate i.val))) ∧
      (∀ i : Fin k,
        tsupport (bal i.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
          (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate i.val)) ∧
      (∀ i : Fin k, ∀ y (q : (N₁.row c).ker),
        let x := c + (u : ℝ) • y
        let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier (A_k i) (B_k i) (a_k i) (b_k i)
        let kv := proj x q.val
        (homogeneousStress N₁.stress G_map (fun z ↦ gate i.val z • (cov z).1) x kv : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ gate i.val z • (cov z).2) x kv : ℂ) =
          carrier x * (bal i.castSucc y q +
            (pref (⟨i.val, by omega⟩ : Fin (depth + 1)).succ y q -
              pref (⟨i.val, by omega⟩ : Fin (depth + 1)).castSucc y q) - bal i.succ y q)) ∧
      (∀ i : Fin k, ∀ value : ℝ,
        RegisteredFineReading (rect (⟨i.val, by omega⟩ : Fin (depth + 1)).castSucc) tests
          (bal i.castSucc +
            (pref (⟨i.val, by omega⟩ : Fin (depth + 1)).succ -
              pref (⟨i.val, by omega⟩ : Fin (depth + 1)).castSucc)) value →
        RegisteredFineReading (rect (⟨i.val, by omega⟩ : Fin (depth + 1)).succ) tests (bal i.succ)
          (cost_d ⟨i.val, by omega⟩ * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) ∧
      (∀ i : Fin k, ∀ deg ≤ hgrade i.val,
        RegisteredProfileCosts (hgrade i.val) deg (A_k i) (B_k i) (a_k i) (b_k i)
          (C_prof_max * (unit_M i.val + feed_M ⟨i.val, by omega⟩) * h ^ (-(3 : ℝ) * par.η))) }
  have hbuild : ∀ (k : ℕ) (hk : k ≤ depth + 1), Nonempty (StepData k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨⟨(fun _ ↦ 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0), rfl, ?_, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
      intro i
      have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
      have hu0 : unit_M i.val = 0 := by rw [hi0]; rfl
      rw [hu0, zero_mul]
      refine ⟨le_rfl, fun j ↦ ?_, ?_, ?_⟩ <;> · rw [map_zero, map_zero, mul_zero]
    | succ k ih =>
      intro hk
      obtain ⟨⟨⟨bal, A_k, B_k, a_k, b_k⟩, hbal0_k, hbalRead_k, hsupp_k, hlink_k, hvisit_k, hprof_k⟩⟩ :=
        ih (by omega)
      dsimp only at hbal0_k hbalRead_k hsupp_k hlink_k hvisit_k hprof_k
      let m : Fin (depth + 1) := ⟨k, by omega⟩
      let src_m := bal (Fin.last k) + (pref m.succ - pref m.castSucc)
      have hkept_m : ∀ y, gate k (c + (u : ℝ) • y) • src_m y = src_m y := by
        intro y
        have hbal_kept : gate k (c + (u : ℝ) • y) • bal (Fin.last k) y = bal (Fin.last k) y := by
          cases k with
          | zero =>
            ext q
            change (gate 0 (c + (u : ℝ) • y) • bal 0 y) q = (bal 0 y) q
            rw [hbal0_k]; simp
          | succ k' =>
            have hlast : (Fin.last (k' + 1) : Fin (k' + 1 + 1)) = (Fin.last k').succ := rfl
            rw [hlast]
            by_cases hit : c + (u : ℝ) • y ∈ tsupport (gate k')
            · rw [hgateNested k' _ hit, one_smul]
            · have hnot : y ∉ tsupport (bal (Fin.last k').succ : X → (N₁.row c).ker →L[ℝ] ℂ) :=
                fun hm ↦ hit (hsupp_k (Fin.last k') hm)
              have hz0 : (bal (Fin.last k').succ : X → (N₁.row c).ker →L[ℝ] ℂ) y = 0 :=
                image_eq_zero_of_notMem_tsupport hnot
              ext q
              rw [hz0]; simp
        have hpref_kept (i_p : Fin (depth + 1 + 1)) : gate k (c + (u : ℝ) • y) • pref i_p y = pref i_p y := by
          by_cases hit : c + (u : ℝ) • y ∈ tsupport mask
          · rw [hgateFlat k _ hit, one_smul]
          · have hmz : mask (c + (u : ℝ) • y) = 0 := image_eq_zero_of_notMem_tsupport hit
            ext q; simp [hprefZero y hmz i_p]
        change gate k (c + (u : ℝ) • y) • (bal (Fin.last k) y + (pref m.succ y - pref m.castSucc y)) =
          bal (Fin.last k) y + (pref m.succ y - pref m.castSucc y)
        rw [smul_add, smul_sub, hbal_kept, hpref_kept m.succ, hpref_kept m.castSucc]
      let V_in : ℝ := (unit_M k + feed_M m) * h ^ (rate k)
      have hsrc_read : RegisteredFineReading (rect m.castSucc) tests src_m V_in := by
        have h1 : RegisteredFineReading (rect m.castSucc) tests (bal (Fin.last k)) (unit_M k * h ^ (rate k)) :=
          hbalRead_k (Fin.last k)
        have h2 : RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
            (feed_M m * h ^ (rate k)) := hinject m
        exact (h1.terminal_add h2).increase (le_of_eq (by dsimp only [V_in]; ring))
      have hord_m : hgrade k + 1 ≤ ord := (Nat.succ_le_succ (hcap_ord k)).trans hord
      have hgeo_m : PhysicalSourceRowGeometry j_st σ₁ G_map N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R_ball) b Δ (hgrade k + 1) cG G₀ R₀ R_B F₀ E₀ :=
        { smooth := geoRef.smooth
          immersion := geoRef.immersion
          gram := geoRef.gram
          position := fun j hj ↦ geoRef.position j (hj.trans (Nat.succ_le_succ (hcap_ord k)))
          frameSmooth := geoRef.frameSmooth
          strengthSmooth := geoRef.strengthSmooth
          components := geoRef.components
          reading := geoRef.reading
          onto := geoRef.onto
          rowSmooth := geoRef.rowSmooth
          rows := fun d hd1 hd ↦ geoRef.rows d hd1 (hd.trans (Nat.succ_le_succ (hcap_ord k)))
          inverse := geoRef.inverse
          normal := geoRef.normal
          frameJets := fun j hj ↦ geoRef.frameJets j (hj.trans (Nat.succ_le_succ (hcap_ord k))) }
      have hrect_eq_m : rect m.castSucc =
          registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade k) := by
        dsimp only [rect, registeredPrimaryRectangles, hgrade, m]; rfl
      let V_opt : ℝ := sInf {v : ℝ | RegisteredFineReading (rect m.castSucc) tests src_m v}
      obtain ⟨hVopt_read, hVopt_le⟩ := registeredFineReading_sInf hsrc_read
      have hVopt_le_in : V_opt ≤ V_in := hVopt_le V_in hsrc_read
      obtain ⟨A_m, B_m, a_m, b_m, nextBal, hnextSupp, hnextLink, hnextProf, hnextRead⟩ :=
        hsolve_step m P hmet hstress j_slot c hc t hε_pos hε1 cond hord_m paid b bχ u hfit_b hb1
          hub hubχ hu1 hball hgeo_m hξ hβ (gate k) (hgateReg k) (hgateComp k) (hgateSupp k)
          (hgateJet m) l_key k_harm hk_pos φ wave center_ph hpulse haff src_m V_opt hkept_m
          (hrect_eq_m ▸ hVopt_read)
      have hfit_succ : (rect m.succ).sup Prod.fst + max 1 M_ann ≤ hgrade k ∧ (rect m.succ).sup Prod.snd ≤ hgrade k := by
        have hst := hstep_ord k (by omega)
        have hreq_eq : rect m.succ = registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade (k + 1)) := by
          dsimp only [rect, registeredPrimaryRectangles, hgrade, m]; rfl
        rw [hreq_eq]
        dsimp only [hgrade] at hst ⊢
        exact ⟨by have h1 := hst.1; omega, hst.2.1⟩
      have hvisit_m : ∀ value : ℝ,
          RegisteredFineReading (rect m.castSucc) tests src_m value →
          RegisteredFineReading (rect m.succ) tests nextBal
            (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value) := by
        intro value hval
        have hraw := hnextRead M_ann R_ann (hgateAnn m) (rect m.succ) hfit_succ.1 hfit_succ.2
        refine hraw.increase ?_
        rw [hεinv_eq]
        have hv_le : V_opt ≤ value := hVopt_le value hval
        have hmul1 : C_step_fn m * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * h ^ (-par.η) ≤
            C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (hCs_nn m)) (Real.rpow_nonneg hh.le _)
        have hmul2 : 0 ≤ C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) := by
          have h1 := hCs_nn m; positivity
        calc
          C_step_fn m * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * h ^ (-par.η) * V_opt
            ≤ C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) * value :=
              mul_le_mul hmul1 hv_le hVopt_read.1 hmul2
          _ = cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value := by
              dsimp only [cost_d]; ring
      have hbal_next_read : RegisteredFineReading (rect ⟨k + 1, by omega⟩) tests nextBal
          (unit_M (k + 1) * h ^ (rate (k + 1))) := by
        have h1 := hvisit_m V_in hsrc_read
        have hunit_step : unit_M (k + 1) = cost_d m * (unit_M k + feed_M m) := by
          change (if hi : k < depth + 1 then cost_d ⟨k, hi⟩ * (unit_M k + feed_M ⟨k, hi⟩) else 0) = _
          simp only [show k < depth + 1 by omega, ↓reduceDIte]; rfl
        have hrate_step : rate (k + 1) ≤ -par.η + 7 * (blockExponent stage / 5120) + rate k := by
          have hmarg : par.η ≤ physicalFeedbackMargin stage / 4 :=
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
              par.determinant_loss
          have he : par.η ≤ 7 * (blockExponent stage / 5120) := by
            unfold physicalFeedbackMargin at hmarg; linarith [blockExponent_pos stage]
          have hlo : ((k + 1 - 2 : ℕ) : ℝ) ≤ ((k - 2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_right hlo (par.eta_pos.le.trans he)
          unfold rate registeredTerminalDriveExponent
          push_cast at hmul ⊢
          linarith
        refine h1.increase ?_
        rw [hunit_step]
        have hre : cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * V_in =
            cost_d m * (unit_M k + feed_M m) * h ^ (-par.η + 7 * (blockExponent stage / 5120) + rate k) := by
          dsimp only [V_in]
          rw [Real.rpow_add hh, Real.rpow_add hh]; ring
        rw [hre]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 hrate_step)
          (mul_nonneg (hnc m) (add_nonneg (hunit_nn k) (mul_nonneg (hnf m) hM0)))
      have hprof_m : ∀ deg ≤ hgrade k, RegisteredProfileCosts (hgrade k) deg A_m B_m a_m b_m
          (C_prof_max * (unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η)) := by
        intro deg hdeg
        refine (hnextProf deg hdeg).mono ?_
        rw [hεinv_eq]
        have hCp_le : C_prof_fn m ≤ C_prof_max := Finset.single_le_sum (fun i _ ↦ hCp_nn i) (Finset.mem_univ m)
        have hexp_3 : -(3 : ℝ) * par.η ≤ -par.η + rate k := by
          have hmarg : par.η ≤ physicalFeedbackMargin stage / 4 :=
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
              par.determinant_loss
          have he : par.η ≤ 7 * (blockExponent stage / 5120) := by
            unfold physicalFeedbackMargin at hmarg; linarith [blockExponent_pos stage]
          have hhi : (k : ℝ) ≤ ((k - 2 + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have h1 := mul_le_mul_of_nonneg_right hhi par.eta_pos.le
          have h2 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (k - 2))
          unfold rate registeredTerminalDriveExponent
          push_cast at h1 h2 ⊢; linarith
        have hpow_le : h ^ (-par.η) * V_in ≤ (unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η) := by
          dsimp only [V_in]
          rw [mul_left_comm, ← Real.rpow_add hh]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 hexp_3)
            (add_nonneg (hunit_nn k) (mul_nonneg (hnf m) hM0))
        calc
          C_prof_fn m * h ^ (-par.η) * V_opt
            ≤ C_prof_max * (h ^ (-par.η) * V_in) := by
              rw [mul_assoc]
              exact mul_le_mul hCp_le (mul_le_mul_of_nonneg_left hVopt_le_in (Real.rpow_nonneg hh.le _))
                (mul_nonneg (Real.rpow_nonneg hh.le _) hVopt_read.1) hCpmax0
          _ ≤ C_prof_max * ((unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η)) :=
              mul_le_mul_of_nonneg_left hpow_le hCpmax0
          _ = _ := by ring
      refine ⟨⟨(Fin.snoc (α := fun _ ↦ SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) bal nextBal,
          Fin.snoc (α := fun _ ↦ SchwartzMap X ℂ) A_k A_m,
          Fin.snoc (α := fun _ ↦ SchwartzMap X ℂ) B_k B_m,
          Fin.snoc (α := fun _ ↦ SchwartzMap X (StrongDual ℝ X)) a_k a_m,
          Fin.snoc (α := fun _ ↦ SchwartzMap X (StrongDual ℝ X)) b_k b_m),
        ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · change Fin.snoc (α := fun _ ↦ SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) bal nextBal (0 : Fin (k + 1)).castSucc = 0
        rw [Fin.snoc_castSucc]; exact hbal0_k
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last, Fin.val_last] using hbal_next_read
        · intro j; simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hbalRead_k j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.succ_last, Fin.snoc_last, Fin.val_last] using hnextSupp
        · intro j
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simpa only [h1, Fin.snoc_castSucc, Fin.val_castSucc] using hsupp_k j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro y q
          have hsrc_yq : (src_m y) q = (bal (Fin.last k) y) q + ((pref m.succ y) q - (pref m.castSucc y) q) := rfl
          have h := hnextLink y q
          rw [hsrc_yq] at h
          simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.val_last] using h
        · intro j y q
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simpa only [h1, Fin.snoc_castSucc, Fin.val_castSucc] using hlink_k j y q
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro value hval
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.val_last] at hval ⊢
          exact hvisit_m value hval
        · intro j value hval
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simp only [h1, Fin.snoc_castSucc, Fin.val_castSucc] at hval ⊢
          exact hvisit_k j value hval
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro deg hdeg
          simp only [Fin.snoc_last, Fin.val_last] at hdeg ⊢
          exact hprof_m deg hdeg
        · intro j deg hdeg
          simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hdeg ⊢
          exact hprof_k j deg hdeg
  obtain ⟨⟨⟨bal, A_all, B_all, a_all, b_all⟩, hbal0, _, hsupp, hlink, hvisit, hprof⟩⟩ :=
    hbuild (depth + 1) le_rfl
  exact ⟨seed, inc, bal, A_all, B_all, a_all, b_all, hseedSum, hbal0, hinc_tail1, hinc_tail2,
    hseedEq, hprefZero, hsupp, hlink, hinject, hvisit, hprof⟩

end WeightedHermiteIteration

/-! ## Section 3: Pointwise Attenuated `SlowPair` on `U_z := O ∩ ball z (min (u/2) (d_key/2))` -/

section PointwiseAttenuatedSlowPair

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {M idx : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
/-- Local public copy of `SlowSynthesis.registered_fine_slow_lift` for arbitrary `bill ≥ 0`. -/
private theorem registered_fine_slow_lift_local
    {dim J ord : ℕ} {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain)
    (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J + 1 ≤ ord)
    (narrow : (d₀ : ℝ) ≤ ℓ) (small : (d₀ : ℝ) ≤ 1) (fit : ℓ ≤ 2 * τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (nn : 0 ≤ bill) (v : X → X)
    (field : ForcingJet (J + 1) d₀ U₀ U₀ v (registeredFineGatedPrice J Cχ ‖(1 : ℂ)‖ Bβ * (d₀ : ℝ) ^ 4 * bill))
    (residual : X → StrongDual ℝ S)
    (stress : ForcingJet J d₀ U₀ U₀ residual
      (registeredFineSlowStressPrice N₁.stress J cG G₀
        (registeredFineGatedPrice J Cχ ‖(1 : ℂ)‖ Bβ) freq * (d₀ : ℝ) ^ 2 * bill)) :
    ForcingJet J d₀ U₀ U₀
      (registeredHarmonicSynthesis N₁.stress met site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) v residual)
      (registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice * (d₀ : ℝ) ^ 2 * bill) := by
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  let a := (site.scale : ℝ)
  let L₁ := registeredFineGatedPrice J Cχ ‖(1 : ℂ)‖ Bβ
  let H := registeredFineSlowStressPrice N₁.stress J cG G₀ L₁ freq
  let P := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  have nz : a ≠ 0 := site.scale.property.ne'
  have same : F = a • G := by
    funext x
    exact (smul_inv_smul₀ nz (F x)).symm
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp d₀
  have one : (max 1 ((d₀ : ℝ) / ℓ)) ^ (J + 1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr narrow), one_pow]
  simp only [one, one_mul, abs_of_nonneg hg] at geom
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) U₀ := geom.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr, paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) U₀ U₀ op Subset.rfl reg geom.immersion J d₀ cG G₀ d₀.2 cg hg geom.gram
    (fun k hk x hx ↦ by rw [norm_iteratedFDeriv_fderiv]; exact geom.position k (hk.trans (Nat.le_succ _)) x hx)
  have pn : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr cg.le) (by positivity) J)
  have lift : ForcingJet J d₀ U₀ U₀ (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) P :=
    ⟨sr, sr.of_le (by simp), pn, paid⟩
  have vn : 0 ≤ L₁ * (d₀ : ℝ) ^ 2 * bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 2)
    rw [mul_zero]
    exact field.budget.2.1.trans_eq (by unfold L₁; ring)
  have low : ForcingJet J d₀ U₀ U₀ v (L₁ * (d₀ : ℝ) ^ 2 * bill) := by
    apply (registered_lower_jet field).increase
    calc
      _ = (d₀ : ℝ) ^ 2 * (L₁ * (d₀ : ℝ) ^ 2 * bill) := by unfold L₁; ring
      _ ≤ _ := mul_le_of_le_one_left vn (pow_le_one₀ d₀.2.le small)
  have scaled := (ForcingJet.scale op Subset.rfl site.slope low).increase
    (mul_le_of_le_one_left vn site.slope_le)
  have tangent := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le lift scaled
  have positive : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← metric]
    exact N₁.positive c hc
  have normal := registered_fine_position_normal N₁ met op dom room (narrow.trans fit)
    ((Nat.le_succ J).trans order) rows positive _ stress
  have total := ForcingJet.add op Subset.rfl tangent normal
  let coeff := (2 : ℝ) ^ J * P * L₁ + (2 : ℝ) ^ J * 2 * (‖registeredRiesz dim‖ * ((2 : ℝ) ^ J * H * R))
  have cost : (2 : ℝ) ^ J * P * (L₁ * (d₀ : ℝ) ^ 2 * bill) +
      (2 : ℝ) ^ J * 2 * (‖registeredRiesz dim‖ * ((2 : ℝ) ^ J * (H * (d₀ : ℝ) ^ 2 * bill) * R)) ≤
      |coeff| * (d₀ : ℝ) ^ 2 * bill := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self coeff) (sq_nonneg _)) nn)
    unfold coeff
    ring
  refine ForcingJet.congr op Subset.rfl (total.increase cost) ?_
  intro x hx
  have sf : ContDiffOn ℝ ∞ F U₀ := by
    rw [same]
    exact geom.smooth.const_smul a
  have row := normalChart_physical_shape N₁ x (dom hx) (sf.contDiffAt (op.mem_nhds hx))
  have first : fderiv ℝ F x = a • fderiv ℝ G x := by
    rw [same]
    exact fderiv_const_smul ((geom.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)) a
  have scaledLift : freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) =
      freeGramRightInverse (fderiv ℝ G x) (site.slope • v x) := by
    change freeGramRightInverse (fderiv ℝ F x) ((a * site.slope) • v x) = _
    rw [first, ← smul_smul, map_smul, registered_offset_lift_scale _ (geom.immersion x hx) a nz]
  change freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) +
    N₁.frame x (registeredRiesz dim (metricRowCoefficient met
      (physicalMaterialShapeRow N₁.stress site.σ F N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) x)
      (residual x))) = _
  rw [← row, scaledLift]
  rfl

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq idx] in
/-- **Pointwise Attenuated Homogeneous Edge `SlowPair`**:
On any open neighborhood `U_z ⊆ U₀ ∩ ball z ((u : ℝ) / 2)`, extracts
`(4 : ℝ) ^ P_out / (1 + dist z c / u) ^ P_out` decay directly from `profiles P_out` via
`CovectorJets.registered_fine_covector_jets` for the **EXACT SAME** placed fields `(U, V)`! -/
theorem homogeneous_edge_slowPair_attenuated_at_point
    {dim J ord grade P_out : ℕ} {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ U_z window : Set X} {u mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op_z : IsOpen U_z) (hUz_sub : U_z ⊆ U₀) {z : X}
    (hUz_ball : U_z ⊆ ball z ((u : ℝ) / 2))
    (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J + 2 ≤ ord)
    (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ) (small : (u : ℝ) ≤ 1) (fit : ℓ ≤ 2 * τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) (hi : J + 1 ≤ grade) (hPgrade : P_out ≤ grade)
    (cut : ForcingJet (grade + 1) mesh U₀ U₀ χ Cχ)
    (profiles : ∀ k ≤ grade, RegisteredProfileCosts grade k A B a b ((u : ℝ) ^ 3 * bill))
    (U V : M → Y)
    (reps : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart o) Ω χ
      (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) A B a b)
      (doubleVisitPhase u c ξ) 0 0 U V) :
    SlowPair J u c ξ U_z
      (U ∘ ((site.chart o).symm : X → M))
      (V ∘ ((site.chart o).symm : X → M))
      ((4 : ℝ) ^ P_out * registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill /
        (1 + dist z c / (u : ℝ)) ^ P_out) := by
  have hcut_z : ForcingJet (grade + 1) mesh U_z U_z χ Cχ := by
    simpa only [div_self mesh.property.ne', max_self, one_pow, one_mul] using
      cut.change_width (v := mesh) le_rfl hUz_sub hUz_sub
  have hbill0 : 0 ≤ bill := by
    apply le_of_mul_le_mul_left _ (pow_pos u.property 3)
    rw [mul_zero]
    exact (apply_nonneg _ _).trans ((profiles 0 (Nat.zero_le _) |>.2 0 (Nat.zero_le _)).2.1)
  have hprice0 : 0 ≤ registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice := by
    unfold registeredFineSlowLiftPrice; exact abs_nonneg _
  have hw_pos : 0 < 1 + dist z c / (u : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg u.property.le)
  by_cases hnear : dist z c ≤ (u : ℝ)
  · have hsp0 := homogeneous_edge_slowPair_of_arbitrary_bill N₁ j met c hc tensor metric geo
      op_z (hUz_sub.trans inside) (hUz_sub.trans sample) (hUz_sub.trans dom) (hUz_sub.trans room)
      order fits narrow small fit cg hg rows β ξ right hf A B a b χ hi hcut_z profiles U V reps
    refine hsp0.increase ?_
    have hw2 : 1 + dist z c / (u : ℝ) ≤ 4 := by
      have hdiv : dist z c / (u : ℝ) ≤ 1 := (div_le_one u.property).mpr hnear
      linarith
    have hpow : (1 + dist z c / (u : ℝ)) ^ P_out ≤ (4 : ℝ) ^ P_out :=
      pow_le_pow_left₀ hw_pos.le hw2 P_out
    rw [le_div_iff₀ (pow_pos hw_pos P_out)]
    calc
      registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill *
          (1 + dist z c / (u : ℝ)) ^ P_out
        ≤ registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill * (4 : ℝ) ^ P_out :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hprice0 hbill0)
      _ = (4 : ℝ) ^ P_out * registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill := by ring
  · push Not at hnear
    let R : ℝ := dist z c / (2 * (u : ℝ))
    have hR_pos : 0 < R := div_pos (u.property.trans hnear) (mul_pos two_pos u.property)
    have hfar : ∀ x ∈ U_z, R ≤ ‖(u : ℝ)⁻¹ • (x - c)‖ := by
      intro x hx
      have hxz : dist x z < (u : ℝ) / 2 := mem_ball.mp (hUz_ball hx)
      have htri : dist z c ≤ dist z x + dist x c := dist_triangle z x c
      rw [dist_comm z x] at htri
      have hxc : dist z c / 2 ≤ dist x c := by linarith
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr u.property.le), ← dist_eq_norm, ← div_eq_inv_mul]
      dsimp only [R]
      rw [div_le_div_iff₀ (mul_pos two_pos u.property) u.property]
      nlinarith [u.property]
    let ob := site.chart o
    let carrier := doubleVisitPhase u c ξ
    let G_ref := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let cov := ordinaryReturnCovectors c u β (fun _ ↦ 1) A B a b
    let C_vec := fun x ↦ χ x • (cov x).1
    let D_vec := fun x ↦ χ x • (cov x).2
    let α := fun _ : X ↦ (2 / (u : ℝ) ^ 2) • ξ
    let R_res := fun y ↦ homogeneousStress N₁.stress G_ref C_vec y - registeredPhaseStress N₁.stress α D_vec y
    let I_res := fun y ↦ homogeneousStress N₁.stress G_ref D_vec y + registeredPhaseStress N₁.stress α C_vec y
    let lift := registeredHarmonicSynthesis N₁.stress met site.σ G_ref N₁.frame str
    let bill' : ℝ := bill / R ^ P_out
    have hbill'_nn : 0 ≤ bill' := div_nonneg hbill0 (pow_nonneg hR_pos.le P_out)
    have hmask : ForcingJet (J + 1 + 1) u U_z U_z χ Cχ := by
      simpa only [max_eq_left ((div_le_one mesh.2).mpr fits), one_pow, one_mul] using
        hcut_z.change_width (v := u) (Nat.succ_le_succ hi) Subset.rfl Subset.rfl
    have hphase : ForcingJet (J + 1 + 1) u U_z U_z (fun _ ↦ (1 : ℂ)) ‖(1 : ℂ)‖ := ForcingJet.const _
    obtain ⟨hre_d, him_d⟩ := registered_fine_covector_jets (p := P_out) c u β (fun _ ↦ 1) A B a b
      op_z Subset.rfl hi le_rfl small right hphase (profiles P_out hPgrade) hR_pos (Or.inr hfar)
    have hL₁_eq : (2 : ℝ) ^ (J + 1 + 1) * Cχ *
        ((u : ℝ) * registeredFineCovectorPrice (J + 1) ‖(1 : ℂ)‖ Bβ * ((u : ℝ) ^ 3 * bill / R ^ P_out)) =
        registeredFineGatedPrice (J + 1) Cχ ‖(1 : ℂ)‖ Bβ * (u : ℝ) ^ 4 * bill' := by
      unfold registeredFineGatedPrice bill'
      ring
    have hC_jet : ForcingJet (J + 1 + 1) u U_z U_z C_vec
        (registeredFineGatedPrice (J + 1) Cχ ‖(1 : ℂ)‖ Bβ * (u : ℝ) ^ 4 * bill') :=
      (ForcingJet.product op_z Subset.rfl hmask
        (registered_fine_covector_vector op_z (fun x ↦ (cov x).1) hre_d)).increase (le_of_eq hL₁_eq)
    have hD_jet : ForcingJet (J + 1 + 1) u U_z U_z D_vec
        (registeredFineGatedPrice (J + 1) Cχ ‖(1 : ℂ)‖ Bβ * (u : ℝ) ^ 4 * bill') :=
      (ForcingJet.product op_z Subset.rfl hmask
        (registered_fine_covector_vector op_z (fun x ↦ (cov x).2) him_d)).increase (le_of_eq hL₁_eq)
    let divided := site.G ∘ (ob.symm : X → M)
    have hsame : G_ref = (site.scale : ℝ) • divided := by
      funext x; exact (smul_inv_smul₀ site.scale.property.ne' (G_ref x)).symm
    obtain ⟨hR_jet, hI_jet⟩ := registered_fine_slow_residual (J := J + 1) N₁.stress G_ref divided
      (site.scale : ℝ) site.scale.property.ne' hsame geo op_z (hUz_sub.trans inside) (hUz_sub.trans sample)
      order narrow small cg hg ξ hf C_vec D_vec hC_jet hD_jet
    have hlift_re := registered_fine_slow_lift_local (site := site) (o := o) (J := J + 1)
      (Cχ := Cχ) (Bβ := Bβ) (freq := freq) N₁ met c hc metric geo op_z
      (hUz_sub.trans inside) (hUz_sub.trans sample) (hUz_sub.trans dom) (hUz_sub.trans room)
      order narrow small fit cg hg rows hbill'_nn C_vec hC_jet R_res hR_jet
    have hlift_im := registered_fine_slow_lift_local (site := site) (o := o) (J := J + 1)
      (Cχ := Cχ) (Bβ := Bβ) (freq := freq) N₁ met c hc metric geo op_z
      (hUz_sub.trans inside) (hUz_sub.trans sample) (hUz_sub.trans dom) (hUz_sub.trans room)
      order narrow small fit cg hg rows hbill'_nn D_vec hD_jet I_res hI_jet
    have hprice_eq : registeredFineSlowLiftPrice N₁.stress dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice =
        registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice := by
      rw [tensor]
    rw [hprice_eq] at hlift_re hlift_im
    have hw_le_4R : 1 + dist z c / (u : ℝ) ≤ 4 * R := by
      dsimp only [R]
      have h1 : (1 : ℝ) < dist z c / (u : ℝ) := (one_lt_div u.property).mpr hnear
      have h4R : 4 * (dist z c / (2 * (u : ℝ))) = 2 * (dist z c / (u : ℝ)) := by
        field_simp [u.property.ne']; ring
      linarith
    have hbill'_le : bill' ≤ (4 : ℝ) ^ P_out * bill / (1 + dist z c / (u : ℝ)) ^ P_out := by
      dsimp only [bill']
      rw [div_le_div_iff₀ (pow_pos hR_pos P_out) (pow_pos hw_pos P_out)]
      have hpow : (1 + dist z c / (u : ℝ)) ^ P_out ≤ (4 : ℝ) ^ P_out * R ^ P_out := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hw_pos.le hw_le_4R P_out
      calc
        bill * (1 + dist z c / (u : ℝ)) ^ P_out ≤ bill * ((4 : ℝ) ^ P_out * R ^ P_out) :=
          mul_le_mul_of_nonneg_left hpow hbill0
        _ = (4 : ℝ) ^ P_out * bill * R ^ P_out := by ring
    have hfee_le :
        registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * (u : ℝ) ^ 2 * bill' ≤
        (u : ℝ) ^ 2 * ((4 : ℝ) ^ P_out * registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
          bill / (1 + dist z c / (u : ℝ)) ^ P_out) := by
      calc
        registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * (u : ℝ) ^ 2 * bill'
          = (u : ℝ) ^ 2 * registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill' := by ring
        _ ≤ (u : ℝ) ^ 2 * registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
            ((4 : ℝ) ^ P_out * bill / (1 + dist z c / (u : ℝ)) ^ P_out) :=
            mul_le_mul_of_nonneg_left hbill'_le (mul_nonneg (sq_nonneg _) hprice0)
        _ = _ := by ring
    refine ⟨lift C_vec R_res, lift D_vec I_res, hlift_re.increase hfee_le, hlift_im.increase hfee_le, ?_⟩
    intro x hx
    have hpair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G_ref N₁.frame str ob Ω
      c u ξ β χ A B a b U V reps x (inside (hUz_sub hx))
      ((hC_jet.smooth.contDiffAt (op_z.mem_nhds hx)).differentiableAt (by simp))
      ((hD_jet.smooth.contDiffAt (op_z.mem_nhds hx)).differentiableAt (by simp))
    rw [metric] at hpair
    exact hpair

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
/-- **Pointwise Attenuated Forced Edge-0 Normal `SlowPair`**:
On any open `U_z ⊆ O ∩ ball z ((d_key : ℝ) / 2)`, upgrades pointwise `{x}` attenuated forced rows
to a uniform `U_z` `ForcingJet` (`2 ^ P_out / (1 + dist z c / d_key) ^ P_out`) and applies
`forced_normal_zero_covector_slowPair`! -/
theorem forced_normal_zero_covector_slowPair_attenuated_at_point
    {dim J ord P_out : ℕ} {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain) (metric : N₁.metric c = met)
    {Ω O U_z window : Set X} {u d_key : Pos} {τ B₁ invoice M_w : ℝ}
    (op_z : IsOpen U_z) (hUz_O : U_z ⊆ O) {z : X} (hUz_ball : U_z ⊆ ball z ((d_key : ℝ) / 2))
    (inside : O ⊆ Ω) (dom : O ⊆ N₁.domain) (room : O ⊆ window)
    (fit : (u : ℝ) ≤ 2 * τ) (order : J + 1 ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (hGsm : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) O)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X) (gate : X → ℝ)
    (R I : X → StrongDual ℝ S) (w₀ z₀ : M → Y)
    (hRsm : ContDiffOn ℝ ∞ R O) (hIsm : ContDiffOn ℝ ∞ I O)
    (hMw0 : 0 ≤ M_w)
    (hR_pt : ∀ x ∈ O, ForcingJet (J + 1) u O {x} R (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_out))
    (hI_pt : ∀ x ∈ O, ForcingJet (J + 1) u O {x} I (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_out))
    (reps : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart o) Ω gate
      (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) 0 0 0 0)
      (doubleVisitPhase u c ξ) R I w₀ z₀) :
    SlowPair J u c ξ U_z
      (w₀ ∘ ((site.chart o).symm : X → M))
      (z₀ ∘ ((site.chart o).symm : X → M))
      (forcedNormalLiftPrice dim (J + 1) B₁ invoice *
        ((2 : ℝ) ^ P_out * M_w / (1 + dist z c / (d_key : ℝ)) ^ P_out) / (u : ℝ) ^ 2) := by
  have hmk (T : X → StrongDual ℝ S) (hTsm : ContDiffOn ℝ ∞ T O)
      (hT_pt : ∀ x ∈ O, ForcingJet (J + 1) u O {x} T (M_w / (1 + dist x c / (d_key : ℝ)) ^ P_out)) :
      ForcingJet (J + 1) u U_z U_z T ((2 : ℝ) ^ P_out * M_w / (1 + dist z c / (d_key : ℝ)) ^ P_out) := by
    have hwz_pos : 0 < 1 + dist z c / (d_key : ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg d_key.property.le)
    refine ⟨hTsm.mono hUz_O, (hTsm.mono hUz_O).of_le (by simp),
      div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hMw0) (pow_nonneg hwz_pos.le _), ?_⟩
    intro k hk x hx
    have hxz : dist x z < (d_key : ℝ) / 2 := mem_ball.mp (hUz_ball hx)
    have htri : dist z c ≤ dist z x + dist x c := dist_triangle z x c
    rw [dist_comm z x] at htri
    have hwx_pos : 0 < 1 + dist x c / (d_key : ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg d_key.property.le)
    have hcomp : 1 + dist z c / (d_key : ℝ) ≤ 2 * (1 + dist x c / (d_key : ℝ)) := by
      have hx_nn : 0 ≤ dist x c / (d_key : ℝ) := div_nonneg dist_nonneg d_key.property.le
      have hdiv : dist z c / (d_key : ℝ) ≤ 1 / 2 + dist x c / (d_key : ℝ) := by
        rw [div_le_iff₀ d_key.property]
        have h1 : (1 / 2 + dist x c / (d_key : ℝ)) * (d_key : ℝ) = (d_key : ℝ) / 2 + dist x c := by
          field_simp [d_key.property.ne']
        linarith
      linarith
    have hpow : (1 + dist z c / (d_key : ℝ)) ^ P_out ≤ (2 : ℝ) ^ P_out * (1 + dist x c / (d_key : ℝ)) ^ P_out := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hwz_pos.le hcomp P_out
    have hbd := (hT_pt x (hUz_O hx)).budget.2.2 k hk x (mem_singleton _)
    refine hbd.trans ?_
    rw [div_le_div_iff₀ (pow_pos hwx_pos P_out) (pow_pos hwz_pos P_out)]
    calc
      M_w * (1 + dist z c / (d_key : ℝ)) ^ P_out
        ≤ M_w * ((2 : ℝ) ^ P_out * (1 + dist x c / (d_key : ℝ)) ^ P_out) :=
          mul_le_mul_of_nonneg_left hpow hMw0
      _ = (2 : ℝ) ^ P_out * M_w * (1 + dist x c / (d_key : ℝ)) ^ P_out := by ring
  exact forced_normal_zero_covector_slowPair N₁ met c hc metric op_z
    (hUz_O.trans inside) (hUz_O.trans dom) (hUz_O.trans room) fit order rows (hGsm.mono hUz_O)
    β ξ gate R I w₀ z₀ (hmk R hRsm hR_pt) (hmk I hIsm hI_pt) reps

omit [BoundarylessManifold IM M] [DecidableEq idx] in
/-- **Pointwise Attenuated Driven Multi-Edge `SlowPair` (`driven_terminal_sum_slowPair_raw_attenuated`)**:
For the **EXACT SAME** total placed fields `(∑ m, U m, ∑ m, V m)`, proves at every `z ∈ O` that
on `U_z := O ∩ ball z (min (u/2) (d_key/2))`, the `SlowPair` decays by
`(6 : ℝ) ^ P_out / (1 + dist z c / d_key) ^ P_out`! -/
theorem driven_terminal_sum_slowPair_raw_attenuated
    {r J depth q_dim P_out : ℕ} {site : MixedPhysicalSite Key idx n M} {o : idx}
    (par : PhysicalFeedbackParameters n r)
    (N₁ : NormalMeanChart S q_dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (stress : N₁.stress = j) (hmet : N₁.metric c = met)
    {Ω Z_geo O : Set X} {ord ord_ref : ℕ}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ}
    {t_row B_row I_row Cχ freq Bβ : ℝ} {u d_key mesh : Pos}
    (geo : PhysicalSourceRowGeometry j site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (geo_ref : PhysicalSourceRowGeometry j site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref)
    (opΩ : IsOpen Ω) (insideΩ : Ω ⊆ (site.chart o).target)
    (opO : IsOpen O) (hOΩ : O ⊆ Ω) (hOZ : O ⊆ Z_geo) (hOdom : O ⊆ N₁.domain)
    (order : J + 2 ≤ ord) (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ)
    (hu1 : (u : ℝ) ≤ 1) (hfitEll : ℓ ≤ 2 * t_row)
    (hu_le_s2d : (u : ℝ) ≤ Real.sqrt 2 * (d_key : ℝ))
    (hcg : 0 < cG) (hhg : 0 ≤ G₀)
    (paid : PurchasedNormalRowBounds N₁ met ord Z_geo t_row B_row I_row)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (hright : ‖β‖ ≤ Bβ) (hfreq : ‖ξ‖ ≤ freq)
    (carrier : X → ℂ) (hcar : ContDiffOn ℝ ∞ carrier Ω)
    (hphase : EqOn carrier (doubleVisitPhase u c ξ) O)
    (R I : X → StrongDual ℝ S) (hRsm : ContDiffOn ℝ ∞ R Ω) (hIsm : ContDiffOn ℝ ∞ I Ω)
    (gate : ℕ → X → ℝ)
    (hcomp0 : HasCompactSupport (gate 0)) (hheld0 : tsupport (gate 0) ⊆ Ω)
    (hreg0 : ContDiffOn ℝ ∞ (gate 0) Ω)
    (hoff0 : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → R x = 0 ∧ I x = 0)
    (hgrade : ℕ → ℕ)
    (hgradeGe : ∀ m : Fin (depth + 1), J + 1 ≤ hgrade m.val)
    (hPgrade : ∀ m : Fin (depth + 1), P_out ≤ hgrade m.val)
    (hcut : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) mesh O O (gate m.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    {src_val C_row : ℝ} (hsrc0 : 0 ≤ src_val) (hCrow0 : 0 ≤ C_row)
    (hR_pt : ∀ x ∈ O, ForcingJet (J + 1) u O {x} R
      (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) / (1 + dist x c / (d_key : ℝ)) ^ P_out))
    (hI_pt : ∀ x ∈ O, ForcingJet (J + 1) u O {x} I
      (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) / (1 + dist x c / (d_key : ℝ)) ^ P_out))
    (edgeBill : Fin (depth + 1) → ℝ)
    (hedgeLe : ∀ m : Fin (depth + 1),
      edgeBill m ≤ (registeredTerminalDrive cost feed m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)
    (hprof : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a m) (b m) (edgeBill m))
    (U V : Fin (depth + 1) → M → Y)
    (hUsm : ∀ m, ContMDiff IM IY ∞ (U m)) (hVsm : ∀ m, ContMDiff IM IY ∞ (V m))
    (hUsupp0 : tsupport (U 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hVsupp0 : tsupport (V 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hreps : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j met site.σ (site.reference ∘ ((site.chart o).symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
        (site.chart o) Ω (gate m.val) (ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m))
        carrier (first R m) (first I m) (U m) (V m))
    {z : X} (hz : z ∈ O) :
    let e := site.chart o
    let U_z := O ∩ ball z (min ((u : ℝ) / 2) ((d_key : ℝ) / 2))
    let P_hom := registeredFineSlowLiftPrice j q_dim (J + 1) cG G₀ Cχ freq Bβ B_row I_row
    let P_norm := forcedNormalLiftPrice q_dim (J + 1) B_row I_row
    let unit := registeredTerminalDrive cost feed
    let K_tot := P_hom * (∑ m : Fin (depth + 1), (unit m.val + feed m)) + P_norm * C_row
    IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ O ∧
      SlowPair J u c ξ U_z ((∑ m, U m) ∘ (e.symm : X → M)) ((∑ m, V m) ∘ (e.symm : X → M))
        ((6 : ℝ) ^ P_out * K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) /
          ((u : ℝ) ^ 3 * (1 + dist z c / (d_key : ℝ)) ^ P_out)) := by
  intro e U_z P_hom P_norm unit K_tot
  have hrad_pos : 0 < min ((u : ℝ) / 2) ((d_key : ℝ) / 2) :=
    lt_min (half_pos u.property) (half_pos d_key.property)
  have op_z : IsOpen U_z := opO.inter isOpen_ball
  have hz_Uz : z ∈ U_z := ⟨hz, mem_ball_self hrad_pos⟩
  have hUz_O : U_z ⊆ O := inter_subset_left
  have hUz_bu : U_z ⊆ ball z ((u : ℝ) / 2) :=
    inter_subset_right.trans (ball_subset_ball (min_le_left _ _))
  have hUz_bd : U_z ⊆ ball z ((d_key : ℝ) / 2) :=
    inter_subset_right.trans (ball_subset_ball (min_le_right _ _))
  refine ⟨op_z, hz_Uz, hUz_O, ?_⟩
  have hpos_met : ∀ p : S, p ≠ 0 → 0 < met p p := by rw [← hmet]; exact N₁.positive c hc
  have hσ_ne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have he_atl : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hrep0_raw : RegisteredSlotRepresentatives j met site.σ (site.reference ∘ (e.symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e Ω (gate 0)
      (ordinaryReturnCovectors c u β carrier (A 0) (B 0) (a 0) (b 0)) carrier R I (U 0) (V 0) := by
    dsimp only [e]
    simpa only [↓reduceIte, Fin.val_zero] using hreps 0
  obtain ⟨u₀, v₀, w₀, z₀, hU0_eq, hV0_eq, _, _, _, _, _, _, _, _, hrep_hom0, hrep_norm0⟩ :=
    registered_terminal_first_split site.reference site.smooth e he_atl j met hpos_met hσ_ne
      c (u : ℝ) β carrier N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      (gate 0) (ordinaryReturnCovectors c u β carrier (A 0) (B 0) (a 0) (b 0))
      R I 0 0 R I opΩ insideΩ hcomp0 hheld0 (fun _ _ ↦ ⟨(zero_add _).symm, (zero_add _).symm⟩)
      hoff0 hcar hreg0 hRsm hIsm (U 0) (V 0) (hUsm 0) (hVsm 0) hUsupp0 hVsupp0 geo_ref hrep0_raw
  have hgeo' : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (e.symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ := by rw [stress]; exact geo
  have hgeo'_O : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (e.symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      O O ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ :=
    { smooth := hgeo'.smooth.mono hOΩ
      immersion := fun x hx ↦ hgeo'.immersion x (hOΩ hx)
      gram := fun x hx ↦ hgeo'.gram x (hOZ hx)
      position := fun k hk x hx ↦ hgeo'.position k hk x (hOZ hx)
      rowSmooth := hgeo'.rowSmooth.mono hOΩ
      onto := fun x hx ↦ hgeo'.onto x (hOΩ hx)
      reading := fun x hx ↦ hgeo'.reading x (hOΩ hx)
      normal := fun x hx ↦ hgeo'.normal x (hOΩ hx)
      components := fun x ↦ (hgeo'.components x).mono hOΩ
      rows := fun d hd1 hd x hx ↦ hgeo'.rows d hd1 hd x (hOZ hx)
      frameSmooth := hgeo'.frameSmooth.mono hOΩ
      strengthSmooth := hgeo'.strengthSmooth.mono hOΩ
      inverse := fun x hx ↦ hgeo'.inverse x (hOZ hx)
      frameJets := fun k hk x hx ↦ hgeo'.frameJets k hk x (hOZ hx) }
  have hrep_hom_N1 : ∀ m : Fin (depth + 1),
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ (site.reference ∘ (e.symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e O (gate m.val)
        (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) (A m) (B m) (a m) (b m))
        (doubleVisitPhase u c ξ) 0 0 (if m = 0 then u₀ else U m) (if m = 0 then v₀ else V m) := by
    intro m
    rw [stress, hmet]
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      exact registeredSlotRepresentatives_congr_carrier j met site.σ (site.reference ∘ (e.symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e opO hOΩ
        c u β (gate 0) (A 0) (B 0) (a 0) (b 0) carrier (doubleVisitPhase u c ξ) hphase 0 0 u₀ v₀ hrep_hom0
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hrm : RegisteredSlotRepresentatives j met site.σ (site.reference ∘ (e.symm : X → M))
          N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e Ω (gate m.val)
          (ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m)) carrier 0 0 (U m) (V m) := by
        simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h hm] using hreps m
      exact registeredSlotRepresentatives_congr_carrier j met site.σ (site.reference ∘ (e.symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e opO hOΩ
        c u β (gate m.val) (A m) (B m) (a m) (b m) carrier (doubleVisitPhase u c ξ) hphase 0 0 (U m) (V m) hrm
  have hrep_norm_N1 :
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ (site.reference ∘ (e.symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e O (gate 0)
        (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) 0 0 0 0)
        (doubleVisitPhase u c ξ) R I w₀ z₀ := by
    rw [stress, hmet]
    exact registeredSlotRepresentatives_congr_carrier j met site.σ (site.reference ∘ (e.symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim)) e opO hOΩ
      c u β (gate 0) 0 0 0 0 carrier (doubleVisitPhase u c ξ) hphase R I w₀ z₀ hrep_norm0
  -- Hom-edges on `U_z`
  have hu3_pos : 0 < (u : ℝ) ^ 3 := pow_pos u.property 3
  have hpow_η_le : site.amplitude ^ (-(3 : ℝ) * par.η) ≤ site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith [par.beta_pos])
  have hunit_nn : ∀ s, 0 ≤ unit s := (registered_terminal_driven_balance par cost feed nc nf).1
  have hPhom0 : 0 ≤ P_hom := by unfold P_hom registeredFineSlowLiftPrice; exact abs_nonneg _
  have hPnorm0 : 0 ≤ P_norm := forcedNormalLiftPrice_nonneg q_dim (J + 1) B_row I_row
  have hwu_pos : 0 < 1 + dist z c / (u : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg u.property.le)
  have hwd_pos : 0 < 1 + dist z c / (d_key : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg d_key.property.le)
  have h46_ratio :
      (4 : ℝ) ^ P_out / (1 + dist z c / (u : ℝ)) ^ P_out ≤
      (6 : ℝ) ^ P_out / (1 + dist z c / (d_key : ℝ)) ^ P_out := by
    have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
      have hsq : (4 * Real.sqrt 2 : ℝ) ^ 2 ≤ 6 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hwd_le : 1 + dist z c / (d_key : ℝ) ≤ Real.sqrt 2 * (1 + dist z c / (u : ℝ)) := by
      have hs2_1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : dist z c / (d_key : ℝ) ≤ Real.sqrt 2 * (dist z c / (u : ℝ)) := by
        rw [div_le_iff₀ d_key.property]
        calc
          dist z c = (dist z c / (u : ℝ)) * (u : ℝ) := by field_simp [u.property.ne']
          _ ≤ (dist z c / (u : ℝ)) * (Real.sqrt 2 * (d_key : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_le_s2d (div_nonneg dist_nonneg u.property.le)
          _ = Real.sqrt 2 * (dist z c / (u : ℝ)) * (d_key : ℝ) := by ring
      nlinarith
    rw [div_le_div_iff₀ (pow_pos hwu_pos P_out) (pow_pos hwd_pos P_out)]
    calc
      (4 : ℝ) ^ P_out * (1 + dist z c / (d_key : ℝ)) ^ P_out
        ≤ (4 : ℝ) ^ P_out * (Real.sqrt 2 * (1 + dist z c / (u : ℝ))) ^ P_out :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwd_pos.le hwd_le P_out) (by positivity)
      _ = (4 * Real.sqrt 2) ^ P_out * (1 + dist z c / (u : ℝ)) ^ P_out := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (6 : ℝ) ^ P_out * (1 + dist z c / (u : ℝ)) ^ P_out :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4s2 P_out) (pow_nonneg hwu_pos.le _)
  let U_hom : Fin (depth + 1) → M → Y := fun m ↦ if m = 0 then u₀ else U m
  let V_hom : Fin (depth + 1) → M → Y := fun m ↦ if m = 0 then v₀ else V m
  have hhom_m (m : Fin (depth + 1)) :
      SlowPair J u c ξ U_z (U_hom m ∘ (e.symm : X → M)) (V_hom m ∘ (e.symm : X → M))
        ((6 : ℝ) ^ P_out * (P_hom * (unit m.val + feed m)) *
          (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) /
          ((u : ℝ) ^ 3 * (1 + dist z c / (d_key : ℝ)) ^ P_out)) := by
    have hprof_div : ∀ deg ≤ hgrade m.val,
        RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a m) (b m)
          ((u : ℝ) ^ 3 * (edgeBill m / (u : ℝ) ^ 3)) := by
      intro deg hdeg
      rw [mul_div_cancel₀ _ hu3_pos.ne']
      exact hprof m deg hdeg
    have hsp := homogeneous_edge_slowPair_attenuated_at_point (P_out := P_out) N₁ j met c hc stress hmet
      hgeo'_O op_z hUz_O hUz_bu Subset.rfl Subset.rfl hOdom hOZ order fits narrow hu1 hfitEll hcg hhg paid β ξ
      hright hfreq (A m) (B m) (a m) (b m) (gate m.val) (hgradeGe m) (hPgrade m) (hcut m) hprof_div
      (U_hom m) (V_hom m) (hrep_hom_N1 m)
    refine hsp.increase ?_
    have hed0 : 0 ≤ edgeBill m :=
      (apply_nonneg _ _).trans ((hprof m 0 (Nat.zero_le _) |>.2 0 (Nat.zero_le _)).2.1)
    have hed_le : edgeBill m ≤ (unit m.val + feed m) *
        (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) :=
      (hedgeLe m).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_η_le hsrc0) (add_nonneg (hunit_nn m.val) (nf m)))
    calc
      (4 : ℝ) ^ P_out * P_hom * (edgeBill m / (u : ℝ) ^ 3) / (1 + dist z c / (u : ℝ)) ^ P_out
        = (P_hom * (edgeBill m / (u : ℝ) ^ 3)) * ((4 : ℝ) ^ P_out / (1 + dist z c / (u : ℝ)) ^ P_out) := by ring
      _ ≤ (P_hom * ((unit m.val + feed m) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3)) *
          ((6 : ℝ) ^ P_out / (1 + dist z c / (d_key : ℝ)) ^ P_out) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hed_le hu3_pos.le) hPhom0)
            h46_ratio
            (div_nonneg (by positivity) (pow_nonneg hwu_pos.le _))
            (mul_nonneg hPhom0 (div_nonneg (mul_nonneg (add_nonneg (hunit_nn m.val) (nf m))
              (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0)) hu3_pos.le))
      _ = _ := by ring
  have hsum_hom := slowPair_finset_sum op_z Finset.univ
    (fun m ↦ U_hom m ∘ (e.symm : X → M)) (fun m ↦ V_hom m ∘ (e.symm : X → M)) _
    (fun m _ ↦ hhom_m m)
  -- Forced normal edge-0 on `U_z`
  have hnorm_sp := forced_normal_zero_covector_slowPair_attenuated_at_point (P_out := P_out)
    N₁ met c hc hmet op_z hUz_O hUz_bd Subset.rfl hOdom hOZ (narrow.trans hfitEll)
    (by omega) paid (geo_ref.smooth.mono hOΩ) β ξ (gate 0) R I w₀ z₀
    (hRsm.mono hOΩ) (hIsm.mono hOΩ)
    (mul_nonneg hCrow0 (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0)) hR_pt hI_pt hrep_norm_N1
  have hnorm_le :
      P_norm * ((2 : ℝ) ^ P_out * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) /
          (1 + dist z c / (d_key : ℝ)) ^ P_out) / (u : ℝ) ^ 2 ≤
      (6 : ℝ) ^ P_out * (P_norm * C_row) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) /
        ((u : ℝ) ^ 3 * (1 + dist z c / (d_key : ℝ)) ^ P_out) := by
    have h26 : (2 : ℝ) ^ P_out ≤ (6 : ℝ) ^ P_out := pow_le_pow_left₀ (by norm_num) (by norm_num) P_out
    have hu23 : ((u : ℝ) ^ 2)⁻¹ ≤ ((u : ℝ) ^ 3)⁻¹ := by
      rw [inv_le_inv₀ (sq_pos_of_pos u.property) hu3_pos]
      nlinarith [sq_nonneg (u : ℝ), u.property, hu1]
    have hfac1 : (2 : ℝ) ^ P_out * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) ≤
        (6 : ℝ) ^ P_out * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) :=
      mul_le_mul h26 (mul_le_mul_of_nonneg_right hpow_η_le hsrc0)
        (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0) (by positivity)
    have hbase_nn : 0 ≤ P_norm * C_row / (1 + dist z c / (d_key : ℝ)) ^ P_out :=
      div_nonneg (mul_nonneg hPnorm0 hCrow0) (pow_nonneg hwd_pos.le _)
    calc
      P_norm * ((2 : ℝ) ^ P_out * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) /
          (1 + dist z c / (d_key : ℝ)) ^ P_out) / (u : ℝ) ^ 2
        = (P_norm * C_row / (1 + dist z c / (d_key : ℝ)) ^ P_out) *
            ((2 : ℝ) ^ P_out * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) * ((u : ℝ) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]; ring
      _ ≤ (P_norm * C_row / (1 + dist z c / (d_key : ℝ)) ^ P_out) *
            ((6 : ℝ) ^ P_out * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val)) * ((u : ℝ) ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hbase_nn) hu23
            (inv_nonneg.mpr (sq_nonneg _))
            (mul_nonneg hbase_nn (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0)))
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hcomb := slowPair_add op_z hsum_hom (hnorm_sp.increase hnorm_le)
  have hU_eq : ((∑ m, U_hom m ∘ (e.symm : X → M)) + w₀ ∘ (e.symm : X → M)) =
      ((∑ m, U m) ∘ (e.symm : X → M)) := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, Finset.sum_apply]
    have hsplit_hom : (∑ m : Fin (depth + 1), U_hom m (e.symm x)) =
        u₀ (e.symm x) + ∑ m ∈ Finset.univ.erase 0, U m (e.symm x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1)))]
      simp only [U_hom, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.ne_of_mem_erase hm, ↓reduceIte]
    have hsplit_U : (∑ m : Fin (depth + 1), U m (e.symm x)) =
        U 0 (e.symm x) + ∑ m ∈ Finset.univ.erase 0, U m (e.symm x) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1)))).symm
    rw [hsplit_hom, hsplit_U, hU0_eq]
    change u₀ (e.symm x) + (∑ m ∈ Finset.univ.erase 0, U m (e.symm x)) + w₀ (e.symm x) =
      (u₀ (e.symm x) + w₀ (e.symm x)) + ∑ m ∈ Finset.univ.erase 0, U m (e.symm x)
    abel
  have hV_eq : ((∑ m, V_hom m ∘ (e.symm : X → M)) + z₀ ∘ (e.symm : X → M)) =
      ((∑ m, V m) ∘ (e.symm : X → M)) := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, Finset.sum_apply]
    have hsplit_hom : (∑ m : Fin (depth + 1), V_hom m (e.symm x)) =
        v₀ (e.symm x) + ∑ m ∈ Finset.univ.erase 0, V m (e.symm x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1)))]
      simp only [V_hom, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.ne_of_mem_erase hm, ↓reduceIte]
    have hsplit_V : (∑ m : Fin (depth + 1), V m (e.symm x)) =
        V 0 (e.symm x) + ∑ m ∈ Finset.univ.erase 0, V m (e.symm x) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1)))).symm
    rw [hsplit_hom, hsplit_V, hV0_eq]
    change v₀ (e.symm x) + (∑ m ∈ Finset.univ.erase 0, V m (e.symm x)) + z₀ (e.symm x) =
      (v₀ (e.symm x) + z₀ (e.symm x)) + ∑ m ∈ Finset.univ.erase 0, V m (e.symm x)
    abel
  rw [hU_eq, hV_eq] at hcomb
  refine hcomb.increase (le_of_eq ?_)
  dsimp only [K_tot]
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end PointwiseAttenuatedSlowPair

/-! ## Section 4: Unified `c = c_pkt` Weighted Gates & Master Single-Letter Closure (`i : Fin 3`) -/

section WeightedMasterClosure

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

universe uIdx uCut

variable {n q : ℕ} {M : Type uM} {idx : Type uIdx} {Cut : Type uCut}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "S₀" => StressCoordinateModel n

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
private theorem grade_le_rect2_snd_w
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) {N_ord depth G_ord : ℕ} (hdepth : 2 ≤ depth) :
    G_ord ≤ (registeredPrimaryRectangles grid N_ord G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd := by
  let extra := registeredPrimarySectionSlots grid
  let J2 := registeredPrimaryOrder grid extra N_ord G_ord (depth + 1 - 2)
  have hmono : Monotone (registeredPrimaryOrder grid extra N_ord G_ord) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hst := (registered_primary_orders grid extra N_ord G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
    have h1 : registeredPrimaryOrder grid extra N_ord G_ord k + 1 ≤
        registeredPrimaryOrder grid extra N_ord G_ord (k + 1) := by simpa using hst.2.2.2
    omega
  have hGJ : G_ord ≤ J2 := by
    have h0 := hmono (Nat.zero_le (depth + 1 - 2))
    simpa [J2, registeredPrimaryOrder] using h0
  have hmem : (J2, J2 + 1) ∈ registeredPrimaryRectangles grid N_ord G_ord (depth + 1) ⟨2, by omega⟩ :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have hsup : J2 + 1 ≤ (registeredPrimaryRectangles grid N_ord G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd :=
    Finset.le_sup (f := Prod.snd) hmem
  omega

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
private theorem physicalSourceRowGeometry_mono_sample_order_w
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {dim ord ord' : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G_map : X → Y}
    {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z Z' : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G_map frame strength Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (hZ : Z' ⊆ Z) (hord : ord' ≤ ord) :
    PhysicalSourceRowGeometry j μ G_map frame strength Ω Z' ℓ Δ ord' cG G₀ R₀ R_B F₀ E₀ where
  smooth := geo.smooth
  immersion := geo.immersion
  gram := fun x hx ↦ geo.gram x (hZ hx)
  position := fun j hj x hx ↦ geo.position j (hj.trans hord) x (hZ hx)
  rowSmooth := geo.rowSmooth
  onto := geo.onto
  reading := geo.reading
  normal := geo.normal
  components := geo.components
  rows := fun d hd1 hd x hx ↦ geo.rows d hd1 (hd.trans hord) x (hZ hx)
  frameSmooth := geo.frameSmooth
  strengthSmooth := geo.strengthSmooth
  inverse := fun x hx ↦ geo.inverse x (hZ hx)
  frameJets := fun j hj x hx ↦ geo.frameJets j (hj.trans hord) x (hZ hx)

omit [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
private theorem purchasedNormalRowBounds_mono_w
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {dim ord : ℕ} {F : M → Y} {chart : OpenPartialHomeomorph M X} {σ : ℝ}
    {N₁ : NormalMeanChart S dim F chart σ} {met : S ≃L[ℝ] StrongDual ℝ S}
    {Z Z' : Set X} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ met ord Z t B I) (hZ : Z' ⊆ Z) :
    PurchasedNormalRowBounds N₁ met ord Z' t B I :=
  ⟨fun x hx ↦ paid.1 x (hZ hx), fun v hv U hU ↦ paid.2 v hv U (hU.trans hZ)⟩

omit [BoundarylessManifold IM M] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] in
private theorem local_phase_eq_of_eqOn_collar_w
    (site : MixedPhysicalSite Key idx n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (o : idx) (key : Key)
    (ξ : StrongDual ℝ X) (c : X) {r_in r_out : ℝ} (hlt : r_in < r_out)
    (hballTgt : closedBall c r_out ⊆ (site.chart o).target)
    (hballRim : (site.chart o).symm '' closedBall c r_out ⊆ rim.body o)
    (registered : Set.EqOn (phase key)
      (rim.affine site.center site.scale o ξ (-(ξ c))).phase
      ((site.chart o).symm '' closedBall c r_out)) :
    let L := site.withMaterialPhases phase wave
    ∀ x ∈ closedBall c r_in, L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c) := by
  intro L x hx
  let e := site.chart o
  let ext := rim.affine site.center site.scale o ξ (-(ξ c))
  have hx_ball : x ∈ ball c r_out := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hlt)
  have hlocal_eq : L.phase o key =ᶠ[𝓝 x] ext.phase ∘ (e.symm : X → M) := by
    filter_upwards [isOpen_ball.mem_nhds hx_ball] with z hz
    exact registered ⟨z, ball_subset_closedBall hz, rfl⟩
  have hins : x ∈ (rim.localAffine site.center site.scale o ξ (-(ξ c))).body :=
    ⟨e.symm x, hballRim ⟨x, ball_subset_closedBall hx_ball, rfl⟩,
      e.right_inv (hballTgt (ball_subset_closedBall hx_ball))⟩
  refine hlocal_eq.trans ((ext.body_germ hins).symm.trans ?_)
  filter_upwards with z
  change ξ z + -(ξ c) = ξ (z - c)
  rw [map_sub, sub_eq_add_neg]

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Single pre-state amplitude entry cap for unified `c = c_pkt` weighted gates
(`w_g := 4 * R_supp * d₀`, `ρ := h ^ par.β`, `bχ = 4 * √2 * R_supp * d₀ * h ^ (-par.β) ≤ 8 * R_supp * d₀ * h ^ (-par.β)`). -/
def prestateWeightedBallRoomEntry (n : ℕ) (R_supp : ℝ) (hR : 1 ≤ R_supp)
    (stage J : ℕ) (B_row I_row : ℝ) : Pos :=
  let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
  let c1 := fixedSourceThreshold 2 (blockExponent stage) 1
  let c2 := fixedSourceThreshold ((64 * 128 / 33 : ℝ) * R_supp) (blockExponent stage / 5120) 1
  let c3 := fixedSourceThreshold (C_proj * ((16 * 128 / 33 : ℝ) * R_supp)) (blockExponent stage / 5120) (1 / 2)
  ⟨min c1 (min c2 c3), by
    have hR0 : 0 ≤ R_supp := zero_le_one.trans hR
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have he : 0 < blockExponent stage := blockExponent_pos stage
    have he5 : 0 < blockExponent stage / 5120 := div_pos he (by norm_num)
    exact lt_min
      (fixedSourceThreshold_spec (by norm_num) he zero_lt_one).1
      (lt_min
        (fixedSourceThreshold_spec (by positivity) he5 zero_lt_one).1
        (fixedSourceThreshold_spec (by positivity) he5 (by norm_num)).1)⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- **Unified `c = c_pkt` Weighted Nested Gates & Clock (`slot_nested_gates_and_clock_weighted`)**:
Uses `w_g := 4 * R_supp * d₀` (`d₀ := √(h ^ blockExponent stage)`) and `ρ := h ^ par.β`, yielding:
- `bχ = 4 * √2 * R_supp * d₀ * h ^ (-par.β) ≤ 8 * R_supp * d₀ * h ^ (-par.β)`,
- `R_ann = bχ / 4 = √2 * R_supp * d₀ * h ^ (-par.β)`,
- `gate m = 1` on ALL of `closedBall c (R_supp * d₀ * h ^ (-par.β))` for **BOTH Band-0 AND Band-1**,
- `(u / R_ann) ^ M_ann ≤ h ^ (7 * (e / 5120))` for **BOTH Band-0 AND Band-1**! -/
theorem slot_nested_gates_and_clock_weighted
    {stage depth : ℕ}
    (site : MixedPhysicalSite Key idx n M)
    (par : PhysicalFeedbackParameters n stage)
    (R_supp : ℝ) (hRsupp1 : 1 ≤ R_supp)
    (J : ℕ) (B_row I_row : ℝ)
    (hgrade : ℕ → ℕ)
    {Cχ : ℝ} (hCχ_gate : ∀ (c : X) (w_g : Pos) (ρ : ℝ) (hρ : 0 < ρ),
      let bχ : Pos := ⟨(registeredPrimaryWidth w_g : ℝ) / ρ, div_pos (registeredPrimaryWidth w_g).property hρ⟩
      ∀ m : Fin (depth + 1),
        ForcingJet (hgrade m.val + 1) bχ univ univ (historyVisitMask c w_g ρ m.val) Cχ)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (c : X)
    (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (w : Pos) (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (henter : site.amplitude ≤ (prestateWeightedBallRoomEntry n R_supp hRsupp1 stage J B_row I_row : ℝ)) :
    let h := site.amplitude
    let e := blockExponent stage
    let d : Pos := ⟨Real.sqrt (h ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let M_ann : ℕ := max 1 (historyProfileMoments par)
    ∃ (u bχ R_ann : Pos) (gate : ℕ → X → ℝ),
      (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ^ 2 ≤ 2 * (u : ℝ) ^ 2 ∧
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) ∧
      (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) ∧
      (d : ℝ) ≤ 1 ∧ (u : ℝ) ≤ 1 ∧ (w : ℝ) ≤ 1 ∧
      (d : ℝ) ^ 2 ≤ (w : ℝ) ∧
      (u : ℝ) ≤ (bχ : ℝ) ∧ (u : ℝ) ≤ (w : ℝ) ∧
      2 * (bχ : ℝ) < (w : ℝ) / 2 ∧
      (bχ : ℝ) ≤ 8 * R_supp * Real.sqrt (h ^ e) * h ^ (-par.β) ∧
      (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 ∧
      (∀ m, ContDiff ℝ ∞ (gate m)) ∧
      (∀ m, HasCompactSupport (gate m)) ∧
      (∀ m, tsupport (gate m) ⊆ closedBall c (bχ : ℝ)) ∧
      (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) ∧
      (∀ m, ∀ x ∈ tsupport (fderiv ℝ (gate m)), (R_ann : ℝ) ≤ dist x c) ∧
      (∀ x ∈ closedBall c (R_supp * Real.sqrt (h ^ e) * h ^ (-par.β)),
        x ∈ closedBall c (bχ : ℝ) ∧ ∀ m, gate m x = 1) ∧
      (∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ) := by
  intro h e d M_ann
  have hh : 0 < h := site.positive
  have hh1 : h ≤ 1 := site.small
  have he_pos : 0 < e := blockExponent_pos stage
  have hR0 : 0 ≤ R_supp := zero_le_one.trans hRsupp1
  have hRp : 0 < R_supp := zero_lt_one.trans_le hRsupp1
  let meshPos : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh e)⟩
  have hd_le_mesh : (d : ℝ) ≤ (meshPos : ℝ) := by
    apply Real.sqrt_le_sqrt
    rcases hband with h0 | h1
    · rw [h0]
    · rw [h1]; exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [par.beta_pos])
  have hmesh1 : (meshPos : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (Real.rpow_le_one hh.le hh1 he_pos.le)
  have hd1 : (d : ℝ) ≤ 1 := hd_le_mesh.trans hmesh1
  obtain ⟨u, hpulse, hd2_le_2u2, hu2_le_2d2, _, _⟩ :=
    owner_harmonic_clock meshPos d hd_le_mesh hmesh1 k hk_pos hk_le
  have hd_le_s2u : (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) := by
    have hsq : (d : ℝ) ^ 2 ≤ (Real.sqrt 2 * (u : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hd2_le_2u2
    exact (sq_le_sq₀ d.property.le (mul_nonneg (Real.sqrt_nonneg 2) u.property.le)).mp hsq
  have hu_le_s2d : (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) := by
    have hsq : (u : ℝ) ^ 2 ≤ (Real.sqrt 2 * (d : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hu2_le_2d2
    exact (sq_le_sq₀ u.property.le (mul_nonneg (Real.sqrt_nonneg 2) d.property.le)).mp hsq
  have hu_le_s2mesh : (u : ℝ) ≤ Real.sqrt 2 * (meshPos : ℝ) :=
    hu_le_s2d.trans (mul_le_mul_of_nonneg_left hd_le_mesh (Real.sqrt_nonneg _))
  have hcap1 : h ≤ fixedSourceThreshold 2 e 1 := henter.trans (min_le_left _ _)
  have hcap2 : h ≤ fixedSourceThreshold ((64 * 128 / 33 : ℝ) * R_supp) (e / 5120) 1 :=
    (henter.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcap3 : h ≤ fixedSourceThreshold
      (registeredActualProjectionPrice n (J + 1) B_row I_row * ((16 * 128 / 33 : ℝ) * R_supp)) (e / 5120) (1 / 2) :=
    (henter.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hu1 : (u : ℝ) ≤ 1 := by
    have h2he : 2 * h ^ e ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := 2) (ε := e) (target := 1)
        (by norm_num) he_pos zero_lt_one).2.2 h 1 hh hcap1 zero_lt_one le_rfl 1 le_rfl 2 (by norm_num) le_rfl
      simpa [mul_comm] using hsp
    have hu2_1 : (u : ℝ) ^ 2 ≤ 1 := calc
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 := hu2_le_2d2
      _ ≤ 2 * (meshPos : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.le hd_le_mesh 2) (by norm_num)
      _ = 2 * h ^ e := by simp only [meshPos, Real.sq_sqrt (Real.rpow_nonneg hh.le e)]
      _ ≤ 1 := h2he
    exact (sq_le_sq₀ u.property.le zero_le_one).mp (by simpa using hu2_1)
  have hw1 : (w : ℝ) ≤ 1 := by
    rw [scaleW]
    have hr1 : h ^ (e / 2 - e / 640) ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith)
    nlinarith
  let w_g : Pos := ⟨4 * R_supp * (meshPos : ℝ), by positivity⟩
  let ρ : ℝ := h ^ par.β
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hh _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one hh.le hh1 par.beta_pos.le
  let d₀ := registeredPrimaryWidth w_g
  have hd₀_eq : (d₀ : ℝ) = 4 * Real.sqrt 2 * R_supp * (meshPos : ℝ) := by
    have hsq : (d₀ : ℝ) ^ 2 = (4 * Real.sqrt 2 * R_supp * (meshPos : ℝ)) ^ 2 := by
      have h1 := registeredPrimaryWidth_sq w_g
      dsimp only [d₀, w_g] at h1 ⊢
      rw [h1]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hs2]
    exact (sq_eq_sq₀ d₀.property.le (by positivity)).mp hsq
  let bχ : Pos := ⟨(d₀ : ℝ) / ρ, div_pos d₀.property hρ_pos⟩
  let R_ann : Pos := ⟨(bχ : ℝ) / 4, div_pos bχ.property (by norm_num)⟩
  let gate : ℕ → X → ℝ := fun m ↦ historyVisitMask c w_g ρ m
  have hbχ_eq : (bχ : ℝ) = 4 * Real.sqrt 2 * R_supp * (meshPos : ℝ) * h ^ (-par.β) := by
    change (d₀ : ℝ) / ρ = _
    rw [hd₀_eq, Real.rpow_neg hh.le, div_eq_mul_inv]
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by
    have hsq : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hubχ : (u : ℝ) ≤ (bχ : ℝ) := by
    have hβ1 : 1 ≤ h ^ (-par.β) := by
      rw [Real.rpow_neg hh.le]; exact (one_le_inv₀ hρ_pos).mpr hρ_le1
    calc
      (u : ℝ) ≤ Real.sqrt 2 * (meshPos : ℝ) := hu_le_s2mesh
      _ ≤ 4 * Real.sqrt 2 * R_supp * (meshPos : ℝ) * h ^ (-par.β) := by
          have h1 : 1 ≤ 4 * R_supp * h ^ (-par.β) := by nlinarith [hRsupp1, hβ1]
          have h2 : 0 ≤ Real.sqrt 2 * (meshPos : ℝ) := by positivity
          nlinarith
      _ = (bχ : ℝ) := hbχ_eq.symm
  have hbχ_le_mesh : (bχ : ℝ) ≤ 8 * R_supp * Real.sqrt (h ^ e) * h ^ (-par.β) := by
    rw [hbχ_eq]
    change 4 * Real.sqrt 2 * R_supp * Real.sqrt (h ^ e) * h ^ (-par.β) ≤ _
    have hpos : 0 ≤ R_supp * Real.sqrt (h ^ e) * h ^ (-par.β) := by positivity
    nlinarith [hs2_le2, hpos]
  have hmesh_rpow : (meshPos : ℝ) = h ^ (e / 2) := by
    change Real.sqrt (h ^ e) = h ^ (e / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hscaleW' : (w : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 := scaleW
  have hbχ_over_w : (bχ : ℝ) / (w : ℝ) ≤ (8 * 128 / 33 : ℝ) * R_supp * h ^ (e / 5120) := by
    have hβ_le : par.β ≤ e / 8192 := by linarith [par.fine_width]
    have hbχ_hi : (bχ : ℝ) ≤ 8 * R_supp * h ^ (e / 2 - e / 640 + e / 5120) := by
      have h1 : (bχ : ℝ) ≤ 8 * R_supp * h ^ (e / 2 - par.β) := by
        refine hbχ_le_mesh.trans_eq ?_
        change 8 * R_supp * (meshPos : ℝ) * h ^ (-par.β) = _
        rw [hmesh_rpow, mul_assoc, ← Real.rpow_add hh]; congr 2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)) (by positivity))
    have hrpow_split : h ^ (e / 2 - e / 640 + e / 5120) =
        h ^ (e / 2 - e / 640) * h ^ (e / 5120) := Real.rpow_add hh _ _
    calc
      (bχ : ℝ) / (w : ℝ) ≤ (8 * R_supp * h ^ (e / 2 - e / 640 + e / 5120)) / (w : ℝ) :=
        div_le_div_of_nonneg_right hbχ_hi w.property.le
      _ = (8 * 128 / 33 : ℝ) * R_supp * h ^ (e / 5120) := by
        rw [hrpow_split, hscaleW']
        have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
        field_simp [hpos']
  have h2bχ_lt_w2 : 2 * (bχ : ℝ) < (w : ℝ) / 2 := by
    have h8 : 8 * ((bχ : ℝ) / (w : ℝ)) ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := (64 * 128 / 33 : ℝ) * R_supp) (ε := e / 5120)
        (target := 1) (by positivity) (div_pos he_pos (by norm_num)) zero_lt_one).2.2
        h 1 hh hcap2 zero_lt_one le_rfl 1 le_rfl ((64 * 128 / 33 : ℝ) * R_supp) (by positivity) le_rfl
      rw [one_mul, pow_one] at hsp
      calc
        8 * ((bχ : ℝ) / (w : ℝ)) ≤ 8 * ((8 * 128 / 33 : ℝ) * R_supp * h ^ (e / 5120)) :=
          mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)
        _ = h ^ (e / 5120) * ((64 * 128 / 33 : ℝ) * R_supp) := by ring
        _ ≤ 1 := hsp
    have h8' : 8 * (bχ : ℝ) ≤ (w : ℝ) :=
      (div_le_one w.property).mp (by rw [mul_div_assoc]; exact h8)
    linarith [bχ.property]
  have huw : (u : ℝ) ≤ (w : ℝ) := by linarith [hubχ, bχ.property, h2bχ_lt_w2]
  have hd2_le_w : (d : ℝ) ^ 2 ≤ (w : ℝ) := by
    have hu2_le_u : (u : ℝ) ^ 2 ≤ (u : ℝ) := by nlinarith [u.property, hu1]
    linarith [hd2_le_2u2, hu2_le_u, hubχ, h2bχ_lt_w2, w.property]
  have hu_over_w : (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have h1 : (u : ℝ) / (w : ℝ) ≤ (Real.sqrt 2 * h ^ (e / 2)) / (w : ℝ) := by
      rw [← hmesh_rpow]; exact div_le_div_of_nonneg_right hu_le_s2mesh w.property.le
    have hsplit : h ^ (e / 2) = h ^ (e / 2 - e / 640) * h ^ (e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have heq : (Real.sqrt 2 * h ^ (e / 2)) / (w : ℝ) = (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (e / 640) := by
      rw [hsplit, hscaleW']
      have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
      field_simp [hpos']
    exact (h1.trans_eq heq).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)) (by positivity))
  have hu_over_Rann_pow : ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have hRann_eq : (R_ann : ℝ) = Real.sqrt 2 * R_supp * (meshPos : ℝ) * h ^ (-par.β) := by
      change (bχ : ℝ) / 4 = _; rw [hbχ_eq]; ring
    have h1 : (u : ℝ) / (R_ann : ℝ) ≤ h ^ par.β := by
      rw [hRann_eq, div_le_iff₀ (by positivity)]
      calc
        (u : ℝ) ≤ Real.sqrt 2 * (meshPos : ℝ) := hu_le_s2mesh
        _ ≤ Real.sqrt 2 * R_supp * (meshPos : ℝ) := by
            have : 0 ≤ Real.sqrt 2 * (meshPos : ℝ) := by positivity
            nlinarith [hRsupp1]
        _ = h ^ par.β * (Real.sqrt 2 * R_supp * (meshPos : ℝ) * h ^ (-par.β)) := by
            rw [Real.rpow_neg hh.le]; field_simp [hρ_pos.ne']
    have hpow : ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ h ^ ((M_ann : ℝ) * par.β) := by
      calc
        ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ (h ^ par.β) ^ M_ann :=
          pow_le_pow_left₀ (div_nonneg u.property.le R_ann.property.le) h1 M_ann
        _ = h ^ ((M_ann : ℝ) * par.β) := by rw [← Real.rpow_mul_natCast hh.le, mul_comm]
    have hmom := (history_profile_moments par).1
    have hMge : (historyProfileMoments par : ℝ) ≤ (M_ann : ℝ) := by
      exact_mod_cast le_max_right 1 (historyProfileMoments par)
    have hexp : 7 * (e / 5120) ≤ (M_ann : ℝ) * par.β :=
      hmom.le.trans (mul_le_mul_of_nonneg_right hMge par.beta_pos.le)
    have h2 : (1 : ℝ) ≤ 128 * Real.sqrt 2 / 33 := by nlinarith [hs2_ge1]
    exact (hpow.trans (Real.rpow_le_rpow_of_exponent_ge hh hh1 hexp)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hh.le _) h2)
  have hproj_small : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 := by
    let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have hsp := (fixedSourceThreshold_spec (K := C_proj * ((16 * 128 / 33 : ℝ) * R_supp)) (ε := e / 5120)
      (target := 1 / 2) (by positivity) (div_pos he_pos (by norm_num)) (by norm_num)).2.2
      h 1 hh hcap3 zero_lt_one le_rfl 1 le_rfl (C_proj * ((16 * 128 / 33 : ℝ) * R_supp)) (by positivity) le_rfl
    rw [one_mul, pow_one] at hsp
    calc
      C_proj * (2 * (bχ : ℝ) / (w : ℝ)) = C_proj * (2 * ((bχ : ℝ) / (w : ℝ))) := by ring
      _ ≤ C_proj * (2 * ((8 * 128 / 33 : ℝ) * R_supp * h ^ (e / 5120))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)) hCp
      _ = h ^ (e / 5120) * (C_proj * ((16 * 128 / 33 : ℝ) * R_supp)) := by ring
      _ ≤ 1 / 2 := hsp
  have hgate_supp (m : ℕ) : tsupport (gate m) ⊆ closedBall c (bχ : ℝ) := by
    intro x hx
    have hnorm : ‖ρ • siteOffset d₀ x c‖ < 1 :=
      (history_visit_norm c w_g ρ m hx).trans_lt (history_visit_radius _).2.1
    rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
      Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc] at hnorm
    have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
      change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹; field_simp [d₀.property.ne', hρ_pos.ne']
    rw [hinv] at hnorm
    exact mem_closedBall.mpr (by
      rw [dist_eq_norm]
      simpa only [mul_one] using ((inv_mul_lt_iff₀ bχ.property).mp hnorm).le)
  have hgate_comp (m : ℕ) : HasCompactSupport (gate m) :=
    (isCompact_closedBall c (bχ : ℝ)).of_isClosed_subset (isClosed_tsupport _) (hgate_supp m)
  have hgate_nested (m : ℕ) (x : X) (hx : x ∈ tsupport (gate m)) : gate (m + 1) x = 1 :=
    (history_visit_nested c w_g ρ m hx).eq_of_nhds
  have hrad_mono : ∀ l : ℕ, (1 / 4 : ℝ) ≤ historyVisitRadius l := by
    intro l; induction l with
    | zero => simp [historyVisitRadius]
    | succ l ih => exact ih.trans (history_visit_radius l).2.2.le
  have hgate_ann (m : ℕ) (x : X) (hx : x ∈ tsupport (fderiv ℝ (gate m))) : (R_ann : ℝ) ≤ dist x c := by
    by_contra hlt; push Not at hlt
    have hnorm_lt : ‖ρ • siteOffset d₀ x c‖ < 1 / 4 := by
      rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
      have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
        change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹; field_simp [d₀.property.ne', hρ_pos.ne']
      rw [hinv]
      have h1 : (bχ : ℝ)⁻¹ * dist x c < (bχ : ℝ)⁻¹ * ((bχ : ℝ) / 4) :=
        mul_lt_mul_of_pos_left hlt (inv_pos.mpr bχ.property)
      have h2 : (bχ : ℝ)⁻¹ * ((bχ : ℝ) / 4) = 1 / 4 := by field_simp [bχ.property.ne']
      linarith
    have hplat : gate m =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      history_visit_plateau c w_g ρ m (hnorm_lt.trans_le (hrad_mono (2 * m)))
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (hplat.fderiv.trans (Eventually.of_forall fun _ ↦ fderiv_const_apply (1 : ℝ)))) hx
  have hplateau : ∀ x ∈ closedBall c (R_supp * Real.sqrt (h ^ e) * h ^ (-par.β)),
      x ∈ closedBall c (bχ : ℝ) ∧ ∀ m, gate m x = 1 := by
    intro x hx
    have hdist : dist x c ≤ R_supp * (meshPos : ℝ) * h ^ (-par.β) := mem_closedBall.mp hx
    have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hnorm_lt : ‖ρ • siteOffset d₀ x c‖ < 1 / 4 := by
      rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
      have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
        change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹; field_simp [d₀.property.ne', hρ_pos.ne']
      rw [hinv]
      calc
        (bχ : ℝ)⁻¹ * dist x c ≤ (bχ : ℝ)⁻¹ * (R_supp * (meshPos : ℝ) * h ^ (-par.β)) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr bχ.property.le)
        _ = 1 / (4 * Real.sqrt 2) := by
            rw [hbχ_eq]
            have hβp : 0 < h ^ (-par.β) := Real.rpow_pos_of_pos hh _
            have hs2p : 0 < Real.sqrt 2 := by positivity
            field_simp [hRp.ne', meshPos.property.ne', hβp.ne', hs2p.ne']
        _ < 1 / 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hx_ball : x ∈ closedBall c (bχ : ℝ) := by
      rw [mem_closedBall]
      have h1 : (bχ : ℝ)⁻¹ * dist x c < 1 := by
        have hnorm' : (bχ : ℝ)⁻¹ * dist x c = ‖ρ • siteOffset d₀ x c‖ := by
          rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
            Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
          congr 1; change ((d₀ : ℝ) / ρ)⁻¹ = ρ * (d₀ : ℝ)⁻¹; field_simp [d₀.property.ne', hρ_pos.ne']
        rw [hnorm']; linarith
      exact ((inv_mul_lt_iff₀ bχ.property).mp h1).le.trans_eq (mul_one _)
    exact ⟨hx_ball, fun m ↦ (history_visit_plateau c w_g ρ m (hnorm_lt.trans_le (hrad_mono (2 * m)))).eq_of_nhds⟩
  exact ⟨u, bχ, R_ann, gate, hpulse, hd2_le_2u2, hu2_le_2d2, hd_le_s2u, hu_le_s2d,
    hd1, hu1, hw1, hd2_le_w, hubχ, huw, h2bχ_lt_w2, hbχ_le_mesh, hu_over_w, hu_over_Rann_pow,
    hproj_small, fun m ↦ history_visit_smooth c w_g ρ m, hgate_comp, hgate_supp, hgate_nested,
    hgate_ann, hplateau, hCχ_gate c w_g ρ hρ_pos⟩

/-- **Weighted `c = c_pkt` Single-Letter Owner Solution (`WeightedRawDrivenOwnerSolve`)**:
Extends `RawDrivenOwnerSolve` with pointwise `(1 + dist z center / d) ^ (-P_out)` attenuation of the
`SlowPair` on an open neighborhood `U_z` of every `z ∈ sample`, using the **EXACT SAME** `posMode`
and `K_slow`! -/
structure WeightedRawDrivenOwnerSolve
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm : ℝ≥0) (grade_hi P_out : ℕ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (a : Fin G.count) extends
    RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err a where
  pointwiseSlowEnvelope :
    let depth := nativeGridFeedbackDepth n r
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let tau := par.β + par.η
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let speedRaw := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
      src.value site.amplitude site.δ tau i.val)
    ∀ z ∈ sample, ∃ U_z : Set X, IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ domain ∧
      SlowPair (grade_hi + 2) u center ξ U_z
        (posMode.realField ∘ ((site.chart owner).symm : X → M))
        (posMode.imagField ∘ ((site.chart owner).symm : X → M))
        (speedRaw / ((u : ℝ) ^ 3 * (1 + dist z center / (d : ℝ)) ^ P_out))

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- General-vector Levi-Civita scale invariance: for any `a ≠ 0` and `F = a • G` on an open set `O`
where `G` is a smooth immersion, `homogeneousStress j F C x = homogeneousStress j G C x` for every
covector field `C : X → X` (not just constant directions!). -/
private theorem homogeneousStress_const_smul_general
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y) (a : ℝ) (ha : a ≠ 0) (same : F = a • G)
    {O : Set X} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ G O)
    (imm : ∀ x ∈ O, Injective (fderiv ℝ G x)) (C : X → X) {x : X} (hx : x ∈ O) :
    homogeneousStress j F C x = homogeneousStress j G C x := by
  have hconst := registered_offset_connection_scale j F G a ha same op smooth imm (C x) hx
  have hform : packetLeviCivitaForm F C x + packetLeviCivitaForm G (fun _ ↦ C x) x =
      packetLeviCivitaForm G C x + packetLeviCivitaForm F (fun _ ↦ C x) x := by
    ext u w
    change (inner ℝ (fderiv ℝ C x u) w + inner ℝ (fderiv ℝ C x w) u -
        2 * inner ℝ (((fderiv ℝ F x).adjoint.comp (fderiv ℝ F x)).inverse
          ((fderiv ℝ F x).adjoint (fderiv ℝ (fderiv ℝ F) x u w))) (C x)) +
      (inner ℝ (fderiv ℝ (fun _ : X ↦ C x) x u) w + inner ℝ (fderiv ℝ (fun _ : X ↦ C x) x w) u -
        2 * inner ℝ (((fderiv ℝ G x).adjoint.comp (fderiv ℝ G x)).inverse
          ((fderiv ℝ G x).adjoint (fderiv ℝ (fderiv ℝ G) x u w))) (C x)) =
      (inner ℝ (fderiv ℝ C x u) w + inner ℝ (fderiv ℝ C x w) u -
        2 * inner ℝ (((fderiv ℝ G x).adjoint.comp (fderiv ℝ G x)).inverse
          ((fderiv ℝ G x).adjoint (fderiv ℝ (fderiv ℝ G) x u w))) (C x)) +
      (inner ℝ (fderiv ℝ (fun _ : X ↦ C x) x u) w + inner ℝ (fderiv ℝ (fun _ : X ↦ C x) x w) u -
        2 * inner ℝ (((fderiv ℝ F x).adjoint.comp (fderiv ℝ F x)).inverse
          ((fderiv ℝ F x).adjoint (fderiv ℝ (fderiv ℝ F) x u w))) (C x))
    ring
  have hadd := congrArg (fun B ↦ (1 / 2 : ℝ) • integerFeedbackStressRead j B) hform
  rw [(integerFeedbackStressRead j).map_add, (integerFeedbackStressRead j).map_add,
    smul_add, smul_add] at hadd
  change homogeneousStress j F C x + homogeneousStress j G (fun _ ↦ C x) x =
    homogeneousStress j G C x + homogeneousStress j F (fun _ ↦ C x) x at hadd
  rw [hconst] at hadd
  exact add_right_cancel hadd

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- If a covector field `C` vanishes on a neighborhood of `x`, then `homogeneousStress j G C x = 0`. -/
private theorem homogeneousStress_zero_of_eventuallyEq
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (C : X → X) {x : X} (hC : C =ᶠ[𝓝 x] 0) :
    homogeneousStress j G C x = 0 := by
  have hCx : C x = 0 := hC.eq_of_nhds
  have hfC : fderiv ℝ C x = 0 := hC.fderiv_eq.trans (fderiv_const_apply (0 : X))
  have hform : packetLeviCivitaForm G C x = 0 := by
    ext u w
    change inner ℝ (fderiv ℝ C x u) w + inner ℝ (fderiv ℝ C x w) u -
      2 * inner ℝ (((fderiv ℝ G x).adjoint.comp (fderiv ℝ G x)).inverse
        ((fderiv ℝ G x).adjoint (fderiv ℝ (fderiv ℝ G) x u w))) (C x) = 0
    rw [hCx, hfC]
    simp
  simp only [homogeneousStress, hform, map_zero, smul_zero]

omit [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Rescale a `MaterialHaarRoom` from `(F, σ)` to `(G, τ)` via `divideNormalChart`, preserving
every field (`domain, stress, metric, row, frame, window, basis, original`) definitionally. -/
private def divideMaterialHaarRoom
    {Host : Type*} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
    {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
    {F G : M → Y} {e : OpenPartialHomeomorph M X} {σ τ : ℝ}
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) F e σ}
    (P : MaterialHaarRoom law body N₁ yc) (a : ℝ) (ha : a ≠ 0)
    (hplaced : F = a • G) (hslope : σ = a * τ) :
    MaterialHaarRoom law body (divideNormalChart N₁ a ha hplaced hslope) yc where
  count := P.count
  positiveCount := P.positiveCount
  sheet := P.sheet
  arity := P.arity
  mark := P.mark
  graph := P.graph
  coordinates := P.coordinates
  window := P.window
  openWindow := P.openWindow
  atCenter := P.atCenter
  basis := P.basis
  samplingRadius := P.samplingRadius
  radius_pos := P.radius_pos
  original j :=
    { anchor := (P.original j).anchor
      frequency := (P.original j).frequency
      angular :=
        { guard := (P.original j).angular.guard
          isOpen_guard := (P.original j).angular.isOpen_guard
          anchor := (P.original j).angular.anchor
          inDomain := (P.original j).angular.inDomain
          right := (P.original j).angular.right
          left := (P.original j).angular.left
          hessian := (P.original j).angular.hessian
          face := (P.original j).angular.face
          smoothRight := (P.original j).angular.smoothRight
          smoothLeft := (P.original j).angular.smoothLeft
          smoothHessian := (P.original j).angular.smoothHessian
          physical := (P.original j).angular.physical }
      offset := (P.original j).offset
      offsetSmooth := (P.original j).offsetSmooth
      inside := (P.original j).inside
      realizes := (P.original j).realizes }
  inGraph := P.inGraph
  inDomain := P.inDomain
  mass := P.mass
  integrable := P.integrable
  regular := P.regular

omit [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Transfer the delayed Hermite link identity from `(G, τ)` back to `(F = a • G, σ = a * τ)`
via Levi-Civita scale invariance (`homogeneousStress_const_smul_general`) inside `P.window ∩ e.target`
and gate-support vanishing outside. -/
private theorem transfer_hlink_const_smul
    {depth : ℕ} {Host : Type*}
    {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
    {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
    {F G : M → Y} {e : OpenPartialHomeomorph M X} {σ τ : ℝ}
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) F e σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (a : ℝ) (ha : a ≠ 0) (hplaced : F = a • G) (hslope : σ = a * τ)
    (j_slot : Fin P.count) (c : X) (u : Pos) (t : body (P.sheet j_slot) (P.arity j_slot))
    (carrier₀ : X → ℂ)
    (gate : ℕ → X → ℝ) (hgate_held : ∀ m, tsupport (gate m) ⊆ P.window ∩ e.target)
    (hGsm : ContDiffOn ℝ ∞ (G ∘ (e.symm : X → M)) (P.window ∩ e.target))
    (hGimm : ∀ x ∈ P.window ∩ e.target, Injective (fderiv ℝ (G ∘ (e.symm : X → M)) x))
    (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (balance : Fin (depth + 2) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (A_all B_all : Fin (depth + 1) → SchwartzMap X ℂ)
    (a_cov b_cov : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (hlink_G :
      let N₁_G := divideNormalChart N₁ a ha hplaced hslope
      let P_G := divideMaterialHaarRoom P a ha hplaced hslope
      let t_G : body (P_G.sheet j_slot) (P_G.arity j_slot) := t
      ∀ m : Fin (depth + 1), ∀ y : X, ∀ q : (N₁_G.row c).ker,
        let x := c + (u : ℝ) • y
        let field := P_G.original j_slot
        let pt := (c, field.offset c + P_G.samplingRadius • t_G.val)
        let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier₀
          (A_all m) (B_all m) (a_cov m) (b_cov m)
        let kv := metricKernelProjection (N₁_G.metric x) (N₁_G.row x) q.val
        (homogeneousStress N₁_G.stress (G ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • (cov z).1) x kv : ℂ) +
          Complex.I * (homogeneousStress N₁_G.stress (G ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • (cov z).2) x kv : ℂ) =
          carrier₀ x * (balance m.castSucc y q +
            (registeredDelayedPrefix inc m.succ.val y q - registeredDelayedPrefix inc m.castSucc.val y q) -
            balance m.succ y q)) :
    ∀ m : Fin (depth + 1), ∀ y : X, ∀ q : (N₁.row c).ker,
      let x := c + (u : ℝ) • y
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier₀
        (A_all m) (B_all m) (a_cov m) (b_cov m)
      let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      (homogeneousStress N₁.stress (F ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • (cov z).1) x kv : ℂ) +
        Complex.I * (homogeneousStress N₁.stress (F ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • (cov z).2) x kv : ℂ) =
        carrier₀ x * (balance m.castSucc y q +
          (registeredDelayedPrefix inc m.succ.val y q - registeredDelayedPrefix inc m.castSucc.val y q) -
          balance m.succ y q) := by
  have hsame_chart : (F ∘ (e.symm : X → M)) = a • (G ∘ (e.symm : X → M)) := by
    funext z; exact congrFun hplaced (e.symm z)
  intro m y q
  dsimp only
  let x := c + (u : ℝ) • y
  let cov := ordinaryReturnCovectors c u ((P.original j_slot).angular.right
    (c, (P.original j_slot).offset c + P.samplingRadius • t.val)) carrier₀
    (A_all m) (B_all m) (a_cov m) (b_cov m)
  have heq_hs (C : X → X) :
      homogeneousStress N₁.stress (F ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • C z) x =
        homogeneousStress N₁.stress (G ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • C z) x := by
    by_cases hxP : x ∈ P.window ∩ e.target
    · exact homogeneousStress_const_smul_general N₁.stress _ _ a ha hsame_chart
        (P.openWindow.inter e.open_target) hGsm hGimm _ hxP
    · have hnot : x ∉ tsupport (gate m.val) := fun hm ↦ hxP (hgate_held m.val hm)
      have hev : (fun z ↦ gate m.val z • C z) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (gate m.val)).isOpen_compl.mem_nhds hnot] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      rw [homogeneousStress_zero_of_eventuallyEq _ _ _ hev,
        homogeneousStress_zero_of_eventuallyEq _ _ _ hev]
  change (homogeneousStress N₁.stress (F ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • (cov z).1) x _ : ℂ) +
      Complex.I * (homogeneousStress N₁.stress (F ∘ (e.symm : X → M)) (fun z ↦ gate m.val z • (cov z).2) x _ : ℂ) = _
  rw [heq_hs (fun z ↦ (cov z).1), heq_hs (fun z ↦ (cov z).2)]
  exact hlink_G m y q

omit [BoundarylessManifold IM M] [Fintype Cut] [DecidableEq Cut] in
private lemma pricedGridParameters_and_prices_congr
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    {A₁ A₂ : BufferedScalarAtlas idx n M}
    (w₁ : MixedPriceGeometry A₁) (w₂ : MixedPriceGeometry A₂)
    (hA : A₁ = A₂) (hw : w₁.window = w₂.window) :
    pricedGridParameters (κ := Key) (q := q) j dual basis A₁ w₁ r m₀ rawRates costBook =
      pricedGridParameters (κ := Key) (q := q) j dual basis A₂ w₂ r m₀ rawRates costBook ∧
    costBook.physicalAtlasPrices A₁ w₁.window w₁.closed w₁.inside r m₀ =
      costBook.physicalAtlasPrices A₂ w₂.window w₂.closed w₂.inside r m₀ := by
  subst hA
  cases w₁
  cases w₂
  dsimp only at hw
  subst hw
  exact ⟨rfl, rfl⟩

omit [DecidableEq Cut] in
/-- **MASTER SCALE-FREE `c = c_pkt` WEIGHTED SINGLE-LETTER CLOSURE
(`raw_driven_weighted_ownerSolve_of_room_and_folded_source`)**:
Instantiates `WeightedRawDrivenOwnerSolve` together with its 5 explicit metadata witnesses
(`S.key, S.owner, S.center, S.d, S.room ⊆ ...`) across ALL stages `i : Fin 3` AND BOTH
bands (`Band-0` AND `Stage-2 Band-1` uniformly, ZERO `d₁`-subpartition!) with **ZERO `s_scale`
dependence** (so `(K_slow, C_err, entryCap)` are 100% Stage-B constants independent of `site.scale`),
directly from:
- `SlotInverseConditioning` at `c = c_pkt`,
- `PurchasedNormalRowBounds` + `PhysicalSourceRowGeometry` (for `site.G` at `(cG, G₀)`),
- Local `Set.EqOn` phase agreement on `e.symm '' closedBall c (w / 2)` (covering both `rim.affine`
  and `wideGaussianLocalPhase`),
- Support containment `e '' tsupport (G.partition cell) ⊆ closedBall c (R_supp * √(h^e) * h^(-par.β))`,
- Pointwise `(1 + dist x c / d) ^ (-P_req)` attenuated folded-source jets at `{x}`! -/
theorem raw_driven_weighted_ownerSolve_of_room_and_folded_source
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (par : PhysicalFeedbackParameters n r)
    (R_supp : ℝ) (hRsupp1 : 1 ≤ R_supp) (R_harm : ℝ≥0)
    (grade_hi P_out : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let G_ord := max (grade_hi + 3) P_out
    let dbl := exists_slot_double_rows_rectangle.{uM, uHost} (n := n) (M := M)
      (qFrame := criticalDim n - n) (Vg := S₀) floor cap_ang hfloor hcap_ang
    let grid := dbl.choose
    let M_ann := max 1 (historyProfileMoments par)
    let N_ord := max 7 M_ann
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let P_req := max P_out ((rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    ∃ (K_slow : ℝ≥0) (entryCap : Pos),
      ∀ (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
        (_hparBook : pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook = par),
        let rates := fun t : Fin 3 ↦ (rawRates t).buffered
        let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
        let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
          j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
        let src := (book.1 i).positiveRate
        let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
          (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
        ∃ C_err : ℝ≥0,
          ∀ (site : MixedPhysicalSite Key idx n M)
        (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
        (hexp16 : site.exponent ≤ 1 / 16)
        (henter : site.amplitude ≤ (entryCap : ℝ))
        (rim : MaterialPhaseCollar site.atlas site.window)
        (phase : Key → M → ℝ) (wave : Key → ℝ)
        {U V Z : MixedPhysicalWeight Key n M}
        (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
        (origin : idx → X) (meshGrid : Pos) (cellIdx : Cut → Fin n → ℤ)
        (a : Fin G.count)
        (o : idx) (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
        (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
          mixedGridLabel G.labels a = -Finsupp.single key k)
        (x_exp : ℝ)
        (hband : x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β)
        (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
        (_hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
        {Host : Type uHost} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
        {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
        {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
        (P : MaterialHaarRoom law body N₁ yc)
        (_metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (_stress : N₁.stress = j)
        (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
        (t : body (P.sheet j_slot) (P.arity j_slot))
        (_cond : SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left)
        (_hfreq : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
        (_hbeta : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        {ord : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ}
        (_hord : hgrade 0 + 1 ≤ ord)
        (_paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (w : Pos) (_fitW : (w : ℝ) ≤ 2 * t_row)
        (_scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
        (_registered : Set.EqOn (phase key)
          (rim.affine site.center site.scale o
            ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
            (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase
          ((site.chart o).symm '' closedBall c ((w : ℝ) / 2)))
        (_geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
          N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
          (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
        (_hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
        (_hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
        (_hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
        (_hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart o).source)
        (_hpartBall : (site.chart o) '' tsupport (G.partition (mixedGridCell G.labels a)) ⊆
          closedBall c (R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)))
        (_hballGrid : ∀ y ∈ (site.chart o).symm '' closedBall c
            (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)),
          y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source ∧
          site.chart (G.origin (mixedGridCell G.labels a)) y ∈
            closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
              (cellIdx (mixedGridCell G.labels a)))
              ((R_harm : ℝ) * (meshGrid : ℝ) * site.amplitude ^ (-par.β))),
        let e := site.chart o
        let L := site.withMaterialPhases phase wave
        let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let row := Finsupp.single key k
        let kU := U.carriers (L.phase o) (L.wavelength o)
        let kV := V.carriers (L.phase o) (L.wavelength o)
        let kZ := Z.carriers (L.phase o) (L.wavelength o)
        let extended := quarticFoldedSourceRows j kU kV kZ e e row i (G.ownerMask (mixedGridCell G.labels a) o)
        let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
        ContDiffOn ℝ ∞ extended.1 (P.window ∩ e.target) →
        ContDiffOn ℝ ∞ extended.2 (P.window ∩ e.target) →
        (∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
          ForcingJet L₂ d (P.window ∩ e.target) {x} extended.1
            (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req)) →
        (∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
          ForcingJet L₂ d (P.window ∩ e.target) {x} extended.2
            (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req)) →
        ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
          origin meshGrid cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a,
          S.key = key ∧ S.owner = o ∧ S.center = c ∧ S.d = d ∧
          S.room ⊆ (site.chart o).symm '' closedBall c
            (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) := by
  intro depthG depth G_ord dbl grid M_ann N_ord hgrade rect P_req L₂
  have hdepthG1 : 1 ≤ depthG := nativeGridFeedbackDepth_ge_one n r
  have hdepth2 : 2 ≤ depth := by dsimp only [depth]; omega
  have hG1 : 1 ≤ G_ord := by dsimp only [G_ord]; omega
  have hN7 : 7 ≤ N_ord := le_max_left 7 M_ann
  have hMN : M_ann ≤ N_ord := le_max_right 7 M_ann
  obtain ⟨Cχ, hCχ1, hCχ_gate⟩ := prestate_nested_gate_jet_price n depth hgrade
  have hCχ0 : 0 ≤ Cχ := zero_le_one.trans hCχ1
  let C_ratio : ℝ := 128 * Real.sqrt 2 / 33
  have hCrat0 : 0 ≤ C_ratio := by positivity
  obtain ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, hiter⟩ :=
    exists_finite_delayed_hermite_iteration_weighted.{uM, uHost, 0} (M := M)
      j r depth N_ord M_ann G_ord hdepth2 hN7 hMN hG1 floor cap_ang B_row I_row (freq : ℝ) Bβ
      cG G₀ Cχ B_gram B_comp B_left C_ratio
      hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcG hG₀ hCχ0 hBg0 hBc0 hBl0 hCrat0
  let C_row_u : ℝ := (Real.sqrt 2) ^ L₂ * C_row
  have hCrow_u0 : 0 ≤ C_row_u := by positivity
  let feed_eff : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_prof_max * C_row_u)
  have hnf_eff : ∀ m, 0 ≤ feed_eff m := fun m ↦ mul_nonneg (hnf m) (mul_nonneg hCpmax0 hCrow_u0)
  let unit_d := registeredTerminalDrive cost_d feed_d
  let K_slow_raw : ℝ :=
    registeredFineSlowLiftPrice j (criticalDim n - n) (grade_hi + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
        (∑ m : Fin (depth + 1), (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m)) +
      forcedNormalLiftPrice (criticalDim n - n) (grade_hi + 3) B_row I_row * C_row_u
  let K_slow : ℝ≥0 := (max 0 ((6 : ℝ) ^ P_out * K_slow_raw)).toNNReal
  let grade₀ := quarticFeedbackBase m₀ depthG i
  let entryCap : Pos := prestateWeightedBallRoomEntry n R_supp hRsupp1 r grade₀ B_row I_row
  refine ⟨K_slow, entryCap, ?_⟩
  intro rawRates costBook hparBook rates prices book src γ_err
  let C_err : ℝ≥0 :=
    (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
      (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)))).toNNReal
  refine ⟨C_err, ?_⟩
  intro site hatlas hwin hexp16 henter rim phase wave U V Z G origin meshGrid cellIdx a
    o key k hk_pos hk_le horient x_exp hband hwave hdelta Host law body yc N₁ P metricEq stress
    j_slot c hc t cond hfreq hbeta ord t_row R₀ R_B F₀ E₀ hord paid w fitW scaleW registered
    geo hballP hballWin hballRim hpartSrc hpartBall hballGrid
    e L d row kU kV kZ extended src_val hRsm hIsm hRjet_pt_d hIjet_pt_d
  have hcongr := pricedGridParameters_and_prices_congr (Key := Key) (q := q) j dual basis r m₀
    rawRates costBook ⟨site.window, site.closed, site.inside⟩ win hatlas hwin
  have hpar_eq : pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par :=
    hcongr.1.trans hparBook
  have hbook_eq : prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates
      (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate idx n) = book := by
    dsimp only [book, prices]
    rw [hcongr.2]
  let ψ : X → ℝ := G.ownerMask (mixedGridCell G.labels a) o
  have hmask_eq_img : tsupport ψ = e '' tsupport (G.partition (mixedGridCell G.labels a)) :=
    (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).1
  have hψBall : tsupport ψ ⊆ closedBall c (R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) := by
    rw [hmask_eq_img]; exact hpartBall
  -- 1. Weighted nested gates & clock
  obtain ⟨u, bχ, R_ann, gate, hpulse, hd2_le_2u2, _, hd_le_s2u, hu_le_s2d, hd1, hu1, hw1,
      hd2_le_w, hubχ, huw, h2bχ_lt_w2, hbχ_le_mesh, hu_over_w, hu_over_Rann_pow, hprojSmall,
      hgateReg, hgateComp, hgateSupp, hgateNested, hgateAnn, hplateau, hgateJet⟩ :=
    slot_nested_gates_and_clock_weighted (depth := depth) site par R_supp hRsupp1 grade₀ B_row I_row
      hgrade hCχ_gate hband c k hk_pos hk_le w scaleW henter
  let O_room : Set X := ball c (2 * (bχ : ℝ))
  let sample : Set X := closedBall c (bχ : ℝ)
  let room : Set M := e.symm '' sample
  have hcb2_sub_w2 : closedBall c (2 * (bχ : ℝ)) ⊆ closedBall c ((w : ℝ) / 2) :=
    closedBall_subset_closedBall h2bχ_lt_w2.le
  have hcb1_sub_cb2 : sample ⊆ closedBall c (2 * (bχ : ℝ)) :=
    closedBall_subset_closedBall (by linarith [bχ.property])
  have hcb2_P : closedBall c (2 * (bχ : ℝ)) ⊆ P.window ∩ e.target := hcb2_sub_w2.trans hballP
  have hcb2_win : closedBall c (2 * (bχ : ℝ)) ⊆ P.window := hcb2_P.trans inter_subset_left
  have hcb2_tgt : closedBall c (2 * (bχ : ℝ)) ⊆ e.target := hcb2_P.trans inter_subset_right
  have hO_cb2 : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_P : O_room ⊆ P.window ∩ e.target := hO_cb2.trans hcb2_P
  have hO_tgt : O_room ⊆ e.target := hO_cb2.trans hcb2_tgt
  have hO_winM : e.symm '' O_room ⊆ site.window o :=
    (Set.image_mono (hO_cb2.trans hcb2_sub_w2)).trans hballWin
  have hsample_O : sample ⊆ O_room :=
    fun x hx ↦ mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have hcompRoom : IsCompact room :=
    (isCompact_closedBall c (bχ : ℝ)).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb1_sub_cb2.trans hcb2_tgt))
  have hgate_cb2 (m : ℕ) : tsupport (gate m) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    (hgateSupp m).trans hcb1_sub_cb2
  have hgate_held (m : ℕ) : tsupport (gate m) ⊆ P.window ∩ e.target := (hgate_cb2 m).trans hcb2_P
  have hgate_room : e.symm '' tsupport (gate depth) ⊆ room := Set.image_mono (hgateSupp depth)
  have hψ_sample : tsupport ψ ⊆ sample := fun x hx ↦ (hplateau x (hψBall hx)).1
  have hψ_cb2 : tsupport ψ ⊆ closedBall c (2 * (bχ : ℝ)) := hψ_sample.trans hcb1_sub_cb2
  have hψ_O : tsupport ψ ⊆ O_room := hψ_sample.trans hsample_O
  have hψ_flat (m : ℕ) (x : X) (hx : x ∈ tsupport ψ) : gate m x = 1 := (hplateau x (hψBall hx)).2 m
  -- 2. Local affine phase directly at `c = c_pkt` (ZERO rotation!)
  let ξ := (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)
  have haff_cb2 : ∀ x ∈ closedBall c (2 * (bχ : ℝ)), L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c) :=
    local_phase_eq_of_eqOn_collar_w site rim phase wave o key ξ c h2bχ_lt_w2
      (hballP.trans inter_subset_right) hballRim registered
  have haff_O : ∀ x ∈ O_room, L.phase o key x = ξ (x - c) :=
    fun x hx ↦ (haff_cb2 x (hO_cb2 hx)).eq_of_nhds
  let carrier₀ : X → ℂ := doubleVisitPhase u c ξ
  have hcar_eq_O : ∀ y ∈ O_room,
      materialIntegerPhase row (L.phase o) (L.wavelength o) y = carrier₀ y := fun y hy ↦
    (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c ξ
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_O).1 hy
  have hrowsZero : ∀ y, ψ y = 0 → extended.1 y = 0 ∧ extended.2 y = 0 := fun y hy ↦ by
    change G.ownerMask (mixedGridCell G.labels a) o y = 0 at hy
    simp [extended, quarticFoldedSourceRows, hy]
  -- 3. Reference Hermite geometry, scale-free divided room `P_G`, & `u`-scale pointwise attenuated jets
  have hpaid_Ω : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord
      (P.window ∩ e.target) t_row B_row I_row := purchasedNormalRowBounds_mono_w paid inter_subset_left
  have hgeoRef_full :=
    reference_hermite_geometry site o N₁ (registeredStressCoordinateMetric n)
      (P.window ∩ e.target) (P.window ∩ e.target) (P.openWindow.inter e.open_target)
      Subset.rfl (inter_subset_left.trans P.inDomain) hpaid_Ω w fitW geo
  have hplaced : site.reference = (site.scale : ℝ) • site.G := by
    funext z; exact (smul_inv_smul₀ site.scale.property.ne' (site.reference z)).symm
  let N₁_G := divideNormalChart N₁ (site.scale : ℝ) site.scale.property.ne' hplaced rfl
  let P_G := divideMaterialHaarRoom P (site.scale : ℝ) site.scale.property.ne' hplaced rfl
  have hcond_G : SlotInverseConditioning P_G j_slot c hc t (site.amplitude ^ par.η)
      floor cap_ang B_gram B_comp B_left :=
    ⟨cond.std, cond.hsep, cond.hgauss, cond.hcorank, cond.hgram,
      cond.T_comp, cond.hT_spec, cond.hT_norm, cond.hleft⟩
  have hpaid_G : PurchasedNormalRowBounds N₁_G (registeredStressCoordinateMetric n) ord
      P_G.window t_row B_row I_row := ⟨paid.1, paid.2⟩
  have hgeo_cb2 := physicalSourceRowGeometry_mono_sample_order_w geo hcb2_P hord
  rw [stress] at hgeo_cb2
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hM_w0 : 0 ≤ C_row_u * src_val := mul_nonneg hCrow_u0 hsrc0
  let P_ord := (rect ⟨2, by omega⟩).sup Prod.fst
  have hPord_le_Preq : P_ord ≤ P_req := le_max_right _ _
  have hPout_le_Preq : P_out ≤ P_req := le_max_left _ _
  have hpt_to_u (T_row : X → StrongDual ℝ S₀)
      (hT_pt : ∀ x ∈ tsupport ψ, ForcingJet L₂ d (P.window ∩ e.target) {x} T_row
        (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req))
      {P' : ℕ} (hP' : P' ≤ P_req) (x : X) (hx : x ∈ tsupport ψ) :
      ForcingJet L₂ u O_room {x} T_row (C_row_u * src_val / (1 + dist x c / (d : ℝ)) ^ P') := by
    have h1 := (hT_pt x hx).change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]
    have hw1 : 1 ≤ 1 + dist x c / (d : ℝ) := le_add_of_nonneg_right (div_nonneg dist_nonneg d.property.le)
    have hpow : (1 + dist x c / (d : ℝ)) ^ P' ≤ (1 + dist x c / (d : ℝ)) ^ P_req :=
      pow_le_pow_right₀ hw1 hP'
    calc
      Real.sqrt 2 ^ L₂ * (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req)
        = (Real.sqrt 2 ^ L₂ * C_row * src_val) / (1 + dist x c / (d : ℝ)) ^ P_req := by ring
      _ ≤ (Real.sqrt 2 ^ L₂ * C_row * src_val) / (1 + dist x c / (d : ℝ)) ^ P' :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hw1) P') hpow
  -- 4. Run weighted finite delayed Hermite iteration (`hiter`) at scale-free `(cG, G₀)` on `P_G`!
  obtain ⟨seed, inc, balance, A_all, B_all, a_cov, b_cov, hseedSum, hbal0, hinc_t1, hinc_t2,
      hseedEq, hprefZero, hbalSupp, hlink_G, hinject, hvisit, hprof⟩ :=
    hiter par P_G metricEq stress j_slot c hc t site.positive site.small hcond_G hord hpaid_G w bχ u d R_ann
      fitW hw1 huw hubχ hu1 hd_le_s2u hu_over_w hu_over_Rann_pow hcb2_P hgeo_cb2 hfreq hbeta
      gate hgateReg hgateComp hgate_cb2 hgateNested hgateJet (fun m ↦ hgateAnn m.val)
      (O_dom := O_room) isOpen_ball hO_P ψ hψ_cb2 hψ_O hψ_flat extended.1 extended.2 hRsm hIsm hrowsZero
      hM_w0 (fun x hx ↦ hpt_to_u extended.1 hRjet_pt_d hPord_le_Preq x hx)
      (fun x hx ↦ hpt_to_u extended.2 hIjet_pt_d hPord_le_Preq x hx)
      () (2 : ℤ) (by norm_num) (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ : Unit ↦ (u : ℝ) ^ 2) c
      (by norm_num) (fun _ _ ↦ Filter.EventuallyEq.rfl)
  -- Transfer `hlink_G` (`site.G ∘ e.symm`) to `hlink` (`site.reference ∘ e.symm`) via Levi-Civita scale invariance!
  have hlink := transfer_hlink_const_smul P (site.scale : ℝ) site.scale.property.ne' hplaced rfl
    j_slot c u t carrier₀ gate hgate_held geo.smooth geo.immersion inc balance A_all B_all a_cov b_cov hlink_G
  -- 5. Run delayed placement to `ownerStrainError` on `O_room`!
  let field := P.original j_slot
  let pt_ang := (c, field.offset c + P.samplingRadius • t.val)
  let β := field.angular.right pt_ang
  let phys := field.angular.physical pt_ang (field.inside c hc t)
  let tests : Fin 2 → (N₁.row c).ker := fun l ↦ ⟨field.angular.left pt_ang l, (phys.2.1 l).1⟩
  let feed_M : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_row_u * src_val)
  have hnf_M : ∀ m, 0 ≤ feed_M m := fun m ↦ mul_nonneg (hnf m) hM_w0
  have htail1 : ForcingJet grade₀ u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t1, zero_mul]
    change ForcingJet grade₀ u univ univ (0 : X → (N₁.row c).ker →L[ℝ] ℂ) 0
    exact ⟨contDiffOn_const, contDiffOn_const, le_rfl, fun l _ y _ ↦ by
      rw [norm_iteratedFDeriv_zero_fun, mul_zero]⟩
  have htail2 : ForcingJet grade₀ u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t2, zero_mul]
    change ForcingJet grade₀ u univ univ (0 : X → (N₁.row c).ker →L[ℝ] ℂ) 0
    exact ⟨contDiffOn_const, contDiffOn_const, le_rfl, fun l _ y _ ↦ by
      rw [norm_iteratedFDeriv_zero_fun, mul_zero]⟩
  have hgradeGeG : ∀ m : Fin (depth + 1), G_ord ≤ hgrade m.val := by
    intro m
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord) := by
      refine monotone_nat_of_le_succ fun l ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (l + 1)).2.2 0 (Nat.succ_pos l)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord l + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (l + 1) := by simpa using hst.2.2.2
      omega
    exact hmono (Nat.zero_le (depth + 1 - m.val))
  have hgradeGe : ∀ m : Fin (depth + 1), grade_hi + 2 + 1 ≤ hgrade m.val := fun m ↦
    (le_max_left (grade_hi + 3) P_out).trans (hgradeGeG m)
  have hPgrade : ∀ m : Fin (depth + 1), P_out ≤ hgrade m.val := fun m ↦
    (le_max_right (grade_hi + 3) P_out).trans (hgradeGeG m)
  have hg0_le_hi : grade₀ ≤ grade_hi := hgrade_ge
  have h0_le : grade_hi + 3 ≤ hgrade 0 := hgradeGe 0
  have hord_grade₀ : grade₀ + 1 ≤ ord := by omega
  have hG_ge_grade₀ : grade₀ ≤ G_ord := by dsimp only [G_ord]; omega
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_on_ball (depth := depth) j site par (by omega) o P
      metricEq stress paid grade₀ hord_grade₀ w fitW c bχ hcb2_win hcb2_tgt hprojSmall
      phase wave key ξ hfreq U V Z i ψ k hk_le d u hd1 hd2_le_w hpulse β gate
      hgateReg hgateComp hgate_held hψ_flat hgateNested extended.1 extended.2 A_all B_all a_cov b_cov
      cost_d feed_M hnc hnf_M grid N_ord G_ord grade₀ le_rfl hG_ge_grade₀ tests
      seed inc balance hgeoRef_full hRsm hIsm hrowsZero
      (fun y hy v ↦ by rw [hcar_eq_O y hy])
      hseedSum hbal0 hseedEq hprefZero hbalSupp hlink hinject hvisit htail1 htail2
  have herr_le :
      registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
          ((2 * registeredTerminalDrive cost_d feed_M (depth + 1) + 0 + 0) *
            site.amplitude ^ registeredTerminalLateExponent par depth) ≤
      (C_err : ℝ) * site.amplitude ^ γ_err := by
    have hmulM : registeredTerminalDrive cost_d feed_M (depth + 1) =
        unit_d (depth + 1) * (C_row_u * src_val) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_row_u * src_val) (depth + 1)
    have hδ_pow : site.δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) =
        site.amplitude ^ (-(3 * (i.val : ℝ) / 2) * site.exponent) := by
      change (site.amplitude ^ site.exponent) ^ (-(3 : ℝ) * (i.val : ℝ) / 2) = _
      rw [← Real.rpow_mul site.positive.le]; congr 1; ring
    have hsrc_eq : src_val * site.amplitude ^ registeredTerminalLateExponent par depth =
        (src.coefficient : ℝ) *
          site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) := by
      dsimp only [src_val, ForcingSeedRate.value]
      rw [hδ_pow, mul_assoc, mul_assoc, ← Real.rpow_add site.positive, ← Real.rpow_add site.positive]
      congr 2; ring
    have hpow_le :
        site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) ≤ site.amplitude ^ γ_err := by
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      dsimp only [γ_err]
      have h1 : (3 * (i.val : ℝ) / 2) * site.exponent ≤ (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp16 (by positivity)
      linarith
    have hcoeff_le :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)) ≤ (C_err : ℝ) := by
      dsimp only [C_err]; rw [Real.coe_toNNReal _ (le_max_left 0 _)]; exact le_max_right _ _
    have hrew :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            ((2 * registeredTerminalDrive cost_d feed_M (depth + 1) + 0 + 0) *
              site.amplitude ^ registeredTerminalLateExponent par depth) =
        (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ))) *
          site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) := by
      rw [hmulM, add_zero, add_zero]
      calc
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * (unit_d (depth + 1) * (C_row_u * src_val)) *
              site.amplitude ^ registeredTerminalLateExponent par depth)
          = registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
              (2 * unit_d (depth + 1) * C_row_u *
                (src_val * site.amplitude ^ registeredTerminalLateExponent par depth)) := by ring
        _ = _ := by rw [hsrc_eq]; ring
    rw [hrew]
    exact mul_le_mul hcoeff_le hpow_le (Real.rpow_nonneg site.positive.le _) (NNReal.coe_nonneg C_err)
  -- 6. Both global `SlowPair` on `O_room` AND pointwise attenuated `SlowPair` on `U_z`!
  have hL2_ge : grade_hi + 3 ≤ L₂ := (le_max_left (grade_hi + 3) P_out).trans (grade_le_rect2_snd_w grid hdepth2)
  have hpow3_ge1 : (1 : ℝ) ≤ site.amplitude ^ (-(3 : ℝ) * par.η) := by
    rw [neg_mul, Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small (by linarith [par.eta_pos]))
  have hmk_pt_O (T_row : X → StrongDual ℝ S₀) (hTsm : ContDiffOn ℝ ∞ T_row (P.window ∩ e.target))
      (hTvan : ∀ y, ψ y = 0 → T_row y = 0)
      (hT_pt : ∀ x ∈ tsupport ψ, ForcingJet L₂ d (P.window ∩ e.target) {x} T_row
        (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req))
      (x : X) (hx : x ∈ O_room) :
      ForcingJet (grade_hi + 3) u O_room {x} T_row
        (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) / (1 + dist x c / (d : ℝ)) ^ P_out) := by
    by_cases hit : x ∈ tsupport ψ
    · have h1 := (hpt_to_u T_row hT_pt hPout_le_Preq x hit).change_width (v := u) hL2_ge Subset.rfl Subset.rfl
      refine h1.increase ?_
      simp only [div_self u.property.ne', max_self, one_pow, one_mul]
      have hnum : C_row_u * src_val ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) := by
        calc C_row_u * src_val = C_row_u * (1 * src_val) := by ring
          _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
      exact div_le_div_of_nonneg_right hnum (by positivity)
    · refine ⟨hTsm.mono hO_P, (hTsm.mono hO_P).of_le (by simp), by positivity, ?_⟩
      intro l _ y hy
      rw [mem_singleton_iff.mp hy]
      have hev : T_row =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hit] with z hz
        exact hTvan z (image_eq_zero_of_notMem_tsupport hz)
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      positivity
  have hR_pt_O := hmk_pt_O extended.1 hRsm (fun y hy ↦ (hrowsZero y hy).1) hRjet_pt_d
  have hI_pt_O := hmk_pt_O extended.2 hIsm (fun y hy ↦ (hrowsZero y hy).2) hIjet_pt_d
  have hR_O : ForcingJet (grade_hi + 3) u O_room O_room extended.1
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    refine ⟨hRsm.mono hO_P, (hRsm.mono hO_P).of_le (by simp), by positivity, ?_⟩
    intro l hl x hx
    have h1 := (hR_pt_O x hx).budget.2.2 l hl x (mem_singleton _)
    have hw1 : (1 : ℝ) ≤ (1 + dist x c / (d : ℝ)) ^ P_out :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg d.property.le))
    exact h1.trans (div_le_self (by positivity) hw1)
  have hI_O : ForcingJet (grade_hi + 3) u O_room O_room extended.2
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    refine ⟨hIsm.mono hO_P, (hIsm.mono hO_P).of_le (by simp), by positivity, ?_⟩
    intro l hl x hx
    have h1 := (hI_pt_O x hx).budget.2.2 l hl x (mem_singleton _)
    have hw1 : (1 : ℝ) ≤ (1 + dist x c / (d : ℝ)) ^ P_out :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg d.property.le))
    exact h1.trans (div_le_self (by positivity) hw1)
  let edgeBill : Fin (depth + 1) → ℝ := fun m ↦
    (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m) *
      site.amplitude ^ (-(3 : ℝ) * par.η) * src_val
  have hprof_eff : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A_all m) (B_all m) (a_cov m) (b_cov m) (edgeBill m) := by
    intro m deg hdeg
    refine (hprof m deg hdeg).mono (le_of_eq ?_)
    have h1 : registeredTerminalDrive cost_d feed_M m.val = unit_d m.val * (C_row_u * src_val) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_row_u * src_val) m.val
    have h2 : registeredTerminalDrive cost_d feed_eff m.val = unit_d m.val * (C_prof_max * C_row_u) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_prof_max * C_row_u) m.val
    dsimp only [edgeBill, feed_M, feed_eff]
    rw [h1, h2]; ring
  have hcut_O : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ O_room O_room (gate m.val) Cχ :=
    fun m ↦ by
      simpa only [div_self bχ.property.ne', max_self, one_pow, one_mul] using
        (hgateJet m).change_width (v := bχ) le_rfl (subset_univ _) (subset_univ _)
  have hcar₀Sm : ContDiffOn ℝ ∞ carrier₀ (P.window ∩ e.target) := by
    let η_pos : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
    have hclock : ((2 : ℤ) : ℝ) * (η_pos : ℝ) = 2 * (u : ℝ) ^ 2 := by norm_num [η_pos]
    exact (ForcingJet.harmonic_affine_carrier () 2 (by norm_num)
      (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ ↦ (u : ℝ) ^ 2)
      0 η_pos hclock ξ c (Ω := P.window ∩ e.target) (Z := P.window ∩ e.target)
      (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      (fun _ _ ↦ Filter.EventuallyEq.rfl)).smooth
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : ψ y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hψ_flat 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hrowsZero y hmz
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hreps_j : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j (registeredStressCoordinateMetric n) site.σ
        (site.reference ∘ (e.symm : X → M)) N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))) e
        (P.window ∩ e.target) (gate m.val) (ordinaryReturnCovectors c u β carrier₀ (A_all m) (B_all m) (a_cov m) (b_cov m))
        carrier₀ (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m) := by
    intro m; rw [← stress, ← hmet_c]; exact hreps m
  have hgeo_j : PhysicalSourceRowGeometry j site.slope (site.G ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord cG G₀ R₀ R_B F₀ E₀ := by
    rw [← stress]; exact geo
  have hgeoRef_j := hgeoRef_full
  rw [stress] at hgeoRef_j
  have hord_slow : grade_hi + 2 + 2 ≤ ord := by omega
  have hK6_le : (6 : ℝ) ^ P_out * K_slow_raw ≤ (K_slow : ℝ) := by
    dsimp only [K_slow]; rw [Real.coe_toNNReal _ (le_max_left 0 _)]; exact le_max_right _ _
  have hK1_le : K_slow_raw ≤ (K_slow : ℝ) := by
    have hK0 : 0 ≤ K_slow_raw := by
      dsimp only [K_slow_raw]
      have h1 : 0 ≤ registeredFineSlowLiftPrice j (criticalDim n - n) (grade_hi + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row := by
        unfold registeredFineSlowLiftPrice; exact abs_nonneg _
      have h2 := (registered_terminal_driven_balance par cost_d feed_eff hnc hnf_eff).1
      have h3 : 0 ≤ forcedNormalLiftPrice (criticalDim n - n) (grade_hi + 3) B_row I_row :=
        forcedNormalLiftPrice_nonneg _ _ _ _
      exact add_nonneg (mul_nonneg h1 (Finset.sum_nonneg fun m _ ↦ add_nonneg (h2 m.val) (hnf_eff m)))
        (mul_nonneg h3 hCrow_u0)
    have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ P_out := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left hK0 h6).trans hK6_le
  -- Global `SlowPair` on `O_room`
  have hslow_global_raw := driven_terminal_sum_slowPair_raw (J := grade_hi + 2) (depth := depth)
    par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
    hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
    (hO_P.trans (inter_subset_left.trans P.inDomain)) hO_P hord_slow hubχ huw hu1 fitW hcG hG₀
    hpaid_Ω β ξ hbeta hfreq carrier₀ hcar₀Sm (fun _ _ ↦ rfl) extended.1 extended.2 hRsm hIsm
    gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hcut_O
    A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hR_O hI_O
    edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
  have hslow_global' : SlowPair (grade_hi + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      (K_slow_raw * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_global_raw
  have hslow_global : SlowPair (grade_hi + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_global'.increase (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK1_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (pow_nonneg u.property.le 3))
  -- Pointwise attenuated `SlowPair` at every `z ∈ sample`
  have hslow_pt : ∀ z ∈ sample, ∃ U_z : Set X, IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ O_room ∧
      SlowPair (grade_hi + 2) u c ξ U_z
        ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
        ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) /
          ((u : ℝ) ^ 3 * (1 + dist z c / (d : ℝ)) ^ P_out)) := by
    intro z hz
    obtain ⟨hopz, hzz, hsubz, hspz⟩ :=
      driven_terminal_sum_slowPair_raw_attenuated (J := grade_hi + 2) (depth := depth) (P_out := P_out)
        par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
        hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
        (hO_P.trans (inter_subset_left.trans P.inDomain)) hord_slow hubχ huw hu1 fitW hu_le_s2d hcG hG₀
        hpaid_Ω β ξ hbeta hfreq carrier₀ hcar₀Sm (fun _ _ ↦ rfl) extended.1 extended.2 hRsm hIsm
        gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hPgrade hcut_O
        A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hR_pt_O hI_pt_O
        edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
        (hsample_O hz)
    refine ⟨_, hopz, hzz, hsubz, hspz.increase ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK6_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (mul_nonneg (pow_pos u.property 3).le
        (pow_nonneg (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg d.property.le)).le _))
  have hpartRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room := by
    intro pt hpt
    have h1 : e.symm (e pt) ∈ room :=
      Set.image_mono hψ_sample ⟨e pt, by rw [hmask_eq_img]; exact ⟨pt, hpt, rfl⟩, rfl⟩
    rwa [e.left_inv (hpartSrc hpt)] at h1
  have hroom_sub_8 : room ⊆ e.symm '' closedBall c
      (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) :=
    Set.image_mono (closedBall_subset_closedBall hbχ_le_mesh)
  have hmask_agree := (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).2.2.2
  have hdef_part : ∀ y ∈ O_room, ∀ v₁ v₂ : X,
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference (∑ m, U_edge m)) y -
        (materialIntegerPhase row (L.phase o) (L.wavelength o) y *
          integerReturnPrincipal j (quarticFoldedSourceRows j kU kV kZ e e row i
            (fun z ↦ G.partition (mixedGridCell G.labels a) (e.symm z))) v₁ v₂ y).re =
        err y v₁ v₂ := by
    intro y hy v₁ v₂
    have hyTgt : y ∈ e.target := hO_tgt hy
    have hag : ψ y = G.partition (mixedGridCell G.labels a) (e.symm y) :=
      (hmask_agree y hyTgt).eq_of_nhds
    have h1 := hdef y hy v₁ v₂
    simpa only [integerReturnPrincipal, quarticFoldedSourceRows, hag] using h1
  refine ⟨{
    owner := o, key := key, k := k, hk_pos := hk_pos, hk_le := hk_le, orient := horient
    d := d, u := u, hd1 := hd1, hu1 := hu1, hwave := hwave, hdelta := hdelta,
    hpulse := hpulse, hclock := hdelta.trans hd2_le_2u2, center := c, ξ := ξ,
    hfreq := hfreq, domain := O_room, sample := sample, room := room,
    openDomain := isOpen_ball, sampleSub := hsample_O, targetSub := hO_tgt,
    compactRoom := hcompRoom, partInRoom := hpartRoom, roomInSample := Subset.rfl,
    domainInWindow := hO_winM,
    roomInOrigin := fun y hy ↦ (hballGrid y (hroom_sub_8 hy)).1,
    roomInBall := by
      dsimp only; rw [hpar_eq]
      exact fun y hy ↦ (hballGrid y (hroom_sub_8 hy)).2,
    affinePhase := haff_O,
    posMode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩,
    imagSmooth := hVsumSm,
    modeSupp := union_subset (hUsumSupp.trans hgate_room) (hVsumSupp.trans hgate_room),
    slowEnvelope := by dsimp only; rw [hpar_eq, hbook_eq]; exact hslow_global,
    ownerStrainError := ⟨err, hdef_part, herrJet.increase herr_le⟩,
    pointwiseSlowEnvelope := by dsimp only; rw [hpar_eq, hbook_eq]; exact hslow_pt
  }, rfl, rfl, rfl, rfl, hroom_sub_8⟩

omit [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **UNIFIED END-TO-END CONSUMER 1 (`weighted_driven_harmonic_complete_split_package`)**:
Handles ALL stages `i : Fin 3` AND BOTH bands (including Stage-2 Band-1!) uniformly with
`C_sub = 1, sub_exp = 0` (ZERO `d₁`-subpartition needed!). -/
theorem weighted_driven_harmonic_complete_split_package
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (R_harm : ℝ≥0) (grade_hi P_out : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (1 : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)) }
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).toRawDrivenOwnerSolve.orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ win₀ (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) :=
  raw_driven_harmonic_complete_split_package (q := q) j dual basis site phase wave G r m₀ rawRates cost
    cover rooms origin mesh cellIdx uniqueCell sourceBody charged lossBound R_harm grade_hi hgrade_ge
    freq K_slow C_err γ_err hmovGate herrGate (fun a ha ↦ (solves a ha).toRawDrivenOwnerSolve)

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **UNIFIED END-TO-END CONSUMER 2 (`weighted_driven_enlarged_band0_attenuated_receipts`)**:
Exact definitional match to `Neon2LetterAttenuation.EnlargedBand0AttenuatedHarmonicReceipts` at
arbitrary post-`par` order `J_target ≤ grade_hi + 2` and arbitrary attenuation moment `P_out`,
using chart-invariant `keyAttenWeight` (`1 + dist (chart (keyOwner key) y) (keyCenter key) / keyScale key`)! -/
theorem weighted_driven_enlarged_band0_attenuated_receipts
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {t : Fin 2}
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j dual basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm : ℝ≥0)
    (keyOwner : Key → idx) (keyCenter : Key → X) (keyScale : Key → Pos)
    (grade_hi P_out J_target : ℕ) (hJle : J_target ≤ grade_hi + 2)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err b)
    (hband0 : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      wave (solves b hb).key = site.amplitude ^ blockExponent r)
    (hkeyOwn : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      keyOwner (solves b hb).key = (solves b hb).owner)
    (hkeyCtr : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      keyCenter (solves b hb).key = (solves b hb).center)
    (hkeyScl : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      keyScale (solves b hb).key = (solves b hb).d)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      p b = (solves b hb).toRawDrivenOwnerSolve.orientedMode) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let rates := fun l : Fin 3 ↦ (rawRates l).buffered
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let tau := par.β + par.η
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
    let src := (book.1 t.castSucc).positiveRate
    ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      let c := mixedGridCell A.spectrum.labels a
      let o := A.spectrum.origin c
      ∃ (owner : idx) (domain sample : Set X) (u : Pos) (f : ℝ),
        let e := site.chart owner
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
        IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
        e.symm '' sample ⊆ site.window owner ∧
        (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
          site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (cellIdx c))
            ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β))) ∧
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
        site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2 ∧
        ForcingJet J_target u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
        ForcingJet J_target u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f ∧
        (∀ key ∈ (mixedGridLabel A.spectrum.labels a).support, ∀ z ∈ sample,
          let w_key : ℝ := if e.symm z ∈ (site.chart (keyOwner key)).source then
            1 + dist (site.chart (keyOwner key) (e.symm z)) (keyCenter key) / (keyScale key : ℝ) else 1
          let f_z : ℝ := f / w_key ^ P_out
          ForcingJet J_target u domain {z} (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f_z ∧
          ForcingJet J_target u domain {z} (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f_z) ∧
        (u : ℝ) ^ 3 * f ≤ src.value site.amplitude site.δ tau t.val *
          site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
          (prestateHarmonicFixedOfOrder grade_hi freq K_slow : ℝ) := by
  intro live depth rates win prices par tau book src a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let W₁ := solves b hb
  let S₁ := W₁.toRawDrivenOwnerSolve
  have horig : A.spectrum.origin (mixedGridCell A.spectrum.labels a) = G.origin (mixedGridCell G.labels b) := by
    have hO := congrArg (fun H : RegisteredGridSpectrum live U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun hO (mixedGridCell A.spectrum.labels a)).trans (congrArg G.origin hcell)
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau t.val)
  let speed : ℝ := speedRaw / (S₁.u : ℝ) ^ 3
  let fee : ℝ := (harmonicVelocityFactor grade_hi freq : ℝ) * speed
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau t.val))
  have hspeed0 : 0 ≤ speed := div_nonneg hspeedRaw0 (pow_nonneg S₁.u.property.le 3)
  have hre_eq : A.output.weight.realField a = S₁.posMode.realField := by
    change (A.modes a).realField = _; rw [hmode, hp b hb]; exact S₁.orientedMode_fields.1
  have him_eq : A.output.weight.imagField a =
      if mixedGridLabel G.labels b = Finsupp.single S₁.key S₁.k
        then S₁.posMode.imagField else -S₁.posMode.imagField := by
    change (A.modes a).imagField = _; rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.1
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₁.owner (grade := grade_hi)
    S₁.key S₁.k S₁.hk_pos (mixedGridLabel G.labels b) S₁.orient S₁.u S₁.hu1 S₁.center S₁.ξ S₁.hfreq
    S₁.openDomain S₁.targetSub (by rw [S₁.hwave]; exact S₁.hpulse) S₁.affinePhase S₁.posMode
    hspeed0 S₁.slowEnvelope A.output.weight A.output.label a hlab hre_eq him_eq
  have hre_sub : ForcingJet J_target S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).1) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.1.change_width (v := S₁.u) hJle Subset.rfl S₁.sampleSub
  have him_sub : ForcingJet J_target S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).2) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.2.change_width (v := S₁.u) hJle Subset.rfl S₁.sampleSub
  -- Pointwise attenuated velocity jet at every `z ∈ S₁.sample`!
  have hatt : ∀ key ∈ (mixedGridLabel A.spectrum.labels a).support, ∀ z ∈ S₁.sample,
      let e := site.chart S₁.owner
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner)
      let w_key : ℝ := if e.symm z ∈ (site.chart (keyOwner key)).source then
        1 + dist (site.chart (keyOwner key) (e.symm z)) (keyCenter key) / (keyScale key : ℝ) else 1
      let f_z : ℝ := fee / w_key ^ P_out
      ForcingJet J_target S₁.u S₁.domain {z} (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f_z ∧
      ForcingJet J_target S₁.u S₁.domain {z} (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f_z := by
    intro key hkey z hz e T w_key f_z
    have hkey_eq : key = S₁.key := by
      rw [hlab] at hkey
      rcases S₁.orient with hpos | hneg
      · rw [hpos] at hkey
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset hkey)
      · rw [hneg, Finsupp.support_neg] at hkey
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset hkey)
    have hz_tgt : z ∈ e.target := S₁.targetSub (S₁.sampleSub hz)
    have hw_eq : w_key = 1 + dist z S₁.center / (S₁.d : ℝ) := by
      dsimp only [w_key, e]
      rw [hkey_eq, hkeyOwn b hb, hkeyCtr b hb, hkeyScl b hb]
      split_ifs with h
      · rw [(site.chart S₁.owner).right_inv hz_tgt]
      · exact absurd ((site.chart S₁.owner).map_target hz_tgt) h
    obtain ⟨U_z, opUz, hzUz, hUzSub, hspUz⟩ := W₁.pointwiseSlowEnvelope z hz
    have hsp0_z : 0 ≤ speedRaw / ((S₁.u : ℝ) ^ 3 * (1 + dist z S₁.center / (S₁.d : ℝ)) ^ P_out) :=
      div_nonneg hspeedRaw0 (mul_nonneg (pow_pos S₁.u.property 3).le
        (pow_nonneg (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg S₁.d.property.le)).le _))
    have hvel_z := slowPair_to_historyModeVelocity_jets site phase wave S₁.owner (grade := grade_hi)
      S₁.key S₁.k S₁.hk_pos (mixedGridLabel G.labels b) S₁.orient S₁.u S₁.hu1 S₁.center S₁.ξ S₁.hfreq
      opUz (hUzSub.trans S₁.targetSub) (by rw [S₁.hwave]; exact S₁.hpulse)
      (fun x hx ↦ S₁.affinePhase x (hUzSub hx)) S₁.posMode hsp0_z hspUz
      A.output.weight A.output.label a hlab hre_eq him_eq
    have hfz_eq : (harmonicVelocityFactor grade_hi freq : ℝ) *
        (speedRaw / ((S₁.u : ℝ) ^ 3 * (1 + dist z S₁.center / (S₁.d : ℝ)) ^ P_out)) = f_z := by
      dsimp only [f_z, fee, speed]; rw [hw_eq]; ring
    have hf1 : ForcingJet J_target S₁.u S₁.domain {z}
        (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f_z := by
      refine ⟨hre_sub.smooth, hre_sub.smooth.of_le (by simp), hfz_eq ▸ hvel_z.1.budget.2.1, ?_⟩
      intro l hl x hx
      rw [mem_singleton_iff.mp hx, ← hfz_eq]
      exact hvel_z.1.budget.2.2 l (hl.trans hJle) z hzUz
    have hf2 : ForcingJet J_target S₁.u S₁.domain {z}
        (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f_z := by
      refine ⟨him_sub.smooth, him_sub.smooth.of_le (by simp), hfz_eq ▸ hvel_z.2.budget.2.1, ?_⟩
      intro l hl x hx
      rw [mem_singleton_iff.mp hx, ← hfz_eq]
      exact hvel_z.2.budget.2.2 l (hl.trans hJle) z hzUz
    exact ⟨hf1, hf2⟩
  have hsuppA : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ S₁.room := by
    rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.2.2
  have hband0_u : site.amplitude ^ blockExponent r ≤ 2 * (S₁.u : ℝ) ^ 2 := by
    have hd2 : (S₁.d : ℝ) ^ 2 = site.amplitude ^ blockExponent r := by
      rw [← S₁.hwave]; exact hband0 b hb
    have hk4 : (S₁.k : ℝ) ≤ 4 := by exact_mod_cast S₁.hk_le
    have h2d : 2 * (S₁.d : ℝ) ^ 2 ≤ 4 * (S₁.u : ℝ) ^ 2 := by
      rw [← S₁.hpulse]; exact mul_le_mul_of_nonneg_right hk4 (sq_nonneg _)
    linarith
  have hcube : (S₁.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixedOfOrder grade_hi freq K_slow : ℝ) := by
    refine le_of_eq ?_
    have hu0 : (S₁.u : ℝ) ≠ 0 := S₁.u.property.ne'
    have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
    rw [h3]
    dsimp only [fee, speed, speedRaw, prestateHarmonicFixedOfOrder]
    push_cast; field_simp [hu0]
  refine ⟨S₁.owner, S₁.domain, S₁.sample, S₁.u, fee,
    S₁.openDomain, S₁.sampleSub, S₁.targetSub,
    (Set.image_mono S₁.sampleSub).trans S₁.domainInWindow, ?_, hsuppA.trans S₁.roomInSample,
    hband0_u, hre_sub, him_sub, hatt, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₁.roomInBall y (hsuppA hy)

end WeightedMasterClosure

end CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
end
