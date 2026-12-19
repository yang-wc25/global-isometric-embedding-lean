import CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
import CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows

/-! # Round 4 Part 1: Raw Zero-u Slow Envelope, General-k Strain Identity & Local Contraction Prices -/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver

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
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Raw Zero-`u` Slow Envelope (`u^(-3)`), Movement Bill & Unconditional Late Gap -/

section Section1RawSlowAndExponents

variable {n r m₀ : ℕ}

/-- **Regime C Movement Bill (`u^(-3) ≤ 3 * δ^(-3/2)`)**:
When `δ ≤ 2 * u^2` (as supplied by `owner_harmonic_clock` for every `k ∈ {1, 2, 3, 4}`),
`(u : ℝ)^(-3) ≤ 3 * δ^(-3/2)` (since `2^(3/2) = 2 * √2 < 3`). Multiplying by the stage-`i`
source power `δ^(-3 * i / 2)` matches `quarticModeBill`'s `δ^(-3 * i.succ / 2)` with ZERO
extra loss in `h` or `δ`! -/
theorem raw_movement_bill_of_margin
    {i : Fin 3} {h δ τ u cntCoeff Cmov srcCoeff Lcnt Lsrc : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hu : 0 < u) (hclock : δ ≤ 2 * u ^ 2)
    (hcnt0 : 0 ≤ cntCoeff) (hCmov0 : 0 ≤ Cmov) (hsrc0 : 0 ≤ srcCoeff)
    (hmargin : -(Lcnt * τ) + -(3 * τ) + -(Lsrc * τ) ≥ -(1 / 80 : ℝ))
    (hgate : (3 * cntCoeff * Cmov * srcCoeff) * h ^ (1 / 80 : ℝ) ≤ 1) :
    (Real.sqrt h) ^ 2 *
      ((cntCoeff * h ^ (-Lcnt * τ)) *
        (Cmov * (h ^ (-(3 : ℝ) * τ) *
          (srcCoeff * h ^ (-Lsrc * τ) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) / u ^ 3)) ≤
      h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
  have hu3_inv : u ^ (-3 : ℤ) ≤ 3 * δ ^ (-(3 : ℝ) / 2) := by
    have h2sq : (2 * Real.sqrt 2 : ℝ) ≤ 3 := by
      have hsq : (2 * Real.sqrt 2 : ℝ) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt 2 * u := by
      calc
        Real.sqrt δ ≤ Real.sqrt (2 * u ^ 2) := Real.sqrt_le_sqrt hclock
        _ = Real.sqrt 2 * Real.sqrt (u ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * u := by rw [Real.sqrt_sq hu.le]
    have hcube : (Real.sqrt δ) ^ 3 ≤ 3 * u ^ 3 := by
      have h1' : (Real.sqrt δ) ^ 3 ≤ (Real.sqrt 2 * u) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
      have h2' : (Real.sqrt 2 * u) ^ 3 = (2 * Real.sqrt 2) * u ^ 3 := by
        rw [mul_pow, show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring,
          Real.sq_sqrt (by norm_num)]
      calc
        (Real.sqrt δ) ^ 3 ≤ (2 * Real.sqrt 2) * u ^ 3 := h1'.trans_eq h2'
        _ ≤ 3 * u ^ 3 := mul_le_mul_of_nonneg_right h2sq (pow_nonneg hu.le 3)
    have hδ32 : δ ^ (3 / 2 : ℝ) = (Real.sqrt δ) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hδ.le]
      congr 1; norm_num
    rw [zpow_neg, show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring, Real.rpow_neg hδ.le, hδ32]
    have hu3pos : 0 < u ^ 3 := pow_pos hu 3
    have hd3pos : 0 < (Real.sqrt δ) ^ 3 := pow_pos (Real.sqrt_pos.mpr hδ) 3
    rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ hu3pos hd3pos).mpr (by simpa only [one_mul, mul_comm] using hcube)
  have hδpow :
      δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (u ^ 3)⁻¹ ≤
        3 * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
    have hinv_eq : (u ^ 3)⁻¹ = u ^ (-3 : ℤ) := by rw [zpow_neg]; rfl
    rw [hinv_eq]
    calc
      δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * u ^ (-3 : ℤ)
          ≤ δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (3 * δ ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hu3_inv (Real.rpow_nonneg hδ.le _)
      _ = 3 * (δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * δ ^ (-(3 : ℝ) / 2)) := by ring
      _ = 3 * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
            rw [← Real.rpow_add hδ]
            congr 2
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
  have h1' : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  rw [h1', div_eq_mul_inv]
  have hcoeff0 : 0 ≤ cntCoeff * Cmov * srcCoeff := mul_nonneg (mul_nonneg hcnt0 hCmov0) hsrc0
  have hhp : 0 ≤ h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ)) := by positivity
  have hreorg :
      h * ((cntCoeff * h ^ (-Lcnt * τ)) *
        (Cmov * (h ^ (-(3 : ℝ) * τ) * (srcCoeff * h ^ (-Lsrc * τ) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) *
          (u ^ 3)⁻¹)) =
      (cntCoeff * Cmov * srcCoeff) *
        (h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ))) *
        (δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (u ^ 3)⁻¹) := by ring
  rw [hreorg]
  calc
    (cntCoeff * Cmov * srcCoeff) *
        (h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ))) *
        (δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (u ^ 3)⁻¹)
      ≤ (cntCoeff * Cmov * srcCoeff) *
          (h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ))) *
          (3 * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hδpow (mul_nonneg hcoeff0 hhp)
    _ = (3 * cntCoeff * Cmov * srcCoeff) *
          h ^ (1 + (-(Lcnt * τ) + -(3 * τ) + -(Lsrc * τ))) *
          δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
        rw [Real.rpow_add hh, Real.rpow_one, Real.rpow_add hh, Real.rpow_add hh]
        have heq1 : -Lcnt * τ = -(Lcnt * τ) := by ring
        have heq2 : -(3 : ℝ) * τ = -(3 * τ) := by ring
        have heq3 : -Lsrc * τ = -(Lsrc * τ) := by ring
        rw [heq1, heq2, heq3]; ring
    _ ≤ (3 * cntCoeff * Cmov * srcCoeff) *
          h ^ (1 + -(1 / 80 : ℝ)) *
          δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith))
            (by positivity))
          (Real.rpow_nonneg hδ.le _)
    _ = ((3 * cntCoeff * Cmov * srcCoeff) * h ^ (1 / 80 : ℝ)) *
          (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) := by
        have hr : h ^ (1 + -(1 / 80 : ℝ)) = h ^ (1 / 80 : ℝ) * h ^ (1 - 1 / 40 : ℝ) := by
          rw [← Real.rpow_add hh]; congr 1; norm_num
        rw [hr]; ring
    _ ≤ 1 * (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hgate (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hδ.le _))
    _ = h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := one_mul _

/-- **Unconditional Lower Bound on `registeredTerminalLateExponent`**:
Even without `RegisteredHermiteBudget`, EVERY `par : PhysicalFeedbackParameters n r` at
`depth = 2 * nativeGridFeedbackDepth n r + 1` satisfies
`7 / 5 < registeredTerminalLateExponent par depth`!
Proof: `par.η ≤ (1 / 1250) * e` while each step gains `(7 / 5120) * e`, leaving
`(363 / 875) * (17/5 + 1/160) - e / 625 > 1.413 > 7 / 5`. -/
theorem late_exponent_unconditional_lower
    (par : PhysicalFeedbackParameters n r) {depth : ℕ}
    (hsched : depth = 2 * nativeGridFeedbackDepth n r + 1) :
    (7 / 5 : ℝ) < registeredTerminalLateExponent par depth := by
  have he_pos : 0 < blockExponent r := blockExponent_pos r
  have he_le : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hslope := (nativeGridFeedbackDepth_spec n r).1
  unfold physicalFeedbackMargin at hslope
  have hη : par.η ≤ (32 / 10000 : ℝ) * blockExponent r / 4 := by
    have hdet := par.determinant_loss
    unfold physicalFeedbackMargin at hdet
    have h2n : 0 ≤ 2 * (n : ℝ) * par.β :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
    linarith
  have hL0 : 0 ≤ (nativeGridFeedbackDepth n r : ℝ) := Nat.cast_nonneg _
  have hgain : (17 / 5 : ℝ) + 1 / 160 <
      ((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) * (7 * (blockExponent r / 5120)) := by
    push_cast at hslope ⊢
    linarith only [hslope, he_le]
  unfold registeredTerminalLateExponent
  rw [hsched, Nat.add_sub_cancel]
  have hcast : ((2 * nativeGridFeedbackDepth n r + 1 + 1 : ℕ) : ℝ) =
      ((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) + 2 := by
    push_cast; ring
  rw [hcast]
  have hprod :
      (((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) + 2) * par.η ≤
        (((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) + 2) * ((32 / 10000 : ℝ) * blockExponent r / 4) :=
    mul_le_mul_of_nonneg_left hη (by positivity)
  push_cast at hgain hprod ⊢
  linarith only [hgain, hprod, he_pos, he_le]

/-- **Unconditional Shifted Late Exponent Margin for Raw Folded Sources**:
Since `seed` scales linearly with `src.value = src.coeff * h^(-src.loss * τ) * δ^(-3 * i / 2)`,
the final error exponent shifts from `γ` to `γ - src.loss * τ - (3 * i.val / 2) * e_δ`.
Whenever `(cntLoss + srcLoss) * τ ≤ blockExponent r / 160` and `e_δ ≤ 1 / 16` (in particular
for `e_δ = blockExponent r + 2 * par.β < 1 / 16000`), this shifted exponent STILL strictly
beats `9 / 8 + cntLoss * τ`! -/
theorem raw_late_exponent_beats_error_bill
    (par : PhysicalFeedbackParameters n r) {depth : ℕ}
    (hsched : depth = 2 * nativeGridFeedbackDepth n r + 1)
    {i : Fin 3} {cntLoss srcLoss e_δ : ℝ}
    (hcnt0 : 0 ≤ cntLoss) (hsrc0 : 0 ≤ srcLoss)
    (hfee : (cntLoss + srcLoss) * (par.β + par.η) ≤ blockExponent r / 160)
    (heδ : e_δ ≤ 1 / 16) :
    (9 / 8 : ℝ) + cntLoss * (par.β + par.η) <
      registeredTerminalLateExponent par depth -
        srcLoss * (par.β + par.η) - (3 * (i.val : ℝ) / 2) * e_δ := by
  have hγ := late_exponent_unconditional_lower par hsched
  have he_le : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hi_le : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have hi_nn : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hterm : (3 * (i.val : ℝ) / 2) * e_δ ≤ 3 / 16 := by
    by_cases h0 : 0 ≤ e_δ
    · calc
        (3 * (i.val : ℝ) / 2) * e_δ ≤ (3 * 2 / 2) * (1 / 16) :=
          mul_le_mul (by linarith) heδ h0 (by norm_num)
        _ = 3 / 16 := by norm_num
    · have hneg : (3 * (i.val : ℝ) / 2) * e_δ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h0)
      linarith
  have hτ0 : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  have hadd : (cntLoss + srcLoss) * (par.β + par.η) =
      cntLoss * (par.β + par.η) + srcLoss * (par.β + par.η) := add_mul _ _ _
  have _ := mul_nonneg hcnt0 hτ0
  have _ := mul_nonneg hsrc0 hτ0
  linarith

section RawSlowPair

variable {q_dim J depth : ℕ} {M idx : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

omit [BoundarylessManifold IM M] [DecidableEq idx] in
/-- **Regime C Leaf-1 (`driven_terminal_sum_slowPair_raw`)**:
Directly accepts TRUE ZERO-`u` profile costs `RegisteredProfileCosts (hgrade m) deg (A m) (B m) (a m) (b m) (edgeBill m)`
(with NO `(u : ℝ)` factor at all!) and raw folded sources `R, I` (`C_row * h^(-3 * par.η) * src_val`),
producing `SlowPair J u c ξ O (∑ m, U m ∘ e.symm) (∑ m, V m ∘ e.symm) (K_tot * (h^(-3 * τ) * src_val) / u^3)`. -/
theorem driven_terminal_sum_slowPair_raw
    {site : MixedPhysicalSite Key idx n M} {o : idx}
    (par : PhysicalFeedbackParameters n r)
    (N₁ : NormalMeanChart S q_dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (stress : N₁.stress = j) (hmet : N₁.metric c = met)
    {Ω Z_geo O : Set X} {ord ord_ref : ℕ}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ}
    {t_row B_row I_row Cχ freq Bβ : ℝ} {u mesh : Pos}
    (geo : PhysicalSourceRowGeometry j site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (geo_ref : PhysicalSourceRowGeometry j site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref)
    (opΩ : IsOpen Ω) (insideΩ : Ω ⊆ (site.chart o).target)
    (opO : IsOpen O) (hOΩ : O ⊆ Ω) (hOZ : O ⊆ Z_geo) (hOdom : O ⊆ N₁.domain)
    (hOrow : O ⊆ Z_geo)
    (order : J + 2 ≤ ord) (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ)
    (hu1 : (u : ℝ) ≤ 1) (hfitEll : ℓ ≤ 2 * t_row)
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
    (hgrade : ℕ → ℕ) (hgradeGe : ∀ m : Fin (depth + 1), J + 1 ≤ hgrade m.val)
    (hcut : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) mesh O O (gate m.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    {src_val C_row : ℝ} (hsrc0 : 0 ≤ src_val) (hCrow0 : 0 ≤ C_row)
    (hRjet : ForcingJet (J + 1) u O O R (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (hIjet : ForcingJet (J + 1) u O O I (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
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
        carrier (first R m) (first I m) (U m) (V m)) :
    let e := site.chart o
    let P_hom := registeredFineSlowLiftPrice j q_dim (J + 1) cG G₀ Cχ freq Bβ B_row I_row
    let P_norm := forcedNormalLiftPrice q_dim (J + 1) B_row I_row
    let unit := registeredTerminalDrive cost feed
    let K_tot := P_hom * (∑ m : Fin (depth + 1), (unit m.val + feed m)) + P_norm * C_row
    SlowPair J u c ξ O ((∑ m, U m) ∘ (e.symm : X → M)) ((∑ m, V m) ∘ (e.symm : X → M))
      (K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) := by
  intro e P_hom P_norm unit K_tot
  have hu_pos : 0 < (u : ℝ) := u.property
  have hsrc_div0 : 0 ≤ src_val / (u : ℝ) := div_nonneg hsrc0 hu_pos.le
  have hsrc_le : src_val ≤ src_val / (u : ℝ) :=
    (le_div_iff₀ hu_pos).mpr (mul_le_of_le_one_right hsrc0 hu1)
  have hR' : ForcingJet (J + 1) u O O R
      (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)))) :=
    hRjet.increase (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsrc_le (Real.rpow_nonneg site.positive.le _)) hCrow0)
  have hI' : ForcingJet (J + 1) u O O I
      (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)))) :=
    hIjet.increase (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsrc_le (Real.rpow_nonneg site.positive.le _)) hCrow0)
  have hedge' : ∀ m : Fin (depth + 1),
      edgeBill m / (u : ℝ) ≤ (unit m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)) := by
    intro m
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hedgeLe m) hu_pos.le
  have hprof' : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a m) (b m)
        ((u : ℝ) * (edgeBill m / (u : ℝ))) := by
    intro m deg hdeg
    rw [mul_div_cancel₀ _ hu_pos.ne']
    exact hprof m deg hdeg
  have hgeo' : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ := by rw [stress]; exact geo
  have hgeo_ref' : PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref := by rw [stress]; exact geo_ref
  have hreps' : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ (site.reference ∘ ((site.chart o).symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
        (site.chart o) Ω (gate m.val) (ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m))
        carrier (first R m) (first I m) (U m) (V m) := by
    intro m; rw [stress, hmet]; exact hreps m
  have hraw := driven_terminal_sum_slowPair_unscaled (J := J) (depth := depth)
    par N₁ j met c hc stress hmet hgeo' hgeo_ref' opΩ insideΩ opO hOΩ hOZ hOdom hOrow
    order fits narrow hu1 hfitEll hcg hhg paid β ξ hright hfreq carrier hcar hphase
    R I hRsm hIsm gate hcomp0 hheld0 hreg0 hoff0 hgrade hgradeGe hcut A B a b cost feed nc nf
    hsrc_div0 hCrow0 hR' hI' (fun m ↦ edgeBill m / (u : ℝ)) hedge' hprof'
    U V hUsm hVsm hUsupp0 hVsupp0 hreps'
  refine hraw.increase (le_of_eq ?_)
  dsimp only [K_tot, P_hom, P_norm, unit]
  field_simp [hu_pos.ne']

end RawSlowPair

end Section1RawSlowAndExponents

/-! ## Section 2: General-`k` (`1 ≤ k ≤ 4`) Strain Identity & Local Contraction Prices -/

section Section2GeneralKStrainAndLocalPrices

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
@[reducible] private local instance localOffsetChartFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance localOffsetChartFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Stress0" => StressCoordinateModel n
local notation "qDim" => (criticalDim n - n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

theorem norm_iteratedFDeriv_zero_fun {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : ℕ) (x : X) : ‖iteratedFDeriv ℝ k (0 : X → W) x‖ = 0 := by
  cases k with
  | zero => simp
  | succ l =>
    change ‖iteratedFDeriv ℝ (l + 1) (fun _ : X ↦ (0 : W)) x‖ = 0
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero]

theorem local_norm_iteratedFDeriv_mul_le
    {O : Set X} (opO : IsOpen O) {g h : X → ℂ} (sg : ContDiffOn ℝ ∞ g O) (sh : ContDiffOn ℝ ∞ h O)
    {y₀ : X} (hy : y₀ ∈ O) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z ↦ g z * h z) y₀‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y₀‖ * ‖iteratedFDeriv ℝ (j - i) h y₀‖ := by
  have h1 := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (sg.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) (sh.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    opO.uniqueDiffOn hy le_rfl (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  simp_rw [iteratedFDerivWithin_of_isOpen _ opO hy] at h1
  exact h1

/-- **General-`k` Single-Letter Character Speed**:
Generalizes `ordinary_double_character_speed` from `k = 2, wave l = d^2` to ANY `k : ℤ` (`0 < k`)
and any `u > 0` satisfying `(k : ℝ) * u^2 = 2 * wave l`. Because `(k : ℝ) / wave l = 2 / u^2`,
the carrier `materialIntegerPhase (Finsupp.single l k) φ wave` satisfies the EXACT same
`m = 2` differential equation `fderiv carrier x v = I * 2 / u^2 * carrier x * ξ v`! -/
theorem single_harmonic_character_speed {κ : Type*} [DecidableEq κ]
    (l : κ) (k : ℤ) (hk : 0 < k) (φ : κ → X → ℝ) (wave : κ → ℝ) (ξ : StrongDual ℝ X)
    (center x : X) (u : ℝ) (hu : 0 < u) (hpulse : (k : ℝ) * u ^ 2 = 2 * wave l)
    (affine : φ l =ᶠ[𝓝 x] fun y ↦ ξ (y - center)) :
    let carrier := materialIntegerPhase (Finsupp.single l k) φ wave
    DifferentiableAt ℝ carrier x ∧ ∀ v, fderiv ℝ carrier x v =
      Complex.I * (2 : ℂ) / (u : ℂ) ^ 2 * carrier x * (ξ v : ℂ) := by
  classical
  intro carrier
  have hk0 : k ≠ 0 := hk.ne'
  have hwave_ne : wave l ≠ 0 := by
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hpos : 0 < (k : ℝ) * u ^ 2 := mul_pos hkr (sq_pos_of_pos hu)
    linarith
  have hratio : (k : ℝ) / wave l = 2 / u ^ 2 := by
    rw [div_eq_div_iff hwave_ne (pow_ne_zero 2 hu.ne')]
    exact hpulse
  let h : ℂ := Complex.I * 2 / (u : ℂ) ^ 2
  let g := fun y : X ↦ Complex.exp (h * (ξ (y - center) : ℂ))
  have repr : carrier =ᶠ[𝓝 x] g := by
    filter_upwards [affine] with z hz
    let row := Finsupp.single l k
    have hsupp : row.support = {l} := Finsupp.support_single l hk0
    have hsum : (∑ a ∈ row.support, (row a : ℝ) * φ a z / wave a) = 2 * ξ (z - center) / u ^ 2 := by
      rw [hsupp, Finset.sum_singleton]
      simp only [row, Finsupp.single_eq_same, hz]
      calc
        (k : ℝ) * ξ (z - center) / wave l = ((k : ℝ) / wave l) * ξ (z - center) := by ring
        _ = (2 / u ^ 2) * ξ (z - center) := by rw [hratio]
        _ = 2 * ξ (z - center) / u ^ 2 := by ring
    change (∏ a ∈ row.support, Complex.exp (Complex.I * ((φ a z / wave a : ℝ) : ℂ)) ^ row a) = _
    rw [congrFun (integer_carrier_product_eq_exp row φ wave) z, hsum]
    apply congrArg Complex.exp
    dsimp only [h]
    push_cast
    ring
  have hd := ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)
  have derivG := ((Complex.ofRealCLM.hasFDerivAt.comp x hd).const_smul h).cexp
  have reg : DifferentiableAt ℝ g x := derivG.differentiableAt
  refine ⟨reg.congr_of_eventuallyEq repr, ?_⟩
  intro v
  rw [repr.fderiv_eq, repr.eq_of_nhds]
  have read := congrArg (fun L : X →L[ℝ] ℂ ↦ L v) derivG.fderiv
  simpa [g, h, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using read

private theorem varying_complement_strain_of_speed
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target) (ξ : StrongDual ℝ X)
    (c y : X) (u : ℝ) (hu : u ≠ 0) (t k : S)
    (a : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ) (carrier : X → ℂ)
    (hcar : DifferentiableAt ℝ carrier (c + u • y))
    (hspeed : ∀ v, fderiv ℝ carrier (c + u • y) v = Complex.I * (2 : ℂ) / (u : ℂ) ^ 2 * carrier (c + u • y) * (ξ v : ℂ))
    (cut : DifferentiableAt ℝ χ (c + u • y)) :
    let x := c + u • y
    let z := fun p : X ↦ u⁻¹ • (p - c)
    let e := fun p ↦ (InnerProductSpace.toDual ℝ X).symm (a (z p))
    let f := fun p ↦ (χ p : ℂ) * ((u : ℂ) ^ 2 * carrier p)
    let read := (homogeneousStress j G (fun p ↦ (f p).re • e p) x k : ℂ) +
      Complex.I * (homogeneousStress j G (fun p ↦ (f p).im • e p) x k : ℂ)
    read - carrier x * (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) t : ℂ) =
      carrier x * ((χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) (k - t) : ℂ) +
        (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) +
          (mixedStressCovector j (fderiv ℝ χ x) (a y) k : ℂ))) := by
  intro x z e f read
  let L := mixedStressCovector j ξ (a y)
  have restore : z x = y := by simp [z, x, smul_smul, hu]
  have sy : ContDiff ℝ ∞ z := (contDiff_id.sub contDiff_const).const_smul _
  let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have se : ContDiff ℝ ∞ e := sharp.contDiff.comp (a.smooth'.comp sy)
  have hf := (Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt).mul
    (hcar.hasFDerivAt.const_mul ((u : ℂ) ^ 2))
  have hde : DifferentiableAt ℝ e x := se.differentiable (by simp) x
  have base : InnerProductSpace.toDual ℝ X (e x) = a y := by
    simp only [e, restore, LinearIsometryEquiv.apply_symm_apply]
  let v := contractionKernelCovectorOperator j.toLinearMap (a y) k
  have dr := Complex.reCLM.hasFDerivAt.comp x hf
  have di := Complex.imCLM.hasFDerivAt.comp x hf
  have hr := homogeneousStress_cutoff j G (fun p ↦ (f p).re) e dr.differentiableAt hde
  have hi := homogeneousStress_cutoff j G (fun p ↦ (f p).im) e di.differentiableAt hde
  have actual : read = f x * (homogeneousStress j G e x k : ℂ) + fderiv ℝ f x v := by
    dsimp only [read]
    rw [hr, hi, cutoffStress_eq_mixed, cutoffStress_eq_mixed, base]
    have realD : fderiv ℝ (fun p ↦ (f p).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
      (Complex.reCLM.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).fderiv
    have imagD : fderiv ℝ (fun p ↦ (f p).im) x = Complex.imCLM.comp (fderiv ℝ f x) :=
      (Complex.imCLM.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).fderiv
    simp only [add_apply, smul_apply, smul_eq_mul,
      mixedStressCovector_apply, realD, imagD, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    apply Complex.ext <;> (simp [v, Complex.mul_re, Complex.mul_im]; rfl)
  have df := congrArg (fun Dv : X →L[ℝ] ℂ ↦ Dv v) hf.fderiv
  change fderiv ℝ f x v = _ at df
  rw [actual, df, map_sub]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply]
  rw [hspeed v]
  change _ - _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((L k - L t : ℝ) : ℂ) +
    (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  simp only [f, Complex.ofReal_sub]
  have uc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((ξ v : ℂ) - (L t : ℂ)) +
    (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  field_simp [uc, L]
  ring

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] in
/-- **General-`k` (`0 < k`) Exact Strain Error Identity**:
Extends `MaterialHaarRoom.ordinary_double_kernel_strain_error` to ANY harmonic `k : ℤ` (`0 < k`)
satisfying `(k : ℝ) * u^2 = 2 * wave l`. -/
theorem ordinary_double_kernel_strain_error_general
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_slot : Fin P.count) (c y : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (q : (N₁.row c).ker) (u : ℝ) (hu : 0 < u) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (k : ℤ) (hk : 0 < k)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (center : X)
    (hpulse : (k : ℝ) * u ^ 2 = 2 * wave l) :
    let x := c + u • y
    let G := F₁ ∘ (chart.symm : X → M)
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let carrier := materialIntegerPhase (Finsupp.single l k) φ wave
    let cov := ordinaryReturnCovectors c u β carrier A B a b
    let H := (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x kv : ℂ)
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z - center)) → DifferentiableAt ℝ χ x →
    H - carrier x * (χ x : ℂ) * (P.slotOrdinaryKernelAction j_slot c t 2 A B y q +
        Complex.I * 2 * ((sym (a y) q : ℂ) + Complex.I * (sym (b y) q : ℂ))) =
      carrier x * P.slotOrdinaryDoubleKernelRemainder j_slot c y t q u A B a b χ := by
  intro x G field pt ξ β kv carrier cov H sym affine reg
  have phase := single_harmonic_character_speed l k hk φ wave ξ center x u hu hpulse affine
  let f := fun (Q : SchwartzMap X ℂ) z ↦ (χ z : ℂ) * ((u : ℂ) * (carrier z * Q (u⁻¹ • (z - c))))
  let g := fun z ↦ (χ z : ℂ) * ((u : ℂ) ^ 2 * carrier z)
  let up := fun (h : SchwartzMap X (StrongDual ℝ X)) z ↦
    (InnerProductSpace.toDual ℝ X).symm (h (u⁻¹ • (z - c)))
  let col := fun (h : SchwartzMap X (StrongDual ℝ X)) ↦
    (homogeneousStress N₁.stress G (fun z ↦ (g z).re • up h z) x kv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G (fun z ↦ (g z).im • up h z) x kv : ℂ)
  let read := fun (s : ℝ) (h : SchwartzMap X ℂ) ↦
    ordinaryColumnStrain N₁.stress G (β 0) (f h) x kv +
      Complex.I * (s : ℂ) * ordinaryColumnStrain N₁.stress G (β 1) (f h) x kv
  have cols : H = (read 1 A + read (-1) B) + (col a + Complex.I * col b) := by
    have h := ordinaryReturnCovectors_stress_columns N₁.stress G c u β carrier A B a b χ x kv reg phase.1
    dsimp only at h
    dsimp only [H, cov]
    rw [h]
    dsimp only [read, col, up, g, f]
    push_cast
    ring
  let kfun := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z) q.val
  let rem := fun (s : ℝ) (h : SchwartzMap X ℂ) ↦
    let sy := P.slotOrdinaryOffsetSymbols j_slot c t q s
    ordinaryOffsetRemainder u 2 c sy.1 sy.2.1 sy.2.2 h y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) kv : ℂ) +
    Complex.I * (s : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) kv : ℂ)
  let comp := fun (h : SchwartzMap X (StrongDual ℝ X)) ↦
    (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (h y) (kv - q.val) : ℂ) +
      (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress G (up h) x kv : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) kv : ℂ))
  have cut_real (s : ℝ) (h : SchwartzMap X ℂ) :
      read s h = carrier x * ((χ x : ℂ) *
        (let sy := P.slotOrdinaryOffsetSymbols j_slot c t q s
         ordinaryOffsetOperator u 2 c sy.1 sy.2.1 sy.2.2 h y) +
        (u : ℂ) * h y * cut s) := by
    let A0 := fun (i : Fin 2) z ↦ (mixedStressCovector N₁.stress ξ (β i) (kfun z) : ℂ)
    let Q0 := fun (i : Fin 2) (a' : Fin n) z ↦
      (mixedStressCovector N₁.stress (EuclideanSpace.proj a') (β i) (kfun z) : ℂ)
    let Γ0 := fun (i : Fin 2) z ↦ (homogeneousStress N₁.stress G
      (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i)) z (kfun z) : ℂ)
    have h0 := ordinaryOffsetOperator_cut_column N₁.stress G ξ (β 0) kfun c u 2 hu.ne'
      carrier χ h y phase.1 reg phase.2
    have h1 := ordinaryOffsetOperator_cut_column N₁.stress G ξ (β 1) kfun c u 2 hu.ne'
      carrier χ h y phase.1 reg phase.2
    dsimp only [read, cut]
    rw [h0, h1]
    have hjoin :
        (let sy := P.slotOrdinaryOffsetSymbols j_slot c t q s
         ordinaryOffsetOperator u 2 c sy.1 sy.2.1 sy.2.2 h y) =
        ordinaryOffsetOperator u 2 c (A0 0) (Q0 0) (Γ0 0) h y +
          (Complex.I * (s : ℂ)) * ordinaryOffsetOperator u 2 c (A0 1) (Q0 1) (Γ0 1) h y := by
      have hsum :
          (∑ i : Fin n,
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0) (kfun (c + u • y)) : ℂ) +
              Complex.I * (s : ℂ) *
                (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1) (kfun (c + u • y)) : ℂ)) *
              fderiv ℝ (h : X → ℂ) y (axisₛ i)) =
          (∑ i : Fin n,
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0) (kfun (c + u • y)) : ℂ) *
              fderiv ℝ (h : X → ℂ) y (axisₛ i)) +
          (Complex.I * (s : ℂ)) * (∑ i : Fin n,
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1) (kfun (c + u • y)) : ℂ) *
              fderiv ℝ (h : X → ℂ) y (axisₛ i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, MaterialHaarRoom.slotProjectedOrdinarySymbol,
        ordinaryOffsetOperator, A0, Q0, Γ0, kfun, field, pt, ξ, β, G]
      rw [hsum]; ring
    rw [hjoin]
    dsimp only [A0, Q0, Γ0, kfun, x]
    ring
  have cancel := P.slot_two_column_offset_residual std j_slot c hc t 2 u hu A B y q
  have modes : read 1 A + read (-1) B - carrier x * (χ x : ℂ) * P.slotOrdinaryKernelAction j_slot c t 2 A B y q =
      carrier x * ((χ x : ℂ) * (rem 1 A + rem (-1) B) + (u : ℂ) * (A y * cut 1 + B y * cut (-1))) := by
    rw [cut_real 1 A, cut_real (-1) B]
    dsimp only [rem]
    linear_combination carrier x * (χ x : ℂ) * cancel
  have lawC (h : SchwartzMap X (StrongDual ℝ X)) :
      col h - carrier x * (χ x : ℂ) * (Complex.I * 2) * (sym (h y) q : ℂ) = carrier x * comp h :=
    varying_complement_strain_of_speed N₁.stress G ξ c y u hu.ne' q.val kv h χ carrier phase.1 phase.2 reg
  rw [cols]
  change _ = carrier x * ((χ x : ℂ) * (rem 1 A + rem (-1) B) +
    (u : ℂ) * (A y * cut 1 + B y * cut (-1)) + comp a + Complex.I * comp b)
  linear_combination modes + lawC a + Complex.I * lawC b

/-! ### Local Convex-Ball Divided-Difference & Offset-Remainder Bounds -/

/-- Local version of `OrdinaryOffsetCoefficientPrice` restricted to a convex closed ball `K`. -/
def OrdinaryOffsetCoefficientPriceOn (K : Set X) (b : ℝ) (J : ℕ) (C : ℝ)
    (A : X → ℂ) (dir : Fin n → X → ℂ) (Γ : X → ℂ) : Prop :=
  (∀ k ≤ J, ∀ x ∈ K, b ^ k * ‖iteratedFDeriv ℝ (k + 2) A x‖ ≤ C / b) ∧
  (∀ i, ∀ k ≤ J, ∀ x ∈ K, b ^ k * ‖iteratedFDeriv ℝ (k + 1) (dir i) x‖ ≤ C) ∧
  (∀ k ≤ J, ∀ x ∈ K, b ^ k * ‖iteratedFDeriv ℝ k Γ x‖ ≤ C / b)

theorem local_dilatedJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (opΩ : IsOpen Ω) (g : X → F) (regular : ContDiffOn ℝ ∞ g Ω)
    (c : X) (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (Y : X) (hmem : c + d • Y ∈ Ω) :
    ‖iteratedFDeriv ℝ k (fun y ↦ g (c + d • y)) Y‖ =
      d ^ k * ‖iteratedFDeriv ℝ k g (c + d • Y)‖ := by
  induction k generalizing F with
  | zero =>
    simp [norm_iteratedFDeriv_zero]
  | succ m ih =>
    have hpre : IsOpen ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
      opΩ.preimage (continuous_const.add (continuous_id.const_smul d))
    have hdg : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := regular.fderiv_of_isOpen opΩ (by simp)
    have hfd_eq : fderiv ℝ (fun y ↦ g (c + d • y)) =ᶠ[𝓝 Y] fun y ↦ d • fderiv ℝ g (c + d • y) := by
      filter_upwards [hpre.mem_nhds hmem] with z hz
      let sc : X →L[ℝ] X := d • ContinuousLinearMap.id ℝ X
      have haff : HasFDerivAt (fun w : X ↦ c + d • w) sc z := sc.hasFDerivAt.const_add c
      have hcomp := ((regular.contDiffAt (opΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z haff
      have hsc : (fderiv ℝ g (c + d • z)).comp sc = d • fderiv ℝ g (c + d • z) := by
        ext v; simp [sc]
      change fderiv ℝ (g ∘ fun w : X ↦ c + d • w) z = _
      rw [hcomp.fderiv, hsc]
    have hdg_comp : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ g (c + d • y)) Y :=
      (hdg.contDiffAt (opΩ.mem_nhds hmem)).comp Y (contDiffAt_const.add (contDiffAt_id.const_smul d))
    rw [← norm_iteratedFDeriv_fderiv, (hfd_eq.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_const_smul_apply' (hdg_comp.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg hd, ih (fderiv ℝ g) hdg, norm_iteratedFDeriv_fderiv, pow_succ', mul_assoc]

private theorem local_difference_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (opΩ : IsOpen Ω) (g : X → F) (regular : ContDiffOn ℝ ∞ g Ω)
    (c : X) (d : ℝ) (hd : 0 < d) (Y : X) (hmem : c + d • Y ∈ Ω) :
    fderiv ℝ (materialFirstDifference d c g) Y = fderiv ℝ g (c + d • Y) ∧
    fderiv ℝ (materialSecondDifference d c g) Y = materialFirstDifference d c (fderiv ℝ g) Y := by
  let scale := d • ContinuousLinearMap.id ℝ X
  have affine : HasFDerivAt (fun z : X ↦ c + d • z) scale Y :=
    scale.hasFDerivAt.const_add c
  have deriv : HasFDerivAt (fun z ↦ g (c + d • z)) (d • fderiv ℝ g (c + d • Y)) Y := by
    have original := ((regular.contDiffAt (opΩ.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp Y affine
    have hsc : (fderiv ℝ g (c + d • Y)).comp scale = d • fderiv ℝ g (c + d • Y) := by
      ext v; simp [scale]
    rw [← hsc]
    exact original
  constructor
  · have he := (((deriv.sub_const (g c)).const_smul d⁻¹).fderiv)
    have hf1 : materialFirstDifference d c g = d⁻¹ • (fun x ↦ g (c + d • x) - g c) := rfl
    rw [hf1, he]
    simp [smul_smul, hd.ne']
  · have he := ((((deriv.sub_const (g c)).sub
      ((fderiv ℝ g c).hasFDerivAt.const_smul d)).const_smul ((d⁻¹) ^ 2)).fderiv)
    have scaled : (d ^ 2)⁻¹ * d = d⁻¹ := by field_simp
    have hf2 : materialSecondDifference d c g =
        (d⁻¹) ^ 2 • ((fun x ↦ g (c + d • x) - g c) - d • (fderiv ℝ g c : X → F)) := by
      funext x; simp [materialSecondDifference]
    rw [hf2, he]
    simp only [materialFirstDifference, smul_sub, smul_smul, inv_pow, scaled]

private theorem local_mean_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : X → F) (Y : X) (atZero : g 0 = 0)
    (hdiff : ∀ z ∈ closedBall (0 : X) ‖Y‖, DifferentiableAt ℝ g z)
    (M₀ : ℝ) (bound : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ g z‖ ≤ M₀) :
    ‖g Y‖ ≤ M₀ * ‖Y‖ := by
  have ha := (convex_closedBall (0 : X) ‖Y‖).norm_image_sub_le_of_norm_fderiv_le
    hdiff bound (mem_closedBall_self (norm_nonneg Y)) (show Y ∈ closedBall (0 : X) ‖Y‖ by simp)
  simpa only [atZero, sub_zero] using ha

/-- Local version of `material_divided_difference_prices` on any closed ball `closedBall c R ⊆ Ω`. -/
theorem local_material_divided_difference_prices {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (g : X → F) (regular : ContDiffOn ℝ ∞ g Ω)
    (b d : ℝ) (hd : 0 < d) (hb : d ≤ b) (J : ℕ) (K : ℝ) (nn : 0 ≤ K)
    (Y : X) (hY : c + d • Y ∈ closedBall c R) :
    let K_ball := closedBall c R
    let price := fun (shift : ℕ) (fee : ℝ) ↦ ∀ k ≤ J, ∀ x ∈ K_ball,
      b ^ k * ‖iteratedFDeriv ℝ (k + shift) g x‖ ≤ fee
    (price 0 K → ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun y ↦ g (c + d • y)) Y‖ ≤ K) ∧
    (price 1 K → ∀ k ≤ J, ‖iteratedFDeriv ℝ k (materialFirstDifference d c g) Y‖ ≤ K * (1 + ‖Y‖)) ∧
    (price 2 (K / b) → ∀ k ≤ J, ‖iteratedFDeriv ℝ k (materialSecondDifference d c g) Y‖ ≤
      (K / b) * (1 + ‖Y‖) ^ 2) := by
  intro K_ball price
  have bp : 0 < b := hd.trans_le hb
  have hYnorm : d * ‖Y‖ ≤ R := by
    have h1 := mem_closedBall.mp hY
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le] at h1
    exact h1
  have hseg : ∀ z ∈ closedBall (0 : X) ‖Y‖, c + d • z ∈ K_ball := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hz hd.le).trans hYnorm
  have hYΩ : c + d • Y ∈ Ω := hball hY
  have hpre : IsOpen ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    opΩ.preimage (continuous_const.add (continuous_id.const_smul d))
  have hdg : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := regular.fderiv_of_isOpen opΩ (by simp)
  have hddg : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ g)) Ω := hdg.fderiv_of_isOpen opΩ (by simp)
  have dclip (k : ℕ) (a : ℝ) (ha : 0 ≤ a) : d ^ k * a ≤ b ^ k * a := by gcongr
  have hfd1_eq : EqOn (fderiv ℝ (materialFirstDifference d c g))
      (fun z ↦ fderiv ℝ g (c + d • z)) ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    fun z hz ↦ (local_difference_fderiv opΩ g regular c d hd z hz).1
  have hfd2_eq : EqOn (fderiv ℝ (materialSecondDifference d c g))
      (materialFirstDifference d c (fderiv ℝ g)) ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    fun z hz ↦ (local_difference_fderiv opΩ g regular c d hd z hz).2
  have hfd_dg_eq : EqOn (fderiv ℝ (materialFirstDifference d c (fderiv ℝ g)))
      (fun z ↦ fderiv ℝ (fderiv ℝ g) (c + d • z)) ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    fun z hz ↦ (local_difference_fderiv opΩ (fderiv ℝ g) hdg c d hd z hz).1
  refine ⟨?_, ?_, ?_⟩
  · intro pay k hk
    rw [local_dilatedJet opΩ g regular c d hd.le k Y hYΩ]
    exact (dclip k _ (norm_nonneg _)).trans (by simpa using pay k hk (c + d • Y) hY)
  · intro pay k hk
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      have hdiff1 : ∀ z ∈ closedBall (0 : X) ‖Y‖, DifferentiableAt ℝ (materialFirstDifference d c g) z := by
        intro z hz
        have hcomp : ContDiffAt ℝ ∞ (fun w ↦ g (c + d • w)) z :=
          (regular.contDiffAt (opΩ.mem_nhds (hball (hseg z hz)))).comp z
            (contDiffAt_const.add (contDiffAt_id.const_smul d))
        exact ((hcomp.sub contDiffAt_const).const_smul d⁻¹).differentiableAt (by simp)
      have hgrad1 : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ (materialFirstDifference d c g) z‖ ≤ K := by
        intro z hz
        rw [hfd1_eq (hball (hseg z hz)), ← norm_iteratedFDeriv_one]
        have h0 := pay 0 (Nat.zero_le _) (c + d • z) (hseg z hz)
        rw [pow_zero, one_mul] at h0
        exact h0
      exact (local_mean_lipschitz _ Y (by simp [materialFirstDifference]) hdiff1 K hgrad1).trans
        (by nlinarith only [nn])
    · rw [← norm_iteratedFDeriv_fderiv]
      have hev : fderiv ℝ (materialFirstDifference d c g) =ᶠ[𝓝 Y] fun z ↦ fderiv ℝ g (c + d • z) :=
        hfd1_eq.eventuallyEq_of_mem (hpre.mem_nhds hYΩ)
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds,
        local_dilatedJet opΩ (fderiv ℝ g) hdg c d hd.le k Y hYΩ, norm_iteratedFDeriv_fderiv]
      exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) (c + d • Y) hY)).trans
        (by nlinarith only [mul_nonneg nn (norm_nonneg Y)])
  · intro pay k hk
    let R0 := K / b
    have nr : 0 ≤ R0 := div_nonneg nn bp.le
    have hhess : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ (fderiv ℝ g) (c + d • z)‖ ≤ R0 := by
      intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      simpa only [zero_add, pow_zero, one_mul] using pay 0 (Nat.zero_le _) (c + d • z) (hseg z hz)
    have hdiff_grad : ∀ z ∈ closedBall (0 : X) ‖Y‖,
        DifferentiableAt ℝ (materialFirstDifference d c (fderiv ℝ g)) z := by
      intro z hz
      have hcomp : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ g (c + d • w)) z :=
        (hdg.contDiffAt (opΩ.mem_nhds (hball (hseg z hz)))).comp z
          (contDiffAt_const.add (contDiffAt_id.const_smul d))
      exact ((hcomp.sub contDiffAt_const).const_smul d⁻¹).differentiableAt (by simp)
    have hgrad2 : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ (materialSecondDifference d c g) z‖ ≤ R0 * ‖z‖ := by
      intro z hz
      rw [hfd2_eq (hball (hseg z hz))]
      have hsub : closedBall (0 : X) ‖z‖ ⊆ closedBall (0 : X) ‖Y‖ := by
        intro w hw
        rw [mem_closedBall, dist_zero_right] at hw hz ⊢
        exact hw.trans hz
      exact local_mean_lipschitz _ z (by simp [materialFirstDifference])
        (fun w hw ↦ hdiff_grad w (hsub hw)) R0 (fun w hw ↦ by
          rw [hfd_dg_eq (hball (hseg w (hsub hw)))]
          exact hhess w (hsub hw))
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      have hdiff2 : ∀ z ∈ closedBall (0 : X) ‖Y‖, DifferentiableAt ℝ (materialSecondDifference d c g) z := by
        intro z hz
        have hcomp : ContDiffAt ℝ ∞ (fun w ↦ g (c + d • w)) z :=
          (regular.contDiffAt (opΩ.mem_nhds (hball (hseg z hz)))).comp z
            (contDiffAt_const.add (contDiffAt_id.const_smul d))
        exact (((hcomp.sub contDiffAt_const).sub
          ((fderiv ℝ g c).contDiff.contDiffAt.const_smul d)).const_smul ((d⁻¹) ^ 2)).differentiableAt (by simp)
      have hbound := local_mean_lipschitz _ Y (by simp [materialSecondDifference]) hdiff2 (R0 * ‖Y‖)
        (fun z hz ↦ (hgrad2 z hz).trans (mul_le_mul_of_nonneg_left (by simpa using hz) nr))
      exact hbound.trans (by nlinarith only [nr, mul_nonneg nr (norm_nonneg Y)])
    · rcases k with _ | k
      · rw [norm_iteratedFDeriv_one]
        exact (hgrad2 Y (by simp)).trans
          (by nlinarith only [nr, mul_nonneg nr (norm_nonneg Y), mul_nonneg nr (sq_nonneg ‖Y‖)])
      · rw [← norm_iteratedFDeriv_fderiv]
        have hev2 : fderiv ℝ (materialSecondDifference d c g) =ᶠ[𝓝 Y]
            materialFirstDifference d c (fderiv ℝ g) :=
          hfd2_eq.eventuallyEq_of_mem (hpre.mem_nhds hYΩ)
        rw [(hev2.iteratedFDeriv ℝ (k + 1)).eq_of_nhds, ← norm_iteratedFDeriv_fderiv]
        have hev3 : fderiv ℝ (materialFirstDifference d c (fderiv ℝ g)) =ᶠ[𝓝 Y]
            fun z ↦ fderiv ℝ (fderiv ℝ g) (c + d • z) :=
          hfd_dg_eq.eventuallyEq_of_mem (hpre.mem_nhds hYΩ)
        rw [(hev3.iteratedFDeriv ℝ k).eq_of_nhds,
          local_dilatedJet opΩ (fderiv ℝ (fderiv ℝ g)) hddg c d hd.le k Y hYΩ,
          norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
        exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) (c + d • Y) hY)).trans
          (by nlinarith only [mul_nonneg nr (norm_nonneg Y), mul_nonneg nr (sq_nonneg ‖Y‖)])

private theorem local_product_le
    {O : Set X} (opO : IsOpen O)
    (g : X → ℂ) (h : X → ℂ) (Y : X) (hYO : Y ∈ O) (sg : ContDiffOn ℝ ∞ g O) (sh : ContDiffOn ℝ ∞ h O)
    (k j : ℕ) (K F₀ : ℝ) (hK : 0 ≤ K)
    (gjet : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g Y‖ ≤ K * (1 + ‖Y‖) ^ 2)
    (hjet : ∀ s ≤ j, (1 + ‖Y‖) ^ (k + 2) * ‖iteratedFDeriv ℝ s h Y‖ ≤ F₀) :
    (1 + ‖Y‖) ^ k * ‖iteratedFDeriv ℝ j (fun y ↦ g y * h y) Y‖ ≤ (2 : ℝ) ^ j * K * F₀ := by
  let W := 1 + ‖Y‖
  have pw : 0 ≤ W := by positivity
  have hmul := local_norm_iteratedFDeriv_mul_le opO sg sh hYO j
  apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg pw k)).trans
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range (j + 1),
        W ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g Y‖ * ‖iteratedFDeriv ℝ (j - i) h Y‖)
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * F₀) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          W ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g Y‖ * ‖iteratedFDeriv ℝ (j - i) h Y‖)
            ≤ W ^ k * ((j.choose i : ℝ) * (K * W ^ 2) * ‖iteratedFDeriv ℝ (j - i) h Y‖) := by
              gcongr; exact gjet i hij
          _ = (j.choose i : ℝ) * K * (W ^ (k + 2) * ‖iteratedFDeriv ℝ (j - i) h Y‖) := by
              rw [pow_add]; ring
          _ ≤ (j.choose i : ℝ) * K * F₀ :=
              mul_le_mul_of_nonneg_left (hjet (j - i) (Nat.sub_le j i)) (by positivity)
          _ = (j.choose i : ℝ) * (K * F₀) := by ring
    _ = ((∑ i ∈ Finset.range (j + 1), j.choose i : ℕ) : ℝ) * (K * F₀) := by
        push_cast; rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ j * K * F₀ := by rw [Nat.sum_range_choose]; push_cast; ring

/-- Local cutoff-multiplied version of `ordinaryOffsetRemainder_rectangle`:
Requires `A, dir, Γ` to be smooth ONLY on open `Ω ⊇ closedBall c R ⊇ tsupport χ` and priced
ONLY on `closedBall c R`, avoiding any global extension! -/
theorem local_ordinaryOffsetRemainder_cut_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (u b : ℝ) (hu : 0 < u) (hub : u ≤ b) (hb1 : b ≤ 1)
    (J : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (A : X → ℂ) (dir : Fin n → X → ℂ) (Γ : X → ℂ)
    (sa : ContDiffOn ℝ ∞ A Ω) (sd : ∀ i, ContDiffOn ℝ ∞ (dir i) Ω) (sg : ContDiffOn ℝ ∞ Γ Ω)
    (price : OrdinaryOffsetCoefficientPriceOn (closedBall c R) b J K A dir Γ)
    (χ : X → ℝ) (bχ : Pos) (Cχ : ℝ)
    (hχjet : ForcingJet J bχ univ univ χ Cχ) (hχsupp : tsupport χ ⊆ closedBall c R)
    (f : SchwartzMap X ℂ) {p l : ℕ} (hp : p ≤ J) (hl : l ≤ J) (Y : X) :
    (1 + ‖Y‖) ^ p *
      ‖iteratedFDeriv ℝ l (fun z ↦ (χ (c + u • z) : ℂ) * ordinaryOffsetRemainder u 2 c A dir Γ f z) Y‖ ≤
      (2 : ℝ) ^ l * ((max 1 (u / (bχ : ℝ))) ^ J * Cχ) *
        ((u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f) := by
  classical
  have hCχ0 : 0 ≤ Cχ := hχjet.budget.2.1
  have hmax1 : (1 : ℝ) ≤ max 1 (u / (bχ : ℝ)) := le_max_left _ _
  have hrect0 : 0 ≤ ordinarySchwartzRectangle n J f := by
    unfold ordinarySchwartzRectangle
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  by_cases hhit : c + u • Y ∈ tsupport χ
  · have hYball : c + u • Y ∈ closedBall c R := hχsupp hhit
    have hYΩ : c + u • Y ∈ Ω := hball hYball
    have bp : 0 < b := hu.trans_le hub
    have nkb : 0 ≤ K / b := div_nonneg hK bp.le
    let C0 : ℝ := 3 * (K / b)
    have hC0 : 0 ≤ C0 := mul_nonneg (by norm_num) nkb
    have kbc : K / b ≤ C0 := by dsimp only [C0]; linarith
    have kc : K ≤ C0 := ((le_div_iff₀ bp).2 (mul_le_of_le_one_right hK hb1)).trans kbc
    let W := 1 + ‖Y‖
    have wn : 0 ≤ W := by positivity
    have wone : 1 ≤ W := by dsimp only [W]; linarith [norm_nonneg Y]
    have w2 : W ≤ W ^ 2 := by nlinarith only [wone, sq_nonneg (W - 1)]
    let Index := Unit ⊕ (Fin n ⊕ Unit)
    let g_idx : Index → X → ℂ := Sum.elim
      (fun _ y ↦ (Complex.I * (2 : ℂ)) * materialSecondDifference u c A y)
      (Sum.elim (fun i ↦ materialFirstDifference u c (dir i)) (fun _ y ↦ Γ (c + u • y)))
    let h_idx : Index → X → ℂ := Sum.elim (fun _ ↦ (f : X → ℂ))
      (Sum.elim (fun i y ↦ fderiv ℝ (f : X → ℂ) y (axisₛ i)) (fun _ ↦ (f : X → ℂ)))
    let V_open : Set X := (fun z : X ↦ c + u • z) ⁻¹' Ω
    have opV : IsOpen V_open := opΩ.preimage (continuous_const.add (continuous_id.const_smul u))
    have hYV : Y ∈ V_open := hYΩ
    have haffOn : ContDiffOn ℝ ∞ (fun z : X ↦ c + u • z) V_open :=
      (contDiff_const.add (contDiff_id.const_smul u)).contDiffOn
    have haff : ContDiffAt ℝ ∞ (fun z : X ↦ c + u • z) Y :=
      contDiffAt_const.add (contDiffAt_id.const_smul u)
    have hprod_smOn (a : Index) : ContDiffOn ℝ ∞ (g_idx a) V_open ∧ ContDiffOn ℝ ∞ (h_idx a) V_open := by
      rcases a with _ | (i | _)
      · refine ⟨?_, f.smooth'.contDiffOn⟩
        have hA : ContDiffOn ℝ ∞ (fun z ↦ A (c + u • z)) V_open := sa.comp haffOn (fun _ hz ↦ hz)
        have hmd : ContDiffOn ℝ ∞ (materialSecondDifference u c A) V_open :=
          (((hA.sub contDiffOn_const).sub
            ((fderiv ℝ A c).contDiff.contDiffOn.const_smul u)).const_smul ((u⁻¹) ^ 2))
        exact contDiffOn_const.mul hmd
      · refine ⟨?_, ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn⟩
        have hD : ContDiffOn ℝ ∞ (fun z ↦ dir i (c + u • z)) V_open := (sd i).comp haffOn (fun _ hz ↦ hz)
        exact (hD.sub contDiffOn_const).const_smul u⁻¹
      · exact ⟨sg.comp haffOn (fun _ hz ↦ hz), f.smooth'.contDiffOn⟩
    have hprod_sm (a : Index) : ContDiffAt ℝ ∞ (g_idx a) Y ∧ ContDiffAt ℝ ∞ (h_idx a) Y :=
      ⟨(hprod_smOn a).1.contDiffAt (opV.mem_nhds hYV), (hprod_smOn a).2.contDiffAt (opV.mem_nhds hYV)⟩
    have hgp (a : Index) (i : ℕ) (hi : i ≤ l) : ‖iteratedFDeriv ℝ i (g_idx a) Y‖ ≤ C0 * W ^ 2 := by
      have ij : i ≤ J := hi.trans hl
      rcases a with _ | (idx | _)
      · have hmd : ContDiffAt ℝ ∞ (materialSecondDifference u c A) Y := by
          have hA := (sa.contDiffAt (opΩ.mem_nhds hYΩ)).comp Y haff
          exact (((hA.sub contDiffAt_const).sub
            ((fderiv ℝ A c).contDiff.contDiffAt.const_smul u)).const_smul ((u⁻¹) ^ 2))
        change ‖iteratedFDeriv ℝ i (fun y ↦ (Complex.I * (2 : ℂ)) • materialSecondDifference u c A y) Y‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply' (hmd.of_le (by simp)), norm_smul, norm_mul,
          Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have raw := (local_material_divided_difference_prices opΩ c hball A sa b u hu hub J K hK Y hYball).2.2
          price.1 i ij
        calc
          2 * ‖iteratedFDeriv ℝ i (materialSecondDifference u c A) Y‖
            ≤ 2 * ((K / b) * W ^ 2) := mul_le_mul_of_nonneg_left raw (by norm_num)
          _ ≤ C0 * W ^ 2 := by dsimp only [C0]; nlinarith [mul_nonneg nkb (sq_nonneg W)]
      · have first := (local_material_divided_difference_prices opΩ c hball (dir idx) (sd idx)
          b u hu hub J K hK Y hYball).2.1 (price.2.1 idx) i ij
        exact first.trans (mul_le_mul kc w2 wn (nkb.trans kbc))
      · have base := (local_material_divided_difference_prices opΩ c hball Γ sg
          b u hu hub J (K / b) nkb Y hYball).1 (by simpa using price.2.2) i ij
        exact base.trans (kbc.trans (le_mul_of_one_le_right (nkb.trans kbc) (wone.trans w2)))
    have hhp (a : Index) (s : ℕ) (hs : s ≤ l) :
        W ^ (p + 2) * ‖iteratedFDeriv ℝ s (h_idx a) Y‖ ≤ ordinarySchwartzRectangle n J f := by
      have hsJ : s ≤ J := hs.trans hl
      have hbase (m : ℕ) (hm : m ≤ J + 1) :
          W ^ (p + 2) * ‖iteratedFDeriv ℝ m (f : X → ℂ) Y‖ ≤ ordinarySchwartzRectangle n J f :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (J + 2, J + 1)) (by omega) hm f Y
      rcases a with _ | (idx | _)
      · exact hbase s (by omega)
      · have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (f : X → ℂ)) Y :=
          (f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt
        have h1 := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := axisₛ idx) (n := s) (x := Y)
          hf' (by simp)
        rw [norm_iteratedFDeriv_fderiv] at h1
        have hax : ‖axisₛ idx‖ ≤ 1 := by simp [EuclideanSpace.single, PiLp.norm_single]
        exact (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hax)) (pow_nonneg wn _)).trans
          (hbase (s + 1) (by omega))
      · exact hbase s (by omega)
    have hrem_bound : ∀ s ≤ l, W ^ p * ‖iteratedFDeriv ℝ s (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖ ≤
        (u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f := by
      intro s hs
      let total := fun y ↦ ∑ a : Index, g_idx a y * h_idx a y
      have htot_sm : ContDiffAt ℝ ∞ total Y :=
        ContDiffAt.sum fun a _ ↦ (hprod_sm a).1.mul (hprod_sm a).2
      have heq : ordinaryOffsetRemainder u 2 c A dir Γ f = fun y ↦ u • total y := by
        funext y
        simp only [ordinaryOffsetRemainder, total, Index, Fintype.sum_sum_type, Finset.univ_unique,
          Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, g_idx, h_idx, Complex.real_smul,
          Complex.ofReal_ofNat]
        ring
      rw [heq, iteratedFDeriv_const_smul_apply' (htot_sm.of_le (by simp)), norm_smul,
        Real.norm_of_nonneg hu.le]
      have hsumj : iteratedFDeriv ℝ s total Y =
          ∑ a : Index, iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y :=
        iteratedFDeriv_fun_sum_apply fun a _ ↦ ((hprod_sm a).1.mul (hprod_sm a).2).of_le (by simp)
      rw [hsumj]
      have hterm (a : Index) : W ^ p * ‖iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y‖ ≤
          (2 : ℝ) ^ s * C0 * ordinarySchwartzRectangle n J f :=
        local_product_le opV (g_idx a) (h_idx a) Y hYV (hprod_smOn a).1 (hprod_smOn a).2 p s C0 _ hC0
          (fun i hi ↦ hgp a i (hi.trans hs)) (fun r hr ↦ hhp a r (hr.trans hs))
      calc
        W ^ p * (u * ‖∑ a : Index, iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y‖)
          ≤ u * (W ^ p * ∑ a : Index, ‖iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y‖) := by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg wn p)) hu.le
        _ ≤ u * ∑ a : Index, (2 : ℝ) ^ s * C0 * ordinarySchwartzRectangle n J f := by
            rw [Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) hu.le
        _ ≤ u * ∑ _a : Index, (2 : ℝ) ^ l * C0 * ordinarySchwartzRectangle n J f := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_) hu.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hC0) hrect0
        _ = (u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index, Fintype.card_sum,
              Fintype.card_unit, Fintype.card_fin, C0]
            push_cast; ring
    have hχ_smOn : ContDiffOn ℝ ∞ (fun z ↦ (χ (c + u • z) : ℂ)) V_open :=
      (Complex.ofRealCLM.contDiff.comp ((contDiffOn_univ.mp hχjet.smooth).comp (contDiff_const.add (contDiff_id.const_smul u)))).contDiffOn
    have hrem_smOn : ContDiffOn ℝ ∞ (ordinaryOffsetRemainder u 2 c A dir Γ f) V_open := by
      have heq : ordinaryOffsetRemainder u 2 c A dir Γ f =
          fun y ↦ u • ∑ a : Index, g_idx a y * h_idx a y := by
        funext y
        simp only [ordinaryOffsetRemainder, Index, Fintype.sum_sum_type, Finset.univ_unique,
          Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, g_idx, h_idx, Complex.real_smul,
          Complex.ofReal_ofNat]
        ring
      rw [heq]
      exact (ContDiffOn.sum fun a _ ↦ (hprod_smOn a).1.mul (hprod_smOn a).2).const_smul u
    have hχ_der (i : ℕ) (hi : i ≤ l) :
        ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ ≤
          (max 1 (u / (bχ : ℝ))) ^ J * Cχ := by
      have hiJ : i ≤ J := hi.trans hl
      have h1 : ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ ≤
          ‖iteratedFDeriv ℝ i (fun z ↦ χ (c + u • z)) Y‖ := by
        have hcomp := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
          (f := fun z ↦ χ (c + u • z)) (x := Y) (n := i)
          (((contDiffOn_univ.mp hχjet.smooth).comp (contDiff_const.add (contDiff_id.const_smul u))).contDiffAt.of_le (by simp))
          le_rfl
        have hnorm1 : ‖Complex.ofRealCLM‖ ≤ 1 := by
          apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          intro t; simp
        exact hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm1)
      rw [local_dilatedJet isOpen_univ χ hχjet.smooth c u hu.le i Y (mem_univ _)] at h1
      have hjet_i := hχjet.budget.2.2 i hiJ (c + u • Y) (mem_univ _)
      have hdiv : u ^ i * ‖iteratedFDeriv ℝ i χ (c + u • Y)‖ =
          (u / (bχ : ℝ)) ^ i * ((bχ : ℝ) ^ i * ‖iteratedFDeriv ℝ i χ (c + u • Y)‖) := by
        rw [div_pow]; field_simp [bχ.property.ne']
      rw [hdiv] at h1
      have hpow : (u / (bχ : ℝ)) ^ i ≤ (max 1 (u / (bχ : ℝ))) ^ J :=
        (pow_le_pow_left₀ (div_nonneg hu.le bχ.property.le) (le_max_right _ _) i).trans
          (pow_le_pow_right₀ hmax1 hiJ)
      exact h1.trans (mul_le_mul hpow hjet_i
        (mul_nonneg (pow_nonneg bχ.property.le i) (norm_nonneg _))
        (pow_nonneg (zero_le_one.trans hmax1) _))
    have hmul := local_norm_iteratedFDeriv_mul_le opV hχ_smOn hrem_smOn hYV l
    apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg wn p)).trans
    rw [Finset.mul_sum]
    let Mχ := (max 1 (u / (bχ : ℝ))) ^ J * Cχ
    let Mrem := (u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f
    have hMχ0 : 0 ≤ Mχ := mul_nonneg (pow_nonneg (zero_le_one.trans hmax1) _) hCχ0
    calc
      ∑ i ∈ Finset.range (l + 1),
          W ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ *
            ‖iteratedFDeriv ℝ (l - i) (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖)
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (Mχ * Mrem) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          calc
            W ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ *
                ‖iteratedFDeriv ℝ (l - i) (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖)
              = (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ *
                  (W ^ p * ‖iteratedFDeriv ℝ (l - i) (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖) := by ring
            _ ≤ (l.choose i : ℝ) * Mχ * Mrem :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (hχ_der i hil) (Nat.cast_nonneg _))
                  (hrem_bound (l - i) (Nat.sub_le l i))
                  (by positivity) (mul_nonneg (Nat.cast_nonneg _) hMχ0)
            _ = (l.choose i : ℝ) * (Mχ * Mrem) := by ring
      _ = ((∑ i ∈ Finset.range (l + 1), l.choose i : ℕ) : ℝ) * (Mχ * Mrem) := by
          push_cast; rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ l * Mχ * Mrem := by rw [Nat.sum_range_choose]; push_cast; ring
  · have hzero : (fun z ↦ (χ (c + u • z) : ℂ) * ordinaryOffsetRemainder u 2 c A dir Γ f z) =ᶠ[𝓝 Y] 0 := by
      have h1 : χ =ᶠ[𝓝 (c + u • Y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hhit
      have hcont : ContinuousAt (fun z : X ↦ c + u • z) Y :=
        (continuous_const.add (continuous_id.const_smul u)).continuousAt
      filter_upwards [h1.comp_tendsto hcont] with z hz
      simp only [Function.comp_apply, Pi.zero_apply] at hz
      change (χ (c + u • z) : ℂ) * _ = 0
      rw [hz, Complex.ofReal_zero, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    exact mul_nonneg
      (mul_nonneg (pow_nonneg zero_le_two l)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hmax1) J) hCχ0))
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (div_nonneg hu.le (hu.trans_le hub).le) (Nat.cast_nonneg _)) (by norm_num))
          (pow_nonneg zero_le_two l)) hK) hrect0)

/-! ### `fderiv ℝ proj` Jet Bound from `PurchasedNormalRowBounds` & Offset-Symbol Local Price -/

set_option maxHeartbeats 2800000 in
/-- **Pre-State Derivative Jet Price for `fderiv ℝ (metricKernelProjection met ∘ N.row)`**:
Because `PurchasedNormalRowBounds` supplies `WeightedJetBound ord b Z (fderiv ℝ N.row) B_row`
(so `‖D^1 N.row‖ = O(1)` with NO `1/b` factor!), the chain rule
`fderiv (proj) x = (fderiv (metricKernelProjection met) (N.row x)).comp (fderiv N.row x)`
yields `ForcingJet (J + 1) b Ω Z (fderiv ℝ proj) C_dproj` with NO `1/b` loss! -/
theorem exists_purchased_projection_fderiv_jet_price
    {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B_row I_row : ℝ) (hB : 0 ≤ B_row) (J : ℕ) :
    ∃ C_dproj : ℝ, 0 ≤ C_dproj ∧
      ∀ {Ω Z : Set X}, IsOpen Ω → Z ⊆ Ω → ∀ (b : Pos), (b : ℝ) ≤ 1 →
        ∀ (row : X → S →L[ℝ] W), ContDiffOn ℝ ∞ row Ω → (∀ x ∈ Ω, Surjective (row x)) →
        WeightedJetBound (J + 1) b Z (fderiv ℝ row) B_row →
        (∀ x ∈ Z, ∃ R : W →L[ℝ] S, Function.RightInverse R (row x) ∧ ‖R‖ ≤ I_row) →
        ForcingJet (J + 1) b Ω Z (fderiv ℝ (fun x ↦ metricKernelProjection met (row x))) C_dproj := by
  classical
  obtain ⟨A, hA, houter⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (V := S) (W := W) met positive I_row (J + 2)
  let F_der : (S →L[ℝ] W) → ((S →L[ℝ] W) →L[ℝ] (S →L[ℝ] S)) :=
    fderiv ℝ (metricKernelProjection met : (S →L[ℝ] W) → (S →L[ℝ] S))
  obtain ⟨fee, hfee, hcomp⟩ := ForcingJet.exists_weighted_composition_price (n := n)
    F_der (J + 1) A B_row hA
  refine ⟨(2 : ℝ) ^ (J + 1) * fee * B_row, by positivity, ?_⟩
  intro Ω Z opΩ hZΩ b hb1 row hsm honto hder hinv
  have hproj_sm : ContDiffOn ℝ ∞ (fun x ↦ metricKernelProjection met (row x)) Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const hsm (fun _ _ ↦ positive) honto
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ J + 1 → ∀ x ∈ Z, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i row x‖ ≤ B_row := by
    intro i hi1 hiJ x hx
    cases i with
    | zero => omega
    | succ k =>
      have hk : k ≤ J + 1 := by omega
      have hd := hder.2 k hk x hx
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) row x‖
          = (b : ℝ) * ((b : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) row x‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (mul_nonneg (pow_nonneg b.property.le k) (norm_nonneg _)) zero_le_one
        _ = B_row := one_mul _
  have hproj_at : ∀ x ∈ Ω, ContDiffAt ℝ ∞ (metricKernelProjection met : (S →L[ℝ] W) → (S →L[ℝ] S)) (row x) := by
    intro x hx
    let R_x := metricRowRightInverse met (row x)
    have hright : (row x).comp R_x = ContinuousLinearMap.id ℝ W := by
      ext w; exact metricRowRightInverse_rightInverse met positive (row x) (honto x hx) w
    obtain ⟨_, _, hout_x⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
      (V := S) (W := W) met positive ‖R_x‖ 0
    exact (hout_x (row x) R_x hright le_rfl).1
  have hF_comp_sm : ContDiffOn ℝ ∞ (F_der ∘ row) Ω := by
    intro x hx
    exact (((hproj_at x hx).fderiv_right (by simp)).comp x (hsm.contDiffAt (opΩ.mem_nhds hx))).contDiffWithinAt
  have hF_jet : ForcingJet (J + 1) b Ω Z (F_der ∘ row) fee := by
    refine hcomp b Ω Z row opΩ hZΩ hsm hF_comp_sm hrow_pos ?_
    intro x hx
    obtain ⟨R, hright, hRn⟩ := hinv x hx
    have hcompR : (row x).comp R = ContinuousLinearMap.id ℝ W := by ext w; exact hright w
    obtain ⟨hsmP, hbdP⟩ := houter (row x) R hcompR hRn
    refine ⟨hsmP.fderiv_right (by simp), fun k hk ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hbdP (k + 1) (by omega)
  have hdrow_sm : ContDiffOn ℝ ∞ (fderiv ℝ row) Ω := hsm.fderiv_of_isOpen opΩ (by simp)
  have hdrow_jet : ForcingJet (J + 1) b Ω Z (fderiv ℝ row) B_row :=
    ⟨hdrow_sm, hdrow_sm.of_le (by simp), hB, hder.2⟩
  have hbilin := ForcingJet.bilinear
    (V := (S →L[ℝ] W) →L[ℝ] (S →L[ℝ] S))
    (P := X →L[ℝ] (S →L[ℝ] W))
    (Q := X →L[ℝ] (S →L[ℝ] S))
    opΩ hZΩ
    (ContinuousLinearMap.compL ℝ X (S →L[ℝ] W) (S →L[ℝ] S))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
        (ContinuousLinearMap.opNorm_comp_le f g).trans (by rw [one_mul]))
    hF_jet hdrow_jet
  refine ForcingJet.congr opΩ hZΩ hbilin ?_
  intro x hx
  have h1 : HasFDerivAt (metricKernelProjection met) (F_der (row x)) (row x) :=
    ((hproj_at x hx).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt row (fderiv ℝ row x) x :=
    ((hsm.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact (h1.comp x h2).fderiv

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- **Pre-State Local Price for `MaterialHaarRoom.slotOrdinaryOffsetSymbols`**:
Combines `exists_purchased_projection_fderiv_jet_price` + `exists_metricKernelProjection_field_jet_price` +
`PhysicalSourceRowGeometry.harmonic_connection` to bound ALL THREE symbol components `(A, dir, Γ)`
of `P.slotOrdinaryOffsetSymbols j_slot c t q s` on `closedBall c R ⊆ P.window ∩ e.target` by
`(K_sym * ‖q.val‖)` with pre-state `K_sym`! -/
theorem exists_ordinary_offset_symbols_local_price
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (B_row I_row freq Bβ cG G₀ : ℝ)
    (hB : 0 ≤ B_row) (hfreq0 : 0 ≤ freq) (hBβ0 : 0 ≤ Bβ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ K_sym : ℝ, 0 ≤ K_sym ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j_slot : Fin P.count)
        (c : X) (t : body (P.sheet j_slot) (P.arity j_slot))
        (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (hstress : N₁.stress = j_st)
        {ord : ℕ} {t_row : ℝ} (hord : J + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (b : Pos) (hfit : (b : ℝ) ≤ 2 * t_row) (hb1 : (b : ℝ) ≤ 1)
        {R Δ R₀ R_B F₀ E₀ : ℝ} (hball : closedBall c R ⊆ P.window ∩ chart.target)
        (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R) b Δ (J + 1) cG G₀ R₀ R_B F₀ E₀)
        (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
        (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        (q : (N₁.row c).ker) (s : ℝ) (hs : |s| ≤ 1),
        let sym := P.slotOrdinaryOffsetSymbols j_slot c t q s
        ContDiffOn ℝ ∞ sym.1 (P.window ∩ chart.target) ∧
        (∀ i, ContDiffOn ℝ ∞ (sym.2.1 i) (P.window ∩ chart.target)) ∧
        ContDiffOn ℝ ∞ sym.2.2 (P.window ∩ chart.target) ∧
        OrdinaryOffsetCoefficientPriceOn (closedBall c R) (b : ℝ) J (K_sym * ‖q.val‖)
          sym.1 sym.2.1 sym.2.2 := by
  classical
  let met := registeredStressCoordinateMetric n
  have hpos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  obtain ⟨C_dproj, hCd0, hdproj⟩ := exists_purchased_projection_fderiv_jet_price (n := n)
    (W := CriticalEmbedding.E qDim) met hpos B_row I_row hB J
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hpos I_row B_row J
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  let R_conn : ℝ := (2 : ℝ) ^ J * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J * G₀ ^ 2) J
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  let C_conn : ℝ := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J * R_conn * G₀)
  have hCconn0 : 0 ≤ C_conn := by positivity
  let K_sym : ℝ := 2 * max 1 freq * Bβ * C_mix * C_dproj +
    2 * (2 : ℝ) ^ J * C_conn * Bβ * C_proj
  refine ⟨K_sym, by positivity, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j_slot c t hmet hstress ord t_row hord paid b hfit hb1
    R Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ q s hs sym
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R ⊆ P.window := hball.trans inter_subset_left
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, met, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hpos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  obtain ⟨hrows, hder_w, _⟩ := paid.2 b hfit (closedBall c R) hKwin
  have hder_J : WeightedJetBound (J + 1) b (closedBall c R) (fderiv ℝ N₁.row) B_row :=
    ⟨hder_w.1, fun k hk x hx ↦ hder_w.2 k (hk.trans hord) x hx⟩
  have hinv : ∀ x ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      Function.RightInverse R_inv (N₁.row x) ∧ ‖R_inv‖ ≤ I_row := fun x hx ↦
    ⟨_, (paid.1 x (hKwin hx)).2.1, (paid.1 x (hKwin hx)).2.2.1⟩
  have hdproj_jet : ForcingJet (J + 1) b Ω (closedBall c R) (fderiv ℝ proj) C_dproj :=
    hdproj opΩ hball b hb1 N₁.row (N₁.rowSmooth.mono hΩdom)
      (fun x hx ↦ N₁.onto x (hΩdom hx)) hder_J hinv
  have hrow_pos : ∀ k, 1 ≤ k → k ≤ J → ∀ x ∈ closedBall c R,
      (b : ℝ) ^ k * ‖iteratedFDeriv ℝ k N₁.row x‖ ≤ B_row := by
    intro k hk1 hkJ x hx
    cases k with
    | zero => omega
    | succ m =>
      have hm : m ≤ J + 1 := by omega
      have hd := hder_J.2 m hm x hx
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row x‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row x‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (mul_nonneg (pow_nonneg b.property.le m) (norm_nonneg _)) zero_le_one
        _ = B_row := one_mul _
  have hproj_jet : ForcingJet J b Ω (closedBall c R) proj C_proj :=
    hproj_fee b Ω (closedBall c R) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos
      (fun x hx ↦ let ⟨R_inv, hr, hn⟩ := hinv x hx; ⟨R_inv, ContinuousLinearMap.ext fun w ↦ hr w, hn⟩)
  have hβi (u : Fin 2) : ‖β u‖ ≤ Bβ := (norm_le_pi_norm β u).trans hβ
  have hmix_le (ζ η_v : StrongDual ℝ X) : ‖mixedStressCovector j_st ζ η_v‖ ≤ ‖ζ‖ * ‖η_v‖ * C_mix := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖ ≤ _
    calc
      ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖
        ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap η_v v‖ := ζ.le_opNorm _
      _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap η_v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap η_v).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖ζ‖ * ((C_mix * ‖η_v‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm η_v) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖ζ‖ * ‖η_v‖ * C_mix * ‖v‖ := by ring
  -- Helper for `read ζ x = (mix ζ (β 0) (proj x q) : ℂ) + I * s * (mix ζ (β 1) (proj x q) : ℂ)`
  have hread_info (ζ : StrongDual ℝ X) (Bζ : ℝ) (hBζ0 : 0 ≤ Bζ) (hζ : ‖ζ‖ ≤ Bζ) :
      let L_read : (Stress0 →L[ℝ] Stress0) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 0)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val)) +
        (Complex.I * (s : ℂ)) • Complex.ofRealCLM.comp
          ((mixedStressCovector j_st ζ (β 1)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val))
      ‖L_read‖ ≤ 2 * Bζ * Bβ * C_mix * ‖q.val‖ ∧
      (∀ x, (P.slotProjectedOrdinarySymbol c ζ (β 0) q x : ℂ) +
        Complex.I * (s : ℂ) * (P.slotProjectedOrdinarySymbol c ζ (β 1) q x : ℂ) = L_read (proj x)) := by
    intro L_read
    have hterm_norm (u : Fin 2) :
        ‖Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β u)).comp
          (ContinuousLinearMap.apply ℝ Stress0 q.val))‖ ≤ Bζ * Bβ * C_mix * ‖q.val‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro T
      change ‖((mixedStressCovector j_st ζ (β u) (T q.val) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      calc
        ‖mixedStressCovector j_st ζ (β u) (T q.val)‖
          ≤ ‖mixedStressCovector j_st ζ (β u)‖ * ‖T q.val‖ := (mixedStressCovector j_st ζ (β u)).le_opNorm _
        _ ≤ (‖ζ‖ * ‖β u‖ * C_mix) * (‖T‖ * ‖q.val‖) :=
            mul_le_mul (hmix_le ζ (β u)) (T.le_opNorm q.val) (norm_nonneg _) (by positivity)
        _ ≤ (Bζ * Bβ * C_mix) * (‖T‖ * ‖q.val‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hζ (hβi u) (norm_nonneg _) hBζ0) hCmix0) (by positivity)
        _ = Bζ * Bβ * C_mix * ‖q.val‖ * ‖T‖ := by ring
    refine ⟨?_, fun x ↦ ?_⟩
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro T
      let T0 := Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 0)).comp
        (ContinuousLinearMap.apply ℝ Stress0 q.val))
      let T1 := Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 1)).comp
        (ContinuousLinearMap.apply ℝ Stress0 q.val))
      have hIs : ‖Complex.I * (s : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs
      change ‖T0 T + (Complex.I * (s : ℂ)) * T1 T‖ ≤ _
      calc
        ‖T0 T + (Complex.I * (s : ℂ)) * T1 T‖
          ≤ ‖T0 T‖ + ‖(Complex.I * (s : ℂ)) * T1 T‖ := norm_add_le _ _
        _ = ‖T0 T‖ + ‖Complex.I * (s : ℂ)‖ * ‖T1 T‖ := by rw [norm_mul]
        _ ≤ ‖T0‖ * ‖T‖ + 1 * (‖T1‖ * ‖T‖) :=
            add_le_add (T0.le_opNorm T)
              (mul_le_mul hIs (T1.le_opNorm T) (norm_nonneg _) zero_le_one)
        _ ≤ (Bζ * Bβ * C_mix * ‖q.val‖) * ‖T‖ + 1 * ((Bζ * Bβ * C_mix * ‖q.val‖) * ‖T‖) :=
            add_le_add (mul_le_mul_of_nonneg_right (hterm_norm 0) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hterm_norm 1) (norm_nonneg _)) zero_le_one)
        _ = 2 * Bζ * Bβ * C_mix * ‖q.val‖ * ‖T‖ := by ring
    · simp only [MaterialHaarRoom.slotProjectedOrdinarySymbol, hproj_eq, hstress, L_read,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  -- Smoothness and derivative bounds for `sym.1` and `sym.2.1`
  have hL_deriv (ζ : StrongDual ℝ X) (Bζ : ℝ) (hBζ0 : 0 ≤ Bζ) (hζ : ‖ζ‖ ≤ Bζ)
      (m : ℕ) (hm : m ≤ J + 1) (x : X) (hx : x ∈ closedBall c R) :
      (b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (fun z ↦
        (P.slotProjectedOrdinarySymbol c ζ (β 0) q z : ℂ) +
        Complex.I * (s : ℂ) * (P.slotProjectedOrdinarySymbol c ζ (β 1) q z : ℂ)) x‖ ≤
        2 * Bζ * Bβ * C_mix * C_dproj * ‖q.val‖ := by
    obtain ⟨hLn, hLeq⟩ := hread_info ζ Bζ hBζ0 hζ
    set L_read := Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 0)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val)) +
        (Complex.I * (s : ℂ)) • Complex.ofRealCLM.comp
          ((mixedStressCovector j_st ζ (β 1)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val))
    have hfeq : (fun z ↦ (P.slotProjectedOrdinarySymbol c ζ (β 0) q z : ℂ) +
        Complex.I * (s : ℂ) * (P.slotProjectedOrdinarySymbol c ζ (β 1) q z : ℂ)) = fun z ↦ L_read (proj z) :=
      funext hLeq
    rw [hfeq]
    have hcomp := L_read.norm_iteratedFDeriv_comp_left
      ((hproj_sm.contDiffAt (opΩ.mem_nhds (hball hx))).of_le (by simp)) (n := m + 1) le_rfl
    have hdp := hdproj_jet.budget.2.2 m hm x hx
    rw [norm_iteratedFDeriv_fderiv] at hdp
    calc
      (b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (fun z ↦ L_read (proj z)) x‖
        ≤ (b : ℝ) ^ m * (‖L_read‖ * ‖iteratedFDeriv ℝ (m + 1) proj x‖) :=
          mul_le_mul_of_nonneg_left hcomp (pow_nonneg b.property.le m)
      _ = ‖L_read‖ * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) proj x‖) := by ring
      _ ≤ (2 * Bζ * Bβ * C_mix * ‖q.val‖) * C_dproj :=
          mul_le_mul hLn hdp (mul_nonneg (pow_nonneg b.property.le m) (norm_nonneg _)) (by positivity)
      _ = 2 * Bζ * Bβ * C_mix * C_dproj * ‖q.val‖ := by ring
  -- Smoothness and jet bound for `sym.2.2` via `PhysicalSourceRowGeometry.harmonic_connection`
  have hconn := geoRef.harmonic_connection opΩ hball hcG hG₀ le_rfl
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have hγ_term (u : Fin 2) :
      ForcingJet J b Ω (closedBall c R)
        (fun x ↦ homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) (fun _ ↦ sharp (β u)) x (proj x q.val))
        ((2 : ℝ) ^ J * (C_conn / (b : ℝ) * Bβ) * (C_proj * ‖q.val‖)) := by
    have h1 := hconn (sharp (β u))
    have hsh : ‖sharp (β u)‖ ≤ Bβ := by
      simpa only [sharp, LinearIsometryEquiv.norm_map] using hβi u
    have h1' : ForcingJet J b Ω (closedBall c R)
        (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) (fun _ ↦ sharp (β u)))
        (C_conn / (b : ℝ) * Bβ) := by
      refine h1.increase ?_
      have heq : ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J * R_conn * (G₀ / (b : ℝ))) =
          C_conn / (b : ℝ) := by dsimp only [C_conn]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsh (div_nonneg hCconn0 b.property.le)
    have h2 : ForcingJet J b Ω (closedBall c R) (fun x ↦ proj x q.val) (C_proj * ‖q.val‖) := by
      have hev := ForcingJet.linear opΩ hball (ContinuousLinearMap.apply ℝ Stress0 q.val) hproj_jet
      refine hev.increase ?_
      have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q.val‖ ≤ ‖q.val‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
          (T.le_opNorm q.val).trans_eq (mul_comm _ _)
      rw [mul_comm C_proj]
      exact mul_le_mul_of_nonneg_right hn hCp0
    exact ForcingJet.bilinear opΩ hball
      (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0)) ContinuousLinearMap.norm_id_le h1' h2
  have hγ_jet : ForcingJet J b Ω (closedBall c R) sym.2.2
      (2 * (2 : ℝ) ^ J * (C_conn / (b : ℝ)) * Bβ * C_proj * ‖q.val‖) := by
    have hγ_nn : 0 ≤ (2 : ℝ) ^ J * (C_conn / (b : ℝ) * Bβ) * (C_proj * ‖q.val‖) :=
      mul_nonneg (mul_nonneg (pow_nonneg zero_le_two J) (mul_nonneg (div_nonneg hCconn0 b.property.le) hBβ0))
        (mul_nonneg hCp0 (norm_nonneg _))
    have h0 := (ForcingJet.linear opΩ hball Complex.ofRealCLM (hγ_term 0)).increase
      (mul_le_of_le_one_left hγ_nn (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t; simp))
    have h1 := (ForcingJet.linear opΩ hball ((Complex.I * (s : ℂ)) • Complex.ofRealCLM) (hγ_term 1)).increase
      (mul_le_of_le_one_left hγ_nn (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t
        change ‖Complex.I * (s : ℂ) * (t : ℂ)‖ ≤ 1 * ‖t‖
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hs))
    have hsum := ForcingJet.add opΩ hball h0 h1
    refine ForcingJet.congr opΩ hball (hsum.increase (le_of_eq (by ring))) ?_
    intro x _
    simp only [sym, MaterialHaarRoom.slotOrdinaryOffsetSymbols, hproj_eq, hstress, sharp,
      Pi.add_apply, Function.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, field, pt, β]
  -- Assemble smoothness and all 3 `OrdinaryOffsetCoefficientPriceOn` inequalities
  have hK1 : 2 * max 1 freq * Bβ * C_mix * C_dproj ≤ K_sym :=
    le_add_of_nonneg_right (by positivity)
  have hK2 : 2 * (2 : ℝ) ^ J * C_conn * Bβ * C_proj ≤ K_sym :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨?_, ?_, hγ_jet.smooth, ?_, ?_, ?_⟩
  · obtain ⟨_, hLeq⟩ := hread_info ξ (max 1 freq) (by positivity) (hξ.trans (le_max_right _ _))
    rw [show sym.1 = _ from funext hLeq]
    exact ContinuousLinearMap.contDiff _ |>.comp_contDiffOn hproj_sm
  · intro i
    have hpi : ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v; rw [one_mul]; exact PiLp.norm_apply_le v i
    obtain ⟨_, hLeq⟩ := hread_info (EuclideanSpace.proj i) (max 1 freq) (by positivity)
      (hpi.trans (le_max_left _ _))
    rw [show sym.2.1 i = _ from funext hLeq]
    exact ContinuousLinearMap.contDiff _ |>.comp_contDiffOn hproj_sm
  · intro k hk x hx
    have hbound := hL_deriv ξ (max 1 freq) (by positivity) (hξ.trans (le_max_right _ _))
      (k + 1) (Nat.succ_le_succ hk) x hx
    rw [pow_succ, mul_assoc, mul_comm (b : ℝ), ← mul_assoc] at hbound
    rw [le_div_iff₀ b.property]
    exact hbound.trans (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
  · intro i k hk x hx
    have hpi : ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v; rw [one_mul]; exact PiLp.norm_apply_le v i
    have hbound := hL_deriv (EuclideanSpace.proj i) (max 1 freq) (by positivity)
      (hpi.trans (le_max_left _ _)) k (hk.trans (Nat.le_succ _)) x hx
    exact hbound.trans (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
  · intro k hk x hx
    have hbound := hγ_jet.budget.2.2 k hk x hx
    refine hbound.trans ?_
    have heq : 2 * (2 : ℝ) ^ J * (C_conn / (b : ℝ)) * Bβ * C_proj * ‖q.val‖ =
        (2 * (2 : ℝ) ^ J * C_conn * Bβ * C_proj * ‖q.val‖) / (b : ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)) b.property.le

end Section2GeneralKStrainAndLocalPrices

end CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
end
