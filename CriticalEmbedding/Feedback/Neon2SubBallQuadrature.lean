import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import CriticalEmbedding.Endpoint.SpatialMaterialRows
import CriticalEmbedding.Endpoint.FixedMomentSampling
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-!
# Resonance-Free Sub-Ball Strata & Unit-Room Rescaled Joint Quadrature

Pure `Coefficients/`-free mathematical infrastructure for the `S`-order transport primary
upgrade on both Band 0 and Band 1:

1. **Section 1 (Resonance-Free Sub-Ball Existence & Uniform Spectral Floor)**:
   - `exists_spectralSeparated_in_closedBall`: selects a resonance-free center
     `θ_* ∈ closedBall 0 r_half` from a spectral-failure measure bound.
   - `spectralSeparated_linear_combination_floor` and `resonanceFree_subBall_uniform_floor`:
     propagates the center separation across `(ball z₀ t) ×ˢ (closedBall θ_* ρ_sub)`,
     giving an explicit quantitative lower bound
     `M_minus * (ε / (2 * (B + 1)^2)) ≤ |(u + 1) * plus + (v + 1) * minus|`
     for all `u, v ≤ B` (and in particular non-vanishing for `exists_global_room_transport_menu`).
   - `subBall_exponent_reserve`: exact Stage-A choice
     `γ = par.β / (4 * (D_max + 1))`, `ρ_sub = c_sub * h ^ γ`, `P = ⌈(9/4)/γ⌉₊ + 1`
     guaranteeing `ρ_sub ^ (P + 1) ≤ h ^ (9/4)`, `(9/8) < (P + 1) * par.β`, and
     `c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ D` (zero change to `L_cnt`!).

2. **Section 2 (Product Affine Sub-Ball Pushforward of Open Strata)**:
   - Pushes any open stratum `U ⊆ subBallProdBody V` (intersected with the full-measure
     angular interior `subBallProdInterior V`) through `t j ↦ (θ_* j + ρ • (t j).1, (t j).2)`
     into an **open** subset of `subBallProdBody V` contained inside the resonance-free
     sub-ball `closedBall (θ_* j) ρ ×ˢ Icc (-1/2) (1/2)`, with exact Haar measure scaling
     `ENNReal.ofReal (ρ ^ ∑ j, finrank ℝ (V j)) * ν U`.

3. **Section 3 (Unit-Room Rescaled Joint Angular-Spatial Quadrature)**:
   - Wraps `PhysicalAngularSpatialQuadrature.exists_joint_angular_spatial_price` via
     nearest-lattice shift `m₀ i = ⌊c i / r⌋` and room rescaling `u = (z - c₀) / w`,
     delivering early constants `A, E ≥ 0` independent of `(c, w, d, r, ρ, F, M, R, x)`.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped BigOperators ContDiff Topology Classical RealInnerProductSpace ENNReal NNReal

namespace CriticalEmbedding.Feedback.Neon2SubBallQuadrature

open CriticalEmbedding CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Resonance-Free Sub-Ball Existence & Uniform Spectral Floor -/

section ResonanceFreeSubBall

/-- If the spectral failure set on a normed space has add-Haar measure strictly smaller than
the measure of `closedBall 0 r_half`, there exists `θ_* ∈ closedBall 0 r_half` satisfying
`SpectralSeparated (Φ θ_*) ε`. -/
theorem exists_spectralSeparated_in_closedBall {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (Φ : V → ℝ) {r_half B_price ε : ℝ} (hB : 0 ≤ B_price) (hε : 0 ≤ ε)
    (hFail : μ (spectralFailure Φ ε ∩ closedBall (0 : V) r_half) ≤ ENNReal.ofReal (B_price * ε))
    (hLt : B_price * ε < μ.real (closedBall (0 : V) r_half)) :
    ∃ θ₀ ∈ closedBall (0 : V) r_half, SpectralSeparated (Φ θ₀) ε := by
  by_contra hAll
  push Not at hAll
  have hSub : closedBall (0 : V) r_half ⊆ spectralFailure Φ ε ∩ closedBall (0 : V) r_half := by
    intro θ hθ
    refine ⟨?_, hθ⟩
    by_contra hNotFail
    exact hAll θ hθ (spectralSeparated_of_not_failure hNotFail)
  have hLe : μ (closedBall (0 : V) r_half) ≤ ENNReal.ofReal (B_price * ε) :=
    (measure_mono hSub).trans hFail
  have hFin : μ (closedBall (0 : V) r_half) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall (0 : V) r_half).measure_lt_top.ne
  have hReal : μ.real (closedBall (0 : V) r_half) ≤ B_price * ε := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (mul_nonneg hB hε)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  linarith

/-- Quantitative Diophantine lower bound for every positive integer linear combination
`((u : ℝ) + 1) * plus + ((v : ℝ) + 1) * minus` when `minus < 0` and `plus / |minus|`
is `ε`-spectrally separated. -/
theorem spectralSeparated_linear_combination_floor
    {plus minus ε : ℝ} (hminus : minus < 0)
    (hsep : SpectralSeparated (plus / |minus|) ε) (u v : ℕ) :
    |minus| * ε / ((u : ℝ) + 1) ^ 2 ≤ |((u : ℝ) + 1) * plus + ((v : ℝ) + 1) * minus| := by
  have habs : |minus| = -minus := abs_of_neg hminus
  have hpos : 0 < |minus| := abs_pos.mpr hminus.ne
  have hEq : ((u : ℝ) + 1) * plus + ((v : ℝ) + 1) * minus =
      |minus| * (((u : ℝ) + 1) * (plus / |minus|) - ((v : ℝ) + 1)) := by
    rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hpos.ne', habs]
    ring
  rw [hEq, abs_mul, abs_of_pos hpos]
  have hq : 0 < u + 1 := Nat.succ_pos u
  have hCore := hsep (u + 1) hq ((v + 1 : ℕ) : ℤ)
  have hCastU : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
  have hCastV : ((((v + 1 : ℕ) : ℤ) : ℝ)) = (v : ℝ) + 1 := by push_cast; ring
  rw [hCastU, hCastV] at hCore
  calc
    |minus| * ε / ((u : ℝ) + 1) ^ 2 = |minus| * (ε / ((u : ℝ) + 1) ^ 2) := by ring
    _ ≤ |minus| * |((u : ℝ) + 1) * (plus / |minus|) - ((v : ℝ) + 1)| :=
      mul_le_mul_of_nonneg_left hCore hpos.le

/-- Propagation of center spectral separation across a product room×sub-ball
`(ball z₀ t) ×ˢ (closedBall θ₀ ρ_sub)`: yields an explicit uniform positive floor on
`|((u : ℝ) + 1) * plus p + ((v : ℝ) + 1) * minus p|` for all `u, v ≤ B`. -/
theorem resonanceFree_subBall_uniform_floor
    {X Θ : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Θ]
    (z₀ : X) (t : ℝ) (θ₀ : Θ) (ρ_sub : ℝ)
    (ratio plus minus : X × Θ → ℝ)
    {M_minus ε L_z L_θ : ℝ} (B : ℕ)
    (hMpos : 0 < M_minus) (hε : 0 < ε)
    (hSep : SpectralSeparated (ratio (z₀, θ₀)) ε)
    (hModel : ∀ p ∈ ball z₀ t ×ˢ closedBall θ₀ ρ_sub,
      minus p < 0 ∧ M_minus ≤ |minus p| ∧ ratio p = plus p / |minus p|)
    (hLip : ∀ z ∈ ball z₀ t, ∀ θ ∈ closedBall θ₀ ρ_sub,
      |ratio (z, θ) - ratio (z₀, θ₀)| ≤ L_z * t + L_θ * ρ_sub)
    (hSmall : L_z * t + L_θ * ρ_sub ≤ ε / (2 * ((B : ℝ) + 1) ^ 3)) :
    ∀ p ∈ ball z₀ t ×ˢ closedBall θ₀ ρ_sub, ∀ u ≤ B, ∀ v ≤ B,
      M_minus * (ε / (2 * ((B : ℝ) + 1) ^ 2)) ≤
        |((u : ℝ) + 1) * plus p + ((v : ℝ) + 1) * minus p| ∧
      ((u : ℝ) + 1) * plus p + ((v : ℝ) + 1) * minus p ≠ 0 := by
  intro p hp u hu v _hv
  rcases p with ⟨z, θ⟩
  have hM := hModel (z, θ) hp
  have hminus : minus (z, θ) < 0 := hM.1
  have hMle : M_minus ≤ |minus (z, θ)| := hM.2.1
  have hRat : ratio (z, θ) = plus (z, θ) / |minus (z, θ)| := hM.2.2
  have hposM : 0 < |minus (z, θ)| := lt_of_lt_of_le hMpos hMle
  have hBpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have huPos : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  have huLe : (u : ℝ) + 1 ≤ (B : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hu 1
  have hCenter := hSep (u + 1) (Nat.succ_pos u) ((v + 1 : ℕ) : ℤ)
  have hCastU : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
  have hCastV : ((((v + 1 : ℕ) : ℤ) : ℝ)) = (v : ℝ) + 1 := by push_cast; ring
  rw [hCastU, hCastV] at hCenter
  have hDrift : ((u : ℝ) + 1) * |ratio (z, θ) - ratio (z₀, θ₀)| ≤ ε / (2 * ((B : ℝ) + 1) ^ 2) := by
    have hL := (hLip z hp.1 θ hp.2).trans hSmall
    calc
      ((u : ℝ) + 1) * |ratio (z, θ) - ratio (z₀, θ₀)|
          ≤ ((B : ℝ) + 1) * (ε / (2 * ((B : ℝ) + 1) ^ 3)) :=
            mul_le_mul huLe hL (abs_nonneg _) hBpos.le
      _ = ε / (2 * ((B : ℝ) + 1) ^ 2) := by
            field_simp [hBpos.ne']
  have hCenterB : ε / ((B : ℝ) + 1) ^ 2 ≤ |((u : ℝ) + 1) * ratio (z₀, θ₀) - ((v : ℝ) + 1)| :=
    (div_le_div_of_nonneg_left hε.le (pow_pos huPos 2) (pow_le_pow_left₀ huPos.le huLe 2)).trans hCenter
  have hTri :
      |((u : ℝ) + 1) * ratio (z₀, θ₀) - ((v : ℝ) + 1)| -
          ((u : ℝ) + 1) * |ratio (z, θ) - ratio (z₀, θ₀)| ≤
        |((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)| := by
    have hSplit :
        ((u : ℝ) + 1) * ratio (z₀, θ₀) - ((v : ℝ) + 1) =
          (((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)) -
            ((u : ℝ) + 1) * (ratio (z, θ) - ratio (z₀, θ₀)) := by ring
    have h1 := abs_sub_le
      (((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1))
      (((u : ℝ) + 1) * (ratio (z, θ) - ratio (z₀, θ₀))) 0
    have h2 : |((u : ℝ) + 1) * ratio (z₀, θ₀) - ((v : ℝ) + 1)| ≤
        |((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)| +
          ((u : ℝ) + 1) * |ratio (z, θ) - ratio (z₀, θ₀)| := by
      calc
        |((u : ℝ) + 1) * ratio (z₀, θ₀) - ((v : ℝ) + 1)|
            = |(((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)) -
                ((u : ℝ) + 1) * (ratio (z, θ) - ratio (z₀, θ₀))| := by rw [hSplit]
        _ ≤ |((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)| +
              |((u : ℝ) + 1) * (ratio (z, θ) - ratio (z₀, θ₀))| := abs_sub _ _
        _ = |((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)| +
              ((u : ℝ) + 1) * |ratio (z, θ) - ratio (z₀, θ₀)| := by
                rw [abs_mul, abs_of_pos huPos]
    linarith
  have hDiffGe : ε / (2 * ((B : ℝ) + 1) ^ 2) ≤ |((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)| := by
    have hHalf : ε / ((B : ℝ) + 1) ^ 2 - ε / (2 * ((B : ℝ) + 1) ^ 2) =
        ε / (2 * ((B : ℝ) + 1) ^ 2) := by
      field_simp [hBpos.ne']; ring
    linarith
  have hEq : ((u : ℝ) + 1) * plus (z, θ) + ((v : ℝ) + 1) * minus (z, θ) =
      |minus (z, θ)| * (((u : ℝ) + 1) * ratio (z, θ) - ((v : ℝ) + 1)) := by
    rw [hRat, mul_sub, mul_left_comm, mul_div_cancel₀ _ hposM.ne', abs_of_neg hminus]
    ring
  have hFloor : M_minus * (ε / (2 * ((B : ℝ) + 1) ^ 2)) ≤
      |((u : ℝ) + 1) * plus (z, θ) + ((v : ℝ) + 1) * minus (z, θ)| := by
    rw [hEq, abs_mul, abs_of_pos hposM]
    exact mul_le_mul hMle hDiffGe (by positivity) hposM.le
  refine ⟨hFloor, ?_⟩
  have hStrict : 0 < M_minus * (ε / (2 * ((B : ℝ) + 1) ^ 2)) := by positivity
  exact abs_pos.mp (hStrict.trans_le hFloor)

/-- Stage-A sub-ball exponent and moment-degree budget:
with `γ = par.β / (4 * (D_max + 1))`, `ρ_sub = c_sub * h ^ γ`, and `P = ⌈(9/4)/γ⌉₊ + 1`:
1. `0 < γ < par.β`,
2. `0 < ρ_sub ≤ 1 / 2` (for `0 < c_sub ≤ 1/2`, `0 < h ≤ 1`),
3. `ρ_sub ^ (P + 1) ≤ h ^ (9 / 4 : ℝ)`,
4. `(9 / 8 : ℝ) < ((P : ℝ) + 1) * par.β`,
5. For every dimension `D ≤ D_max`, `c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ D`
   (absorbing the sub-ball measure scaling into `h ^ (par.β / 4)` with zero change to `L_cnt`!). -/
theorem subBall_exponent_reserve {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (D_max : ℕ) {c_sub h : ℝ} (hcpos : 0 < c_sub) (hchalf : c_sub ≤ 1 / 2)
    (hh : 0 < h) (hh1 : h ≤ 1) :
    let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
    let ρ_sub : ℝ := c_sub * h ^ γ
    let P : ℕ := Nat.ceil ((9 / 4 : ℝ) / γ) + 1
    (0 < γ ∧ γ < par.β) ∧
    (0 < ρ_sub ∧ ρ_sub ≤ 1 / 2) ∧
    ρ_sub ^ (P + 1) ≤ h ^ (9 / 4 : ℝ) ∧
    (9 / 8 : ℝ) < ((P : ℝ) + 1) * par.β ∧
    ∀ d_dim ≤ D_max, c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim := by
  intro γ ρ_sub P
  have hβ : 0 < par.β := par.beta_pos
  have hDpos : (0 : ℝ) < 4 * ((D_max : ℝ) + 1) := by positivity
  have hγpos : 0 < γ := div_pos hβ hDpos
  have hγlt : γ < par.β := by
    have hGe4 : (1 : ℝ) < 4 * ((D_max : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (D_max : ℝ) := Nat.cast_nonneg D_max
      linarith
    exact div_lt_self hβ hGe4
  have hPowPos : 0 < h ^ γ := Real.rpow_pos_of_pos hh γ
  have hPowLe1 : h ^ γ ≤ 1 := Real.rpow_le_one hh.le hh1 hγpos.le
  have hρpos : 0 < ρ_sub := mul_pos hcpos hPowPos
  have hρle : ρ_sub ≤ 1 / 2 := by
    calc
      ρ_sub = c_sub * h ^ γ := rfl
      _ ≤ c_sub * 1 := mul_le_mul_of_nonneg_left hPowLe1 hcpos.le
      _ = c_sub := mul_one _
      _ ≤ 1 / 2 := hchalf
  have hPge : (9 / 4 : ℝ) / γ ≤ (P : ℝ) + 1 := by
    have h1 : (9 / 4 : ℝ) / γ ≤ (Nat.ceil ((9 / 4 : ℝ) / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((9 / 4 : ℝ) / γ) : ℝ) ≤ (P : ℝ) + 1 := by
      dsimp only [P]; push_cast; linarith
    exact h1.trans h2
  have hPmulγ : (9 / 4 : ℝ) ≤ ((P : ℝ) + 1) * γ := by
    have := mul_le_mul_of_nonneg_right hPge hγpos.le
    rwa [div_mul_cancel₀ _ hγpos.ne'] at this
  have hρPow : ρ_sub ^ (P + 1) ≤ h ^ (9 / 4 : ℝ) := by
    have hc1 : c_sub ≤ 1 := hchalf.trans (by norm_num)
    have hcPow : c_sub ^ (P + 1) ≤ 1 := pow_le_one₀ hcpos.le hc1
    have hNatPow : (h ^ γ) ^ (P + 1) = h ^ (((P : ℝ) + 1) * γ) := by
      rw [← Real.rpow_natCast (h ^ γ), ← Real.rpow_mul hh.le]
      congr 1; push_cast; ring
    calc
      ρ_sub ^ (P + 1) = c_sub ^ (P + 1) * (h ^ γ) ^ (P + 1) := mul_pow _ _ _
      _ ≤ 1 * (h ^ γ) ^ (P + 1) := mul_le_mul_of_nonneg_right hcPow (pow_nonneg hPowPos.le _)
      _ = h ^ (((P : ℝ) + 1) * γ) := by rw [one_mul, hNatPow]
      _ ≤ h ^ (9 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hPmulγ
  have hPβ : (9 / 8 : ℝ) < ((P : ℝ) + 1) * par.β := by
    have hPpos : (0 : ℝ) < (P : ℝ) + 1 := by positivity
    have hlt : ((P : ℝ) + 1) * γ < ((P : ℝ) + 1) * par.β := mul_lt_mul_of_pos_left hγlt hPpos
    linarith
  refine ⟨⟨hγpos, hγlt⟩, ⟨hρpos, hρle⟩, hρPow, hPβ, ?_⟩
  intro d_dim hD
  have hc1 : c_sub ≤ 1 := hchalf.trans (by norm_num)
  have hcMono : c_sub ^ D_max ≤ c_sub ^ d_dim := pow_le_pow_of_le_one hcpos.le hc1 hD
  have hExpLe : (d_dim : ℝ) * γ ≤ par.β / 4 := by
    have hDle : (d_dim : ℝ) ≤ (D_max : ℝ) + 1 := by
      have : (d_dim : ℝ) ≤ (D_max : ℝ) := Nat.cast_le.mpr hD
      linarith
    have hDivPos : (0 : ℝ) < (D_max : ℝ) + 1 := by positivity
    calc
      (d_dim : ℝ) * γ = ((d_dim : ℝ) / ((D_max : ℝ) + 1)) * (par.β / 4) := by
        dsimp only [γ]; field_simp [hDivPos.ne']
      _ ≤ 1 * (par.β / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_one hDivPos).mpr hDle
      _ = par.β / 4 := one_mul _
  have hPowGe : h ^ (par.β / 4) ≤ (h ^ γ) ^ d_dim := by
    rw [← Real.rpow_natCast (h ^ γ), ← Real.rpow_mul hh.le]
    have hEq : γ * (d_dim : ℝ) = (d_dim : ℝ) * γ := mul_comm _ _
    rw [hEq]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpLe
  calc
    c_sub ^ D_max * h ^ (par.β / 4)
        ≤ c_sub ^ d_dim * (h ^ γ) ^ d_dim :=
          mul_le_mul hcMono hPowGe (Real.rpow_nonneg hh.le _) (pow_nonneg hcpos.le _)
    _ = ρ_sub ^ d_dim := (mul_pow _ _ _).symm

end ResonanceFreeSubBall

/-! ## Section 2: Product Affine Sub-Ball Pushforward of Open Strata -/

section ProductSubBallPushforward

/-- Fixed radial interval `[-1/2, 1/2]`. -/
def subBallRadInterval : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)

/-- Compact product angular-radial body `∏ j, (closedBall 0 1 ×ˢ [-1/2, 1/2])`. -/
def subBallProdBody {m : ℕ} (V : Fin m → Type*) [∀ j, NormedAddCommGroup (V j)] :
    Set (∀ j : Fin m, V j × ℝ) :=
  Set.univ.pi fun j => closedBall (0 : V j) 1 ×ˢ subBallRadInterval

/-- Full-measure angular-interior subset `∏ j, (ball 0 1 ×ˢ [-1/2, 1/2])`. -/
def subBallProdInterior {m : ℕ} (V : Fin m → Type*) [∀ j, NormedAddCommGroup (V j)] :
    Set (∀ j : Fin m, V j × ℝ) :=
  Set.univ.pi fun j => ball (0 : V j) 1 ×ˢ subBallRadInterval

/-- Product affine contraction `t j ↦ (θ₀ j + ρ • (t j).1, (t j).2)` fixing the radial slot. -/
def subBallProdAffine {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (θ₀ : ∀ j, V j) (ρ : ℝ) (t : ∀ j, V j × ℝ) : ∀ j, V j × ℝ :=
  fun j => (θ₀ j + ρ • (t j).1, (t j).2)

/-- Ambient homeomorphism induced by `subBallProdAffine` when `ρ ≠ 0`. -/
def subBallProdHomeomorph {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (∀ j, V j × ℝ) ≃ₜ (∀ j, V j × ℝ) where
  toFun := subBallProdAffine θ₀ ρ
  invFun t j := (ρ⁻¹ • ((t j).1 - θ₀ j), (t j).2)
  left_inv t := by
    funext j; apply Prod.ext
    · dsimp only [subBallProdAffine]
      rw [add_sub_cancel_left, inv_smul_smul₀ hρ]
    · rfl
  right_inv t := by
    funext j; apply Prod.ext
    · dsimp only [subBallProdAffine]
      rw [smul_inv_smul₀ hρ, add_sub_cancel]
    · rfl
  continuous_toFun := continuous_pi fun j =>
    (continuous_const.add (continuous_const.smul (continuous_fst.comp (continuous_apply j)))).prodMk
      (continuous_snd.comp (continuous_apply j))
  continuous_invFun := continuous_pi fun j =>
    (continuous_const.smul ((continuous_fst.comp (continuous_apply j)).sub continuous_const)).prodMk
      (continuous_snd.comp (continuous_apply j))

/-- `subBallProdAffine θ₀ ρ` maps `subBallProdBody V` into the sub-ball product inside `subBallProdBody V`. -/
theorem subBallProdAffine_mapsTo_body {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hθ : ∀ j, ‖θ₀ j‖ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2) :
    MapsTo (subBallProdAffine θ₀ ρ) (subBallProdBody V) (subBallProdBody V) ∧
    ∀ t ∈ subBallProdBody V, ∀ j,
      ((subBallProdAffine θ₀ ρ t) j).1 ∈ closedBall (θ₀ j) ρ := by
  refine ⟨fun t ht j _ => ?_, fun t ht j => ?_⟩
  · have ht1 : ‖(t j).1‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using (ht j (mem_univ j)).1
    refine ⟨?_, (ht j (mem_univ j)).2⟩
    rw [mem_closedBall, dist_zero_right]
    dsimp only [subBallProdAffine]
    calc
      ‖θ₀ j + ρ • (t j).1‖ ≤ ‖θ₀ j‖ + ‖ρ • (t j).1‖ := norm_add_le _ _
      _ = ‖θ₀ j‖ + ρ * ‖(t j).1‖ := by rw [norm_smul, Real.norm_of_nonneg hρpos.le]
      _ ≤ 1 / 2 + (1 / 2) * 1 := add_le_add (hθ j) (mul_le_mul hρle ht1 (norm_nonneg _) (by positivity))
      _ = 1 := by norm_num
  · have ht1 : ‖(t j).1‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using (ht j (mem_univ j)).1
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [subBallProdAffine]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρpos.le]
    exact mul_le_of_le_one_right hρpos.le ht1

/-- Subtype restriction of `subBallProdAffine` onto `subBallProdBody V`. -/
def subBallProdSubtype {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hθ : ∀ j, ‖θ₀ j‖ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2)
    (t : subBallProdBody V) : subBallProdBody V :=
  ⟨subBallProdAffine θ₀ ρ t.val, (subBallProdAffine_mapsTo_body θ₀ hθ hρpos hρle).1 t.property⟩

/-- Pushing an open stratum `U ⊆ subBallProdBody V` (intersected with the angular interior
`subBallProdInterior V`) through `subBallProdSubtype` yields an **open** subset of
`subBallProdBody V` contained inside `closedBall (θ₀ j) ρ` on every sheet. -/
theorem subBallProdSubtype_isOpen_image_interior {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hθ : ∀ j, ‖θ₀ j‖ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2)
    (U : Set (subBallProdBody V)) (hU : IsOpen U) :
    let φ := subBallProdSubtype θ₀ hθ hρpos hρle
    let U_int : Set (subBallProdBody V) := U ∩ {t | t.val ∈ subBallProdInterior V}
    IsOpen (φ '' U_int) ∧
    (∀ y ∈ φ '' U_int, ∀ j, (y.val j).1 ∈ closedBall (θ₀ j) ρ) ∧
    (∀ y ∈ φ '' U_int, ∃ t ∈ U, φ t = y) := by
  intro φ U_int
  obtain ⟨W, hWopen, hWsub⟩ := isOpen_induced_iff.mp hU
  let H := subBallProdHomeomorph θ₀ hρpos.ne'
  let W_ball : Set (∀ j, V j × ℝ) :=
    W ∩ Set.univ.pi (fun j => ball (0 : V j) 1 ×ˢ (univ : Set ℝ))
  have hWballOpen : IsOpen W_ball :=
    hWopen.inter (isOpen_set_pi Set.finite_univ fun j _ => (isOpen_ball.prod isOpen_univ))
  have hImgOpen : IsOpen (H '' W_ball) := H.isOpenMap W_ball hWballOpen
  have hPreEq : ((↑) : subBallProdBody V → ∀ j, V j × ℝ) ⁻¹' (H '' W_ball) = φ '' U_int := by
    ext y
    constructor
    · rintro ⟨x, hxWball, hHx⟩
      have hxW : x ∈ W := hxWball.1
      have hxBall : ∀ j, (x j).1 ∈ ball (0 : V j) 1 := fun j => (hxWball.2 j (mem_univ j)).1
      have hxRad : ∀ j, (x j).2 ∈ subBallRadInterval := by
        intro j
        have hy := (y.property j (mem_univ j)).2
        have hEqj : (H x j).2 = (y.val j).2 := by rw [hHx]
        simpa only [H, subBallProdHomeomorph, subBallProdAffine] using hEqj.symm ▸ hy
      have hxBody : x ∈ subBallProdBody V := fun j _ => ⟨ball_subset_closedBall (hxBall j), hxRad j⟩
      have hxInt : x ∈ subBallProdInterior V := fun j _ => ⟨hxBall j, hxRad j⟩
      have hxU : (⟨x, hxBody⟩ : subBallProdBody V) ∈ U := by
        rw [← hWsub]; exact hxW
      refine ⟨⟨x, hxBody⟩, ⟨hxU, hxInt⟩, ?_⟩
      exact Subtype.ext hHx
    · rintro ⟨t, ⟨htU, htInt⟩, rfl⟩
      have htW : t.val ∈ W := by rw [← hWsub] at htU; exact htU
      refine ⟨t.val, ⟨htW, fun j _ => ⟨(htInt j (mem_univ j)).1, mem_univ _⟩⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hPreEq]
    exact hImgOpen.preimage continuous_subtype_val
  · rintro y ⟨t, _, rfl⟩ j
    exact (subBallProdAffine_mapsTo_body θ₀ hθ hρpos hρle).2 t.val t.property j
  · rintro y ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, rfl⟩

/-- Under any add-Haar measure on a finite-dimensional real normed space, the unit sphere
`closedBall 0 1 \ ball 0 1` has measure zero. -/
theorem addHaar_closedBall_diff_ball_eq_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    μ (closedBall (0 : V) 1 \ ball (0 : V) 1) = 0 := by
  have hFin : μ (closedBall (0 : V) 1) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall (0 : V) 1).measure_lt_top.ne
  have hEq : μ (ball (0 : V) 1) = μ (closedBall (0 : V) 1) := by
    apply le_antisymm (measure_mono ball_subset_closedBall)
    have hSeq (k : ℕ) :
        ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ Module.finrank ℝ V) * μ (closedBall (0 : V) 1) ≤
          μ (ball (0 : V) 1) := by
      set c : ℝ := 1 - 1 / ((k : ℝ) + 2)
      have hcpos : 0 < c := by
        dsimp only [c]
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hclt : c < 1 := by
        dsimp only [c]
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hSub : (c⁻¹ • ·) ⁻¹' closedBall (0 : V) 1 ⊆ ball (0 : V) 1 := by
        intro x hx
        rw [mem_preimage, mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le)] at hx
        rw [mem_ball, dist_zero_right]
        have hx' : ‖x‖ ≤ c := by
          have := mul_le_mul_of_nonneg_left hx hcpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul, mul_one] at this
        exact hx'.trans_lt hclt
      have hMap : μ ((c⁻¹ • ·) ⁻¹' closedBall (0 : V) 1) =
          ENNReal.ofReal (c ^ Module.finrank ℝ V) * μ (closedBall (0 : V) 1) := by
        have hMeas : Measurable (fun x : V => c⁻¹ • x) := measurable_const_smul c⁻¹
        have hM := Measure.map_apply (μ := μ) hMeas (s := closedBall (0 : V) 1) measurableSet_closedBall
        rw [Measure.map_addHaar_smul μ (inv_ne_zero hcpos.ne')] at hM
        have hNorm : |((c⁻¹) ^ Module.finrank ℝ V)⁻¹| = c ^ Module.finrank ℝ V := by
          rw [inv_pow, inv_inv, abs_of_pos (pow_pos hcpos _)]
        rw [hNorm] at hM
        simpa only [Measure.smul_apply, smul_eq_mul] using hM.symm
      exact hMap ▸ measure_mono hSub
    have hTend : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ Module.finrank ℝ V) * μ (closedBall (0 : V) 1))
        atTop (𝓝 (1 * μ (closedBall (0 : V) 1))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hFin)
      have hBase : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hInf : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hInf
      have hPow : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) ^ Module.finrank ℝ V) atTop (𝓝 1) := by
        simpa only [sub_zero, one_pow] using hBase.pow (Module.finrank ℝ V)
      have hComp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hPow
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hComp
    rw [one_mul] at hTend
    exact le_of_tendsto hTend (Eventually.of_forall hSeq)
  rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    ((measure_mono ball_subset_closedBall).trans_lt hFin.lt_top).ne, hEq, tsub_self]

/-- Exact add-Haar measure scaling of `subBallProdAffine` on `Measure.pi (fun j => (μ j).prod volume)`:
for any measurable set `A ⊆ ∀ j, V j × ℝ`,
`μ_prod (subBallProdAffine θ₀ ρ '' A) = ENNReal.ofReal (ρ ^ ∑ j, finrank ℝ (V j)) * μ_prod A`. -/
theorem subBallProdAffine_pi_measure_image {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
    [∀ j, FiniteDimensional ℝ (V j)]
    (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hρpos : 0 < ρ) :
    let μ_prod : Measure (∀ j, V j × ℝ) := Measure.pi fun j => (μ j).prod (volume : Measure ℝ)
    let H := subBallProdHomeomorph θ₀ hρpos.ne'
    Measure.map H.symm μ_prod =
      ENNReal.ofReal (ρ ^ ∑ j : Fin m, Module.finrank ℝ (V j)) • μ_prod := by
  intro μ_prod H
  -- Coordinatewise map on `V j × ℝ`
  let hj : ∀ j : Fin m, (V j × ℝ) ≃ₜ (V j × ℝ) := fun j =>
    { toFun := fun p => (ρ⁻¹ • (p.1 - θ₀ j), p.2)
      invFun := fun p => (θ₀ j + ρ • p.1, p.2)
      left_inv := fun p => by
        apply Prod.ext
        · dsimp only; rw [smul_inv_smul₀ hρpos.ne', add_sub_cancel]
        · rfl
      right_inv := fun p => by
        apply Prod.ext
        · dsimp only; rw [add_sub_cancel_left, inv_smul_smul₀ hρpos.ne']
        · rfl
      continuous_toFun := (continuous_const.smul (continuous_fst.sub continuous_const)).prodMk continuous_snd
      continuous_invFun := (continuous_const.add (continuous_const.smul continuous_fst)).prodMk continuous_snd }
  have hMapCoord (j : Fin m) :
      Measure.map (hj j) ((μ j).prod (volume : Measure ℝ)) =
        ENNReal.ofReal (ρ ^ Module.finrank ℝ (V j)) • ((μ j).prod (volume : Measure ℝ)) := by
    let φj : V j → V j := fun x => ρ⁻¹ • (x - θ₀ j)
    have hMapV : Measure.map φj (μ j) = ENNReal.ofReal (ρ ^ Module.finrank ℝ (V j)) • (μ j) := by
      have hComp : φj = (fun x : V j => ρ⁻¹ • x) ∘ (fun x : V j => x + (-θ₀ j)) := by
        funext x; simp [φj, sub_eq_add_neg]
      rw [hComp, ← Measure.map_map (measurable_const_smul ρ⁻¹) (measurable_add_const (-θ₀ j))]
      rw [map_add_right_eq_self (μ j) (-θ₀ j)]
      rw [Measure.map_addHaar_smul (μ j) (inv_ne_zero hρpos.ne')]
      have hNorm : |((ρ⁻¹) ^ Module.finrank ℝ (V j))⁻¹| = ρ ^ Module.finrank ℝ (V j) := by
        rw [inv_pow, inv_inv, abs_of_pos (pow_pos hρpos _)]
      rw [hNorm]
    have hφMeas : Measurable φj := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
    let cj : ℝ≥0∞ := ENNReal.ofReal (ρ ^ Module.finrank ℝ (V j))
    have hcj0 : cj ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρpos _)).ne'
    have hcjTop : cj ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    have hInvEq : (μ j).prod (volume : Measure ℝ) =
        cj⁻¹ • Measure.map (hj j) ((μ j).prod (volume : Measure ℝ)) := by
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hj j).continuous.measurable (hs.prod ht)]
      have hPreCoord : (hj j) ⁻¹' (s ×ˢ t) = (φj ⁻¹' s) ×ˢ t := by ext p; rfl
      rw [hPreCoord, Measure.prod_prod]
      have hV : μ j (φj ⁻¹' s) = cj * μ j s := by
        have h1 := congrArg (fun ν : Measure (V j) => ν s) hMapV
        rw [Measure.map_apply hφMeas hs, Measure.smul_apply, smul_eq_mul] at h1
        exact h1
      rw [hV, ← mul_assoc, ← mul_assoc cj⁻¹ cj, ENNReal.inv_mul_cancel hcj0 hcjTop, one_mul]
    have hMul := congrArg (cj • ·) hInvEq
    rw [smul_smul, ENNReal.mul_inv_cancel hcj0 hcjTop, one_smul] at hMul
    exact hMul.symm
  -- Apply `Measure.pi_eq` to identify the two measures on measurable rectangles!
  have hSymmEq : (H.symm : (∀ j, V j × ℝ) → (∀ j, V j × ℝ)) = fun t j => hj j (t j) := rfl
  let cAll : ℝ≥0∞ := ENNReal.ofReal (ρ ^ ∑ j : Fin m, Module.finrank ℝ (V j))
  have hcAll0 : cAll ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρpos _)).ne'
  have hcAllTop : cAll ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hInvPi : μ_prod = cAll⁻¹ • Measure.map H.symm μ_prod := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply H.symm.continuous.measurable (MeasurableSet.univ_pi hs)]
    have hPre : H.symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => (hj j) ⁻¹' s j) := by
      ext t; simp [hSymmEq]
    rw [hPre]
    dsimp only [μ_prod]
    rw [Measure.pi_pi]
    have hEach (j : Fin m) :
        ((μ j).prod (volume : Measure ℝ)) ((hj j) ⁻¹' s j) =
          ENNReal.ofReal (ρ ^ Module.finrank ℝ (V j)) * ((μ j).prod (volume : Measure ℝ)) (s j) := by
      have h1 := congrArg (fun ν : Measure (V j × ℝ) => ν (s j)) (hMapCoord j)
      rw [Measure.map_apply (hj j).continuous.measurable (hs j), Measure.smul_apply, smul_eq_mul] at h1
      exact h1
    simp_rw [hEach]
    rw [Finset.prod_mul_distrib]
    have hProdPow : (∏ j : Fin m, ENNReal.ofReal (ρ ^ Module.finrank ℝ (V j))) = cAll := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => pow_nonneg hρpos.le _)]
      congr 1
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hProdPow, ← mul_assoc, ENNReal.inv_mul_cancel hcAll0 hcAllTop, one_mul]
  have hFinal := congrArg (cAll • ·) hInvPi
  rw [smul_smul, ENNReal.mul_inv_cancel hcAll0 hcAllTop, one_smul] at hFinal
  exact hFinal.symm

/-- Exact measure scaling of `subBallProdSubtype` on `compactMaterialHaar (subBallProdBody V) μ_prod`:
intersecting an open stratum `U` with `subBallProdInterior V` preserves its full measure and
scales its pushed-forward image by `ENNReal.ofReal (ρ ^ ∑ j, finrank ℝ (V j))`. -/
theorem subBallProdSubtype_measure_image_interior {m : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
    [∀ j, FiniteDimensional ℝ (V j)]
    (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hθ : ∀ j, ‖θ₀ j‖ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2)
    (U : Set (subBallProdBody V)) (hU : MeasurableSet U) :
    let μ_prod : Measure (∀ j, V j × ℝ) := Measure.pi fun j => (μ j).prod (volume : Measure ℝ)
    let ν : Measure (subBallProdBody V) := compactMaterialHaar (subBallProdBody V) μ_prod
    let φ := subBallProdSubtype θ₀ hθ hρpos hρle
    let U_int : Set (subBallProdBody V) := U ∩ {t | t.val ∈ subBallProdInterior V}
    ν (φ '' U_int) = ENNReal.ofReal (ρ ^ ∑ j : Fin m, Module.finrank ℝ (V j)) * ν U := by
  intro μ_prod ν φ U_int
  have hCompBody : IsCompact (subBallProdBody V) :=
    isCompact_univ_pi fun j => (isCompact_closedBall (0 : V j) 1).prod isCompact_Icc
  have hMeasBody : MeasurableSet (subBallProdBody V) := hCompBody.measurableSet
  have hIntMeas : MeasurableSet (subBallProdInterior V) :=
    MeasurableSet.univ_pi fun j => measurableSet_ball.prod measurableSet_Icc
  have hDiffZero : μ_prod (subBallProdBody V \ subBallProdInterior V) = 0 := by
    have hSub : subBallProdBody V \ subBallProdInterior V ⊆
        ⋃ j : Fin m, Set.univ.pi (fun i =>
          if i = j then (closedBall (0 : V i) 1 \ ball (0 : V i) 1) ×ˢ subBallRadInterval
          else closedBall (0 : V i) 1 ×ˢ subBallRadInterval) := by
      intro x ⟨hxB, hxNotI⟩
      simp only [subBallProdInterior, mem_univ_pi, not_forall] at hxNotI
      obtain ⟨j, hjNot⟩ := hxNotI
      refine mem_iUnion.mpr ⟨j, fun i _ => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hBi := hxB i (mem_univ i)
        refine ⟨⟨hBi.1, fun hIn => hjNot ⟨hIn, hBi.2⟩⟩, hBi.2⟩
      · simp only [hij, ↓reduceIte]
        exact hxB i (mem_univ i)
    refine measure_mono_null hSub (measure_iUnion_null fun j => ?_)
    dsimp only [μ_prod]
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [↓reduceIte, Measure.prod_prod]
    rw [addHaar_closedBall_diff_ball_eq_zero (μ j), zero_mul]
  -- Pull `ν` to `μ_prod` via `Subtype.val`
  have (j : Fin m) : ((μ j).prod (volume : Measure ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (μ j) volume
  have : μ_prod.IsAddHaarMeasure :=
    inferInstanceAs (Measure.pi fun j => (μ j).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hNuVal (S : Set (subBallProdBody V)) (hS : MeasurableSet S) :
      ν S = μ_prod (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' S) := by
    have hEmb : MeasurableEmbedding ((↑) : subBallProdBody V → ∀ j, V j × ℝ) :=
      MeasurableEmbedding.subtype_coe hMeasBody
    have hPush := (compactMaterialHaar_spec (subBallProdBody V) μ_prod hCompBody).2
    have hEq := congrArg (fun m : Measure (∀ j, V j × ℝ) => m (((↑) : subBallProdBody V → _) '' S)) hPush
    rw [hEmb.map_apply, Set.preimage_image_eq S Subtype.val_injective] at hEq
    rw [Measure.restrict_apply (hEmb.measurableSet_image.mpr hS)] at hEq
    have hInter : (((↑) : subBallProdBody V → _) '' S) ∩ subBallProdBody V =
        ((↑) : subBallProdBody V → _) '' S :=
      inter_eq_left.mpr (by rintro _ ⟨t, _, rfl⟩; exact t.property)
    rw [hInter] at hEq
    exact hEq
  have hEmb : MeasurableEmbedding ((↑) : subBallProdBody V → ∀ j, V j × ℝ) :=
    MeasurableEmbedding.subtype_coe hMeasBody
  have hUintMeas : MeasurableSet U_int := hU.inter (hIntMeas.preimage continuous_subtype_val.measurable)
  let H := subBallProdHomeomorph θ₀ hρpos.ne'
  have hImgCoe : ((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' (φ '' U_int) =
      H '' (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t.val, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨φ t, ⟨t, ht, rfl⟩, rfl⟩
  have hPhiImgMeas : MeasurableSet (φ '' U_int) := by
    have hHImg : MeasurableSet (H '' (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int)) :=
      H.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
        (hEmb.measurableSet_image.mpr hUintMeas)
    have hPre : ((↑) : subBallProdBody V → ∀ j, V j × ℝ) ⁻¹'
        (H '' (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int)) = φ '' U_int := by
      rw [← hImgCoe, Set.preimage_image_eq _ Subtype.val_injective]
    rw [← hPre]
    exact hHImg.preimage continuous_subtype_val.measurable
  rw [hNuVal (φ '' U_int) hPhiImgMeas, hNuVal U hU, hImgCoe]
  have hPreH : H '' (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) =
      H.symm ⁻¹' (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨H.symm x, hx, H.apply_symm_apply x⟩
  rw [hPreH]
  have hMap := congrArg (fun m : Measure (∀ j, V j × ℝ) =>
      m (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int))
    (subBallProdAffine_pi_measure_image μ θ₀ hρpos)
  rw [Measure.map_apply H.symm.continuous.measurable (hEmb.measurableSet_image.mpr hUintMeas),
    Measure.smul_apply, smul_eq_mul] at hMap
  rw [hMap]
  congr 1
  -- Show `μ_prod (val '' U_int) = μ_prod (val '' U)` since `val '' U \ val '' U_int ⊆ Body \ Interior`
  have hSubDiff : (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U) \
      (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) ⊆
      subBallProdBody V \ subBallProdInterior V := by
    rintro x ⟨⟨t, htU, rfl⟩, hNot⟩
    refine ⟨t.property, fun hIn => hNot ⟨t, ⟨htU, hIn⟩, rfl⟩⟩
  have hDiffImgZero : μ_prod ((((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U) \
      (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int)) = 0 :=
    measure_mono_null hSubDiff hDiffZero
  have hInc : ((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int ⊆
      ((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U :=
    Set.image_mono Set.inter_subset_left
  apply le_antisymm (measure_mono hInc)
  have hUeq : ((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U ⊆
      (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) ∪
        ((((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U) \
          (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int)) := by
    intro x hx
    by_cases h : x ∈ ((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  calc
    μ_prod (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U)
        ≤ μ_prod (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) +
            μ_prod ((((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U) \
              (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int)) :=
          (measure_mono hUeq).trans (measure_union_le _ _)
    _ = μ_prod (((↑) : subBallProdBody V → ∀ j, V j × ℝ) '' U_int) := by rw [hDiffImgZero, add_zero]

end ProductSubBallPushforward

/-! ## Section 3: Unit-Room Rescaled Joint Angular-Spatial Quadrature -/

section RescaledJointQuadrature

variable {n : ℕ} {Θ σ B : Type*}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X

/-- Nearest lattice point `m₀ i = ⌊-(c i / r)⌋` lies within `√n * r` of `c`
(recall `physicalLatticeSite r m = (-r) • nativeIntegerPoint m`). -/
theorem dist_nearest_physicalLatticeSite_le (c : X) (r : Pos) :
    let m₀ : Ix := fun i => ⌊-(c i / (r : ℝ))⌋
    ‖c - physicalLatticeSite (r : ℝ) m₀‖ ≤ Real.sqrt (n : ℝ) * (r : ℝ) := by
  intro m₀
  have hr : 0 < (r : ℝ) := r.property
  rw [EuclideanSpace.norm_eq]
  have hEach (i : Fin n) : ‖(c - physicalLatticeSite (r : ℝ) m₀) i‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
    have hfl := Int.floor_le (-(c i / (r : ℝ)))
    have hlt := Int.lt_floor_add_one (-(c i / (r : ℝ)))
    have hCoord : (c - physicalLatticeSite (r : ℝ) m₀) i = c i + (r : ℝ) * (m₀ i : ℝ) := by
      simp only [physicalLatticeSite, nativeIntegerPoint, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, neg_mul, sub_neg_eq_add]
    rw [hCoord, Real.norm_eq_abs, sq_abs]
    have h1 : c i + (r : ℝ) * (m₀ i : ℝ) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hfl hr.le
      rw [mul_neg, mul_div_cancel₀ _ hr.ne'] at this
      linarith
    have h2 : -(r : ℝ) ≤ c i + (r : ℝ) * (m₀ i : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlt.le hr.le
      rw [mul_neg, mul_div_cancel₀ _ hr.ne', mul_add, mul_one] at this
      linarith
    nlinarith
  have hSum : ∑ i : Fin n, ‖(c - physicalLatticeSite (r : ℝ) m₀) i‖ ^ 2 ≤ (n : ℝ) * (r : ℝ) ^ 2 := by
    calc
      ∑ i : Fin n, ‖(c - physicalLatticeSite (r : ℝ) m₀) i‖ ^ 2
          ≤ ∑ _i : Fin n, (r : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hEach i
      _ = (n : ℝ) * (r : ℝ) ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin n, ‖(c - physicalLatticeSite (r : ℝ) m₀) i‖ ^ 2)
        ≤ Real.sqrt ((n : ℝ) * (r : ℝ) ^ 2) := Real.sqrt_le_sqrt hSum
    _ = Real.sqrt (n : ℝ) * (r : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr.le]

omit [DecidableEq σ] in
/-- Rescaling `PhysicalAngularSpatialQuadrature.exists_joint_angular_spatial_price` to an
arbitrary room center `c`, room scale `w > 0`, and room-scale bump `χ_room(z) = χ_unit((z - c)/w)`.
The early constants `A, E ≥ 0` depend ONLY on `(μ, coords, a, cap, R_cut, c_gauss, P, N, J)`
and are completely independent of `(c, w, d, r, ρ, F, M, R, x)`. -/
theorem exists_rescaled_joint_angular_spatial_price
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (R_cut : ℝ) (hRcut : 0 ≤ R_cut)
    (c_gauss : ℝ) (hc : 0 < c_gauss) (P N J : ℕ) :
    ∃ A ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ),
      ∀ (c : X) (w d r : Pos), (r : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (w : ℝ) →
      ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ → ∀ (cχ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall c (R_cut * (w : ℝ)) →
      ∀ (F : Wide → B), ContDiff ℝ ∞ F →
      ∀ M ≥ (0 : ℝ),
      (∀ p ∈ contractedAngularBody coords a cap, ∀ u : X, ∀ y : X, ∀ q ≤ max (P + 1 + J) (J + N + n + 1),
        let m₀ : Ix := fun i => ⌊-(c i / (r : ℝ))⌋
        let c₀ : X := physicalLatticeSite (r : ℝ) m₀
        let F_unit : Wide → B := fun trip => χ (c₀ + (w : ℝ) • trip.1.2) • F ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
        ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M * Real.exp (-c_gauss * ‖y‖ ^ 2)) →
      let sites := physicalLatticeSites (tsupport χ) cχ r
      ∀ L : ℕ,
      ∀ R : ∀ _i : ↥sites, PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      ∀ _R_def : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      ∀ ρ ∈ Icc (0 : ℝ) cap,
      let key := fun θ => a + ρ • angularVector coords θ
      ∀ x : X, ∀ k ≤ J,
        (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun q =>
          angularSiteSample sites r d R key χ F q -
          angularSiteContinuum μ key χ F d q) x‖ ≤
          A * M * ρ ^ (P + 1) + E * M * ((r : ℝ) / (d : ℝ)) ^ N := by
  classical
  -- Fix one early smooth plateau `η_box ≡ 1` on `closedBall 0 (R_cut + √n + 1)`
  let R_box : ℝ := R_cut + Real.sqrt (n : ℝ) + 1
  have hRboxPos : 0 < R_box := by dsimp only [R_box]; positivity
  let η : ContDiffBump (0 : X) := ⟨R_box, R_box + 1, hRboxPos, by linarith⟩
  have hηSmooth : ContDiff ℝ ∞ (η : X → ℝ) := η.contDiff
  have hηCompact : HasCompactSupport (η : X → ℝ) := η.hasCompactSupport
  obtain ⟨A, hA, E, hE, hJoint⟩ :=
    exists_joint_angular_spatial_price (n := n) (B := B) μ coords cc a cap
      (η : X → ℝ) hηSmooth hηCompact c_gauss hc P N J
  refine ⟨A, hA, E, hE, ?_⟩
  intro c w d r hrd hdw χ sχ cχ hχSub F sF M hM hFjet sites L R R_def ρ hρ key x k hk
  let m₀ : Ix := fun i => ⌊-(c i / (r : ℝ))⌋
  let c₀ : X := physicalLatticeSite (r : ℝ) m₀
  have hwpos : 0 < (w : ℝ) := w.property
  have hrpos : 0 < (r : ℝ) := r.property
  have hdpos : 0 < (d : ℝ) := d.property
  have hDist : ‖c - c₀‖ ≤ Real.sqrt (n : ℝ) * (r : ℝ) := dist_nearest_physicalLatticeSite_le c r
  have hDistW : ‖c - c₀‖ ≤ Real.sqrt (n : ℝ) * (w : ℝ) :=
    hDist.trans (mul_le_mul_of_nonneg_left (hrd.trans hdw) (Real.sqrt_nonneg _))
  -- Define rescaled steps `r_u = r / w`, `d_u = d / w`
  let r_u : Pos := ⟨(r : ℝ) / (w : ℝ), div_pos hrpos hwpos⟩
  let d_u : Pos := ⟨(d : ℝ) / (w : ℝ), div_pos hdpos hwpos⟩
  have hrudu : (r_u : ℝ) ≤ (d_u : ℝ) := div_le_div_of_nonneg_right hrd hwpos.le
  have hdu1 : (d_u : ℝ) ≤ 1 := (div_le_one hwpos).mpr hdw
  let F_unit : Wide → B := fun trip =>
    χ (c₀ + (w : ℝ) • trip.1.2) • F ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
  have sFunit : ContDiff ℝ ∞ F_unit := by
    have hAff : ContDiff ℝ ∞ (fun trip : Wide => c₀ + (w : ℝ) • trip.1.2) :=
      contDiff_const.add ((contDiff_snd.comp contDiff_fst).const_smul (w : ℝ))
    exact (sχ.comp hAff).smul
      (sF.comp (((contDiff_fst.comp contDiff_fst).prodMk hAff).prodMk contDiff_snd))
  -- Any `u` with `c₀ + w • u ∈ tsupport χ` lies in `ball 0 R_box`, hence `η u = 1`
  have hEtaOne (u : X) (hu : c₀ + (w : ℝ) • u ∈ tsupport χ) : η u = 1 := by
    have hmem := hχSub hu
    rw [mem_closedBall, dist_eq_norm] at hmem
    have hNormW : (w : ℝ) * ‖u‖ ≤ (R_cut + Real.sqrt (n : ℝ)) * (w : ℝ) := by
      have h1 : ‖(w : ℝ) • u‖ = ‖(c₀ + (w : ℝ) • u - c) + (c - c₀)‖ := by
        congr 1; abel
      calc
        (w : ℝ) * ‖u‖ = ‖(w : ℝ) • u‖ := by rw [norm_smul, Real.norm_of_nonneg hwpos.le]
        _ ≤ ‖c₀ + (w : ℝ) • u - c‖ + ‖c - c₀‖ := h1 ▸ norm_add_le _ _
        _ ≤ R_cut * (w : ℝ) + Real.sqrt (n : ℝ) * (w : ℝ) := add_le_add hmem hDistW
        _ = (R_cut + Real.sqrt (n : ℝ)) * (w : ℝ) := by ring
    have hNormU : ‖u‖ < R_box := by
      have hLe : ‖u‖ ≤ R_cut + Real.sqrt (n : ℝ) :=
        le_of_mul_le_mul_left (by linarith only [hNormW]) hwpos
      dsimp only [R_box]; linarith
    exact (η.eventuallyEq_one_of_mem_ball (by rw [mem_ball, dist_zero_right]; exact hNormU)).eq_of_nhds
  have hEtaZeroMul (u : X) : η u * χ (c₀ + (w : ℝ) • u) = χ (c₀ + (w : ℝ) • u) := by
    by_cases hu : c₀ + (w : ℝ) • u ∈ tsupport χ
    · rw [hEtaOne u hu, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  -- Translate lattice sites: `m ∈ sites ↔ m - m₀ ∈ sites_u` when `c₀ + w • site_u = site`
  let sites_u := physicalLatticeSites (tsupport (η : X → ℝ)) hηCompact r_u
  have hLatEq (m : Ix) :
      c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) (m - m₀) = physicalLatticeSite (r : ℝ) m := by
    ext i
    simp only [c₀, physicalLatticeSite, nativeIntegerPoint, r_u, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Pi.sub_apply, Int.cast_sub]
    field_simp [hwpos.ne']
    ring
  have hLatEqAdd (m' : Ix) :
      c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) m' = physicalLatticeSite (r : ℝ) (m' + m₀) := by
    simpa only [add_sub_cancel_right] using hLatEq (m' + m₀)
  have hMapIn (m : Ix) (hm : m ∈ sites) : m - m₀ ∈ sites_u := by
    rw [mem_physicalLatticeSites] at hm ⊢
    have hInχ : c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) (m - m₀) ∈ tsupport χ := by
      rw [hLatEq m]; exact hm
    have h1 := hEtaOne (physicalLatticeSite (r_u : ℝ) (m - m₀)) hInχ
    exact subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)
  let R_u : ∀ i : ↥sites_u, PositiveMomentRule μ
      (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L :=
    fun i => if hm : i.val + m₀ ∈ sites then R ⟨i.val + m₀, hm⟩ else R_def
  have hRatioEq : (r_u : ℝ) / (d_u : ℝ) = (r : ℝ) / (d : ℝ) := by
    dsimp only [r_u, d_u]; field_simp [hwpos.ne']
  have hOffsetEq (u z' : X) :
      siteOffset (d_u : ℝ) u z' = siteOffset (d : ℝ) (c₀ + (w : ℝ) • u) (c₀ + (w : ℝ) • z') := by
    simp only [siteOffset, d_u]
    have hsub : (c₀ + (w : ℝ) • u) - (c₀ + (w : ℝ) • z') = (w : ℝ) • (u - z') := by
      rw [smul_sub]; abel
    rw [hsub, smul_smul, inv_div]
    congr 1; field_simp [hwpos.ne']
  -- Step 1: Identify rescaled `angularSiteSample` with original `angularSiteSample` at `c₀ + w • u`
  have hSampleEq (u : X) :
      angularSiteSample sites_u (r_u : ℝ) (d_u : ℝ) R_u key (η : X → ℝ) F_unit u =
        angularSiteSample sites (r : ℝ) (d : ℝ) R key χ F (c₀ + (w : ℝ) • u) := by
    dsimp only [angularSiteSample]
    rw [hRatioEq]
    congr 1
    simp only [Finset.univ_eq_attach]
    have hSumFilter :
        (∑ m' ∈ sites_u,
          if hm : m' ∈ sites_u then
            η (physicalLatticeSite (r_u : ℝ) m') •
              ∑ l, (R_u ⟨m', hm⟩).weight l •
                F_unit ((key ((R_u ⟨m', hm⟩).node l), physicalLatticeSite (r_u : ℝ) m'),
                  siteOffset (d_u : ℝ) u (physicalLatticeSite (r_u : ℝ) m'))
          else 0) =
        ∑ m' ∈ sites_u.filter (fun m' => m' + m₀ ∈ sites),
          if hm : m' ∈ sites_u then
            η (physicalLatticeSite (r_u : ℝ) m') •
              ∑ l, (R_u ⟨m', hm⟩).weight l •
                F_unit ((key ((R_u ⟨m', hm⟩).node l), physicalLatticeSite (r_u : ℝ) m'),
                  siteOffset (d_u : ℝ) u (physicalLatticeSite (r_u : ℝ) m'))
          else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m' hm' hNotFilt
      have hNotSite : m' + m₀ ∉ sites := fun h => hNotFilt (Finset.mem_filter.mpr ⟨hm', h⟩)
      have hNotSupp : physicalLatticeSite (r : ℝ) (m' + m₀) ∉ tsupport χ := by
        simpa only [sites, mem_physicalLatticeSites] using hNotSite
      have hZeroχ : χ (c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) m') = 0 := by
        rw [hLatEqAdd m']; exact image_eq_zero_of_notMem_tsupport hNotSupp
      simp only [hm', ↓reduceDIte, F_unit, hZeroχ, zero_smul, smul_zero, Finset.sum_const_zero]
    have hLeft :
        (∑ x ∈ sites_u.attach,
          η (physicalLatticeSite (r_u : ℝ) x.val) •
            ∑ l, (R_u x).weight l •
              F_unit ((key ((R_u x).node l), physicalLatticeSite (r_u : ℝ) x.val),
                siteOffset (d_u : ℝ) u (physicalLatticeSite (r_u : ℝ) x.val))) =
        ∑ m' ∈ sites_u,
          if hm : m' ∈ sites_u then
            η (physicalLatticeSite (r_u : ℝ) m') •
              ∑ l, (R_u ⟨m', hm⟩).weight l •
                F_unit ((key ((R_u ⟨m', hm⟩).node l), physicalLatticeSite (r_u : ℝ) m'),
                  siteOffset (d_u : ℝ) u (physicalLatticeSite (r_u : ℝ) m'))
          else 0 := by
      rw [← Finset.sum_attach (s := sites_u)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [x.property, ↓reduceDIte]
    have hRight :
        (∑ x ∈ sites.attach,
          χ (physicalLatticeSite (r : ℝ) x.val) •
            ∑ l, (R x).weight l •
              F ((key ((R x).node l), physicalLatticeSite (r : ℝ) x.val),
                siteOffset (d : ℝ) (c₀ + (w : ℝ) • u) (physicalLatticeSite (r : ℝ) x.val))) =
        ∑ m ∈ sites,
          if hm : m ∈ sites then
            χ (physicalLatticeSite (r : ℝ) m) •
              ∑ l, (R ⟨m, hm⟩).weight l •
                F ((key ((R ⟨m, hm⟩).node l), physicalLatticeSite (r : ℝ) m),
                  siteOffset (d : ℝ) (c₀ + (w : ℝ) • u) (physicalLatticeSite (r : ℝ) m))
          else 0 := by
      rw [← Finset.sum_attach (s := sites)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [x.property, ↓reduceDIte]
    change (∑ x ∈ sites_u.attach, _) = (∑ x ∈ sites.attach, _)
    rw [hLeft, hSumFilter, hRight]
    refine Finset.sum_bij (fun m' _ => m' + m₀) ?_ ?_ ?_ ?_
    · intro m' hm'; exact (Finset.mem_filter.mp hm').2
    · intro a₁ _ a₂ _ h; exact add_right_cancel h
    · intro m hm
      refine ⟨m - m₀, Finset.mem_filter.mpr ⟨hMapIn m hm, by simpa using hm⟩, sub_add_cancel m m₀⟩
    · intro m' hm'
      have hmU : m' ∈ sites_u := (Finset.mem_filter.mp hm').1
      have hmS : m' + m₀ ∈ sites := (Finset.mem_filter.mp hm').2
      simp only [hmU, hmS, ↓reduceDIte, R_u, F_unit]
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hOffsetEq u (physicalLatticeSite (r_u : ℝ) m'), hLatEqAdd m']
      have hMul : η (physicalLatticeSite (r_u : ℝ) m') * χ (physicalLatticeSite (r : ℝ) (m' + m₀)) =
          χ (physicalLatticeSite (r : ℝ) (m' + m₀)) := by
        rw [← hLatEqAdd m']; exact hEtaZeroMul _
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      calc
        η (physicalLatticeSite (r_u : ℝ) m') * (R ⟨m' + m₀, hmS⟩).weight l *
            χ (physicalLatticeSite (r : ℝ) (m' + m₀))
          = (η (physicalLatticeSite (r_u : ℝ) m') * χ (physicalLatticeSite (r : ℝ) (m' + m₀))) *
              (R ⟨m' + m₀, hmS⟩).weight l := by ring
        _ = χ (physicalLatticeSite (r : ℝ) (m' + m₀)) * (R ⟨m' + m₀, hmS⟩).weight l := by rw [hMul]
  -- Step 2: Identify rescaled `angularSiteContinuum` with original `angularSiteContinuum` at `c₀ + w • u`
  have hContEq (u : X) :
      angularSiteContinuum μ key (η : X → ℝ) F_unit (d_u : ℝ) u =
        angularSiteContinuum μ key χ F (d : ℝ) (c₀ + (w : ℝ) • u) := by
    dsimp only [angularSiteContinuum]
    have hAngEq (z' : X) :
        η z' • angularIntegral μ key F_unit (z', siteOffset (d_u : ℝ) u z') =
          χ (c₀ + (w : ℝ) • z') • angularIntegral μ key F (c₀ + (w : ℝ) • z',
            siteOffset (d : ℝ) (c₀ + (w : ℝ) • u) (c₀ + (w : ℝ) • z')) := by
      dsimp only [angularIntegral, F_unit]
      rw [integral_smul, smul_smul, hEtaZeroMul z', hOffsetEq u z']
    simp_rw [hAngEq]
    let g : X → B := fun z => χ z • angularIntegral μ key F (z, siteOffset (d : ℝ) (c₀ + (w : ℝ) • u) z)
    have hMapScale :
        (∫ z' : X, g (c₀ + (w : ℝ) • z')) =
          ((w : ℝ) ^ n)⁻¹ • (∫ z : X, g z) := by
      have h1 := (Homeomorph.smulOfNeZero (w : ℝ) hwpos.ne' : X ≃ₜ X).toMeasurableEquiv.measurableEmbedding.integral_map
        (μ := (volume : Measure X)) (fun z => g (c₀ + z))
      change (∫ z, g (c₀ + z) ∂Measure.map (fun t : X => (w : ℝ) • t) volume) =
        ∫ z', g (c₀ + (w : ℝ) • z') at h1
      rw [Measure.map_addHaar_smul volume hwpos.ne', integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos hwpos n))] at h1
      rw [← h1, integral_add_left_eq_self g c₀]
    change ((d_u : ℝ) ^ n)⁻¹ • (∫ z' : X, g (c₀ + (w : ℝ) • z')) = ((d : ℝ) ^ n)⁻¹ • ∫ z : X, g z
    rw [hMapScale, smul_smul]
    congr 1
    dsimp only [d_u]
    rw [div_pow, inv_div]
    field_simp [hwpos.ne', hdpos.ne']
  -- Step 3: Apply `hJoint` at `u₀ = w⁻¹ • (x - c₀)` and transfer derivatives back to `x`
  let diffOrig : X → B := fun q =>
    angularSiteSample sites (r : ℝ) (d : ℝ) R key χ F q -
    angularSiteContinuum μ key χ F (d : ℝ) q
  let diffUnit : X → B := fun u =>
    angularSiteSample sites_u (r_u : ℝ) (d_u : ℝ) R_u key (η : X → ℝ) F_unit u -
    angularSiteContinuum μ key (η : X → ℝ) F_unit (d_u : ℝ) u
  have hDiffComp : diffUnit = fun u => diffOrig (c₀ + (w : ℝ) • u) := by
    funext u; dsimp only [diffUnit, diffOrig]; rw [hSampleEq u, hContEq u]
  have hSmoothOrig : ContDiff ℝ ∞ diffOrig := by
    have hck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
    have hSampSmooth : ContDiff ℝ ∞ (angularSiteSample sites (r : ℝ) (d : ℝ) R key χ F) := by
      unfold angularSiteSample
      refine ContDiff.const_smul _ (ContDiff.sum fun i _ => ContDiff.const_smul _ (ContDiff.sum fun l _ => ?_))
      refine ContDiff.const_smul _ (sF.comp (contDiff_const.prodMk ?_))
      exact (contDiff_id.sub contDiff_const).const_smul (d : ℝ)⁻¹
    have hContSmooth : ContDiff ℝ ∞ (angularSiteContinuum μ key χ F (d : ℝ)) := by
      let H := angularIntegral μ key F
      have sH : ContDiff ℝ ∞ H := angularIntegral_smooth μ key hck F sF
      let f : X × X → B := fun p => χ p.1 • H (p.1, siteOffset (d : ℝ) p.2 p.1)
      have sf : ContDiff ℝ ∞ f := (sχ.comp contDiff_fst).smul
        (sH.comp (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul (d : ℝ)⁻¹)))
      have hoff (z : X) (hz : z ∉ tsupport χ) (q : X) : f (z, q) = 0 := by
        simp [f, image_eq_zero_of_notMem_tsupport hz]
      exact (compact_center_integral_jet (tsupport χ) cχ f sf hoff).1.const_smul _
    exact hSampSmooth.sub hContSmooth
  let u₀ : X := (w : ℝ)⁻¹ • (x - c₀)
  have hu₀Eq : c₀ + (w : ℝ) • u₀ = x := by
    dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul, add_sub_cancel]
  have hNormScale : ‖iteratedFDeriv ℝ k diffUnit u₀‖ = (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k diffOrig x‖ := by
    rw [hDiffComp]
    let shifted : X → B := fun v => diffOrig (c₀ + v)
    have hShSmooth : ContDiff ℝ k shifted :=
      (hSmoothOrig.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    have h1 := congrFun (iteratedFDeriv_comp_const_smul (w : ℝ) hShSmooth) u₀
    change ‖iteratedFDeriv ℝ k (fun u => shifted ((w : ℝ) • u)) u₀‖ = _
    rw [h1, norm_smul, norm_pow, Real.norm_of_nonneg hwpos.le]
    congr 1
    have h2 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := diffOrig) k c₀ ((w : ℝ) • u₀)
    rw [hu₀Eq] at h2
    exact congrArg norm h2
  have hJointBound := hJoint F_unit sFunit M hM
    (fun p hp u _ y q hq => hFjet p hp u y q hq) r_u L R_u ρ hρ d_u hrudu hdu1 u₀ k hk
  have hLhsEq : (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k diffOrig x‖ =
      (d_u : ℝ) ^ k * ‖iteratedFDeriv ℝ k diffUnit u₀‖ := by
    rw [hNormScale]
    dsimp only [d_u]
    rw [div_pow]
    field_simp [hwpos.ne']
  rw [hLhsEq]
  simpa only [diffUnit, hRatioEq] using hJointBound

end RescaledJointQuadrature

#print axioms exists_spectralSeparated_in_closedBall
#print axioms spectralSeparated_linear_combination_floor
#print axioms resonanceFree_subBall_uniform_floor
#print axioms subBall_exponent_reserve
#print axioms subBallProdAffine_mapsTo_body
#print axioms subBallProdSubtype_isOpen_image_interior
#print axioms addHaar_closedBall_diff_ball_eq_zero
#print axioms subBallProdAffine_pi_measure_image
#print axioms subBallProdSubtype_measure_image_interior
#print axioms dist_nearest_physicalLatticeSite_le
#print axioms exists_rescaled_joint_angular_spatial_price

end CriticalEmbedding.Feedback.Neon2SubBallQuadrature
