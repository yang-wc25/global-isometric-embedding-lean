import CriticalEmbedding.Feedback.NeonCubicStageElimination
import CriticalEmbedding.Feedback.SpatialReturnComponents

/-!
# Tight five-point quadratic collapse with pure-constant shifts and discounted bills

Upgrades `NeonCubicStageElimination` with the sharp two-scale exponent pairing

    t = h^(1/80) * δ^3,    s = 2 * √t = 2 * h^(1/160) * δ^(3/2)    (so s^2 = 4 * t identically).

At this exact pairing:
1. Call 1 (`B` for `Q(A)`) at movement loss `1/160` and price `5` gives a smooth mean shift
   `± 2 √t • B` of **pure constant** native bound `2 * 5 = 10` (zero `h^(-ε)` blowup!).
2. Calls 2 & 3 (`Up, Um` for `Q(A ± 2 √t • B)`) at movement loss `1/160` and price `5` produce
   `C = (4 √t)⁻¹ • (Up - Um)` (`C.count = 0`) at movement loss `1/160 + 1/160 = 1/80` and price `5/2`,
   whose smooth mean shift `± 2 t • C` has **pure constant** native bound `2 * (5/2) = 5 ≤ 10`
   (again zero `h^(-ε)` blowup!).
3. Calls 4 & 5 (`Vp, Vm` for `Q(A ± 2 t • C)`) at movement loss `1/80` (or `1/160 ≤ 1/80`) and
   price `5`, together with Calls 1–3 reused for free, produce
   `T = (8 t)⁻¹ • (Up + Um - 2 • B + 2 • Vp - 2 • Vm)` (`T.count = 0`) at movement loss
   `1/80 + 1/80 = 1/40` and exact price `5`, landing squarely inside standard `QuarticWeightPrices 3`
   with `h ≤ t = h^(1/80) * δ^3` automatic on every `MixedPhysicalSite` (`1/80 + 3/100 = 17/400 ≤ 1`).
4. Every quadratic `MixedStageInput` call is paid by a **discounted** mode bill
   `bill * h^(1/320) ≤ 1` with `reserve ≤ 1/320` (discharged by a pre-chosen amplitude cap
   `exists_tight_quadratic_discount_entry`), never asking for raw `mixedChainPrices ≤ 5`.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing NeonCubicElimination

namespace NeonTightCollapse

universe u v

/-! ## Section 1: Parameter-stripped tight-loss weight and component prices -/

section TightPrices

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Single-weight price certificate identical to `QuarticWeightPrices`, parameterized by an
explicit movement-loss exponent `loss` in place of `1/40`. -/
structure TightWeightPrices (i : Fin 4) (H : Tensor) (W : QuarticWeight n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (t σ h v K L loss : ℝ) where
  meanPrice : ℝ
  packetPrice : Fin W.count → ℝ
  errorPrice : ℕ → ℝ
  mean : NativePacketBound e z (m + 2) v W.mean meanPrice
  packet : ∀ j, NativePacketBound e z (m + 2) v (W.realField j) (packetPrice j)
  degree : |t| ^ (i.val + 1) * (meanPrice + ∑ j, packetPrice j) ≤
    K * (h ^ (((i.val : ℝ) + 1) / 2 - loss) * v ^ (-3 * (i.val : ℝ) / 2))
  error : ∀ k ≤ m, |t| ^ (i.val + 1) * errorPrice k ≤ L * h ^ (2 + 1 / 8 : ℝ)
  slot : ∀ k ≤ m, ∀ a d, Nonempty (QuarticWeightSlot W H F σ v e a d z k (errorPrice k))

/-- Weaken the movement-loss exponent `loss₁ ≤ loss₂` when `0 < h ≤ 1`, `0 ≤ v`, `0 ≤ K`. -/
def TightWeightPrices.weakenLoss {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v K L loss₁ loss₂ : ℝ}
    (q : TightWeightPrices i H W F e z m t σ h v K L loss₁)
    (hp : 0 < h) (h1 : h ≤ 1) (hv : 0 ≤ v) (hK : 0 ≤ K) (hle : loss₁ ≤ loss₂) :
    TightWeightPrices i H W F e z m t σ h v K L loss₂ where
  meanPrice := q.meanPrice
  packetPrice := q.packetPrice
  errorPrice := q.errorPrice
  mean := q.mean
  packet := q.packet
  degree := q.degree.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [hle]))
      (Real.rpow_nonneg hv _)) hK)
  error := q.error
  slot := q.slot

/-- Any tight price certificate with `loss ≤ 1/40` immediately yields standard `QuarticWeightPrices`. -/
def TightWeightPrices.toStandard {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v K L loss : ℝ}
    (q : TightWeightPrices i H W F e z m t σ h v K L loss)
    (hp : 0 < h) (h1 : h ≤ 1) (hv : 0 ≤ v) (hK : 0 ≤ K) (hle : loss ≤ 1 / 40) :
    QuarticWeightPrices i H W F e z m t σ h v K L :=
  let q' := q.weakenLoss hp h1 hv hK hle
  ⟨q'.meanPrice, q'.packetPrice, q'.errorPrice, q'.mean, q'.packet, q'.degree, q'.error, q'.slot⟩

/-- Single-stage component solve parameterized by an explicit movement-loss exponent `loss`. -/
def TightComponentSolve {idx : Type v}
    (chart : idx → OpenPartialHomeomorph M X) (observe : idx → Set X)
    (i : Fin 4) (H : Tensor) (F : M → Y) (m : ℕ) (t σ h v K L loss : ℝ)
    (out : Set (QuarticWeight n M)) : Prop :=
  ∃ (N : ℕ) («D» : QuarticComponentData n idx N) (means : Set (QuarticMeanField n M))
    (modes : QuarticMeanField n M → (j : Fin N) → Set (QuarticModeField n M)),
    quarticComponentOutputs «D».wavelength means modes ⊆ out ∧
    (∀ b, ∀ z ∈ observe b, |t| ^ (i.val + 1) * («D».meanValue b z + ∑ j, «D».packetValue b z j) ≤
      K * (h ^ (((i.val : ℝ) + 1) / 2 - loss) * v ^ (-3 * (i.val : ℝ) / 2))) ∧
    (∀ b, ∀ z ∈ observe b, ∀ k ≤ m,
      |t| ^ (i.val + 1) * («D».meanError b z k + ∑ j, «D».packetError b z k j) ≤
        L * h ^ (2 + 1 / 8 : ℝ)) ∧
    (∃ P ∈ means, «D».MeanReady chart observe H F σ v m P) ∧
    (∀ P ∈ means, «D».MeanReady chart observe H F σ v m P →
      ∀ j, ∃ V ∈ modes P j, «D».ModeReady chart observe F σ v m j V)

theorem TightComponentSolve.exists_weight {idx : Type v}
    {chart : idx → OpenPartialHomeomorph M X} {observe : idx → Set X}
    {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ} {t σ h v K L loss : ℝ}
    {out : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart observe i H F m t σ h v K L loss out) :
    ∃ W ∈ out, ∀ b, ∀ z ∈ observe b,
      Nonempty (TightWeightPrices i H W F (chart b) z m t σ h v K L loss) := by
  classical
  obtain ⟨N, «D», means, modes, output, degree, error, ⟨P, hP, mean⟩, solve⟩ := raw
  choose V selected modal using solve P hP mean
  refine ⟨QuarticWeight.fromComponents «D».wavelength P V, output ⟨P, hP, V, selected, rfl⟩, ?_⟩
  intro b z hz
  refine ⟨⟨«D».meanValue b z, «D».packetValue b z,
    fun k ↦ «D».meanError b z k + ∑ j, «D».packetError b z k j,
    (mean b z hz).1, fun j ↦ (modal j b z hz).1, degree b z hz, error b z hz, ?_⟩⟩
  intro k hk a d
  exact ⟨quarticWeightSlot_of_componentGerms «D» b H F (chart b) σ v a d z k P V
    ((mean b z hz).2 k hk a d).some (fun j ↦ ((modal j b z hz).2 k hk a d).some)⟩

theorem TightComponentSolve.weakenLoss {idx : Type v}
    {chart : idx → OpenPartialHomeomorph M X} {observe : idx → Set X}
    {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ} {t σ h v K L loss₁ loss₂ : ℝ}
    {out : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart observe i H F m t σ h v K L loss₁ out)
    (hp : 0 < h) (h1 : h ≤ 1) (hv : 0 ≤ v) (hK : 0 ≤ K) (hle : loss₁ ≤ loss₂) :
    TightComponentSolve chart observe i H F m t σ h v K L loss₂ out := by
  obtain ⟨N, «D», means, modes, output, degree, error, hmean, hmode⟩ := raw
  refine ⟨N, «D», means, modes, output, ?_, error, hmean, hmode⟩
  intro b z hz
  exact (degree b z hz).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [hle]))
      (Real.rpow_nonneg hv _)) hK)

theorem TightComponentSolve.enlarge {idx : Type v}
    {chart : idx → OpenPartialHomeomorph M X} {observe : idx → Set X}
    {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ} {t σ h v K L K' L' loss : ℝ}
    {out out' : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart observe i H F m t σ h v K L loss out)
    (h0 : 0 ≤ h) (hv : 0 ≤ v) (hK : K ≤ K') (hL : L ≤ L') (hsub : out ⊆ out') :
    TightComponentSolve chart observe i H F m t σ h v K' L' loss out' := by
  obtain ⟨N, «D», means, modes, output, degree, error, hmean, hmode⟩ := raw
  refine ⟨N, «D», means, modes, output.trans hsub, ?_, ?_, hmean, hmode⟩
  · intro b z hz
    exact (degree b z hz).trans (mul_le_mul_of_nonneg_right hK
      (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hv _)))
  · intro b z hz k hk
    exact (error b z hz k hk).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg h0 _))

/-- Convert any `TightComponentSolve` with `loss ≤ 1/40` into standard `QuarticComponentSolve`. -/
theorem TightComponentSolve.toStandard {idx : Type v}
    {chart : idx → OpenPartialHomeomorph M X} {observe : idx → Set X}
    {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ} {t σ h v K L loss : ℝ}
    {out : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart observe i H F m t σ h v K L loss out)
    (hp : 0 < h) (h1 : h ≤ 1) (hv : 0 ≤ v) (hK : 0 ≤ K) (hle : loss ≤ 1 / 40) :
    QuarticComponentSolve chart observe i H F m t σ h v K L out :=
  raw.weakenLoss hp h1 hv hK hle

end TightPrices

/-! ## Section 2: Sharp exponent, pure-constant shift, and discounted mode arithmetic -/

/-- Critical quartic polarization shift `t = h^(1/80) * δ^3`. -/
def tightShift (h δ : ℝ) : ℝ := h ^ (1 / 80 : ℝ) * δ ^ 3

private def tightQuadBudget (K h δ loss : ℝ) : ℝ := K * (h ^ (1 - loss) * δ ^ (-3 / 2 : ℝ))
private def tightQuadEnergy (L h : ℝ) : ℝ := L * h ^ (2 + 1 / 8 : ℝ)

theorem tightShift_pos {h δ : ℝ} (hp : 0 < h) (dp : 0 < δ) : 0 < tightShift h δ :=
  mul_pos (Real.rpow_pos_of_pos hp _) (pow_pos dp 3)

theorem sqrt_tightShift {h δ : ℝ} (hp : 0 < h) (dp : 0 < δ) :
    Real.sqrt (tightShift h δ) = h ^ (1 / 160 : ℝ) * δ ^ (3 / 2 : ℝ) := by
  unfold tightShift
  rw [Real.sqrt_mul (Real.rpow_nonneg hp.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hp.le, ← Real.rpow_natCast δ 3, ← Real.rpow_mul dp.le]
  congr 1
  · exact congrArg (fun b : ℝ ↦ h ^ b) (by norm_num)
  · exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num)

/-- Pure `O(1)` constant shift cost: multiplying a stage-`i` weight with movement loss `i * γ`
by `|a| ≤ α * (√(h^(2 * γ) * δ^3))^i` cancels BOTH `h` and `δ` identically, costing only `α * K`. -/
theorem tight_shift_const_fee {i : ℕ} {h δ K α P a γ : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hα : 0 ≤ α) (hP : 0 ≤ P)
    (degree : |Real.sqrt h| ^ (i + 1) * P ≤
      K * (h ^ (((i : ℝ) + 1) / 2 - (i : ℝ) * γ) * δ ^ (-3 * (i : ℝ) / 2)))
    (small : |a| ≤ α * (Real.sqrt (h ^ (2 * γ) * δ ^ 3)) ^ i) :
    |a| * P ≤ α * K := by
  have hp' : 0 < |Real.sqrt h| ^ (i + 1) := by positivity
  have hpw : |Real.sqrt h| ^ (i + 1) = h ^ (((i : ℝ) + 1) / 2) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hp.le, Nat.cast_add, Nat.cast_one]
    exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
  have h1 : (Real.sqrt (h ^ (2 * γ))) ^ i = h ^ ((i : ℝ) * γ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
  have h2 : (Real.sqrt (δ ^ 3)) ^ i = δ ^ (3 * (i : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast δ 3, ← Real.rpow_mul dp.le,
      ← Real.rpow_natCast, ← Real.rpow_mul dp.le]
    exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num; ring)
  have hshift : (Real.sqrt (h ^ (2 * γ) * δ ^ 3)) ^ i =
      h ^ ((i : ℝ) * γ) * δ ^ (3 * (i : ℝ) / 2) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hp.le _), mul_pow, h1, h2]
  apply (mul_le_mul_of_nonneg_right small hP).trans
  apply le_of_mul_le_mul_left _ hp'
  calc
    |Real.sqrt h| ^ (i + 1) * (α * (Real.sqrt (h ^ (2 * γ) * δ ^ 3)) ^ i * P)
        = (α * (Real.sqrt (h ^ (2 * γ) * δ ^ 3)) ^ i) * (|Real.sqrt h| ^ (i + 1) * P) := by ring
    _ ≤ (α * (Real.sqrt (h ^ (2 * γ) * δ ^ 3)) ^ i) *
        (K * (h ^ (((i : ℝ) + 1) / 2 - (i : ℝ) * γ) * δ ^ (-3 * (i : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left degree (by positivity)
    _ = |Real.sqrt h| ^ (i + 1) * (α * K) := by
        rw [hpw, hshift]
        have hmul : h ^ ((i : ℝ) * γ) * h ^ (((i : ℝ) + 1) / 2 - (i : ℝ) * γ) =
            h ^ (((i : ℝ) + 1) / 2) := by
          rw [← Real.rpow_add hp]
          exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
        have dmul : δ ^ (3 * (i : ℝ) / 2) * δ ^ (-3 * (i : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add dp]
          have z : 3 * (i : ℝ) / 2 + -3 * (i : ℝ) / 2 = 0 := by ring
          rw [z, Real.rpow_zero]
        calc
          α * (h ^ ((i : ℝ) * γ) * δ ^ (3 * (i : ℝ) / 2)) *
              (K * (h ^ (((i : ℝ) + 1) / 2 - (i : ℝ) * γ) * δ ^ (-3 * (i : ℝ) / 2)))
              = (α * K) * ((h ^ ((i : ℝ) * γ) * h ^ (((i : ℝ) + 1) / 2 - (i : ℝ) * γ)) *
                  (δ ^ (3 * (i : ℝ) / 2) * δ ^ (-3 * (i : ℝ) / 2))) := by ring
          _ = h ^ (((i : ℝ) + 1) / 2) * (α * K) := by rw [hmul, dmul]; ring

/-- Stage-2 charges at `s = 2 * √(tightShift h δ)`: input loss `loss₁` produces cubic loss
`loss₁ + 1/160` (`1/160 + 1/160 = 1/80`) and half price `(K / 2, L / 2)`. -/
theorem tight_cubic_charges {h δ K L loss₁ : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hL : 0 ≤ L) (fit : h ≤ tightShift h δ) :
    |Real.sqrt h| ^ 3 *
        cubicPrice (2 * Real.sqrt (tightShift h δ)) (tightQuadBudget K h δ loss₁ / h) ≤
      (K / 2) * (h ^ (((2 : ℝ) + 1) / 2 - (loss₁ + 1 / 160)) * δ ^ (-3 * (2 : ℝ) / 2)) ∧
    |Real.sqrt h| ^ 3 *
        cubicPrice (2 * Real.sqrt (tightShift h δ)) (tightQuadEnergy L h / h) ≤
      (L / 2) * h ^ (2 + 1 / 8 : ℝ) := by
  have ht : 0 < tightShift h δ := tightShift_pos hp dp
  have hsqrt3 : |Real.sqrt h| ^ 3 = h * Real.sqrt h := by
    rw [abs_of_nonneg (Real.sqrt_nonneg h), pow_succ, Real.sq_sqrt hp.le]
  rw [hsqrt3]
  constructor
  · apply le_of_eq
    unfold cubicPrice tightQuadBudget
    rw [sqrt_tightShift hp dp, Real.sqrt_eq_rpow]
    have hpow : h ^ (1 / 2 : ℝ) * (h ^ (1 / 160 : ℝ))⁻¹ * h ^ (1 - loss₁) =
        h ^ (((2 : ℝ) + 1) / 2 - (loss₁ + 1 / 160)) := by
      rw [← Real.rpow_neg hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
    have dpow : (δ ^ (3 / 2 : ℝ))⁻¹ * δ ^ (-3 / 2 : ℝ) = δ ^ (-3 * (2 : ℝ) / 2) := by
      rw [← Real.rpow_neg dp.le, ← Real.rpow_add dp]
      exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num)
    have hh0 : h ≠ 0 := hp.ne'
    have h160 : h ^ (1 / 160 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hd0 : δ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
    calc
      h * h ^ (1 / 2 : ℝ) * ((2 * (h ^ (1 / 160 : ℝ) * δ ^ (3 / 2 : ℝ)))⁻¹ *
          (K * (h ^ (1 - loss₁) * δ ^ (-3 / 2 : ℝ)) / h))
          = (K / 2) * ((h ^ (1 / 2 : ℝ) * (h ^ (1 / 160 : ℝ))⁻¹ * h ^ (1 - loss₁)) *
              ((δ ^ (3 / 2 : ℝ))⁻¹ * δ ^ (-3 / 2 : ℝ))) := by field_simp
      _ = (K / 2) * (h ^ (((2 : ℝ) + 1) / 2 - (loss₁ + 1 / 160)) * δ ^ (-3 * (2 : ℝ) / 2)) := by
            rw [hpow, dpow]
  · have hEq : h * Real.sqrt h *
        cubicPrice (2 * Real.sqrt (tightShift h δ)) (tightQuadEnergy L h / h) =
        (Real.sqrt h / Real.sqrt (tightShift h δ)) * ((L / 2) * h ^ (2 + 1 / 8 : ℝ)) := by
      unfold cubicPrice tightQuadEnergy
      have hh0 : h ≠ 0 := hp.ne'
      have hst0 : Real.sqrt (tightShift h δ) ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      field_simp
    rw [hEq]
    have hrat : Real.sqrt h / Real.sqrt (tightShift h δ) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.2 ht)).2 (Real.sqrt_le_sqrt fit)
    exact mul_le_of_le_one_left (by positivity) hrat

/-- Stage-3 five-point charges at `t = tightShift h δ`: common input loss `loss₂ = 1/80`
produces exact standard quartic movement loss `loss₂ + 1/80 = 1/40` and exact price `(K, L)`. -/
theorem tight_quartic_five_charges {h δ K L loss₂ : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hL : 0 ≤ L) (fit : h ≤ tightShift h δ) :
    |Real.sqrt h| ^ 4 *
        quarticFivePrice (tightShift h δ) (tightQuadBudget K h δ loss₂ / h) ≤
      K * (h ^ (((3 : ℝ) + 1) / 2 - (loss₂ + 1 / 80)) * δ ^ (-3 * (3 : ℝ) / 2)) ∧
    |Real.sqrt h| ^ 4 *
        quarticFivePrice (tightShift h δ) (tightQuadEnergy L h / h) ≤
      L * h ^ (2 + 1 / 8 : ℝ) := by
  have ht : 0 < tightShift h δ := tightShift_pos hp dp
  have paid (Q : ℝ) : h ^ 2 * quarticFivePrice (tightShift h δ) (Q / h) =
      h * Q / tightShift h δ := by
    unfold quarticFivePrice
    have hh0 : h ≠ 0 := hp.ne'
    have ht0 : tightShift h δ ≠ 0 := ht.ne'
    field_simp
  rw [abs_of_nonneg (Real.sqrt_nonneg h), show (Real.sqrt h) ^ 4 = ((Real.sqrt h) ^ 2) ^ 2 by ring,
    Real.sq_sqrt hp.le, paid, paid]
  constructor
  · apply le_of_eq
    unfold tightQuadBudget tightShift
    have hpow : h * h ^ (1 - loss₂) / h ^ (1 / 80 : ℝ) =
        h ^ (((3 : ℝ) + 1) / 2 - (loss₂ + 1 / 80)) := by
      have h1 : h * h ^ (1 - loss₂) = h ^ (1 + (1 - loss₂)) := by
        rw [Real.rpow_add hp, Real.rpow_one]
      rw [h1, ← Real.rpow_sub hp]
      exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
    have dpow : δ ^ (-3 / 2 : ℝ) / δ ^ 3 = δ ^ (-3 * (3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast δ 3, ← Real.rpow_sub dp]
      exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num)
    have h80 : h ^ (1 / 80 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hd3 : δ ^ 3 ≠ 0 := (pow_pos dp 3).ne'
    calc
      h * (K * (h ^ (1 - loss₂) * δ ^ (-3 / 2 : ℝ))) / (h ^ (1 / 80 : ℝ) * δ ^ 3)
          = K * ((h * h ^ (1 - loss₂) / h ^ (1 / 80 : ℝ)) * (δ ^ (-3 / 2 : ℝ) / δ ^ 3)) := by
            field_simp
      _ = K * (h ^ (((3 : ℝ) + 1) / 2 - (loss₂ + 1 / 80)) * δ ^ (-3 * (3 : ℝ) / 2)) := by
            rw [hpow, dpow]
  · unfold tightQuadEnergy
    rw [div_le_iff₀ ht, mul_comm h]
    exact mul_le_mul_of_nonneg_left fit (by positivity)

/-- Parameter-stripped discounted quadratic mode sum bound: spends `h^gain` to pay both
`K * B * h^gain ≤ 1` and `E₀ * B * h^gain ≤ 1` while keeping total movement loss
`loss + gain ≤ targetLoss ≤ 1/40`. -/
theorem tight_discounted_mode_sums {h A g B K E₀ S₀ velocity error loss gain targetLoss : ℝ}
    {L : ℕ} (hh : 0 < h) (h1 : h ≤ 1) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss + gain ≤ targetLoss) (targetLe : targetLoss ≤ 1 / 40)
    (depth : 3 ≤ g * ((L + 1 : ℕ) : ℝ))
    (move : K * B * h ^ gain ≤ 1) (last : E₀ * B * h ^ gain ≤ 1) :
    let v := h ^ A
    S₀ ≤ B * h ^ (-loss) * v ^ (-3 * ((0 : ℕ) : ℝ) / 2) →
    velocity ≤ K * v ^ (-3 / 2 : ℝ) * S₀ →
    error ≤ E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * S₀ →
    (Real.sqrt h) ^ 2 * velocity ≤ 1 * (h ^ (1 - targetLoss) * v ^ (-3 / 2 : ℝ)) ∧
    (Real.sqrt h) ^ 2 * error ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  intro v active movement residual
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hS : S₀ ≤ B * h ^ (-loss) := by
    simpa only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using active
  rw [Real.sq_sqrt hh.le]
  constructor
  · have hstep : h * velocity ≤ (K * B * h ^ gain) * (h ^ (1 - (loss + gain)) * v ^ (-3 / 2 : ℝ)) := by
      have h1' : h * velocity ≤ h * (K * v ^ (-3 / 2 : ℝ) * (B * h ^ (-loss))) :=
        mul_le_mul_of_nonneg_left
          (movement.trans (mul_le_mul_of_nonneg_left hS (by positivity))) hh.le
      refine h1'.trans (le_of_eq ?_)
      have hexp : h * h ^ (-loss) = h ^ gain * h ^ (1 - (loss + gain)) := by
        rw [← Real.rpow_add hh, show gain + (1 - (loss + gain)) = 1 + -loss by ring,
          Real.rpow_add hh, Real.rpow_one]
      calc
        h * (K * v ^ (-3 / 2 : ℝ) * (B * h ^ (-loss)))
            = K * B * (h * h ^ (-loss)) * v ^ (-3 / 2 : ℝ) := by ring
        _ = (K * B * h ^ gain) * (h ^ (1 - (loss + gain)) * v ^ (-3 / 2 : ℝ)) := by
            rw [hexp]; ring
    have hloss : h ^ (1 - (loss + gain)) ≤ h ^ (1 - targetLoss) :=
      Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [reserve])
    exact hstep.trans ((mul_le_mul_of_nonneg_right move (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hloss (by positivity)) zero_le_one))
  · have hstep : h * error ≤ (E₀ * B * h ^ gain) * h ^ (1 + g * ((L + 1 : ℕ) : ℝ) - (loss + gain)) := by
      have h1' : h * error ≤ h * (E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * (B * h ^ (-loss))) :=
        mul_le_mul_of_nonneg_left
          (residual.trans (mul_le_mul_of_nonneg_left hS (by positivity))) hh.le
      refine h1'.trans (le_of_eq ?_)
      have hexp : h * h ^ (g * ((L + 1 : ℕ) : ℝ)) * h ^ (-loss) =
          h ^ gain * h ^ (1 + g * ((L + 1 : ℕ) : ℝ) - (loss + gain)) := by
        rw [← Real.rpow_add hh,
          show gain + (1 + g * ((L + 1 : ℕ) : ℝ) - (loss + gain)) =
            1 + g * ((L + 1 : ℕ) : ℝ) + -loss by ring,
          Real.rpow_add hh, Real.rpow_add hh, Real.rpow_one]
      calc
        h * (E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * (B * h ^ (-loss)))
            = E₀ * B * (h * h ^ (g * ((L + 1 : ℕ) : ℝ)) * h ^ (-loss)) := by ring
        _ = (E₀ * B * h ^ gain) * h ^ (1 + g * ((L + 1 : ℕ) : ℝ) - (loss + gain)) := by
            rw [hexp]; ring
    have hexp_ge : 2 + 1 / 8 ≤ 1 + g * ((L + 1 : ℕ) : ℝ) - (loss + gain) := by
      linarith only [depth, reserve, targetLe]
    exact hstep.trans ((mul_le_mul_of_nonneg_right last (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1 hexp_ge) zero_le_one))

/-! ## Section 3: Parameter-stripped tight polarization for stages 2 and 3 -/

section TightManifoldPolarization

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

private theorem weight_smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
  (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem vel_scale (F : M → Y) (hF : ContMDiff IM IY ∞ F) (x : M) (c : ℝ) :
    actualVelocity (I := IM) (c • F) x = c • actualVelocity (I := IM) F x := by
  unfold actualVelocity
  rw [ambientDerivative_const_rescale F hF]

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem vel_sub (F G : M → Y) (hF : ContMDiff IM IY ∞ F) (hG : ContMDiff IM IY ∞ G)
    (x : M) :
    actualVelocity (I := IM) (F - G) x =
      actualVelocity (I := IM) F x - actualVelocity (I := IM) G x := by
  have eq : F - G = F + (-1 : ℝ) • G := by
    funext y; simp [sub_eq_add_neg]
  rw [eq]
  unfold actualVelocity
  rw [ambientDerivative_add F ((-1 : ℝ) • G) hF (contMDiff_const_rescale G hG (-1)),
    ambientDerivative_const_rescale G hG, neg_one_smul, sub_eq_add_neg]

private theorem cubic_norm_bound' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s K Q : ℝ} (hs : 0 < s) (hK : 0 ≤ K) {Up Um : V}
    (a : K * ‖Up‖ ≤ Q) (b : K * ‖Um‖ ≤ Q) :
    K * ‖cubicProject s Up Um‖ ≤ cubicPrice s Q := by
  have tri : ‖Up - Um‖ ≤ ‖Up‖ + ‖Um‖ := norm_sub_le Up Um
  have hsum : K * ‖Up - Um‖ ≤ 2 * Q := by
    linarith only [mul_le_mul_of_nonneg_left tri hK, a, b]
  have hs0 : s ≠ 0 := hs.ne'
  unfold cubicProject cubicPrice
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * s)⁻¹), mul_left_comm]
  calc
    (2 * s)⁻¹ * (K * ‖Up - Um‖) ≤ (2 * s)⁻¹ * (2 * Q) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = s⁻¹ * Q := by field_simp

private theorem cubic_jet' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s K Q : ℝ} (hs : 0 < s) (hK : 0 ≤ K) {j : ℕ} {z : X} {f g : X → V}
    (df : ContDiffAt ℝ j f z) (dg : ContDiffAt ℝ j g z)
    (a : K * ‖iteratedFDeriv ℝ j f z‖ ≤ Q) (b : K * ‖iteratedFDeriv ℝ j g z‖ ≤ Q) :
    ContDiffAt ℝ j (cubicProject s f g) z ∧
      K * ‖iteratedFDeriv ℝ j (cubicProject s f g) z‖ ≤ cubicPrice s Q := by
  have hsub : ContDiffAt ℝ j (f - g) z := df.sub dg
  refine ⟨hsub.const_smul (2 * s)⁻¹, ?_⟩
  unfold cubicProject
  rw [iteratedFDeriv_const_smul_apply hsub, iteratedFDeriv_sub_apply df dg]
  exact cubic_norm_bound' hs hK a b

private theorem quartic_five_norm_bound' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (ht : 0 < t) (hK : 0 ≤ K) {B Up Um Vp Vm : V}
    (hB : K * ‖B‖ ≤ Q) (hUp : K * ‖Up‖ ≤ Q) (hUm : K * ‖Um‖ ≤ Q)
    (hVp : K * ‖Vp‖ ≤ Q) (hVm : K * ‖Vm‖ ≤ Q) :
    K * ‖quarticFiveProject t B Up Um Vp Vm‖ ≤ quarticFivePrice t Q := by
  have tri : ‖Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm‖ ≤
      ‖Up‖ + ‖Um‖ + 2 * ‖B‖ + 2 * ‖Vp‖ + 2 * ‖Vm‖ := by
    have h1 := norm_add_le (Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp) ((-2 : ℝ) • Vm)
    have h2 := norm_add_le (Up + Um + (-2 : ℝ) • B) ((2 : ℝ) • Vp)
    have h3 := norm_add_le (Up + Um) ((-2 : ℝ) • B)
    have h4 := norm_add_le Up Um
    have sB : ‖(-2 : ℝ) • B‖ = 2 * ‖B‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have sVp : ‖(2 : ℝ) • Vp‖ = 2 * ‖Vp‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have sVm : ‖(-2 : ℝ) • Vm‖ = 2 * ‖Vm‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2, h3, h4, sB, sVp, sVm]
  have hsum : K * ‖Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm‖ ≤ 8 * Q := by
    linarith only [mul_le_mul_of_nonneg_left tri hK, hB, hUp, hUm, hVp, hVm]
  have ht0 : t ≠ 0 := ht.ne'
  unfold quarticFiveProject quarticFivePrice
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (8 * t)⁻¹), mul_left_comm]
  calc
    (8 * t)⁻¹ * (K * ‖Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm‖)
        ≤ (8 * t)⁻¹ * (8 * Q) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = t⁻¹ * Q := by field_simp

private theorem quartic_five_jet' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (ht : 0 < t) (hK : 0 ≤ K) {j : ℕ} {z : X}
    {fB fUp fUm fVp fVm : X → V}
    (dB : ContDiffAt ℝ j fB z) (dUp : ContDiffAt ℝ j fUp z) (dUm : ContDiffAt ℝ j fUm z)
    (dVp : ContDiffAt ℝ j fVp z) (dVm : ContDiffAt ℝ j fVm z)
    (hB : K * ‖iteratedFDeriv ℝ j fB z‖ ≤ Q)
    (hUp : K * ‖iteratedFDeriv ℝ j fUp z‖ ≤ Q)
    (hUm : K * ‖iteratedFDeriv ℝ j fUm z‖ ≤ Q)
    (hVp : K * ‖iteratedFDeriv ℝ j fVp z‖ ≤ Q)
    (hVm : K * ‖iteratedFDeriv ℝ j fVm z‖ ≤ Q) :
    ContDiffAt ℝ j (quarticFiveProject t fB fUp fUm fVp fVm) z ∧
      K * ‖iteratedFDeriv ℝ j (quarticFiveProject t fB fUp fUm fVp fVm) z‖ ≤
        quarticFivePrice t Q := by
  have dB' : ContDiffAt ℝ j ((-2 : ℝ) • fB) z := dB.const_smul _
  have dVp' : ContDiffAt ℝ j ((2 : ℝ) • fVp) z := dVp.const_smul _
  have dVm' : ContDiffAt ℝ j ((-2 : ℝ) • fVm) z := dVm.const_smul _
  have s1 : ContDiffAt ℝ j (fUp + fUm) z := dUp.add dUm
  have s2 : ContDiffAt ℝ j (fUp + fUm + (-2 : ℝ) • fB) z := s1.add dB'
  have s3 : ContDiffAt ℝ j (fUp + fUm + (-2 : ℝ) • fB + (2 : ℝ) • fVp) z := s2.add dVp'
  have s4 : ContDiffAt ℝ j (fUp + fUm + (-2 : ℝ) • fB + (2 : ℝ) • fVp + (-2 : ℝ) • fVm) z :=
    s3.add dVm'
  refine ⟨s4.const_smul (8 * t)⁻¹, ?_⟩
  unfold quarticFiveProject
  rw [iteratedFDeriv_const_smul_apply s4, iteratedFDeriv_add_apply s3 dVm',
    iteratedFDeriv_add_apply s2 dVp', iteratedFDeriv_add_apply s1 dB',
    iteratedFDeriv_add_apply dUp dUm, iteratedFDeriv_const_smul_apply dB,
    iteratedFDeriv_const_smul_apply dVp, iteratedFDeriv_const_smul_apply dVm]
  exact quartic_five_norm_bound' ht hK hB hUp hUm hVp hVm

private theorem cubic_error_eq {s : ℝ} (hs : s ≠ 0) («D» : Demand)
    (A B Up Um : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (u v : X)
    (F : M → Y) (σ : ℝ) :
    defectError e u v (quarticThirdForcing A B) F (cubicAnswer s Up Um).field σ =
      cubicProject s
        (defectError e u v (quadSource «D» (cubicPlus s A B)) F Up.field σ)
        (defectError e u v (quadSource «D» (cubicMinus s A B)) F Um.field σ) := by
  have hsub : ContMDiff IM IY ∞ (Up.field - Um.field) := (weight_smooth Up).sub (weight_smooth Um)
  funext y
  let x := e.symm y
  let a := inverseChartTangent e y u
  let d := inverseChartTangent e y v
  have mov : actualVelocity (I := IM) (cubicAnswer s Up Um).field x =
      cubicProject s (actualVelocity (I := IM) Up.field x)
        (actualVelocity (I := IM) Um.field x) := by
    change actualVelocity (I := IM) ((2 * s)⁻¹ • (Up.field - Um.field)) x = _
    rw [vel_scale _ hsub, vel_sub _ _ (weight_smooth Up) (weight_smooth Um)]
    rfl
  have hlin : linearStrain (I := IM) σ F (cubicAnswer s Up Um).field x a d =
      cubicProject s (linearStrain (I := IM) σ F Up.field x a d)
        (linearStrain (I := IM) σ F Um.field x a d) := by
    let op := fun (P : M → Y) (w : TangentSpace IM x) ↦ actualVelocity (I := IM) P x w
    let S := fun (P : M → Y) ↦ σ⁻¹ * (inner ℝ (op F a) (op P d) + inner ℝ (op P a) (op F d))
    change S (cubicAnswer s Up Um).field = cubicProject s (S Up.field) (S Um.field)
    unfold S op
    rw [mov]
    simp only [cubicProject, sub_apply, smul_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    ring
  change quarticThirdForcing A B x a d - linearStrain (I := IM) σ F (cubicAnswer s Up Um).field x a d =
    cubicProject s
      (quadSource «D» (cubicPlus s A B) x a d - linearStrain (I := IM) σ F Up.field x a d)
      (quadSource «D» (cubicMinus s A B) x a d - linearStrain (I := IM) σ F Um.field x a d)
  rw [cubic_polar_identity hs «D», hlin]
  simp only [cubicProject, smul_eq_mul]
  ring

private theorem quartic_five_error_eq {t : ℝ} (ht : 0 < t) («D» : Demand)
    (A B C Up Um Vp Vm : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (u v : X)
    (F : M → Y) (σ : ℝ) :
    defectError e u v (quarticFourthForcing A B C) F (quarticFiveAnswer t B Up Um Vp Vm).field σ =
      quarticFiveProject t
        (defectError e u v (quadSource «D» A.field) F B.field σ)
        (defectError e u v (quadSource «D» (cubicPlus (2 * Real.sqrt t) A B)) F Up.field σ)
        (defectError e u v (quadSource «D» (cubicMinus (2 * Real.sqrt t) A B)) F Um.field σ)
        (defectError e u v (quadSource «D» (cubicPlus (2 * t) A C)) F Vp.field σ)
        (defectError e u v (quadSource «D» (cubicMinus (2 * t) A C)) F Vm.field σ) := by
  have hB := contMDiff_const_rescale _ (weight_smooth B) (-2)
  have hVp := contMDiff_const_rescale _ (weight_smooth Vp) 2
  have hVm := contMDiff_const_rescale _ (weight_smooth Vm) (-2)
  have s1 := (weight_smooth Up).add (weight_smooth Um)
  have s2 := s1.add hB
  have s3 := s2.add hVp
  have s4 := s3.add hVm
  funext y
  let x := e.symm y
  let a := inverseChartTangent e y u
  let d := inverseChartTangent e y v
  have mov : actualVelocity (I := IM) (quarticFiveAnswer t B Up Um Vp Vm).field x =
      quarticFiveProject t
        (actualVelocity (I := IM) B.field x)
        (actualVelocity (I := IM) Up.field x)
        (actualVelocity (I := IM) Um.field x)
        (actualVelocity (I := IM) Vp.field x)
        (actualVelocity (I := IM) Vm.field x) := by
    change actualVelocity (I := IM)
      ((8 * t)⁻¹ • (Up.field + Um.field + (-2 : ℝ) • B.field +
        (2 : ℝ) • Vp.field + (-2 : ℝ) • Vm.field)) x = _
    rw [vel_scale _ s4]
    unfold actualVelocity quarticFiveProject
    rw [ambientDerivative_add _ _ s3 hVm, ambientDerivative_add _ _ s2 hVp,
      ambientDerivative_add _ _ s1 hB,
      ambientDerivative_add _ _ (weight_smooth Up) (weight_smooth Um),
      ambientDerivative_const_rescale _ (weight_smooth B),
      ambientDerivative_const_rescale _ (weight_smooth Vp),
      ambientDerivative_const_rescale _ (weight_smooth Vm)]
  have hlin : linearStrain (I := IM) σ F (quarticFiveAnswer t B Up Um Vp Vm).field x a d =
      quarticFiveProject t
        (linearStrain (I := IM) σ F B.field x a d)
        (linearStrain (I := IM) σ F Up.field x a d)
        (linearStrain (I := IM) σ F Um.field x a d)
        (linearStrain (I := IM) σ F Vp.field x a d)
        (linearStrain (I := IM) σ F Vm.field x a d) := by
    let op := fun (P : M → Y) (w : TangentSpace IM x) ↦ actualVelocity (I := IM) P x w
    let S := fun (P : M → Y) ↦ σ⁻¹ * (inner ℝ (op F a) (op P d) + inner ℝ (op P a) (op F d))
    change S (quarticFiveAnswer t B Up Um Vp Vm).field =
      quarticFiveProject t (S B.field) (S Up.field) (S Um.field) (S Vp.field) (S Vm.field)
    unfold S op
    rw [mov]
    simp only [quarticFiveProject, add_apply, smul_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    ring
  change quarticFourthForcing A B C x a d -
      linearStrain (I := IM) σ F (quarticFiveAnswer t B Up Um Vp Vm).field x a d =
    quarticFiveProject t
      (quadSource «D» A.field x a d - linearStrain (I := IM) σ F B.field x a d)
      (quadSource «D» (cubicPlus (2 * Real.sqrt t) A B) x a d - linearStrain (I := IM) σ F Up.field x a d)
      (quadSource «D» (cubicMinus (2 * Real.sqrt t) A B) x a d - linearStrain (I := IM) σ F Um.field x a d)
      (quadSource «D» (cubicPlus (2 * t) A C) x a d - linearStrain (I := IM) σ F Vp.field x a d)
      (quadSource «D» (cubicMinus (2 * t) A C) x a d - linearStrain (I := IM) σ F Vm.field x a d)
  rw [quartic_five_polar_identity ht «D», hlin]
  simp only [quarticFiveProject, smul_eq_mul]
  ring

private theorem slot_defect_jet' {W : QuarticWeight n M} {H : Tensor}
    {F : M → Y} {μ δ : ℝ} {e : OpenPartialHomeomorph M X}
    {a d z : X} {k : ℕ} {fee : ℝ} (q : QuarticWeightSlot W H F μ δ e a d z k fee)
    (hF : ContMDiff IM IY ∞ F) (hμ : μ ≠ 0) (hδ : 0 ≤ δ) :
    ContDiffAt ℝ k (defectError e a d H F W.field μ) z ∧
    δ ^ k * ‖iteratedFDeriv ℝ k (defectError e a d H F W.field μ) z‖ ≤ fee * (‖a‖ * ‖d‖) := by
  classical
  let meanErr := fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F W.mean) y -
      ∑ j, (q.carrier j y * q.principal j y).re
  let err := fun j y ↦ W.wavelength j * (q.carrier j y * q.transport j y).re
  let Y' := defectError e a d H F W.field μ
  have ident : EqOn Y' (meanErr - ∑ j, err j) q.window := by
    intro y hy
    let u := inverseChartTangent e y a
    let w := inverseChartTangent e y d
    have h := (finite_real_packet_strain Finset.univ F W.mean W.realField W.imagField
      hF W.meanSmooth (fun j _ ↦ W.realSmooth j) (e.symm y) u w hμ W.wavelength
      (fun j ↦ q.carrier j y) (fun j ↦ q.principal j y) (fun j ↦ q.transport j y)
      (fun j _ ↦ q.nonzero j y hy) (fun j _ ↦ q.demodulated y hy j)).2
    change Y' y = meanErr y - (∑ j, err j) y
    rw [Finset.sum_apply]
    change H (e.symm y) u w - linearStrain (I := IM) μ F W.field (e.symm y) u w =
      H (e.symm y) u w - linearStrain (I := IM) μ F W.mean (e.symm y) u w -
        (∑ j, (q.carrier j y * q.principal j y).re) -
        ∑ j, W.wavelength j * (q.carrier j y * q.transport j y).re
    rw [show linearStrain (I := IM) μ F W.field (e.symm y) u w = _ from h]
    ring
  have reg : ContDiffWithinAt ℝ k (∑ j, err j) q.window z := by
    rw [show (∑ j, err j) = (fun y ↦ ∑ j, err j y) by funext y; rw [Finset.sum_apply]]
    exact ContDiffWithinAt.sum (s := Finset.univ) (f := err) (fun j _ ↦ q.transportRegular j)
  refine ⟨((q.meanRegular.sub reg).congr_of_mem (fun _ hy ↦ ident hy) q.mem).contDiffAt
    (q.isOpen.mem_nhds q.mem), ?_⟩
  change δ ^ k * ‖iteratedFDeriv ℝ k Y' z‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen k q.isOpen q.mem,
    ident.iteratedFDerivWithin (𝕜 := ℝ) k q.mem,
    iteratedFDerivWithin_sub_apply q.meanRegular reg q.isOpen.uniqueDiffOn q.mem,
    iteratedFDerivWithin_sum_apply q.isOpen.uniqueDiffOn q.mem (fun j _ ↦ q.transportRegular j)]
  refine le_trans ?_ q.total
  calc
    _ ≤ δ ^ k * (‖iteratedFDerivWithin ℝ k meanErr q.window z‖ +
        ∑ j, ‖iteratedFDerivWithin ℝ k (err j) q.window z‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
        (pow_nonneg hδ _)
    _ ≤ _ := by
      rw [mul_add, Finset.mul_sum]
      exact add_le_add q.meanBound (Finset.sum_le_sum fun j _ ↦ q.transportBound j)

private structure TightQuadResponse (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ)
    (δ h σ K L loss : ℝ) (F : M → Y) (H : Tensor) (W : QuarticWeight n M) : Prop where
  move : NativePacketBound e z (m + 2) δ W.field (tightQuadBudget K h δ loss / h)
  defect : ∀ k ≤ m, ∀ a d : X, ContDiffAt ℝ k (defectError e a d H F W.field σ) z ∧
    δ ^ k * ‖iteratedFDeriv ℝ k (defectError e a d H F W.field σ) z‖ ≤
      (tightQuadEnergy L h / h) * (‖a‖ * ‖d‖)

private theorem extract_tight_quad {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ h σ K L loss : ℝ} {F : M → Y} {H : Tensor} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target)
    (dp : 0 < δ) (hp : 0 < h) (sn : σ ≠ 0) (hF : ContMDiff IM IY ∞ F)
    (q : TightWeightPrices 1 H W F e z m (Real.sqrt h) σ h δ K L loss) :
    TightQuadResponse e z m δ h σ K L loss F H W := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound 1 e he z hz (m + 2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have fee : q.meanPrice + ∑ j, q.packetPrice j ≤ tightQuadBudget K h δ loss / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have deg := q.degree
    change |Real.sqrt h| ^ 2 * (q.meanPrice + ∑ j, q.packetPrice j) ≤
      K * (h ^ ((((1 : ℕ) : ℝ) + 1) / 2 - loss) * δ ^ (-3 * ((1 : ℕ) : ℝ) / 2)) at deg
    rw [Nat.cast_one, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.le,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one] at deg
    exact deg
  refine ⟨⟨bound.1.trans fee, ?_⟩, ?_⟩
  · intro j hj
    have d := bound.2.2 j hj
    rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz] at d
    exact d.trans fee
  intro k hk a d
  obtain ⟨data⟩ := q.slot k hk a d
  have got := slot_defect_jet' data hF sn dp.le
  have cap : q.errorPrice k ≤ tightQuadEnergy L h / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have err := q.error k hk
    change |Real.sqrt h| ^ 2 * q.errorPrice k ≤ tightQuadEnergy L h at err
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.le] at err
  exact ⟨got.1, got.2.trans (mul_le_mul_of_nonneg_right cap (by positivity))⟩

private theorem cubic_moves' {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ s q : ℝ} {Up Um : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (hs : 0 < s) (dp : 0 < δ)
    (a : NativePacketBound e z m δ Up.field q)
    (b : NativePacketBound e z m δ Um.field q) :
    NativePacketBound e z m δ (cubicAnswer s Up Um).field (cubicPrice s q) := by
  constructor
  · change ‖cubicProject s (Up.field (e.symm z)) (Um.field (e.symm z))‖ ≤ _
    simpa only [one_mul] using cubic_norm_bound' (Up := Up.field (e.symm z))
      (Um := Um.field (e.symm z)) hs (zero_le_one : (0 : ℝ) ≤ 1)
      ((one_mul _).le.trans a.1) ((one_mul _).le.trans b.1)
  intro j hj
  let f := fun (P : QuarticWeight n M) ↦ P.field ∘ (e.symm : X → M)
  have reg (P : QuarticWeight n M) : ContDiffAt ℝ (j + 1 : ℕ) (f P) z :=
    ((((weight_smooth P).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have pay (P : QuarticWeight n M) (p : NativePacketBound e z m δ P.field q) :
      δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f P) z‖ ≤ q := by
    rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
    exact p.2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  exact (cubic_jet' hs (pow_nonneg dp.le j) (reg Up) (reg Um) (pay Up a) (pay Um b)).2

private theorem quartic_five_moves' {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ t q : ℝ} {B Up Um Vp Vm : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (ht : 0 < t) (dp : 0 < δ)
    (hB : NativePacketBound e z m δ B.field q)
    (hUp : NativePacketBound e z m δ Up.field q)
    (hUm : NativePacketBound e z m δ Um.field q)
    (hVp : NativePacketBound e z m δ Vp.field q)
    (hVm : NativePacketBound e z m δ Vm.field q) :
    NativePacketBound e z m δ (quarticFiveAnswer t B Up Um Vp Vm).field (quarticFivePrice t q) := by
  constructor
  · change ‖quarticFiveProject t (B.field (e.symm z)) (Up.field (e.symm z)) (Um.field (e.symm z))
      (Vp.field (e.symm z)) (Vm.field (e.symm z))‖ ≤ _
    simpa only [one_mul] using quartic_five_norm_bound'
      (B := B.field (e.symm z)) (Up := Up.field (e.symm z)) (Um := Um.field (e.symm z))
      (Vp := Vp.field (e.symm z)) (Vm := Vm.field (e.symm z)) ht (zero_le_one : (0 : ℝ) ≤ 1)
      ((one_mul _).le.trans hB.1) ((one_mul _).le.trans hUp.1) ((one_mul _).le.trans hUm.1)
      ((one_mul _).le.trans hVp.1) ((one_mul _).le.trans hVm.1)
  intro j hj
  let f := fun (P : QuarticWeight n M) ↦ P.field ∘ (e.symm : X → M)
  have reg (P : QuarticWeight n M) : ContDiffAt ℝ (j + 1 : ℕ) (f P) z :=
    ((((weight_smooth P).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have pay (P : QuarticWeight n M) (p : NativePacketBound e z m δ P.field q) :
      δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f P) z‖ ≤ q := by
    rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
    exact p.2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  exact (quartic_five_jet' ht (pow_nonneg dp.le j)
    (reg B) (reg Up) (reg Um) (reg Vp) (reg Vm)
    (pay B hB) (pay Up hUp) (pay Um hUm) (pay Vp hVp) (pay Vm hVm)).2

private theorem tight_cubic_solve_of_prices
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ K L loss₁ : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hL : 0 ≤ L) (fit : h ≤ tightShift h δ)
    {A B Up Um : QuarticWeight n M}
    (up : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1
        (quadSource «D» (cubicPlus (2 * Real.sqrt (tightShift h δ)) A B))
        Up F (chart b) z m (Real.sqrt h) σ h δ K L loss₁))
    (um : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1
        (quadSource «D» (cubicMinus (2 * Real.sqrt (tightShift h δ)) A B))
        Um F (chart b) z m (Real.sqrt h) σ h δ K L loss₁)) :
    TightComponentSolve chart obs 2 (quarticThirdForcing A B) F m (Real.sqrt h) σ h δ
      (K / 2) (L / 2) (loss₁ + 1 / 160)
      {cubicWeight (2 * Real.sqrt (tightShift h δ)) Up Um} := by
  let s := 2 * Real.sqrt (tightShift h δ)
  have hs : 0 < s := mul_pos two_pos (Real.sqrt_pos.2 (tightShift_pos hp dp))
  obtain ⟨movement, accuracy⟩ := tight_cubic_charges (K := K) (loss₁ := loss₁) hp dp hL fit
  let P := cubicAnswer s Up Um
  let fee := cubicPrice s (tightQuadBudget K h δ loss₁ / h)
  let err := cubicPrice s (tightQuadEnergy L h / h)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun j ↦ Fin.elim0 j, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ ↦ fee,
      fun _ _ _ ↦ 0, fun _ _ _ ↦ err, fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  refine ⟨0, data, {P}, fun _ j ↦ {modes j}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro Z ⟨P', hP, V', _, eq⟩
    have eP : P' = P := hP
    subst P'
    have eV : V' = modes := funext fun j ↦ Fin.elim0 j
    subst V'
    exact eq
  · intro b z _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact movement
  · intro b z _ k _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact accuracy
  · intro b z hz
    have inside : z ∈ (chart b).target := hobs b hz
    have ru := extract_tight_quad (hchart b) inside dp hp sn hF (up b z hz).some
    have rv := extract_tight_quad (hchart b) inside dp hp sn hF (um b z hz).some
    refine ⟨cubic_moves' (hchart b) inside hs dp ru.move rv.move, ?_⟩
    intro k hk a d
    have r1 := ru.defect k hk a d
    have r2 := rv.defect k hk a d
    have total := cubic_jet' hs (pow_nonneg dp.le k) r1.1 r2.1 r1.2 r2.2
    rw [← cubic_error_eq hs.ne' «D» A B Up Um] at total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change Nonempty (QuarticComponentJet
      (defectError (chart b) a d (quarticThirdForcing A B) F P.field σ) z k δ
      (err * (‖a‖ * ‖d‖)))
    refine ⟨⟨univ, isOpen_univ, mem_univ z, total.1.contDiffWithinAt, ?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    exact total.2.trans (le_of_eq (by unfold err cubicPrice; ring))
  · intro _ _ _ j
    exact Fin.elim0 j

private theorem tight_quartic_five_solve_of_prices
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ w K L : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hw : 0 < w) (fitw : w ≤ δ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (fit : h ≤ tightShift h δ)
    {A B C Up Um Vp Vm : QuarticWeight n M}
    (bP : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1 (quadSource «D» A.field) B F (chart b) z m
        (Real.sqrt h) σ h δ K L (1 / 80)))
    (upP : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1
        (quadSource «D» (cubicPlus (2 * Real.sqrt (tightShift h δ)) A B))
        Up F (chart b) z m (Real.sqrt h) σ h δ K L (1 / 80)))
    (umP : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1
        (quadSource «D» (cubicMinus (2 * Real.sqrt (tightShift h δ)) A B))
        Um F (chart b) z m (Real.sqrt h) σ h δ K L (1 / 80)))
    (vpP : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1
        (quadSource «D» (cubicPlus (2 * tightShift h δ) A C))
        Vp F (chart b) z m (Real.sqrt h) σ h δ K L (1 / 80)))
    (vmP : ∀ b, ∀ z ∈ obs b,
      Nonempty (TightWeightPrices 1
        (quadSource «D» (cubicMinus (2 * tightShift h δ) A C))
        Vm F (chart b) z m (Real.sqrt h) σ h δ K L (1 / 80))) :
    QuarticComponentSolve chart obs 3 (quarticFourthForcing A B C) F m (Real.sqrt h) σ h w
      K L {quarticFiveWeight (tightShift h δ) B Up Um Vp Vm} := by
  let t := tightShift h δ
  have ht : 0 < t := tightShift_pos hp dp
  obtain ⟨movement, accuracy⟩ := tight_quartic_five_charges (K := K) (loss₂ := 1 / 80) hp dp hL fit
  have movement' : |Real.sqrt h| ^ 4 * quarticFivePrice t (tightQuadBudget K h δ (1 / 80) / h) ≤
      K * (h ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (3 : ℝ) / 2)) := by
    simpa only [show (1 / 80 : ℝ) + 1 / 80 = 1 / 40 by norm_num] using movement
  let P := quarticFiveAnswer t B Up Um Vp Vm
  let fee := quarticFivePrice t (tightQuadBudget K h δ (1 / 80) / h)
  let err := quarticFivePrice t (tightQuadEnergy L h / h)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun j ↦ Fin.elim0 j, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ ↦ fee,
      fun _ _ _ ↦ 0, fun _ _ _ ↦ err, fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  refine ⟨0, data, {P}, fun _ j ↦ {modes j}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro Z ⟨P', hP, V', _, eq⟩
    have eP : P' = P := hP
    subst P'
    have eV : V' = modes := funext fun j ↦ Fin.elim0 j
    subst V'
    exact eq
  · intro b z _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have grow : δ ^ (-3 * (3 : ℝ) / 2) ≤ w ^ (-3 * (3 : ℝ) / 2) := by
      rw [show (-3 * (3 : ℝ) / 2) = -(9 / 2 : ℝ) by norm_num, Real.rpow_neg hw.le,
        Real.rpow_neg dp.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fitw (by norm_num))
    exact movement'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg hp.le _)) hK)
  · intro b z _ k _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact accuracy
  · intro b z hz
    have inside : z ∈ (chart b).target := hobs b hz
    have rB := extract_tight_quad (hchart b) inside dp hp sn hF (bP b z hz).some
    have rUp := extract_tight_quad (hchart b) inside dp hp sn hF (upP b z hz).some
    have rUm := extract_tight_quad (hchart b) inside dp hp sn hF (umP b z hz).some
    have rVp := extract_tight_quad (hchart b) inside dp hp sn hF (vpP b z hz).some
    have rVm := extract_tight_quad (hchart b) inside dp hp sn hF (vmP b z hz).some
    have cap := quartic_five_moves' (hchart b) inside ht dp
      rB.move rUp.move rUm.move rVp.move rVm.move
    refine ⟨⟨cap.1, fun j hj ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fitw j) (norm_nonneg _)).trans
        (cap.2 j hj)⟩, ?_⟩
    intro k hk a d
    have dB := rB.defect k hk a d
    have dUp := rUp.defect k hk a d
    have dUm := rUm.defect k hk a d
    have dVp := rVp.defect k hk a d
    have dVm := rVm.defect k hk a d
    have total := quartic_five_jet' ht (pow_nonneg dp.le k)
      dB.1 dUp.1 dUm.1 dVp.1 dVm.1 dB.2 dUp.2 dUm.2 dVp.2 dVm.2
    rw [← quartic_five_error_eq ht «D» A B C Up Um Vp Vm] at total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change Nonempty (QuarticComponentJet
      (defectError (chart b) a d (quarticFourthForcing A B C) F P.field σ) z k w
      (err * (‖a‖ * ‖d‖)))
    refine ⟨⟨univ, isOpen_univ, mem_univ z, total.1.contDiffWithinAt, ?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fitw k) (norm_nonneg _)).trans
      (total.2.trans (le_of_eq (by unfold err quarticFivePrice; ring)))
  · intro _ _ _ j
    exact Fin.elim0 j

/-- Tight two-tier five-point elimination:
- Calls 1–3 (`B`, `Up`, `Um`) at movement loss `1/160` and price `(K, L)` produce `C` (`count = 0`)
  at movement loss `1/80` and price `(K / 2, L / 2)`.
- Calls 4–5 (`Vp`, `Vm` for `A ± 2 * tightShift h δ • C`) at movement loss `1/80` and price `(K, L)`
  produce `T` (`count = 0`) satisfying standard `QuarticComponentSolve 3` (`loss = 1/40`) at exact
  price `(K, L)` and any outgoing width `0 < w ≤ δ`. -/
theorem tight_five_point_of_two_tier_responses
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ w K L : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (h1 : h ≤ 1) (dp : 0 < δ) (hw : 0 < w) (fitw : w ≤ δ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (fit : h ≤ tightShift h δ)
    (A B Up Um : QuarticWeight n M)
    (hB : TightComponentSolve chart obs 1 (quarticSecondForcing «D» A) F m
      (Real.sqrt h) σ h δ K L (1 / 160) {B})
    (hUp : TightComponentSolve chart obs 1
      (quadSource «D» (cubicPlus (2 * Real.sqrt (tightShift h δ)) A B)) F m
      (Real.sqrt h) σ h δ K L (1 / 160) {Up})
    (hUm : TightComponentSolve chart obs 1
      (quadSource «D» (cubicMinus (2 * Real.sqrt (tightShift h δ)) A B)) F m
      (Real.sqrt h) σ h δ K L (1 / 160) {Um})
    (hVp : TightComponentSolve chart obs 1
      (quadSource «D» (cubicPlus (2 * tightShift h δ) A
        (cubicWeight (2 * Real.sqrt (tightShift h δ)) Up Um))) F m
      (Real.sqrt h) σ h δ K L (1 / 80) univ)
    (hVm : TightComponentSolve chart obs 1
      (quadSource «D» (cubicMinus (2 * tightShift h δ) A
        (cubicWeight (2 * Real.sqrt (tightShift h δ)) Up Um))) F m
      (Real.sqrt h) σ h δ K L (1 / 80) univ) :
    let C := cubicWeight (2 * Real.sqrt (tightShift h δ)) Up Um
    TightComponentSolve chart obs 2 (quarticThirdForcing A B) F m
      (Real.sqrt h) σ h δ (K / 2) (L / 2) (1 / 80) {C} ∧
    ∃ T : QuarticWeight n M, T.count = 0 ∧
      QuarticComponentSolve chart obs 3 (quarticFourthForcing A B C) F m
        (Real.sqrt h) σ h w K L {T} := by
  intro C
  obtain ⟨B', eB, bP⟩ := TightComponentSolve.exists_weight hB
  obtain ⟨Up', eUp, upP⟩ := TightComponentSolve.exists_weight hUp
  obtain ⟨Um', eUm, umP⟩ := TightComponentSolve.exists_weight hUm
  have hBeq : B' = B := eB
  have hUpeq : Up' = Up := eUp
  have hUmeq : Um' = Um := eUm
  subst B' Up' Um'
  obtain ⟨Vp, _, vpP⟩ := TightComponentSolve.exists_weight hVp
  obtain ⟨Vm, _, vmP⟩ := TightComponentSolve.exists_weight hVm
  have hC := tight_cubic_solve_of_prices hchart hobs hF sn hp dp hL fit upP umP
  rw [show (1 / 160 : ℝ) + 1 / 160 = 1 / 80 by norm_num] at hC
  have h160le80 : (1 / 160 : ℝ) ≤ 1 / 80 := by norm_num
  refine ⟨hC, quarticFiveWeight (tightShift h δ) B Up Um Vp Vm, rfl,
    tight_quartic_five_solve_of_prices hchart hobs hF sn hp dp hw fitw hK hL fit
      (fun b z hz ↦ ⟨(bP b z hz).some.weakenLoss hp h1 dp.le hK h160le80⟩)
      (fun b z hz ↦ ⟨(upP b z hz).some.weakenLoss hp h1 dp.le hK h160le80⟩)
      (fun b z hz ↦ ⟨(umP b z hz).some.weakenLoss hp h1 dp.le hK h160le80⟩)
      vpP vmP⟩

end TightManifoldPolarization

/-! ## Section 4: Pure-constant native shifts and discounted `MixedStageInput` bridge -/

section SiteDiscountedCollapse

variable {n : ℕ} {M : Type u} {idx : Type v} {κ : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [Fintype idx] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

omit [Fintype idx] [DecidableEq κ] in
/-- Every `MixedPhysicalSite` automatically satisfies `L.amplitude ≤ tightShift L.amplitude L.δ`
since `1/80 + 3 * L.exponent ≤ 1/80 + 3/100 = 17/400 ≤ 1`. -/
theorem site_amplitude_le_tightShift (L : Site) : L.amplitude ≤ tightShift L.amplitude L.δ := by
  unfold tightShift
  change L.amplitude ≤ L.amplitude ^ (1 / 80 : ℝ) * (L.amplitude ^ L.exponent) ^ 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul L.positive.le, ← Real.rpow_add L.positive]
  exact (Real.rpow_one L.amplitude).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge L.positive L.small
      (by norm_num; linarith only [L.exponent_small]))

private theorem price_tight_scaled_weight {e : OpenPartialHomeomorph M X} {z : X}
    {m : ℕ} {i : Fin 4} {h δ μ K L α a γ : ℝ} {H : Tensor} {F : M → Y} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target)
    (hp : 0 < h) (dp : 0 < δ) (hα : 0 ≤ α)
    (q : TightWeightPrices i H W F e z m (Real.sqrt h) μ h δ K L ((i.val : ℝ) * γ))
    (fit : |a| ≤ α * (Real.sqrt (h ^ (2 * γ) * δ ^ 3)) ^ i.val) :
    NativePacketBound e z (m + 2) δ (a • W.field) (α * K) := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound i e he z hz (m + 2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have price := tight_shift_const_fee hp dp hα ((norm_nonneg _).trans bound.1) q.degree fit
  constructor
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left bound.1 (abs_nonneg _)).trans price
  intro j hj
  have pay := bound.2.2 j hj
  rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz,
    iteratedFDerivWithin_of_isOpen _ e.open_target hz] at pay
  have reg : ContDiffAt ℝ (j + 1 : ℕ) (W.field ∘ (e.symm : X → M)) z :=
    ((((weight_smooth W).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (a • (W.field ∘ (e.symm : X → M))) e.target z‖ ≤ _
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz, iteratedFDeriv_const_smul_apply reg,
    norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left pay (abs_nonneg _)).trans price

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem native_add_bound' {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ}
    (dp : 0 < δ) {f g : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    {K T : ℝ} (a : NativePacketBound e z m δ f K) (b : NativePacketBound e z m δ g T) :
    NativePacketBound e z m δ (f + g) (K + T) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add a.1 b.1), ?_⟩
  intro j hj
  have regular (u : M → Y) (hu : ContMDiff IM IY ∞ u) : ContDiffWithinAt ℝ (j + 1 : ℕ)
      (u ∘ (e.symm : X → M)) e.target z :=
    (((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
      (by simp))
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ K + T
  rw [iteratedFDerivWithin_add_apply (regular f hf) (regular g hg) e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg dp.le _)).trans
    (by rw [mul_add]; exact add_le_add (a.2 j hj) (b.2 j hj))

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem native_enlarge' {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {δ : ℝ}
    {f : M → Y} {P Q : ℝ} (bound : NativePacketBound e z m δ f P) (le : P ≤ Q) :
    NativePacketBound e z m δ f Q :=
  ⟨bound.1.trans le, fun j hj ↦ (bound.2 j hj).trans le⟩

omit [Fintype idx] [DecidableEq κ] in
/-- Pure-constant native jet bounds for `shiftMean U (c • W.field)` when `W` solves stage `i`
at movement loss `i * (1/160)` and `|c| ≤ α * (√(tightShift h δ))^i`:
leaves `wordPrice` and `MixedPrimaryCover` unchanged and adds ONLY the pure constant `α * K`
(zero `h^(-ε)` blowup!) to `meanPrice`. -/
theorem tight_shift_native_bounds {L : Site} {m : ℕ} {i : Fin 4} {H : Tensor}
    {K E α c : ℝ} (hα : 0 ≤ α)
    {U : Weight} {W : QuarticWeight n M}
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (solved : TightComponentSolve L.chart L.obs i H L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K E ((i.val : ℝ) * (1 / 160 : ℝ)) {W})
    (fit : |c| ≤ α * (Real.sqrt (tightShift L.amplitude L.δ)) ^ i.val) :
    ∃ P : (shiftMean U (c • W.field)
        (contMDiff_const_rescale _ (weight_smooth W) c)).Native L.chart L.obs (m + 2) L.δ,
      P.wordPrice = native.wordPrice ∧
      ∀ b z, P.meanPrice b z = native.meanPrice b z + α * K := by
  obtain ⟨W', hW', pW⟩ := TightComponentSolve.exists_weight solved
  have eqW : W' = W := hW'
  subst W'
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hfit : |c| ≤ α * (Real.sqrt (L.amplitude ^ (2 * (1 / 160 : ℝ)) * L.δ ^ 3)) ^ i.val := by
    simpa only [tightShift, show (2 : ℝ) * (1 / 160 : ℝ) = 1 / 80 by norm_num] using fit
  refine ⟨⟨fun b z ↦ native.meanPrice b z + α * K, native.wordPrice, ?_, native.both⟩,
    rfl, fun _ _ ↦ rfl⟩
  intro b z seen
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hz : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale seen
  have bw := price_tight_scaled_weight (γ := 1 / 160) he hz L.positive dp hα
    (pW b z seen).some hfit
  exact native_add_bound' he hz dp U.weight.meanSmooth
    (contMDiff_const_rescale _ (weight_smooth W) c) (native.mean b z seen) bw

section DiscountedStage

variable {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

/-- Discounted mode budget at the quadratic stage (`degree = 2`): replaces any raw `bill ≤ 5`
assumption with `bill * h^gain ≤ 1` and `reserve + gain ≤ targetLoss`. -/
def TightModeDiscount (L : Site) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth : ℕ) (rate loss gain targetLoss : ℝ) : Prop :=
  let bill := mixedChainPrices (q := q) j dual basis L R c m depth 2 rate
  c.cutLoss + (2 : ℝ) * loss + c.seedLoss + gain ≤ targetLoss ∧
  bill.1 * L.amplitude ^ gain ≤ 1 ∧
  bill.2 * L.amplitude ^ gain ≤ 1

/-- Pre-chosen amplitude cap (independent of the reached state!) guaranteeing
`TightModeDiscount` and `smallGain ≤ 1` for every `rate ≤ count` and `actual ≤ loss`. -/
theorem exists_tight_quadratic_discount_entry
    (ag : BufferedScalarAtlas idx n M) (windows : MixedPriceGeometry ag)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (count loss : ℝ≥0) {gain targetLoss : ℝ}
    (hgain : 0 < gain) (hgap : 0 < c.gap)
    (reserve : c.cutLoss + (2 : ℝ) * (loss : ℝ) + c.seedLoss + gain ≤ targetLoss) :
    ∃ entry : ℝ, 0 < entry ∧ entry < 1 ∧
      ∀ L : Site, L.atlas = ag → L.window = windows.window →
        L.amplitude ≤ entry → ∀ rate actual : ℝ≥0, rate ≤ count → actual ≤ loss →
        TightModeDiscount (q := q) j dual basis L R c m depth rate actual gain targetLoss ∧
        (mixedUnitFees (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth).1 *
          ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1 := by
  let bill := earlyMixedPrice (κ := κ) (q := q) j dual basis ag windows R c m depth 2 count
  let unit := mixedUnitFees (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
  let K := max bill.1 bill.2
  let invPrice := unit.1 * (c.determinant : ℝ)
  have hK : 0 ≤ K :=
    (earlyMixedPrice_nonneg (κ := κ) (q := q) j dual basis ag windows R c m depth
      2 count.property).1.trans (le_max_left _ _)
  have hinv : 0 ≤ invPrice := mul_nonneg
    (zero_le_one.trans (mixedUnitFees_spec (κ := κ) («ι» := idx) (q := q) (M := M)
      j dual basis R m depth).1) c.determinant.property
  have hM := fixedSourceThreshold_spec hK hgain zero_lt_one
  have hI := fixedSourceThreshold_spec hinv hgap zero_lt_one
  refine ⟨min (fixedSourceThreshold K gain 1) (fixedSourceThreshold invPrice c.gap 1),
    lt_min hM.1 hI.1, (min_le_left _ _).trans_lt hM.2.1, ?_⟩
  intro L hA hW small rate actual hrate hloss
  have both := le_min_iff.mp small
  have hres : c.cutLoss + (2 : ℝ) * (actual : ℝ) + c.seedLoss + gain ≤ targetLoss := by
    have hact : (actual : ℝ) ≤ (loss : ℝ) := hloss
    linarith only [hact, reserve]
  have hmono := mixedChainPrices_mono_primaryCount (q := q) j dual basis L R c m depth 2 hrate
  have heq : mixedChainPrices (q := q) j dual basis L R c m depth 2 count = bill :=
    mixedChainPrices_eq_early (q := q) j dual basis ag windows L hA hW R c m depth 2 count
  have hle1 : (mixedChainPrices (q := q) j dual basis L R c m depth 2 rate).1 ≤ K :=
    hmono.1.trans ((congrArg Prod.fst heq).le.trans (le_max_left _ _))
  have hle2 : (mixedChainPrices (q := q) j dual basis L R c m depth 2 rate).2 ≤ K :=
    hmono.2.trans ((congrArg Prod.snd heq).le.trans (le_max_right _ _))
  have pay {x a cap : ℝ} (hcap : 0 ≤ cap) (ha : 0 < a)
      (hsmall : L.amplitude ≤ fixedSourceThreshold cap a 1) (hx : x ≤ cap) :
      x * L.amplitude ^ a ≤ 1 := by
    have p := (fixedSourceThreshold_spec hcap ha zero_lt_one).2.2 L.amplitude 1
      L.positive hsmall zero_lt_one le_rfl 1 le_rfl cap hcap le_rfl
    rw [one_mul, pow_one, mul_comm] at p
    exact (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg L.positive.le a)).trans p
  refine ⟨⟨hres, pay hK hgain both.1 hle1, pay hK hgain both.1 hle2⟩, ?_⟩
  rw [← mul_assoc]
  exact pay hinv hgap both.2 le_rfl

/-- Convert a discounted quadratic (`i = 0`) `MixedStageInput` with a tight mean bound at
`targetLoss ≤ 1/40` into a `TightComponentSolve` at price `(c.meanMovement + 1, c.meanError + 1)`
and movement loss `targetLoss` — with NO raw `mixedChainPrices ≤ 5` assumption. -/
theorem tightComponentSolve_of_discounted_mixed_stage
    {L : Site} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
    {V : Weight} {cover : MixedPrimaryCover L V} {gain targetLoss : ℝ}
    (S₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R c m depth V V V 0 cover)
    (paid : TightModeDiscount (q := q) j dual basis L R c m depth cover.countRate cover.loss
      gain targetLoss)
    (targetLe : targetLoss ≤ 1 / 40)
    (tightMean : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude) ^ 2 * S₀.meanValue b z ≤
        (c.meanMovement : ℝ) * (L.amplitude ^ (1 - targetLoss) * L.δ ^ (-3 / 2 : ℝ))) :
    TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand V.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1) targetLoss
      {(S₀.output j dual basis).weight} := by
  obtain ⟨hres, hdisc1, hdisc2⟩ := paid
  let fees := mixedUnitFees (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
  let «D» := S₀.data j dual basis
  let H := quarticSecondForcing L.demand V.weight
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j dual basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H
    L.scale L.reference L.smooth L.slope L.δ m P (S₀.paidMean j dual basis)
  have sums (b : idx) (z : X) (hz : z ∈ L.obs b) (k : ℕ) (hk : k ≤ m) := by
    have spec := mixedUnitFees_spec (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
    have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ fees.2 := spec.2.1
    have hT : 0 ≤ L.transition m :=
      zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
    have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
      dsimp only [mixedMovementPrice, packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
      dsimp only [mixedLastPrice, packetTransportPrice]; positivity
    have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv
      spec.1 K₀ c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le)
      S₀.band S₀.meanValue S₀.meanError b z
    let B := (c.cut : ℝ) * (1 + 2 * (cover.countRate : ℝ)) ^ 2 * c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a + x) * L.amplitude ^ gain ≤ 1) :
        x * L.amplitude ^ gain ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg L.positive.le _)).trans hf
    have hseed := S₀.seedSum j dual basis b z hz (fun no ↦ by omega) (fun no ↦ by omega)
    have hres' : c.cutLoss + (((0 : Fin 3).val + 2 : ℕ) : ℝ) * (cover.loss : ℝ) + c.seedLoss +
        gain ≤ targetLoss := by
      simpa only [Fin.val_zero, zero_add, Nat.cast_ofNat] using hres
    exact tight_discounted_mode_sums (L := depth) L.positive L.small
      nonnegM nonnegE hres' targetLe S₀.depthGain
      (discounted _ _ c.meanMovement.property hdisc1)
      (discounted _ _ c.meanError.property hdisc2)
      hseed bound.1 (bound.2 k hk)
  refine ⟨S₀.count, «D», {P}, fun _ a ↦ {modes a}, ?_, ?_, ?_, ⟨P, rfl, physicalMean⟩, ?_⟩
  · rintro W ⟨P', hp, V', hv', eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv' a
    subst P' V'
    exact eq
  · intro b z hz
    change |Real.sqrt L.amplitude| ^ 2 * («D».meanValue b z + ∑ a, «D».packetValue b z a) ≤
      ((c.meanMovement : ℝ) + 1) *
        (L.amplitude ^ ((((1 : ℕ) : ℝ) + 1) / 2 - targetLoss) * L.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2))
    rw [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (tightMean b z hz) (sums b z hz 0 (Nat.zero_le m)).1).trans_eq
      (add_mul _ _ _).symm
  · intro b z hz k hk
    change |Real.sqrt L.amplitude| ^ 2 * («D».meanError b z k + ∑ a, «D».packetError b z k a) ≤
      ((c.meanError : ℝ) + 1) * L.amplitude ^ (2 + 1 / 8 : ℝ)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk) (sums b z hz k hk).2).trans_eq
      (add_mul _ _ _).symm
  · intro _ _ _ a
    exact ⟨modes a, rfl, (S₀.paidModes j dual basis a).1⟩

/-! ## Section 5: Grand Round-2 collapse endpoints -/

omit [Fintype idx] [DecidableEq κ] [T2Space M] in
private theorem feedbackComponents_of_four_solves'
    {L : Site} {m : ℕ} {K fee : Fin 4 → ℝ≥0} (W : Fin 4 → QuarticWeight n M)
    (solved : ∀ i, QuarticComponentSolve L.chart L.obs i
      ((QuarticPacketFamily.ofWeights W).forcing L.demand i) L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ (K i) (fee i) {W i}) :
    ∃ parts : FeedbackComponentWeights L m K fee, parts.weights = W := by
  classical
  choose count «D» means modes singleton movement comparison first modesReady using solved
  choose meansChosen inMean meanReady using first
  choose modesChosen inModes modeReady using fun i ↦ modesReady i (meansChosen i) (inMean i) (meanReady i)
  have exactWeights :
      (fun i ↦ QuarticWeight.fromComponents («D» i).wavelength (meansChosen i) (modesChosen i)) = W :=
    funext fun i ↦ singleton i ⟨meansChosen i, inMean i, modesChosen i, inModes i, rfl⟩
  refine ⟨{ count := count, data := «D», mean := meansChosen, modes := modesChosen,
            meanReady := ?_, modeReady := modeReady,
            movement := movement, comparison := comparison }, exactWeights⟩
  intro i
  change («D» i).MeanReady L.chart L.obs ((QuarticPacketFamily.ofWeights
    (fun t ↦ QuarticWeight.fromComponents («D» t).wavelength (meansChosen t) (modesChosen t))).forcing
      L.demand i) L.reference L.σ L.δ m (meansChosen i)
  rw [exactWeights]
  exact meanReady i

/-- Existence of one discounted tight quadratic (`i = 0`) `MixedStageInput` at `(V, cover)` with
`meanMovement ≤ 4`, `meanError ≤ 4`, `reserve ≤ 1/320`, discounted bills `bill * h^(1/320) ≤ 1`,
and tight mean movement at loss `1/160` — with NO raw `prices ≤ 5` assumption. -/
def HasDiscountedTightQuadraticStage (L : Site) (m : ℕ) (V : Weight)
    (cover : MixedPrimaryCover L V) : Prop :=
  ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ),
    let bill := mixedChainPrices (q := q) j dual basis L R rate m d 2 cover.countRate
    (rate.meanMovement : ℝ) ≤ 4 ∧ (rate.meanError : ℝ) ≤ 4 ∧
    rate.cutLoss + (2 : ℝ) * (cover.loss : ℝ) + rate.seedLoss ≤ 1 / 320 ∧
    bill.1 * L.amplitude ^ (1 / 320 : ℝ) ≤ 1 ∧
    bill.2 * L.amplitude ^ (1 / 320 : ℝ) ≤ 1 ∧
    ∃ s₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R rate m d V V V 0 cover,
      ∀ b z, z ∈ L.obs b →
        (Real.sqrt L.amplitude) ^ 2 * s₀.meanValue b z ≤
          (rate.meanMovement : ℝ) *
            (L.amplitude ^ (1 - 1 / 160 : ℝ) * L.δ ^ (-3 / 2 : ℝ))

/-- Produce complete `FeedbackComponentWeights` on any `MixedPhysicalSite` from a primary `U`
and a SINGLE discounted quadratic (`i = 0`) `MixedStageInput` oracle on pure-constant (`+10`)
smooth mean shifts `shiftMean U W` (reserve `≤ 1/320`, discounted bill `bill * h^(1/320) ≤ 1`,
zero raw `prices ≤ 5`, zero `h^(-ε)` shift blowup). -/
theorem tight_five_point_feedback_components_of_discounted_oracle
    (L : Site) (m : ℕ) (U : Weight) (cover : MixedPrimaryCover L U)
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (first : QuarticComponentSolve L.chart L.obs 0 0 L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 1 1 {U.weight})
    (oracle : ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W),
      let V := shiftMean U W hW
      ∀ P : V.Native L.chart L.obs (m + 2) L.δ, P.wordPrice = native.wordPrice →
        (∀ b z, P.meanPrice b z = native.meanPrice b z + 10) →
        HasDiscountedTightQuadraticStage (Cut := Cut) (q := q) j dual basis L m V
          (shiftMeanCover cover W hW)) :
    ∃ parts : FeedbackComponentWeights L m (fun _ ↦ 5) (fun _ ↦ 5),
      parts.weights 0 = U.weight ∧ (parts.weights 2).count = 0 ∧ (parts.weights 3).count = 0 := by
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have ht : 0 < tightShift L.amplitude L.δ := tightShift_pos L.positive dp
  have hst : 0 < Real.sqrt (tightShift L.amplitude L.δ) := Real.sqrt_pos.2 ht
  have call (W : M → Y) (hW : ContMDiff IM IY ∞ W)
      (P : (shiftMean U W hW).Native L.chart L.obs (m + 2) L.δ)
      (hw : P.wordPrice = native.wordPrice)
      (hm : ∀ b z, P.meanPrice b z = native.meanPrice b z + 10) :
      ∃ Q : QuarticWeight n M,
        TightComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + W))
          L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 (1 / 160) {Q} := by
    obtain ⟨R, rate, d, hM, hE, hres, hb1, hb2, s₀, hmean⟩ := oracle W hW P hw hm
    have hdisc : TightModeDiscount (q := q) j dual basis L R rate m d
        (shiftMeanCover cover W hW).countRate (shiftMeanCover cover W hW).loss
        (1 / 320) (1 / 160) :=
      ⟨by linarith only [hres], hb1, hb2⟩
    have raw := tightComponentSolve_of_discounted_mixed_stage j dual basis s₀ hdisc
      (by norm_num) hmean
    have hsrc : quarticSecondForcing L.demand (shiftMean U W hW).weight =
        quadSource L.demand (U.weight.field + W) := by
      unfold quarticSecondForcing quadSource
      rw [shiftMean_field U W hW]
    rw [hsrc] at raw
    exact ⟨(s₀.output j dual basis).weight,
      raw.enlarge L.positive.le dp.le (by linarith only [hM]) (by linarith only [hE]) Subset.rfl⟩
  -- Call 1: W = 0 gives B at loss 1/160
  have hZero : ContMDiff IM IY ∞ (0 : M → Y) := contMDiff_const
  let P0 : (shiftMean U 0 hZero).Native L.chart L.obs (m + 2) L.δ :=
    { meanPrice := fun b z ↦ native.meanPrice b z + 10
      wordPrice := native.wordPrice
      mean := fun b z hz ↦ by
        change NativePacketBound (L.chart b) z (m + 2) L.δ (U.weight.mean + 0) _
        rw [add_zero]
        exact native_enlarge' (native.mean b z hz) (by linarith)
      both := native.both }
  obtain ⟨B, hBraw⟩ := call 0 hZero P0 rfl (fun _ _ ↦ rfl)
  have hB : TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 (1 / 160) {B} := by
    simpa only [quadSource, quarticSecondForcing, add_zero] using hBraw
  -- Calls 2 & 3: W = ± 2 √t • B (pure constant shift cost 2 * 5 = 10!)
  have callB (c : ℝ) (hc : |c| ≤ 2 * Real.sqrt (tightShift L.amplitude L.δ)) :
      ∃ Q : QuarticWeight n M,
        TightComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + c • B.field))
          L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 (1 / 160) {Q} := by
    have h160 : (((1 : Fin 4).val : ℝ) * (1 / 160 : ℝ)) = 1 / 160 := by
      rw [show (1 : Fin 4).val = 1 by decide]; norm_num
    have hB' : TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5
        (((1 : Fin 4).val : ℝ) * (1 / 160 : ℝ)) {B} := by
      rwa [h160]
    obtain ⟨P, hw, hm⟩ := tight_shift_native_bounds (i := 1) (α := 2) (by norm_num)
      native hB' (by change |c| ≤ 2 * Real.sqrt (tightShift L.amplitude L.δ) ^ (1 : ℕ); rwa [pow_one])
    exact call (c • B.field) (contMDiff_const_rescale _ (weight_smooth B) c) P hw
      (fun b z ↦ by simpa only [show (2 : ℝ) * 5 = 10 by norm_num] using hm b z)
  obtain ⟨Up, hUp⟩ := callB (2 * Real.sqrt (tightShift L.amplitude L.δ))
    (le_of_eq (abs_of_pos (by positivity)))
  obtain ⟨Um, hUm⟩ := callB (-(2 * Real.sqrt (tightShift L.amplitude L.δ)))
    (le_of_eq (by rw [abs_neg, abs_of_pos (by positivity)]))
  -- Stage 2: C at loss 1/80 and price (5/2, 5/2)
  let C := cubicWeight (2 * Real.sqrt (tightShift L.amplitude L.δ)) Up Um
  have hC : TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ (5 / 2) (5 / 2) (1 / 80) {C} := by
    obtain ⟨Up', eUp, upP⟩ := TightComponentSolve.exists_weight hUp
    obtain ⟨Um', eUm, umP⟩ := TightComponentSolve.exists_weight hUm
    have hUpeq : Up' = Up := eUp
    have hUmeq : Um' = Um := eUm
    subst Up' Um'
    have rawC := tight_cubic_solve_of_prices
      (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
      (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
      L.smooth (mul_ne_zero L.scale.property.ne' L.slope_ne) L.positive dp
      (by norm_num) (site_amplitude_le_tightShift L) upP umP
    simpa only [show (1 / 160 : ℝ) + 1 / 160 = 1 / 80 by norm_num] using rawC
  -- Calls 4 & 5: W = ± 2 t • C (pure constant shift cost 2 * (5/2) = 5 ≤ 10!)
  have callC (c : ℝ) (hc : |c| ≤ 2 * tightShift L.amplitude L.δ) :
      TightComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + c • C.field))
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 (1 / 80) univ := by
    have h80 : (((2 : Fin 4).val : ℝ) * (1 / 160 : ℝ)) = 1 / 80 := by
      rw [show (2 : Fin 4).val = 2 by decide]; norm_num
    have hC' : TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ (5 / 2) (5 / 2)
        (((2 : Fin 4).val : ℝ) * (1 / 160 : ℝ)) {C} := by
      rwa [h80]
    have hfit : |c| ≤ 2 * (Real.sqrt (tightShift L.amplitude L.δ)) ^ (2 : Fin 4).val := by
      change |c| ≤ 2 * (Real.sqrt (tightShift L.amplitude L.δ)) ^ (2 : ℕ)
      rwa [Real.sq_sqrt ht.le]
    obtain ⟨P, hw, hm⟩ := tight_shift_native_bounds (i := 2) (α := 2) (by norm_num) native hC' hfit
    let P' : (shiftMean U (c • C.field)
        (contMDiff_const_rescale _ (weight_smooth C) c)).Native L.chart L.obs (m + 2) L.δ :=
      { meanPrice := fun b z ↦ native.meanPrice b z + 10
        wordPrice := P.wordPrice
        mean := fun b z hz ↦ native_enlarge' (P.mean b z hz) (by rw [hm b z]; linarith)
        both := P.both }
    obtain ⟨V, hV⟩ := call (c • C.field) (contMDiff_const_rescale _ (weight_smooth C) c)
      P' hw (fun _ _ ↦ rfl)
    exact (hV.weakenLoss L.positive L.small dp.le (by norm_num) (by norm_num)).enlarge
      L.positive.le dp.le le_rfl le_rfl (subset_univ _)
  have hVp := callC (2 * tightShift L.amplitude L.δ) (le_of_eq (abs_of_pos (by positivity)))
  have hVm := callC (-(2 * tightShift L.amplitude L.δ))
    (le_of_eq (by rw [abs_neg, abs_of_pos (by positivity)]))
  -- Stage 3: T satisfies standard QuarticComponentSolve 3 at exact loss 1/40 and price 5!
  obtain ⟨_, T, hTcnt, hT⟩ := tight_five_point_of_two_tier_responses
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
    (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
    L.smooth (mul_ne_zero L.scale.property.ne' L.slope_ne) L.positive L.small dp dp le_rfl
    (by norm_num) (by norm_num) (site_amplitude_le_tightShift L) U.weight B Up Um hB hUp hUm hVp hVm
  let W : Fin 4 → QuarticWeight n M := ![U.weight, B, C, T]
  obtain ⟨parts, hW⟩ := feedbackComponents_of_four_solves' (K := fun _ ↦ 5) (fee := fun _ ↦ 5) W (by
    intro i
    fin_cases i
    · exact quarticComponentSolve_retain_field first le_rfl L.positive.le dp.le
        (by norm_num) (by norm_num) rfl
    · exact quarticComponentSolve_retain_field
        (hB.toStandard L.positive L.small dp.le (by norm_num) (by norm_num))
        le_rfl L.positive.le dp.le (by norm_num) (by norm_num) rfl
    · exact quarticComponentSolve_retain_field
        (hC.toStandard L.positive L.small dp.le (by norm_num) (by norm_num))
        le_rfl L.positive.le dp.le (by norm_num) (by norm_num) rfl
    · exact quarticComponentSolve_retain_field hT le_rfl L.positive.le dp.le
        (by norm_num) (by norm_num) rfl)
  refine ⟨parts, ?_, ?_, ?_⟩
  · rw [hW]; rfl
  · rw [hW]; rfl
  · rw [hW]; exact hTcnt

end DiscountedStage

section ReachedTightPacket

variable [T2Space M]
  {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s : ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

/-- Grand Round-2 collapse at a reached state: a primary `U` and a SINGLE discounted quadratic
(`i = 0`) `MixedStageInput` oracle on pure-constant (`+10`) smooth mean shifts `shiftMean U W`
(with `reserve ≤ 1/320`, `bill * h^(1/320) ≤ 1`, `meanMovement ≤ 4`, `meanError ≤ 4`, tight mean
at loss `1/160` — NO raw `prices ≤ 5` and ZERO `h^(-ε)` shift blowup!) yield
`PhysicalQuarticPacketSolve` at `blockExponent r / 8192`. -/
theorem tight_five_point_physical_packet_of_discounted_oracle
    {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    ∀ (U : Weight) (cover : MixedPrimaryCover L U) (native : U.Native L.chart L.obs (m + 2) L.δ),
      QuarticComponentSolve L.chart L.obs 0 0 L.reference m (Real.sqrt h) L.σ h L.δ 1 1 {U.weight} →
      (∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W),
        let V := shiftMean U W hW
        ∀ P : V.Native L.chart L.obs (m + 2) L.δ, P.wordPrice = native.wordPrice →
          (∀ b z, P.meanPrice b z = native.meanPrice b z + 10) →
          HasDiscountedTightQuadraticStage (Cut := Cut) (q := q) j dual basis L m V
            (shiftMeanCover cover W hW)) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h U cover native first oracle
  obtain ⟨parts, _⟩ := tight_five_point_feedback_components_of_discounted_oracle j dual basis L m
    U cover native first oracle
  let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have fitw : w ≤ L.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
      (by linarith only [sampling.fine_width])
  have dp : 0 < L.δ := hw.trans_le fitw
  refine ⟨QuarticPacketFamily.ofWeights parts.weights, ?_⟩
  intro b z hz
  change z ∈ L.obs b at hz
  refine ⟨quarticPacketPrices_of_weightPrices parts.weights L.demand L.reference (L.chart b) z
    (blocks.block r) m (Real.sqrt L.amplitude) L.σ L.amplitude w 16 16 (by norm_num)
    book.1 book.2 ?_⟩
  intro i
  have bill : QuarticWeightPrices i ((QuarticPacketFamily.ofWeights parts.weights).forcing L.demand i)
      (parts.weights i) L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 16 16 :=
    ((parts.prices i b z hz).some).enlarge L.positive.le dp.le
      (show ((5 : ℝ≥0) : ℝ) ≤ 16 by norm_num) (show ((5 : ℝ≥0) : ℝ) ≤ 16 by norm_num)
  have jet {k : ℕ} {a₁ b₁ : ℝ} (ha : 0 ≤ a₁) (paid : L.δ ^ k * a₁ ≤ b₁) : w ^ k * a₁ ≤ b₁ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fitw k) ha).trans paid
  have nat {f : M → Y} {b₁ : ℝ} (paid : NativePacketBound (L.chart b) z (m + 2) L.δ f b₁) :
      NativePacketBound (L.chart b) z (m + 2) w f b₁ :=
    ⟨paid.1, fun k hk ↦ jet (norm_nonneg _) (paid.2 k hk)⟩
  have fee : L.δ ^ (-3 * (i.val : ℝ) / 2) ≤ w ^ (-3 * (i.val : ℝ) / 2) := by
    rw [neg_mul, neg_div, Real.rpow_neg hw.le, Real.rpow_neg dp.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fitw (by positivity))
  refine ⟨bill.meanPrice, bill.packetPrice, bill.errorPrice, nat bill.mean,
    fun a ↦ nat (bill.packet a), ?_, bill.error, ?_⟩
  · exact bill.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fee (Real.rpow_nonneg L.positive.le _)) (by norm_num))
  · intro k hk a d
    obtain ⟨sl⟩ := bill.slot k hk a d
    exact ⟨⟨sl.window, sl.isOpen, sl.mem, sl.carrier, sl.principal, sl.transport,
      sl.nonzero, sl.demodulated, sl.meanFee, sl.transportFee, sl.meanRegular,
      sl.transportRegular, jet (norm_nonneg _) sl.meanBound,
      fun a' ↦ jet (norm_nonneg _) (sl.transportBound a'), sl.total⟩⟩

end ReachedTightPacket

end SiteDiscountedCollapse

end NeonTightCollapse
end CriticalEmbedding.Convergence
end
