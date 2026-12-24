import CriticalEmbedding.Feedback.Neon2MainStageOrders
import CriticalEmbedding.Feedback.Neon2MainBandCaps
import CriticalEmbedding.Feedback.Neon2MainBandExecution

/-!
# Auxiliary Helpers & Pre-State Geometric Ceilings (`Neon2MainStageClosureCore`)

Zero-blocker split of Section 1 (`Helpers`) from `Neon2MainStageClosure`, importing only
verified `Neon2MainStageOrders`, `Neon2MainBandCaps`, and `Neon2MainBandExecution` while
preserving the exact `CriticalEmbedding.Feedback.Neon2MainStageClosure` namespace and all
5 public signatures verbatim.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageClosure

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainStageOrders
open CriticalEmbedding.Feedback.Neon2MainBandExecution

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section Helpers

/-- At Stage 0 (`i = 0`), `mixedChartLift ... 0` depends ONLY on `site.demand` and `U`,
so the dummy auxiliary weights `(V₁, Z₁)` can be replaced by `(V₂, Z₂)` by pure `rfl`. -/
def materialGridMeanData_stage0_change_aux
    {n q : ℕ} {κ «ι» M BIdx F : Type*} {S : Type}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {β : Module.Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Module.Basis BIdx ℝ F}
    {site : MixedPhysicalSite κ «ι» n M} {phase : κ → M → ℝ} {wave : κ → ℝ}
    {r m : ℕ} {rawRates : Fin 3 → MixedInverseRates} {rawCost : NativeGridSeedCosts}
    {U V₁ Z₁ V₂ Z₂ : MixedPhysicalWeight κ n M}
    (md : MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V₁ Z₁ 0) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V₂ Z₂ 0 :=
  ⟨md.count, md.summands, md.value, md.error, md.movement, md.remaining, md.paidPosition, md.paidError, md.jets⟩

/-- Monotonicity of `PurchasedNormalRowBounds` in jet order `J₁ ≤ J₂` and radius `t₁ ≤ t₂`. -/
theorem purchasedNormalRowBounds_mono
    {n qFrame : ℕ} {M : Type*} {Vg : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ} {metric : Vg ≃L[ℝ] StrongDual ℝ Vg}
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {room : Set (E n)} {t₁ t₂ rowCost inverseCost : ℝ}
    (ht : t₁ ≤ t₂) (hB : PurchasedNormalRowBounds N metric J₂ room t₂ rowCost inverseCost) :
    PurchasedNormalRowBounds N metric J₁ room t₁ rowCost inverseCost := by
  refine ⟨fun z hz => ?_, fun v hv Z hZ => ?_⟩
  · have h1 := hB.1 z hz
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (by omega)⟩
  · have h2 := hB.2 v (hv.trans (by linarith only [ht])) Z hZ
    exact ⟨⟨h2.1.1, fun k hk x hx => h2.1.2 k (hk.trans hJ) x hx⟩,
      ⟨h2.2.1.1, fun k hk x hx => h2.2.1.2 k (hk.trans hJ) x hx⟩,
      ⟨h2.2.2.1, fun k hk x hx => h2.2.2.2 k (hk.trans hJ) x hx⟩⟩

/-- Monotonicity of `JointCoefficientPrice` in the fee upper bound `fee₁ ≤ fee₂`. -/
theorem jointCoefficientPrice_mono_fee
    {n h : ℕ} {M : Type*} {S : Type} {Hh : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart S h F e σ} {center : E n}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom laws bodies N center)
    {J : ℕ} {v : Pos} {Z : Set (E n)} {fee₁ fee₂ : ℝ} (hfee : fee₁ ≤ fee₂)
    (hP : P.JointCoefficientPrice J v Z fee₁) :
    P.JointCoefficientPrice J v Z fee₂ := by
  intro a size field same ix
  have h1 := hP a size field same ix
  exact ⟨h1.1.trans hfee, fun k hk x hx => (h1.2 k hk x hx).trans hfee⟩

/-- Dimension identity `Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n`
for all `n ≥ 1`. -/
theorem stressCoordinateModel_finrank_eq {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n := by
  have h1 : Module.finrank ℝ (StressCoordinateModel n) = (n + 1).choose 2 := finrank_euclideanSpace_fin
  have h2 : (n + 1).choose 2 = criticalDim n := by
    rw [Nat.choose_two_right, CriticalEmbedding.criticalDim, Nat.add_sub_cancel]
    have : (n + 1) * n = n * (n + 1) := mul_comm _ _
    rw [this]
  have h3 : n ≤ criticalDim n := by
    rw [CriticalEmbedding.criticalDim]
    have : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  omega

/-- Pure pre-state geometric amplitude ceiling `cap_geom < 1` simultaneously guaranteeing all
elementary scale, mesh, step-fit, Band-0 admissibility, and sub-ball separation inequalities. -/
theorem stage_geom_caps
    (n stage dv : ℕ) (c_exp : Pos) (atlasRad r c_sep_max : ℝ)
    (hRad : 0 < atlasRad) (_hr : 0 < r) :
    let par := twoBandStageAPar n stage dv c_exp
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ (cap : ℝ) →
        let e := blockExponent stage
        let t : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 640)
        let w₀ : ℝ := 33 * h ^ (e / 2 - e / 640) / 128
        let d₀ : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh e)⟩
        let d₁ : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
        let step₀ : ℝ := (d₀ : ℝ) * h ^ par.β
        let step₁ : ℝ := (d₁ : ℝ) * h ^ par.β
        w₀ ≤ 1 ∧ (d₀ : ℝ) ≤ 1 ∧ (d₀ : ℝ) ≤ w₀ ∧ (d₁ : ℝ) ≤ (d₀ : ℝ) ∧
        2 * materialGridRadius n d₀ ≤ atlasRad ∧
        8 * h ^ (e / 2 - par.β) ≤ t / 4 ∧
        Real.sqrt (n : ℝ) * step₀ ≤ 16 * w₀ ∧
        Real.sqrt (n : ℝ) * step₁ ≤ 16 * (d₀ : ℝ) ∧
        c_sep_max * ((r / 2) * h ^ (par.β / 2)) ≤ 1 := by
  intro par
  let e := blockExponent stage
  have he : 0 < e := blockExponent_pos stage
  have hβ : 0 < par.β := par.beta_pos
  have hfw : 2 * par.β ≤ e / 4096 := par.fine_width
  have hExpW : 0 < e / 2 - e / 640 := by linarith only [he]
  have hExpD0W : 0 < e / 640 := by linarith only [he]
  have hExpAdm : 0 < e / 640 - par.β := by linarith only [he, hfw]
  obtain ⟨c1, hc1, h1⟩ := rpow_absorb_cap_le (33 / 128 : ℝ) (e / 2 - e / 640) 1 hExpW one_pos
  obtain ⟨c2, hc2, h2⟩ := rpow_absorb_cap_le 1 (e / 640) (33 / 128 : ℝ) hExpD0W (by norm_num)
  obtain ⟨c3, hc3, h3⟩ := rpow_absorb_cap_le (2 * (Real.sqrt (n : ℝ) + 1)) (e / 2) atlasRad (half_pos he) hRad
  obtain ⟨c4, hc4, h4⟩ := rpow_absorb_cap_le 8 (e / 640 - par.β) (33 / 4 : ℝ) hExpAdm (by norm_num)
  obtain ⟨c5, hc5, h5⟩ := rpow_absorb_cap_le (Real.sqrt (n : ℝ)) (e / 640 + par.β) (33 / 8 : ℝ)
    (add_pos hExpD0W hβ) (by norm_num)
  obtain ⟨c6, hc6, h6⟩ := rpow_absorb_cap_le (Real.sqrt (n : ℝ)) (2 * par.β) 16
    (mul_pos two_pos hβ) (by norm_num)
  obtain ⟨c7, hc7, h7⟩ := rpow_absorb_cap_le (c_sep_max * (r / 2)) (par.β / 2) 1 (half_pos hβ) one_pos
  let capV : ℝ := min (c1 : ℝ) (min (c2 : ℝ) (min (c3 : ℝ) (min (c4 : ℝ) (min (c5 : ℝ) (min (c6 : ℝ) (c7 : ℝ))))))
  have hCapPos : 0 < capV :=
    lt_min c1.property (lt_min c2.property (lt_min c3.property (lt_min c4.property
      (lt_min c5.property (lt_min c6.property c7.property)))))
  have hCapLt1 : capV < 1 := (min_le_left _ _).trans_lt hc1
  refine ⟨⟨capV, hCapPos⟩, hCapLt1, ?_⟩
  intro h hh hle e' t w₀ d₀ d₁ step₀ step₁
  have hh1 : h ≤ 1 := hle.trans hCapLt1.le
  have hle1 : h ≤ (c1 : ℝ) := hle.trans (min_le_left _ _)
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle5 : h ≤ (c5 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle6 : h ≤ (c6 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hle7 : h ≤ (c7 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hd0Eq : (d₀ : ℝ) = h ^ (e / 2) := by
    change Real.sqrt (h ^ e) = h ^ (e / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hd1Eq : (d₁ : ℝ) = h ^ (e / 2 + par.β) := by
    change Real.sqrt (h ^ (e + 2 * par.β)) = h ^ (e / 2 + par.β)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hw0Le1 : w₀ ≤ 1 := by
    have hA := h1 h hh hle1
    dsimp only [w₀, e']
    linarith only [hA]
  have hd0Le1 : (d₀ : ℝ) ≤ 1 := by
    rw [hd0Eq]; exact Real.rpow_le_one hh.le hh1 (half_pos he).le
  have hd0LeW0 : (d₀ : ℝ) ≤ w₀ := by
    have hA := h2 h hh hle2
    rw [one_mul] at hA
    have hSplit : h ^ (e / 2) = h ^ (e / 640) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hd0Eq, hSplit]
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [w₀, e']; linarith only [hm]
  have hd1LeD0 : (d₁ : ℝ) ≤ (d₀ : ℝ) := by
    rw [hd1Eq, hd0Eq]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hβ])
  have hGridRad : 2 * materialGridRadius n d₀ ≤ atlasRad := by
    have hEq : 2 * materialGridRadius n d₀ = (2 * (Real.sqrt (n : ℝ) + 1)) * h ^ (e / 2) := by
      unfold materialGridRadius; rw [hd0Eq]; ring
    rw [hEq]; exact h3 h hh hle3
  have hAdm0 : 8 * h ^ (e / 2 - par.β) ≤ t / 4 := by
    have hA := h4 h hh hle4
    have hSplit : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hSplit]
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [t, e']; linarith only [hm]
  have hStep0Fit : Real.sqrt (n : ℝ) * step₀ ≤ 16 * w₀ := by
    have hA := h5 h hh hle5
    have hSplit : step₀ = h ^ (e / 640 + par.β) * h ^ (e / 2 - e / 640) := by
      dsimp only [step₀]; rw [hd0Eq, ← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
    rw [hSplit, ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [w₀, e']; linarith only [hm]
  have hStep1Fit : Real.sqrt (n : ℝ) * step₁ ≤ 16 * (d₀ : ℝ) := by
    have hA := h6 h hh hle6
    have hSplit : step₁ = h ^ (2 * par.β) * h ^ (e / 2) := by
      dsimp only [step₁]; rw [hd1Eq, ← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
    rw [hSplit, ← mul_assoc, hd0Eq]
    exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2))
  have hSep1 : c_sep_max * ((r / 2) * h ^ (par.β / 2)) ≤ 1 := by
    have hA := h7 h hh hle7
    rwa [mul_assoc] at hA
  exact ⟨hw0Le1, hd0Le1, hd0LeW0, hd1LeD0, hGridRad, hAdm0, hStep0Fit, hStep1Fit, hSep1⟩

end Helpers

end CriticalEmbedding.Feedback.Neon2MainStageClosure
