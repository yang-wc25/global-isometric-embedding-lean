import CriticalEmbedding.Feedback.Neon2TransportRoomSolver
import CriticalEmbedding.Endpoint.AngularGaussianSourceRows

/-!
# Zero-`Coefficients/` Sub-Ball Cone Stability, Split Continuum Shift & Universal Slot Kernels

Final ultra-lightweight zero-`Coefficients/` helper module bridging `Neon2TransportRoomSolver`
directly to the thin two-band `Coefficients/` adapter (`Neon2TwoBandTransportPrimaries`):

1. **Section 1 — Sub-Ball Haar-Average Perturbation & Cone-Spanning Stability**:
   - `subBall_average_perturbation_le`: restricting a normalized Haar average from `S` to any
     measurable positive-measure sub-ball `B ⊆ S` perturbs the average by at most `2 * L` when
     `‖f θ₁ - f θ₂‖ ≤ L` on `S`.
   - `subBall_cone_margin_of_perturbation`: preserves the cone-spanning margin `γ_old → γ_old / 2`
     whenever `‖P‖ * δ_c ≤ γ_old / 2` (so `O(h^par.β)` sub-ball restriction preserves `γ/2 → γ/4`
     for `SpatialGaussianFamily.exists_uniform_zeroMean_control_of_native_data` on BOTH Band 0 and Band 1!).

2. **Section 2 — Split-Contraction `s ∈ [0, 1]` Continuum Transport Shift Jet**:
   - `continuum_transport_shift_jet_split`: splits `Φ_d(H 1) - Φ_0(H 0)` into:
     (a) spatial shift `Φ_d(H 1) - Φ_0(H 1)` via `continuum_transport_shift_jet` with constant-in-`r`
         kernel (`M_r = 0`, factor `d / w`), PLUS
     (b) parameter shift `Φ_0(H 1) - Φ_0(H 0)` via 1D MVT on `s ∈ [0, 1]` (factor `θ_tr`),
     so BOTH `M_F` and `M_s` are pure Stage-A constants with ZERO `gap⁻¹` blowup!

3. **Section 3 — Pure Stage-A `univGrowingMenu` Slot & Cutoff-Tail Kernel Bounds**:
   - `univGrowingMenu_cutSlot_and_tail_price`: specializes `GrowingPrimaryMenu.fullSlot_mixed_price`
     and `finite_polynomial_growing_tail` to `univGrowingMenu` over all basis pairs
     `(e i, e j) : Fin n × Fin n`, delivering ONE pure Stage-A `C_slot > 0` and ONE pure Stage-A
     `C_tail > 0` for arbitrary cutoff exponent `k_tail : ℕ`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Filter Metric MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TransportSubBallKernels

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver

local notation "Pos" => {r : ℝ // 0 < r}

/-! ## Section 1: Sub-Ball Haar-Average Perturbation & Cone-Spanning Stability -/

section SubBallConeStability

/-- Restricting a normalized average `(μ.real S)⁻¹ • ∫ θ in S, f θ ∂μ` to any measurable subset
`B ⊆ S` with `0 < μ B < ∞` and `0 < μ S < ∞` perturbs the average by at most `2 * L` whenever
`∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ‖f θ₁ - f θ₂‖ ≤ L`. -/
theorem subBall_average_perturbation_le {V W : Type*} [MeasurableSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (μ : Measure V) {B S : Set V} (hSub : B ⊆ S)
    (hBmeas : MeasurableSet B) (hSmeas : MeasurableSet S)
    (hBne : B.Nonempty) (hBpos : 0 < μ B) (hBfin : μ B ≠ ⊤)
    (hSpos : 0 < μ S) (hSfin : μ S ≠ ⊤)
    (f : V → W) (hIntS : IntegrableOn f S μ)
    {L : ℝ} (hOsc : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ‖f θ₁ - f θ₂‖ ≤ L) :
    ‖(μ.real B)⁻¹ • (∫ θ in B, f θ ∂μ) - (μ.real S)⁻¹ • (∫ θ in S, f θ ∂μ)‖ ≤ 2 * L := by
  obtain ⟨θ₀, hθ₀B⟩ := hBne
  have hθ₀S : θ₀ ∈ S := hSub hθ₀B
  have hIntB : IntegrableOn f B μ := hIntS.mono_set hSub
  have hAvgBound {A : Set V} (hAsub : A ⊆ S) (hAmeas : MeasurableSet A)
      (hApos : 0 < μ A) (hAfin : μ A ≠ ⊤) (hIntA : IntegrableOn f A μ) :
      ‖(μ.real A)⁻¹ • (∫ θ in A, f θ ∂μ) - f θ₀‖ ≤ L := by
    have hμApos : 0 < μ.real A := ENNReal.toReal_pos hApos.ne' hAfin
    have hConst : ∫ _ in A, f θ₀ ∂μ = μ.real A • f θ₀ := by
      rw [setIntegral_const]
    have hIntConst : IntegrableOn (fun _ : V => f θ₀) A μ :=
      integrableOn_const (hs := hAfin)
    have hDiffEq : (μ.real A)⁻¹ • (∫ θ in A, f θ ∂μ) - f θ₀ =
        (μ.real A)⁻¹ • (∫ θ in A, (f θ - f θ₀) ∂μ) := by
      rw [integral_sub hIntA hIntConst, hConst, smul_sub, inv_smul_smul₀ hμApos.ne']
    rw [hDiffEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμApos.le)]
    have hNormInt : ‖∫ θ in A, (f θ - f θ₀) ∂μ‖ ≤ L * μ.real A := by
      have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin.lt_top⟩
      have h1 : ∀ᵐ θ ∂(μ.restrict A), ‖f θ - f θ₀‖ ≤ L :=
        (ae_restrict_iff' hAmeas).mpr (ae_of_all _ fun θ hθ => hOsc θ (hAsub hθ) θ₀ hθ₀S)
      have h2 := norm_integral_le_of_norm_le_const h1
      simpa only [Measure.real, Measure.restrict_apply_univ] using h2
    calc
      (μ.real A)⁻¹ * ‖∫ θ in A, (f θ - f θ₀) ∂μ‖
          ≤ (μ.real A)⁻¹ * (L * μ.real A) := mul_le_mul_of_nonneg_left hNormInt (inv_nonneg.mpr hμApos.le)
      _ = L := by field_simp [hμApos.ne']
  have hB := hAvgBound hSub hBmeas hBpos hBfin hIntB
  have hS := hAvgBound Subset.rfl hSmeas hSpos hSfin hIntS
  have hTri :
      (μ.real B)⁻¹ • (∫ θ in B, f θ ∂μ) - (μ.real S)⁻¹ • (∫ θ in S, f θ ∂μ) =
        ((μ.real B)⁻¹ • (∫ θ in B, f θ ∂μ) - f θ₀) -
          ((μ.real S)⁻¹ • (∫ θ in S, f θ ∂μ) - f θ₀) := by abel
  rw [hTri]
  calc
    ‖((μ.real B)⁻¹ • (∫ θ in B, f θ ∂μ) - f θ₀) -
        ((μ.real S)⁻¹ • (∫ θ in S, f θ ∂μ) - f θ₀)‖
        ≤ ‖(μ.real B)⁻¹ • (∫ θ in B, f θ ∂μ) - f θ₀‖ +
            ‖(μ.real S)⁻¹ • (∫ θ in S, f θ ∂μ) - f θ₀‖ := norm_sub_le _ _
    _ ≤ L + L := add_le_add hB hS
    _ = 2 * L := by ring

/-- Cone-spanning stability under column perturbation: if `C : ι → S` spans every unit vector
`u ∈ E d` through `P : S →L[ℝ] E d` with margin `γ_old`, and `‖C_sub j - C j‖ ≤ δ_c` with
`‖P‖ * δ_c ≤ γ_old / 2`, then `C_sub` spans every unit vector with margin `γ_old / 2`. -/
theorem subBall_cone_margin_of_perturbation {«ι» S E_out : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E_out] [InnerProductSpace ℝ E_out]
    (P : S →L[ℝ] E_out) (C C_sub : «ι» → S) {γ_old δ_c : ℝ}
    (hCone : ∀ u : E_out, ‖u‖ = 1 → ∃ j : «ι», γ_old ≤ inner ℝ (P (C j)) u)
    (hDiff : ∀ j : «ι», ‖C_sub j - C j‖ ≤ δ_c)
    (hSmall : ‖P‖ * δ_c ≤ γ_old / 2) :
    ∀ u : E_out, ‖u‖ = 1 → ∃ j : «ι», γ_old / 2 ≤ inner ℝ (P (C_sub j)) u := by
  intro u hu
  obtain ⟨j, hj⟩ := hCone u hu
  refine ⟨j, ?_⟩
  have hErr : |inner ℝ (P (C_sub j) - P (C j)) u| ≤ γ_old / 2 := by
    calc
      |inner ℝ (P (C_sub j) - P (C j)) u|
          ≤ ‖P (C_sub j) - P (C j)‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = ‖P (C_sub j - C j)‖ := by rw [hu, mul_one, ← map_sub]
      _ ≤ ‖P‖ * ‖C_sub j - C j‖ := P.le_opNorm _
      _ ≤ ‖P‖ * δ_c := mul_le_mul_of_nonneg_left (hDiff j) (norm_nonneg P)
      _ ≤ γ_old / 2 := hSmall
  have hSub : inner ℝ (P (C_sub j)) u - inner ℝ (P (C j)) u = inner ℝ (P (C_sub j) - P (C j)) u :=
    (inner_sub_left _ _ _).symm
  have hNeg : -(γ_old / 2) ≤ inner ℝ (P (C_sub j) - P (C j)) u := (abs_le.mp hErr).1
  linarith only [hj, hSub, hNeg]

end SubBallConeStability

/-! ## Section 2: Split-Contraction `s ∈ [0, 1]` Continuum Transport Shift Jet -/

section SplitContinuumShift

variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

local notation "X" => E n

/-- **Split-Contraction Continuum Transport Shift Jet (`s ∈ [0, 1]`)**:
Separates the spatial shift (`d / w` via `continuum_transport_shift_jet` at constant `r = 1`)
from the transport-polynomial parameter shift (`s : 0 → 1` via 1D MVT with contraction `θ_tr`),
so BOTH `M_F` and `M_s` stay pure Stage-A constants with ZERO `gap⁻¹` blowup! -/
theorem continuum_transport_shift_jet_split (J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_split : ℝ, 0 ≤ C_split ∧
      ∀ (H : ℝ → X → X → B) (_hHsm : ContDiff ℝ ∞ (fun p : (ℝ × X) × X => H p.1.1 p.1.2 p.2))
        (t : X → ℝ) (_htSm : ContDiff ℝ ∞ t)
        (w d : Pos), (d : ℝ) ≤ (w : ℝ) →
        ∀ (M_F M_s θ_tr B_t : ℝ), 0 ≤ M_F → 0 ≤ M_s → 0 ≤ θ_tr → 0 ≤ B_t →
        (∀ y : X, ∀ k ≤ J + 1, ∀ x : X,
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => H 1 u y) x‖ ≤ M_F * Real.exp (-c * ‖y‖ ^ 2)) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y : X, ∀ k ≤ J, ∀ x : X,
          (w : ℝ) ^ k * ‖deriv (fun r => iteratedFDeriv ℝ k (fun u => H r u y) x) s‖ ≤
            M_s * θ_tr * Real.exp (-c * ‖y‖ ^ 2)) →
        WeightedJetBound (J + 1) w univ t B_t →
        let Φ_1 : X → B := fun x => ((d : ℝ) ^ n)⁻¹ • ∫ z : X, t z • H 1 z (siteOffset d x z)
        let Φ_0 : X → B := fun x => t x • ∫ y : X, H 0 x y
        WeightedJetBound J w univ (fun x => Φ_1 x - Φ_0 x)
          (C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr) * B_t) := by
  obtain ⟨C_sh, hCsh, hShift⟩ := continuum_transport_shift_jet (n := n) (B := B) J hc
  let I_c : ℝ := ∫ y : X, Real.exp (-c * ‖y‖ ^ 2)
  have hIc : 0 ≤ I_c := integral_nonneg fun _ => (Real.exp_pos _).le
  let C_split : ℝ := max C_sh (((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * I_c)
  have hCsplitNN : 0 ≤ C_split := hCsh.trans (le_max_left _ _)
  refine ⟨C_split, hCsplitNN, ?_⟩
  intro H hHsm t htSm w d hdw M_F M_s θ_tr B_t hMF hMs hθ hBt hH1 hHs htJet Φ_1 Φ_0
  -- Part 1: Spatial shift `Φ_1 x - (t x • ∫ y, H 1 x y)` via `continuum_transport_shift_jet` with constant-in-`r` `H_const`
  let H_const : ℝ → X → X → B := fun _ u y => H 1 u y
  have hHconstSm : ContDiff ℝ ∞ (fun p : (ℝ × X) × X => H_const p.1.1 p.1.2 p.2) :=
    hHsm.comp ((contDiff_const.prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
  have hPart1 := hShift H_const hHconstSm t htSm w d hdw M_F 0 B_t hMF le_rfl hBt
    (fun _ _ y k hk x => hH1 y k hk x)
    (fun _ _ y k _ x => by
      change (w : ℝ) ^ k * ‖deriv (fun _ : ℝ => iteratedFDeriv ℝ k (fun u => H 1 u y) x) _‖ ≤ _
      rw [deriv_const, norm_zero, mul_zero]; positivity)
    htJet
  -- Part 2: Parameter shift `t x • ∫ y, (H 1 x y - H 0 x y)` via 1D MVT on `s ∈ [0, 1]` + `MaterialIntegralRows`
  have hHslice (s : ℝ) (y : X) : ContDiff ℝ ∞ (fun u => H s u y) :=
    hHsm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hDiffPt (y : X) (k : ℕ) (hk : k ≤ J) (x : X) :
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => H 1 u y - H 0 u y) x‖ ≤
        M_s * θ_tr * Real.exp (-c * ‖y‖ ^ 2) := by
    have hDiffEq : iteratedFDeriv ℝ k (fun u => H 1 u y - H 0 u y) x =
        iteratedFDeriv ℝ k (fun u => H 1 u y) x - iteratedFDeriv ℝ k (fun u => H 0 u y) x :=
      iteratedFDeriv_sub_apply ((hHslice 1 y).contDiffAt.of_le (by simp))
        ((hHslice 0 y).contDiffAt.of_le (by simp))
    rw [hDiffEq]
    let Gy : ℝ × X → B := fun p => H p.1 p.2 y
    have hGy : ContDiff ℝ ∞ Gy := hHsm.comp (contDiff_id.prodMk contDiff_const)
    let Lj : ((ℝ × X) [×k]→L[ℝ] B) →L[ℝ] (X [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ X)
    let g_s : ℝ → (X [×k]→L[ℝ] B) := fun s => iteratedFDeriv ℝ k (fun u => H s u y) x
    have hgEq (s : ℝ) : g_s s = Lj (iteratedFDeriv ℝ k Gy (s, x)) := by
      have hSlice := material_affine_slice_jet Gy hGy (s, (0 : X)) (ContinuousLinearMap.inr ℝ ℝ X) x k
      have hArg : (fun u : X => Gy ((s, (0 : X)) + ContinuousLinearMap.inr ℝ ℝ X u)) = fun u => H s u y := by
        funext u; simp [Gy]
      have hPt : (s, (0 : X)) + ContinuousLinearMap.inr ℝ ℝ X x = (s, x) := by simp
      rw [hArg, hPt] at hSlice
      exact hSlice
    have hgSm : ContDiff ℝ ∞ g_s := by
      rw [funext hgEq]
      exact Lj.contDiff.comp ((hGy.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).comp
        (contDiff_id.prodMk contDiff_const))
    let M_dr : ℝ := ((w : ℝ) ^ k)⁻¹ * (M_s * θ_tr * Real.exp (-c * ‖y‖ ^ 2))
    have hMvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g_s) (s := Icc (0 : ℝ) 1) (C := M_dr)
      (fun s _ => hgSm.contDiffAt.differentiableAt (by simp))
      (fun s hs => (le_inv_mul_iff₀ (pow_pos w.property k)).mpr (hHs s hs y k hk x))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [sub_zero, norm_one, mul_one] at hMvt
    calc
      (w : ℝ) ^ k * ‖g_s 1 - g_s 0‖
          ≤ (w : ℝ) ^ k * M_dr := mul_le_mul_of_nonneg_left hMvt (pow_nonneg w.property.le k)
      _ = M_s * θ_tr * Real.exp (-c * ‖y‖ ^ 2) := by dsimp only [M_dr]; field_simp [(pow_pos w.property k).ne']
  let diff2 : X → X → B := fun y x => t x • (H 1 x y - H 0 x y)
  let env2 : X → ℝ := fun y => (2 : ℝ) ^ J * B_t * (M_s * θ_tr) * Real.exp (-c * ‖y‖ ^ 2)
  have hEnv2NN (y : X) : 0 ≤ env2 y := by dsimp only [env2]; positivity
  have hEnv2Int : Integrable env2 volume := (integrable_floor_gaussian n hc).const_mul _
  have hDiff2Bound (y : X) (k : ℕ) (hk : k ≤ J) (x : X) :
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (diff2 y) x‖ ≤ env2 y := by
    have htJetJ : WeightedJetBound J w univ t B_t := ⟨htJet.1, fun j hj => htJet.2 j (by omega)⟩
    have hΔSm : ContDiff ℝ ∞ (fun u => H 1 u y - H 0 u y) := (hHslice 1 y).sub (hHslice 0 y)
    have hΔJet : WeightedJetBound J w univ (fun u => H 1 u y - H 0 u y) (M_s * θ_tr * Real.exp (-c * ‖y‖ ^ 2)) :=
      ⟨by positivity, fun j hj u _ => hDiffPt y j hj u⟩
    have hSmul := (CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.smul
      isOpen_univ Subset.rfl
      ⟨htSm.contDiffOn.of_le (by simp : (J : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)), htJetJ⟩
      ⟨hΔSm.contDiffOn.of_le (by simp : (J : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)), hΔJet⟩).2
    have hBd := hSmul.2 k hk x (mem_univ x)
    exact hBd.trans_eq (by dsimp only [env2]; ring)
  have hDiff2Cont (k : ℕ) (x : X) : Continuous (fun y : X => iteratedFDeriv ℝ k (diff2 y) x) := by
    let F_big : X × X → B := fun p => t p.1 • (H 1 p.1 p.2 - H 0 p.1 p.2)
    have hFbig : ContDiff ℝ ∞ F_big :=
      (htSm.comp contDiff_fst).smul
        ((hHsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).sub
          (hHsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)))
    let Lj : ((X × X) [×k]→L[ℝ] B) →L[ℝ] (X [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ContinuousLinearMap.inl ℝ X X)
    have hEq (y : X) : iteratedFDeriv ℝ k (diff2 y) x = Lj (iteratedFDeriv ℝ k F_big (x, y)) := by
      have hSlice := material_affine_slice_jet F_big hFbig ((0 : X), y) (ContinuousLinearMap.inl ℝ X X) x k
      have hArg : (fun u : X => F_big (((0 : X), y) + ContinuousLinearMap.inl ℝ X X u)) = diff2 y := by
        funext u; simp [F_big, diff2]
      have hPt : ((0 : X), y) + ContinuousLinearMap.inl ℝ X X x = (x, y) := by simp
      rw [hArg, hPt] at hSlice
      exact hSlice
    rw [funext hEq]
    exact Lj.continuous.comp ((hFbig.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))
  let rows2 : MaterialIntegralRows J w univ volume diff2 :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y => (htSm.smul ((hHslice 1 y).sub (hHslice 0 y))).contDiffOn
      measurable := fun k _ x _ => (hDiff2Cont k x).aestronglyMeasurable
      envelope := fun _ => env2
      nonnegative := fun _ _ => ae_of_all _ hEnv2NN
      integrable := fun _ _ => hEnv2Int
      bound := fun k hk => ae_of_all _ fun y x _ => hDiff2Bound y k hk x }
  have hPart2 := rows2.weighted
  have hPrice2 : rows2.price = ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * B_t * (M_s * θ_tr) * I_c := by
    change ∑ _k ∈ Finset.range (J + 1), ∫ y : X, env2 y = _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [env2, I_c]
    rw [integral_const_mul]; ring
  -- Combine Part 1 + Part 2 via `MaterialIntegralRows.integral_jet` on `g1`, `diff2`, and `gTot := g1 + diff2`
  let g1 : X → X → B := fun y u => t (u - (d : ℝ) • y) • H 1 (u - (d : ℝ) • y) y - t u • H 1 u y
  have hg1Sm (y : X) : ContDiff ℝ ∞ (g1 y) :=
    ((htSm.comp (contDiff_id.sub contDiff_const)).smul ((hHslice 1 y).comp (contDiff_id.sub contDiff_const))).sub
      (htSm.smul (hHslice 1 y))
  have hg1Cont (j : ℕ) (u : X) : Continuous (fun y : X => iteratedFDeriv ℝ j (g1 y) u) := by
    let F1 : X × X → B := fun p => t (p.1 - (d : ℝ) • p.2) • H 1 (p.1 - (d : ℝ) • p.2) p.2 - t p.1 • H 1 p.1 p.2
    have hF1 : ContDiff ℝ ∞ F1 :=
      ((htSm.comp (contDiff_fst.sub (contDiff_snd.const_smul (d : ℝ)))).smul
        (hHsm.comp ((contDiff_const.prodMk (contDiff_fst.sub (contDiff_snd.const_smul (d : ℝ)))).prodMk contDiff_snd))).sub
        ((htSm.comp contDiff_fst).smul (hHsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)))
    let Lj : ((X × X) [×j]→L[ℝ] B) →L[ℝ] (X [×j]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => ContinuousLinearMap.inl ℝ X X)
    have hEq (y : X) : iteratedFDeriv ℝ j (g1 y) u = Lj (iteratedFDeriv ℝ j F1 (u, y)) := by
      have hSlice := material_affine_slice_jet F1 hF1 ((0 : X), y) (ContinuousLinearMap.inl ℝ X X) u j
      have hArg : (fun v : X => F1 (((0 : X), y) + ContinuousLinearMap.inl ℝ X X v)) = g1 y := by
        funext v; simp [F1, g1]
      have hPt : ((0 : X), y) + ContinuousLinearMap.inl ℝ X X u = (u, y) := by simp
      rw [hArg, hPt] at hSlice; exact hSlice
    rw [funext hEq]
    exact Lj.continuous.comp ((hF1.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))
  let env1 : X → ℝ := fun y => 2 * ((2 : ℝ) ^ (J + 1) * B_t * M_F) * Real.exp (-c * ‖y‖ ^ 2)
  have hEnv1Bd (y : X) (j : ℕ) (hj : j ≤ J) (u : X) :
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g1 y) u‖ ≤ env1 y := by
    have hBase := (CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.smul
      isOpen_univ Subset.rfl
      ⟨htSm.contDiffOn.of_le (by simp : ((J + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)), htJet⟩
      ⟨(hHslice 1 y).contDiffOn.of_le (by simp : ((J + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)),
        ⟨mul_nonneg hMF (Real.exp_pos _).le, fun l hl v _ => hH1 y l hl v⟩⟩).2
    have hSub : iteratedFDeriv ℝ j (g1 y) u =
        iteratedFDeriv ℝ j (fun v => t v • H 1 v y) (u - (d : ℝ) • y) -
          iteratedFDeriv ℝ j (fun v => t v • H 1 v y) u := by
      have hSm1 : ContDiffAt ℝ ∞ (fun v : X => t (v - (d : ℝ) • y) • H 1 (v - (d : ℝ) • y) y) u :=
        ((htSm.smul (hHslice 1 y)).comp (contDiff_id.sub contDiff_const)).contDiffAt
      have hSm2 : ContDiffAt ℝ ∞ (fun v : X => t v • H 1 v y) u :=
        (htSm.smul (hHslice 1 y)).contDiffAt
      change iteratedFDeriv ℝ j ((fun v => t (v - (d : ℝ) • y) • H 1 (v - (d : ℝ) • y) y) -
        (fun v => t v • H 1 v y)) u = _
      rw [iteratedFDeriv_sub_apply (hSm1.of_le (by simp)) (hSm2.of_le (by simp))]
      exact congrArg (· - _) (iteratedFDeriv_comp_sub (f := fun v => t v • H 1 v y) j ((d : ℝ) • y) u)
    rw [hSub]
    have hA := hBase.2 j (by omega) (u - (d : ℝ) • y) (mem_univ _)
    have hB := hBase.2 j (by omega) u (mem_univ _)
    calc
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun v => t v • H 1 v y) (u - (d : ℝ) • y) -
          iteratedFDeriv ℝ j (fun v => t v • H 1 v y) u‖
          ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j (fun v => t v • H 1 v y) (u - (d : ℝ) • y)‖ +
              ‖iteratedFDeriv ℝ j (fun v => t v • H 1 v y) u‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg w.property.le j)
      _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun v => t v • H 1 v y) (u - (d : ℝ) • y)‖ +
            (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun v => t v • H 1 v y) u‖ := mul_add _ _ _
      _ ≤ _ := add_le_add hA hB
      _ = env1 y := by dsimp only [env1]; ring
  let rows1 : MaterialIntegralRows J w univ volume g1 :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y => (hg1Sm y).contDiffOn
      measurable := fun j _ u _ => (hg1Cont j u).aestronglyMeasurable
      envelope := fun _ => env1
      nonnegative := fun _ _ => ae_of_all _ fun y => by dsimp only [env1]; positivity
      integrable := fun _ _ => (integrable_floor_gaussian n hc).const_mul _
      bound := fun j hj => ae_of_all _ fun y u _ => hEnv1Bd y j hj u }
  let gTot : X → X → B := fun y u => g1 y u + diff2 y u
  have hgTotSm (y : X) : ContDiff ℝ ∞ (gTot y) :=
    (hg1Sm y).add (htSm.smul ((hHslice 1 y).sub (hHslice 0 y)))
  have hgTotJetAdd (y : X) (j : ℕ) (u : X) :
      iteratedFDeriv ℝ j (gTot y) u = iteratedFDeriv ℝ j (g1 y) u + iteratedFDeriv ℝ j (diff2 y) u :=
    iteratedFDeriv_add_apply ((hg1Sm y).contDiffAt.of_le (by simp))
      ((htSm.smul ((hHslice 1 y).sub (hHslice 0 y))).contDiffAt.of_le (by simp))
  let rowsTot : MaterialIntegralRows J w univ volume gTot :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y => (hgTotSm y).contDiffOn
      measurable := fun j _ u _ => by
        have hEq : (fun y : X => iteratedFDeriv ℝ j (gTot y) u) =
            fun y : X => iteratedFDeriv ℝ j (g1 y) u + iteratedFDeriv ℝ j (diff2 y) u :=
          funext fun y => hgTotJetAdd y j u
        rw [hEq]
        exact ((hg1Cont j u).add (hDiff2Cont j u)).aestronglyMeasurable
      envelope := fun _ y => env1 y + env2 y
      nonnegative := fun _ _ => ae_of_all _ fun y => add_nonneg (by dsimp only [env1]; positivity) (hEnv2NN y)
      integrable := fun _ _ => ((integrable_floor_gaussian n hc).const_mul _).add hEnv2Int
      bound := fun j hj => ae_of_all _ fun y u _ => by
        rw [hgTotJetAdd y j u]
        calc
          (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g1 y) u + iteratedFDeriv ℝ j (diff2 y) u‖
              ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j (g1 y) u‖ + ‖iteratedFDeriv ℝ j (diff2 y) u‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le j)
          _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g1 y) u‖ + (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (diff2 y) u‖ :=
                mul_add _ _ _
          _ ≤ env1 y + env2 y := add_le_add (hEnv1Bd y j hj u) (hDiff2Bound y j hj u) }
  have hDiff1Eq : (fun u => Φ_1 u - t u • ∫ y : X, H 1 u y) = fun u => ∫ y : X, g1 y u := by
    funext u
    have hCont1u : Continuous (fun y : X => H 1 u y) :=
      hHsm.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
    have hInt1u : Integrable (fun y : X => t u • H 1 u y) volume :=
      (((integrable_floor_gaussian n hc).const_mul M_F).mono' hCont1u.aestronglyMeasurable
        (ae_of_all _ fun y => by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1 y 0 (Nat.zero_le _) u)).smul _
    have hIntShift : Integrable (fun y : X => t (u - (d : ℝ) • y) • H 1 (u - (d : ℝ) • y) y) volume := by
      have hShiftC : Continuous (fun y : X => u - (d : ℝ) • y) :=
        continuous_const.sub ((continuous_const : Continuous fun _ : X => (d : ℝ)).smul continuous_id)
      have hCont : Continuous (fun y : X => t (u - (d : ℝ) • y) • H 1 (u - (d : ℝ) • y) y) :=
        (htSm.continuous.comp hShiftC).smul
          (hHsm.continuous.comp ((continuous_const.prodMk hShiftC).prodMk continuous_id))
      refine ((integrable_floor_gaussian n hc).const_mul (B_t * M_F)).mono' hCont.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      have ht0 : ‖t (u - (d : ℝ) • y)‖ ≤ B_t := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) _ (mem_univ _)
      have hH0 : ‖H 1 (u - (d : ℝ) • y) y‖ ≤ M_F * Real.exp (-c * ‖y‖ ^ 2) := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1 y 0 (Nat.zero_le _) _
      rw [norm_smul, mul_assoc]
      exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
    have hSh := shiftedBanachSource_original_volume (fun p : X × X => t p.1 • H 1 p.1 p.2) d.property u
    change ((d : ℝ) ^ n)⁻¹ • (∫ z : X, t z • H 1 z (siteOffset d u z)) - t u • ∫ y : X, H 1 u y = _
    rw [← hSh, ← integral_smul]
    change (∫ y : X, t (u - (d : ℝ) • y) • H 1 (u - (d : ℝ) • y) y) - (∫ y : X, t u • H 1 u y) = _
    rw [← integral_sub hIntShift hInt1u]
  have hEqTot : (fun x => Φ_1 x - Φ_0 x) = fun x => ∫ y : X, gTot y x := by
    funext x
    have hInt1 : Integrable (fun y : X => H 1 x y) volume :=
      ((integrable_floor_gaussian n hc).const_mul M_F).mono'
        (hHsm.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1 y 0 (Nat.zero_le _) x)
    have hIntD : Integrable (fun y : X => H 1 x y - H 0 x y) volume :=
      ((integrable_floor_gaussian n hc).const_mul (M_s * θ_tr)).mono'
        ((hHsm.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).sub
          (hHsm.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hDiffPt y 0 (Nat.zero_le _) x)
    have hInt0 : Integrable (fun y : X => H 0 x y) volume :=
      (hInt1.sub hIntD).congr (ae_of_all _ fun y => by simp)
    have hIntShift : Integrable (fun y : X => t (x - (d : ℝ) • y) • H 1 (x - (d : ℝ) • y) y) volume := by
      have hShiftC : Continuous (fun y : X => x - (d : ℝ) • y) :=
        continuous_const.sub ((continuous_const : Continuous fun _ : X => (d : ℝ)).smul continuous_id)
      have hCont : Continuous (fun y : X => t (x - (d : ℝ) • y) • H 1 (x - (d : ℝ) • y) y) :=
        (htSm.continuous.comp hShiftC).smul
          (hHsm.continuous.comp ((continuous_const.prodMk hShiftC).prodMk continuous_id))
      refine ((integrable_floor_gaussian n hc).const_mul (B_t * M_F)).mono' hCont.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      have ht0 : ‖t (x - (d : ℝ) • y)‖ ≤ B_t := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) _ (mem_univ _)
      have hH0 : ‖H 1 (x - (d : ℝ) • y) y‖ ≤ M_F * Real.exp (-c * ‖y‖ ^ 2) := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1 y 0 (Nat.zero_le _) _
      rw [norm_smul, mul_assoc]
      exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
    have hIntg1 : Integrable (fun y : X => g1 y x) volume := hIntShift.sub (hInt1.smul (t x))
    have hIntd2 : Integrable (fun y : X => diff2 y x) volume := hIntD.smul (t x)
    have hAddInt : ∫ y : X, gTot y x = (∫ y : X, g1 y x) + ∫ y : X, diff2 y x :=
      integral_add hIntg1 hIntd2
    have hSmInt : ∫ y : X, diff2 y x = t x • ((∫ y : X, H 1 x y) - ∫ y : X, H 0 x y) := by
      dsimp only [diff2]
      rw [integral_smul, integral_sub hInt1 hInt0]
    rw [hAddInt, ← congrFun hDiff1Eq x, hSmInt, smul_sub]
    abel
  have hdwNN : 0 ≤ (d : ℝ) / (w : ℝ) := div_nonneg d.property.le w.property.le
  refine ⟨by positivity, fun k hk x hx => ?_⟩
  have hAddD : iteratedFDeriv ℝ k (fun u => Φ_1 u - Φ_0 u) x =
      iteratedFDeriv ℝ k (fun u => Φ_1 u - t u • ∫ y : X, H 1 u y) x +
        iteratedFDeriv ℝ k (fun u => ∫ y : X, diff2 y u) x := by
    rw [hEqTot, rowsTot.integral_jet hk hx]
    have hPt : (fun y : X => iteratedFDeriv ℝ k (gTot y) x) =
        fun y : X => iteratedFDeriv ℝ k (g1 y) x + iteratedFDeriv ℝ k (diff2 y) x :=
      funext fun y => hgTotJetAdd y k x
    rw [hPt, integral_add (rows1.jet_integrable hk hx) (rows2.jet_integrable hk hx),
      ← rows1.integral_jet hk hx, ← rows2.integral_jet hk hx, ← hDiff1Eq]
  rw [hAddD]
  have hB1 := hPart1.2 k hk x hx
  have hB2 := hPart2.2 k hk x hx
  rw [hPrice2] at hB2
  have h1 : C_sh * (M_F + 0) * ((d : ℝ) / (w : ℝ)) * B_t ≤ C_split * (M_F * ((d : ℝ) / (w : ℝ))) * B_t := by
    rw [add_zero]
    have hC : C_sh ≤ C_split := le_max_left _ _
    have hNonneg : 0 ≤ M_F * ((d : ℝ) / (w : ℝ)) * B_t := by positivity
    calc
      C_sh * M_F * ((d : ℝ) / (w : ℝ)) * B_t
          = C_sh * (M_F * ((d : ℝ) / (w : ℝ)) * B_t) := by ring
      _ ≤ C_split * (M_F * ((d : ℝ) / (w : ℝ)) * B_t) := mul_le_mul_of_nonneg_right hC hNonneg
      _ = C_split * (M_F * ((d : ℝ) / (w : ℝ))) * B_t := by ring
  have h2 : ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * B_t * (M_s * θ_tr) * I_c ≤ C_split * (M_s * θ_tr) * B_t := by
    have hC : ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * I_c ≤ C_split := le_max_right _ _
    have hNonneg : 0 ≤ M_s * θ_tr * B_t := by positivity
    calc
      ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * B_t * (M_s * θ_tr) * I_c
          = (((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * I_c) * (M_s * θ_tr * B_t) := by ring
      _ ≤ C_split * (M_s * θ_tr * B_t) := mul_le_mul_of_nonneg_right hC hNonneg
      _ = C_split * (M_s * θ_tr) * B_t := by ring
  calc
    (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => Φ_1 u - t u • ∫ y : X, H 1 u y) x +
        iteratedFDeriv ℝ k (fun u => ∫ y : X, diff2 y u) x‖
        ≤ (w : ℝ) ^ k * (‖iteratedFDeriv ℝ k (fun u => Φ_1 u - t u • ∫ y : X, H 1 u y) x‖ +
            ‖iteratedFDeriv ℝ k (fun u => ∫ y : X, diff2 y u) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le k)
    _ = (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => Φ_1 u - t u • ∫ y : X, H 1 u y) x‖ +
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => ∫ y : X, diff2 y u) x‖ := mul_add _ _ _
    _ ≤ C_sh * (M_F + 0) * ((d : ℝ) / (w : ℝ)) * B_t +
          ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J * B_t * (M_s * θ_tr) * I_c := add_le_add hB1 hB2
    _ ≤ C_split * (M_F * ((d : ℝ) / (w : ℝ))) * B_t + C_split * (M_s * θ_tr) * B_t := add_le_add h1 h2
    _ = C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr) * B_t := by ring

end SplitContinuumShift

/-! ## Section 3: Pure Stage-A `univGrowingMenu` Slot & Cutoff-Tail Kernel Bounds -/

section UniversalSlotKernels

/-- **Pure Stage-A `univGrowingMenu` Slot & Cutoff-Tail Kernel Bounds**:
Specializes `GrowingPrimaryMenu.fullSlot_mixed_price` and `finite_polynomial_growing_tail` to
`univGrowingMenu` across all basis pairs `(e i, e j) : Fin n × Fin n`, returning ONE pure Stage-A
`C_slot > 0` and ONE pure Stage-A `C_tail > 0` for arbitrary jet order `N` and tail order `k_tail`! -/
theorem univGrowingMenu_cutSlot_and_tail_price {n : ℕ} {J : Type*} [Fintype J]
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (coord : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) (N k_tail : ℕ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ C_slot C_tail : ℝ, 0 < C_slot ∧ 0 < C_tail ∧
      (∀ (i j : Fin n) (m : MarkParam J n), m ∈ U.parameters → ∀ y : E n, ∀ q ≤ N,
        ‖iteratedFDeriv ℝ q (U.fullSlot (eb i) (eb j)) (m, y)‖ ≤
          C_slot * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
      (∀ (i j : Fin n) {h ν : ℝ}, h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν →
        ∀ (m : MarkParam J n), m ∈ U.parameters → ∀ y : E n, ∀ q ≤ N,
          ‖iteratedFDeriv ℝ q (fun t : (ℝ × MarkParam J n) × E n =>
            (U.mark t.1.2).windowDifference χ coord grade powers (eb i) (eb j) t.1.1 t.2) ((h ^ ν, m), y)‖ ≤
            h ^ ((k_tail : ℝ) * ν) * (C_tail * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))) := by
  classical
  intro U eb
  choose C_s hCsPos hCsSpec using fun p : Fin n × Fin n =>
    CriticalEmbedding.Convergence.GrowingPrimaryMenu.fullSlot_mixed_price U plateauχ (eb p.1) (eb p.2) N
  choose C_t hCtPos _ _ _ hCtSpec using fun p : Fin n × Fin n =>
    finite_polynomial_growing_tail U.mark U.smoothMark χ compactχ smoothχ plateauχ
      coord grade powers (eb p.1) (eb p.2) U.parameters U.compactParameters hc_pd U.coercive N k_tail
  obtain ⟨CsMax, hCsMax⟩ := (Set.finite_range C_s).bddAbove
  obtain ⟨CtMax, hCtMax⟩ := (Set.finite_range C_t).bddAbove
  let C_slot : ℝ := max 1 CsMax
  let C_tail : ℝ := max 1 CtMax
  refine ⟨C_slot, C_tail, zero_lt_one.trans_le (le_max_left _ _), zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro i j m hm y q hq
    have hLe : C_s (i, j) ≤ C_slot := (hCsMax ⟨(i, j), rfl⟩).trans (le_max_right _ _)
    exact (hCsSpec (i, j) m hm y q hq).trans (mul_le_mul_of_nonneg_right hLe (Real.exp_pos _).le)
  · intro i j h ν hh hν m hm y q hq
    have hLe : C_t (i, j) ≤ C_tail := (hCtMax ⟨(i, j), rfl⟩).trans (le_max_right _ _)
    exact (hCtSpec (i, j) hh hν m hm y q hq).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe (Real.exp_pos _).le)
        (Real.rpow_nonneg hh.1.le _))

end UniversalSlotKernels

#print axioms subBall_average_perturbation_le
#print axioms subBall_cone_margin_of_perturbation
#print axioms continuum_transport_shift_jet_split
#print axioms univGrowingMenu_cutSlot_and_tail_price

end CriticalEmbedding.Feedback.Neon2TransportSubBallKernels
