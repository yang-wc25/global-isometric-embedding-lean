import CriticalEmbedding.Feedback.Neon2FullRadialSubBall
import CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
import CriticalEmbedding.Feedback.Neon2TransportPacketAssembly

/-!
# Zero-`Coefficients/` Room Transport Menu, Center-Free Sub-Ball Quadrature & Positive Neumann Solver (`Neon2MainRoomTransportMenu`)

Pure zero-`Coefficients/` assembly bridge connecting `Neon2FullRadialSubBall`,
`Neon2ContinuumTransportMenu`, `Neon2NeumannMeanRefinement`, `Neon2SubBallQuadrature`, and
`Neon2TransportPacketAssembly`:

1. **`exists_rescaled_subBall_quadrature_price_any_center`**:
   Invokes `exists_rescaled_joint_angular_spatial_price` at `a := 0` and translates the angular
   argument `p ↦ a + p` via `iteratedFDeriv_comp_add_left`, proving that the joint angular-spatial
   quadrature constants `(A, E)` are **100% independent of the per-room sub-ball center `a`**
   (pure Stage-A constants!).
2. **`convex_half_subBall_open_cover`**:
   For any compact convex `K ⊆ W` with `0 ∈ interior K`, `t₀ ∈ (1 / 2 : ℝ) • K`, and
   `0 < ρ_sub ≤ c_sub / 2 ≤ 1 / 4`, constructs the open neighborhood
   `Ω_ang := (fun u => t₀ + (2 * ρ_sub) • u) '' interior K` satisfying
   `K_ang := (fun u => t₀ + ρ_sub • u) '' K ⊆ Ω_ang ⊆ (fun u => t₀ + (2 * ρ_sub) • u) '' K ⊆ K`,
   providing the exact open angular domain required by `exists_global_room_transport_menu`.
3. **`subBall_neumann_positive_solve`**:
   Combines any linear depth-0 right-inverse `Solve_lin` (`H = L_mean M + Φ₀ t`) and any positive
   zero-mean offset `(c_base, M_base)` (`0 = L_mean M_base + Φ₀ c_base`,
   `1 ≤ c_base + (Solve_lin T_demand).1`) via `neumann_depth0_transport_mean_solve` on
   `T_0 := T_demand - R_cont c_base`, delivering smooth `(t_tot, M_tot)` with exact `K`-step
   continuum residual `≤ (C_R * C_S * θ)^K * B₀`, uniform `(J_out + 1)` jet bounds, AND strict
   positivity floor `1 / 2 ≤ t_tot a x` everywhere on `O`!
4. **`exists_subBall_neumann_positivity_cap`**:
   Pre-state amplitude cap guaranteeing the positivity threshold of `subBall_neumann_positive_solve`
   for any ratio `(d / b) ≤ C_rat * h ^ θ_exp` (covering both Band 0 and Band 1).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Pointwise
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainRoomTransportMenu

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Center-Independent Rescaled Sub-Ball Quadrature & Open Sub-Ball Cover -/

section CenterFreeQuadratureAndOpenCover

/-- **Center-Independent Rescaled Joint Angular-Spatial Quadrature**:
Shifts `F ((p, z), y)` by `(a, 0, 0)` and invokes `exists_rescaled_joint_angular_spatial_price`
at `a := 0`, so `(A, E)` depend ONLY on `(μ, coords, cap, R_cut, c_gauss, P, N, J)` and are
**100% independent of the per-room sub-ball center `a`**! -/
theorem exists_rescaled_subBall_quadrature_price_any_center
    {n : ℕ} {Θ σ B : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype σ] [DecidableEq σ]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (cap : ℝ)
    (R_cut : ℝ) (hRcut : 0 ≤ R_cut)
    (c_gauss : ℝ) (hc : 0 < c_gauss) (P N J : ℕ) :
    ∃ A ≥ (0 : ℝ), ∃ E_q ≥ (0 : ℝ),
      ∀ (a : EuclideanSpace ℝ σ) (c : E n) (w d r : Pos), (r : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (w : ℝ) →
      ∀ (χ : E n → ℝ), ContDiff ℝ ∞ χ → ∀ (cχ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall c (R_cut * (w : ℝ)) →
      ∀ (F : ((EuclideanSpace ℝ σ × E n) × E n) → B), ContDiff ℝ ∞ F →
      ∀ M ≥ (0 : ℝ),
      (∀ p ∈ contractedAngularBody coords a cap, ∀ u : E n, ∀ y : E n, ∀ q ≤ max (P + 1 + J) (J + N + n + 1),
        let m₀ : Fin n → ℤ := fun i => ⌊-(c i / (r : ℝ))⌋
        let c₀ : E n := physicalLatticeSite (r : ℝ) m₀
        let F_unit : ((EuclideanSpace ℝ σ × E n) × E n) → B :=
          fun trip => χ (c₀ + (w : ℝ) • trip.1.2) • F ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
        ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M * Real.exp (-c_gauss * ‖y‖ ^ 2)) →
      let sites := physicalLatticeSites (tsupport χ) cχ r
      ∀ L : ℕ,
      ∀ R : ∀ _i : ↥sites, PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      ∀ _R_def : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      ∀ ρ ∈ Icc (0 : ℝ) cap,
      let key := fun θ => a + ρ • angularVector coords θ
      ∀ x : E n, ∀ k ≤ J,
        (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun q =>
          angularSiteSample sites r d R key χ F q -
          angularSiteContinuum μ key χ F d q) x‖ ≤
          A * M * ρ ^ (P + 1) + E_q * M * ((r : ℝ) / (d : ℝ)) ^ N := by
  obtain ⟨A, hA, E_q, hE, hZero⟩ :=
    exists_rescaled_joint_angular_spatial_price (n := n) (B := B) μ coords cc 0 cap R_cut hRcut c_gauss hc P N J
  refine ⟨A, hA, E_q, hE, ?_⟩
  intro a c w d r hrd hdw χ sχ cχ hχSub F sF M hM hFjet sites L R R_def ρ hρ key x k hk
  let F_shift : ((EuclideanSpace ℝ σ × E n) × E n) → B := fun trip => F ((a + trip.1.1, trip.1.2), trip.2)
  have sFshift : ContDiff ℝ ∞ F_shift :=
    sF.comp (((contDiff_const.add (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)).prodMk
      contDiff_snd)
  let m₀ : Fin n → ℤ := fun i => ⌊-(c i / (r : ℝ))⌋
  let c₀ : E n := physicalLatticeSite (r : ℝ) m₀
  let F_unit : ((EuclideanSpace ℝ σ × E n) × E n) → B :=
    fun trip => χ (c₀ + (w : ℝ) • trip.1.2) • F ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
  let F_shift_unit : ((EuclideanSpace ℝ σ × E n) × E n) → B :=
    fun trip => χ (c₀ + (w : ℝ) • trip.1.2) • F_shift ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
  have hShiftEq : F_shift_unit = fun trip => F_unit (((a, (0 : E n)), (0 : E n)) + trip) := by
    funext ⟨⟨p, u⟩, y⟩
    simp [F_shift_unit, F_unit, F_shift]
  have hJet0 : ∀ p ∈ contractedAngularBody coords 0 cap, ∀ u : E n, ∀ y : E n,
      ∀ q ≤ max (P + 1 + J) (J + N + n + 1),
      ‖iteratedFDeriv ℝ q F_shift_unit ((p, u), y)‖ ≤ M * Real.exp (-c_gauss * ‖y‖ ^ 2) := by
    intro p hp u y q hq
    rw [hShiftEq, iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F_unit) q ((a, (0 : E n)), (0 : E n)) ((p, u), y)]
    have hpA : a + p ∈ contractedAngularBody coords a cap := by
      rcases hp with ⟨⟨s, θ⟩, hs, rfl⟩
      refine ⟨(s, θ), hs, ?_⟩
      simp only [zero_add]
    have hpt : ((a, (0 : E n)), (0 : E n)) + ((p, u), y) = ((a + p, u), y) := by simp
    rw [hpt]
    exact hFjet (a + p) hpA u y q hq
  have hRes := hZero c w d r hrd hdw χ sχ cχ hχSub F_shift sFshift M hM hJet0 L R R_def ρ hρ x k hk
  have hFunEq :
      (fun q => angularSiteSample sites r d R (fun θ => (0 : EuclideanSpace ℝ σ) + ρ • angularVector coords θ) χ F_shift q -
        angularSiteContinuum μ (fun θ => (0 : EuclideanSpace ℝ σ) + ρ • angularVector coords θ) χ F_shift d q) =
      (fun q => angularSiteSample sites r d R key χ F q - angularSiteContinuum μ key χ F d q) := by
    funext q
    simp only [angularSiteSample, angularSiteContinuum, angularIntegral, F_shift, key, zero_add]
  rwa [hFunEq] at hRes

/-- **Open Sub-Ball Neighborhood Cover for `exists_global_room_transport_menu`**:
Given compact convex `K ⊆ W` with `0 ∈ interior K`, `t₀ ∈ (1 / 2 : ℝ) • K`, and `0 < ρ_sub ≤ 1 / 4`,
the open set `Ω_ang := (fun u => t₀ + (2 * ρ_sub) • u) '' interior K` satisfies
`K_ang := (fun u => t₀ + ρ_sub • u) '' K ⊆ Ω_ang ⊆ (fun u => t₀ + (2 * ρ_sub) • u) '' K ⊆ K`! -/
theorem convex_half_subBall_open_cover {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set W} (hConv : Convex ℝ K) (hZero : (0 : W) ∈ interior K)
    {t₀ : W} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • K) {ρ_sub : ℝ} (hρpos : 0 < ρ_sub) (hρle : ρ_sub ≤ 1 / 4) :
    let K_ang : Set W := (fun u => t₀ + ρ_sub • u) '' K
    let Ω_ang : Set W := (fun u => t₀ + (2 * ρ_sub) • u) '' interior K
    IsOpen Ω_ang ∧ K_ang ⊆ Ω_ang ∧
    Ω_ang ⊆ (fun u => t₀ + (2 * ρ_sub) • u) '' K ∧
    (fun u => t₀ + (2 * ρ_sub) • u) '' K ⊆ K := by
  intro K_ang Ω_ang
  have h2ρPos : 0 < 2 * ρ_sub := by linarith only [hρpos]
  have h2ρHalf : 2 * ρ_sub ≤ 1 / 2 := by linarith only [hρle]
  have hOpenMap : IsOpenMap (fun u : W => t₀ + (2 * ρ_sub) • u) :=
    (Homeomorph.addLeft t₀).isOpenMap.comp (Homeomorph.smulOfNeZero (2 * ρ_sub) h2ρPos.ne').isOpenMap
  have hOpen : IsOpen Ω_ang := hOpenMap _ isOpen_interior
  have hHalfInt (u : W) (hu : u ∈ K) : (1 / 2 : ℝ) • u ∈ interior K := by
    let U : Set W := (fun y : W => (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • y) '' interior K
    have hOpenU : IsOpen U :=
      ((Homeomorph.addLeft ((1 / 2 : ℝ) • u)).isOpenMap.comp
        (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenMap) _ isOpen_interior
    have hUsub : U ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩
      exact hConv hu (interior_subset hy) (by norm_num) (by norm_num) (by norm_num)
    have hMem : (1 / 2 : ℝ) • u ∈ U := ⟨0, hZero, by simp⟩
    exact (IsOpen.subset_interior_iff hOpenU).mpr hUsub hMem
  have hKangSub : K_ang ⊆ Ω_ang := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(1 / 2 : ℝ) • u, hHalfInt u hu, ?_⟩
    dsimp only
    rw [smul_smul, show 2 * ρ_sub * (1 / 2 : ℝ) = ρ_sub by ring]
  have hΩsub : Ω_ang ⊆ (fun u => t₀ + (2 * ρ_sub) • u) '' K := Set.image_mono interior_subset
  have hMaps := (convex_half_subBall_mapsTo hConv (interior_subset hZero) ht₀ h2ρPos h2ρHalf).1
  have hInK : (fun u => t₀ + (2 * ρ_sub) • u) '' K ⊆ K := by
    rintro _ ⟨u, hu, rfl⟩; exact hMaps hu
  exact ⟨hOpen, hKangSub, hΩsub, hInK⟩

end CenterFreeQuadratureAndOpenCover

/-! ## Section 2: Positive-Offset Continuum Neumann Refinement -/

section PositiveNeumannRefinement

variable {n : ℕ} {I B M_sp : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup M_sp] [NormedSpace ℝ M_sp]

local notation "X" => E n

/-- **Positive-Offset `K`-Step Continuum Neumann Refinement (`subBall_neumann_positive_solve`)**:
Given a linear depth-0 algebraic solver `Solve_lin` (`H = L_mean M + Φ₀ t`) and a positive
zero-mean offset `(c_base, M_base)` (`0 = L_mean M_base + Φ₀ c_base`,
`1 ≤ c_base + (Solve_lin T_demand).1`), applies `neumann_depth0_transport_mean_solve` to
`T_0 := T_demand - R_cont c_base` and outputs smooth `(t_tot, M_tot)` with:
- Exact `K`-step continuum residual `≤ (C_R * C_S * θ)^K * (B_demand + C_R * θ * B_base)`,
- Uniform `(J_out + 1)` jet bounds on `t_tot` and `M_tot`, AND
- Strict positivity floor `1 / 2 ≤ t_tot a x` everywhere on `O`! -/
theorem subBall_neumann_positive_solve
    (O : Set X) (opO : IsOpen O) (w : Pos)
    (K J_out : ℕ) (hK : 1 ≤ K)
    (Solve_lin : (X → B) → (I → X → ℝ) × (X → M_sp))
    (L_mean : (X → M_sp) → (X → B))
    (Φ₀ R_cont : (I → X → ℝ) → (X → B))
    (hSolve_add : ∀ T₁ T₂ a x,
      (Solve_lin (fun y => T₁ y - T₂ y)).1 a x = (Solve_lin T₁).1 a x - (Solve_lin T₂).1 a x)
    (hL_add : ∀ M₁ M₂ x, L_mean (fun y => M₁ y + M₂ y) x = L_mean M₁ x + L_mean M₂ x)
    (hL_zero : ∀ x, L_mean (fun _ => 0) x = 0)
    (hΦ_add : ∀ t₁ t₂ x, Φ₀ (fun a y => t₁ a y + t₂ a y) x = Φ₀ t₁ x + Φ₀ t₂ x)
    (hΦ_zero : ∀ x, Φ₀ (fun _ _ => 0) x = 0)
    (hR_add : ∀ t₁ t₂ x, R_cont (fun a y => t₁ a y + t₂ a y) x = R_cont t₁ x + R_cont t₂ x)
    (hR_zero : ∀ x, R_cont (fun _ _ => 0) x = 0)
    (C_S C_M C_R θ : ℝ) (hCS : 0 ≤ C_S) (hCM : 0 ≤ C_M) (hCR : 0 ≤ C_R) (hθ : 0 ≤ θ)
    (hExact : ∀ (T : X → B), ContDiffOn ℝ ∞ T O → ∀ x ∈ O,
      T x = L_mean (Solve_lin T).2 x + Φ₀ (Solve_lin T).1 x)
    (hSolveSmooth : ∀ (T : X → B), ContDiffOn ℝ ∞ T O →
      (∀ a, ContDiffOn ℝ ∞ ((Solve_lin T).1 a) O) ∧ ContDiffOn ℝ ∞ ((Solve_lin T).2) O)
    (hSolveJet : ∀ j ≤ J_out + K, ∀ (T : X → B) (B_T : ℝ),
      ContDiffOn ℝ ∞ T O → WeightedJetBound j w O T B_T →
      (∀ a, WeightedJetBound j w O ((Solve_lin T).1 a) (C_S * B_T)) ∧
        WeightedJetBound j w O ((Solve_lin T).2) (C_M * B_T))
    (hRSmooth : ∀ (t : I → X → ℝ), (∀ a, ContDiffOn ℝ ∞ (t a) O) → ContDiffOn ℝ ∞ (R_cont t) O)
    (hRJet : ∀ j ≤ J_out + K, ∀ (t : I → X → ℝ) (B_t : ℝ),
      (∀ a, ContDiffOn ℝ ∞ (t a) O) → (∀ a, WeightedJetBound (j + 1) w O (t a) B_t) →
      WeightedJetBound j w O (R_cont t) (C_R * θ * B_t))
    (c_base : I → X → ℝ) (M_base : X → M_sp) (B_base B_Mbase : ℝ)
    (hBbase : 0 ≤ B_base)
    (hcBaseSm : ∀ a, ContDiffOn ℝ ∞ (c_base a) O) (hMBaseSm : ContDiffOn ℝ ∞ M_base O)
    (hcBaseJet : ∀ a, WeightedJetBound (J_out + K + 1) w O (c_base a) B_base)
    (hMBaseJet : WeightedJetBound (J_out + 1) w O M_base B_Mbase)
    (hBaseCancel : ∀ x ∈ O, L_mean M_base x + Φ₀ c_base x = 0)
    (T_demand : X → B) (B_demand : ℝ)
    (hTdSm : ContDiffOn ℝ ∞ T_demand O)
    (hTdJet : WeightedJetBound (J_out + K) w O T_demand B_demand)
    (hFloor : ∀ a, ∀ x ∈ O, 1 ≤ c_base a x + (Solve_lin T_demand).1 a x)
    (hContr : C_R * C_S * θ ≤ 1 / 2)
    (hPosCap : C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) ≤ 1 / 2) :
    let B₀ : ℝ := B_demand + C_R * θ * B_base
    ∃ (t_tot : I → X → ℝ) (M_tot : X → M_sp),
      (∀ a, ContDiffOn ℝ ∞ (t_tot a) O) ∧
      ContDiffOn ℝ ∞ M_tot O ∧
      WeightedJetBound J_out w O
        (fun x => T_demand x - (L_mean M_tot x + (Φ₀ t_tot x + R_cont t_tot x)))
        ((C_R * C_S * θ) ^ K * B₀) ∧
      (∀ a, WeightedJetBound (J_out + 1) w O (t_tot a) (B_base + 2 * C_S * B₀)) ∧
      WeightedJetBound (J_out + 1) w O M_tot (B_Mbase + 2 * C_M * B₀) ∧
      (∀ a, ∀ x ∈ O, (1 / 2 : ℝ) ≤ t_tot a x) := by
  intro B₀
  have hRcSm : ContDiffOn ℝ ∞ (R_cont c_base) O := hRSmooth c_base hcBaseSm
  have hRcJet : WeightedJetBound (J_out + K) w O (R_cont c_base) (C_R * θ * B_base) :=
    hRJet (J_out + K) le_rfl c_base B_base hcBaseSm hcBaseJet
  let T₀ : X → B := fun x => T_demand x - R_cont c_base x
  have hT₀Sm : ContDiffOn ℝ ∞ T₀ O := hTdSm.sub hRcSm
  have hT₀Jet : WeightedJetBound (J_out + K) w O T₀ B₀ := by
    refine ⟨add_nonneg hTdJet.1 hRcJet.1, fun j hj x hx => ?_⟩
    have hSub : iteratedFDeriv ℝ j T₀ x = iteratedFDeriv ℝ j T_demand x - iteratedFDeriv ℝ j (R_cont c_base) x :=
      iteratedFDeriv_sub_apply ((hTdSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp))
        ((hRcSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp))
    rw [hSub]
    calc
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j T_demand x - iteratedFDeriv ℝ j (R_cont c_base) x‖
          ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j T_demand x‖ + ‖iteratedFDeriv ℝ j (R_cont c_base) x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg w.property.le j)
      _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j T_demand x‖ +
            (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (R_cont c_base) x‖ := by ring
      _ ≤ B_demand + C_R * θ * B_base := add_le_add (hTdJet.2 j hj x hx) (hRcJet.2 j hj x hx)
  obtain ⟨t_lin, M_lin, htLinSm, hMLinSm, hResLin, hSmallLin⟩ :=
    neumann_depth0_transport_mean_solve (I := I) O opO w K J_out hK Solve_lin L_mean Φ₀ R_cont
      hL_add hL_zero hΦ_add hΦ_zero hR_add hR_zero C_S C_M C_R θ hCS hCM hCR hθ
      hExact hSolveSmooth hSolveJet hRSmooth (fun j hj => hRJet j hj.le) T₀ B₀ hT₀Sm hT₀Jet
  obtain ⟨htLinJet, hMLinJet, htLinDiff⟩ := hSmallLin hContr
  let t_tot : I → X → ℝ := fun a x => c_base a x + t_lin a x
  let M_tot : X → M_sp := fun x => M_base x + M_lin x
  have htTotSm (a : I) : ContDiffOn ℝ ∞ (t_tot a) O := (hcBaseSm a).add (htLinSm a)
  have hMTotSm : ContDiffOn ℝ ∞ M_tot O := hMBaseSm.add hMLinSm
  -- 1. Residual agrees identically with `T₀ - (L_mean M_lin + Φ₀ t_lin + R_cont t_lin)` on `O`
  have hResEqOn : EqOn
      (fun x => T_demand x - (L_mean M_tot x + (Φ₀ t_tot x + R_cont t_tot x)))
      (fun x => T₀ x - (L_mean M_lin x + (Φ₀ t_lin x + R_cont t_lin x))) O := by
    intro x hx
    dsimp only [T₀, t_tot, M_tot]
    rw [hL_add M_base M_lin x, hΦ_add c_base t_lin x, hR_add c_base t_lin x]
    have hCan := hBaseCancel x hx
    have hRe : L_mean M_base x + L_mean M_lin x + (Φ₀ c_base x + Φ₀ t_lin x + (R_cont c_base x + R_cont t_lin x)) =
        (L_mean M_base x + Φ₀ c_base x) + (R_cont c_base x + (L_mean M_lin x + (Φ₀ t_lin x + R_cont t_lin x))) := by abel
    rw [hRe, hCan, zero_add]
    abel
  have hResTot : WeightedJetBound J_out w O
      (fun x => T_demand x - (L_mean M_tot x + (Φ₀ t_tot x + R_cont t_tot x)))
      ((C_R * C_S * θ) ^ K * B₀) := by
    refine ⟨hResLin.1, fun j hj x hx => ?_⟩
    have hEv : (fun y => T_demand y - (L_mean M_tot y + (Φ₀ t_tot y + R_cont t_tot y))) =ᶠ[𝓝 x]
        (fun y => T₀ y - (L_mean M_lin y + (Φ₀ t_lin y + R_cont t_lin y))) :=
      Filter.eventuallyEq_of_mem (opO.mem_nhds hx) hResEqOn
    rw [(hEv.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hResLin.2 j hj x hx
  -- 2. `(J_out + 1)` jet bounds on `t_tot` and `M_tot`
  have htTotJet (a : I) : WeightedJetBound (J_out + 1) w O (t_tot a) (B_base + 2 * C_S * B₀) := by
    refine ⟨add_nonneg hBbase (htLinJet a).1, fun j hj x hx => ?_⟩
    have hAdd : iteratedFDeriv ℝ j (t_tot a) x = iteratedFDeriv ℝ j (c_base a) x + iteratedFDeriv ℝ j (t_lin a) x :=
      iteratedFDeriv_add_apply (((hcBaseSm a).contDiffAt (opO.mem_nhds hx)).of_le (by simp))
        (((htLinSm a).contDiffAt (opO.mem_nhds hx)).of_le (by simp))
    rw [hAdd]
    calc
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (c_base a) x + iteratedFDeriv ℝ j (t_lin a) x‖
          ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j (c_base a) x‖ + ‖iteratedFDeriv ℝ j (t_lin a) x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le j)
      _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (c_base a) x‖ + (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (t_lin a) x‖ := by ring
      _ ≤ B_base + 2 * C_S * B₀ := add_le_add ((hcBaseJet a).2 j (by omega) x hx) ((htLinJet a).2 j hj x hx)
  have hMTotJet : WeightedJetBound (J_out + 1) w O M_tot (B_Mbase + 2 * C_M * B₀) := by
    refine ⟨add_nonneg hMBaseJet.1 hMLinJet.1, fun j hj x hx => ?_⟩
    have hAdd : iteratedFDeriv ℝ j M_tot x = iteratedFDeriv ℝ j M_base x + iteratedFDeriv ℝ j M_lin x :=
      iteratedFDeriv_add_apply ((hMBaseSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp))
        ((hMLinSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp))
    rw [hAdd]
    calc
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j M_base x + iteratedFDeriv ℝ j M_lin x‖
          ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j M_base x‖ + ‖iteratedFDeriv ℝ j M_lin x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le j)
      _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j M_base x‖ + (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j M_lin x‖ := by ring
      _ ≤ B_Mbase + 2 * C_M * B₀ := add_le_add (hMBaseJet.2 j hj x hx) (hMLinJet.2 j hj x hx)
  -- 3. Strict positivity floor `1 / 2 ≤ t_tot a x`
  have hPosTot (a : I) (x : X) (hx : x ∈ O) : (1 / 2 : ℝ) ≤ t_tot a x := by
    have hSolRc := (hSolveJet 0 (Nat.zero_le _) (R_cont c_base) (C_R * θ * B_base) hRcSm
      ⟨hRcJet.1, fun j hj => hRcJet.2 j (by omega)⟩).1 a
    have hRcPt : |(Solve_lin (R_cont c_base)).1 a x| ≤ C_S * (C_R * θ * B_base) := by
      have h0 := hSolRc.2 0 le_rfl x hx
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hDiffPt : |t_lin a x - (Solve_lin T₀).1 a x| ≤ 2 * C_R * C_S ^ 2 * θ * B₀ :=
      htLinDiff a x hx
    have hSplit : t_tot a x = (c_base a x + (Solve_lin T_demand).1 a x) -
        (Solve_lin (R_cont c_base)).1 a x + (t_lin a x - (Solve_lin T₀).1 a x) := by
      have hAddS := hSolve_add T_demand (R_cont c_base) a x
      change c_base a x + t_lin a x = _
      linarith only [hAddS]
    have h1 := hFloor a x hx
    have h2 : (Solve_lin (R_cont c_base)).1 a x ≤ C_S * (C_R * θ * B_base) := (abs_le.mp hRcPt).2
    have h3 : -(2 * C_R * C_S ^ 2 * θ * B₀) ≤ t_lin a x - (Solve_lin T₀).1 a x := (abs_le.mp hDiffPt).1
    have hAlg : C_S * (C_R * θ * B_base) + 2 * C_R * C_S ^ 2 * θ * B₀ =
        C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) := by
      dsimp only [B₀]; ring
    linarith only [hSplit, h1, h2, h3, hAlg, hPosCap]
  exact ⟨t_tot, M_tot, htTotSm, hMTotSm, hResTot, htTotJet, hMTotJet, hPosTot⟩

/-- Pre-state amplitude cap guaranteeing BOTH contraction (`C_R * C_S * (d / b) ≤ 1 / 2`) AND
positivity (`C_R * C_S * (d / b) * (B_base + 2 * C_S * (B_demand + C_R * (d / b) * B_base)) ≤ 1 / 2`)
for `subBall_neumann_positive_solve` under any ratio `(d / b) ≤ C_rat * h ^ θ_exp`. -/
theorem exists_subBall_neumann_positivity_cap
    (C_rat θ_exp C_R C_S B_base B_demand : ℝ)
    (hCrat : 0 ≤ C_rat) (hθ : 0 < θ_exp)
    (hCR : 0 ≤ C_R) (hCS : 0 ≤ C_S) (hBb : 0 ≤ B_base) (hBd : 0 ≤ B_demand) :
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ C_rat * h ^ θ_exp →
        C_R * C_S * θ ≤ 1 / 2 ∧
        C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) ≤ 1 / 2 := by
  let M : ℝ := max 1 (2 * C_R * C_S * (1 + B_base + 2 * C_S * (B_demand + C_R * C_rat * B_base)) * C_rat + 1)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let cVal : ℝ := M⁻¹ ^ (θ_exp⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hMpos) _
  have hc1 : cVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hMpos.le) (inv_le_one_of_one_le₀ hM1) (inv_nonneg.mpr hθ.le)
  refine ⟨⟨cVal, hcPos⟩, hc1, fun h hh hle θ hθ0 hθle => ?_⟩
  have hh1 : h ≤ 1 := hle.trans hc1
  have hPow : h ^ θ_exp ≤ M⁻¹ := by
    calc
      h ^ θ_exp ≤ cVal ^ θ_exp := Real.rpow_le_rpow hh.le hle hθ.le
      _ = (M⁻¹) ^ (θ_exp⁻¹ * θ_exp) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hMpos.le)]
      _ = M⁻¹ := by rw [inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hPow1 : h ^ θ_exp ≤ 1 := Real.rpow_le_one hh.le hh1 hθ.le
  have hθCrat : θ ≤ C_rat := hθle.trans (mul_le_of_le_one_right hCrat hPow1)
  let K_tot : ℝ := 1 + B_base + 2 * C_S * (B_demand + C_R * C_rat * B_base)
  have hKtot1 : 1 ≤ K_tot := by dsimp only [K_tot]; linarith only [hBb, show 0 ≤ 2 * C_S * (B_demand + C_R * C_rat * B_base) by positivity]
  have hProd : 2 * C_R * C_S * K_tot * (C_rat * h ^ θ_exp) ≤ 1 := by
    have hLeM : 2 * C_R * C_S * K_tot * C_rat ≤ M := by
      have h2 : 2 * C_R * C_S * K_tot * C_rat + 1 ≤ M := le_max_right 1 _
      linarith only [h2]
    calc
      2 * C_R * C_S * K_tot * (C_rat * h ^ θ_exp)
          = (2 * C_R * C_S * K_tot * C_rat) * h ^ θ_exp := by ring
      _ ≤ M * M⁻¹ := mul_le_mul hLeM hPow (Real.rpow_nonneg hh.le _) hMpos.le
      _ = 1 := mul_inv_cancel₀ hMpos.ne'
  have hBig : C_R * C_S * θ * K_tot ≤ 1 / 2 := by
    have h1 : C_R * C_S * θ * K_tot ≤ C_R * C_S * (C_rat * h ^ θ_exp) * K_tot := by
      have : 0 ≤ C_R * C_S * K_tot := by positivity
      nlinarith only [hθle, this]
    linarith only [h1, hProd]
  have hSmallF : B_base + 2 * C_S * (B_demand + C_R * θ * B_base) ≤ K_tot := by
    dsimp only [K_tot]
    have h1 : C_R * θ * B_base ≤ C_R * C_rat * B_base := by
      have : 0 ≤ C_R * B_base := mul_nonneg hCR hBb
      nlinarith only [hθCrat, this]
    have h2 : 2 * C_S * (B_demand + C_R * θ * B_base) ≤ 2 * C_S * (B_demand + C_R * C_rat * B_base) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)
    linarith only [h2]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ C_R * C_S * θ := by positivity
    nlinarith only [hKtot1, hBig, hnn]
  · exact (mul_le_mul_of_nonneg_left hSmallF (by positivity)).trans hBig

end PositiveNeumannRefinement

#print axioms exists_rescaled_subBall_quadrature_price_any_center
#print axioms convex_half_subBall_open_cover
#print axioms subBall_neumann_positive_solve
#print axioms exists_subBall_neumann_positivity_cap

end CriticalEmbedding.Feedback.Neon2MainRoomTransportMenu
