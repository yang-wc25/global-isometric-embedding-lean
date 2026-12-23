import CriticalEmbedding.Feedback.Neon2MainTransportBandSolver
import CriticalEmbedding.Feedback.Neon2MainRoomTransportMenu

/-!
# Zero-`Coefficients/` Exact-Radius Sub-Ball Quadrature & Room Continuum Transport Solver (`Neon2MainRoomTransportSolver`)

Pure zero-`Coefficients/` module bridging `Neon2MainContinuumKernel`, `Neon2MainTransportSingleBand`,
`Neon2MainTransportBandSolver`, and `Neon2MainRoomTransportMenu` directly to the two-band transport
assembler (`Neon2MainTransportAssemble`):

1. **Section 1 — Exact-Radius Center-Independent Rescaled Sub-Ball Quadrature**:
   - `exists_joint_angular_spatial_price_exact_radius` & `exists_rescaled_subBall_quadrature_exact_radius`:
     Quantifies BOTH `(a : Ang)` and `(ρ : ℝ)` (`0 ≤ ρ`) **INSIDE** `∃ A ≥ 0, ∃ E_q ≥ 0`, requiring
     the mixed derivative bound `hFjet` ONLY on `p ∈ contractedAngularBody coords a ρ` (strictly
     inside the room's resonance-free sub-ball!).
2. **Section 2 — Zero-Bump-Derivative `Ang × E n` Extension & Global Guard-Squared Extension**:
   - `smooth_ang_space_extension_in_compactMarkBox`: extends any room-local smooth mark map
     `q_room : Ang × E n → MarkParam J n` on `Ω_ang ×ˢ O` into a globally `C^∞` map staying inside
     `compactMarkBox` everywhere and agreeing identically with `q_room` on an **open neighborhood**
     of compact `K_ang ×ˢ Q_χ` (so NO bump derivatives ever enter `hFjet`!).
   - `guardedSqExt`: extends `guard x ^ 2 * s x` smoothly by `0` outside open `O` (`tsupport guard ⊆ O`)
     with explicit global `WeightedJetBound`.
3. **Section 3 — Room-Level `cutSlotChartForm`, Continuum Transport Operator & Discrete Quadrature Error**:
   - `cutSlotChartForm` (`_apply`, `_symm`, `_eq_zero_of_notMem_tsupport`, `_smooth`):
     exact `ChartForm (E n)` lift of `PolynomialMark.cutSlot`.
   - `room_continuum_transport_spec`: constructs `Φ_cut_chart` via `angularSiteContinuum` over
     probability measure `μ`, proving symmetry, additivity, zero, global `C^∞` smoothness, compact
     support in `closedBall c ((R_g + R_pad) * w)`, and pure Stage-A `C_room * θ * B_s` continuum-vs-depth-0
     `WeightedJetBound` directly feeding `manifold_transport_neumann_closure`!
   - `room_hermitian_quadrature_error`: identifies the discrete lattice-and-atom Hermitian tensor sum
     `∑ a, ∑ m, ∑ l, scaledGaussianHermitianTensor (B a m l) (mag a m l)` literally with
     `∑ a, angularSiteSample` on `(site.chart s).target` and proves the width-`d` `WeightedJetBound J_out`
     quadrature error bound directly feeding `transport_stage0_meanData_of_neumann_and_room_quadrature`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportSubBallKernels
open CriticalEmbedding.Feedback.Neon2MainRoomTransportMenu
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainTransportBandSolver

private local instance rtsDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance rtsDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance rtsFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rtsFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Exact-Radius Center-Independent Rescaled Sub-Ball Quadrature -/

section ExactRadiusQuadrature

variable {n : ℕ} {Θ σ B : Type*}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X

private theorem sum_rule_error_local {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {N : ℕ} (sites : Finset Ix)
    (r d : Pos) (R : ∀ _i : ↥sites, PositiveMomentRule μ φ N) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (x : X) («D» L c M : ℝ) (hD : 0 ≤ «D») (hL : 0 ≤ L)
    (cut : ∀ i ∈ sites, |χ (physicalLatticeSite (r : ℝ) i)| ≤ L)
    (gauss : ((r : ℝ) / (d : ℝ)) ^ n *
      (∑ i ∈ sites, Real.exp (-c * ‖siteOffset d x (physicalLatticeSite (r : ℝ) i)‖ ^ 2)) ≤ M)
    (each : ∀ i : ↥sites,
      let z := physicalLatticeSite (r : ℝ) i.val
      let y := siteOffset d x z
      ‖(∑ l, (R i).weight l • F ((key ((R i).node l), z), y)) - angularIntegral μ key F (z, y)‖ ≤
        «D» * Real.exp (-c * ‖y‖ ^ 2)) :
    ‖angularSiteSample sites r d R key χ F x - angularSiteMean μ key χ F sites r d x‖ ≤ L * «D» * M := by
  let z := physicalLatticeSite (n := n) (r : ℝ)
  let y := fun i : Ix => siteOffset d x (z i)
  let a := fun i : ↥sites => ∑ l, (R i).weight l • F ((key ((R i).node l), z i.val), y i.val)
  let b := fun i : Ix => angularIntegral μ key F (z i, y i)
  let w := ((r : ℝ) / (d : ℝ)) ^ n
  have hw : 0 ≤ w := pow_nonneg (div_nonneg r.property.le d.property.le) _
  change ‖w • (∑ i : ↥sites, χ (z i.val) • a i) - w • (∑ i ∈ sites, χ (z i) • b i)‖ ≤ _
  rw [← Finset.sum_coe_sort sites (fun i => χ (z i) • b i), ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  calc
    _ ≤ w * ∑ i : ↥sites, ‖χ (z i.val) • a i - χ (z i.val) • b i.val‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le ..) hw
    _ ≤ w * ∑ i : ↥sites, (L * «D») * Real.exp (-c * ‖y i.val‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hw
        apply Finset.sum_le_sum
        intro i _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (cut _ i.property) (each i) (norm_nonneg _) hL
    _ = (L * «D») * (w * ∑ i ∈ sites, Real.exp (-c * ‖y i‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort sites (fun i => Real.exp (-c * ‖y i‖ ^ 2))]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gauss (mul_nonneg hL hD)

private theorem angularSiteMean_smooth_local (μ : Measure Θ) [IsFiniteMeasure μ]
    (key : Θ → Ang) (ck : Continuous key) (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (S : Finset Ix) (r d : ℝ) : ContDiff ℝ ∞ (angularSiteMean μ key χ F S r d) := by
  have sH := angularIntegral_smooth μ key ck F sf
  refine ContDiff.const_smul _ (ContDiff.sum fun i _ => ?_)
  exact (sH.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _

private theorem angularSiteSample_smooth_local {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {N : ℕ}
    (S : Finset Ix) (r d : ℝ) (R : ∀ _i : ↥S, PositiveMomentRule μ φ N)
    (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (angularSiteSample S r d R key χ F) := by
  refine ContDiff.const_smul _ (ContDiff.sum fun i _ => ContDiff.const_smul _ (ContDiff.sum fun l _ => ?_))
  exact (sf.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _

private theorem angularSiteContinuum_smooth_local (μ : Measure Θ) [IsFiniteMeasure μ]
    (key : Θ → Ang) (ck : Continuous key) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (d : ℝ) :
    ContDiff ℝ ∞ (angularSiteContinuum μ key χ F d) := by
  let H := angularIntegral μ key F
  let f := fun p : X × X => χ p.1 • H (p.1, siteOffset d p.2 p.1)
  have sh := angularIntegral_smooth μ key ck F sf
  have s : ContDiff ℝ ∞ f := (sc.comp contDiff_fst).smul
    (sh.comp (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul d⁻¹)))
  have off (z : X) (hz : z ∉ tsupport χ) (x : X) : f (z, x) = 0 := by
    simp [f, image_eq_zero_of_notMem_tsupport hz]
  exact (compact_center_integral_jet (tsupport χ) compact f s off).1.const_smul _

private theorem contractedAngularBody_segment_local (coords : Θ → σ → ℝ) (a : Ang) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : t ∈ Icc (0 : ℝ) 1) (θ : Θ) :
    a + t • (ρ • angularVector coords θ) ∈ contractedAngularBody coords a ρ := by
  refine ⟨(t * ρ, θ), ⟨⟨mul_nonneg ht.1 hρ, mul_le_of_le_one_left hρ ht.2⟩, mem_univ _⟩, ?_⟩
  rw [smul_smul]

omit [DecidableEq σ] in
/-- **Exact-Radius Joint Angular-Spatial Quadrature Price**:
Identical to `PhysicalAngularSpatialQuadrature.exists_joint_angular_spatial_price` except BOTH
`a : Ang` and `ρ ≥ 0` are quantified **INSIDE** `∃ A ≥ 0, ∃ E ≥ 0`, requiring the mixed derivative
bound ONLY on `p ∈ contractedAngularBody coords a ρ`! -/
theorem exists_joint_angular_spatial_price_exact_radius (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (c : ℝ) (hc : 0 < c) (P N J : ℕ) :
    ∃ A ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ),
      ∀ (a : Ang) (ρ : ℝ), 0 ≤ ρ →
      ∀ (F : Wide → B), ContDiff ℝ ∞ F →
      ∀ M ≥ (0 : ℝ),
        (∀ p ∈ contractedAngularBody coords a ρ, ∀ z ∈ tsupport χ, ∀ y,
          ∀ q ≤ max (P + 1 + J) (J + N + n + 1),
          ‖iteratedFDeriv ℝ q F ((p, z), y)‖ ≤ M * Real.exp (-c * ‖y‖ ^ 2)) →
      ∀ r : Pos, let sites := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ,
      ∀ R : ∀ _i : ↥sites, PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      let key := fun θ => a + ρ • angularVector coords θ
      ∀ d : Pos, (r : ℝ) ≤ d → (d : ℝ) ≤ 1 → ∀ x : X, ∀ k ≤ J,
        (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun q => angularSiteSample sites r d R key χ F q -
          angularSiteContinuum μ key χ F d q) x‖ ≤
          A * M * ρ ^ (P + 1) + E * M * ((r : ℝ) / (d : ℝ)) ^ N := by
  let K := tsupport χ
  obtain ⟨«D», hD, gauss⟩ := exists_compact_physical_gaussian_mass K compact c hc
  obtain ⟨s₀, obs⟩ := isCompact_univ.exists_bound_of_continuousOn
    (angularVector_continuous coords cc).continuousOn
  let size := max 1 s₀
  have hs : 0 ≤ size := zero_le_one.trans (le_max_left ..)
  have sizes (θ : Θ) : ‖angularVector coords θ‖ ≤ size := (obs _ (mem_univ θ)).trans (le_max_right ..)
  obtain ⟨u, uc⟩ := compact.exists_bound_of_continuousOn sc.continuous.continuousOn
  let T := max 1 u
  have hT : 0 ≤ T := zero_le_one.trans (le_max_left ..)
  have scut (z : X) (hz : z ∈ K) : |χ z| ≤ T :=
    (show |χ z| ≤ u by simpa only [Real.norm_eq_abs] using uc z hz).trans (le_max_right ..)
  obtain ⟨C, hC, spatial⟩ := exists_physicalLattice_mixed_price n N
  obtain ⟨b, hb, window⟩ := exists_center_cutoff_product_price (B := B) χ compact sc (J + N + n + 1)
  let A := T * (2 * size ^ (P + 1) / (P.factorial : ℝ)) * «D»
  let I := ∫ y : X, Real.exp (-c * ‖y‖ ^ 2)
  let E := C * ((N + n + 1 + 1 : ℕ) : ℝ) * b * I
  have hi : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨A, by dsimp [A]; positivity, E, by dsimp [E]; positivity, ?_⟩
  intro a ρ hρ F sf M hM raw r sites L R key d small d₁ x k hk
  let z := physicalLatticeSite (n := n) (r : ℝ)
  have hit (i : Ix) (h : i ∈ sites) : z i ∈ K := (mem_physicalLatticeSites K compact r i).mp h
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  have nodes (θ : Θ) : key θ ∈ contractedAngularBody coords a ρ := by
    simpa only [one_smul, key] using
      contractedAngularBody_segment_local coords a hρ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) θ
  let H₀ := angularIntegral μ key F
  have sh := angularIntegral_smooth μ key ck F sf
  let H := fun p : X × X => χ p.1 • H₀ p
  have sH : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul sh
  have off (z : X) (hz : z ∉ K) (y : X) : H (z, y) = 0 := by
    simp [H, image_eq_zero_of_notMem_tsupport hz]
  let G := fun y : X => M * Real.exp (-c * ‖y‖ ^ 2)
  have joint (z : X) (hz : z ∈ K) (y : X) (j : ℕ) (hj : j ≤ J + N + n + 1) :
      ‖iteratedFDeriv ℝ j H₀ (z, y)‖ ≤ G y := by
    have h := angularIntegral_jet_price μ key ck F sf (z, y) j
      (ae_of_all _ fun θ => raw _ (nodes θ) z hz y j (hj.trans (le_max_right ..)))
    simpa only [G, probReal_univ, mul_one] using h
  have cut := window H₀ sh G (fun y => mul_nonneg hM (Real.exp_pos _).le) joint
  let Efun := physicalLatticeError sites r d H
  let sample := angularSiteSample sites r d R key χ F
  let mean := angularSiteMean μ key χ F sites r d
  let continuum := angularSiteContinuum μ key χ F d
  have ss := angularSiteSample_smooth_local sites (r : ℝ) (d : ℝ) R key χ F sf
  have sm := angularSiteMean_smooth_local μ key ck χ F sf sites (r : ℝ) (d : ℝ)
  have scont := angularSiteContinuum_smooth_local μ key ck χ sc compact F sf d
  have spatialBound : (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k Efun x‖ ≤ E * M * ((r : ℝ) / (d : ℝ)) ^ N := by
    have gInt : Integrable (fun y : X => b * G y) := ((integrable_floor_gaussian n hc).const_mul M).const_mul b
    have result := spatial K compact r B H sH off J (fun y => b * G y) gInt cut d small d₁ d d.property.le k hk x
    rw [div_self d.property.ne', one_pow, one_mul] at result
    apply result.trans_eq
    dsimp only [G, E, I]
    rw [integral_const_mul, integral_const_mul]
    ring
  have sampledBound : (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k sample x - iteratedFDeriv ℝ k mean x‖ ≤
      A * M * ρ ^ (P + 1) := by
    let U := (2 * M * size ^ (P + 1) / (P.factorial : ℝ)) * ρ ^ (P + 1)
    have hu : 0 ≤ U := mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg hs _)) (Nat.cast_nonneg _))
      (pow_nonneg hρ _)
    have g := gauss r d small d₁ x sites hit
    have bySite (i : ↥sites) := fixedSite_rule_error coords cc (R i) F sf k (z i.val) (siteOffset d x (z i.val))
      a ρ size M c hρ hM sizes (fun θ t ht => raw _ (contractedAngularBody_segment_local coords a hρ ht θ)
        _ (hit _ i.property) _ _ ((Nat.add_le_add_left hk (P + 1)).trans (le_max_left ..)))
    have finite := sum_rule_error_local sites r d R key χ (angularSiteJet F k) x U T c «D» hu hT
      (fun i hi => scut _ (hit i hi)) g bySite
    have scale : (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k sample x - iteratedFDeriv ℝ k mean x‖ =
        ‖(d : ℝ) ^ k • (iteratedFDeriv ℝ k sample x - iteratedFDeriv ℝ k mean x)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg d.property.le _)]
    rw [scale, smul_sub, angularSiteSample_jet sites r d R key χ F sf k x,
      angularSiteMean_jet μ key ck χ F sf sites r d k x]
    exact finite.trans_eq (by dsimp only [U, A]; ring)
  have gap : iteratedFDeriv ℝ k Efun x = iteratedFDeriv ℝ k mean x - iteratedFDeriv ℝ k continuum x :=
    iteratedFDeriv_sub_apply (sm.contDiffAt.of_le (by simp)) (scont.contDiffAt.of_le (by simp))
  have total : iteratedFDeriv ℝ k (fun q => sample q - continuum q) x =
      (iteratedFDeriv ℝ k sample x - iteratedFDeriv ℝ k mean x) + iteratedFDeriv ℝ k Efun x := by
    rw [gap, sub_add_sub_cancel]
    exact iteratedFDeriv_sub_apply (ss.contDiffAt.of_le (by simp)) (scont.contDiffAt.of_le (by simp))
  change (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun q => sample q - continuum q) x‖ ≤ _
  rw [total]
  exact ((mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg d.property.le _)).trans_eq
    (mul_add ..)).trans (add_le_add sampledBound spatialBound)

omit [DecidableEq σ] in
/-- **Exact-Radius Center-Independent Rescaled Sub-Ball Quadrature Price**:
Rescales `exists_joint_angular_spatial_price_exact_radius` to arbitrary room center `c`, room scale
`w > 0`, and sub-ball `(a, ρ)` (`0 ≤ ρ`). The pure Stage-A constants `(A, E_q)` are 100% independent
of `(a, ρ, c, w, d, r, χ, F, M, R, x)`, and `hFjet` is ONLY required for `p ∈ contractedAngularBody coords a ρ`
and `c₀ + w • u ∈ tsupport χ`! -/
theorem exists_rescaled_subBall_quadrature_exact_radius
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (R_cut : ℝ) (hRcut : 0 ≤ R_cut)
    (c_gauss : ℝ) (hc : 0 < c_gauss) (P N J : ℕ) :
    ∃ A ≥ (0 : ℝ), ∃ E_q ≥ (0 : ℝ),
      ∀ (a : Ang) (ρ : ℝ), 0 ≤ ρ →
      ∀ (c : X) (w d r : Pos), (r : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (w : ℝ) →
      ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ → ∀ (cχ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall c (R_cut * (w : ℝ)) →
      ∀ (F : Wide → B), ContDiff ℝ ∞ F →
      ∀ M ≥ (0 : ℝ),
      (∀ p ∈ contractedAngularBody coords a ρ, ∀ u : X,
        let m₀ : Ix := fun i => ⌊-(c i / (r : ℝ))⌋
        let c₀ : X := physicalLatticeSite (r : ℝ) m₀
        c₀ + (w : ℝ) • u ∈ tsupport χ →
        ∀ y : X, ∀ q ≤ max (P + 1 + J) (J + N + n + 1),
        let F_unit : Wide → B := fun trip =>
          χ (c₀ + (w : ℝ) • trip.1.2) • F ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
        ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M * Real.exp (-c_gauss * ‖y‖ ^ 2)) →
      let sites := physicalLatticeSites (tsupport χ) cχ r
      ∀ L : ℕ,
      ∀ R : ∀ _i : ↥sites, PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      ∀ _R_def : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L,
      let key := fun θ => a + ρ • angularVector coords θ
      ∀ x : X, ∀ k ≤ J,
        (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun q =>
          angularSiteSample sites r d R key χ F q -
          angularSiteContinuum μ key χ F d q) x‖ ≤
          A * M * ρ ^ (P + 1) + E_q * M * ((r : ℝ) / (d : ℝ)) ^ N := by
  classical
  let R_box : ℝ := R_cut + Real.sqrt (n : ℝ) + 1
  have hRboxPos : 0 < R_box := by dsimp only [R_box]; positivity
  let η : ContDiffBump (0 : X) := ⟨R_box, R_box + 1, hRboxPos, by linarith⟩
  have hηSmooth : ContDiff ℝ ∞ (η : X → ℝ) := η.contDiff
  have hηCompact : HasCompactSupport (η : X → ℝ) := η.hasCompactSupport
  obtain ⟨A, hA, E_q, hE, hJoint⟩ :=
    exists_joint_angular_spatial_price_exact_radius (n := n) (B := B) μ coords cc
      (η : X → ℝ) hηSmooth hηCompact c_gauss hc P N J
  refine ⟨A, hA, E_q, hE, ?_⟩
  intro a ρ hρ c w d r hrd hdw χ sχ cχ hχSub F sF M hM hFjet sites L R R_def key x k hk
  let m₀ : Ix := fun i => ⌊-(c i / (r : ℝ))⌋
  let c₀ : X := physicalLatticeSite (r : ℝ) m₀
  have hwpos : 0 < (w : ℝ) := w.property
  have hrpos : 0 < (r : ℝ) := r.property
  have hdpos : 0 < (d : ℝ) := d.property
  have hDist : ‖c - c₀‖ ≤ Real.sqrt (n : ℝ) * (r : ℝ) := dist_nearest_physicalLatticeSite_le c r
  have hDistW : ‖c - c₀‖ ≤ Real.sqrt (n : ℝ) * (w : ℝ) :=
    hDist.trans (mul_le_mul_of_nonneg_left (hrd.trans hdw) (Real.sqrt_nonneg _))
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
  -- Extend `hFjet` to ALL `u ∈ tsupport η` (outside `tsupport χ`, `F_unit =ᶠ 0`!)
  have hFunitAll (p : Ang) (hp : p ∈ contractedAngularBody coords a ρ) (u : X) (_hu : u ∈ tsupport (η : X → ℝ))
      (y : X) (q : ℕ) (hq : q ≤ max (P + 1 + J) (J + N + n + 1)) :
      ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M * Real.exp (-c_gauss * ‖y‖ ^ 2) := by
    by_cases hIn : c₀ + (w : ℝ) • u ∈ tsupport χ
    · exact hFjet p hp u hIn y q hq
    · have hAffCont : Continuous (fun trip : Wide => c₀ + (w : ℝ) • trip.1.2) :=
        continuous_const.add ((continuous_snd.comp continuous_fst).const_smul (w : ℝ))
      have hOpenOff : IsOpen ((fun trip : Wide => c₀ + (w : ℝ) • trip.1.2) ⁻¹' (tsupport χ)ᶜ) :=
        (isClosed_tsupport χ).isOpen_compl.preimage hAffCont
      have hZeroEv : F_unit =ᶠ[𝓝 ((p, u), y)] (fun _ : Wide => (0 : B)) := by
        filter_upwards [hOpenOff.mem_nhds hIn] with trip htrip
        dsimp only [F_unit]
        rw [image_eq_zero_of_notMem_tsupport htrip, zero_smul]
      rw [(hZeroEv.iteratedFDeriv ℝ q).eq_of_nhds]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp only [norm_iteratedFDeriv_zero, norm_zero]; positivity
      · rw [iteratedFDeriv_const_of_ne hq0, Pi.zero_apply, norm_zero]; positivity
  have hEtaOne (u : X) (hu : c₀ + (w : ℝ) • u ∈ tsupport χ) : η u = 1 := by
    have hmem := hχSub hu
    rw [mem_closedBall, dist_eq_norm] at hmem
    have hNormW : (w : ℝ) * ‖u‖ ≤ (R_cut + Real.sqrt (n : ℝ)) * (w : ℝ) := by
      have h1 : ‖(w : ℝ) • u‖ = ‖(c₀ + (w : ℝ) • u - c) + (c - c₀)‖ := by congr 1; abel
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
  let sites_u := physicalLatticeSites (tsupport (η : X → ℝ)) hηCompact r_u
  have hLatEq (m : Ix) :
      c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) (m - m₀) = physicalLatticeSite (r : ℝ) m := by
    ext i
    simp only [c₀, physicalLatticeSite, nativeIntegerPoint, r_u, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Pi.sub_apply, Int.cast_sub]
    field_simp [hwpos.ne']; ring
  have hLatEqAdd (m' : Ix) :
      c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) m' = physicalLatticeSite (r : ℝ) (m' + m₀) := by
    simpa only [add_sub_cancel_right] using hLatEq (m' + m₀)
  have hMapIn (m : Ix) (hm : m ∈ sites) : m - m₀ ∈ sites_u := by
    rw [mem_physicalLatticeSites] at hm ⊢
    have hInχ : c₀ + (w : ℝ) • physicalLatticeSite (r_u : ℝ) (m - m₀) ∈ tsupport χ := by
      rw [hLatEq m]; exact hm
    have h1 := hEtaOne (physicalLatticeSite (r_u : ℝ) (m - m₀)) hInχ
    exact subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)
  let R_u : ∀ _i : ↥sites_u, PositiveMomentRule μ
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
      apply Finset.sum_subset (Finset.filter_subset (fun m' => m' + m₀ ∈ sites) sites_u)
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
    have hMapScale : (∫ z' : X, g (c₀ + (w : ℝ) • z')) = ((w : ℝ) ^ n)⁻¹ • (∫ z : X, g z) := by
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
    exact (angularSiteSample_smooth_local sites (r : ℝ) (d : ℝ) R key χ F sF).sub
      (angularSiteContinuum_smooth_local μ key hck χ sχ cχ F sF (d : ℝ))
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
  have hJointBound := hJoint a ρ hρ F_unit sFunit M hM hFunitAll r_u L R_u d_u hrudu hdu1 u₀ k hk
  have hLhsEq : (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k diffOrig x‖ =
      (d_u : ℝ) ^ k * ‖iteratedFDeriv ℝ k diffUnit u₀‖ := by
    rw [hNormScale]; dsimp only [d_u]; rw [div_pow]; field_simp [hwpos.ne']
  rw [hLhsEq]
  simpa only [diffUnit, hRatioEq] using hJointBound

end ExactRadiusQuadrature

/-! ## Section 2: Zero-Bump-Derivative `Ang × E n` Extension & Guard-Squared Extension -/

section SmoothExtensions

variable {n : ℕ} {J : Type*} [Fintype J] {Ang : Type*}
  [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]

local notation "X" => E n

/-- **Zero-Bump-Derivative Global Extension of `q_room : Ang × X → MarkParam J n` inside `compactMarkBox`**:
Extends any smooth `q_room` defined on open `Ω_ang ×ˢ O` mapping into `compactMarkBox` into a
globally `C^∞` map `q_glob : Ang × X → MarkParam J n` taking values inside `compactMarkBox`
EVERYWHERE on `Ang × X`, AND agreeing with `q_room` on an **open neighborhood** of compact
`K_ang ×ˢ Q_χ` (so NO bump derivatives ever appear at any point of `K_ang ×ˢ Q_χ`!)! -/
theorem smooth_ang_space_extension_in_compactMarkBox
    {Ω_ang K_ang : Set Ang} {O Q_χ : Set X}
    (hOpenA : IsOpen Ω_ang) (hCompA : IsCompact K_ang) (hKA : K_ang ⊆ Ω_ang)
    (hOpenO : IsOpen O) (hCompQ : IsCompact Q_χ) (hQO : Q_χ ⊆ O)
    {p₀ : Ang} {z₀ : X} (hp₀ : p₀ ∈ Ω_ang) (hz₀ : z₀ ∈ O)
    {q_room : Ang × X → MarkParam J n}
    (hqSm : ContDiffOn ℝ ∞ q_room (Ω_ang ×ˢ O))
    {M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ}
    (hqBox : ∀ p ∈ Ω_ang, ∀ z ∈ O, q_room (p, z) ∈ compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c) :
    ∃ q_glob : Ang × X → MarkParam J n,
      ContDiff ℝ ∞ q_glob ∧
      (∀ p : Ang, ∀ z : X, q_glob (p, z) ∈ compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c) ∧
      (∀ p ∈ K_ang, ∀ z ∈ Q_χ, q_glob =ᶠ[𝓝 (p, z)] q_room) := by
  classical
  let K : Set (Ang × X) := K_ang ×ˢ Q_χ
  let U : Set (Ang × X) := Ω_ang ×ˢ O
  have hKcomp : IsCompact K := hCompA.prod hCompQ
  have hUopen : IsOpen U := hOpenA.prod hOpenO
  have hKU : K ⊆ U := Set.prod_mono hKA hQO
  obtain ⟨W, hWopen, hKW, hclWU⟩ := normal_exists_closure_subset hKcomp.isClosed hUopen hKU
  obtain ⟨V, hVopen, hclWV, hclVU⟩ := normal_exists_closure_subset isClosed_closure hUopen hclWU
  obtain ⟨cut, hCutSm, hCutRange, hCutSupp, hCutOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVopen isClosed_closure hclWV
  have hCut0 (u : Ang × X) : 0 ≤ cut u := (hCutRange (mem_range_self u)).1
  have hCut1 (u : Ang × X) : cut u ≤ 1 := (hCutRange (mem_range_self u)).2
  have hTsuppSub : tsupport cut ⊆ U := by
    rw [tsupport, hCutSupp]; exact hclVU
  let c₀ : MarkParam J n := q_room (p₀, z₀)
  let q_glob : Ang × X → MarkParam J n := fun u =>
    if u ∈ U then cut u • q_room u + (1 - cut u) • c₀ else c₀
  have hSm : ContDiff ℝ ∞ q_glob := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ U
    · have hOn : ContDiffOn ℝ ∞ (fun v : Ang × X => cut v • q_room v + (1 - cut v) • c₀) U :=
        (hCutSm.contDiffOn.smul hqSm).add ((contDiffOn_const.sub hCutSm.contDiffOn).smul contDiffOn_const)
      refine (hOn.contDiffAt (hUopen.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [hUopen.mem_nhds hu] with v hv
      dsimp only [q_glob]; rw [if_pos hv]
    · have huOff : u ∉ tsupport cut := fun h => hu (hTsuppSub h)
      refine (contDiffAt_const (c := c₀)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp huOff] with v hv
      dsimp only [q_glob]
      split_ifs <;> simp [hv]
  have hBox (p : Ang) (z : X) : q_glob (p, z) ∈ compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c := by
    dsimp only [q_glob]
    split_ifs with hIn
    · exact convex_compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c
        (hqBox p hIn.1 z hIn.2) (hqBox p₀ hp₀ z₀ hz₀) (hCut0 (p, z))
        (sub_nonneg.mpr (hCut1 (p, z))) (by ring)
    · exact hqBox p₀ hp₀ z₀ hz₀
  have hGerm (p : Ang) (hp : p ∈ K_ang) (z : X) (hz : z ∈ Q_χ) : q_glob =ᶠ[𝓝 (p, z)] q_room := by
    have hMemW : (p, z) ∈ W := hKW ⟨hp, hz⟩
    filter_upwards [hWopen.mem_nhds hMemW] with v hv
    have hvU : v ∈ U := hclWU (subset_closure hv)
    have h1 : cut v = 1 := (hCutOne v).mp (subset_closure hv)
    dsimp only [q_glob]
    rw [if_pos hvU, h1, one_smul, sub_self, zero_smul, add_zero]
  exact ⟨q_glob, hSm, hBox, hGerm⟩

/-- Global smooth extension of `guard x ^ 2 * s x` by `0` outside `O` when `tsupport guard ⊆ O`. -/
def guardedSqExt (O : Set X) (guard s : X → ℝ) (x : X) : ℝ :=
  if x ∈ O then guard x ^ 2 * s x else 0

theorem guardedSqExt_spec {O : Set X} (opO : IsOpen O) {guard : X → ℝ}
    (hgSm : ContDiff ℝ ∞ guard) (hgSupp : tsupport guard ⊆ O)
    {s : X → ℝ} (hsSm : ContDiffOn ℝ ∞ s O) :
    ContDiff ℝ ∞ (guardedSqExt O guard s) ∧
    tsupport (guardedSqExt O guard s) ⊆ tsupport guard ∧
    (∀ x ∈ O, guardedSqExt O guard s x = guard x ^ 2 * s x) ∧
    (∀ x, guard x = 0 → guardedSqExt O guard s x = 0) := by
  have hSm : ContDiff ℝ ∞ (guardedSqExt O guard s) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · have hOn : ContDiffOn ℝ ∞ (fun y => guard y ^ 2 * s y) O :=
        (hgSm.contDiffOn.pow 2).mul hsSm
      refine (hOn.contDiffAt (opO.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [opO.mem_nhds hx] with y hy
      dsimp only [guardedSqExt]; rw [if_pos hy]
    · have hxOff : x ∉ tsupport guard := fun h => hx (hgSupp h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxOff] with y hy
      dsimp only [guardedSqExt]; split_ifs <;> simp [hy]
  have hSupp : tsupport (guardedSqExt O guard s) ⊆ tsupport guard := by
    refine closure_minimal ?_ (isClosed_tsupport guard)
    intro x hx; by_contra hNot; apply hx
    have hZ : guard x = 0 := image_eq_zero_of_notMem_tsupport hNot
    dsimp only [guardedSqExt]; split_ifs <;> simp [hZ]
  refine ⟨hSm, hSupp, fun x hx => by dsimp only [guardedSqExt]; rw [if_pos hx], fun x hZ => ?_⟩
  dsimp only [guardedSqExt]; split_ifs <;> simp [hZ]

theorem guardedSqExt_weightedJetBound {O : Set X} (opO : IsOpen O) {guard : X → ℝ}
    (hgSm : ContDiff ℝ ∞ guard) (hgSupp : tsupport guard ⊆ O)
    {N : ℕ} {w : Pos} {B_g : ℝ} (hBg : 0 ≤ B_g) (hgJet : WeightedJetBound N w O guard B_g)
    {s : X → ℝ} (hsSm : ContDiffOn ℝ ∞ s O) {B_s : ℝ} (hsJet : WeightedJetBound N w O s B_s) :
    WeightedJetBound N w univ (guardedSqExt O guard s) ((2 : ℝ) ^ (2 * N) * B_g ^ 2 * B_s) := by
  have hGsq := JetBudget.smul opO Subset.rfl
    (⟨hgSm.contDiffOn.of_le (by simp), hgJet⟩ : JetBudget N w O O guard B_g)
    (⟨hgSm.contDiffOn.of_le (by simp), hgJet⟩ : JetBudget N w O O guard B_g)
  have hProd := JetBudget.smul opO Subset.rfl hGsq ⟨hsSm.of_le (by simp), hsJet⟩
  refine ⟨by have := hsJet.1; positivity, fun k hk x _ => ?_⟩
  by_cases hx : x ∈ O
  · have hEq : guardedSqExt O guard s =ᶠ[𝓝 x] fun y => (guard y • guard y) • s y := by
      filter_upwards [opO.mem_nhds hx] with y hy
      dsimp only [guardedSqExt]; rw [if_pos hy, smul_eq_mul, smul_eq_mul, sq]
    rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (hProd.2.2 k hk x hx).trans_eq (by rw [pow_mul']; ring)
  · have hxOff : x ∉ tsupport guard := fun h => hx (hgSupp h)
    have hZ : guardedSqExt O guard s =ᶠ[𝓝 x] fun _ : X => (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxOff] with y hy
      dsimp only [guardedSqExt]; split_ifs <;> simp [hy]
    rw [(hZ.iteratedFDeriv ℝ k).eq_of_nhds]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero]
      have := hsJet.1; positivity
    · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]
      have := hsJet.1; positivity

end SmoothExtensions

/-! ## Section 3: Room-Level `cutSlotChartForm`, Continuum Transport Operator & Quadrature Error -/

section RoomTransportAndQuadrature

variable {n : ℕ} {J : Type*} [Fintype J]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

private theorem envelopeRow_add {N : ℕ} (a : X → E N) (y u₁ u₂ : X) :
    envelopeRow a y (u₁ + u₂) = envelopeRow a y u₁ + envelopeRow a y u₂ := by
  unfold envelopeRow
  rw [map_add, inner_add_right, add_smul]
  abel

private theorem envelopeRow_smul {N : ℕ} (a : X → E N) (y u : X) (c : ℝ) :
    envelopeRow a y (c • u) = c • envelopeRow a y u := by
  unfold envelopeRow
  rw [map_smul, real_inner_smul_right, smul_sub, smul_smul]

private theorem realRow_add {N : ℕ} (ξ : X →L[ℝ] ℝ) (a b : X → E N) (d : ℝ) (y u₁ u₂ : X) :
    realRow ξ a b d y (u₁ + u₂) = realRow ξ a b d y u₁ + realRow ξ a b d y u₂ := by
  unfold realRow
  rw [envelopeRow_add, map_add, smul_add, add_smul]
  abel

private theorem realRow_smul {N : ℕ} (ξ : X →L[ℝ] ℝ) (a b : X → E N) (d : ℝ) (y u : X) (c : ℝ) :
    realRow ξ a b d y (c • u) = c • realRow ξ a b d y u := by
  unfold realRow
  rw [envelopeRow_smul, map_smul, smul_eq_mul, smul_sub, smul_comm d c, mul_smul]

private theorem imagRow_add {N : ℕ} (ξ : X →L[ℝ] ℝ) (a b : X → E N) (d : ℝ) (y u₁ u₂ : X) :
    imagRow ξ a b d y (u₁ + u₂) = imagRow ξ a b d y u₁ + imagRow ξ a b d y u₂ := by
  unfold imagRow
  rw [envelopeRow_add, map_add, smul_add, add_smul]
  abel

private theorem imagRow_smul {N : ℕ} (ξ : X →L[ℝ] ℝ) (a b : X → E N) (d : ℝ) (y u : X) (c : ℝ) :
    imagRow ξ a b d y (c • u) = c • imagRow ξ a b d y u := by
  unfold imagRow
  rw [envelopeRow_smul, map_smul, smul_eq_mul, smul_add, smul_comm d c, mul_smul]

private theorem kernel_symm {N : ℕ} (ξ : X →L[ℝ] ℝ) (a b : X → E N) (d : ℝ) (y u v : X) :
    kernel ξ a b d y u v = kernel ξ a b d y v u := by
  unfold kernel
  rw [real_inner_comm (realRow ξ a b d y u), real_inner_comm (imagRow ξ a b d y u)]

private theorem kernel_eq_matToBilin {N : ℕ} (ξ : X →L[ℝ] ℝ) (a b : X → E N) (d : ℝ) (y u v : X) :
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    matToBilin n (WithLp.toLp 2 fun rc : Fin n × Fin n => kernel ξ a b d y (eb rc.1) (eb rc.2)) u v =
      kernel ξ a b d y u v := by
  intro eb
  have hRowLin (r_fn : X → E N) (hAdd : ∀ u₁ u₂, r_fn (u₁ + u₂) = r_fn u₁ + r_fn u₂)
      (hSmul : ∀ (c : ℝ) (u' : X), r_fn (c • u') = c • r_fn u') (w : X) :
      r_fn w = ∑ i : Fin n, w i • r_fn (eb i) := by
    have hw : w = ∑ i : Fin n, w i • eb i := by
      simpa only [eb, EuclideanSpace.basisFun_repr] using (eb.sum_repr w).symm
    have hSum : ∀ (S : Finset (Fin n)), r_fn (∑ i ∈ S, w i • eb i) = ∑ i ∈ S, w i • r_fn (eb i) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := hSmul 0 0; simpa using h0
      | insert a' s ha' ih =>
        rw [Finset.sum_insert ha', hAdd, hSmul, ih, Finset.sum_insert ha']
    conv_lhs => rw [hw]
    exact hSum Finset.univ
  have hR (w : X) := hRowLin (realRow ξ a b d y) (realRow_add ξ a b d y) (fun c w' => realRow_smul ξ a b d y w' c) w
  have hI (w : X) := hRowLin (imagRow ξ a b d y) (imagRow_add ξ a b d y) (fun c w' => imagRow_smul ξ a b d y w' c) w
  have hBil : matToBilin n (WithLp.toLp 2 fun rc : Fin n × Fin n => kernel ξ a b d y (eb rc.1) (eb rc.2)) u v =
      ∑ i : Fin n, ∑ j : Fin n, kernel ξ a b d y (eb i) (eb j) * (u i * v j) := by
    simp only [matToBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_prod_type, WithLp.ofLp_toLp, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change kernel ξ a b d y (eb i) (eb j) * u i * v j = _
    ring
  rw [hBil]
  unfold kernel
  conv_rhs => rw [hR u, hR v, hI u, hI v]
  simp_rw [sum_inner]
  simp_rw [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `ChartForm (E n)` lift of `PolynomialMark.cutSlot`. -/
def cutSlotChartForm (m : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ) (ρ_cut : ℝ) (y : X) : ChartForm X :=
  matToBilin n (WithLp.toLp 2 fun rc : Fin n × Fin n =>
    m.cutSlot χ coord (fun _ => 0) powers ρ_cut y
      (EuclideanSpace.basisFun (Fin n) ℝ rc.1)
      (EuclideanSpace.basisFun (Fin n) ℝ rc.2))

theorem cutSlotChartForm_apply (m : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ) (ρ_cut : ℝ) (y u v : X) :
    cutSlotChartForm m χ coord powers ρ_cut y u v =
      m.cutSlot χ coord (fun _ => 0) powers ρ_cut y u v := by
  unfold cutSlotChartForm PolynomialMark.cutSlot
  have hSmul :
      matToBilin n (WithLp.toLp 2 fun rc : Fin n × Fin n =>
        m.weight * kernel m.frequency
          (m.chartAmplitude χ coord (fun _ => 0) powers true false ρ_cut)
          (m.chartAmplitude χ coord (fun _ => 0) powers true true ρ_cut) m.width y
          (EuclideanSpace.basisFun (Fin n) ℝ rc.1) (EuclideanSpace.basisFun (Fin n) ℝ rc.2)) =
      m.weight • matToBilin n (WithLp.toLp 2 fun rc : Fin n × Fin n =>
        kernel m.frequency
          (m.chartAmplitude χ coord (fun _ => 0) powers true false ρ_cut)
          (m.chartAmplitude χ coord (fun _ => 0) powers true true ρ_cut) m.width y
          (EuclideanSpace.basisFun (Fin n) ℝ rc.1) (EuclideanSpace.basisFun (Fin n) ℝ rc.2)) := by
    rw [← map_smul]; rfl
  rw [hSmul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    kernel_eq_matToBilin]

theorem cutSlotChartForm_symm (m : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ) (ρ_cut : ℝ) (y u v : X) :
    cutSlotChartForm m χ coord powers ρ_cut y u v =
      cutSlotChartForm m χ coord powers ρ_cut y v u := by
  rw [cutSlotChartForm_apply, cutSlotChartForm_apply]
  unfold PolynomialMark.cutSlot
  rw [kernel_symm]

theorem cutSlotChartForm_eq_zero_of_notMem_tsupport (m : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ) (ρ_cut : ℝ) (y : X)
    (hy : ρ_cut • y ∉ tsupport χ) :
    cutSlotChartForm m χ coord powers ρ_cut y = 0 := by
  ext u v
  rw [cutSlotChartForm_apply]
  change m.weight * kernel m.frequency
    (m.chartAmplitude χ coord (fun _ => 0) powers true false ρ_cut)
    (m.chartAmplitude χ coord (fun _ => 0) powers true true ρ_cut) m.width y u v = 0
  have hOpen : IsOpen ((fun t : X => ρ_cut • t) ⁻¹' (tsupport χ)ᶜ) :=
    (isClosed_tsupport χ).isOpen_compl.preimage (continuous_const_smul ρ_cut)
  have hAmpZ (im : Bool) : m.chartAmplitude χ coord (fun _ => 0) powers true im ρ_cut =ᶠ[𝓝 y]
      fun _ : X => (0 : Y) := by
    filter_upwards [hOpen.mem_nhds hy] with t ht
    unfold PolynomialMark.chartAmplitude
    simp only [↓reduceIte, image_eq_zero_of_notMem_tsupport ht, zero_smul, smul_zero]
  have hValF : m.chartAmplitude χ coord (fun _ => 0) powers true false ρ_cut y = 0 := (hAmpZ false).self_of_nhds
  have hValT : m.chartAmplitude χ coord (fun _ => 0) powers true true ρ_cut y = 0 := (hAmpZ true).self_of_nhds
  have hDerF : fderiv ℝ (m.chartAmplitude χ coord (fun _ => 0) powers true false ρ_cut) y = 0 := by
    rw [(hAmpZ false).fderiv_eq, fderiv_const_apply (0 : Y)]
  have hDerT : fderiv ℝ (m.chartAmplitude χ coord (fun _ => 0) powers true true ρ_cut) y = 0 := by
    rw [(hAmpZ true).fderiv_eq, fderiv_const_apply (0 : Y)]
  unfold kernel realRow imagRow envelopeRow
  simp [hValF, hValT, hDerF, hDerT]

private theorem cutSlotChartForm_mark_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    (χ : X → ℝ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (ρ_cut : ℝ) (q_map : P → MarkParam J n) (hqSm : ContDiff ℝ ∞ q_map) :
    ContDiff ℝ ∞ (fun trip : P × X =>
      cutSlotChartForm (markParamToPolynomialMark (q_map trip.1)) χ coord powers ρ_cut trip.2) := by
  let basisQ := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
  have hEntry (rc : Fin n × Fin n) :
      ContDiff ℝ ∞ (fun trip : P × X =>
        (markParamToPolynomialMark (q_map trip.1)).cutSlot χ coord (fun _ => 0) powers ρ_cut trip.2
          (EuclideanSpace.basisFun (Fin n) ℝ rc.1)
          (EuclideanSpace.basisFun (Fin n) ℝ rc.2)) :=
    PolynomialMark.cutSlot_joint (G := fun p : P => markParamToPolynomialMark (q_map p))
      ⟨markParamToPolynomialMark_smooth.width.comp hqSm, markParamToPolynomialMark_smooth.weight.comp hqSm,
        markParamToPolynomialMark_smooth.frequency.comp hqSm, markParamToPolynomialMark_smooth.damping.comp hqSm,
        markParamToPolynomialMark_smooth.chirp.comp hqSm,
        fun l => (markParamToPolynomialMark_smooth.realCoeff l).comp hqSm,
        fun l => (markParamToPolynomialMark_smooth.imagCoeff l).comp hqSm⟩
      χ smoothχ coord (fun _ => 0) powers
      (fun _ => ρ_cut) contDiff_const _ _
  have hVec : ContDiff ℝ ∞ (fun trip : P × X =>
      (WithLp.toLp 2 fun rc : Fin n × Fin n =>
        (markParamToPolynomialMark (q_map trip.1)).cutSlot χ coord (fun _ => 0) powers ρ_cut trip.2
          (EuclideanSpace.basisFun (Fin n) ℝ rc.1)
          (EuclideanSpace.basisFun (Fin n) ℝ rc.2) : EuclideanSpace ℝ (Fin n × Fin n))) := by
    have hSumEq : (fun trip : P × X =>
        (WithLp.toLp 2 fun rc : Fin n × Fin n =>
          (markParamToPolynomialMark (q_map trip.1)).cutSlot χ coord (fun _ => 0) powers ρ_cut trip.2
            (EuclideanSpace.basisFun (Fin n) ℝ rc.1)
            (EuclideanSpace.basisFun (Fin n) ℝ rc.2) : EuclideanSpace ℝ (Fin n × Fin n))) =
        fun trip => ∑ rc : Fin n × Fin n,
          ((markParamToPolynomialMark (q_map trip.1)).cutSlot χ coord (fun _ => 0) powers ρ_cut trip.2
            (EuclideanSpace.basisFun (Fin n) ℝ rc.1)
            (EuclideanSpace.basisFun (Fin n) ℝ rc.2)) • basisQ rc := by
      funext trip
      simpa only [basisQ, EuclideanSpace.basisFun_repr] using (basisQ.sum_repr _).symm
    rw [hSumEq]
    exact ContDiff.sum fun rc _ => (hEntry rc).smul contDiff_const
  exact (matToBilin n).contDiff.comp hVec

theorem cutSlotChartForm_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (ρ_cut : ℝ) (q_map : P → MarkParam J n) (hqSm : ContDiff ℝ ∞ q_map) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    ContDiff ℝ ∞ (fun trip : P × X =>
      cutSlotChartForm (U.mark (q_map trip.1)) χ coord powers ρ_cut trip.2) := by
  intro U
  exact cutSlotChartForm_mark_smooth χ smoothχ coord powers ρ_cut q_map hqSm

private def chartFormFlipCLE (n : ℕ) : ChartForm (E n) ≃L[ℝ] ChartForm (E n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := ContinuousLinearMap.flip
      invFun := ContinuousLinearMap.flip
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => by ext u v; rfl
      map_smul' := fun _ _ => by ext u v; rfl }

private theorem chartFormFlipCLE_integral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g : α → ChartForm (E n)) :
    chartFormFlipCLE n (∫ a, g a ∂ν) = ∫ a, chartFormFlipCLE n (g a) ∂ν := by
  by_cases hg : Integrable g ν
  · exact ((chartFormFlipCLE n).toContinuousLinearMap.integral_comp_comm hg).symm
  · have hg' : ¬ Integrable (fun a => chartFormFlipCLE n (g a)) ν := fun h => by
      have hBack : Integrable (fun a => (chartFormFlipCLE n).symm (chartFormFlipCLE n (g a))) ν :=
        (chartFormFlipCLE n).symm.toContinuousLinearMap.integrable_comp h
      exact hg (by simpa using hBack)
    rw [integral_undef hg, map_zero, integral_undef hg']

private theorem continuous_compactSupport_integrable_prod {Θ B : Type*}
    [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (μ : Measure Θ) [IsFiniteMeasure μ]
    (K : Set (E n)) (hK : IsCompact K)
    (f : Θ × E n → B) (hfCont : Continuous f) (hfOff : ∀ θ z, z ∉ K → f (θ, z) = 0) :
    Integrable f (μ.prod (volume : Measure (E n))) := by
  have hSupp : tsupport f ⊆ (univ : Set Θ) ×ˢ K := by
    refine closure_minimal ?_ (isClosed_univ.prod hK.isClosed)
    intro p hp; by_contra hNot; apply hp
    exact hfOff p.1 p.2 (fun hz => hNot ⟨mem_univ p.1, hz⟩)
  have hComp : HasCompactSupport f :=
    (isCompact_univ.prod hK).of_isClosed_subset (isClosed_tsupport f) hSupp
  exact hfCont.integrable_of_hasCompactSupport hComp

private theorem room_sheet_fullSlot_integral_smooth {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P × X → ℝ) (hGsm : ContDiff ℝ ∞ G)
    (q : X → P) (hqSm : ContDiff ℝ ∞ q)
    (c_pd : ℝ) (hc_pd : 0 < c_pd)
    (hGbd : ∀ m : ℕ, ∃ C_m ≥ 0, ∀ x y : X, ∀ l ≤ m,
      ‖iteratedFDeriv ℝ l G (q x, y)‖ ≤ C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) :
    ContDiff ℝ ∞ (fun x : X => ∫ y : X, G (q x, y)) := by
  have hcHalf : 0 < c_pd / 2 := half_pos hc_pd
  rw [contDiff_iff_contDiffAt]
  intro x₀
  refine (materialIntegral_smooth isOpen_ball fun m => ?_).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  obtain ⟨C_m, hCmPos, hSlotM⟩ := hGbd m
  obtain ⟨M_q, hMq⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.range (m + 1)) fun l _ =>
      (hqSm.iteratedFDeriv_right (m := ∞) (i := l) (by simp)).continuous.norm.continuousOn)
  let L_loc : ℝ := max 1 M_q
  have hLq1' : 1 ≤ L_loc := le_max_left _ _
  exact ⟨{
      openDomain := isOpen_ball
      regular := ae_of_all _ fun y => (hGsm.comp (hqSm.prodMk contDiff_const)).contDiffOn
      measurable := fun k _ u _ => by
        let F_loc : X × X → ℝ := fun p => G (q p.1, p.2)
        have hFlocSm : ContDiff ℝ ∞ F_loc := hGsm.comp ((hqSm.comp contDiff_fst).prodMk contDiff_snd)
        let Lj : ((X × X) [×k]→L[ℝ] ℝ) →L[ℝ] (X [×k]→L[ℝ] ℝ) :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ContinuousLinearMap.inl ℝ X X)
        have hEq (y : X) : iteratedFDeriv ℝ k (fun x => G (q x, y)) u =
            Lj (iteratedFDeriv ℝ k F_loc (u, y)) := by
          have hSl := material_affine_slice_jet F_loc hFlocSm ((0 : X), y) (ContinuousLinearMap.inl ℝ X X) u k
          have hArg : (fun v : X => F_loc (((0 : X), y) + ContinuousLinearMap.inl ℝ X X v)) =
              fun v => G (q v, y) := by funext v; simp [F_loc]
          have hPt : ((0 : X), y) + ContinuousLinearMap.inl ℝ X X u = (u, y) := by simp
          rw [hArg, hPt] at hSl; exact hSl
        rw [funext hEq]
        exact (Lj.continuous.comp ((hFlocSm.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      envelope := fun _ y => ((m.factorial : ℝ) * C_m * L_loc ^ m) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)
      nonnegative := fun _ _ => ae_of_all _ fun y => by positivity
      integrable := fun _ _ => (integrable_floor_gaussian n hcHalf).const_mul _
      bound := fun k hk => ae_of_all _ fun y u hu => by
        rw [one_pow, one_mul]
        have huCl : u ∈ closedBall x₀ 1 := ball_subset_closedBall hu
        have hOut (l : ℕ) (hl : l ≤ k) :
            ‖iteratedFDeriv ℝ l (fun m' => G (m', y)) (q u)‖ ≤
              C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
          let inlM : P →L[ℝ] P × X := ContinuousLinearMap.inl ℝ P X
          have hSl := material_affine_slice_jet G hGsm ((0 : P), y) inlM (q u) l
          have hArg : (fun m' => G (((0 : P), y) + inlM m')) = fun m' => G (m', y) := by
            funext m'; simp [inlM]
          have hPt : ((0 : P), y) + inlM (q u) = (q u, y) := by simp [inlM]
          rw [hArg, hPt] at hSl; rw [hSl]
          have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ l G (q u, y)) (fun _ : Fin l => inlM)
          have hInlNorm : ‖inlM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simp [inlM, Prod.norm_def]
          have hP : (∏ _a : Fin l, ‖inlM‖) ≤ 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hInlNorm
          exact (h1.trans ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (mul_one _))).trans
            (hSlotM u y l (hl.trans hk))
        have hIn (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
            ‖iteratedFDeriv ℝ l q u‖ ≤ L_loc ^ l := by
          have hMq' : ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i q u‖ ≤ M_q := by
            have h := hMq u huCl
            rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
          have hTerm : ‖iteratedFDeriv ℝ l q u‖ ≤ M_q :=
            (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i q u‖)
              (fun _ _ => norm_nonneg _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlk.trans hk)))).trans hMq'
          exact (hTerm.trans (le_max_right 1 M_q)).trans
            (by simpa only [pow_one] using pow_le_pow_right₀ hLq1' hl1)
        have hCh := norm_iteratedFDerivWithin_comp_le
          (hGsm.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hqSm.contDiffOn (n := k) (by simp)
          isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (mapsTo_univ _ _) (mem_univ u)
          (fun l hl => by rw [iteratedFDerivWithin_univ]; exact hOut l hl)
          (fun l hl1 hlk => by rw [iteratedFDerivWithin_univ]; exact hIn l hl1 hlk)
        rw [iteratedFDerivWithin_univ] at hCh
        refine hCh.trans ?_
        have hFac : (k.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
        have hPow : L_loc ^ k ≤ L_loc ^ m := pow_le_pow_right₀ hLq1' hk
        have hA0 : 0 ≤ C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by positivity
        calc
          (k.factorial : ℝ) * (C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) * L_loc ^ k
              ≤ (m.factorial : ℝ) * (C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) * L_loc ^ m :=
                mul_le_mul (mul_le_mul_of_nonneg_right hFac hA0) hPow (by positivity) (by positivity)
          _ = (m.factorial : ℝ) * C_m * L_loc ^ m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by ring }⟩

private theorem room_sheet_cut_iteratedFDeriv_continuous {Θ σ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Fintype σ]
    (key : Θ → EuclideanSpace ℝ σ) (hKeyCont : Continuous key)
    (t : X → ℝ) (htSm : ContDiff ℝ ∞ t) (htComp : HasCompactSupport t)
    (K_slot : (EuclideanSpace ℝ σ × X) × X → ℝ) (hKslotSm : ContDiff ℝ ∞ K_slot)
    (d : Pos) (k : ℕ) (u : X) :
    Continuous (fun θ : Θ => iteratedFDeriv ℝ k
      (fun x : X => ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z)) u) := by
  let f_big : X × (EuclideanSpace ℝ σ × X) → ℝ := fun p =>
    t p.1 * K_slot ((p.2.1, p.1), siteOffset (d : ℝ) p.2.2 p.1)
  have hfBigSm : ContDiff ℝ ∞ f_big := (htSm.comp contDiff_fst).mul
    (hKslotSm.comp (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
      (((contDiff_snd.comp contDiff_snd).sub contDiff_fst).const_smul (d : ℝ)⁻¹)))
  let inX_cut : X →L[ℝ] X × (EuclideanSpace ℝ σ × X) :=
    (ContinuousLinearMap.inr ℝ X (EuclideanSpace ℝ σ × X)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X)
  let Lj_cut : ((X × (EuclideanSpace ℝ σ × X)) [×k]→L[ℝ] ℝ) →L[ℝ] (X [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inX_cut)
  let g_cut : Θ → X → (X [×k]→L[ℝ] ℝ) := fun θ z => Lj_cut (iteratedFDeriv ℝ k f_big (z, (key θ, u)))
  have hSliceCut (θ : Θ) (z : X) :
      iteratedFDeriv ℝ k (fun x : X => t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z)) u = g_cut θ z := by
    have hSl := material_affine_slice_jet f_big hfBigSm (z, (key θ, (0 : X))) inX_cut u k
    have hArg : (fun v : X => f_big ((z, (key θ, (0 : X))) + inX_cut v)) =
        fun v => t z * K_slot ((key θ, z), siteOffset (d : ℝ) v z) := by
      funext v; simp [f_big, inX_cut]
    have hPt : (z, (key θ, (0 : X))) + inX_cut u = (z, (key θ, u)) := by simp [inX_cut]
    rw [hArg, hPt] at hSl; exact hSl
  have hCutIntEq (θ : Θ) :
      iteratedFDeriv ℝ k (fun x : X => ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z)) u =
        ((d : ℝ) ^ n)⁻¹ • ∫ z : X, g_cut θ z := by
    let fθ : X × X → ℝ := fun p => t p.1 * K_slot ((key θ, p.1), siteOffset (d : ℝ) p.2 p.1)
    have sfθ : ContDiff ℝ ∞ fθ := (htSm.comp contDiff_fst).mul
      (hKslotSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk
        ((contDiff_snd.sub contDiff_fst).const_smul (d : ℝ)⁻¹)))
    have hoff (z : X) (hz : z ∉ tsupport t) (x : X) : fθ (z, x) = 0 := by
      simp [fθ, image_eq_zero_of_notMem_tsupport hz]
    have hJet := compact_center_integral_jet (tsupport t) htComp fθ sfθ hoff
    have hSm1 : ContDiffAt ℝ k (fun x : X => ∫ z : X, fθ (z, x)) u := hJet.1.contDiffAt.of_le (by simp)
    change iteratedFDeriv ℝ k (fun x : X => ((d : ℝ) ^ n)⁻¹ • ∫ z : X, fθ (z, x)) u = _
    rw [iteratedFDeriv_const_smul_apply' hSm1, hJet.2 k u]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => hSliceCut θ z)
  have hCutContJoint : Continuous (fun p : Θ × X => g_cut p.1 p.2) :=
    Lj_cut.continuous.comp ((hfBigSm.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
      (continuous_snd.prodMk ((hKeyCont.comp continuous_fst).prodMk continuous_const)))
  obtain ⟨M_cut0, hMcut0⟩ := (isCompact_univ.prod htComp).exists_bound_of_continuousOn
    ((hCutContJoint.norm.mul (Real.continuous_exp.comp (continuous_snd.norm.pow 2))).continuousOn)
  let M_cut : ℝ := max 0 M_cut0
  have hCutBd (θ : Θ) (z : X) : ‖g_cut θ z‖ ≤ M_cut * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := by
    by_cases hz : z ∈ tsupport t
    · have h1 : ‖g_cut θ z‖ * Real.exp (‖z‖ ^ 2) ≤ M_cut0 := by
        have h1' := hMcut0 (θ, z) ⟨mem_univ θ, hz⟩
        change ‖‖g_cut θ z‖ * Real.exp (‖z‖ ^ 2)‖ ≤ M_cut0 at h1'
        rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at h1'
      have h2 : ‖g_cut θ z‖ * Real.exp (‖z‖ ^ 2) ≤ M_cut := h1.trans (le_max_right 0 M_cut0)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-‖z‖ ^ 2))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
      simpa only [neg_one_mul] using h3
    · have hZeroF : (fun x : X => t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z)) = fun _ => 0 := by
        funext x; simp [image_eq_zero_of_notMem_tsupport hz]
      have hZeroG : g_cut θ z = 0 := by
        rw [← hSliceCut θ z, hZeroF]
        rcases eq_or_ne k 0 with rfl | hk0
        · ext; simp
        · rw [iteratedFDeriv_const_of_ne hk0]; rfl
      rw [hZeroG, norm_zero]
      have hMc0 : 0 ≤ M_cut := le_max_left 0 M_cut0
      positivity
  rw [funext hCutIntEq]
  exact (continuous_const (y := ((d : ℝ) ^ n)⁻¹)).smul (continuous_of_dominated
    (bound := fun z : X => M_cut * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2))
    (fun θ => (hCutContJoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun z => hCutBd θ z)
    ((integrable_floor_gaussian n zero_lt_one).const_mul M_cut)
    (ae_of_all _ fun z => hCutContJoint.comp (continuous_id.prodMk continuous_const)))

private theorem room_sheet_fullSlot_iteratedFDeriv_continuous {Θ σ P : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Fintype σ]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (key : Θ → EuclideanSpace ℝ σ) (hKeyCont : Continuous key)
    (t : X → ℝ) (htSm : ContDiff ℝ ∞ t)
    (G : P × X → ℝ) (hGsm : ContDiff ℝ ∞ G)
    (q0 : EuclideanSpace ℝ σ × X → P) (hq0Sm : ContDiff ℝ ∞ q0)
    (c_pd : ℝ) (hc_pd : 0 < c_pd) (k : ℕ) (u : X)
    (C_m : ℝ) (hCmPos : 0 ≤ C_m)
    (hSlotM : ∀ θ : Θ, ∀ z y : X, ∀ l ≤ k,
      ‖iteratedFDeriv ℝ l G (q0 (key θ, z), y)‖ ≤ C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) :
    Continuous (fun θ : Θ => iteratedFDeriv ℝ k
      (fun x : X => t x * ∫ y : X, G (q0 (key θ, x), y)) u) := by
  let K_ang : Set (EuclideanSpace ℝ σ) := key '' univ
  have hKangComp : IsCompact K_ang := isCompact_univ.image hKeyCont
  have hKprod : IsCompact (K_ang ×ˢ closedBall u 1) := hKangComp.prod (isCompact_closedBall u 1)
  obtain ⟨M_q, hMq⟩ := hKprod.exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.range (k + 1)) fun l _ =>
      (hq0Sm.iteratedFDeriv_right (m := ∞) (i := l) (by simp)).continuous.norm.continuousOn)
  let L_loc : ℝ := max 1 M_q
  have hLq1' : 1 ≤ L_loc := le_max_left _ _
  have hcHalf : 0 < c_pd / 2 := half_pos hc_pd
  let f_0 : Θ → X → X → ℝ := fun θ y x => t x * G (q0 (key θ, x), y)
  let F_0_big : (EuclideanSpace ℝ σ × X) × X → ℝ := fun p => t p.1.2 * G (q0 p.1, p.2)
  have hF0BigSm : ContDiff ℝ ∞ F_0_big :=
    (htSm.comp (contDiff_snd.comp contDiff_fst)).mul
      (hGsm.comp ((hq0Sm.comp contDiff_fst).prodMk contDiff_snd))
  let inX_big : X →L[ℝ] (EuclideanSpace ℝ σ × X) × X :=
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ σ × X) X).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X)
  have hSliceF0 (θ : Θ) (y x : X) (l : ℕ) :
      iteratedFDeriv ℝ l (f_0 θ y) x =
        (iteratedFDeriv ℝ l F_0_big ((key θ, x), y)).compContinuousLinearMap (fun _ : Fin l => inX_big) := by
    have hSl := material_affine_slice_jet F_0_big hF0BigSm ((key θ, (0 : X)), y) inX_big x l
    have hArg : (fun v : X => F_0_big (((key θ, (0 : X)), y) + inX_big v)) = f_0 θ y := by
      funext v; simp [F_0_big, f_0, inX_big]
    have hPt : ((key θ, (0 : X)), y) + inX_big x = ((key θ, x), y) := by simp [inX_big]
    rw [hArg, hPt] at hSl; exact hSl
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBall u 1).exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.range (k + 1)) fun l _ =>
      (htSm.iteratedFDeriv_right (m := ∞) (i := l) (by simp)).continuous.norm.continuousOn)
  let B_tloc : ℝ := max 1 M_t
  have hBtloc0 : 0 ≤ B_tloc := zero_le_one.trans (le_max_left _ _)
  let env_0 : X → ℝ := fun y =>
    ((2 : ℝ) ^ k * B_tloc * ((k.factorial : ℝ) * C_m * L_loc ^ k)) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)
  have hf0Bd (θ : Θ) (l : ℕ) (hl : l ≤ k) (y x : X) (hx : x ∈ ball u 1) :
      ‖iteratedFDeriv ℝ l (f_0 θ y) x‖ ≤ env_0 y := by
    have hqθSm : ContDiff ℝ ∞ (fun z : X => q0 (key θ, z)) :=
      hq0Sm.comp (contDiff_const.prodMk contDiff_id)
    have hUJet : JetBudget l ⟨1, one_pos⟩ (ball u 1) (ball u 1)
        (fun z => G (q0 (key θ, z), y))
        (((k.factorial : ℝ) * C_m * L_loc ^ k) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
      refine ⟨(hGsm.comp (hqθSm.prodMk contDiff_const)).contDiffOn.of_le (by simp), by positivity,
        fun j' hj' z hz => ?_⟩
      rw [one_pow, one_mul]
      have hzCl : z ∈ closedBall u 1 := ball_subset_closedBall hz
      have hOutZ (m' : ℕ) (hm' : m' ≤ j') :
          ‖iteratedFDeriv ℝ m' (fun m'' => G (m'', y)) (q0 (key θ, z))‖ ≤
            C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
        let inlM : P →L[ℝ] P × X := ContinuousLinearMap.inl ℝ P X
        have hSl := material_affine_slice_jet G hGsm ((0 : P), y) inlM (q0 (key θ, z)) m'
        have hArg : (fun m'' => G (((0 : P), y) + inlM m'')) = fun m'' => G (m'', y) := by
          funext m''; simp [inlM]
        have hPt : ((0 : P), y) + inlM (q0 (key θ, z)) = (q0 (key θ, z), y) := by simp [inlM]
        rw [hArg, hPt] at hSl; rw [hSl]
        have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ m' G (q0 (key θ, z), y)) (fun _ : Fin m' => inlM)
        have hInlNorm : ‖inlM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simp [inlM, Prod.norm_def]
        have hP : (∏ _a : Fin m', ‖inlM‖) ≤ 1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hInlNorm
        exact (h1.trans ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (mul_one _))).trans
          (hSlotM θ z y m' (hm'.trans (hj'.trans hl)))
      have hInZ (m' : ℕ) (hm1 : 1 ≤ m') (hmj : m' ≤ j') :
          ‖iteratedFDeriv ℝ m' (fun z' => q0 (key θ, z')) z‖ ≤ L_loc ^ m' := by
        have hSl := material_affine_slice_jet q0 hq0Sm
          (key θ, (0 : X)) (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X) z m'
        have hArg : (fun v : X => q0 ((key θ, (0 : X)) + ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X v)) =
            fun z' => q0 (key θ, z') := by funext z'; simp
        have hPt : (key θ, (0 : X)) + ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X z = (key θ, z) := by simp
        rw [hArg, hPt] at hSl
        have hNormLe : ‖iteratedFDeriv ℝ m' (fun z' => q0 (key θ, z')) z‖ ≤
            ‖iteratedFDeriv ℝ m' q0 (key θ, z)‖ := by
          rw [hSl]
          have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ m' q0 (key θ, z))
            (fun _ : Fin m' => ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X)
          have hInrNorm : ‖ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
          have hP : (∏ _a : Fin m', ‖ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ σ) X‖) ≤ 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hInrNorm
          exact h1.trans ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (mul_one _))
        have hMq' : ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i q0 (key θ, z)‖ ≤ M_q := by
          have h := hMq (key θ, z) ⟨⟨θ, mem_univ θ, rfl⟩, hzCl⟩
          rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
        have hTerm : ‖iteratedFDeriv ℝ m' q0 (key θ, z)‖ ≤ M_q :=
          (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i q0 (key θ, z)‖)
            (fun _ _ => norm_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hmj.trans (hj'.trans hl))))).trans hMq'
        exact ((hNormLe.trans hTerm).trans (le_max_right 1 M_q)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hLq1' hm1)
      have hCh := norm_iteratedFDerivWithin_comp_le
        (hGsm.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hqθSm.contDiffOn (n := j') (by simp)
        isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (mapsTo_univ _ _) (mem_univ z)
        (fun m' hm' => by rw [iteratedFDerivWithin_univ]; exact hOutZ m' hm')
        (fun m' hm1 hmj => by rw [iteratedFDerivWithin_univ]; exact hInZ m' hm1 hmj)
      rw [iteratedFDerivWithin_univ] at hCh
      refine hCh.trans ?_
      have hFac : (j'.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hj'.trans hl)
      have hPow : L_loc ^ j' ≤ L_loc ^ k := pow_le_pow_right₀ hLq1' (hj'.trans hl)
      have hA0 : 0 ≤ C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by positivity
      calc
        (j'.factorial : ℝ) * (C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) * L_loc ^ j'
            ≤ (k.factorial : ℝ) * (C_m * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) * L_loc ^ k :=
              mul_le_mul (mul_le_mul_of_nonneg_right hFac hA0) hPow (by positivity) (by positivity)
        _ = (k.factorial : ℝ) * C_m * L_loc ^ k * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by ring
    have htJetLoc : JetBudget l ⟨1, one_pos⟩ (ball u 1) (ball u 1) t B_tloc := by
      refine ⟨htSm.contDiffOn.of_le (by simp), hBtloc0, fun j' hj' z hz => ?_⟩
      rw [one_pow, one_mul]
      have hMt' : ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i t z‖ ≤ M_t := by
        have h := hMt z (ball_subset_closedBall hz)
        rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
      exact ((Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i t z‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hj'.trans hl)))).trans hMt').trans (le_max_right 1 M_t)
    have hProd := JetBudget.smul isOpen_ball Subset.rfl htJetLoc hUJet
    have hRes := hProd.2.2 l le_rfl x hx
    rw [one_pow, one_mul] at hRes
    have h2pow : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hl
    refine hRes.trans ?_
    dsimp only [env_0]
    have hnn : 0 ≤ B_tloc * ((k.factorial : ℝ) * C_m * L_loc ^ k * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
      positivity
    calc
      (2 : ℝ) ^ l * B_tloc * ((k.factorial : ℝ) * C_m * L_loc ^ k * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))
          = (2 : ℝ) ^ l * (B_tloc * ((k.factorial : ℝ) * C_m * L_loc ^ k * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))) := by ring
      _ ≤ (2 : ℝ) ^ k * (B_tloc * ((k.factorial : ℝ) * C_m * L_loc ^ k * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))) :=
            mul_le_mul_of_nonneg_right h2pow hnn
      _ = (2 : ℝ) ^ k * B_tloc * ((k.factorial : ℝ) * C_m * L_loc ^ k) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by ring
  have h0IntEq (θ : Θ) :
      iteratedFDeriv ℝ k (fun x : X => t x * ∫ y : X, G (q0 (key θ, x), y)) u =
        ∫ y : X, iteratedFDeriv ℝ k (f_0 θ y) u := by
    let rowsθ : MaterialIntegralRows k ⟨1, one_pos⟩ (ball u 1) volume (f_0 θ) :=
      { openDomain := isOpen_ball
        regular := ae_of_all _ fun y =>
          (htSm.mul (hGsm.comp ((hq0Sm.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_const))).contDiffOn
        measurable := fun l _ x _ => by
          let Ll : (((EuclideanSpace ℝ σ × X) × X) [×l]→L[ℝ] ℝ) →L[ℝ] (X [×l]→L[ℝ] ℝ) :=
            ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin l => inX_big)
          rw [show (fun y => iteratedFDeriv ℝ l (f_0 θ y) x) =
              fun y => Ll (iteratedFDeriv ℝ l F_0_big ((key θ, x), y)) from funext fun y => hSliceF0 θ y x l]
          exact (Ll.continuous.comp ((hF0BigSm.iteratedFDeriv_right (m := ∞) (i := l) (by simp)).continuous.comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        envelope := fun _ => env_0
        nonnegative := fun _ _ => ae_of_all _ fun y => by dsimp only [env_0]; positivity
        integrable := fun _ _ => (integrable_floor_gaussian n hcHalf).const_mul _
        bound := fun l hl => ae_of_all _ fun y x hx => by
          rw [one_pow, one_mul]; exact hf0Bd θ l hl y x hx }
    have hEqFun : (fun x : X => t x * ∫ y : X, G (q0 (key θ, x), y)) = fun x => ∫ y : X, f_0 θ y x := by
      funext x; dsimp only [f_0]; rw [integral_const_mul]
    rw [hEqFun]
    exact rowsθ.integral_jet le_rfl (mem_ball_self zero_lt_one)
  rw [funext h0IntEq]
  let Lk : (((EuclideanSpace ℝ σ × X) × X) [×k]→L[ℝ] ℝ) →L[ℝ] (X [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inX_big)
  exact continuous_of_dominated (bound := env_0)
    (fun θ => by
      rw [show (fun y => iteratedFDeriv ℝ k (f_0 θ y) u) =
          fun y => Lk (iteratedFDeriv ℝ k F_0_big ((key θ, u), y)) from funext fun y => hSliceF0 θ y u k]
      exact (Lk.continuous.comp ((hF0BigSm.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun y => hf0Bd θ k le_rfl y u (mem_ball_self zero_lt_one))
    ((integrable_floor_gaussian n hcHalf).const_mul _)
    (ae_of_all _ fun y => by
      rw [show (fun θ => iteratedFDeriv ℝ k (f_0 θ y) u) =
          fun θ => Lk (iteratedFDeriv ℝ k F_0_big ((key θ, u), y)) from funext fun θ => hSliceF0 θ y u k]
      exact Lk.continuous.comp ((hF0BigSm.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
        ((hKeyCont.prodMk continuous_const).prodMk continuous_const)))

theorem room_sheet_continuum_diff_bound {Θ σ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype σ]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (J_max k_tail : ℕ) (L_q : ℝ) (hLq1 : 1 ≤ L_q)
    (C_tr : ℝ) (hCtr0 : 0 ≤ C_tr)
    (hTrPrice :
      let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      let eb := EuclideanSpace.basisFun (Fin n) ℝ
      ∀ (q : ℝ → X → MarkParam J n) (_hqSm : ContDiff ℝ ∞ (fun p : ℝ × X => q p.1 p.2))
        (t : X → ℝ) (_htSm : ContDiff ℝ ∞ t)
        (w d : Pos), (d : ℝ) ≤ (w : ℝ) →
        ∀ {h ν θ_tr B_t : ℝ}, h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν → 0 ≤ θ_tr → 0 ≤ B_t →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : X, q s x ∈ U.parameters) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 1 ≤ k → k ≤ J_max + 1 → ∀ x : X,
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (q s) x‖ ≤ L_q) →
        (∀ s ∈ Icc (0 : ℝ) 1, WeightedJetBound J_max w univ (fun x => deriv (fun r => q r x) s) (L_q * θ_tr)) →
        WeightedJetBound (J_max + 1) w univ t B_t →
        ∀ i j : Fin n,
          let Φ_cut : X → ℝ := fun x =>
            ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z *
              (U.mark (q 1 z)).cutSlot χ coord (fun _ => 0) powers (h ^ ν) (siteOffset d x z) (eb i) (eb j)
          let Φ_0 : X → ℝ := fun x => t x * ∫ y : X, U.fullSlot (eb i) (eb j) (q 0 x, y)
          WeightedJetBound J_max w univ (fun x => Φ_cut x - Φ_0 x)
            (C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t))
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (key : Θ → EuclideanSpace ℝ σ) (hKeyCont : Continuous key)
    (w d : Pos) (hdw : (d : ℝ) ≤ (w : ℝ))
    (h ν θ_tr : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (hν : 0 ≤ ν) (hθtr : 0 ≤ θ_tr)
    (O : Set X) (opO : IsOpen O)
    (t : X → ℝ) (htSm : ContDiff ℝ ∞ t) (htComp : HasCompactSupport t) (htSuppO : tsupport t ⊆ O)
    (B_t : ℝ) (hBt : 0 ≤ B_t) (htJet : WeightedJetBound (J_max + 1) w univ t B_t)
    (q_a : ℝ → EuclideanSpace ℝ σ → X → MarkParam J n)
    (hqSm : ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ σ) × X => q_a p.1.1 p.1.2 p.2))
    (hqBox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ σ, ∀ x : X,
      q_a s p x ∈ (univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).parameters)
    (hqSpace : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k, 1 ≤ k → k ≤ J_max + 1 → ∀ x : X,
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun z => q_a s (key θ) z) x‖ ≤ L_q)
    (hqDeriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
      WeightedJetBound J_max w univ (fun x => deriv (fun r => q_a r (key θ) x) s) (L_q * θ_tr))
    (Φ₀_a : X → ChartForm X) (hΦ₀Sm : ContDiffOn ℝ ∞ Φ₀_a O)
    (hΦ₀Eq : ∀ x ∈ O, ∀ r_i c_j,
      let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      let eb := EuclideanSpace.basisFun (Fin n) ℝ
      Φ₀_a x (eb r_i) (eb c_j) =
        ∫ θ : Θ, (∫ y : X, U.fullSlot (eb r_i) (eb c_j) (q_a 0 (key θ) x, y)) ∂μ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let F_a : ((EuclideanSpace ℝ σ × X) × X) → ChartForm X := fun trip =>
      cutSlotChartForm (U.mark (q_a 1 trip.1.1 trip.1.2)) χ coord powers (h ^ ν) trip.2
    WeightedJetBound J_max w univ
      (fun x => angularSiteContinuum μ key t F_a (d : ℝ) x - t x • Φ₀_a x)
      ((n : ℝ) ^ 2 * (C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t)) := by
  classical
  intro U F_a
  let eb := EuclideanSpace.basisFun (Fin n) ℝ
  have hFsm : ContDiff ℝ ∞ F_a := by
    have hq1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ σ × X => q_a 1 p.1 p.2) :=
      hqSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    exact cutSlotChartForm_mark_smooth χ smoothχ coord powers (h ^ ν)
      (fun p : EuclideanSpace ℝ σ × X => q_a 1 p.1 p.2) hq1
  have hContSm : ContDiff ℝ ∞ (angularSiteContinuum μ key t F_a (d : ℝ)) :=
    angularSiteContinuum_smooth_local μ key hKeyCont t htSm htComp F_a hFsm (d : ℝ)
  have htΦSm : ContDiff ℝ ∞ (fun x => t x • Φ₀_a x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact htSm.contDiffAt.smul (hΦ₀Sm.contDiffAt (opO.mem_nhds hx))
    · have hxOff : x ∉ tsupport t := fun h => hx (htSuppO h)
      refine (contDiffAt_const (c := (0 : ChartForm X))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxOff] with y hy
      simp [hy]
  have hDiffSm : ContDiff ℝ ∞ (fun x => angularSiteContinuum μ key t F_a (d : ℝ) x - t x • Φ₀_a x) :=
    hContSm.sub htΦSm
  let B_entry : ℝ := C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t
  have hBentry0 : 0 ≤ B_entry := by
    have h1 : 0 ≤ (d : ℝ) / (w : ℝ) := div_nonneg d.property.le w.property.le
    have h2 : 0 ≤ h ^ ((k_tail : ℝ) * ν) := Real.rpow_nonneg hh.1.le _
    dsimp only [B_entry]; positivity
  refine chartForm_weightedJetBound_of_basis_entries isOpen_univ hDiffSm.contDiffOn hBentry0 fun r_i c_j => ?_
  -- Fixed-`θ` scalar difference `g θ x`
  let K_slot : (EuclideanSpace ℝ σ × X) × X → ℝ := fun trip =>
    (U.mark (q_a 1 trip.1.1 trip.1.2)).cutSlot χ coord (fun _ => 0) powers (h ^ ν) trip.2 (eb r_i) (eb c_j)
  have hKslotSm : ContDiff ℝ ∞ K_slot := by
    have hEq : K_slot = fun trip => F_a trip (eb r_i) (eb c_j) :=
      funext fun trip => (cutSlotChartForm_apply _ χ coord powers (h ^ ν) trip.2 (eb r_i) (eb c_j)).symm
    rw [hEq]
    exact (hFsm.clm_apply contDiff_const).clm_apply contDiff_const
  let Φ_cut_ang : Θ → X → ℝ := fun θ x =>
    ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z)
  let Φ_0_ang : Θ → X → ℝ := fun θ x =>
    t x * ∫ y : X, U.fullSlot (eb r_i) (eb c_j) (q_a 0 (key θ) x, y)
  let g_ang : Θ → X → ℝ := fun θ x => Φ_cut_ang θ x - Φ_0_ang θ x
  -- Smoothness & uniform `B_entry` bound for each `θ : Θ`
  have hCutAngSm (θ : Θ) : ContDiff ℝ ∞ (Φ_cut_ang θ) := by
    let fθ : X × X → ℝ := fun p => t p.1 * K_slot ((key θ, p.1), siteOffset (d : ℝ) p.2 p.1)
    have sfθ : ContDiff ℝ ∞ fθ := (htSm.comp contDiff_fst).mul
      (hKslotSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk
        ((contDiff_snd.sub contDiff_fst).const_smul (d : ℝ)⁻¹)))
    have hoff (z : X) (hz : z ∉ tsupport t) (x : X) : fθ (z, x) = 0 := by
      simp [fθ, image_eq_zero_of_notMem_tsupport hz]
    exact (compact_center_integral_jet (tsupport t) htComp fθ sfθ hoff).1.const_smul ((d : ℝ) ^ n)⁻¹
  have h0AngSm (θ : Θ) : ContDiff ℝ ∞ (Φ_0_ang θ) := by
    have hq0Sm : ContDiff ℝ ∞ (fun x : X => q_a 0 (key θ) x) :=
      hqSm.comp ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id)
    refine htSm.mul (room_sheet_fullSlot_integral_smooth (U.fullSlot (eb r_i) (eb c_j))
      (U.fullSlot_smooth (eb r_i) (eb c_j)) (fun x => q_a 0 (key θ) x) hq0Sm c_pd hc_pd fun m => ?_)
    obtain ⟨C_m, _, hCmPos, _, hSlotM, _⟩ :=
      univGrowingMenu_cutSlot_and_tail_price χ compactχ smoothχ plateauχ coord (fun _ => 0) powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd m k_tail
    exact ⟨C_m, hCmPos.le, fun x y l hl => hSlotM r_i c_j (q_a 0 (key θ) x) (hqBox 0 ⟨le_rfl, zero_le_one⟩ (key θ) x) y l hl⟩
  have hgBound (θ : Θ) : WeightedJetBound J_max w univ (g_ang θ) B_entry :=
    hTrPrice (fun s x => q_a s (key θ) x)
      (hqSm.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
      t htSm w d hdw hh hν hθtr hBt
      (fun s hs x => hqBox s hs (key θ) x)
      (fun s hs k hk1 hk2 x => hqSpace s hs θ k hk1 hk2 x)
      (fun s hs => hqDeriv s hs θ)
      htJet r_i c_j
  -- Joint continuity in `θ` of `iteratedFDeriv ℝ k (g_ang θ) x` for `MaterialIntegralRows` over `μ`
  have hgMeas (k : ℕ) (hk : k ≤ J_max) (u : X) :
      AEStronglyMeasurable (fun θ : Θ => iteratedFDeriv ℝ k (g_ang θ) u) μ := by
    have hSplit (θ : Θ) : iteratedFDeriv ℝ k (g_ang θ) u =
        iteratedFDeriv ℝ k (Φ_cut_ang θ) u - iteratedFDeriv ℝ k (Φ_0_ang θ) u :=
      iteratedFDeriv_sub_apply ((hCutAngSm θ).contDiffAt.of_le (by simp)) ((h0AngSm θ).contDiffAt.of_le (by simp))
    rw [funext hSplit]
    have hCutCont : Continuous (fun θ : Θ => iteratedFDeriv ℝ k (Φ_cut_ang θ) u) :=
      room_sheet_cut_iteratedFDeriv_continuous key hKeyCont t htSm htComp K_slot hKslotSm d k u
    have h0Cont : Continuous (fun θ : Θ => iteratedFDeriv ℝ k (Φ_0_ang θ) u) := by
      have hq0P : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ σ × X => q_a 0 p.1 p.2) :=
        hqSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
      obtain ⟨C_m, _, hCmPos, _, hSlotM, _⟩ :=
        univGrowingMenu_cutSlot_and_tail_price χ compactχ smoothχ plateauχ coord (fun _ => 0) powers
          M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd k k_tail
      exact room_sheet_fullSlot_iteratedFDeriv_continuous key hKeyCont t htSm
        (U.fullSlot (eb r_i) (eb c_j)) (U.fullSlot_smooth (eb r_i) (eb c_j))
        (fun p => q_a 0 p.1 p.2) hq0P c_pd hc_pd k u C_m hCmPos.le
        (fun θ z y l hl => hSlotM r_i c_j (q_a 0 (key θ) z) (hqBox 0 ⟨le_rfl, zero_le_one⟩ (key θ) z) y l hl)
    exact (hCutCont.sub h0Cont).aestronglyMeasurable
  -- Average over `θ ∂μ` via `MaterialIntegralRows`
  let rowsAng : MaterialIntegralRows J_max w univ μ g_ang :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun θ => ((hCutAngSm θ).sub (h0AngSm θ)).contDiffOn
      measurable := fun k hk u _ => hgMeas k hk u
      envelope := fun _ _ => B_entry
      nonnegative := fun _ _ => ae_of_all _ fun _ => hBentry0
      integrable := fun _ _ => integrable_const B_entry
      bound := fun k hk => ae_of_all _ fun θ u _ => (hgBound θ).2 k hk u (mem_univ u) }
  -- Identify `∫ θ, g_ang θ x ∂μ = angularSiteContinuum μ key t F_a d x (eb r_i) (eb c_j) - t x * Φ₀_a x (eb r_i) (eb c_j)`
  have hEqAvg (x : X) :
      (angularSiteContinuum μ key t F_a (d : ℝ) x - t x • Φ₀_a x) (eb r_i) (eb c_j) =
        ∫ θ : Θ, g_ang θ x ∂μ := by
    let Ev : ChartForm X →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (eb c_j)).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (eb r_i))
    have hProdInt : Integrable (fun p : Θ × X => t p.2 * K_slot ((key p.1, p.2), siteOffset (d : ℝ) x p.2))
        (μ.prod (volume : Measure X)) :=
      continuous_compactSupport_integrable_prod μ (tsupport t) htComp _
        ((htSm.continuous.comp continuous_snd).mul
          (hKslotSm.continuous.comp (((hKeyCont.comp continuous_fst).prodMk continuous_snd).prodMk
            ((continuous_const.sub continuous_snd).const_smul (d : ℝ)⁻¹))))
        (fun _ z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
    have hSwap : ∫ θ : Θ, (∫ z : X, t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z)) ∂μ =
        ∫ z : X, (∫ θ : Θ, t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z) ∂μ) :=
      integral_integral_swap hProdInt
    have hCutEq : angularSiteContinuum μ key t F_a (d : ℝ) x (eb r_i) (eb c_j) =
        ∫ θ : Θ, Φ_cut_ang θ x ∂μ := by
      have hContIntZ : Integrable (fun z : X => t z • angularIntegral μ key F_a (z, siteOffset (d : ℝ) x z)) volume := by
        have hC : Continuous (fun z : X => t z • angularIntegral μ key F_a (z, siteOffset (d : ℝ) x z)) :=
          htSm.continuous.smul ((angularIntegral_smooth μ key hKeyCont F_a hFsm).continuous.comp
            (continuous_id.prodMk ((continuous_const.sub continuous_id).const_smul (d : ℝ)⁻¹)))
        have hS : tsupport (fun z : X => t z • angularIntegral μ key F_a (z, siteOffset (d : ℝ) x z)) ⊆ tsupport t := by
          refine closure_minimal ?_ (isClosed_tsupport t)
          intro z hz; by_contra hNot; apply hz
          dsimp only
          rw [image_eq_zero_of_notMem_tsupport hNot, zero_smul]
        exact hC.integrable_of_hasCompactSupport (htComp.of_isClosed_subset (isClosed_tsupport _) hS)
      change Ev (angularSiteContinuum μ key t F_a (d : ℝ) x) = _
      unfold angularSiteContinuum
      rw [map_smul, smul_eq_mul, ← Ev.integral_comp_comm hContIntZ]
      have hInner (z : X) : Ev (t z • angularIntegral μ key F_a (z, siteOffset (d : ℝ) x z)) =
          ∫ θ : Θ, t z * K_slot ((key θ, z), siteOffset (d : ℝ) x z) ∂μ := by
        have hIntθ : Integrable (fun θ : Θ => F_a ((key θ, z), siteOffset (d : ℝ) x z)) μ :=
          ((hFsm.continuous.comp ((hKeyCont.prodMk continuous_const).prodMk continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        unfold angularIntegral
        rw [map_smul, smul_eq_mul, ← Ev.integral_comp_comm hIntθ, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        exact congrArg (t z * ·) (cutSlotChartForm_apply _ χ coord powers (h ^ ν) _ (eb r_i) (eb c_j))
      simp_rw [hInner]
      rw [← hSwap, ← integral_const_mul]
    have h0Eq : (t x • Φ₀_a x) (eb r_i) (eb c_j) = ∫ θ : Θ, Φ_0_ang θ x ∂μ := by
      by_cases hx : x ∈ O
      · change t x * Φ₀_a x (eb r_i) (eb c_j) = _
        rw [hΦ₀Eq x hx r_i c_j, ← integral_const_mul]
      · have ht0 : t x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (htSuppO h))
        change t x * Φ₀_a x (eb r_i) (eb c_j) = ∫ θ : Θ, t x * _ ∂μ
        simp [ht0]
    have hIntCutAng : Integrable (fun θ : Θ => Φ_cut_ang θ x) μ :=
      (hProdInt.integral_prod_left).const_mul _
    have hInt0Ang : Integrable (fun θ : Θ => Φ_0_ang θ x) μ := by
      have hSub : (fun θ : Θ => Φ_0_ang θ x) = fun θ => Φ_cut_ang θ x - g_ang θ x := by
        funext θ; dsimp only [g_ang]; ring
      rw [hSub]
      have hIntG : Integrable (fun θ : Θ => g_ang θ x) μ :=
        (continuousMultilinearCurryFin0 ℝ X ℝ).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
          (rowsAng.jet_integrable (Nat.zero_le _) (mem_univ x))
      exact hIntCutAng.sub hIntG
    change angularSiteContinuum μ key t F_a (d : ℝ) x (eb r_i) (eb c_j) - (t x • Φ₀_a x) (eb r_i) (eb c_j) = _
    rw [hCutEq, h0Eq, ← integral_sub hIntCutAng hInt0Ang]
  refine ⟨hBentry0, fun k hk x hx => ?_⟩
  rw [funext hEqAvg, rowsAng.integral_jet hk hx]
  have hNorm : ‖∫ θ : Θ, iteratedFDeriv ℝ k (g_ang θ) x ∂μ‖ ≤ B_entry / (w : ℝ) ^ k := by
    have h1 := norm_integral_le_of_norm_le_const (C := B_entry / (w : ℝ) ^ k) (ae_of_all μ fun θ => by
      rw [le_div_iff₀' (pow_pos w.property k)]
      exact (hgBound θ).2 k hk x hx)
    simpa only [probReal_univ, mul_one] using h1
  calc
    (w : ℝ) ^ k * ‖∫ θ : Θ, iteratedFDeriv ℝ k (g_ang θ) x ∂μ‖
        ≤ (w : ℝ) ^ k * (B_entry / (w : ℝ) ^ k) := mul_le_mul_of_nonneg_left hNorm (pow_nonneg w.property.le k)
    _ = B_entry := mul_div_cancel₀ B_entry (pow_pos w.property k).ne'

set_option maxHeartbeats 800000 in
/-- **Single-Room Continuum Transport Operator Specification**:
Given a room's `count` sheets, probability space `(Θ, μ)`, `key : Θ → Ang`, smooth paths
`q_path : Fin count → ℝ → Ang → X → MarkParam J n` taking values in `U.parameters`, defines
`Φ_cut_chart s_i x := ∑ a, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_a) d x`
and proves ALL properties required by `manifold_transport_neumann_closure`:
symmetry, smooth additivity, zero, global `C^∞` smoothness, compact support inside
`closedBall c ((R_g + R_pad) * w)`, and pure Stage-A `C_room * θ_tot * B_s` `WeightedJetBound`
against `Φ₀_chart`! -/
theorem room_continuum_transport_spec {Θ σ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype σ] [DecidableEq σ]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : X) R_χ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (J_max k_tail : ℕ) (L_q : ℝ) (hLq1 : 1 ≤ L_q) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ (μ : Measure Θ) [IsProbabilityMeasure μ]
        (key : Θ → EuclideanSpace ℝ σ) (hKeyCont : Continuous key)
        (count : ℕ) (O : Set X) (opO : IsOpen O)
        (c : X) (w d : Pos) (hdw : (d : ℝ) ≤ (w : ℝ))
        (R_g R_pad : ℝ) (hRg : 0 ≤ R_g) (hRpad : 0 ≤ R_pad)
        (guard : X → ℝ) (hgSm : ContDiff ℝ ∞ guard)
        (hgSuppO : tsupport guard ⊆ O) (hgSuppBall : tsupport guard ⊆ closedBall c (R_g * (w : ℝ)))
        (B_g : ℝ) (hBg : 0 ≤ B_g) (hgJet : WeightedJetBound (J_max + 1) w O guard B_g)
        (h ν θ_tr : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (hν : 0 ≤ ν) (hθtr : 0 ≤ θ_tr)
        (hPad : R_χ * ((d : ℝ) / h ^ ν) ≤ R_pad * (w : ℝ))
        (q_path : Fin count → ℝ → EuclideanSpace ℝ σ → X → MarkParam J n)
        (hqSm : ∀ a, ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ σ) × X => q_path a p.1.1 p.1.2 p.2))
        (hqBox : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ σ, ∀ x : X, q_path a s p x ∈ U.parameters)
        (hqSpace : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k, 1 ≤ k → k ≤ J_max + 1 → ∀ x : X,
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun z => q_path a s (key θ) z) x‖ ≤ L_q)
        (hqDeriv : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
          WeightedJetBound J_max w univ (fun x => deriv (fun r => q_path a r (key θ) x) s) (L_q * θ_tr))
        (Φ₀_col : Fin count → X → ChartForm X)
        (hΦ₀Sm : ∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O)
        (hΦ₀Eq : ∀ a, ∀ x ∈ O, ∀ r_i c_j,
          Φ₀_col a x (eb r_i) (eb c_j) =
            ∫ θ : Θ, (∫ y : X, U.fullSlot (eb r_i) (eb c_j) (q_path a 0 (key θ) x, y)) ∂μ),
        let F_sheet : Fin count → ((EuclideanSpace ℝ σ × X) × X) → ChartForm X := fun a trip =>
          cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ coord powers (h ^ ν) trip.2
        let Φ_cut_chart : (Fin count → X → ℝ) → X → ChartForm X := fun s_i x =>
          ∑ a : Fin count, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x
        let Φ₀_chart : (Fin count → X → ℝ) → X → ChartForm X := fun s_i x =>
          (guard x ^ 2) • ∑ a : Fin count, s_i a x • Φ₀_col a x
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c ((R_g + R_pad) * (w : ℝ))) ∧
        (∀ j ≤ J_max, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) w O (s_i a) B_s) →
          WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
              C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s)) := by
  classical
  intro U eb
  choose C_tr_at hCtr0_at hTr_at using fun j : Fin (J_max + 1) =>
    exists_univGrowingMenu_continuum_transport_price (n := n) (J := J)
      χ compactχ smoothχ plateauχ coord powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      j.val k_tail L_q hLq1
  have hneJ : (Finset.univ : Finset (Fin (J_max + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let C_tr : ℝ := Finset.univ.sup' hneJ C_tr_at
  have hCtr0 : 0 ≤ C_tr := (hCtr0_at ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' C_tr_at (Finset.mem_univ _))
  refine ⟨C_tr, hCtr0, ?_⟩
  intro μ _ key hKeyCont count O opO c w d hdw R_g R_pad hRg hRpad guard hgSm hgSuppO hgSuppBall
    B_g hBg hgJet h ν θ_tr hh hν hθtr hPad q_path hqSm hqBox hqSpace hqDeriv Φ₀_col hΦ₀Sm hΦ₀Eq
    F_sheet Φ_cut_chart Φ₀_chart
  have hFsm (a : Fin count) : ContDiff ℝ ∞ (F_sheet a) := by
    have hq1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ σ × X => q_path a 1 p.1 p.2) :=
      (hqSm a).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    exact cutSlotChartForm_mark_smooth χ smoothχ coord powers (h ^ ν)
      (fun p : EuclideanSpace ℝ σ × X => q_path a 1 p.1 p.2) hq1
  have hGuardComp : HasCompactSupport guard :=
    (isCompact_closedBall c (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport guard) hgSuppBall
  have hExtComp (s : X → ℝ) (hs : ContDiffOn ℝ ∞ s O) : HasCompactSupport (guardedSqExt O guard s) :=
    hGuardComp.of_isClosed_subset (isClosed_tsupport _) (guardedSqExt_spec opO hgSm hgSuppO hs).2.1
  -- 1. Symmetry via `chartFormFlipCLE`
  have hSymm (s_i : Fin count → X → ℝ) (x u v : X) : Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u := by
    have hFlipF (a : Fin count) (trip : (EuclideanSpace ℝ σ × X) × X) :
        chartFormFlipCLE n (F_sheet a trip) = F_sheet a trip := by
      ext u' v'; exact cutSlotChartForm_symm _ χ coord powers (h ^ ν) trip.2 v' u'
    have hFlipTerm (a : Fin count) :
        chartFormFlipCLE n (angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x) =
          angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x := by
      unfold angularSiteContinuum angularIntegral
      rw [map_smul, chartFormFlipCLE_integral]
      congr 1; refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [map_smul, chartFormFlipCLE_integral]
      congr 1; refine integral_congr_ae (ae_of_all _ fun θ => hFlipF a _)
    have hFlipSum : chartFormFlipCLE n (Φ_cut_chart s_i x) = Φ_cut_chart s_i x := by
      dsimp only [Φ_cut_chart]; rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => hFlipTerm a
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hFlipSum) v)) u
  -- 2. Smooth additivity
  have hAdd (s₁ s₂ : Fin count → X → ℝ) (hs₁ : ∀ a, ContDiffOn ℝ ∞ (s₁ a) O)
      (hs₂ : ∀ a, ContDiffOn ℝ ∞ (s₂ a) O) (x : X) :
      Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x := by
    dsimp only [Φ_cut_chart]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hInt (s : X → ℝ) (hs : ContDiffOn ℝ ∞ s O) :
        Integrable (fun z : X => guardedSqExt O guard s z •
          angularIntegral μ key (F_sheet a) (z, siteOffset (d : ℝ) x z)) volume := by
      have hSpec := guardedSqExt_spec opO hgSm hgSuppO hs
      have hC : Continuous (fun z : X => guardedSqExt O guard s z •
          angularIntegral μ key (F_sheet a) (z, siteOffset (d : ℝ) x z)) :=
        hSpec.1.continuous.smul ((angularIntegral_smooth μ key hKeyCont (F_sheet a) (hFsm a)).continuous.comp
          (continuous_id.prodMk ((continuous_const.sub continuous_id).const_smul (d : ℝ)⁻¹)))
      have hS : tsupport (fun z : X => guardedSqExt O guard s z •
          angularIntegral μ key (F_sheet a) (z, siteOffset (d : ℝ) x z)) ⊆ tsupport guard := by
        refine closure_minimal ?_ (isClosed_tsupport guard)
        intro z hz; by_contra hNot; apply hz
        dsimp only
        rw [hSpec.2.2.2 z (image_eq_zero_of_notMem_tsupport hNot), zero_smul]
      exact hC.integrable_of_hasCompactSupport (hGuardComp.of_isClosed_subset (isClosed_tsupport _) hS)
    have hAddExt (z : X) :
        guardedSqExt O guard (fun y => s₁ a y + s₂ a y) z =
          guardedSqExt O guard (s₁ a) z + guardedSqExt O guard (s₂ a) z := by
      dsimp only [guardedSqExt]; split_ifs <;> ring
    unfold angularSiteContinuum
    simp_rw [hAddExt, add_smul]
    rw [integral_add (hInt (s₁ a) (hs₁ a)) (hInt (s₂ a) (hs₂ a)), smul_add]
  -- 3. Zero
  have hZero (x : X) : Φ_cut_chart (fun _ _ => 0) x = 0 := by
    dsimp only [Φ_cut_chart]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hZ (z : X) : guardedSqExt O guard (fun _ => 0) z = 0 := by
      dsimp only [guardedSqExt]; split_ifs <;> simp
    unfold angularSiteContinuum
    simp_rw [hZ, zero_smul, integral_zero, smul_zero]
  -- 4. Smoothness
  have hSm (s_i : Fin count → X → ℝ) (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) O) : ContDiff ℝ ∞ (Φ_cut_chart s_i) :=
    ContDiff.sum fun a _ =>
      angularSiteContinuum_smooth_local μ key hKeyCont (guardedSqExt O guard (s_i a))
        (guardedSqExt_spec opO hgSm hgSuppO (hs a)).1 (hExtComp (s_i a) (hs a)) (F_sheet a) (hFsm a) (d : ℝ)
  -- 5. Compact support in `closedBall c ((R_g + R_pad) * w)`
  have hSupp (s_i : Fin count → X → ℝ) (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) O) :
      tsupport (Φ_cut_chart s_i) ⊆ closedBall c ((R_g + R_pad) * (w : ℝ)) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx; by_contra hNot; apply hx
    have hDistX : (R_g + R_pad) * (w : ℝ) < ‖x - c‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hNot; exact hNot
    have hPowPos : 0 < h ^ ν := Real.rpow_pos_of_pos hh.1 ν
    dsimp only [Φ_cut_chart]
    refine Finset.sum_eq_zero fun a _ => ?_
    unfold angularSiteContinuum
    have hIntZ : (fun z : X => guardedSqExt O guard (s_i a) z •
        angularIntegral μ key (F_sheet a) (z, siteOffset (d : ℝ) x z)) = fun _ => 0 := by
      funext z
      by_cases hz : z ∈ tsupport guard
      · have hDistZ : ‖z - c‖ ≤ R_g * (w : ℝ) := by
          simpa only [mem_closedBall, dist_eq_norm] using hgSuppBall hz
        have hDistXZ : R_pad * (w : ℝ) < ‖x - z‖ := by
          have hTri : ‖x - c‖ ≤ ‖x - z‖ + ‖z - c‖ := by
            have h1 : x - c = (x - z) + (z - c) := by abel
            rw [h1]; exact norm_add_le _ _
          linarith only [hDistX, hDistZ, hTri]
        have hOffOut : h ^ ν • siteOffset (d : ℝ) x z ∉ tsupport χ := by
          intro hInχ
          have hLe : ‖h ^ ν • siteOffset (d : ℝ) x z‖ ≤ R_χ := by
            simpa only [mem_closedBall, dist_zero_right] using hχSupp hInχ
          have hNormEq : ‖h ^ ν • siteOffset (d : ℝ) x z‖ = (h ^ ν / (d : ℝ)) * ‖x - z‖ := by
            unfold siteOffset
            rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hPowPos.le (inv_nonneg.mpr d.property.le)),
              div_eq_mul_inv]
          rw [hNormEq] at hLe
          have hMul : ‖x - z‖ ≤ R_χ * ((d : ℝ) / h ^ ν) := by
            have h1 := mul_le_mul_of_nonneg_left hLe (div_nonneg d.property.le hPowPos.le)
            have hLhs : (d : ℝ) / h ^ ν * (h ^ ν / (d : ℝ) * ‖x - z‖) = ‖x - z‖ := by
              field_simp [d.property.ne', hPowPos.ne']
            linarith only [h1, hLhs]
          linarith only [hDistXZ, hMul, hPad]
        have hAngZ : angularIntegral μ key (F_sheet a) (z, siteOffset (d : ℝ) x z) = 0 := by
          unfold angularIntegral
          have hFun : (fun θ : Θ => F_sheet a ((key θ, z), siteOffset (d : ℝ) x z)) = fun _ => 0 := by
            funext θ
            exact cutSlotChartForm_eq_zero_of_notMem_tsupport _ χ coord powers (h ^ ν) _ hOffOut
          rw [hFun, integral_zero]
        rw [hAngZ, smul_zero]
      · rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.2 z (image_eq_zero_of_notMem_tsupport hz), zero_smul]
    rw [hIntZ, integral_zero, smul_zero]
  -- 6. Continuum-vs-depth-0 `WeightedJetBound`
  have hDiff (j : ℕ) (hj : j ≤ J_max) (s_i : Fin count → X → ℝ) (B_s : ℝ) (hBs : 0 ≤ B_s)
      (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) O) (hsJet : ∀ a, WeightedJetBound (j + 1) w O (s_i a) B_s) :
      WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
        ((count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
          C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s) := by
    let jF : Fin (J_max + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let B_t : ℝ := (2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2 * B_s
    have hBt0 : 0 ≤ B_t := by dsimp only [B_t]; positivity
    have hdw0 : 0 ≤ (d : ℝ) / (w : ℝ) := div_nonneg d.property.le w.property.le
    have hPow0 : 0 ≤ h ^ ((k_tail : ℝ) * ν) := Real.rpow_nonneg hh.1.le _
    let B_sheet : ℝ := (n : ℝ) ^ 2 * (C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t)
    have hBsheet0 : 0 ≤ B_sheet := by dsimp only [B_sheet]; positivity
    have hEach (a : Fin count) :
        WeightedJetBound j w univ
          (fun x => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x -
            guardedSqExt O guard (s_i a) x • Φ₀_col a x) B_sheet := by
      have hgJ1 : WeightedJetBound (j + 1) w O guard B_g :=
        ⟨hgJet.1, fun l hl x hx => hgJet.2 l (by omega) x hx⟩
      have htJ1 : WeightedJetBound (j + 1) w univ (guardedSqExt O guard (s_i a)) B_t := by
        have h1 := guardedSqExt_weightedJetBound opO hgSm hgSuppO hBg hgJ1 (hs a) (hsJet a)
        have hPow : (2 : ℝ) ^ (2 * (j + 1)) ≤ (2 : ℝ) ^ (2 * (J_max + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hLe : (2 : ℝ) ^ (2 * (j + 1)) * B_g ^ 2 * B_s ≤ B_t := by
          dsimp only [B_t]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (sq_nonneg B_g)) hBs
        exact ⟨hBt0, fun l hl x hx => (h1.2 l hl x hx).trans hLe⟩
      have hSpec := guardedSqExt_spec opO hgSm hgSuppO (hs a)
      have hBase := room_sheet_continuum_diff_bound χ compactχ smoothχ plateauχ coord powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd j k_tail L_q hLq1 (C_tr_at jF) (hCtr0_at jF) (hTr_at jF)
        μ key hKeyCont w d hdw h ν θ_tr hh hν hθtr O opO
        (guardedSqExt O guard (s_i a)) hSpec.1 (hExtComp (s_i a) (hs a)) (hSpec.2.1.trans hgSuppO)
        B_t hBt0 htJ1 (q_path a) (hqSm a) (hqBox a)
        (fun s hs' θ k hk1 hk2 x => hqSpace a s hs' θ k hk1 (by omega) x)
        (fun s hs' θ => ⟨(hqDeriv a s hs' θ).1, fun l hl x hx => (hqDeriv a s hs' θ).2 l (hl.trans hj) x hx⟩)
        (Φ₀_col a) (hΦ₀Sm a) (hΦ₀Eq a)
      have hCle : C_tr_at jF ≤ C_tr := Finset.le_sup' C_tr_at (Finset.mem_univ jF)
      have hBndLe : (n : ℝ) ^ 2 * (C_tr_at jF * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t) ≤
          B_sheet := by
        dsimp only [B_sheet]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle (by positivity)) hBt0)
          (sq_nonneg _)
      exact ⟨hBsheet0, fun l hl x hx => (hBase.2 l hl x hx).trans hBndLe⟩
    have hDiffEq : (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x) =
        fun x => ∑ a : Fin count,
          (angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x -
            guardedSqExt O guard (s_i a) x • Φ₀_col a x) := by
      funext x
      dsimp only [Φ_cut_chart, Φ₀_chart]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hx : x ∈ O
      · rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.1 x hx, mul_smul]
      · have hg0 : guard x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hgSuppO h))
        rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.2 x hg0, hg0]
        simp
    have hEachSm (a : Fin count) : ContDiff ℝ ∞
        (fun x => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x -
          guardedSqExt O guard (s_i a) x • Φ₀_col a x) := by
      have h1 := angularSiteContinuum_smooth_local μ key hKeyCont (guardedSqExt O guard (s_i a))
        (guardedSqExt_spec opO hgSm hgSuppO (hs a)).1 (hExtComp (s_i a) (hs a)) (F_sheet a) (hFsm a) (d : ℝ)
      have h2 : ContDiff ℝ ∞ (fun x => guardedSqExt O guard (s_i a) x • Φ₀_col a x) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x ∈ O
        · exact (guardedSqExt_spec opO hgSm hgSuppO (hs a)).1.contDiffAt.smul
            ((hΦ₀Sm a).contDiffAt (opO.mem_nhds hx))
        · have hxOff : x ∉ tsupport guard := fun h => hx (hgSuppO h)
          refine (contDiffAt_const (c := (0 : ChartForm X))).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxOff] with y hy
          rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.2 y hy, zero_smul]
      exact h1.sub h2
    rw [hDiffEq]
    refine ⟨?_, fun k hk x hx => ?_⟩
    · positivity
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hEachSm a).contDiffAt.of_le (by simp))]
    calc
      (w : ℝ) ^ k * ‖∑ a : Fin count, iteratedFDeriv ℝ k
          (fun y => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) y -
            guardedSqExt O guard (s_i a) y • Φ₀_col a y) x‖
          ≤ (w : ℝ) ^ k * ∑ a : Fin count, ‖iteratedFDeriv ℝ k
              (fun y => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) y -
                guardedSqExt O guard (s_i a) y • Φ₀_col a y) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le k)
      _ = ∑ a : Fin count, (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k
            (fun y => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) y -
              guardedSqExt O guard (s_i a) y • Φ₀_col a y) x‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _a : Fin count, B_sheet := Finset.sum_le_sum fun a _ => (hEach a).2 k hk x hx
      _ = (count : ℝ) * B_sheet := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
            C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s := by
            dsimp only [B_sheet, B_t]; ring
  exact ⟨hSymm, hAdd, hZero, hSm, hSupp, hDiff⟩

set_option maxHeartbeats 800000 in
/-- **Single-Room Discrete-to-Continuum Hermitian Quadrature Bridge (`room_hermitian_quadrature_error`)**:
Identifies the discrete lattice-and-atom Hermitian tensor sum
`∑ a, ∑ m : ↥sites, ∑ l, scaledGaussianHermitianTensor (B a m l) (mag a m l)` literally with
`∑ a, angularSiteSample sites r_step d R key (guardedSqExt O guard (σ_tot a)) (F_sheet a)` on
`(site.chart s).target`, and proves the width-`d` `WeightedJetBound J_out` quadrature error against
`Φ_cut_chart σ_tot` via `exists_rescaled_subBall_quadrature_exact_radius`! -/
theorem room_hermitian_quadrature_error {M «ι» Θ σ : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace X M] [IsManifold IM ∞ M] [Fintype «ι»]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype σ] [DecidableEq σ]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (R_cut : ℝ) (hRcut : 0 ≤ R_cut) (c_gauss : ℝ) (hc : 0 < c_gauss) (P N J_out : ℕ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    ∃ A ≥ (0 : ℝ), ∃ E_q ≥ (0 : ℝ),
      ∀ (site : MixedPhysicalSite Reg «ι» n M) (s : «ι»)
        (a_ang : EuclideanSpace ℝ σ) (ρ : ℝ), 0 ≤ ρ →
        ∀ (count : ℕ) (O : Set X) (opO : IsOpen O) (c : X) (w d r_step ρ_cut : Pos),
        (r_step : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (w : ℝ) →
        ∀ (guard : X → ℝ) (hgSm : ContDiff ℝ ∞ guard)
          (hgSuppO : tsupport guard ⊆ O) (hgSuppBall : tsupport guard ⊆ closedBall c (R_cut * (w : ℝ)))
          (σ_tot amp : Fin count → X → ℝ),
        (∀ a, ContDiffOn ℝ ∞ (σ_tot a) O) →
        (∀ a, ∀ x ∈ O, (1 / 2 : ℝ) ≤ σ_tot a x) →
        (∀ a, ∀ x ∈ O, amp a x ^ 2 = guard x ^ 2 * σ_tot a x) →
        (∀ a x, guard x = 0 → amp a x = 0) →
        ∀ (q_ang : Fin count → EuclideanSpace ℝ σ → X → MarkParam J n),
        (∀ a, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ σ × X => q_ang a p.1 p.2)) →
        (∀ a p z, (markParamToPolynomialMark (q_ang a p z)).width = (d : ℝ) ∧
          (markParamToPolynomialMark (q_ang a p z)).weight = 1) →
        let F_sheet : Fin count → ((EuclideanSpace ℝ σ × X) × X) → ChartForm X := fun a trip =>
          cutSlotChartForm (U.mark (q_ang a trip.1.1 trip.1.2)) χ coord powers (ρ_cut : ℝ) trip.2
        ∀ (M_room : ℝ), 0 ≤ M_room →
        (∀ a, ∀ p ∈ contractedAngularBody coords a_ang ρ, ∀ u : X,
          let m₀ : Fin n → ℤ := fun i => ⌊-(c i / (r_step : ℝ))⌋
          let c₀ : X := physicalLatticeSite (r_step : ℝ) m₀
          c₀ + (w : ℝ) • u ∈ tsupport guard →
          ∀ y : X, ∀ q ≤ max (P + 1 + J_out) (J_out + N + n + 1),
          let F_unit : ((EuclideanSpace ℝ σ × X) × X) → ChartForm X := fun trip =>
            guardedSqExt O guard (σ_tot a) (c₀ + (w : ℝ) • trip.1.2) •
              F_sheet a ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
          ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-c_gauss * ‖y‖ ^ 2)) →
        let hgComp : HasCompactSupport guard :=
          (isCompact_closedBall c (R_cut * (w : ℝ))).of_isClosed_subset (isClosed_tsupport guard) hgSuppBall
        let sites := physicalLatticeSites (tsupport guard) hgComp r_step
        ∀ (L : ℕ)
          (R : ∀ (_a : Fin count) (_m : ↥sites), PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L)
          (_R_def : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coords) L)
          (fit : ∀ (a : Fin count) (m : ↥sites) (l : Fin L),
            primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
              (site.chart s).target)
          (win : ∀ (a : Fin count) (m : ↥sites) (l : Fin L),
            (site.chart s).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y))
              (physicalLatticeSite (r_step : ℝ) m.val) d ⊆ site.window s),
        let key := fun θ => a_ang + ρ • angularVector coords θ
        let B_mat := fun (a : Fin count) (m : ↥sites) (l : Fin L) =>
          U.material site s (q_ang a (key ((R a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
            (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
        let mag := fun (a : Fin count) (m : ↥sites) (l : Fin L) =>
          Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (R a m).weight l) *
            amp a (physicalLatticeSite (r_step : ℝ) m.val)
        let H_room : TensorSection (I := IM) (M := M) :=
          ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)
        let Φ_cut_room : X → ChartForm X := fun x =>
          ∑ a : Fin count, angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) x
        (closure {x : M | H_room x ≠ 0} ⊆ site.window s) ∧
        (ContDiffOn ℝ ∞ (chartTensorField (site.chart s) H_room) (site.chart s).target) ∧
        (∀ x ∈ (site.chart s).target,
          chartTensorField (site.chart s) H_room x =
            ∑ a : Fin count, angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key
              (guardedSqExt O guard (σ_tot a)) (F_sheet a) x) ∧
        WeightedJetBound J_out d (site.chart s).target
          (fun x => Φ_cut_room x - chartTensorField (site.chart s) H_room x)
          ((count : ℝ) * (A * M_room * ρ ^ (P + 1) + E_q * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N)) := by
  classical
  intro U
  obtain ⟨A, hA0, E_q, hEq0, hQuad⟩ :=
    exists_rescaled_subBall_quadrature_exact_radius (n := n) (B := ChartForm X)
      μ coords cc R_cut hRcut c_gauss hc P N J_out
  refine ⟨A, hA0, E_q, hEq0, ?_⟩
  intro site s a_ang ρ hρ count O opO c w d r_step ρ_cut hrd hdw guard hgSm hgSuppO hgSuppBall
    σ_tot amp hσSm hσPos hAmpSq hAmpZero q_ang hqSm hqWW F_sheet M_room hMroom hFjet
    hgComp sites L R R_def fit win key B_mat mag H_room Φ_cut_room
  have hFsm (a : Fin count) : ContDiff ℝ ∞ (F_sheet a) :=
    cutSlotChartForm_mark_smooth χ smoothχ coord powers (ρ_cut : ℝ)
      (fun p : EuclideanSpace ℝ σ × X => q_ang a p.1 p.2) (hqSm a)
  -- Exact support equality `tsupport (guardedSqExt O guard (σ_tot a)) = tsupport guard` (since `σ_tot ≥ 1/2` on `O`!)
  have hTsuppEq (a : Fin count) : tsupport (guardedSqExt O guard (σ_tot a)) = tsupport guard := by
    have hSuppEq : Function.support (guardedSqExt O guard (σ_tot a)) = Function.support guard := by
      ext z
      simp only [Function.mem_support]
      by_cases hz : z ∈ O
      · rw [(guardedSqExt_spec opO hgSm hgSuppO (hσSm a)).2.2.1 z hz]
        have hσNe : σ_tot a z ≠ 0 := by linarith only [hσPos a z hz]
        simp [hσNe]
      · have hg0 : guard z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hgSuppO h))
        rw [(guardedSqExt_spec opO hgSm hgSuppO (hσSm a)).2.2.2 z hg0, hg0]
    unfold tsupport; rw [hSuppEq]
  -- Support, smoothness, and source-chart formula for each atom `scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)`
  have hAtomSpec (a : Fin count) (m : ↥sites) (l : Fin L) :=
    fixedGaussianMaterial_scaled_hermitian_tensor (n := n) (M := M) («ι» := «ι»)
      χ compactχ smoothχ coord powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      site s (q_ang a (key ((R a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
      (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
      (hqWW a _ _).1 (hqWW a _ _).2 (mag a m l)
  -- 1. Support closure of `H_room` inside `site.window s`
  have hSuppH : closure {x : M | H_room x ≠ 0} ⊆ site.window s := by
    let S_all : Set M := ⋃ a : Fin count, ⋃ m : ↥sites, ⋃ l : Fin L,
      (B_mat a m l).chart.symm '' (B_mat a m l).body
    have hSclosed : IsClosed S_all :=
      isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun m =>
        isClosed_iUnion_of_finite fun l => (B_mat a m l).closedBody
    have hSwin : S_all ⊆ site.window s := by
      rintro x hx
      rcases mem_iUnion.mp hx with ⟨a, hx⟩
      rcases mem_iUnion.mp hx with ⟨m, hx⟩
      rcases mem_iUnion.mp hx with ⟨l, hx⟩
      exact win a m l hx
    refine (closure_minimal ?_ hSclosed).trans hSwin
    intro x hx
    by_contra hNot
    apply hx
    have hZeroEach (a : Fin count) (m : ↥sites) (l : Fin L) :
        scaledGaussianHermitianTensor (B_mat a m l) (mag a m l) x = 0 := by
      by_contra hNe
      apply hNot
      exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨l,
        (hAtomSpec a m l).1 (subset_closure hNe)⟩⟩⟩
    ext u v
    change (∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L,
      scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)) x u v = 0
    rw [tensorSection_sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [tensorSection_sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [tensorSection_sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hZeroEach a m l]; rfl
  -- 2. Smoothness of `chartTensorField (site.chart s) H_room` on `(site.chart s).target`
  have hSmH : ContDiffOn ℝ ∞ (chartTensorField (site.chart s) H_room) (site.chart s).target := by
    dsimp only [H_room]
    rw [chartTensorField_sum]
    have hFunEq : (∑ a : Fin count, chartTensorField (site.chart s)
        (∑ m : ↥sites, ∑ l : Fin L, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l))) =
        fun x => ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L,
          chartTensorField (site.chart s) (scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)) x := by
      funext x
      simp only [Finset.sum_apply, chartTensorField_sum]
    rw [hFunEq]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun l _ =>
      (hAtomSpec a m l).2.1
  -- 3. Exact source-chart equality with `∑ a, angularSiteSample`
  have hEvalH (x : X) (hx : x ∈ (site.chart s).target) :
      chartTensorField (site.chart s) H_room x =
        ∑ a : Fin count, angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key
          (guardedSqExt O guard (σ_tot a)) (F_sheet a) x := by
    ext u v
    dsimp only [H_room]
    rw [chartTensorField_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, chartTensorField_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold angularSiteSample
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    have hEv : chartTensorField (site.chart s) (scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)) x u v =
        mag a m l ^ 2 * (U.mark (q_ang a (key ((R a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))).cutSlot
          χ coord (fun _ => 0) powers (ρ_cut : ℝ)
          (siteOffset (d : ℝ) x (physicalLatticeSite (r_step : ℝ) m.val)) u v :=
      (hAtomSpec a m l).2.2 x hx u v
    rw [hEv]
    dsimp only [F_sheet]
    rw [cutSlotChartForm_apply]
    have hMagSq : mag a m l ^ 2 =
        ((r_step : ℝ) / (d : ℝ)) ^ n * (guardedSqExt O guard (σ_tot a) (physicalLatticeSite (r_step : ℝ) m.val) *
          (R a m).weight l) := by
      have hW0 : 0 ≤ (R a m).weight l := ((R a m).positive l).le
      have hRat0 : 0 ≤ ((r_step : ℝ) / (d : ℝ)) ^ n := pow_nonneg (div_nonneg r_step.property.le d.property.le) n
      dsimp only [mag]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hRat0 hW0)]
      have hAmpEq : amp a (physicalLatticeSite (r_step : ℝ) m.val) ^ 2 =
          guardedSqExt O guard (σ_tot a) (physicalLatticeSite (r_step : ℝ) m.val) := by
        by_cases hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O
        · rw [hAmpSq a _ hmO, (guardedSqExt_spec opO hgSm hgSuppO (hσSm a)).2.2.1 _ hmO]
        · have hg0 : guard (physicalLatticeSite (r_step : ℝ) m.val) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hmO (hgSuppO h))
          rw [hAmpZero a _ hg0, (guardedSqExt_spec opO hgSm hgSuppO (hσSm a)).2.2.2 _ hg0, zero_pow two_ne_zero]
      rw [hAmpEq]; ring
    rw [hMagSq]; ring
  -- 4. Width-`d` `WeightedJetBound J_out` error against `Φ_cut_room` via `hQuad`
  have hQuadEach (a : Fin count) (x : X) (k : ℕ) (hk : k ≤ J_out) :
      (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun q =>
        angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
        angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) x‖ ≤
        A * M_room * ρ ^ (P + 1) + E_q * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N := by
    have htSpec := guardedSqExt_spec opO hgSm hgSuppO (hσSm a)
    have htComp : HasCompactSupport (guardedSqExt O guard (σ_tot a)) :=
      hgComp.of_isClosed_subset (isClosed_tsupport _) htSpec.2.1
    have hSitesEq : physicalLatticeSites (tsupport (guardedSqExt O guard (σ_tot a))) htComp r_step = sites := by
      ext m
      simp only [sites, mem_physicalLatticeSites, hTsuppEq a]
    have hRes := hQuad a_ang ρ hρ c w d r_step hrd hdw
      (guardedSqExt O guard (σ_tot a)) htSpec.1 htComp (htSpec.2.1.trans hgSuppBall)
      (F_sheet a) (hFsm a) M_room hMroom
      (fun p hp u hu y q hq => hFjet a p hp u (htSpec.2.1 hu) y q hq)
      L (fun m => R a ⟨m.val, hSitesEq ▸ m.property⟩) R_def x k hk
    have hSampEq :
        angularSiteSample (physicalLatticeSites (tsupport (guardedSqExt O guard (σ_tot a))) htComp r_step)
          (r_step : ℝ) (d : ℝ) (fun m => R a ⟨m.val, hSitesEq ▸ m.property⟩) key
          (guardedSqExt O guard (σ_tot a)) (F_sheet a) =
        angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) := by
      funext q
      unfold angularSiteSample
      congr 1
      refine Finset.sum_bij (fun m _ => ⟨m.val, hSitesEq ▸ m.property⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun m₁ _ m₂ _ h => Subtype.ext (congrArg (Subtype.val : ↥sites → Fin n → ℤ) h))
        (fun m _ => ⟨⟨m.val, hSitesEq.symm ▸ m.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hSampEq] at hRes
    have hNeg :
        (fun q => angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
          angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) =
        -(fun q => angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q -
          angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q) := by
      funext q; simp
    rw [hNeg, iteratedFDeriv_neg_apply, norm_neg]
    exact hRes
  have hDiffJet : WeightedJetBound J_out d (site.chart s).target
      (fun x => Φ_cut_room x - chartTensorField (site.chart s) H_room x)
      ((count : ℝ) * (A * M_room * ρ ^ (P + 1) + E_q * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N)) := by
    have hck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
    have hTermSm (a : Fin count) : ContDiff ℝ ∞
        (fun q => angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
          angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) := by
      have htSpec := guardedSqExt_spec opO hgSm hgSuppO (hσSm a)
      have htComp : HasCompactSupport (guardedSqExt O guard (σ_tot a)) :=
        hgComp.of_isClosed_subset (isClosed_tsupport _) htSpec.2.1
      exact (angularSiteContinuum_smooth_local μ key hck _ htSpec.1 htComp (F_sheet a) (hFsm a) (d : ℝ)).sub
        (angularSiteSample_smooth_local sites (r_step : ℝ) (d : ℝ) (R a) key _ (F_sheet a) (hFsm a))
    refine ⟨?_, fun k hk x hx => ?_⟩
    · have hr0 : 0 ≤ (r_step : ℝ) := r_step.property.le
      have hd0 : 0 ≤ (d : ℝ) := d.property.le
      positivity
    have hEv : (fun q => Φ_cut_room q - chartTensorField (site.chart s) H_room q) =ᶠ[𝓝 x]
        fun q => ∑ a : Fin count,
          (angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
           angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) := by
      filter_upwards [(site.chart s).open_target.mem_nhds hx] with q hq
      rw [hEvalH q hq]
      dsimp only [Φ_cut_room]
      rw [Finset.sum_sub_distrib]
    rw [(hEv.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (fun a _ => (hTermSm a).contDiffAt.of_le (by simp))]
    calc
      (d : ℝ) ^ k * ‖∑ a : Fin count, iteratedFDeriv ℝ k
          (fun q => angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
            angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) x‖
          ≤ (d : ℝ) ^ k * ∑ a : Fin count, ‖iteratedFDeriv ℝ k
              (fun q => angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
                angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d.property.le k)
      _ = ∑ a : Fin count, (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k
            (fun q => angularSiteContinuum μ key (guardedSqExt O guard (σ_tot a)) (F_sheet a) (d : ℝ) q -
              angularSiteSample sites (r_step : ℝ) (d : ℝ) (R a) key (guardedSqExt O guard (σ_tot a)) (F_sheet a) q) x‖ :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _a : Fin count, (A * M_room * ρ ^ (P + 1) + E_q * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N) :=
            Finset.sum_le_sum fun a _ => hQuadEach a x k hk
      _ = (count : ℝ) * (A * M_room * ρ ^ (P + 1) + E_q * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hSuppH, hSmH, hEvalH, hDiffJet⟩

end RoomTransportAndQuadrature

#print axioms exists_joint_angular_spatial_price_exact_radius
#print axioms exists_rescaled_subBall_quadrature_exact_radius
#print axioms smooth_ang_space_extension_in_compactMarkBox
#print axioms guardedSqExt_spec
#print axioms guardedSqExt_weightedJetBound
#print axioms cutSlotChartForm_apply
#print axioms cutSlotChartForm_symm
#print axioms cutSlotChartForm_eq_zero_of_notMem_tsupport
#print axioms cutSlotChartForm_smooth
#print axioms room_continuum_transport_spec
#print axioms room_hermitian_quadrature_error

end CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
