import CriticalEmbedding.Feedback.Neon2MainContinuumKernel
import CriticalEmbedding.Feedback.MovingProjectionJets

/-!
# Zero-`Coefficients/` Room Kernel-Projector, Graph, Dual-Frame & Segment Jets (`Neon2MainRoomGeometryJets`)

Pure zero-`Coefficients/` bridge converting the room's `WeightedJetBound` on `«D».row` and
`fderiv ℝ «D».row` (at scale `w_big = 2 * t_big ≥ b`) + `‖metricRowRightInverse met («D».row x)‖ ≤ K_reader`
into pure Stage-A `ForcingJet`s for every spatial geometry object consumed by the room transport solver:

1. **`room_mixedStressCovector_norm_le`**:
   Zero-`Coefficients/` 5-line operator-norm bound `‖mixedStressCovector j ξ u‖ ≤ C_mix * ‖ξ‖ * ‖u‖`.
2. **`exists_room_kernelPart_graph_and_dual_jets`**:
   Applies `MovingProjectionJets.exists_metricKernelProjection_slope_jet_price` (for BOTH `met` and
   Euclidean `toDual ℝ S`) together with `iteratedFDeriv_resolvent_bound` (for `T z = «D».row z ∘ R₀`
   and `A y = P y ∘ P z₀ + (I - P y) ∘ (I - P z₀)`) to deliver pure Stage-A constants
   `(M_P, M_dP, M_incl, P₁_dual)` certifying:
   - `ForcingJet N w_big O O (fun x => metricKernelProjection met («D».row x)) M_P`,
   - `ForcingJet N w_big O O (fderiv ℝ (fun x => metricKernelProjection met («D».row x))) M_dP`,
   - `ForcingJet N w_big O O (purchasedGlobalKernelGraph «D» x₀ O ...).inclusion M_incl`,
   - `dual : κ → E n → StrongDual ℝ S` expanding `t - R_eucl (row y t) = ∑ a, dual a y t • materialKernelRows`
     with `ForcingJet N obs O {x} (fun y => dual a y t) (‖t‖ * P₁_dual)` for EVERY `obs ≤ w_big`!
3. **`exists_room_stressArrays_segment_bound`**:
   Upgrades `ForcingJet` on `«D».kernelPart`, `fderiv ℝ «D».kernelPart`, and `homogeneousStress`
   into `Tw_z.Segment m S_ord 1 (W_z z) (primaryNormalized 1 (W_z z) d (W_z x)) d b C₀_seg` with
   pure Stage-A `C₀_seg` (feeding directly into `Neon2MainRoomHomotopy.exists_room_sourceProjection_price`)!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Matrix Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

local notation "Pos" => {s : ℝ // 0 < s}

private lemma iteratedFDeriv_comp_clm_right_at
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E₁ →L[ℝ] E₂) {f : E₂ → F} {x : E₁} {k : ℕ}
    (hf : ContDiffAt ℝ ∞ f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ : Fin k => L) := by
  obtain ⟨nbhd, nearby, reg⟩ := hf.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O, hO, openO, pointO⟩ := _root_.mem_nhds_iff.mp nearby
  have openU : IsOpen (L ⁻¹' O) := openO.preimage L.continuous
  have pointU : x ∈ L ⁻¹' O := pointO
  have chain := L.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
    openU.uniqueDiffOn pointO (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k openU pointU,
    iteratedFDerivWithin_of_isOpen k openO pointO] at chain

private lemma forcingJet_comp_linearMap_norm_le_one
    {n : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {w : Pos} {O : Set (E n)} (opO : IsOpen O)
    (L : Y →ₗ[ℝ] Z) (hL : ∀ y : Y, ‖L y‖ ≤ ‖y‖)
    {f : E n → Y} {M : ℝ} (hf : ForcingJet N w O O f M) :
    ForcingJet N w O O (fun x => L (f x)) M := by
  let Lc : Y →L[ℝ] Z := LinearMap.toContinuousLinearMap L
  have hLc : ‖Lc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact hL y
  exact (ForcingJet.linear opO Subset.rfl Lc hf).increase
    ((mul_le_mul_of_nonneg_right hLc hf.budget.2.1).trans_eq (one_mul M))

/-! ## Section 1: Zero-`Coefficients/` `mixedStressCovector` Norm & Room Kernel-Projector Jets -/

section KernelAndDualJets

/-- Zero-`Coefficients/` operator-norm bound for `mixedStressCovector`. -/
theorem room_mixedStressCovector_norm_le {n : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (ξ u : StrongDual ℝ (E n)) :
    ‖mixedStressCovector j ξ u‖ ≤ ‖contractionKernelCovectorOperator j.toLinearMap‖ * ‖ξ‖ * ‖u‖ := by
  let contract := contractionKernelCovectorOperator j.toLinearMap
  change ‖ξ.comp (contract u)‖ ≤ ‖contract‖ * ‖ξ‖ * ‖u‖
  calc
    ‖ξ.comp (contract u)‖ ≤ ‖ξ‖ * ‖contract u‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ξ‖ * (‖contract‖ * ‖u‖) := mul_le_mul_of_nonneg_left (contract.le_opNorm u) (norm_nonneg _)
    _ = ‖contract‖ * ‖ξ‖ * ‖u‖ := by ring

private lemma clm_isInvertible_of_sub_id_norm_lt_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V) (h : ‖T - ContinuousLinearMap.id ℝ V‖ < 1) :
    T.IsInvertible := by
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hxPos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : ‖x‖ = ‖(T - ContinuousLinearMap.id ℝ V) x‖ := by
      change ‖x‖ = ‖T x - x‖
      have hx' : T x = 0 := hx
      rw [hx', zero_sub, norm_neg]
    have h2 : ‖(T - ContinuousLinearMap.id ℝ V) x‖ < ‖x‖ :=
      ((T - ContinuousLinearMap.id ℝ V).le_opNorm x).trans_lt (by nlinarith)
    linarith
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eL : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective T.toLinearMap hbij
  refine ⟨eL.toContinuousLinearEquiv, ?_⟩
  ext x; rfl

private lemma norm_inverse_le_two_of_sub_id_le_half {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V →L[ℝ] V) (hSmall : ‖A - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ 2 := by
  have hInv : A.IsInvertible := clm_isInvertible_of_sub_id_norm_lt_one A (by linarith only [hSmall])
  refine ⟨hInv, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_⟩
  let u := A.inverse y
  have hAu : A u = y := hInv.self_apply_inverse y
  have hDiff : ‖u - y‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    have hEq : u - y = -(A - ContinuousLinearMap.id ℝ V) u := by
      simp only [_root_.sub_apply, ContinuousLinearMap.id_apply, hAu, neg_sub]
    rw [hEq, norm_neg]
    exact ((A - ContinuousLinearMap.id ℝ V).le_opNorm u).trans (mul_le_mul_of_nonneg_right hSmall (norm_nonneg u))
  have hTri : ‖u‖ - ‖y‖ ≤ ‖u - y‖ := norm_sub_norm_le u y
  linarith only [hDiff, hTri]

private lemma forcingJet_of_fderiv_and_zero {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {w : Pos} {O : Set (E n)} {f : E n → V} {M₀ M₁ : ℝ}
    (hw1 : (w : ℝ) ≤ 1) (hSm : ContDiffOn ℝ ∞ f O)
    (hZero : ∀ x ∈ O, ‖f x‖ ≤ M₀)
    (hFderiv : ForcingJet N w O O (fderiv ℝ f) M₁) :
    ForcingJet N w O O f (max (max 0 M₀) M₁) := by
  refine ⟨hSm, hSm.of_le (by simp), le_max_of_le_left (le_max_left 0 M₀), fun j hj x hx => ?_⟩
  cases j with
  | zero =>
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact (hZero x hx).trans ((le_max_right 0 M₀).trans (le_max_left _ _))
  | succ r =>
    have h1 := hFderiv.budget.2.2 r (by omega) x hx
    rw [norm_iteratedFDeriv_fderiv] at h1
    have hwPow : (w : ℝ) ^ (r + 1) ≤ (w : ℝ) ^ r := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg w.property.le r) hw1
    calc
      (w : ℝ) ^ (r + 1) * ‖iteratedFDeriv ℝ (r + 1) f x‖
          ≤ (w : ℝ) ^ r * ‖iteratedFDeriv ℝ (r + 1) f x‖ := mul_le_mul_of_nonneg_right hwPow (norm_nonneg _)
      _ ≤ M₁ := h1
      _ ≤ max (max 0 M₀) M₁ := le_max_right _ _

/-- **Pure Stage-A Room Kernel-Projector, Graph Inclusion, and Dual-Frame `ForcingJet`s**:
Upgrades `WeightedJetBound N w_big` on `«D».row` and `fderiv ℝ «D».row` + `‖metricRowRightInverse met («D».row x)‖ ≤ K_reader`
into pure Stage-A `ForcingJet`s on `«D».kernelPart`, `fderiv ℝ «D».kernelPart`,
`(purchasedGlobalKernelGraph «D» x₀ O ...).inclusion`, and the global smooth dual frame `dual` from
`exists_global_room_kernel_coordinates`! -/
theorem exists_room_kernelPart_graph_and_dual_jets {n k : ℕ} {M S : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (hMetPos : ∀ v : S, v ≠ 0 → 0 < met v v)
    (N : ℕ) (K_reader R_row B_coord : ℝ)
    (hK : 0 ≤ K_reader) (hR : 0 ≤ R_row) (hB : 0 ≤ B_coord) :
    ∃ (M_P M_dP M_incl P₁_dual : ℝ),
      0 ≤ M_P ∧ 0 ≤ M_dP ∧ 0 ≤ M_incl ∧ 0 ≤ P₁_dual ∧
      ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
        («D» : NormalMeanChart S k F e μ)
        (O : Set (E n)) (opO : IsOpen O) (x₀ : E n) (hx₀ : x₀ ∈ O) (hOsub : O ⊆ «D».domain)
        (hMetEq : ∀ x ∈ O, «D».metric x = met)
        (w_big : Pos) (hw1 : (w_big : ℝ) ≤ 1)
        (hRowJet : WeightedJetBound N w_big O «D».row R_row)
        (hRowDerivJet : WeightedJetBound N w_big O (fderiv ℝ «D».row) R_row)
        (hInvBd : ∀ x ∈ O, ‖metricRowRightInverse met («D».row x)‖ ≤ K_reader)
        (hRowClose : ∀ z ∈ O,
          ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ ≤ 1 / 2),
        let P := fun x : E n => metricKernelProjection met («D».row x)
        let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hOsub
          (fun z hz => (hRowClose z hz).trans_lt (by norm_num))
        ForcingJet N w_big O O P M_P ∧
        ForcingJet N w_big O O (fderiv ℝ P) M_dP ∧
        ForcingJet N w_big O O graph.inclusion M_incl ∧
        ∀ {κ : Type*} [Fintype κ] [DecidableEq κ]
          (z₀ : E n) (hz₀ : z₀ ∈ O) (basisZ : Module.Basis κ ℝ («D».row z₀).ker)
          (_hCoordBd : ∀ a : κ, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ B_coord)
          (hPclose : ∀ y ∈ O, ‖P y - P z₀‖ * (2 * M_P + 1) ≤ 1 / 2),
          ∃ dual : κ → E n → StrongDual ℝ S,
            (∀ a, ContDiffOn ℝ ∞ (dual a) O) ∧
            (∀ y ∈ O, ∀ t : S,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
                ∑ a, dual a y t • materialKernelRows «D» z₀ basisZ y a) ∧
            ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ O, ∀ a : κ, ∀ t : S,
              ForcingJet N obs O {x} (fun y => dual a y t) (‖t‖ * P₁_dual) := by
  classical
  -- Stage-A `fderiv` jet fees for both `metricKernelProjection met` and Euclidean `metricKernelProjection toDual`
  obtain ⟨feeP, hFeeP0, hSlopeP⟩ :=
    exists_metricKernelProjection_slope_jet_price (n := n) (S := S) (W := E k) met hMetPos K_reader R_row N
  let eucl : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have hEuclPos : ∀ v : S, v ≠ 0 → 0 < eucl v v := fun _ hv => real_inner_self_pos.mpr hv
  obtain ⟨feeQ, hFeeQ0, hSlopeQ⟩ :=
    exists_metricKernelProjection_slope_jet_price (n := n) (S := S) (W := E k) eucl hEuclPos K_reader R_row N
  obtain ⟨C_Q0, hCQ0, hQval⟩ := exists_metricKernelProjection_value_price (W := E k) eucl hEuclPos
  let M_P0 : ℝ := 1 + K_reader * R_row
  let M_P : ℝ := max (max 0 M_P0) feeP
  let M_Q : ℝ := max (max 0 C_Q0) feeQ
  have hMP0 : 0 ≤ M_P := le_max_of_le_left (le_max_left 0 M_P0)
  have hMQ0 : 0 ≤ M_Q := le_max_of_le_left (le_max_left 0 C_Q0)
  let M_dP : ℝ := feeP
  -- Resolvent price for `T z = «D».row z ∘ R₀` (`M_R = 2`, `M_T = 2 * K_reader * R_row`)
  let M_Tinv : ℝ := resolventJetCoeff (2 * K_reader * R_row) N * 2
  have hMTinv0 : 0 ≤ M_Tinv :=
    mul_nonneg (zero_le_one.trans (resolventJetCoeff_ge_one _ _)) (by norm_num)
  let M_incl : ℝ := 1 + K_reader * ((2 : ℝ) ^ N * M_Tinv * R_row)
  have hMincl0 : 0 ≤ M_incl := by dsimp only [M_incl]; positivity
  -- Resolvent price for `A y = P y ∘ P z₀ + (I - P y) ∘ (I - P z₀)` (`M_R = 2`, `M_T = 2 * (2 * M_P * (M_P + 1))`)
  let M_A_step : ℝ := 2 * M_P * (M_P + 1)
  let M_Ainv : ℝ := resolventJetCoeff (2 * M_A_step) N * 2
  have hMAinv0 : 0 ≤ M_Ainv :=
    mul_nonneg (zero_le_one.trans (resolventJetCoeff_ge_one _ _)) (by norm_num)
  let P₁_dual : ℝ := (B_coord * M_P) * ((2 : ℝ) ^ N * M_Ainv * M_Q)
  have hP10 : 0 ≤ P₁_dual := by dsimp only [P₁_dual]; positivity
  refine ⟨M_P, M_dP, M_incl, P₁_dual, hMP0, hFeeP0, hMincl0, hP10, ?_⟩
  intro F e μ «D» O opO x₀ hx₀ hOsub hMetEq w_big hw1 hRowJet hRowDerivJet hInvBd hRowClose P graph
  have hRowSm : ContDiffOn ℝ ∞ «D».row O := «D».rowSmooth.mono hOsub
  have hRowDerivFJ : ForcingJet N w_big O O (fderiv ℝ «D».row) R_row := by
    have hFdSm : ContDiffOn ℝ ∞ (fderiv ℝ «D».row) O := hRowSm.fderiv_of_isOpen opO (m := ∞) (by simp)
    exact ⟨hFdSm, hFdSm.of_le (by simp), hRowDerivJet⟩
  have hRowFJ : ForcingJet N w_big O O «D».row R_row := ⟨hRowSm, hRowSm.of_le (by simp), hRowJet⟩
  have hRightInv (x : E n) (hx : x ∈ O) :
      ∃ R : E k →L[ℝ] S, («D».row x).comp R = ContinuousLinearMap.id ℝ (E k) ∧ ‖R‖ ≤ K_reader := by
    refine ⟨metricRowRightInverse met («D».row x), ContinuousLinearMap.ext fun w => ?_, hInvBd x hx⟩
    exact metricRowRightInverse_rightInverse met hMetPos («D».row x) («D».onto x (hOsub hx)) w
  have hPslope := hSlopeP w_big hw1 O O «D».row opO Subset.rfl (fun x hx => «D».onto x (hOsub hx))
    hRowSm hRowDerivFJ hRightInv
  have hQslope := hSlopeQ w_big hw1 O O «D».row opO Subset.rfl (fun x hx => «D».onto x (hOsub hx))
    hRowSm hRowDerivFJ hRightInv
  have hPsm : ContDiffOn ℝ ∞ P O :=
    contDiffOn_metricKernelProjection (fun _ => met) «D».row contDiffOn_const hRowSm
      (fun _ _ => hMetPos) (fun x hx => «D».onto x (hOsub hx))
  have hQsm : ContDiffOn ℝ ∞ (fun x => metricKernelProjection eucl («D».row x)) O :=
    contDiffOn_metricKernelProjection (fun _ => eucl) «D».row contDiffOn_const hRowSm
      (fun _ _ => hEuclPos) (fun x hx => «D».onto x (hOsub hx))
  have hP0bd (x : E n) (hx : x ∈ O) : ‖P x‖ ≤ M_P0 := by
    change ‖ContinuousLinearMap.id ℝ S - (metricRowRightInverse met («D».row x)).comp («D».row x)‖ ≤ M_P0
    have hR0 := hRowJet.2 0 (Nat.zero_le N) x hx
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hR0
    have hId : ‖ContinuousLinearMap.id ℝ S‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ S‖ + ‖(metricRowRightInverse met («D».row x)).comp («D».row x)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖metricRowRightInverse met («D».row x)‖ * ‖«D».row x‖ :=
            add_le_add hId (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + K_reader * R_row := add_le_add le_rfl (mul_le_mul (hInvBd x hx) hR0 (norm_nonneg _) hK)
  have hQ0bd (x : E n) (hx : x ∈ O) : ‖metricKernelProjection eucl («D».row x)‖ ≤ C_Q0 :=
    hQval («D».row x) («D».onto x (hOsub hx))
  have hPFJ : ForcingJet N w_big O O P M_P := forcingJet_of_fderiv_and_zero hw1 hPsm hP0bd hPslope.1
  have hQFJ : ForcingJet N w_big O O (fun x => metricKernelProjection eucl («D».row x)) M_Q :=
    forcingJet_of_fderiv_and_zero hw1 hQsm hQ0bd hQslope.1
  -- Graph inclusion `ForcingJet N w_big O O graph.inclusion M_incl` via `iteratedFDeriv_resolvent_bound` on `T z = «D».row z ∘ R₀`
  have hGraphFJ : ForcingJet N w_big O O graph.inclusion M_incl := by
    let R₀ : E k →L[ℝ] S := metricRowRightInverse («D».metric x₀) («D».row x₀)
    have hR0le : ‖R₀‖ ≤ K_reader := by
      dsimp only [R₀]; rw [hMetEq x₀ hx₀]; exact hInvBd x₀ hx₀
    let T : E n → (E k →L[ℝ] E k) := fun z => («D».row z).comp R₀
    have hRight0 : ∀ w : E k, «D».row x₀ (R₀ w) = w :=
      metricRowRightInverse_rightInverse («D».metric x₀) («D».positive x₀ (hOsub hx₀))
        («D».row x₀) («D».onto x₀ (hOsub hx₀))
    have hT0 : T x₀ = ContinuousLinearMap.id ℝ (E k) := ContinuousLinearMap.ext hRight0
    have hTclose (z : E n) (hz : z ∈ O) : ‖T z - ContinuousLinearMap.id ℝ (E k)‖ ≤ 1 / 2 := by
      have hDiff : T z - ContinuousLinearMap.id ℝ (E k) = («D».row z - «D».row x₀).comp R₀ := by
        rw [← hT0]; ext w; simp [T]
      rw [hDiff]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hRowClose z hz)
    have hTinvBd (z : E n) (hz : z ∈ O) := norm_inverse_le_two_of_sub_id_le_half (T z) (hTclose z hz)
    have hTsm : ContDiffOn ℝ ∞ T O := hRowSm.clm_comp contDiffOn_const
    let preR0 : (S →L[ℝ] E k) →L[ℝ] (E k →L[ℝ] E k) :=
      (ContinuousLinearMap.compL ℝ (E k) S (E k)).flip R₀
    have hPreNorm : ‖preR0‖ ≤ K_reader :=
      (ContinuousLinearMap.opNorm_le_bound _ hK fun L => by
        exact (ContinuousLinearMap.opNorm_comp_le L R₀).trans
          ((mul_le_mul_of_nonneg_left hR0le (norm_nonneg L)).trans_eq (mul_comm _ _)))
    have hTd (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) (z : E n) (hz : z ∈ O) :
        (w_big : ℝ) ^ j * ‖iteratedFDeriv ℝ j T z‖ ≤ (2 * K_reader * R_row) / 2 := by
      have hL := ForcingJet.linear opO Subset.rfl preR0 hRowFJ
      have h1 := hL.budget.2.2 j hjN z hz
      have hRhs : (2 * K_reader * R_row) / 2 = K_reader * R_row := by ring
      rw [hRhs]
      exact h1.trans (mul_le_mul_of_nonneg_right hPreNorm hR)
    obtain ⟨hTinvSm, hTinvJet⟩ := iteratedFDeriv_resolvent_bound opO Subset.rfl T (fun z => (T z).inverse)
      hTsm (fun z hz => (hTinvBd z hz).1.self_comp_inverse) (fun z hz => (hTinvBd z hz).1.inverse_comp_self)
      w_big N (by norm_num) (by positivity) (fun z hz => (hTinvBd z hz).2) hTd
    have hTinvFJ : ForcingJet N w_big O O (fun z => (T z).inverse) M_Tinv :=
      ⟨hTinvSm, hTinvSm.of_le (by simp), hTinvJet⟩
    have hCompFJ := ForcingJet.bilinear opO Subset.rfl (ContinuousLinearMap.compL ℝ S (E k) (E k))
      (ContinuousLinearMap.norm_compL_le ℝ S (E k) (E k)) hTinvFJ hRowFJ
    let postR0 : (S →L[ℝ] E k) →L[ℝ] (S →L[ℝ] S) := ContinuousLinearMap.compL ℝ S (E k) S R₀
    have hPostNorm : ‖postR0‖ ≤ K_reader :=
      ContinuousLinearMap.opNorm_le_bound _ hK fun L =>
        (ContinuousLinearMap.opNorm_comp_le R₀ L).trans (mul_le_mul_of_nonneg_right hR0le (norm_nonneg L))
    have hSub1 := (ForcingJet.linear opO Subset.rfl postR0 hCompFJ).increase
      (mul_le_mul_of_nonneg_right hPostNorm (by positivity))
    have hIdFJ : ForcingJet N w_big O O (fun _ : E n => ContinuousLinearMap.id ℝ S) 1 := by
      refine ⟨contDiffOn_const, contDiffOn_const, zero_le_one, fun j _ _ _ => ?_⟩
      cases j with
      | zero => simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := S)
      | succ r => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, norm_zero, mul_zero]; exact zero_le_one
    have hPzFJ := ForcingJet.sub opO Subset.rfl hIdFJ hSub1
    have hSubNorm : ‖(«D».row x₀).ker.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    let preSubCLM : (S →L[ℝ] S) →L[ℝ] ((«D».row x₀).ker →L[ℝ] S) :=
      (ContinuousLinearMap.compL ℝ («D».row x₀).ker S S).flip («D».row x₀).ker.subtypeL
    refine ⟨hPzFJ.smooth.clm_comp contDiffOn_const, (hPzFJ.smooth.clm_comp contDiffOn_const).of_le (by simp),
      hPzFJ.budget.2.1, fun j hj x hx => ?_⟩
    have hAt : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.id ℝ S - postR0 ((T z).inverse.comp («D».row z))) x :=
      hPzFJ.smooth.contDiffAt (opO.mem_nhds hx)
    have hEq := preSubCLM.iteratedFDeriv_comp_left hAt (i := j) (by simp)
    change (w_big : ℝ) ^ j * ‖iteratedFDeriv ℝ j (preSubCLM ∘ fun z =>
      ContinuousLinearMap.id ℝ S - postR0 ((T z).inverse.comp («D».row z))) x‖ ≤ _
    rw [hEq]
    have hNormLe : ‖preSubCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (fun z => ContinuousLinearMap.id ℝ S - postR0 ((T z).inverse.comp («D».row z))) x)‖ ≤
        ‖iteratedFDeriv ℝ j (fun z => ContinuousLinearMap.id ℝ S - postR0 ((T z).inverse.comp («D».row z))) x‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      change ‖(iteratedFDeriv ℝ j (fun z => ContinuousLinearMap.id ℝ S -
        postR0 ((T z).inverse.comp («D».row z))) x v).comp («D».row x₀).ker.subtypeL‖ ≤ _
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (((mul_le_mul_of_nonneg_left hSubNorm (norm_nonneg _)).trans_eq (mul_one _)).trans
          (ContinuousMultilinearMap.le_opNorm _ v))
    exact (mul_le_mul_of_nonneg_left hNormLe (pow_nonneg w_big.property.le j)).trans
      (hPzFJ.budget.2.2 j hj x hx)
  refine ⟨hPFJ, hPslope.1, hGraphFJ, ?_⟩
  -- Global dual frame `dual` with pure Stage-A `P₁_dual` at EVERY `obs ≤ w_big`
  intro κ _ _ z₀ hz₀ basisZ hCoordBd hPclose
  let one : S →L[ℝ] S := ContinuousLinearMap.id ℝ S
  let A : E n → (S →L[ℝ] S) := fun y => (P y).comp (P z₀) + (one - P y).comp (one - P z₀)
  have hP0norm : ‖P z₀‖ ≤ M_P := by
    have h := hPFJ.budget.2.2 0 (Nat.zero_le N) z₀ hz₀
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h
  have hAclose (y : E n) (hy : y ∈ O) : ‖A y - one‖ ≤ 1 / 2 := by
    have hIdem : (P z₀).comp (P z₀) = P z₀ := by
      ext v
      have hMem : P z₀ v ∈ («D».row z₀).ker := by
        change «D».row z₀ (v - metricRowRightInverse met («D».row z₀) («D».row z₀ v)) = 0
        rw [map_sub, metricRowRightInverse_rightInverse met hMetPos («D».row z₀) («D».onto z₀ (hOsub hz₀)), sub_self]
      change P z₀ v - metricRowRightInverse met («D».row z₀) («D».row z₀ (P z₀ v)) = P z₀ v
      rw [show «D».row z₀ (P z₀ v) = 0 from hMem, map_zero, sub_zero]
    have hEq : A y - one = (P y - P z₀).comp ((2 : ℝ) • P z₀ - one) := by
      ext v
      have hI : P z₀ (P z₀ v) = P z₀ v := congrArg (fun L : S →L[ℝ] S => L v) hIdem
      simp only [A, one, _root_.sub_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
        map_sub, map_smul, hI]
      module
    rw [hEq]
    have h2P : ‖(2 : ℝ) • P z₀ - one‖ ≤ 2 * M_P + 1 := by
      calc
        ‖(2 : ℝ) • P z₀ - one‖ ≤ ‖(2 : ℝ) • P z₀‖ + ‖one‖ := norm_sub_le _ _
        _ ≤ 2 * M_P + 1 := add_le_add (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith) ContinuousLinearMap.norm_id_le
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left h2P (norm_nonneg _)).trans (hPclose y hy))
  have hAinvBd (y : E n) (hy : y ∈ O) := norm_inverse_le_two_of_sub_id_le_half (A y) (hAclose y hy)
  have hAsm : ContDiffOn ℝ ∞ A O :=
    (hPsm.clm_comp contDiffOn_const).add ((contDiffOn_const.sub hPsm).clm_comp contDiffOn_const)
  have hAd (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) (y : E n) (hy : y ∈ O) :
      (w_big : ℝ) ^ j * ‖iteratedFDeriv ℝ j A y‖ ≤ (2 * M_A_step) / 2 := by
    let post2 : (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S) :=
      (ContinuousLinearMap.compL ℝ S S S).flip ((2 : ℝ) • P z₀ - one)
    have hPost2Norm : ‖post2‖ ≤ 2 * M_P + 1 :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hMP0]) fun L =>
        (ContinuousLinearMap.opNorm_comp_le L _).trans
          ((mul_le_mul_of_nonneg_left (by
            calc
              ‖(2 : ℝ) • P z₀ - one‖ ≤ ‖(2 : ℝ) • P z₀‖ + ‖one‖ := norm_sub_le _ _
              _ ≤ 2 * M_P + 1 := add_le_add (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith) ContinuousLinearMap.norm_id_le)
            (norm_nonneg L)).trans_eq (mul_comm _ _))
    have hAeq : A = (fun x => post2 (P x)) + fun _ => one - P z₀ := by
      funext x; ext v
      simp only [A, post2, one, Pi.add_apply, _root_.add_apply, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, _root_.smul_apply, map_sub, map_smul]
      module
    have hL := ForcingJet.linear opO Subset.rfl post2 hPFJ
    have hAt : ContDiffAt ℝ j (fun x => post2 (P x)) y :=
      (hL.smooth.contDiffAt (opO.mem_nhds hy)).of_le (by simp)
    rw [hAeq, iteratedFDeriv_add_apply hAt contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj1), Pi.zero_apply, add_zero]
    have h1 := hL.budget.2.2 j hjN y hy
    have hRhs : (2 * M_A_step) / 2 = 2 * M_P * (M_P + 1) := by dsimp only [M_A_step]; ring
    rw [hRhs]
    calc
      (w_big : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun x => post2 (P x)) y‖
          ≤ ‖post2‖ * M_P := h1
      _ ≤ (2 * M_P + 1) * M_P := mul_le_mul_of_nonneg_right hPost2Norm hMP0
      _ ≤ 2 * M_P * (M_P + 1) := by nlinarith only [hMP0]
  obtain ⟨hAinvSm, hAinvJet⟩ := iteratedFDeriv_resolvent_bound opO Subset.rfl A (fun y => (A y).inverse)
    hAsm (fun y hy => (hAinvBd y hy).1.self_comp_inverse) (fun y hy => (hAinvBd y hy).1.inverse_comp_self)
    w_big N (by norm_num) (by dsimp only [M_A_step]; positivity) (fun y hy => (hAinvBd y hy).2) hAd
  have hAinvFJ : ForcingJet N w_big O O (fun y => (A y).inverse) M_Ainv :=
    ⟨hAinvSm, hAinvSm.of_le (by simp), hAinvJet⟩
  have hAQFJ := ForcingJet.bilinear opO Subset.rfl (ContinuousLinearMap.compL ℝ S S S)
    (ContinuousLinearMap.norm_compL_le ℝ S S S) hAinvFJ hQFJ
  have hPmem (y : E n) (hy : y ∈ O) (q : S) : P y q ∈ («D».row y).ker := by
    have hEq : P y q = «D».kernelPart y q := by simp only [P, NormalMeanChart.kernelPart, hMetEq y hy]; rfl
    rw [hEq]; exact «D».kernelPart_mem (hOsub hy) q
  let atKer : S →L[ℝ] («D».row z₀).ker := (P z₀).codRestrict («D».row z₀).ker (hPmem z₀ hz₀)
  let dual (a : κ) (y : E n) : StrongDual ℝ S :=
    ((basisZ.coord a).toContinuousLinearMap.comp atKer).comp ((A y).inverse.comp (metricKernelProjection eucl («D».row y)))
  have hDualSm (a : κ) : ContDiffOn ℝ ∞ (dual a) O :=
    contDiffOn_const.clm_comp (hAinvSm.clm_comp hQsm)
  have hDualExp (y : E n) (hy : y ∈ O) (t : S) :
      t - metricRowRightInverse eucl («D».row y) («D».row y t) =
        ∑ a, dual a y t • materialKernelRows «D» z₀ basisZ y a := by
    let Qy := metricKernelProjection eucl («D».row y)
    let h := (A y).inverse (Qy t)
    have hPfix (q : S) (hq : q ∈ («D».row y).ker) : P y q = q := by
      change q - metricRowRightInverse met («D».row y) («D».row y q) = q
      rw [show «D».row y q = 0 from hq, map_zero, sub_zero]
    have hIdem (q : S) : P y (P y q) = P y q := hPfix _ (hPmem y hy q)
    have hQmem : Qy t ∈ («D».row y).ker := by
      change «D».row y (t - metricRowRightInverse eucl («D».row y) («D».row y t)) = 0
      rw [map_sub, metricRowRightInverse_rightInverse eucl hEuclPos («D».row y) («D».onto y (hOsub hy)), sub_self]
    have hSplit : P y (A y h) = P y (P z₀ h) := by
      change P y (P y (P z₀ h) + ((h - P z₀ h) - P y (h - P z₀ h))) = P y (P z₀ h)
      rw [map_add, map_sub, hIdem (P z₀ h), hIdem (h - P z₀ h), sub_self, add_zero]
    have hRepr := congrArg ((P y).comp («D».row z₀).ker.subtypeL) (basisZ.sum_repr (atKer h))
    have hRowEq (a : κ) : P y (basisZ a : S) = materialKernelRows «D» z₀ basisZ y a := by
      change metricKernelProjection met («D».row y) (basisZ a : S) = «D».kernelPart y (basisZ a : S)
      simp only [NormalMeanChart.kernelPart, hMetEq y hy]; rfl
    have hExp : P y (P z₀ h) = ∑ a, dual a y t • materialKernelRows «D» z₀ basisZ y a := by
      simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hRowEq] at hRepr
      exact hRepr.symm
    change Qy t = _
    calc
      Qy t = P y (Qy t) := (hPfix _ hQmem).symm
      _ = P y (A y h) := congrArg (P y) ((hAinvBd y hy).1.self_apply_inverse (Qy t)).symm
      _ = _ := hSplit.trans hExp
  refine ⟨dual, hDualSm, hDualExp, fun obs hObsW x hx a t => ?_⟩
  let postA : (S →L[ℝ] S) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ t).comp
      (ContinuousLinearMap.compL ℝ S S ℝ ((basisZ.coord a).toContinuousLinearMap.comp atKer))
  have hPostAnorm : ‖postA‖ ≤ ‖t‖ * (B_coord * M_P) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
    change ‖(basisZ.coord a).toContinuousLinearMap (atKer (L t))‖ ≤ ‖t‖ * (B_coord * M_P) * ‖L‖
    have h1 : ‖atKer (L t)‖ ≤ M_P * ‖L t‖ :=
      ((P z₀).le_opNorm (L t)).trans (mul_le_mul_of_nonneg_right hP0norm (norm_nonneg _))
    calc
      ‖(basisZ.coord a).toContinuousLinearMap (atKer (L t))‖
          ≤ B_coord * ‖atKer (L t)‖ :=
            ((basisZ.coord a).toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hCoordBd a) (norm_nonneg _))
      _ ≤ B_coord * (M_P * (‖L‖ * ‖t‖)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (L.le_opNorm t) hMP0)) hB
      _ = ‖t‖ * (B_coord * M_P) * ‖L‖ := by ring
  have hAtW := (ForcingJet.linear opO Subset.rfl postA hAQFJ).increase
    (by
      calc
        ‖postA‖ * ((2 : ℝ) ^ N * M_Ainv * M_Q)
            ≤ (‖t‖ * (B_coord * M_P)) * ((2 : ℝ) ^ N * M_Ainv * M_Q) :=
              mul_le_mul_of_nonneg_right hPostAnorm (by positivity)
        _ = ‖t‖ * P₁_dual := by dsimp only [P₁_dual]; ring)
  have hAtObs := hAtW.change_width (v := obs) (U' := O) (Z' := {x}) le_rfl Subset.rfl (singleton_subset_iff.mpr hx)
  change ForcingJet N obs O {x} (fun y => dual a y t) _ at hAtObs
  simpa only [max_eq_left ((div_le_one w_big.property).mpr hObsW), one_pow, one_mul] using hAtObs

end KernelAndDualJets

/-! ## Section 2: Pure Stage-A `Tw_z.Segment` Bound (`exists_room_stressArrays_segment_bound`) -/

section SegmentPrice

/-- **Pure Stage-A `Tw_z.Segment` Bound**:
Combines `ForcingJet` on `«D».kernelPart`, `fderiv ℝ «D».kernelPart`, and `PhysicalSourceRowGeometry`
into `Tw_z.Segment m S_ord 1 (W_z z) (primaryNormalized 1 (W_z z) d (W_z x)) d b C₀_seg` with
100% pure Stage-A `C₀_seg ≥ 0`! -/
theorem exists_room_stressArrays_segment_bound {n k : ℕ} {M S κ : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (S_ord m : ℕ)
    (M_H c_pd M_ξ M_P M_dP B_bas cG G₀ H₀ : ℝ)
    (hMH : 0 ≤ M_H) (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hMP : 0 ≤ M_P) (hMdP : 0 ≤ M_dP)
    (hBbas : 0 ≤ B_bas) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) :
    ∃ C₀_seg : ℝ, 0 ≤ C₀_seg ∧
      ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
        (hμ : 0 < μ) (hμ1 : μ ≤ 1)
        («D» : NormalMeanChart S k F e μ) (hDj : «D».stress = j)
        (met : S ≃L[ℝ] StrongDual ℝ S)
        (O : Set (E n)) (opO : IsOpen O) (hOsub : O ⊆ «D».domain) (hMetEq : ∀ y ∈ O, «D».metric y = met)
        (b d : Pos) (hb1 : (b : ℝ) ≤ 1)
        (R₀ R_B F₀ E₁ : ℝ),
        let «G» := F ∘ (e.symm : E n → M)
        PhysicalSourceRowGeometry j μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
          O O b b (S_ord + m) cG G₀ R₀ R_B F₀ E₁ →
        ForcingJet (S_ord + m) b O O (ShapeResponse.rawHessian «G») H₀ →
        ForcingJet (S_ord + m) b O O (fun y : E n => metricKernelProjection met («D».row y)) M_P →
        ForcingJet (S_ord + m) b O O (fderiv ℝ (fun y : E n => metricKernelProjection met («D».row y))) M_dP →
        ∀ (z : E n) (hz : z ∈ O) (basisZ : Module.Basis κ ℝ («D».row z).ker)
          (hBasBd : ∀ a : κ, ‖(basisZ a : S)‖ ≤ B_bas)
          (H : Matrix (Fin n) (Fin n) ℂ) (hSymm : H.transpose = H)
          (hPos : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ (E n))
          (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2), ξ) ∈ compactHessXi n M_H c_pd M_ξ),
          let W := physicalCoframe H hSymm hPos
          let rowsZ := materialKernelRows «D» z basisZ
          let Tw := (physicalStressArrays «D».stress «G» rowsZ ξ).inCoframe W (nativeRoot H)
          ∀ x ∈ O, (∀ t ∈ Icc (0 : ℝ) 1, z + t • (x - z) ∈ O) →
            Tw.Segment m S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b C₀_seg := by
  classical
  obtain ⟨_, C_chr, _, hCchr0, hGeoTan⟩ :=
    PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw (k := k) j (S_ord + m) cG G₀ H₀ hcG hG₀ hH₀
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j.toLinearMap‖
  let wInv : ℝ := max 1 (Real.sqrt c_pd)⁻¹
  have hwInv1 : 1 ≤ wInv := le_max_left _ _
  let C_car : ℝ := C_mix * M_ξ * B_bas * M_dP * wInv ^ (S_ord + 1 + m)
  let C_dir : ℝ := (n : ℝ) * Real.sqrt M_H * (C_mix * B_bas * M_P) * wInv ^ (S_ord + m)
  let C_con : ℝ := (2 : ℝ) ^ (S_ord + m) * C_chr * (B_bas * M_P) * wInv ^ (S_ord + m)
  let C₀_seg : ℝ := max C_car (max C_dir C_con)
  refine ⟨C₀_seg, le_max_of_le_left (by dsimp only [C_car, C_mix]; positivity), ?_⟩
  intro F e μ hμ hμ1 «D» hDj met O opO hOsub hMetEq b d hb1 R₀ R_B F₀ E₁ «G» hGeo hHess hPFJ hDFJ
    z hz basisZ hBasBd H hSymm hPos ξ hHX W rowsZ Tw x hxO hSeg
  let P_ker : E n → (S →L[ℝ] S) := fun y => metricKernelProjection met («D».row y)
  have hKerEq (y : E n) (hy : y ∈ O) (v : S) : «D».kernelPart y v = P_ker y v := by
    simp only [P_ker, NormalMeanChart.kernelPart, hMetEq y hy]; rfl
  have hChrJet := (hGeoTan b μ hμ hμ1 «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
    O O opO Subset.rfl R₀ R_B F₀ E₁ hGeo hHess).2
  -- Closed-form bounds on `‖W‖ ≤ √M_H` and `‖W.symm‖ ≤ (√c_pd)⁻¹`
  have hWnorm : ‖W.toContinuousLinearMap‖ ≤ Real.sqrt M_H := by
    have hHnorm : ‖WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2)‖ ≤ M_H := hHX.1
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M_H) fun y => ?_
    have hSq : ‖W y‖ ^ 2 ≤ (Real.sqrt M_H * ‖y‖) ^ 2 := by
      rw [physicalCoframe_damping H hSymm hPos y, mul_pow, Real.sq_sqrt hMH]
      have h1 : 2 * primaryDamping H y ≤ ‖primaryHessian H y y‖ := by
        unfold primaryDamping; rw [mul_div_cancel₀ _ two_ne_zero]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      -- Cauchy-Schwarz bound on `‖primaryHessian H y y‖ ≤ M_H * ‖y‖ ^ 2`
      let vY : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (fun rc => ‖y rc.1‖ * ‖y rc.2‖)
      let vH : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (fun rc => ‖H rc.1 rc.2‖)
      have hvY : ‖vY‖ = ‖y‖ ^ 2 := by
        have hS : ‖vY‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, sq (‖y‖ ^ 2), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          simp only [vY, Real.norm_eq_abs, abs_mul, abs_abs]; ring
        nlinarith [norm_nonneg vY, sq_nonneg ‖y‖]
      have hvH : ‖vH‖ ≤ M_H := by
        have hS : ‖vH‖ ^ 2 = ‖WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun rc _ => by simp [vH]
        have hLe : ‖vH‖ ^ 2 ≤ M_H ^ 2 := by
          rw [hS]
          exact pow_le_pow_left₀ (norm_nonneg _) hHnorm 2
        nlinarith [norm_nonneg vH, hMH]
      have hPH : ‖primaryHessian H y y‖ ≤ M_H * ‖y‖ ^ 2 := by
        rw [primaryHessian_apply]
        have hInn : inner ℝ vH vY = ∑ i : Fin n, ∑ l : Fin n, ‖H i l‖ * ‖y i‖ * ‖y l‖ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [vH, vY, Pi.star_apply, star_trivial]; ring
        calc
          ‖∑ i : Fin n, ∑ l : Fin n, H i l * (y i : ℂ) * (y l : ℂ)‖
              ≤ ∑ i : Fin n, ∑ l : Fin n, ‖H i l * (y i : ℂ) * (y l : ℂ)‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
          _ = inner ℝ vH vY := by
                rw [hInn]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
                simp [Complex.norm_real]
          _ ≤ ‖vH‖ * ‖vY‖ := real_inner_le_norm vH vY
          _ ≤ M_H * ‖y‖ ^ 2 := by rw [hvY]; exact mul_le_mul_of_nonneg_right hvH (sq_nonneg _)
      exact h1.trans hPH
    change ‖W y‖ ≤ Real.sqrt M_H * ‖y‖
    nlinarith [norm_nonneg (W y), mul_nonneg (Real.sqrt_nonneg M_H) (norm_nonneg y)]
  have hWinvNorm : ‖W.symm.toContinuousLinearMap‖ ≤ (Real.sqrt c_pd)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg c_pd)) fun y => ?_
    have hLow : c_pd * ‖W.symm y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      let uC : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n => ((W.symm y) i : ℂ))
      have huN : ‖uC‖ ^ 2 = ‖W.symm y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by simp [uC]
      have hL := hHX.2.2 uC
      rw [huN, hessVecToSymMatrix_of_symm H hSymm] at hL
      have hEq : 2 * primaryDamping H (W.symm y) =
          (star (fun i => uC i) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun i => uC i)).re := by
        unfold primaryDamping; rw [mul_div_cancel₀ _ two_ne_zero, primaryHessian_apply]
        simp only [Matrix.mulVec, dotProduct, phaseImaginaryWeight, uC, Pi.star_apply, Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum, Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      have hD := physicalCoframe_damping H hSymm hPos (W.symm y)
      change ‖W (W.symm y)‖ ^ 2 = 2 * primaryDamping H (W.symm y) at hD
      rw [W.apply_symm_apply, hEq] at hD
      linarith [hL, hD]
    have hSq : ‖W.symm y‖ ^ 2 ≤ ((Real.sqrt c_pd)⁻¹ * ‖y‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hLow
    change ‖W.symm y‖ ≤ (Real.sqrt c_pd)⁻¹ * ‖y‖
    nlinarith [norm_nonneg (W.symm y), mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c_pd)) (norm_nonneg y)]
  have hWinvLe : ‖W.symm.toContinuousLinearMap‖ ≤ wInv := hWinvNorm.trans (le_max_right _ _)
  -- Helper: pull back `‖iteratedFDeriv ℝ r (q ∘ W.symm) (W y)‖ ≤ ‖iteratedFDeriv ℝ r q y‖ * wInv ^ r`
  have hPullW {q : E n → ℂ} {y : E n} {r : ℕ} (hqAt : ContDiffAt ℝ ∞ q y) :
      ‖iteratedFDeriv ℝ r (q ∘ W.symm) (W y)‖ ≤ ‖iteratedFDeriv ℝ r q y‖ * wInv ^ r := by
    have hAt : ContDiffAt ℝ ∞ q (W.symm.toContinuousLinearMap (W y)) := by
      simpa only [ContinuousLinearEquiv.coe_coe, W.symm_apply_apply] using hqAt
    have hC := iteratedFDeriv_comp_clm_right_at W.symm.toContinuousLinearMap (k := r) hAt
    change ‖iteratedFDeriv ℝ r (q ∘ W.symm.toContinuousLinearMap) (W y)‖ ≤ _
    rw [hC, ContinuousLinearEquiv.coe_coe, W.symm_apply_apply]
    have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ r q y) (fun _ : Fin r => W.symm.toContinuousLinearMap)
    have hP : (∏ _l : Fin r, ‖W.symm.toContinuousLinearMap‖) ≤ wInv ^ r := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hWinvLe r
    exact hOp.trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  -- Segment point identity: `W z + (t * d * (√2)⁻¹) • Y = W (z + t • (x - z))`
  let Y := primaryNormalized 1 (W z) d (W x)
  have hPtEq (t : ℝ) : W z + (t * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • Y = W (z + t • (x - z)) := by
    have hIdent : ((d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • Y = W x - W z := by
      have h := primaryObserver_normalized 1 (W z) d zero_lt_one d.property (W x)
      change W z + ((d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • Y = W x at h
      exact eq_sub_of_add_eq' h
    rw [mul_assoc t, mul_smul, hIdent]; simp only [map_add, map_smul, map_sub]
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  -- Helper: `mixedStressCovector` applied to `«D».kernelPart y (basisZ a)`
  have hMixCLM (ξ₀ : StrongDual ℝ (E n)) (i : Fin n) (a : κ) :
      let L_m : (S →L[ℝ] S) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((mixedStressCovector «D».stress ξ₀ (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp
          (ContinuousLinearMap.apply ℝ S (basisZ a : S)))
      ‖L_m‖ ≤ C_mix * ‖ξ₀‖ * B_bas := by
    intro L_m
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C_mix]; positivity) fun K => ?_
    change ‖((mixedStressCovector «D».stress ξ₀ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (K (basisZ a : S)) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    have hM : ‖mixedStressCovector «D».stress ξ₀ (InnerProductSpace.toDual ℝ (E n) (e₀ i))‖ ≤ C_mix * ‖ξ₀‖ := by
      rw [hDj]
      have h1 := room_mixedStressCovector_norm_le j ξ₀ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
      have h2 : ‖InnerProductSpace.toDual ℝ (E n) (e₀ i)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]; simp [e₀]
      simpa only [h2, mul_one] using h1
    calc
      ‖mixedStressCovector «D».stress ξ₀ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (K (basisZ a : S))‖
          ≤ ‖mixedStressCovector «D».stress ξ₀ (InnerProductSpace.toDual ℝ (E n) (e₀ i))‖ * ‖K (basisZ a : S)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_mix * ‖ξ₀‖) * (‖K‖ * B_bas) :=
            mul_le_mul hM ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBasBd a) (norm_nonneg K)))
              (norm_nonneg _) (by dsimp only [C_mix]; positivity)
      _ = C_mix * ‖ξ₀‖ * B_bas * ‖K‖ := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `Complex.I • Tw.carrier` (`k = r + 1`, `beta = r`)
    intro r hr a i t ht h hh
    rw [hPtEq t]
    have hyO : z + t • (x - z) ∈ O := hSeg t ht
    let L_m : (S →L[ℝ] S) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM.comp ((mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp
        (ContinuousLinearMap.apply ℝ S (basisZ a : S))))
    have hLmNorm : ‖L_m‖ ≤ C_mix * M_ξ * B_bas := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C_mix]; positivity) fun K => ?_
      change ‖Complex.I * _‖ ≤ _
      rw [norm_mul, Complex.norm_I, one_mul]
      have h1 := (hMixCLM ξ i a)
      have h2 : ‖ξ‖ ≤ M_ξ := hHX.2.1
      calc
        _ ≤ (C_mix * ‖ξ‖ * B_bas) * ‖K‖ := ContinuousLinearMap.le_opNorm _ K |>.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg K))
        _ ≤ (C_mix * M_ξ * B_bas) * ‖K‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by dsimp only [C_mix]; positivity)) hBbas) (norm_nonneg K)
    have hGerm : (fun y : E n => (Complex.I • Tw.carrier y) a i) =ᶠ[𝓝 (W (z + t • (x - z)))]
        ((L_m ∘ P_ker) ∘ W.symm) := by
      filter_upwards [(opO.preimage W.symm.continuous).mem_nhds (by simpa only [mem_preimage, W.symm_apply_apply] using hyO)] with y hy
      have hK := hKerEq (W.symm y) hy (basisZ a : S)
      simp only [L_m, Tw, PrimaryStressArrays.inCoframe, sourceCoordinates, physicalStressArrays,
        physicalKernelSymbol, rowsZ, materialKernelRows, Function.comp_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply,
        Matrix.smul_apply, smul_eq_mul, e₀, hK]
    rw [(hGerm.iteratedFDeriv ℝ (r + 1 + h)).eq_of_nhds]
    have hAt : ContDiffAt ℝ ∞ (L_m ∘ P_ker) (z + t • (x - z)) :=
      (L_m.contDiff.comp_contDiffOn hPFJ.smooth).contDiffAt (opO.mem_nhds hyO)
    have hP := hPullW (r := r + 1 + h) hAt
    have hComp : ‖iteratedFDeriv ℝ (r + 1 + h) (L_m ∘ P_ker) (z + t • (x - z))‖ ≤
        (C_mix * M_ξ * B_bas) * ‖iteratedFDeriv ℝ (r + 1 + h) P_ker (z + t • (x - z))‖ :=
      (L_m.norm_iteratedFDeriv_comp_left ((hPFJ.smooth.contDiffAt (opO.mem_nhds hyO)).of_le (by simp)) le_rfl).trans
        (mul_le_mul_of_nonneg_right hLmNorm (norm_nonneg _))
    have hFd : (b : ℝ) ^ (r + h) * ‖iteratedFDeriv ℝ (r + 1 + h) P_ker (z + t • (x - z))‖ ≤ M_dP := by
      have h1 := hDFJ.budget.2.2 (r + h) (by omega) (z + t • (x - z)) hyO
      rw [norm_iteratedFDeriv_fderiv, show r + h + 1 = r + 1 + h by omega] at h1
      exact h1
    have hPowW : wInv ^ (r + 1 + h) ≤ wInv ^ (S_ord + 1 + m) := pow_le_pow_right₀ hwInv1 (by omega)
    have hwInv0 : 0 ≤ wInv := zero_le_one.trans hwInv1
    calc
      (b : ℝ) ^ (r + h) * ‖iteratedFDeriv ℝ (r + 1 + h) ((L_m ∘ P_ker) ∘ W.symm) (W (z + t • (x - z)))‖
          ≤ (b : ℝ) ^ (r + h) * (((C_mix * M_ξ * B_bas) *
              ‖iteratedFDeriv ℝ (r + 1 + h) P_ker (z + t • (x - z))‖) * wInv ^ (r + 1 + h)) :=
            mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_right hComp (pow_nonneg hwInv0 _)))
              (pow_nonneg b.property.le _)
      _ = (C_mix * M_ξ * B_bas) *
            ((b : ℝ) ^ (r + h) * ‖iteratedFDeriv ℝ (r + 1 + h) P_ker (z + t • (x - z))‖) *
            wInv ^ (r + 1 + h) := by ring
      _ ≤ (C_mix * M_ξ * B_bas) * M_dP * wInv ^ (S_ord + 1 + m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hFd (by dsimp only [C_mix]; positivity)) hPowW
              (pow_nonneg hwInv0 _) (by dsimp only [C_mix]; positivity)
      _ = C_car := rfl
      _ ≤ C₀_seg := le_max_left _ _
  · -- Part 2: `Tw.direction l` (`k = r`, `beta = r`)
    intro r hr l a i t ht h hh
    rw [hPtEq t]
    have hyO : z + t • (x - z) ∈ O := hSeg t ht
    let L_d : (S →L[ℝ] S) →L[ℝ] ℂ :=
      ∑ q : Fin n, (nativeRoot H l q) • (Complex.ofRealCLM.comp
        ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ q))
          (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (basisZ a : S))))
    have hRootBd (q : Fin n) : ‖nativeRoot H l q‖ ≤ Real.sqrt M_H := by
      have hEv : (W (e₀ q)) l = nativeRoot H l q := by
        have h := congrFun (physicalCoframe_apply H hSymm hPos (e₀ q)) l
        simpa only [Matrix.mulVec, dotProduct, e₀, EuclideanSpace.basisFun_apply, PiLp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h
      rw [← hEv]
      exact (PiLp.norm_apply_le (W (e₀ q)) l).trans ((W.toContinuousLinearMap.le_opNorm (e₀ q)).trans
        (by rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one q, mul_one]; exact hWnorm))
    have hLdNorm : ‖L_d‖ ≤ (n : ℝ) * Real.sqrt M_H * (C_mix * B_bas) := by
      let term : Fin n → ((S →L[ℝ] S) →L[ℝ] ℂ) := fun q =>
        (nativeRoot H l q) • (Complex.ofRealCLM.comp
          ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ q))
            (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (basisZ a : S))))
      change ‖∑ q : Fin n, term q‖ ≤ _
      refine (norm_sum_le Finset.univ term).trans ?_
      calc
        ∑ q : Fin n, ‖term q‖
            ≤ ∑ _q : Fin n, Real.sqrt M_H * (C_mix * B_bas) := by
              refine Finset.sum_le_sum fun q _ => ?_
              dsimp only [term]
              have h1 := hMixCLM (InnerProductSpace.toDual ℝ (E n) (e₀ q)) i a
              have h2 : ‖InnerProductSpace.toDual ℝ (E n) (e₀ q)‖ = 1 := by
                rw [LinearIsometryEquiv.norm_map]; simp [e₀]
              rw [h2, mul_one] at h1
              let baseCLM : (S →L[ℝ] S) →L[ℝ] ℂ := Complex.ofRealCLM.comp
                ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ q))
                  (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (basisZ a : S)))
              have hSmulLe : ‖(nativeRoot H l q) • baseCLM‖ ≤ ‖nativeRoot H l q‖ * ‖baseCLM‖ := by
                refine ContinuousLinearMap.opNorm_le_bound _
                  (mul_nonneg (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg baseCLM)) fun v => ?_
                change ‖(nativeRoot H l q) • (baseCLM v)‖ ≤ _
                rw [norm_smul, mul_assoc]
                exact mul_le_mul_of_nonneg_left (baseCLM.le_opNorm v) (norm_nonneg _)
              exact hSmulLe.trans (mul_le_mul (hRootBd q) h1 (ContinuousLinearMap.opNorm_nonneg baseCLM)
                (Real.sqrt_nonneg M_H))
        _ = (n : ℝ) * Real.sqrt M_H * (C_mix * B_bas) := by simp [nsmul_eq_mul, mul_assoc]
    have hGerm : (fun y : E n => Tw.direction l y a i) =ᶠ[𝓝 (W (z + t • (x - z)))] ((L_d ∘ P_ker) ∘ W.symm) := by
      filter_upwards [(opO.preimage W.symm.continuous).mem_nhds (by simpa only [mem_preimage, W.symm_apply_apply] using hyO)] with y hy
      have hK := hKerEq (W.symm y) hy (basisZ a : S)
      simp only [L_d, Tw, PrimaryStressArrays.inCoframe, directionCoordinates, directionChange,
        physicalStressArrays, physicalKernelSymbol, rowsZ, materialKernelRows, Function.comp_apply,
        _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, Complex.real_smul, e₀, hK]
    rw [(hGerm.iteratedFDeriv ℝ (r + h)).eq_of_nhds]
    have hAt : ContDiffAt ℝ ∞ (L_d ∘ P_ker) (z + t • (x - z)) :=
      (L_d.contDiff.comp_contDiffOn hPFJ.smooth).contDiffAt (opO.mem_nhds hyO)
    have hP := hPullW (r := r + h) hAt
    have hComp : ‖iteratedFDeriv ℝ (r + h) (L_d ∘ P_ker) (z + t • (x - z))‖ ≤
        ((n : ℝ) * Real.sqrt M_H * (C_mix * B_bas)) *
          ‖iteratedFDeriv ℝ (r + h) P_ker (z + t • (x - z))‖ :=
      (L_d.norm_iteratedFDeriv_comp_left ((hPFJ.smooth.contDiffAt (opO.mem_nhds hyO)).of_le (by simp)) le_rfl).trans
        (mul_le_mul_of_nonneg_right hLdNorm (norm_nonneg _))
    have hPbd := hPFJ.budget.2.2 (r + h) (by omega) (z + t • (x - z)) hyO
    have hPowW : wInv ^ (r + h) ≤ wInv ^ (S_ord + m) := pow_le_pow_right₀ hwInv1 (by omega)
    have hwInv0 : 0 ≤ wInv := zero_le_one.trans hwInv1
    calc
      (b : ℝ) ^ (r + h) * ‖iteratedFDeriv ℝ (r + h) ((L_d ∘ P_ker) ∘ W.symm) (W (z + t • (x - z)))‖
          ≤ (b : ℝ) ^ (r + h) * ((((n : ℝ) * Real.sqrt M_H * (C_mix * B_bas)) *
              ‖iteratedFDeriv ℝ (r + h) P_ker (z + t • (x - z))‖) * wInv ^ (r + h)) :=
            mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_right hComp (pow_nonneg hwInv0 _)))
              (pow_nonneg b.property.le _)
      _ = ((n : ℝ) * Real.sqrt M_H * (C_mix * B_bas)) *
            ((b : ℝ) ^ (r + h) * ‖iteratedFDeriv ℝ (r + h) P_ker (z + t • (x - z))‖) *
            wInv ^ (r + h) := by ring
      _ ≤ ((n : ℝ) * Real.sqrt M_H * (C_mix * B_bas)) * M_P * wInv ^ (S_ord + m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPbd (by dsimp only [C_mix]; positivity)) hPowW
              (pow_nonneg hwInv0 _) (by dsimp only [C_mix]; positivity)
      _ = C_dir := by dsimp only [C_dir]; ring
      _ ≤ C₀_seg := (le_max_left _ _).trans (le_max_right _ _)
  · -- Part 3: `Tw.connection` (`k = r - 1`, `beta = max 1 r`)
    intro r hr a i t ht h hh
    rw [hPtEq t]
    have hyO : z + t • (x - z) ∈ O := hSeg t ht
    have hChrI : ForcingJet (S_ord + m) b O O (homogeneousStress «D».stress «G» (fun _ => e₀ i)) C_chr := by
      rw [hDj]; exact (hChrJet (e₀ i)).increase (by rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one])
    let evA : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (basisZ a : S)
    have hEvA : ‖evA‖ ≤ B_bas := ContinuousLinearMap.opNorm_le_bound _ hBbas fun K =>
      (K.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hBasBd a) (norm_nonneg K)).trans_eq (mul_comm _ _))
    have hRowA : ForcingJet (S_ord + m) b O O (fun y => P_ker y (basisZ a : S)) (B_bas * M_P) :=
      (ForcingJet.linear opO Subset.rfl evA hPFJ).increase (mul_le_mul_of_nonneg_right hEvA hMP)
    have hPairR := ForcingJet.bilinear opO Subset.rfl (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
      ContinuousLinearMap.norm_id_le hChrI hRowA
    have hPairC := (ForcingJet.linear opO Subset.rfl Complex.ofRealCLM hPairR).increase
      ((mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [Complex.norm_real])
        hPairR.budget.2.1).trans_eq (one_mul _))
    let qCon : E n → ℂ := fun y => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y (P_ker y (basisZ a : S)) : ℂ)
    have hGerm : (fun y : E n => Tw.connection y a i) =ᶠ[𝓝 (W (z + t • (x - z)))] (qCon ∘ W.symm) := by
      filter_upwards [(opO.preimage W.symm.continuous).mem_nhds (by simpa only [mem_preimage, W.symm_apply_apply] using hyO)] with y hy
      have hK := hKerEq (W.symm y) hy (basisZ a : S)
      change (homogeneousStress «D».stress «G» (fun _ => e₀ i) (W.symm y) («D».kernelPart (W.symm y) (basisZ a : S)) : ℂ) = _
      rw [hK]; rfl
    rw [(hGerm.iteratedFDeriv ℝ (r - 1 + h)).eq_of_nhds]
    have hAt : ContDiffAt ℝ ∞ qCon (z + t • (x - z)) :=
      hPairC.smooth.contDiffAt (opO.mem_nhds hyO)
    have hP := hPullW (r := r - 1 + h) hAt
    have hPowB : (b : ℝ) ^ (max 1 r + h) ≤ (b : ℝ) ^ (r - 1 + h) :=
      pow_le_pow_of_le_one b.property.le hb1 (by omega)
    have hBd : (b : ℝ) ^ (r - 1 + h) * ‖iteratedFDeriv ℝ (r - 1 + h) qCon (z + t • (x - z))‖ ≤
        (2 : ℝ) ^ (S_ord + m) * C_chr * (B_bas * M_P) :=
      hPairC.budget.2.2 (r - 1 + h) (by omega) (z + t • (x - z)) hyO
    have hPowW : wInv ^ (r - 1 + h) ≤ wInv ^ (S_ord + m) := pow_le_pow_right₀ hwInv1 (by omega)
    have hwInv0 : 0 ≤ wInv := zero_le_one.trans hwInv1
    calc
      (b : ℝ) ^ (max 1 r + h) * ‖iteratedFDeriv ℝ (r - 1 + h) (qCon ∘ W.symm) (W (z + t • (x - z)))‖
          ≤ (b : ℝ) ^ (r - 1 + h) * (‖iteratedFDeriv ℝ (r - 1 + h) qCon (z + t • (x - z))‖ * wInv ^ (r - 1 + h)) :=
            mul_le_mul hPowB hP (norm_nonneg _) (pow_nonneg b.property.le _)
      _ = ((b : ℝ) ^ (r - 1 + h) * ‖iteratedFDeriv ℝ (r - 1 + h) qCon (z + t • (x - z))‖) * wInv ^ (r - 1 + h) := by ring
      _ ≤ ((2 : ℝ) ^ (S_ord + m) * C_chr * (B_bas * M_P)) * wInv ^ (S_ord + m) :=
            mul_le_mul hBd hPowW (pow_nonneg hwInv0 _) (by positivity)
      _ = C_con := rfl
      _ ≤ C₀_seg := (le_max_right _ _).trans (le_max_right _ _)

end SegmentPrice

#print axioms room_mixedStressCovector_norm_le
#print axioms exists_room_kernelPart_graph_and_dual_jets
#print axioms exists_room_stressArrays_segment_bound

end CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
