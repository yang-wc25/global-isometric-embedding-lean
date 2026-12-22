import CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-!
# Zero-`Coefficients/` Multi-Chart Band Transport Neumann & Quadrature Solver (`Neon2MainTransportBandSolver`)

Pure zero-`Coefficients/` assembly engine solving ONE complete transport band (Band 0 OR Band 1
identically — zero duplication!) on an arbitrary multi-chart compact manifold room cover:

1. **Section 1 — Pure Stage-A Rescaled Guard Bump (`exists_rescaled_guard_bump`)**:
   Constructs ONE Stage-A constant `B_g ≥ 0` (depending only on `(n, N, r₁, r₂)`) and, for every
   `(center : E n, w : Pos)`, a `C^∞` compactly supported bump `guard : E n → ℝ` with `0 ≤ guard ≤ 1`,
   `guard = 1` on `closedBall center (r₁ * w)`, `tsupport guard ⊆ ball center (r₂ * w)`, and
   `WeightedJetBound N w univ guard B_g`.
2. **Section 2 — Symmetric Global Tensor Submodule, Multi-Room Overlap & Multi-Chart Depth-0 Solver**:
   - `symTensorSubmodule` & `smoothMeanSubmodule`: automatic `AddCommGroup` + `Module ℝ` for global
     symmetric covariant 2-tensors and smooth room-indexed displacement families.
   - `symLinearStrain`: exact linear realization of `∑ i, linearStrain site.slope site.G (m i)`.
   - `room_chartForm_lift_tensorSection_contDiffOn_any`, `chartTensorField_inducedMetric_contDiffOn`,
     `chartTensorField_linearStrain_contDiffOn`, and `multiRoom_window_tensor_overlap_bound` (pure
     Stage-A active-overlap transfer `overlap * C_ov * L` — zero `|R_idx|` blowup!).
   - `manifold_depth0_solve_pack`: builds the exact depth-0 operator `Φ₀`, linear right-inverse
     `Solve_lin` (`T = L_mean (Solve_lin T).2 + Φ₀ (Solve_lin T).1`), positive zero-mean offset
     `(s_base, M_base)` (`L_mean M_base + Φ₀ s_base = 0`), strict positivity floor
     `1 ≤ s_base + (Solve_lin T_demand).1`, AND explicit `NormalMeanChart` + `WeightedJetBound`
     signed-form forcing receipts for `M_base` and `(Solve_lin T).2`!
3. **Section 3 — Continuum Transport Operator & Guarded Multi-Chart Neumann Closure**:
   - `manifold_transport_neumann_closure`: wires `manifold_depth0_solve_pack` + any per-room
     symmetric continuum operator `Φ_cut_chart` into `manifold_guarded_neumann_solve`, outputting
     smooth positive densities `σ_tot ≥ 1 / 2`, guard-factored smooth amplitudes
     `amp i a x = guard i x * √(σ_tot i a x)`, `(K + 1) × |R_idx|` placed normal-mean summands
     with uniform `NormalMeanChart` + `RealizedNormalMean.SourcePrices`, AND the `K`-step global
     continuum Neumann residual `q ^ K * B₀` on EVERY observer chart `site.obs b`!
4. **Section 4 — Stage-0 `MaterialGridMeanData` & Arbitrary-Order `hMean0_hi` Assembly**:
   - `transport_stage0_meanData_of_neumann_and_room_quadrature`: combines the Neumann residual from
     Section 3, the observer-chart quadrature residual `Φ_cut_tot - H_tot` (via
     `singleLetter_formalTrigMean_eq_sum_inducedMetric`), `exists_observer_normal_readings_of_placed`,
     and `placed_normalMeans_jets_and_hi` into `transport_stage0_materialGridMeanData_of_neumann_and_quadrature`
     → returning BOTH `MaterialGridMeanData ... 0` AND arbitrary-order `N_Y` zero-loss `hMean0_hi`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false

open Set Function Filter Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportBandSolver

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainManifoldNeumann
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand

private local instance tbsDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance tbsDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance tbsFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance tbsFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pure Stage-A Rescaled Guard Bump -/

section RescaledGuardBump

/-- **Pure Stage-A Rescaled Smooth Guard Bump (`exists_rescaled_guard_bump`)**:
For any `n N : ℕ` and `0 < r₁ < r₂`, produces ONE Stage-A constant `B_g ≥ 0` and, for every
`(center : E n, w : Pos)`, a globally `C^∞` compactly supported bump `guard : E n → ℝ` with:
- `∀ x, 0 ≤ guard x ∧ guard x ≤ 1`,
- `∀ x ∈ closedBall center (r₁ * w), guard x = 1`,
- `tsupport guard ⊆ ball center (r₂ * w)`,
- `WeightedJetBound N w univ guard B_g`! -/
theorem exists_rescaled_guard_bump (n N : ℕ) {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ B_g : ℝ, 0 ≤ B_g ∧
      ∀ (center : E n) (w : Pos),
        ∃ guard : E n → ℝ,
          ContDiff ℝ ∞ guard ∧
          HasCompactSupport guard ∧
          (∀ x, 0 ≤ guard x ∧ guard x ≤ 1) ∧
          (∀ x ∈ closedBall center (r₁ * (w : ℝ)), guard x = 1) ∧
          tsupport guard ⊆ ball center (r₂ * (w : ℝ)) ∧
          WeightedJetBound N w univ guard B_g := by
  obtain ⟨ψ, V, hψSm, hψComp, hψSupp, hψIcc, _hVop, hVsub, hV1⟩ :=
    exists_buffer_cutoff (isCompact_closedBall (0 : E n) r₁)
      (Metric.isOpen_ball (x := (0 : E n)) (ε := r₂))
      (Metric.closedBall_subset_ball h12)
  have hJet1 : ∀ k ≤ N, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ y : E n, ‖iteratedFDeriv ℝ k ψ y‖ ≤ Ck := by
    intro k _
    have hCont : Continuous (fun y : E n => ‖iteratedFDeriv ℝ k ψ y‖) :=
      (hψSm.continuous_iteratedFDeriv (by simp)).norm
    have hCompK : IsCompact (tsupport ψ) := hψComp
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨y₀, _, hMax⟩ := hCompK.exists_isMaxOn hne hCont.continuousOn
      refine ⟨‖iteratedFDeriv ℝ k ψ y₀‖, norm_nonneg _, fun y => ?_⟩
      by_cases hy : y ∈ tsupport ψ
      · exact hMax hy
      · have hZ : ψ =ᶠ[𝓝 y] (fun _ : E n => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
        rw [(hZ.iteratedFDeriv ℝ k).eq_of_nhds]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
          exact norm_nonneg _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, fun y => ?_⟩
      have hNot : y ∉ tsupport ψ := by rw [hne]; exact Set.notMem_empty y
      have hZ : ψ =ᶠ[𝓝 y] (fun _ : E n => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hNot
      rw [(hZ.iteratedFDeriv ℝ k).eq_of_nhds]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
  choose Ck hCk0 hCkBd using hJet1
  let B_g : ℝ := ∑ k : Fin (N + 1), Ck k.val (Nat.lt_succ_iff.mp k.isLt)
  have hBg0 : 0 ≤ B_g := Finset.sum_nonneg fun k _ => hCk0 k.val (Nat.lt_succ_iff.mp k.isLt)
  refine ⟨B_g, hBg0, fun center w => ?_⟩
  let A_aff : E n → E n := fun x => (w : ℝ)⁻¹ • (x - center)
  let guard : E n → ℝ := ψ ∘ A_aff
  have hAffSm : ContDiff ℝ ∞ A_aff := (contDiff_id.sub contDiff_const).const_smul _
  have hSm : ContDiff ℝ ∞ guard := hψSm.comp hAffSm
  let hHomeo : Homeomorph (E n) (E n) :=
    (Homeomorph.smulOfNeZero (w : ℝ)⁻¹ (inv_ne_zero w.property.ne')).trans
      (Homeomorph.addRight (-((w : ℝ)⁻¹ • center)))
  have hAeq : A_aff = hHomeo := by
    funext x
    change (w : ℝ)⁻¹ • (x - center) = (w : ℝ)⁻¹ • x + -((w : ℝ)⁻¹ • center)
    rw [smul_sub, sub_eq_add_neg]
  have hSuppEq : tsupport guard = A_aff ⁻¹' tsupport ψ := by
    rw [show guard = ψ ∘ hHomeo by rw [← hAeq]]
    rw [hAeq]
    exact tsupport_comp_eq_preimage ψ hHomeo
  have hComp : HasCompactSupport guard := by
    change IsCompact (tsupport guard)
    rw [hSuppEq, hAeq]
    exact hHomeo.isCompact_preimage.mpr hψComp
  have hIcc (x : E n) : 0 ≤ guard x ∧ guard x ≤ 1 := hψIcc (A_aff x)
  have hOne (x : E n) (hx : x ∈ closedBall center (r₁ * (w : ℝ))) : guard x = 1 := by
    have hDist : dist (A_aff x) 0 ≤ r₁ := by
      rw [dist_zero_right]
      dsimp only [A_aff]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr w.property.le), ← dist_eq_norm]
      have h1 : dist x center ≤ r₁ * (w : ℝ) := mem_closedBall.mp hx
      calc
        (w : ℝ)⁻¹ * dist x center ≤ (w : ℝ)⁻¹ * (r₁ * (w : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr w.property.le)
        _ = r₁ := by field_simp [w.property.ne']
    exact hV1 (hVsub (mem_closedBall.mpr hDist))
  have hSuppSub : tsupport guard ⊆ ball center (r₂ * (w : ℝ)) := by
    intro x hx
    rw [hSuppEq] at hx
    have hBall : dist (A_aff x) 0 < r₂ := mem_ball.mp (hψSupp hx)
    rw [dist_zero_right] at hBall
    dsimp only [A_aff] at hBall
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr w.property.le), ← dist_eq_norm] at hBall
    rw [mem_ball]
    have hMul := mul_lt_mul_of_pos_left hBall w.property
    calc
      dist x center = (w : ℝ) * ((w : ℝ)⁻¹ * dist x center) := by field_simp [w.property.ne']
      _ < (w : ℝ) * r₂ := hMul
      _ = r₂ * (w : ℝ) := mul_comm _ _
  have hJet : WeightedJetBound N w univ guard B_g := by
    refine ⟨hBg0, fun k hk x _ => ?_⟩
    let L_sc : E n →L[ℝ] E n := (w : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E n)
    have hEqAff : guard = fun y => ψ ((-(w : ℝ)⁻¹ • center) + L_sc y) := by
      funext y
      change ψ ((w : ℝ)⁻¹ • (y - center)) = ψ (-(w : ℝ)⁻¹ • center + (w : ℝ)⁻¹ • y)
      rw [smul_sub, sub_eq_add_neg, add_comm, neg_smul]
    have hSlice := material_affine_slice_jet ψ hψSm (-(w : ℝ)⁻¹ • center) L_sc x k
    rw [← hEqAff] at hSlice
    rw [hSlice]
    have hLnorm : ‖L_sc‖ ≤ (w : ℝ)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr w.property.le) fun v => ?_
      change ‖(w : ℝ)⁻¹ • v‖ ≤ (w : ℝ)⁻¹ * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr w.property.le)]
    have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k ψ (-(w : ℝ)⁻¹ • center + L_sc x)) (fun _ : Fin k => L_sc)
    have hProd : (∏ _i : Fin k, ‖L_sc‖) ≤ ((w : ℝ)⁻¹) ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg L_sc) hLnorm k
    have hCkLe : Ck k hk ≤ B_g :=
      Finset.single_le_sum (f := fun j : Fin (N + 1) => Ck j.val (Nat.lt_succ_iff.mp j.isLt))
        (fun j _ => hCk0 j.val (Nat.lt_succ_iff.mp j.isLt)) (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)
    calc
      (w : ℝ) ^ k * ‖(iteratedFDeriv ℝ k ψ (-(w : ℝ)⁻¹ • center + L_sc x)).compContinuousLinearMap
          (fun _ : Fin k => L_sc)‖
          ≤ (w : ℝ) ^ k * (‖iteratedFDeriv ℝ k ψ (-(w : ℝ)⁻¹ • center + L_sc x)‖ * ∏ _i : Fin k, ‖L_sc‖) :=
            mul_le_mul_of_nonneg_left hOp (pow_nonneg w.property.le k)
      _ ≤ (w : ℝ) ^ k * (Ck k hk * ((w : ℝ)⁻¹) ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hCkBd k hk _) hProd (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hCk0 k hk))
              (pow_nonneg w.property.le k)
      _ = Ck k hk := by
            rw [inv_pow]; field_simp [w.property.ne']
      _ ≤ B_g := hCkLe
  exact ⟨guard, hSm, hComp, hIcc, hOne, hSuppSub, hJet⟩

end RescaledGuardBump

/-! ## Section 2: Symmetric Tensor Submodule, Multi-Room Overlap & Multi-Chart Depth-0 Solver -/

section SymTensorSubAndDepth0

variable {n : ℕ} {M «ι» R_idx : Type*} {S₀ : Type}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [Fintype R_idx]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Global symmetric covariant 2-tensor submodule of `TensorSection (I := IM) (M := M)`, giving
automatic `AddCommGroup` and `Module ℝ` instances for `manifold_guarded_neumann_solve`. -/
def symTensorSubmodule (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] :
    Submodule ℝ (TensorSection (I := 𝓘(ℝ, E n)) (M := M)) where
  carrier := { T | ∀ x u v, T x u v = T x v u }
  add_mem' := fun h₁ h₂ x u v => congrArg₂ (· + ·) (h₁ x u v) (h₂ x u v)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ h x u v => congrArg (c * ·) (h x u v)

instance symTensorSubmodule_addCommGroup {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] :
    AddCommGroup ↥(symTensorSubmodule n M) where
  toAddCommMonoid := inferInstance
  neg a := ⟨-a.1, fun x u v => by
    change -(a.1 x u v) = -(a.1 x v u)
    rw [a.2 x u v]⟩
  sub a b := ⟨a.1 - b.1, fun x u v => by
    change a.1 x u v - b.1 x u v = a.1 x v u - b.1 x v u
    rw [a.2 x u v, b.2 x u v]⟩
  sub_eq_add_neg a b := by apply Subtype.ext; exact sub_eq_add_neg a.1 b.1
  zsmul z a := ⟨z • a.1, fun x u v => by
    have h : ∀ w₁ w₂, (z • a.1) x w₁ w₂ = (z : ℝ) * a.1 x w₁ w₂ := fun w₁ w₂ => by
      rw [← Int.cast_smul_eq_zsmul ℝ z a.1]; rfl
    rw [h u v, h v u, a.2 x u v]⟩
  zsmul_zero' a := Subtype.ext (SubNegMonoid.zsmul_zero' a.1)
  zsmul_succ' k a := Subtype.ext (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a := Subtype.ext (SubNegMonoid.zsmul_neg' k a.1)
  neg_add_cancel a := by apply Subtype.ext; exact neg_add_cancel a.1

/-- Submodule of globally smooth `R_idx`-indexed normal displacement families. -/
def smoothMeanSubmodule (n : ℕ) (M R_idx : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] :
    Submodule ℝ (R_idx → M → E (criticalDim n)) where
  carrier := { f | ∀ i : R_idx, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (f i) }
  add_mem' := fun h₁ h₂ i => (h₁ i).add (h₂ i)
  zero_mem' := fun _ => contMDiff_const
  smul_mem' := fun c _ h i =>
    (show ContDiff ℝ ∞ (fun v : E (criticalDim n) => c • v) from
      contDiff_id.const_smul c).contMDiff.comp (h i)

instance smoothMeanSubmodule_addCommGroup {n : ℕ} {M R_idx : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] :
    AddCommGroup ↥(smoothMeanSubmodule n M R_idx) where
  toAddCommMonoid := inferInstance
  neg a := ⟨-a.1, fun i =>
    (show ContDiff ℝ ∞ (fun v : E (criticalDim n) => -v) from
      contDiff_id.neg).contMDiff.comp (a.2 i)⟩
  sub a b := ⟨a.1 - b.1, fun i => by
    have hEq : (a.1 - b.1) i = a.1 i + (fun x => -(b.1 i x)) := by
      funext x; exact sub_eq_add_neg _ _
    rw [hEq]
    exact (a.2 i).add ((show ContDiff ℝ ∞ (fun v : E (criticalDim n) => -v) from
      contDiff_id.neg).contMDiff.comp (b.2 i))⟩
  sub_eq_add_neg a b := by apply Subtype.ext; exact sub_eq_add_neg a.1 b.1
  zsmul z a := ⟨z • a.1, fun i => by
    have hEq : (z • a.1) i = (fun v : E (criticalDim n) => (z : ℝ) • v) ∘ (a.1 i) := by
      funext x; exact (Int.cast_smul_eq_zsmul ℝ z (a.1 i x)).symm
    rw [hEq]
    exact (show ContDiff ℝ ∞ (fun v : E (criticalDim n) => (z : ℝ) • v) from
      contDiff_id.const_smul (z : ℝ)).contMDiff.comp (a.2 i)⟩
  zsmul_zero' a := Subtype.ext (SubNegMonoid.zsmul_zero' a.1)
  zsmul_succ' k a := Subtype.ext (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a := Subtype.ext (SubNegMonoid.zsmul_neg' k a.1)
  neg_add_cancel a := by apply Subtype.ext; exact neg_add_cancel a.1

private theorem site_smooth_G (site : MixedPhysicalSite Reg «ι» n M) :
    ContMDiff IM IY ∞ site.G :=
  (show ContDiff ℝ ∞ (fun v : Y => (site.scale : ℝ)⁻¹ • v) from
    contDiff_id.const_smul _).contMDiff.comp site.smooth

/-- Convert any `SymmetricTensorSection` into an element of `symTensorSubmodule`. -/
def symTensorOfSection (T : SymmetricTensorSection (I := IM) (M := M)) : symTensorSubmodule n M :=
  ⟨T.val, fun x u v => (T.property x).eq u v⟩

/-- Symmetric tensor lift of a symmetric chart-local `ChartForm X` field. -/
def symRoomChartFormLift (e : OpenPartialHomeomorph M X) (W : X → ChartForm X)
    (hSymm : ∀ x u v, W x u v = W x v u) : symTensorSubmodule n M :=
  ⟨room_chartForm_lift_tensorSection e W, fun x u v => by
    dsimp only [room_chartForm_lift_tensorSection]
    split_ifs with hx
    · exact hSymm (e x) (forwardChartFrame e x u) (forwardChartFrame e x v)
    · rfl⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem symRoomChartFormLift_zero (e : OpenPartialHomeomorph M X) :
    symRoomChartFormLift e (fun _ => 0) (fun _ _ _ => rfl) = 0 := by
  apply Subtype.ext; funext x; ext u v
  dsimp only [symRoomChartFormLift, room_chartForm_lift_tensorSection]
  split_ifs <;> rfl

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem symRoomChartFormLift_add (e : OpenPartialHomeomorph M X) (W₁ W₂ : X → ChartForm X)
    (h₁ : ∀ x u v, W₁ x u v = W₁ x v u) (h₂ : ∀ x u v, W₂ x u v = W₂ x v u) :
    symRoomChartFormLift e (fun x => W₁ x + W₂ x)
      (fun x u v => congrArg₂ (· + ·) (h₁ x u v) (h₂ x u v)) =
    symRoomChartFormLift e W₁ h₁ + symRoomChartFormLift e W₂ h₂ := by
  apply Subtype.ext; funext x; ext u v
  rw [Submodule.coe_add, Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply]
  dsimp only [symRoomChartFormLift, room_chartForm_lift_tensorSection]
  split_ifs
  · rfl
  · change (0 : ℝ) = 0 + 0; ring

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem chartTensorField_zero (e : OpenPartialHomeomorph M X) :
    chartTensorField e (0 : Tensor) = 0 := by
  funext z; ext u v; rfl

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem chartTensorField_neg (e : OpenPartialHomeomorph M X) (T : Tensor) :
    chartTensorField e (-T) = -chartTensorField e T := by
  funext z; ext u v; rfl

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem chartTensorField_sum {ι' : Type*} (e : OpenPartialHomeomorph M X)
    (s : Finset ι') (f : ι' → Tensor) :
    chartTensorField e (∑ i ∈ s, f i) = ∑ i ∈ s, chartTensorField e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chartTensorField_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, chartTensorField_add, ih, Finset.sum_insert ha]

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem tensorSection_sum_apply {ι' : Type*} (s : Finset ι') (f : ι' → Tensor)
    (x : M) (u v : TangentSpace IM x) :
    (∑ i ∈ s, f i) x u v = ∑ i ∈ s, f i x u v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x u v + ·) ih

/-- `room_chartForm_lift_tensorSection e W` is `C^∞` in **EVERY** maximal-atlas chart `d`! -/
theorem room_chartForm_lift_tensorSection_contDiffOn_any
    (e d : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (hd : d ∈ IsManifold.maximalAtlas IM ∞ M)
    (W : X → ChartForm X) (hW : ContDiffOn ℝ ∞ W e.target)
    {Q : Set X} (hsW : tsupport W ⊆ Q) (hbuf : closure (e.symm '' Q) ⊆ e.source) :
    ContDiffOn ℝ ∞ (chartTensorField d (room_chartForm_lift_tensorSection e W)) d.target := by
  obtain ⟨hMd, _, _, _⟩ := chartSourceTensor_contMDiff_of_support_buffer e he W hW hsW hbuf
  have hContEq : (fun x : M => TotalSpace.mk' (ChartForm X) x
      (continuousTensorSection (room_chartForm_lift_tensorSection e W) x)) =
      fun x : M => TotalSpace.mk' (ChartForm X) x
        (if x ∈ e.source then maximalTensorReconstruct e W x else 0) := by
    funext x
    refine congrArg (TotalSpace.mk' (ChartForm X) x) ?_
    ext u v
    rfl
  exact chartTensorField_contDiffOn d hd (room_chartForm_lift_tensorSection e W) (hContEq ▸ hMd)

/-- `inducedMetric f` is `C^∞` in every maximal-atlas chart `e`. -/
theorem chartTensorField_inducedMetric_contDiffOn
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {f : M → Y} (hf : ContMDiff IM IY ∞ f) :
    ContDiffOn ℝ ∞ (chartTensorField e (inducedMetric (I := IM) f)) e.target := by
  have hComp : ContDiffOn ℝ ∞ (f ∘ (e.symm : X → M)) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hDer := hComp.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  refine (nativeGram_contDiffOn hDer).congr fun z hz => ?_
  ext u v
  change inner ℝ (actualVelocity (I := IM) f (e.symm z) (inverseChartTangent e z u))
                 (actualVelocity (I := IM) f (e.symm z) (inverseChartTangent e z v)) =
         inner ℝ (fderiv ℝ (f ∘ (e.symm : X → M)) z u) (fderiv ℝ (f ∘ (e.symm : X → M)) z v)
  have h1 := fderiv_chart_repr_apply f e he hz (hf.contMDiffAt.mdifferentiableAt (by simp)) u
  have h2 := fderiv_chart_repr_apply f e he hz (hf.contMDiffAt.mdifferentiableAt (by simp)) v
  exact congrArg₂ (inner ℝ) h1.symm h2.symm

/-- `linearStrain σ F g` is `C^∞` in every maximal-atlas chart `e` via polarization. -/
theorem chartTensorField_linearStrain_contDiffOn
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (σ : ℝ) {F g : M → Y} (hF : ContMDiff IM IY ∞ F) (hg : ContMDiff IM IY ∞ g) :
    ContDiffOn ℝ ∞ (chartTensorField e (linearStrain (I := IM) σ F g)) e.target := by
  have hPol : chartTensorField e (linearStrain (I := IM) σ F g) =
      σ⁻¹ • (chartTensorField e (inducedMetric (I := IM) (F + g)) -
        chartTensorField e (inducedMetric (I := IM) F) -
        chartTensorField e (inducedMetric (I := IM) g)) := by
    funext z; ext u v
    have hAdd : actualVelocity (I := IM) (F + g) (e.symm z) =
        actualVelocity (I := IM) F (e.symm z) + actualVelocity (I := IM) g (e.symm z) :=
      ambientDerivative_add F g hF hg (e.symm z)
    change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z u))
                          (actualVelocity (I := IM) g (e.symm z) (inverseChartTangent e z v)) +
                  inner ℝ (actualVelocity (I := IM) g (e.symm z) (inverseChartTangent e z u))
                          (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z v))) =
      σ⁻¹ * (inner ℝ (actualVelocity (I := IM) (F + g) (e.symm z) (inverseChartTangent e z u))
                     (actualVelocity (I := IM) (F + g) (e.symm z) (inverseChartTangent e z v)) -
             inner ℝ (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z u))
                     (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z v)) -
             inner ℝ (actualVelocity (I := IM) g (e.symm z) (inverseChartTangent e z u))
                     (actualVelocity (I := IM) g (e.symm z) (inverseChartTangent e z v)))
    rw [hAdd]
    simp only [add_apply, inner_add_left, inner_add_right]
    ring
  rw [hPol]
  exact (((chartTensorField_inducedMetric_contDiffOn e he (hF.add hg)).sub
    (chartTensorField_inducedMetric_contDiffOn e he hF)).sub
    (chartTensorField_inducedMetric_contDiffOn e he hg)).const_smul σ⁻¹

/-- Exact symmetric global `linearStrain` operator on `smoothMeanSubmodule`. -/
def symLinearStrain (σ : ℝ) (F : M → Y) (_hF : ContMDiff IM IY ∞ F)
    (m : smoothMeanSubmodule n M R_idx) : symTensorSubmodule n M :=
  ⟨∑ i : R_idx, linearStrain (I := IM) σ F (m.val i), fun x u v => by
    have hTerm (i : R_idx) :
        linearStrain (I := IM) σ F (m.val i) x u v = linearStrain (I := IM) σ F (m.val i) x v u := by
      change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (m.val i) x v) +
                    inner ℝ (actualVelocity (I := IM) (m.val i) x u) (actualVelocity (I := IM) F x v)) =
             σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) (m.val i) x u) +
                    inner ℝ (actualVelocity (I := IM) (m.val i) x v) (actualVelocity (I := IM) F x u))
      rw [real_inner_comm (actualVelocity (I := IM) F x u),
          real_inner_comm (actualVelocity (I := IM) (m.val i) x u), add_comm]
    rw [tensorSection_sum_apply, tensorSection_sum_apply]
    exact Finset.sum_congr rfl fun i _ => hTerm i⟩

theorem symLinearStrain_zero (σ : ℝ) (F : M → Y) (hF : ContMDiff IM IY ∞ F) :
    symLinearStrain (R_idx := R_idx) σ F hF 0 = 0 := by
  apply Subtype.ext; funext x; ext u v
  change (∑ _i : R_idx, linearStrain (I := IM) σ F (0 : M → Y)) x u v = 0
  rw [tensorSection_sum_apply]
  refine Finset.sum_eq_zero fun _ _ => ?_
  have h0 : actualVelocity (I := IM) (0 : M → Y) x = 0 := by
    dsimp only [actualVelocity]
    rw [show (0 : M → Y) = fun _ : M => (0 : Y) from rfl, mfderiv_const, ContinuousLinearMap.comp_zero]
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (0 : M → Y) x v) +
                inner ℝ (actualVelocity (I := IM) (0 : M → Y) x u) (actualVelocity (I := IM) F x v)) = 0
  rw [h0]; simp

theorem symLinearStrain_add (σ : ℝ) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (m₁ m₂ : smoothMeanSubmodule n M R_idx) :
    symLinearStrain σ F hF (m₁ + m₂) = symLinearStrain σ F hF m₁ + symLinearStrain σ F hF m₂ := by
  apply Subtype.ext; funext x; ext u v
  rw [Submodule.coe_add]
  change (∑ i : R_idx, linearStrain (I := IM) σ F (m₁.val i + m₂.val i)) x u v =
    (∑ i : R_idx, linearStrain (I := IM) σ F (m₁.val i)) x u v +
    (∑ i : R_idx, linearStrain (I := IM) σ F (m₂.val i)) x u v
  rw [tensorSection_sum_apply, tensorSection_sum_apply, tensorSection_sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hAdd : actualVelocity (I := IM) (m₁.val i + m₂.val i) x =
      actualVelocity (I := IM) (m₁.val i) x + actualVelocity (I := IM) (m₂.val i) x :=
    ambientDerivative_add (m₁.val i) (m₂.val i) (m₁.property i) (m₂.property i) x
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (m₁.val i + m₂.val i) x v) +
                inner ℝ (actualVelocity (I := IM) (m₁.val i + m₂.val i) x u) (actualVelocity (I := IM) F x v)) =
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (m₁.val i) x v) +
           inner ℝ (actualVelocity (I := IM) (m₁.val i) x u) (actualVelocity (I := IM) F x v)) +
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x u) (actualVelocity (I := IM) (m₂.val i) x v) +
           inner ℝ (actualVelocity (I := IM) (m₂.val i) x u) (actualVelocity (I := IM) F x v))
  rw [hAdd]
  simp only [add_apply, inner_add_right, inner_add_left]
  ring

theorem normalMeanStressReader_integerFeedbackStressRead_of_symm
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (B : ChartForm X) (hSymm : ∀ u v, B u v = B v u) :
    normalMeanStressReader j (integerFeedbackStressRead j B) = B := by
  ext u v
  change integerFeedbackStressRead j B (j.symm (symmetricSquareProduct X u v)) = B u v
  rw [integerFeedbackStressRead_product, hSymm v u]
  ring

/-- **Active-Overlap Multi-Room Tensor `WeightedJetBound` Transfer** (ZERO `|R_idx|` blowup!):
Sums room-supported tensors `T_room i` whose active overlap at every point of `M` is `≤ overlap`,
yielding observer-chart `WeightedJetBound` with constant `(overlap : ℝ) * C_ov * L`! -/
theorem multiRoom_window_tensor_overlap_bound
    (site : MixedPhysicalSite Reg «ι» n M)
    (T_room : R_idx → Tensor) (S_room : R_idx → Set M)
    (hSclosed : ∀ i, IsClosed (S_room i))
    (hSupp : ∀ i, closure {x : M | T_room i x ≠ 0} ⊆ S_room i)
    (hSm : ∀ i, ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (T_room i)) (site.chart b).target)
    (J : ℕ) (w : Pos) (C_ov L : ℝ) (hCov : 0 ≤ C_ov) (hL : 0 ≤ L)
    (hObsEach : ∀ i (b : «ι»),
      WeightedJetBound J w (site.obs b) (chartTensorField (site.chart b) (T_room i)) (C_ov * L))
    (overlap : ℕ)
    (hOverlap : ∀ x : M, (Finset.univ.filter (fun i : R_idx => x ∈ S_room i)).card ≤ overlap) :
    ∀ b : «ι», WeightedJetBound J w (site.obs b)
      (chartTensorField (site.chart b) (∑ i : R_idx, T_room i)) ((overlap : ℝ) * (C_ov * L)) := by
  classical
  intro b
  refine ⟨by positivity, fun j hj z hz => ?_⟩
  have hzTgt : z ∈ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  rw [chartTensorField_sum]
  have hReg (i : R_idx) : ContDiffAt ℝ j (chartTensorField (site.chart b) (T_room i)) z :=
    ((hSm i b).contDiffAt ((site.chart b).open_target.mem_nhds hzTgt)).of_le (by simp)
  have hSumEq : (∑ i : R_idx, chartTensorField (site.chart b) (T_room i)) =
      fun y => ∑ i : R_idx, chartTensorField (site.chart b) (T_room i) y := by
    funext y; simp [Finset.sum_apply]
  rw [hSumEq, iteratedFDeriv_fun_sum_apply (fun i _ => hReg i)]
  let active := Finset.univ.filter (fun i : R_idx => (site.chart b).symm z ∈ S_room i)
  have hDrop : ∑ i : R_idx, iteratedFDeriv ℝ j (chartTensorField (site.chart b) (T_room i)) z =
      ∑ i ∈ active, iteratedFDeriv ℝ j (chartTensorField (site.chart b) (T_room i)) z := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : R_idx => (site.chart b).symm z ∈ S_room i) Finset.univ)]
    intro i _ hiNot
    have hOff : (site.chart b).symm z ∉ S_room i := fun h =>
      hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hZero : chartTensorField (site.chart b) (T_room i) =ᶠ[𝓝 z] (fun _ : X => (0 : ChartForm X)) := by
      have hContAt : ContinuousAt ((site.chart b).symm : X → M) z :=
        (site.chart b).symm.continuousOn.continuousAt ((site.chart b).open_target.mem_nhds hzTgt)
      filter_upwards [hContAt.eventually ((hSclosed i).isOpen_compl.mem_nhds hOff)] with y hy
      have hTy : T_room i ((site.chart b).symm y) = 0 := by
        by_contra hn
        exact hy (hSupp i (subset_closure hn))
      ext u v
      change T_room i ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u)
        (inverseChartTangent (site.chart b) y v) = 0
      rw [hTy]; rfl
    rw [(hZero.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases eq_or_ne j 0 with rfl | hj0
    · ext; rfl
    · rw [iteratedFDeriv_const_of_ne hj0, Pi.zero_apply]
  rw [hDrop]
  calc
    (w : ℝ) ^ j * ‖∑ i ∈ active, iteratedFDeriv ℝ j (chartTensorField (site.chart b) (T_room i)) z‖
        ≤ (w : ℝ) ^ j * ∑ i ∈ active, ‖iteratedFDeriv ℝ j (chartTensorField (site.chart b) (T_room i)) z‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le j)
    _ = ∑ i ∈ active, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (chartTensorField (site.chart b) (T_room i)) z‖ :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ active, (C_ov * L) := Finset.sum_le_sum fun i _ => (hObsEach i b).2 j hj z hz
    _ = (active.card : ℝ) * (C_ov * L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (overlap : ℝ) * (C_ov * L) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap ((site.chart b).symm z)) (mul_nonneg hCov hL)

omit [T2Space M] [IsManifold 𝓘(ℝ, X) ∞ M] in
private lemma eq_rec_tensor_eq {y₁ y₂ : M} (h : y₁ = y₂) {T₁ T₂ : Tensor}
    {u₁ v₁ : TangentSpace IM y₁} {u₂ v₂ : TangentSpace IM y₂}
    (hu : h ▸ u₁ = u₂) (hv : h ▸ v₁ = v₂) (hVal : T₁ y₁ u₁ v₁ = T₂ y₁ u₁ v₁) :
    T₁ y₂ u₂ v₂ = T₂ y₂ u₂ v₂ := by
  subst h; subst hu; subst hv; exact hVal

private lemma tensorSection_eq_at_of_chartTensorField_eq
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {T₁ T₂ : Tensor} {y : M} (hy : y ∈ e.source)
    (hEq : chartTensorField e T₁ (e y) = chartTensorField e T₂ (e y)) :
    T₁ y = T₂ y := by
  have hLeft : e.symm (e y) = y := e.left_inv hy
  ext u v
  let u' := forwardChartFrame e y u
  let v' := forwardChartFrame e y v
  have hu : hLeft ▸ backwardChartFrame e (e y) u' = u := by
    rw [← maximalChartFrame_symm_apply he hy u']
    exact (maximalChartFrame he hy).symm_apply_apply u
  have hv : hLeft ▸ backwardChartFrame e (e y) v' = v := by
    rw [← maximalChartFrame_symm_apply he hy v']
    exact (maximalChartFrame he hy).symm_apply_apply v
  exact eq_rec_tensor_eq hLeft hu hv (congrArg (fun B : ChartForm X => B u' v') hEq)

private lemma linearStrain_eq_zero_of_notMem_tsupport
    (σ : ℝ) (F f : M → Y) {y : M} (hy : y ∉ tsupport f) :
    linearStrain (I := IM) σ F f y = 0 := by
  have hZ : f =ᶠ[𝓝 y] (fun _ : M => (0 : Y)) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hDer : actualVelocity (I := IM) f y = 0 := by
    dsimp only [actualVelocity]
    rw [hZ.mfderiv_eq, mfderiv_const]
    ext w; simp
  ext u v
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F y u) (actualVelocity (I := IM) f y v) +
                inner ℝ (actualVelocity (I := IM) f y u) (actualVelocity (I := IM) F y v)) = 0
  rw [hDer]; simp

private theorem depth0_base_cancel
    (site : MixedPhysicalSite Reg «ι» n M)
    (owner : R_idx → «ι») (count : R_idx → ℕ) (d_ker : ℕ)
    (O : R_idx → Set X) (hOobs : ∀ i, O i ⊆ site.obs (owner i))
    (guard : R_idx → X → ℝ)
    (hgSupp : ∀ i, tsupport (guard i) ⊆ O i)
    (hgWin : ∀ i, closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆ site.window (owner i))
    (rank : R_idx → ℕ)
    (D_at : ∀ i, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
    (hDdom : ∀ i, (D_at i).domain = O i) (hDsupp : ∀ i, (D_at i).support = tsupport (guard i))
    (raw : ∀ i, X → RoomCfg (StrongDual ℝ S₀) (count i) d_ker)
    (C_scale : ℝ)
    (V_base : R_idx → QuarticMeanField n M)
    (hVbSupp : ∀ i, tsupport (V_base i).field ⊆ (site.chart (owner i)).symm '' (D_at i).support)
    (hVbStrain : ∀ i, ∀ z ∈ (D_at i).domain, ∀ u v : X,
      quarticPacketComponent (site.chart (owner i)) u v
          (linearStrain (I := IM) site.slope site.G (V_base i).field) z =
        -((C_scale * guard i z ^ 2) *
          roomOffsetMean (raw i z) ((D_at i).stress.symm (symmetricSquareProduct X u v))))
    (hΦ₀_sm : ∀ i, ContDiffOn ℝ ∞
      (fun x => (guard i x ^ 2) • ∑ a : Fin (count i),
        (C_scale * roomPosWeight (raw i x) a) • normalMeanStressReader (D_at i).stress ((raw i x).1 a))
      (site.chart (owner i)).target)
    (hΦ₀_supp : ∀ i, tsupport
      (fun x => (guard i x ^ 2) • ∑ a : Fin (count i),
        (C_scale * roomPosWeight (raw i x) a) • normalMeanStressReader (D_at i).stress ((raw i x).1 a))
      ⊆ tsupport (guard i)) :
    let hGSm : ContMDiff IM IY ∞ site.G := site_smooth_G site
    let Φ₀_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X := fun i s_i x =>
      (guard i x ^ 2) • ∑ a : Fin (count i), s_i a x • normalMeanStressReader (D_at i).stress ((raw i x).1 a)
    let Φ₀ : (∀ i : R_idx, Fin (count i) → X → ℝ) → symTensorSubmodule n M := fun s =>
      ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) (fun x u v => by
        dsimp only [Φ₀_chart]
        simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
        change (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)) =
               (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X v u))
        rw [symmetricSquareProduct_comm X u v])
    let M_base : smoothMeanSubmodule n M R_idx := ⟨fun i => (V_base i).field, fun i => (V_base i).smooth⟩
    symLinearStrain (R_idx := R_idx) site.slope site.G hGSm M_base +
      Φ₀ (fun i a x => C_scale * roomPosWeight (raw i x) a) = 0 := by
  classical
  intro hGSm Φ₀_chart Φ₀ M_base
  have hChartAtlas (i : R_idx) : site.chart (owner i) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) _ _
  have hOtgt (i : R_idx) : O i ⊆ (site.chart (owner i)).target := fun x hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (owner i))
      (site.center (owner i)) site.scale (hOobs i hx)
  have hBuf (i : R_idx) : closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆
      (site.chart (owner i)).source :=
    (hgWin i).trans (site.inside (owner i))
  let s_base : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x => C_scale * roomPosWeight (raw i x) a
  apply Subtype.ext
  have hValΦ : (Φ₀ s_base).val =
      ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_base i)) := by
    change ((∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s_base i)) _ :
      symTensorSubmodule n M) : Tensor) = _
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  change (symLinearStrain (R_idx := R_idx) site.slope site.G hGSm M_base).val + (Φ₀ s_base).val = 0
  rw [hValΦ]
  funext y
  change (∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_base i).field) y +
         (∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_base i))) y = 0
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hy : y ∈ (site.chart (owner i)).symm '' tsupport (guard i)
  · obtain ⟨x, hxSupp, rfl⟩ := hy
    have hxO : x ∈ O i := hgSupp i hxSupp
    have hxTgt : x ∈ (site.chart (owner i)).target := hOtgt i hxO
    have hySrc : (site.chart (owner i)).symm x ∈ (site.chart (owner i)).source :=
      (site.chart (owner i)).map_target hxTgt
    have hLiftSpec := room_chartForm_lift_tensorSection_spec (site.chart (owner i)) (hChartAtlas i)
      (Φ₀_chart i (s_base i)) (hΦ₀_sm i) (hΦ₀_supp i) (hBuf i)
    have hChartEq :
        chartTensorField (site.chart (owner i))
          (linearStrain (I := IM) site.slope site.G (V_base i).field +
            room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_base i)))
          ((site.chart (owner i)) ((site.chart (owner i)).symm x)) =
        chartTensorField (site.chart (owner i)) (0 : Tensor)
          ((site.chart (owner i)) ((site.chart (owner i)).symm x)) := by
      rw [(site.chart (owner i)).right_inv hxTgt, chartTensorField_add, Pi.add_apply,
        hLiftSpec.2.2 hxTgt, chartTensorField_zero, Pi.zero_apply]
      ext u v
      rw [add_apply, add_apply, zero_apply, zero_apply]
      have hSt := hVbStrain i x ((hDdom i).symm ▸ hxO) u v
      change quarticPacketComponent (site.chart (owner i)) u v
          (linearStrain (I := IM) site.slope site.G (V_base i).field) x + Φ₀_chart i (s_base i) x u v = 0
      rw [hSt]
      dsimp only [Φ₀_chart, s_base, roomOffsetMean]
      simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      change -(C_scale * guard i x ^ 2 * (roomPosWeight (raw i x) a *
          (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)))) +
        guard i x ^ 2 * (C_scale * roomPosWeight (raw i x) a *
          (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v))) = 0
      ring
    exact tensorSection_eq_at_of_chartTensorField_eq (hChartAtlas i) hySrc hChartEq
  · have hV0 : linearStrain (I := IM) site.slope site.G (V_base i).field y = 0 :=
      linearStrain_eq_zero_of_notMem_tsupport site.slope site.G (V_base i).field fun h =>
        hy ((hDsupp i ▸ hVbSupp i) h)
    have hL0 : room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_base i)) y = 0 := by
      dsimp only [room_chartForm_lift_tensorSection]
      split_ifs with hySrc
      · have hxNot : (site.chart (owner i)) y ∉ tsupport (guard i) := fun h =>
          hy ⟨(site.chart (owner i)) y, h, (site.chart (owner i)).left_inv hySrc⟩
        have hZ : guard i ((site.chart (owner i)) y) = 0 := image_eq_zero_of_notMem_tsupport hxNot
        ext u v
        change (guard i ((site.chart (owner i)) y) ^ 2) * _ = 0
        rw [hZ]; ring
      · rfl
    rw [hV0, hL0, add_zero]

private theorem depth0_base_forcing_jet
    {count d_ker rank : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {O : Set X} (opO : IsOpen O)
    (guard : X → ℝ) (B_g : ℝ) (hgSm : ContDiff ℝ ∞ guard)
    (D_at : NormalMeanChart S₀ rank F e σ)
    (raw : X → RoomCfg (StrongDual ℝ S₀) count d_ker)
    (w : Pos) (J_max : ℕ)
    (hgJet : WeightedJetBound J_max w O guard B_g)
    (C_off : ℝ) (hCoff : 0 ≤ C_off)
    (hRawOff : ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw x)) O ∧
      WeightedJetBound J_max w O (fun x => roomOffsetMean (raw x)) C_off)
    (M_reader : ℝ) (hReaderBd : ‖normalMeanStressReader D_at.stress‖ ≤ M_reader)
    (C_scale : ℝ) (hCscale : 0 ≤ C_scale)
    (H_base : NormalMeanChart S₀ rank F e σ)
    (hSigned : ∀ x ∈ O, RealizedNormalMean.signedForm H_base x =
      -(normalMeanStressReader D_at.stress (-((C_scale * guard x ^ 2) • roomOffsetMean (raw x))))) :
    WeightedJetBound J_max w O (RealizedNormalMean.signedForm H_base)
      (M_reader * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)) := by
  have hgFJ : ForcingJet J_max w O O guard B_g :=
    ⟨hgSm.contDiffOn, hgSm.contDiffOn.of_le (by simp), hgJet⟩
  have hg2FJ := ForcingJet.product opO Subset.rfl hgFJ hgFJ
  have hCutFJ := ForcingJet.scale opO Subset.rfl C_scale hg2FJ
  have hOffFJ : ForcingJet J_max w O O (fun x => roomOffsetMean (raw x)) C_off :=
    ⟨hRawOff.1, hRawOff.1.of_le (by simp), hRawOff.2⟩
  have hReadFJ := ForcingJet.linear opO Subset.rfl (normalMeanStressReader D_at.stress) hOffFJ
  have hProd := ForcingJet.product opO Subset.rfl hCutFJ hReadFJ
  have hEqOn : EqOn (RealizedNormalMean.signedForm H_base)
      (fun x => (C_scale * (guard x * guard x)) •
        normalMeanStressReader D_at.stress (roomOffsetMean (raw x))) O := by
    intro x hx
    rw [hSigned x hx, map_neg, neg_neg, map_smul, sq]
  have hCongr := hProd.congr opO Subset.rfl hEqOn
  refine (hCongr.increase ?_).budget.2
  rw [abs_of_nonneg hCscale]
  have hBg0 : 0 ≤ B_g := hgJet.1
  have hPow : (2 : ℝ) ^ J_max * (2 : ℝ) ^ J_max = (2 : ℝ) ^ (2 * J_max) := by
    rw [← pow_add, two_mul]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hReaderBd hCoff)
    (by positivity : 0 ≤ (2 : ℝ) ^ J_max * (C_scale * ((2 : ℝ) ^ J_max * B_g * B_g)))
  calc
    (2 : ℝ) ^ J_max * (C_scale * ((2 : ℝ) ^ J_max * B_g * B_g)) *
        (‖normalMeanStressReader D_at.stress‖ * C_off)
        ≤ (2 : ℝ) ^ J_max * (C_scale * ((2 : ℝ) ^ J_max * B_g * B_g)) * (M_reader * C_off) := h1
    _ = M_reader * (((2 : ℝ) ^ J_max * (2 : ℝ) ^ J_max) * C_scale * B_g ^ 2 * C_off) := by ring
    _ = M_reader * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off) := by rw [hPow]

private theorem depth0_solve_exact
    (site : MixedPhysicalSite Reg «ι» n M)
    (owner : R_idx → «ι») (count : R_idx → ℕ) (d_ker : ℕ)
    (O : R_idx → Set X) (hOobs : ∀ i, O i ⊆ site.obs (owner i))
    (guard : R_idx → X → ℝ)
    (hgSupp : ∀ i, tsupport (guard i) ⊆ O i)
    (hgWin : ∀ i, closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆ site.window (owner i))
    (partSq : R_idx → M → ℝ)
    (hpSum : ∀ x : M, ∑ i : R_idx, partSq i x = 1)
    (hpInGuard : ∀ i, ∀ x ∈ O i, partSq i ((site.chart (owner i)).symm x) ≠ 0 → guard i x = 1)
    (hpOff : ∀ i (y : M), y ∉ (site.chart (owner i)).symm '' tsupport (guard i) → partSq i y = 0)
    (rank : R_idx → ℕ)
    (D_at : ∀ i, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
    (hDdom : ∀ i, (D_at i).domain = O i) (hDsupp : ∀ i, (D_at i).support = tsupport (guard i))
    (raw : ∀ i, X → RoomCfg (StrongDual ℝ S₀) (count i) d_ker)
    (T : symTensorSubmodule n M)
    (V_solve : R_idx → QuarticMeanField n M)
    (hVsSupp : ∀ i, tsupport (V_solve i).field ⊆ (site.chart (owner i)).symm '' (D_at i).support)
    (hVsStrain : ∀ i, ∀ z ∈ (D_at i).domain, ∀ u v : X,
      quarticPacketComponent (site.chart (owner i)) u v
          (linearStrain (I := IM) site.slope site.G (V_solve i).field) z =
        -(partSq i ((site.chart (owner i)).symm z) *
          roomRespMean (raw i z)
            (integerFeedbackStressRead (D_at i).stress (chartTensorField (site.chart (owner i)) T.val z))
            ((D_at i).stress.symm (symmetricSquareProduct X u v))))
    (hΦ₀_sm : ∀ i, ContDiffOn ℝ ∞
      (fun x => (guard i x ^ 2) • ∑ a : Fin (count i),
        (partSq i ((site.chart (owner i)).symm x) *
          roomGramMap (raw i x) a
            (integerFeedbackStressRead (D_at i).stress (chartTensorField (site.chart (owner i)) T.val x))) •
        normalMeanStressReader (D_at i).stress ((raw i x).1 a))
      (site.chart (owner i)).target)
    (hΦ₀_supp : ∀ i, tsupport
      (fun x => (guard i x ^ 2) • ∑ a : Fin (count i),
        (partSq i ((site.chart (owner i)).symm x) *
          roomGramMap (raw i x) a
            (integerFeedbackStressRead (D_at i).stress (chartTensorField (site.chart (owner i)) T.val x))) •
        normalMeanStressReader (D_at i).stress ((raw i x).1 a))
      ⊆ tsupport (guard i)) :
    let hGSm : ContMDiff IM IY ∞ site.G := site_smooth_G site
    let Φ₀_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X := fun i s_i x =>
      (guard i x ^ 2) • ∑ a : Fin (count i), s_i a x • normalMeanStressReader (D_at i).stress ((raw i x).1 a)
    let Φ₀ : (∀ i : R_idx, Fin (count i) → X → ℝ) → symTensorSubmodule n M := fun s =>
      ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) (fun x u v => by
        dsimp only [Φ₀_chart]
        simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
        change (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)) =
               (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X v u))
        rw [symmetricSquareProduct_comm X u v])
    let s_T : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x =>
      partSq i ((site.chart (owner i)).symm x) *
        roomGramMap (raw i x) a
          (integerFeedbackStressRead (D_at i).stress (chartTensorField (site.chart (owner i)) T.val x))
    T = symLinearStrain (R_idx := R_idx) site.slope site.G hGSm
          ⟨fun i => (V_solve i).field, fun i => (V_solve i).smooth⟩ + Φ₀ s_T := by
  classical
  intro hGSm Φ₀_chart Φ₀ s_T
  have hChartAtlas (i : R_idx) : site.chart (owner i) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) _ _
  have hOtgt (i : R_idx) : O i ⊆ (site.chart (owner i)).target := fun x hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (owner i))
      (site.center (owner i)) site.scale (hOobs i hx)
  have hBuf (i : R_idx) : closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆
      (site.chart (owner i)).source :=
    (hgWin i).trans (site.inside (owner i))
  let H_of (i : R_idx) (x : X) : StrongDual ℝ S₀ :=
    integerFeedbackStressRead (D_at i).stress (chartTensorField (site.chart (owner i)) T.val x)
  apply Subtype.ext
  have hValΦ : (Φ₀ s_T).val =
      ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_T i)) := by
    change ((∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s_T i)) _ :
      symTensorSubmodule n M) : Tensor) = _
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  change T.val = (symLinearStrain (R_idx := R_idx) site.slope site.G hGSm
      ⟨fun i => (V_solve i).field, fun i => (V_solve i).smooth⟩).val + (Φ₀ s_T).val
  rw [hValΦ]
  funext y
  have hPartT : T.val y = ∑ i : R_idx, partSq i y • T.val y := by
    rw [← Finset.sum_smul, hpSum y, one_smul]
  rw [hPartT]
  change (∑ i : R_idx, partSq i y • T.val y) =
    (∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_solve i).field) y +
    (∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_T i))) y
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hy : y ∈ (site.chart (owner i)).symm '' tsupport (guard i)
  · obtain ⟨x, hxSupp, rfl⟩ := hy
    have hxO : x ∈ O i := hgSupp i hxSupp
    have hxTgt : x ∈ (site.chart (owner i)).target := hOtgt i hxO
    have hySrc : (site.chart (owner i)).symm x ∈ (site.chart (owner i)).source :=
      (site.chart (owner i)).map_target hxTgt
    have hLiftSpec := room_chartForm_lift_tensorSection_spec (site.chart (owner i)) (hChartAtlas i)
      (Φ₀_chart i (s_T i)) (hΦ₀_sm i) (hΦ₀_supp i) (hBuf i)
    have hGuardPart : guard i x ^ 2 * partSq i ((site.chart (owner i)).symm x) =
        partSq i ((site.chart (owner i)).symm x) := by
      by_cases hp0 : partSq i ((site.chart (owner i)).symm x) = 0
      · rw [hp0, mul_zero]
      · rw [hpInGuard i x hxO hp0]; ring
    have hChartEq :
        chartTensorField (site.chart (owner i)) (partSq i ((site.chart (owner i)).symm x) • T.val)
          ((site.chart (owner i)) ((site.chart (owner i)).symm x)) =
        chartTensorField (site.chart (owner i))
          (linearStrain (I := IM) site.slope site.G (V_solve i).field +
            room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_T i)))
          ((site.chart (owner i)) ((site.chart (owner i)).symm x)) := by
      rw [(site.chart (owner i)).right_inv hxTgt, chartTensorField_smul, Pi.smul_apply,
        chartTensorField_add, Pi.add_apply, hLiftSpec.2.2 hxTgt]
      ext u v
      have hSt := hVsStrain i x ((hDdom i).symm ▸ hxO) u v
      have hReadBack : normalMeanStressReader (D_at i).stress (H_of i x) u v =
          chartTensorField (site.chart (owner i)) T.val x u v := by
        have hSym : ∀ a b, chartTensorField (site.chart (owner i)) T.val x a b =
            chartTensorField (site.chart (owner i)) T.val x b a := fun a b => T.property _ _ _
        rw [normalMeanStressReader_integerFeedbackStressRead_of_symm (D_at i).stress _ hSym]
      change partSq i ((site.chart (owner i)).symm x) * chartTensorField (site.chart (owner i)) T.val x u v =
        quarticPacketComponent (site.chart (owner i)) u v
          (linearStrain (I := IM) site.slope site.G (V_solve i).field) x + Φ₀_chart i (s_T i) x u v
      rw [hSt]
      dsimp only [Φ₀_chart, s_T, roomRespMean]
      simp only [smul_apply, _root_.sum_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      have hSumPull : guard i x ^ 2 *
          (∑ a : Fin (count i), partSq i ((site.chart (owner i)).symm x) * roomGramMap (raw i x) a (H_of i x) *
            (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v))) =
          partSq i ((site.chart (owner i)).symm x) *
          (∑ a : Fin (count i), roomGramMap (raw i x) a (H_of i x) *
            (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        calc
          guard i x ^ 2 * (partSq i ((site.chart (owner i)).symm x) * roomGramMap (raw i x) a (H_of i x) *
              (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)))
              = (guard i x ^ 2 * partSq i ((site.chart (owner i)).symm x)) *
                (roomGramMap (raw i x) a (H_of i x) *
                  (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v))) := by ring
          _ = partSq i ((site.chart (owner i)).symm x) *
                (roomGramMap (raw i x) a (H_of i x) *
                  (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v))) := by rw [hGuardPart]
      change partSq i ((site.chart (owner i)).symm x) * chartTensorField (site.chart (owner i)) T.val x u v =
        -(partSq i ((site.chart (owner i)).symm x) *
          ((∑ a : Fin (count i), roomGramMap (raw i x) a (H_of i x) *
              (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v))) -
            H_of i x ((D_at i).stress.symm (symmetricSquareProduct X u v)))) +
        guard i x ^ 2 *
          (∑ a : Fin (count i), partSq i ((site.chart (owner i)).symm x) * roomGramMap (raw i x) a (H_of i x) *
            (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)))
      rw [hSumPull]
      have hHread : H_of i x ((D_at i).stress.symm (symmetricSquareProduct X u v)) =
          chartTensorField (site.chart (owner i)) T.val x u v := hReadBack
      rw [hHread]
      ring
    exact tensorSection_eq_at_of_chartTensorField_eq (hChartAtlas i) hySrc hChartEq
  · have hp0 : partSq i y = 0 := hpOff i y hy
    have hV0 : linearStrain (I := IM) site.slope site.G (V_solve i).field y = 0 :=
      linearStrain_eq_zero_of_notMem_tsupport site.slope site.G (V_solve i).field fun h =>
        hy ((hDsupp i ▸ hVsSupp i) h)
    have hL0 : room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s_T i)) y = 0 := by
      dsimp only [room_chartForm_lift_tensorSection]
      split_ifs with hySrc
      · have hxNot : (site.chart (owner i)) y ∉ tsupport (guard i) := fun h =>
          hy ⟨(site.chart (owner i)) y, h, (site.chart (owner i)).left_inv hySrc⟩
        have hZ : guard i ((site.chart (owner i)) y) = 0 := image_eq_zero_of_notMem_tsupport hxNot
        ext u v
        change (guard i ((site.chart (owner i)) y) ^ 2) * _ = 0
        rw [hZ]; ring
      · rfl
    rw [hp0, zero_smul, hV0, hL0, add_zero]

private theorem forcingJet_clm_apply {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : ℕ} {w : {s : ℝ // 0 < s}} {O : Set (E n)} (opO : IsOpen O)
    {F : E n → V →L[ℝ] W} {g : E n → V} {B_F B_g : ℝ}
    (hF : ForcingJet j w O O F B_F) (hg : ForcingJet j w O O g B_g) :
    ForcingJet j w O O (fun x => F x (g x)) ((2 : ℝ) ^ j * B_F * B_g) :=
  ForcingJet.bilinear opO Subset.rfl (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le hF hg

private theorem depth0_solve_scalar_jet
    {O : Set X} (opO : IsOpen O) (w : Pos) (J_max j : ℕ) (hj : j ≤ J_max)
    {partF : X → ℝ} (B_p : ℝ) (hBp0 : 0 ≤ B_p)
    (hpSm : ContDiffOn ℝ ∞ partF O) (hpJet : WeightedJetBound J_max w O partF B_p)
    {gramF : X → StrongDual ℝ S₀ →L[ℝ] ℝ} (C_gram : ℝ) (hCgram : 0 ≤ C_gram)
    (hgSm : ContDiffOn ℝ ∞ gramF O) (hgJet : WeightedJetBound J_max w O gramF C_gram)
    {H_f : X → StrongDual ℝ S₀} {M_readInv B_T : ℝ} (hMreadInv : 0 ≤ M_readInv) (hBT : 0 ≤ B_T)
    (hHjet : ForcingJet j w O O H_f (M_readInv * B_T)) :
    WeightedJetBound j w O (fun x => partF x * gramF x (H_f x))
      (((2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv) * B_T) := by
  have hpJ : ForcingJet j w O O partF B_p :=
    ⟨hpSm, hpSm.of_le (by simp), hBp0, fun k hk x hx => hpJet.2 k (hk.trans hj) x hx⟩
  have hgJ : ForcingJet j w O O gramF C_gram :=
    ⟨hgSm, hgSm.of_le (by simp), hCgram, fun k hk x hx => hgJet.2 k (hk.trans hj) x hx⟩
  have hBil := forcingJet_clm_apply opO hgJ hHjet
  have hProd := ForcingJet.product opO Subset.rfl hpJ hBil
  refine (hProd.increase ?_).budget.2
  have hPowLe : (2 : ℝ) ^ j * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * J_max) := by
    rw [← pow_add, ← two_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hj)
  calc
    (2 : ℝ) ^ j * B_p * ((2 : ℝ) ^ j * C_gram * (M_readInv * B_T))
        = ((2 : ℝ) ^ j * (2 : ℝ) ^ j) * (B_p * C_gram * M_readInv * B_T) := by ring
    _ ≤ (2 : ℝ) ^ (2 * J_max) * (B_p * C_gram * M_readInv * B_T) :=
          mul_le_mul_of_nonneg_right hPowLe (by positivity)
    _ = ((2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv) * B_T := by ring

private theorem depth0_solve_forcing_jet
    {rank : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {O : Set X} (opO : IsOpen O) (w : Pos) (J_max j : ℕ) (hj : j ≤ J_max)
    (D_at : NormalMeanChart S₀ rank F e σ)
    {partF : X → ℝ} (B_p : ℝ) (hBp0 : 0 ≤ B_p)
    (hpSm : ContDiffOn ℝ ∞ partF O) (hpJet : WeightedJetBound J_max w O partF B_p)
    {respF : X → StrongDual ℝ S₀ →L[ℝ] StrongDual ℝ S₀} (C_resp : ℝ) (hCresp : 0 ≤ C_resp)
    (hrSm : ContDiffOn ℝ ∞ respF O) (hrJet : WeightedJetBound J_max w O respF C_resp)
    {H_f : X → StrongDual ℝ S₀} {M_reader M_readInv B_T : ℝ}
    (hMread : 0 ≤ M_reader) (hMreadInv : 0 ≤ M_readInv) (hBT : 0 ≤ B_T)
    (hReaderBd : ‖normalMeanStressReader D_at.stress‖ ≤ M_reader)
    (hHjet : ForcingJet j w O O H_f (M_readInv * B_T))
    (H_solve : NormalMeanChart S₀ rank F e σ)
    (hSigned : ∀ x ∈ O, RealizedNormalMean.signedForm H_solve x =
      -(normalMeanStressReader D_at.stress (-(partF x • respF x (H_f x))))) :
    WeightedJetBound j w O (RealizedNormalMean.signedForm H_solve)
      ((M_reader * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * M_readInv)) * B_T) := by
  have hpJ : ForcingJet j w O O partF B_p :=
    ⟨hpSm, hpSm.of_le (by simp), hBp0, fun k hk x hx => hpJet.2 k (hk.trans hj) x hx⟩
  have hrJ : ForcingJet j w O O respF C_resp :=
    ⟨hrSm, hrSm.of_le (by simp), hCresp, fun k hk x hx => hrJet.2 k (hk.trans hj) x hx⟩
  have hWfj := forcingJet_clm_apply opO hrJ hHjet
  have hReadFJ := ForcingJet.linear opO Subset.rfl (normalMeanStressReader D_at.stress) hWfj
  have hProd := ForcingJet.product opO Subset.rfl hpJ hReadFJ
  have hEqOn : EqOn (RealizedNormalMean.signedForm H_solve)
      (fun x => partF x • normalMeanStressReader D_at.stress (respF x (H_f x))) O := by
    intro x hx
    rw [hSigned x hx, map_neg, neg_neg, map_smul]
  have hCongr := hProd.congr opO Subset.rfl hEqOn
  refine (hCongr.increase ?_).budget.2
  have hPowLe : (2 : ℝ) ^ j * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * J_max) := by
    rw [← pow_add, ← two_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hj)
  calc
    (2 : ℝ) ^ j * B_p * (‖normalMeanStressReader D_at.stress‖ *
        ((2 : ℝ) ^ j * C_resp * (M_readInv * B_T)))
        ≤ (2 : ℝ) ^ j * B_p * (M_reader * ((2 : ℝ) ^ j * C_resp * (M_readInv * B_T))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hReaderBd (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ j) * (M_reader * B_p * C_resp * M_readInv * B_T) := by ring
    _ ≤ (2 : ℝ) ^ (2 * J_max) * (M_reader * B_p * C_resp * M_readInv * B_T) :=
          mul_le_mul_of_nonneg_right hPowLe (by positivity)
    _ = (M_reader * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * M_readInv)) * B_T := by ring

/-- **Multi-Chart Depth-0 Linear Algebraic Solver & Positive Zero-Mean Offset (`manifold_depth0_solve_pack`)**:
Constructs `(Φ₀, Solve_lin, s_base, M_base)` on `symTensorSubmodule n M` with:
- Exact additivity of `Φ₀` and `(Solve_lin _).1`,
- Exact algebraic cancellation `L_mean M_base + Φ₀ s_base = 0` and
  `∀ T, SmoothT T → T = L_mean (Solve_lin T).2 + Φ₀ (Solve_lin T).1`,
- Explicit placed `QuarticMeanField`s + `NormalMeanChart`s + `WeightedJetBound` signed-form forcing
  bounds on EVERY room `i` for BOTH `M_base` and `(Solve_lin T).2`,
- Strict positivity floor `1 ≤ s_base i a x + (Solve_lin T_demand).1 i a x` everywhere on `O i`! -/
theorem manifold_depth0_solve_pack
    (site : MixedPhysicalSite Reg «ι» n M)
    (owner : R_idx → «ι») (count : R_idx → ℕ) (d_ker : ℕ)
    (O : R_idx → Set X) (opO : ∀ i, IsOpen (O i))
    (hOobs : ∀ i, O i ⊆ site.obs (owner i))
    (guard : R_idx → X → ℝ) (B_g : ℝ) (hBg0 : 0 ≤ B_g)
    (hgSm : ∀ i, ContDiff ℝ ∞ (guard i))
    (hgSupp : ∀ i, tsupport (guard i) ⊆ O i)
    (hgWin : ∀ i, closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆ site.window (owner i))
    (partSq : R_idx → M → ℝ) (B_p : ℝ) (hBp0 : 0 ≤ B_p)
    (hpSum : ∀ x : M, ∑ i : R_idx, partSq i x = 1)
    (hpIcc : ∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1)
    (hpSm : ∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (owner i)).symm x)) (O i))
    (hpInGuard : ∀ i, ∀ x ∈ O i, partSq i ((site.chart (owner i)).symm x) ≠ 0 → guard i x = 1)
    (hpOff : ∀ i (y : M), y ∉ (site.chart (owner i)).symm '' tsupport (guard i) → partSq i y = 0)
    (rank : R_idx → ℕ)
    (D_at : ∀ i, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
    (hDdom : ∀ i, (D_at i).domain = O i)
    (hDsupp : ∀ i, (D_at i).support = tsupport (guard i))
    (raw : ∀ i, X → RoomCfg (StrongDual ℝ S₀) (count i) d_ker)
    (hRawCol : ∀ i a, ContDiffOn ℝ ∞ (fun x => (raw i x).1 a) (O i))
    (hKerAnn : ∀ i, ∀ x ∈ O i, ∀ w : StrongDual ℝ S₀, (raw i x).2 w = 0 →
      ∀ q ∈ ((D_at i).row x).ker, w q = 0)
    (w : Pos) (J_max : ℕ)
    (hgJet : ∀ i, WeightedJetBound J_max w (O i) (guard i) B_g)
    (hpJet : ∀ i, WeightedJetBound J_max w (O i) (fun x => partSq i ((site.chart (owner i)).symm x)) B_p)
    (C_wt C_gram C_off C_resp : ℝ) (hCwt : 0 ≤ C_wt) (hCgram : 0 ≤ C_gram) (hCoff : 0 ≤ C_off) (hCresp : 0 ≤ C_resp)
    (hRawWt : ∀ i a, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw i x) a) (O i) ∧
      WeightedJetBound J_max w (O i) (fun x => roomPosWeight (raw i x) a) C_wt)
    (hRawGram : ∀ i a, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw i x) a) (O i) ∧
      WeightedJetBound J_max w (O i) (fun x => roomGramMap (raw i x) a) C_gram)
    (hRawOff : ∀ i, ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw i x)) (O i) ∧
      WeightedJetBound J_max w (O i) (fun x => roomOffsetMean (raw i x)) C_off)
    (hRawResp : ∀ i, ContDiffOn ℝ ∞ (fun x => roomRespMean (raw i x)) (O i) ∧
      WeightedJetBound J_max w (O i) (fun x => roomRespMean (raw i x)) C_resp)
    (hRawProj : ∀ i, ∀ x ∈ O i, (raw i x).2 (roomOffsetMean (raw i x)) = 0 ∧
      ∀ H : StrongDual ℝ S₀, (raw i x).2 (roomRespMean (raw i x) H) = 0)
    (M_reader M_readInv : ℝ) (hMread : 0 ≤ M_reader) (hMreadInv : 0 ≤ M_readInv)
    (hReaderBd : ∀ i, ‖normalMeanStressReader (D_at i).stress‖ ≤ M_reader)
    (hReadInvBd : ∀ i, ‖integerFeedbackStressRead (D_at i).stress‖ ≤ M_readInv)
    (C_scale : ℝ) (hCscale : 0 ≤ C_scale)
    (T_demand : symTensorSubmodule n M) (B_demand : ℝ) (hBdem : 0 ≤ B_demand)
    (hTdBound0 : ∀ b, WeightedJetBound 0 w (site.obs b) (chartTensorField (site.chart b) T_demand.val) B_demand)
    (hFloorRaw : ∀ i, ∀ x ∈ O i, ∀ a : Fin (count i), ∀ m_sq : ℝ, 0 ≤ m_sq → m_sq ≤ 1 →
      ∀ H : StrongDual ℝ S₀, ‖H‖ ≤ M_readInv * B_demand →
        1 ≤ C_scale * roomPosWeight (raw i x) a + m_sq * roomGramMap (raw i x) a H) :
    let hGSm : ContMDiff IM IY ∞ site.G := site_smooth_G site
    let SmoothT : symTensorSubmodule n M → Prop := fun T =>
      ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T.val) (site.chart b).target
    let Bound : ℕ → ℝ → symTensorSubmodule n M → Prop := fun j B T =>
      ∀ b : «ι», WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) T.val) B
    let Φ₀_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X := fun i s_i x =>
      (guard i x ^ 2) • ∑ a : Fin (count i), s_i a x • normalMeanStressReader (D_at i).stress ((raw i x).1 a)
    let Φ₀ : (∀ i : R_idx, Fin (count i) → X → ℝ) → symTensorSubmodule n M := fun s =>
      ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) (fun x u v => by
        dsimp only [Φ₀_chart]
        simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        change (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)) =
               (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X v u))
        rw [symmetricSquareProduct_comm X u v])
    let L_mean := symLinearStrain (R_idx := R_idx) site.slope site.G hGSm
    let s_base : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x => C_scale * roomPosWeight (raw i x) a
    let C_S : ℝ := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv
    let B_force_base : ℝ := M_reader * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
    let B_force_step : ℝ := M_reader * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * M_readInv)
    ∃ (Solve_lin : symTensorSubmodule n M → (∀ i : R_idx, Fin (count i) → X → ℝ) × smoothMeanSubmodule n M R_idx)
      (V_base : R_idx → QuarticMeanField n M)
      (H_base : ∀ i : R_idx, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
      (V_solve : ∀ T : symTensorSubmodule n M, SmoothT T → R_idx → QuarticMeanField n M)
      (H_solve : ∀ T : symTensorSubmodule n M, SmoothT T →
        ∀ i : R_idx, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope),
      let M_base : smoothMeanSubmodule n M R_idx := ⟨fun i => (V_base i).field, fun i => (V_base i).smooth⟩
      -- Additivity of `Φ₀` and `(Solve_lin _).1`
      (∀ s₁ s₂, Φ₀ (fun i a x => s₁ i a x + s₂ i a x) = Φ₀ s₁ + Φ₀ s₂) ∧
      (Φ₀ (fun _ _ _ => 0) = 0) ∧
      (∀ T₁ T₂ i a x, (Solve_lin (T₁ - T₂)).1 i a x = (Solve_lin T₁).1 i a x - (Solve_lin T₂).1 i a x) ∧
      -- Exact depth-0 algebraic identities
      (L_mean M_base + Φ₀ s_base = 0) ∧
      (∀ T (hSm : SmoothT T), (Solve_lin T).2 = ⟨fun i => (V_solve T hSm i).field, fun i => (V_solve T hSm i).smooth⟩) ∧
      (∀ T, SmoothT T → T = L_mean (Solve_lin T).2 + Φ₀ (Solve_lin T).1) ∧
      -- Smoothness, jet bounds & positivity floor
      (∀ i a, ContDiffOn ℝ ∞ (s_base i a) (O i) ∧ WeightedJetBound J_max w (O i) (s_base i a) (C_scale * C_wt)) ∧
      (∀ T, SmoothT T → ∀ i a, ContDiffOn ℝ ∞ ((Solve_lin T).1 i a) (O i)) ∧
      (∀ j ≤ J_max, ∀ T (B_T : ℝ), 0 ≤ B_T → SmoothT T → Bound j B_T T →
        ∀ i a, WeightedJetBound j w (O i) ((Solve_lin T).1 i a) (C_S * B_T)) ∧
      (∀ i a, ∀ x ∈ O i, 1 ≤ s_base i a x + (Solve_lin T_demand).1 i a x) ∧
      -- Placed normal-mean charts & signed-form forcing bounds for `M_base`
      (∀ i, (H_base i).domain = O i ∧ (H_base i).support = tsupport (guard i) ∧
        (H_base i).stress = (D_at i).stress ∧ (H_base i).row = (D_at i).row ∧
        (H_base i).frame = (D_at i).frame ∧ (H_base i).metric = (D_at i).metric ∧
        tsupport (V_base i).field ⊆ (site.chart (owner i)).symm '' tsupport (guard i) ∧
        (∀ z ∈ O i, (V_base i).field ∘ ((site.chart (owner i)).symm : X → M) =ᶠ[𝓝 z] (H_base i).position) ∧
        (∀ z ∈ O i, ∀ q ∈ ((H_base i).row z).ker, (H_base i).forcing z q = 0) ∧
        WeightedJetBound J_max w (O i) (RealizedNormalMean.signedForm (H_base i)) B_force_base) ∧
      -- Placed normal-mean charts & signed-form forcing bounds for `(Solve_lin T).2`
      (∀ T (hSm : SmoothT T) (i : R_idx),
        (H_solve T hSm i).domain = O i ∧ (H_solve T hSm i).support = tsupport (guard i) ∧
        (H_solve T hSm i).stress = (D_at i).stress ∧ (H_solve T hSm i).row = (D_at i).row ∧
        (H_solve T hSm i).frame = (D_at i).frame ∧ (H_solve T hSm i).metric = (D_at i).metric ∧
        tsupport (V_solve T hSm i).field ⊆ (site.chart (owner i)).symm '' tsupport (guard i) ∧
        (∀ z ∈ O i, (V_solve T hSm i).field ∘ ((site.chart (owner i)).symm : X → M) =ᶠ[𝓝 z] (H_solve T hSm i).position) ∧
        (∀ z ∈ O i, ∀ q ∈ ((H_solve T hSm i).row z).ker, (H_solve T hSm i).forcing z q = 0) ∧
        ∀ j ≤ J_max, ∀ (B_T : ℝ), 0 ≤ B_T → Bound j B_T T →
          WeightedJetBound j w (O i) (RealizedNormalMean.signedForm (H_solve T hSm i)) (B_force_step * B_T)) := by
  classical
  intro hGSm SmoothT Bound Φ₀_chart Φ₀ L_mean s_base C_S B_force_base B_force_step
  have hChartAtlas (i : R_idx) : site.chart (owner i) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) _ _
  have hOtgt (i : R_idx) : O i ⊆ (site.chart (owner i)).target := fun x hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (owner i))
      (site.center (owner i)) site.scale (hOobs i hx)
  -- Common `Φ₀_chart` smoothness on `(site.chart (owner i)).target` and support inside `tsupport (guard i)`
  have hΦ₀_supp (i : R_idx) (s_i : Fin (count i) → X → ℝ) : tsupport (Φ₀_chart i s_i) ⊆ tsupport (guard i) := by
    refine closure_minimal ?_ (isClosed_tsupport (guard i))
    intro x hx; by_contra hNot; apply hx
    have hZ : guard i x = 0 := image_eq_zero_of_notMem_tsupport hNot
    dsimp only [Φ₀_chart]; simp [hZ]
  have hΦ₀_sm (i : R_idx) (s_i : Fin (count i) → X → ℝ) (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) :
      ContDiffOn ℝ ∞ (Φ₀_chart i s_i) (site.chart (owner i)).target := by
    intro x _
    by_cases hxO : x ∈ O i
    · have hOn : ContDiffOn ℝ ∞ (Φ₀_chart i s_i) (O i) :=
        ((hgSm i).contDiffOn.pow 2).smul
          (ContDiffOn.sum fun a _ =>
            (hs a).smul ((normalMeanStressReader (D_at i).stress).contDiff.comp_contDiffOn (hRawCol i a)))
      exact (hOn.contDiffAt ((opO i).mem_nhds hxO)).contDiffWithinAt
    · have hxOff : x ∉ tsupport (guard i) := fun h => hxO (hgSupp i h)
      have hZ : Φ₀_chart i s_i =ᶠ[𝓝 x] (fun _ : X => (0 : ChartForm X)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxOff] with y hy
        dsimp only [Φ₀_chart]; simp [hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hZ).contDiffWithinAt
  -- Additivity and zero of `Φ₀`
  have hΦ_add (s₁ s₂ : ∀ i : R_idx, Fin (count i) → X → ℝ) :
      Φ₀ (fun i a x => s₁ i a x + s₂ i a x) = Φ₀ s₁ + Φ₀ s₂ := by
    dsimp only [Φ₀]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← symRoomChartFormLift_add]
    congr 1; funext x; dsimp only [Φ₀_chart]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_; rw [add_smul]
  have hΦ_zero : Φ₀ (fun _ _ _ => 0) = 0 := by
    dsimp only [Φ₀]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hZ : Φ₀_chart i (fun _ _ => 0) = fun _ => 0 := by
      funext x; dsimp only [Φ₀_chart]; simp
    rw [← symRoomChartFormLift_zero (site.chart (owner i))]; congr 1
  -- Build placed base means `V_base i` and charts `H_base i`
  have hBaseCutSm (i : R_idx) : ContDiffOn ℝ ∞ (fun x => C_scale * guard i x ^ 2) (D_at i).domain :=
    contDiffOn_const.mul ((hgSm i).contDiffOn.pow 2)
  have hBaseCutOff (i : R_idx) (z : X) (_ : z ∈ (D_at i).domain) (hOff : z ∉ (D_at i).support) :
      C_scale * guard i z ^ 2 = 0 := by
    rw [hDsupp i] at hOff; rw [image_eq_zero_of_notMem_tsupport hOff]; ring
  let H_base (i : R_idx) : NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope :=
    (D_at i).withPrimaryDifference (fun x => roomOffsetMean (raw i x)) (fun x => C_scale * guard i x ^ 2)
      ((hDdom i).symm ▸ (hRawOff i).1) (hBaseCutSm i) (hBaseCutOff i)
  have hBasePlaced (i : R_idx) :=
    exists_placed_normalMean_of_annihilates (D_at i) (hChartAtlas i) hGSm site.slope_ne
      (fun x => roomOffsetMean (raw i x)) (fun x => C_scale * guard i x ^ 2)
      ((hDdom i).symm ▸ (hRawOff i).1) (hBaseCutSm i) (hBaseCutOff i)
      (fun z hz q hq => hKerAnn i z ((hDdom i) ▸ hz) _ (hRawProj i z ((hDdom i) ▸ hz)).1 q hq)
  choose V_base hVbSupp hVbGerm _hVbRead hVbStrain _ using hBasePlaced
  let M_base : smoothMeanSubmodule n M R_idx := ⟨fun i => (V_base i).field, fun i => (V_base i).smooth⟩
  have hBaseCancel : L_mean M_base + Φ₀ s_base = 0 :=
    depth0_base_cancel site owner count d_ker O hOobs guard hgSupp hgWin rank D_at hDdom hDsupp
      raw C_scale V_base hVbSupp hVbStrain
      (fun i => hΦ₀_sm i (s_base i) (fun a => contDiffOn_const.mul (hRawWt i a).1))
      (fun i => hΦ₀_supp i (s_base i))
  have hBaseForcingJet (i : R_idx) :
      WeightedJetBound J_max w (O i) (RealizedNormalMean.signedForm (H_base i)) B_force_base :=
    depth0_base_forcing_jet (opO i) (guard i) B_g (hgSm i) (D_at i) (raw i) w J_max (hgJet i)
      C_off hCoff (hRawOff i) M_reader (hReaderBd i) C_scale hCscale (H_base i) (fun _ _ => rfl)
  -- Define `s_of T` (linear for ALL `T : symTensorSubmodule n M`) and placed `V_solve T hSm`
  let H_of (T : symTensorSubmodule n M) (i : R_idx) (x : X) : StrongDual ℝ S₀ :=
    integerFeedbackStressRead (D_at i).stress (chartTensorField (site.chart (owner i)) T.val x)
  let s_of (T : symTensorSubmodule n M) (i : R_idx) (a : Fin (count i)) (x : X) : ℝ :=
    partSq i ((site.chart (owner i)).symm x) * roomGramMap (raw i x) a (H_of T i x)
  have hs_sub (T₁ T₂ : symTensorSubmodule n M) (i : R_idx) (a : Fin (count i)) (x : X) :
      s_of (T₁ - T₂) i a x = s_of T₁ i a x - s_of T₂ i a x := by
    dsimp only [s_of, H_of]
    change partSq i ((site.chart (owner i)).symm x) *
      roomGramMap (raw i x) a (integerFeedbackStressRead (D_at i).stress
        (chartTensorField (site.chart (owner i)) (T₁.val - T₂.val) x)) = _
    rw [chartTensorField_sub, Pi.sub_apply, map_sub, map_sub, mul_sub]
  have hPartOff (i : R_idx) (z : X) (hz : z ∈ (D_at i).domain) (hOff : z ∉ (D_at i).support) :
      partSq i ((site.chart (owner i)).symm z) = 0 := by
    rw [hDdom i] at hz; rw [hDsupp i] at hOff
    by_contra hne
    have hg1 := hpInGuard i z hz hne
    exact hOff (subset_tsupport (guard i) (by simp only [Function.mem_support, hg1, ne_eq, one_ne_zero, not_false_eq_true]))
  have hHsm (T : symTensorSubmodule n M) (hSm : SmoothT T) (i : R_idx) :
      ContDiffOn ℝ ∞ (H_of T i) (O i) :=
    (integerFeedbackStressRead (D_at i).stress).contDiff.comp_contDiffOn ((hSm (owner i)).mono (hOtgt i))
  have hWsm (T : symTensorSubmodule n M) (hSm : SmoothT T) (i : R_idx) :
      ContDiffOn ℝ ∞ (fun x => roomRespMean (raw i x) (H_of T i x)) (O i) :=
    (hRawResp i).1.clm_apply (hHsm T hSm i)
  let H_solve (T : symTensorSubmodule n M) (hSm : SmoothT T) (i : R_idx) :
      NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope :=
    (D_at i).withPrimaryDifference (fun x => roomRespMean (raw i x) (H_of T i x))
      (fun x => partSq i ((site.chart (owner i)).symm x))
      ((hDdom i).symm ▸ hWsm T hSm i) ((hDdom i).symm ▸ hpSm i) (hPartOff i)
  have hSolvePlaced (T : symTensorSubmodule n M) (hSm : SmoothT T) (i : R_idx) :=
    exists_placed_normalMean_of_annihilates (D_at i) (hChartAtlas i) hGSm site.slope_ne
      (fun x => roomRespMean (raw i x) (H_of T i x))
      (fun x => partSq i ((site.chart (owner i)).symm x))
      ((hDdom i).symm ▸ hWsm T hSm i) ((hDdom i).symm ▸ hpSm i) (hPartOff i)
      (fun z hz q hq => hKerAnn i z ((hDdom i) ▸ hz) _ ((hRawProj i z ((hDdom i) ▸ hz)).2 (H_of T i z)) q hq)
  choose V_solve hVsSupp hVsGerm _hVsRead hVsStrain _ using hSolvePlaced
  let Solve_lin : symTensorSubmodule n M →
      (∀ i : R_idx, Fin (count i) → X → ℝ) × smoothMeanSubmodule n M R_idx := fun T =>
    (s_of T, if hSm : SmoothT T then ⟨fun i => (V_solve T hSm i).field, fun i => (V_solve T hSm i).smooth⟩ else 0)
  have hSolve2 (T : symTensorSubmodule n M) (hSm : SmoothT T) :
      (Solve_lin T).2 = ⟨fun i => (V_solve T hSm i).field, fun i => (V_solve T hSm i).smooth⟩ := by
    simp only [Solve_lin, hSm, ↓reduceDIte]
  have hExact (T : symTensorSubmodule n M) (hSm : SmoothT T) :
      T = L_mean (Solve_lin T).2 + Φ₀ (Solve_lin T).1 := by
    rw [hSolve2 T hSm]
    exact depth0_solve_exact site owner count d_ker O hOobs guard hgSupp hgWin partSq hpSum hpInGuard hpOff
      rank D_at hDdom hDsupp raw T (V_solve T hSm) (hVsSupp T hSm) (hVsStrain T hSm)
      (fun i => hΦ₀_sm i (s_of T i) (fun a => (hpSm i).mul ((hRawGram i a).1.clm_apply (hHsm T hSm i))))
      (fun i => hΦ₀_supp i (s_of T i))
  have hsBaseJet (i : R_idx) (a : Fin (count i)) :
      ContDiffOn ℝ ∞ (s_base i a) (O i) ∧ WeightedJetBound J_max w (O i) (s_base i a) (C_scale * C_wt) := by
    have hFJ := ForcingJet.scale (opO i) Subset.rfl C_scale
      (⟨(hRawWt i a).1, (hRawWt i a).1.of_le (by simp), (hRawWt i a).2⟩ :
        ForcingJet J_max w (O i) (O i) (fun x => roomPosWeight (raw i x) a) C_wt)
    rw [abs_of_nonneg hCscale] at hFJ
    exact ⟨hFJ.smooth, hFJ.budget.2⟩
  have hHjet (j : ℕ) (T : symTensorSubmodule n M) (B_T : ℝ) (hBT : 0 ≤ B_T)
      (hSm : SmoothT T) (hBd : Bound j B_T T) (i : R_idx) :
      ForcingJet j w (O i) (O i) (H_of T i) (M_readInv * B_T) := by
    have hTFJ : ForcingJet j w (O i) (O i) (chartTensorField (site.chart (owner i)) T.val) B_T :=
      ⟨(hSm (owner i)).mono (hOtgt i), ((hSm (owner i)).mono (hOtgt i)).of_le (by simp),
        hBT, fun k hk x hx => (hBd (owner i)).2 k hk x (hOobs i hx)⟩
    exact (ForcingJet.linear (opO i) Subset.rfl (integerFeedbackStressRead (D_at i).stress) hTFJ).increase
      (mul_le_mul_of_nonneg_right (hReadInvBd i) hBT)
  have hSolveJet (j : ℕ) (hj : j ≤ J_max) (T : symTensorSubmodule n M) (B_T : ℝ) (hBT : 0 ≤ B_T)
      (hSm : SmoothT T) (hBd : Bound j B_T T) (i : R_idx) (a : Fin (count i)) :
      WeightedJetBound j w (O i) (s_of T i a) (C_S * B_T) :=
    depth0_solve_scalar_jet (opO i) w J_max j hj B_p hBp0 (hpSm i) (hpJet i) C_gram hCgram
      (hRawGram i a).1 (hRawGram i a).2 hMreadInv hBT (hHjet j T B_T hBT hSm hBd i)
  have hSolveForcingJet (T : symTensorSubmodule n M) (hSm : SmoothT T) (i : R_idx)
      (j : ℕ) (hj : j ≤ J_max) (B_T : ℝ) (hBT : 0 ≤ B_T) (hBd : Bound j B_T T) :
      WeightedJetBound j w (O i) (RealizedNormalMean.signedForm (H_solve T hSm i)) (B_force_step * B_T) :=
    depth0_solve_forcing_jet (opO i) w J_max j hj (D_at i) B_p hBp0 (hpSm i) (hpJet i) C_resp hCresp
      (hRawResp i).1 (hRawResp i).2 hMread hMreadInv hBT (hReaderBd i) (hHjet j T B_T hBT hSm hBd i)
      (H_solve T hSm i) (fun _ _ => rfl)
  have hFloor (i : R_idx) (a : Fin (count i)) (x : X) (hx : x ∈ O i) :
      1 ≤ s_base i a x + (Solve_lin T_demand).1 i a x := by
    have hNormT : ‖chartTensorField (site.chart (owner i)) T_demand.val x‖ ≤ B_demand := by
      have h0 := (hTdBound0 (owner i)).2 0 le_rfl x (hOobs i hx)
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0
    have hNormH : ‖H_of T_demand i x‖ ≤ M_readInv * B_demand :=
      ((integerFeedbackStressRead (D_at i).stress).le_opNorm _).trans
        (mul_le_mul (hReadInvBd i) hNormT (norm_nonneg _) hMreadInv)
    have hpB := hpIcc i ((site.chart (owner i)).symm x)
    exact hFloorRaw i x hx a _ hpB.1 hpB.2 (H_of T_demand i x) hNormH
  refine ⟨Solve_lin, V_base, H_base, V_solve, H_solve,
    hΦ_add, hΦ_zero, hs_sub, hBaseCancel, hSolve2, hExact, hsBaseJet,
    fun T hSm i a => (hpSm i).mul ((hRawGram i a).1.clm_apply (hHsm T hSm i)),
    hSolveJet, hFloor, ?_, ?_⟩
  · intro i
    exact ⟨hDdom i, hDsupp i, rfl, rfl, rfl, rfl, hDsupp i ▸ hVbSupp i,
      fun z hz => hVbGerm i z ((hDdom i).symm ▸ hz),
      fun z hz q hq => by
        change -(C_scale * guard i z ^ 2 * roomOffsetMean (raw i z) q) = 0
        rw [hKerAnn i z hz _ (hRawProj i z hz).1 q hq, mul_zero, neg_zero],
      hBaseForcingJet i⟩
  · intro T hSm i
    exact ⟨hDdom i, hDsupp i, rfl, rfl, rfl, rfl, hDsupp i ▸ hVsSupp T hSm i,
      fun z hz => hVsGerm T hSm i z ((hDdom i).symm ▸ hz),
      fun z hz q hq => by
        change -(partSq i ((site.chart (owner i)).symm z) * roomRespMean (raw i z) (H_of T i z) q) = 0
        rw [hKerAnn i z hz _ ((hRawProj i z hz).2 (H_of T i z)) q hq, mul_zero, neg_zero],
      hSolveForcingJet T hSm i⟩

end SymTensorSubAndDepth0

/-! ## Section 3: Continuum Transport Operator & Guarded Multi-Chart Neumann Closure -/

section ManifoldTransportNeumann

variable {n : ℕ} {M «ι» R_idx : Type*} {S₀ : Type}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [Fintype R_idx]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Transfer `RealizedNormalMean.SourcePrices` between two `NormalMeanChart`s sharing the same
`domain` and `frame`, replacing only the `forcing` bound! -/
def sourcePrices_transfer_of_eq {k J : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {v : Pos} {D₁ D₂ : NormalMeanChart S₀ k F e σ}
    (hDom : D₁.domain = D₂.domain) (hFrame : D₁.frame = D₂.frame)
    (c : RealizedNormalMean.SourcePrices D₁ J v) {B_f : ℝ}
    (hForce : WeightedJetBound (J + 1) v D₂.domain (RealizedNormalMean.signedForm D₂) B_f) :
    RealizedNormalMean.SourcePrices D₂ J v where
  upper := c.upper
  lower := c.lower
  forcing := B_f
  frame := c.frame
  row := c.row
  positive := c.positive
  classBound := by
    have h1 := c.classBound
    rw [hDom, hFrame] at h1
    exact h1
  rowJets := by
    have h1 := c.rowJets
    rw [hDom, hFrame] at h1
    exact h1
  forcingJets := hForce
  frameJets := by
    have h1 := c.frameJets
    rw [hDom, hFrame] at h1
    exact h1

private theorem transport_neumann_R_cont_jet
    (site : MixedPhysicalSite Reg «ι» n M)
    (owner : R_idx → «ι») (count : R_idx → ℕ)
    (guard : R_idx → X → ℝ)
    (hgWin : ∀ i, closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆ site.window (owner i))
    (Φ₀_chart Φ_cut_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X)
    (hΦ₀Symm : ∀ i s_i x u v, Φ₀_chart i s_i x u v = Φ₀_chart i s_i x v u)
    (hΦcutSymm : ∀ i s_i x u v, Φ_cut_chart i s_i x u v = Φ_cut_chart i s_i x v u)
    (Q_cut : R_idx → Set X)
    (hQwin : ∀ i, closure ((site.chart (owner i)).symm '' Q_cut i) ⊆ site.window (owner i))
    (s : ∀ i : R_idx, Fin (count i) → X → ℝ)
    (hΦ₀Sm : ∀ i, ContDiffOn ℝ ∞ (Φ₀_chart i (s i)) (site.chart (owner i)).target)
    (hΦ₀Supp : ∀ i, tsupport (Φ₀_chart i (s i)) ⊆ tsupport (guard i))
    (hΦcutSm : ∀ i, ContDiffOn ℝ ∞ (Φ_cut_chart i (s i)) (site.chart (owner i)).target)
    (hΦcutSupp : ∀ i, tsupport (Φ_cut_chart i (s i)) ⊆ Q_cut i)
    (w : Pos) (j : ℕ) (C_room θ B_s : ℝ) (hCroom : 0 ≤ C_room) (hθ : 0 ≤ θ) (hBs : 0 ≤ B_s)
    (hDiff : ∀ i, WeightedJetBound j w (site.chart (owner i)).target
      (fun x => Φ_cut_chart i (s i) x - Φ₀_chart i (s i) x) (C_room * θ * B_s))
    (C_ov : ℝ) (hCov : 0 ≤ C_ov)
    (hOverlapPrice : ∀ (src b : «ι») (T : Tensor),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart src) T) (site.chart src).target →
      closure {x : M | T x ≠ 0} ⊆ site.window src →
      ∀ (L : ℝ), WeightedJetBound j w (site.chart src).target (chartTensorField (site.chart src) T) L →
      WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L))
    (overlap_cut : ℕ)
    (hOverlapCut : ∀ x : M,
      (Finset.univ.filter (fun i : R_idx =>
        x ∈ closure ((site.chart (owner i)).symm '' (Q_cut i ∪ tsupport (guard i))))).card ≤ overlap_cut) :
    let Φ_cut_s : symTensorSubmodule n M :=
      ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ_cut_chart i (s i)) (hΦcutSymm i (s i))
    let Φ₀_s : symTensorSubmodule n M :=
      ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) (hΦ₀Symm i (s i))
    ∀ b : «ι», WeightedJetBound j w (site.obs b)
      (chartTensorField (site.chart b) (Φ_cut_s - Φ₀_s).val)
      (((overlap_cut : ℝ) * C_ov * C_room) * θ * B_s) := by
  classical
  intro Φ_cut_s Φ₀_s
  have hChartAtlas (i : R_idx) : site.chart (owner i) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) _ _
  let W_diff (i : R_idx) : X → ChartForm X := fun x => Φ_cut_chart i (s i) x - Φ₀_chart i (s i) x
  let T_diff (i : R_idx) : Tensor := room_chartForm_lift_tensorSection (site.chart (owner i)) (W_diff i)
  let S_diff (i : R_idx) : Set M := closure ((site.chart (owner i)).symm '' (Q_cut i ∪ tsupport (guard i)))
  have hSwin (i : R_idx) : S_diff i ⊆ site.window (owner i) := by
    dsimp only [S_diff]; rw [Set.image_union, closure_union]
    exact Set.union_subset (hQwin i) (hgWin i)
  have hWsupp (i : R_idx) : tsupport (W_diff i) ⊆ Q_cut i ∪ tsupport (guard i) := by
    refine (closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
      (Set.union_subset_union (hΦcutSupp i) (hΦ₀Supp i))
    intro x hx; by_contra hNot; apply hx
    have h1 : Φ_cut_chart i (s i) x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (Or.inl h))
    have h2 : Φ₀_chart i (s i) x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (Or.inr h))
    dsimp only [W_diff]; rw [h1, h2, sub_self]
  have hWsm (i : R_idx) : ContDiffOn ℝ ∞ (W_diff i) (site.chart (owner i)).target :=
    (hΦcutSm i).sub (hΦ₀Sm i)
  have hTspec (i : R_idx) := room_chartForm_lift_tensorSection_spec (site.chart (owner i)) (hChartAtlas i)
    (W_diff i) (hWsm i) (hWsupp i) ((hSwin i).trans (site.inside (owner i)))
  have hTsm (i : R_idx) (b : «ι») :
      ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (T_diff i)) (site.chart b).target :=
    room_chartForm_lift_tensorSection_contDiffOn_any (site.chart (owner i)) (site.chart b)
      (hChartAtlas i) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _)
      (W_diff i) (hWsm i) (hWsupp i) ((hSwin i).trans (site.inside (owner i)))
  have hObsEach (i : R_idx) (b : «ι») :
      WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) (T_diff i)) (C_ov * (C_room * θ * B_s)) := by
    have hSrcJet : WeightedJetBound j w (site.chart (owner i)).target
        (chartTensorField (site.chart (owner i)) (T_diff i)) (C_room * θ * B_s) := by
      have hD := hDiff i
      refine ⟨hD.1, fun k hk z hz => ?_⟩
      have hEq : chartTensorField (site.chart (owner i)) (T_diff i) =ᶠ[𝓝 z] W_diff i :=
        Filter.eventually_of_mem ((site.chart (owner i)).open_target.mem_nhds hz) (hTspec i).2.2
      rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
      exact hD.2 k hk z hz
    exact hOverlapPrice (owner i) b (T_diff i) (hTspec i).2.1 ((hTspec i).1.trans (hSwin i))
      (C_room * θ * B_s) hSrcJet
  have hRval : (Φ_cut_s - Φ₀_s).val = ∑ i : R_idx, T_diff i := by
    have hVal1 : Φ_cut_s.val = ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ_cut_chart i (s i)) := by
      change ((∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ_cut_chart i (s i)) (hΦcutSymm i (s i)) : symTensorSubmodule n M) : Tensor) = _
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    have hVal2 : Φ₀_s.val = ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s i)) := by
      change ((∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) (hΦ₀Symm i (s i)) : symTensorSubmodule n M) : Tensor) = _
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    funext y; ext u v
    have hSum1 : Φ_cut_s.val y u v =
        ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ_cut_chart i (s i)) y u v := by
      rw [hVal1]; exact tensorSection_sum_apply Finset.univ _ y u v
    have hSum2 : Φ₀_s.val y u v =
        ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s i)) y u v := by
      rw [hVal2]; exact tensorSection_sum_apply Finset.univ _ y u v
    change Φ_cut_s.val y u v - Φ₀_s.val y u v = (∑ i : R_idx, T_diff i) y u v
    rw [hSum1, hSum2, tensorSection_sum_apply Finset.univ T_diff y u v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [T_diff, W_diff, room_chartForm_lift_tensorSection]
    split_ifs
    · rfl
    · change (0 : ℝ) - 0 = 0; ring
  have hTot := multiRoom_window_tensor_overlap_bound site T_diff S_diff
    (fun _ => isClosed_closure) (fun i => (hTspec i).1) hTsm j w
    C_ov (C_room * θ * B_s) hCov (by positivity) hObsEach overlap_cut hOverlapCut
  intro b
  rw [hRval]
  have hEqC : (overlap_cut : ℝ) * (C_ov * (C_room * θ * B_s)) = ((overlap_cut : ℝ) * C_ov * C_room) * θ * B_s := by ring
  rw [← hEqC]
  exact hTot b

/-- **Multi-Chart Guarded Transport Neumann Closure (`manifold_transport_neumann_closure`)**:
Wires `manifold_depth0_solve_pack` + any per-room symmetric additive continuum transport operator
`Φ_cut_chart` into `manifold_guarded_neumann_solve`, producing:
- Smooth positive densities `σ_tot ≥ 1 / 2` everywhere on `O i`,
- Smooth guard-factored amplitudes `amp i a x = guard i x * √(σ_tot i a x)` with `(J_out + 1)` jets,
- `(K + 1) × |R_idx|` placed normal-mean summands with uniform `NormalMeanChart`s and
  `RealizedNormalMean.SourcePrices` at order `J_out`,
- Global continuum Neumann residual `WeightedJetBound J_out w (site.obs b)` bounded by `q ^ K * B₀`
  on EVERY observer chart `site.obs b`! -/
theorem manifold_transport_neumann_closure
    (site : MixedPhysicalSite Reg «ι» n M)
    (owner : R_idx → «ι») (count : R_idx → ℕ) (d_ker : ℕ)
    (O : R_idx → Set X) (opO : ∀ i, IsOpen (O i)) (hOobs : ∀ i, O i ⊆ site.obs (owner i))
    (guard : R_idx → X → ℝ) (B_g : ℝ) (hBg0 : 0 ≤ B_g)
    (hgSm : ∀ i, ContDiff ℝ ∞ (guard i)) (hgSupp : ∀ i, tsupport (guard i) ⊆ O i)
    (hgWin : ∀ i, closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆ site.window (owner i))
    (partSq : R_idx → M → ℝ) (B_p : ℝ) (hBp0 : 0 ≤ B_p)
    (hpSum : ∀ x : M, ∑ i : R_idx, partSq i x = 1)
    (hpIcc : ∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1)
    (hpSm : ∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (owner i)).symm x)) (O i))
    (hpInGuard : ∀ i, ∀ x ∈ O i, partSq i ((site.chart (owner i)).symm x) ≠ 0 → guard i x = 1)
    (hpOff : ∀ i (y : M), y ∉ (site.chart (owner i)).symm '' tsupport (guard i) → partSq i y = 0)
    (rank : R_idx → ℕ)
    (D_at : ∀ i, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
    (hDdom : ∀ i, (D_at i).domain = O i) (hDsupp : ∀ i, (D_at i).support = tsupport (guard i))
    (raw : ∀ i, X → RoomCfg (StrongDual ℝ S₀) (count i) d_ker)
    (hRawCol : ∀ i a, ContDiffOn ℝ ∞ (fun x => (raw i x).1 a) (O i))
    (hKerAnn : ∀ i, ∀ x ∈ O i, ∀ w : StrongDual ℝ S₀, (raw i x).2 w = 0 →
      ∀ q ∈ ((D_at i).row x).ker, w q = 0)
    (w : Pos) (K J_out : ℕ) (hK : 1 ≤ K)
    (hgJet : ∀ i, WeightedJetBound (J_out + K + 1) w (O i) (guard i) B_g)
    (hpJet : ∀ i, WeightedJetBound (J_out + K + 1) w (O i) (fun x => partSq i ((site.chart (owner i)).symm x)) B_p)
    (C_wt C_gram C_off C_resp : ℝ) (hCwt : 0 ≤ C_wt) (hCgram : 0 ≤ C_gram) (hCoff : 0 ≤ C_off) (hCresp : 0 ≤ C_resp)
    (hRawWt : ∀ i a, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw i x) a) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomPosWeight (raw i x) a) C_wt)
    (hRawGram : ∀ i a, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw i x) a) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomGramMap (raw i x) a) C_gram)
    (hRawOff : ∀ i, ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw i x)) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomOffsetMean (raw i x)) C_off)
    (hRawResp : ∀ i, ContDiffOn ℝ ∞ (fun x => roomRespMean (raw i x)) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomRespMean (raw i x)) C_resp)
    (hRawProj : ∀ i, ∀ x ∈ O i, (raw i x).2 (roomOffsetMean (raw i x)) = 0 ∧
      ∀ H : StrongDual ℝ S₀, (raw i x).2 (roomRespMean (raw i x) H) = 0)
    (M_reader M_readInv : ℝ) (hMread : 0 ≤ M_reader) (hMreadInv : 0 ≤ M_readInv)
    (hReaderBd : ∀ i, ‖normalMeanStressReader (D_at i).stress‖ ≤ M_reader)
    (hReadInvBd : ∀ i, ‖integerFeedbackStressRead (D_at i).stress‖ ≤ M_readInv)
    (C_scale : ℝ) (hCscale : 0 ≤ C_scale)
    (T_demand : symTensorSubmodule n M) (B_demand : ℝ) (hBdem : 0 ≤ B_demand)
    (hTdSm : ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_demand.val) (site.chart b).target)
    (hTdJet : ∀ b : «ι», WeightedJetBound (J_out + K) w (site.obs b)
      (chartTensorField (site.chart b) T_demand.val) B_demand)
    (hFloorRaw : ∀ i, ∀ x ∈ O i, ∀ a : Fin (count i), ∀ m_sq : ℝ, 0 ≤ m_sq → m_sq ≤ 1 →
      ∀ H : StrongDual ℝ S₀, ‖H‖ ≤ M_readInv * B_demand →
        1 ≤ C_scale * roomPosWeight (raw i x) a + m_sq * roomGramMap (raw i x) a H)
    -- Per-room continuum transport operator `Φ_cut_chart`
    (Φ_cut_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X)
    (hΦcutSymm : ∀ i s_i x u v, Φ_cut_chart i s_i x u v = Φ_cut_chart i s_i x v u)
    (hΦcutAdd : ∀ i s₁ s₂,
      (∀ a, ContDiffOn ℝ ∞ (s₁ a) (O i)) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) (O i)) →
      ∀ x, Φ_cut_chart i (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart i s₁ x + Φ_cut_chart i s₂ x)
    (hΦcutZero : ∀ i x, Φ_cut_chart i (fun _ _ => 0) x = 0)
    (Q_cut : R_idx → Set X)
    (hQwin : ∀ i, closure ((site.chart (owner i)).symm '' Q_cut i) ⊆ site.window (owner i))
    (hΦcutSm : ∀ i s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) →
      ContDiffOn ℝ ∞ (Φ_cut_chart i s_i) (site.chart (owner i)).target)
    (hΦcutSupp : ∀ i s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) → tsupport (Φ_cut_chart i s_i) ⊆ Q_cut i)
    (C_room θ : ℝ) (hCroom : 0 ≤ C_room) (hθ : 0 ≤ θ)
    (hΦcutDiff : ∀ i, ∀ j ≤ J_out + K, ∀ (s_i : Fin (count i) → X → ℝ) (B_s : ℝ), 0 ≤ B_s →
      (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) → (∀ a, WeightedJetBound (j + 1) w (O i) (s_i a) B_s) →
      WeightedJetBound j w (site.chart (owner i)).target
        (fun x => Φ_cut_chart i s_i x -
          (guard i x ^ 2) • ∑ a : Fin (count i), s_i a x • normalMeanStressReader (D_at i).stress ((raw i x).1 a))
        (C_room * θ * B_s))
    -- Pure Stage-A overlap price and active overlap bound
    (C_ov : ℝ) (hCov : 0 ≤ C_ov)
    (hOverlapPrice_j : ∀ j ≤ J_out + K, ∀ (s b : «ι») (T : Tensor),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) T) (site.chart s).target →
      closure {x : M | T x ≠ 0} ⊆ site.window s →
      ∀ (L : ℝ), WeightedJetBound j w (site.chart s).target (chartTensorField (site.chart s) T) L →
      WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L))
    (overlap_cut : ℕ)
    (hOverlapCut : ∀ x : M,
      (Finset.univ.filter (fun i : R_idx =>
        x ∈ closure ((site.chart (owner i)).symm '' (Q_cut i ∪ tsupport (guard i))))).card ≤ overlap_cut)
    -- Contraction, positivity cap, and square-root jet price
    (hContr :
      let C_S := (2 : ℝ) ^ (2 * (J_out + K + 1)) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      C_R * C_S * θ ≤ 1 / 2)
    (hPosCap :
      let C_S := (2 : ℝ) ^ (2 * (J_out + K + 1)) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) ≤ 1 / 2)
    {C_sqrt : ℝ}
    (hSqrtPrice :
      let C_S := (2 : ℝ) ^ (2 * (J_out + K + 1)) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      ∀ i (σ : X → ℝ), ContDiffOn ℝ ∞ σ (O i) →
        WeightedJetBound (J_out + 1) w (O i) σ (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) →
        (∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ x) →
        ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) (O i) ∧
        WeightedJetBound (J_out + 1) w (O i) (fun x => Real.sqrt (σ x)) C_sqrt)
    -- Base geometric `SourcePrices` on each room chart `D_at i` (at order `J_out`, width `w`)
    (baseCost : ∀ i : R_idx, RealizedNormalMean.SourcePrices (D_at i) J_out w) :
    let J_max := J_out + K + 1
    let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv
    let C_R := (overlap_cut : ℝ) * C_ov * C_room
    let B_base := C_scale * C_wt
    let B₀ := B_demand + C_R * θ * B_base
    let q := C_R * C_S * θ
    let B_force_base := M_reader * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
    let B_force_step := M_reader * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * M_readInv)
    let B_force_max := max B_force_base (B_force_step * B₀)
    let Φ_cut : (∀ i : R_idx, Fin (count i) → X → ℝ) → symTensorSubmodule n M := fun s =>
      ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ_cut_chart i (s i)) (hΦcutSymm i (s i))
    ∃ (σ_tot amp : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (V_step : Fin (K + 1) → R_idx → QuarticMeanField n M)
      (D_step : ∀ (_m : Fin (K + 1)) (i : R_idx), NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
      (cost_step : ∀ (m : Fin (K + 1)) (i : R_idx), RealizedNormalMean.SourcePrices (D_step m i) J_out w),
      (∀ i a, ContDiffOn ℝ ∞ (σ_tot i a) (O i)) ∧
      (∀ i a, WeightedJetBound (J_out + 1) w (O i) (σ_tot i a) (B_base + 2 * C_S * B₀)) ∧
      (∀ i a, ContDiffOn ℝ ∞ (amp i a) (O i)) ∧
      (∀ i a, ∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ_tot i a x) ∧
      (∀ i a, ∀ x ∈ O i, amp i a x ^ 2 = guard i x ^ 2 * σ_tot i a x) ∧
      (∀ i a x, guard i x = 0 → amp i a x = 0) ∧
      (∀ i a, WeightedJetBound (J_out + 1) w (O i) (amp i a) ((2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt)) ∧
      (∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (Φ_cut σ_tot).val) (site.chart b).target) ∧
      (∀ m i, (D_step m i).domain = O i ∧ (D_step m i).support = tsupport (guard i) ∧
        tsupport (V_step m i).field ⊆ (site.chart (owner i)).symm '' tsupport (guard i) ∧
        (∀ z ∈ O i, (V_step m i).field ∘ ((site.chart (owner i)).symm : X → M) =ᶠ[𝓝 z] (D_step m i).position) ∧
        (∀ z ∈ O i, ∀ q' ∈ ((D_step m i).row z).ker, (D_step m i).forcing z q' = 0) ∧
        (cost_step m i).positionPrice (D_step m i) =
          2 ^ (J_out + 1) * (2 ^ (J_out + 1) * (baseCost i).frame * 1) *
            halfCoefficientJetBudget (J_out + 1) (baseCost i).lower
              (‖bilinearEntries n‖ * ∑ l, (baseCost i).row l) (‖bilinearEntries n‖ * B_force_max)) ∧
      (∀ b : «ι», WeightedJetBound J_out w (site.obs b)
        (chartTensorField (site.chart b)
          (T_demand.val - ((∑ m : Fin (K + 1), ∑ i : R_idx,
            linearStrain (I := IM) site.slope site.G (V_step m i).field) + (Φ_cut σ_tot).val)))
        (q ^ K * B₀)) := by
  classical
  intro J_max C_S C_R B_base B₀ q B_force_base B_force_step B_force_max Φ_cut
  have hGSm : ContMDiff IM IY ∞ site.G := site_smooth_G site
  have hChartAtlas (i : R_idx) : site.chart (owner i) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) _ _
  have hTdBound0 (b : «ι») :
      WeightedJetBound 0 w (site.obs b) (chartTensorField (site.chart b) T_demand.val) B_demand :=
    ⟨hBdem, fun k hk z hz => (hTdJet b).2 k (hk.trans (Nat.zero_le _)) z hz⟩
  obtain ⟨Solve_lin, V_base, H_base, V_solve, H_solve,
      hΦ_add, hΦ_zero, hSolve_sub, hBaseCancel, hSolve2, hExact,
      hsBase, hSolveSm, hSolveJet, hFloor, hHbaseSpec, hHsolveSpec⟩ :=
    manifold_depth0_solve_pack site owner count d_ker O opO hOobs
      guard B_g hBg0 hgSm hgSupp hgWin partSq B_p hBp0 hpSum hpIcc hpSm hpInGuard hpOff
      rank D_at hDdom hDsupp raw hRawCol hKerAnn w J_max hgJet hpJet
      C_wt C_gram C_off C_resp hCwt hCgram hCoff hCresp hRawWt hRawGram hRawOff hRawResp hRawProj
      M_reader M_readInv hMread hMreadInv hReaderBd hReadInvBd C_scale hCscale
      T_demand B_demand hBdem hTdBound0 hFloorRaw
  let Φ₀_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X := fun i s_i x =>
    (guard i x ^ 2) • ∑ a : Fin (count i), s_i a x • normalMeanStressReader (D_at i).stress ((raw i x).1 a)
  let Φ₀ : (∀ i : R_idx, Fin (count i) → X → ℝ) → symTensorSubmodule n M := fun s =>
    ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) (fun x u v => by
      dsimp only [Φ₀_chart]
      simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
      change (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)) =
             (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X v u))
      rw [symmetricSquareProduct_comm X u v])
  let R_cont : (∀ i : R_idx, Fin (count i) → X → ℝ) → symTensorSubmodule n M := fun s => Φ_cut s - Φ₀ s
  let SmoothT : symTensorSubmodule n M → Prop := fun T =>
    ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T.val) (site.chart b).target
  let BoundS : ℕ → ℝ → symTensorSubmodule n M → Prop := fun j B T =>
    SmoothT T ∧ ∀ b : «ι», WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) T.val) B
  have hΦcut_add (s₁ s₂ : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (hs₁ : ∀ i a, ContDiffOn ℝ ∞ (s₁ i a) (O i)) (hs₂ : ∀ i a, ContDiffOn ℝ ∞ (s₂ i a) (O i)) :
      Φ_cut (fun i a x => s₁ i a x + s₂ i a x) = Φ_cut s₁ + Φ_cut s₂ := by
    dsimp only [Φ_cut]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← symRoomChartFormLift_add]
    congr 1; funext x; exact hΦcutAdd i (s₁ i) (s₂ i) (hs₁ i) (hs₂ i) x
  have hΦcut_zero : Φ_cut (fun _ _ _ => 0) = 0 := by
    dsimp only [Φ_cut]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← symRoomChartFormLift_zero (site.chart (owner i))]
    congr 1; funext x; exact hΦcutZero i x
  have hR_add (s₁ s₂ : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (hs₁ : ∀ i a, ContDiffOn ℝ ∞ (s₁ i a) (O i)) (hs₂ : ∀ i a, ContDiffOn ℝ ∞ (s₂ i a) (O i)) :
      R_cont (fun i a x => s₁ i a x + s₂ i a x) = R_cont s₁ + R_cont s₂ := by
    dsimp only [R_cont]
    rw [hΦcut_add s₁ s₂ hs₁ hs₂, show Φ₀ (fun i a x => s₁ i a x + s₂ i a x) = Φ₀ s₁ + Φ₀ s₂ from hΦ_add s₁ s₂]
    abel
  have hR_zero : R_cont (fun _ _ _ => 0) = 0 := by
    dsimp only [R_cont]
    rw [hΦcut_zero, show Φ₀ (fun _ _ _ => 0) = 0 from hΦ_zero, sub_self]
  have hΦ₀_sm (i : R_idx) (s_i : Fin (count i) → X → ℝ) (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) :
      ContDiffOn ℝ ∞ (Φ₀_chart i s_i) (site.chart (owner i)).target := by
    intro x _
    by_cases hxO : x ∈ O i
    · have hOn : ContDiffOn ℝ ∞ (Φ₀_chart i s_i) (O i) :=
        ((hgSm i).contDiffOn.pow 2).smul
          (ContDiffOn.sum fun a _ =>
            (hs a).smul ((normalMeanStressReader (D_at i).stress).contDiff.comp_contDiffOn (hRawCol i a)))
      exact (hOn.contDiffAt ((opO i).mem_nhds hxO)).contDiffWithinAt
    · have hxOff : x ∉ tsupport (guard i) := fun h => hxO (hgSupp i h)
      have hZ : Φ₀_chart i s_i =ᶠ[𝓝 x] (fun _ : X => (0 : ChartForm X)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxOff] with y hy
        dsimp only [Φ₀_chart]; simp [hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hZ).contDiffWithinAt
  have hΦ₀_supp (i : R_idx) (s_i : Fin (count i) → X → ℝ) : tsupport (Φ₀_chart i s_i) ⊆ tsupport (guard i) := by
    refine closure_minimal ?_ (isClosed_tsupport (guard i))
    intro x hx; by_contra hNot; apply hx
    have hZ : guard i x = 0 := image_eq_zero_of_notMem_tsupport hNot
    dsimp only [Φ₀_chart]; simp [hZ]
  have hΦcut_globSm (s : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (hs : ∀ i a, ContDiffOn ℝ ∞ (s i a) (O i)) : SmoothT (Φ_cut s) := by
    intro b
    have hVal : (Φ_cut s).val = ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ_cut_chart i (s i)) := by
      change ((∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ_cut_chart i (s i)) (hΦcutSymm i (s i)) : symTensorSubmodule n M) : Tensor) = _
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hVal, chartTensorField_sum]
    have hEach (i : R_idx) : ContDiffOn ℝ ∞
        (chartTensorField (site.chart b) (room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ_cut_chart i (s i))))
        (site.chart b).target :=
      room_chartForm_lift_tensorSection_contDiffOn_any (site.chart (owner i)) (site.chart b)
        (hChartAtlas i) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _)
        (Φ_cut_chart i (s i)) (hΦcutSm i (s i) (hs i)) (hΦcutSupp i (s i) (hs i))
        ((hQwin i).trans (site.inside (owner i)))
    have hSumF : (∑ i : R_idx, chartTensorField (site.chart b)
        (room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ_cut_chart i (s i)))) =
        fun x => ∑ i : R_idx, chartTensorField (site.chart b)
          (room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ_cut_chart i (s i))) x := by
      funext x; simp [Finset.sum_apply]
    rw [hSumF]
    exact ContDiffOn.sum fun i _ => hEach i
  have hΦ₀_globSm (s : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (hs : ∀ i a, ContDiffOn ℝ ∞ (s i a) (O i)) : SmoothT (Φ₀ s) := by
    intro b
    have hVal : (Φ₀ s).val = ∑ i : R_idx, room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s i)) := by
      change ((∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ₀_chart i (s i)) _ : symTensorSubmodule n M) : Tensor) = _
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hVal, chartTensorField_sum]
    have hEach (i : R_idx) : ContDiffOn ℝ ∞
        (chartTensorField (site.chart b) (room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s i))))
        (site.chart b).target :=
      room_chartForm_lift_tensorSection_contDiffOn_any (site.chart (owner i)) (site.chart b)
        (hChartAtlas i) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _)
        (Φ₀_chart i (s i)) (hΦ₀_sm i (s i) (hs i)) (hΦ₀_supp i (s i))
        ((hgWin i).trans (site.inside (owner i)))
    have hSumF : (∑ i : R_idx, chartTensorField (site.chart b)
        (room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s i)))) =
        fun x => ∑ i : R_idx, chartTensorField (site.chart b)
          (room_chartForm_lift_tensorSection (site.chart (owner i)) (Φ₀_chart i (s i))) x := by
      funext x; simp [Finset.sum_apply]
    rw [hSumF]
    exact ContDiffOn.sum fun i _ => hEach i
  have hRSmooth (s : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (hs : ∀ i a, ContDiffOn ℝ ∞ (s i a) (O i)) : SmoothT (R_cont s) := fun b => by
    change ContDiffOn ℝ ∞ (chartTensorField (site.chart b) ((Φ_cut s).val - (Φ₀ s).val)) (site.chart b).target
    rw [chartTensorField_sub]
    exact (hΦcut_globSm s hs b).sub (hΦ₀_globSm s hs b)
  have hRJet (j : ℕ) (hj : j ≤ J_out + K) (s : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (B_s : ℝ) (hBs : 0 ≤ B_s) (hs : ∀ i a, ContDiffOn ℝ ∞ (s i a) (O i))
      (hsJet : ∀ i a, WeightedJetBound (j + 1) w (O i) (s i a) B_s) :
      BoundS j (C_R * θ * B_s) (R_cont s) :=
    ⟨hRSmooth s hs,
      transport_neumann_R_cont_jet site owner count guard hgWin Φ₀_chart Φ_cut_chart
        (fun i s_i x u v => by
          dsimp only [Φ₀_chart]; simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
          change (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X u v)) =
                 (raw i x).1 a ((D_at i).stress.symm (symmetricSquareProduct X v u))
          rw [symmetricSquareProduct_comm X u v])
        hΦcutSymm Q_cut hQwin s
        (fun i => hΦ₀_sm i (s i) (hs i)) (fun i => hΦ₀_supp i (s i))
        (fun i => hΦcutSm i (s i) (hs i)) (fun i => hΦcutSupp i (s i) (hs i))
        w j C_room θ B_s hCroom hθ hBs
        (fun i => hΦcutDiff i j hj (s i) B_s hBs (hs i) (hsJet i))
        C_ov hCov (hOverlapPrice_j j hj) overlap_cut hOverlapCut⟩
  -- Invoke `manifold_guarded_neumann_solve` with `BoundS`
  let M_base : smoothMeanSubmodule n M R_idx := ⟨fun i => (V_base i).field, fun i => (V_base i).smooth⟩
  let s_base : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x => C_scale * roomPosWeight (raw i x) a
  have hSmT_neg : ∀ {T : symTensorSubmodule n M}, SmoothT T → SmoothT (-T) := fun {T} hSm b => by
    change ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (-T.val)) (site.chart b).target
    rw [chartTensorField_neg]; exact (hSm b).neg
  have hSmT_add : ∀ {T₁ T₂ : symTensorSubmodule n M}, SmoothT T₁ → SmoothT T₂ → SmoothT (T₁ + T₂) :=
    fun {T₁ T₂} h1 h2 b => by
      change ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (T₁.val + T₂.val)) (site.chart b).target
      rw [chartTensorField_add]; exact (h1 b).add (h2 b)
  have hBoundS_mono_j : ∀ {j₁ j₂ : ℕ} {B : ℝ} {T : symTensorSubmodule n M},
      j₁ ≤ j₂ → BoundS j₂ B T → BoundS j₁ B T :=
    fun h12 hB => ⟨hB.1, fun b => ⟨(hB.2 b).1, fun k hk z hz => (hB.2 b).2 k (hk.trans h12) z hz⟩⟩
  have hBoundS_mono_B : ∀ {j : ℕ} {B₁ B₂ : ℝ} {T : symTensorSubmodule n M},
      B₁ ≤ B₂ → BoundS j B₁ T → BoundS j B₂ T :=
    fun h12 hB => ⟨hB.1, fun b => ⟨(hB.2 b).1.trans h12, fun k hk z hz => ((hB.2 b).2 k hk z hz).trans h12⟩⟩
  have hBoundS_neg : ∀ {j : ℕ} {B : ℝ} {T : symTensorSubmodule n M}, BoundS j B T → BoundS j B (-T) :=
    fun {j B T} hB => ⟨hSmT_neg hB.1, fun b => by
      change WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) (-T.val)) B
      rw [chartTensorField_neg]
      refine ⟨(hB.2 b).1, fun k hk z hz => ?_⟩
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact (hB.2 b).2 k hk z hz⟩
  have hBoundS_add : ∀ {j : ℕ} {B₁ B₂ : ℝ} {T₁ T₂ : symTensorSubmodule n M},
      BoundS j B₁ T₁ → BoundS j B₂ T₂ → BoundS j (B₁ + B₂) (T₁ + T₂) :=
    fun {j B₁ B₂ T₁ T₂} h1 h2 => ⟨hSmT_add h1.1 h2.1, fun b => by
      change WeightedJetBound j w (site.obs b) (chartTensorField (site.chart b) (T₁.val + T₂.val)) (B₁ + B₂)
      rw [chartTensorField_add]
      refine ⟨add_nonneg (h1.2 b).1 (h2.2 b).1, fun k hk z hz => ?_⟩
      have hzTgt : z ∈ (site.chart b).target :=
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
      have hAt1 : ContDiffAt ℝ k (chartTensorField (site.chart b) T₁.val) z :=
        ((h1.1 b).contDiffAt ((site.chart b).open_target.mem_nhds hzTgt)).of_le (by simp)
      have hAt2 : ContDiffAt ℝ k (chartTensorField (site.chart b) T₂.val) z :=
        ((h2.1 b).contDiffAt ((site.chart b).open_target.mem_nhds hzTgt)).of_le (by simp)
      rw [iteratedFDeriv_add_apply hAt1 hAt2]
      calc
        (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart b) T₁.val) z +
            iteratedFDeriv ℝ k (chartTensorField (site.chart b) T₂.val) z‖
            ≤ (w : ℝ) ^ k * (‖iteratedFDeriv ℝ k (chartTensorField (site.chart b) T₁.val) z‖ +
              ‖iteratedFDeriv ℝ k (chartTensorField (site.chart b) T₂.val) z‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le k)
        _ = (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart b) T₁.val) z‖ +
            (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart b) T₂.val) z‖ := by ring
        _ ≤ B₁ + B₂ := add_le_add ((h1.2 b).2 k hk z hz) ((h2.2 b).2 k hk z hz)⟩
  have hCS0 : 0 ≤ C_S := by dsimp only [C_S]; positivity
  have hCR0 : 0 ≤ C_R := by dsimp only [C_R]; positivity
  have hBbase0 : 0 ≤ B_base := by dsimp only [B_base]; positivity
  have hB₀0 : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hqLe1 : q ≤ 1 := hContr.trans (by norm_num)
  obtain ⟨T_step, σ_tot, amp, M_steps, hM0, hMsucc, hTstep, hσSm, hσJet, hAmpSm, hσPos, hAmpSq, hAmpZero, hAmpJet, hRes⟩ :=
    manifold_guarded_neumann_solve O opO w K J_out hK BoundS
      hBoundS_mono_j hBoundS_mono_B hBoundS_neg hBoundS_add
      SmoothT hSmT_neg hSmT_add
      guard B_g (fun i => (hgSm i).contDiffOn)
      (fun i => ⟨hBg0, fun j hj x hx => (hgJet i).2 j (by omega) x hx⟩)
      Solve_lin (symLinearStrain (R_idx := R_idx) site.slope site.G hGSm) Φ₀ R_cont
      hSolve_sub (symLinearStrain_add site.slope site.G hGSm) (symLinearStrain_zero site.slope site.G hGSm)
      hΦ_add hΦ_zero hR_add hR_zero
      C_S C_R θ hCS0 hCR0 hθ hExact hSolveSm
      (fun j hj T B_T hBT hSm hBd => hSolveJet j (by omega) T B_T hBT hSm hBd.2)
      hRSmooth hRJet
      s_base M_base B_base hBbase0
      (fun i a => (hsBase i a).1) (fun i a => (hsBase i a).2) hBaseCancel
      T_demand B_demand hBdem hTdSm ⟨hTdSm, hTdJet⟩ hFloor hContr hPosCap hSqrtPrice
  -- Extract explicit `(K + 1) × |R_idx|` placed normal means `V_step`, `D_step`, and `cost_step`
  let V_step : Fin (K + 1) → R_idx → QuarticMeanField n M :=
    Fin.cases V_base (fun k : Fin K => V_solve (T_step k) (hTstep k).1)
  let D_step : ∀ (_m : Fin (K + 1)) (i : R_idx),
      NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope :=
    Fin.cases H_base (fun k : Fin K => H_solve (T_step k) (hTstep k).1)
  have hStepForce (m : Fin (K + 1)) (i : R_idx) :
      WeightedJetBound (J_out + 1) w (D_step m i).domain (RealizedNormalMean.signedForm (D_step m i)) B_force_max := by
    refine Fin.cases ?_ (fun k => ?_) m
    · have hS := hHbaseSpec i
      dsimp only [D_step, Fin.cases_zero]
      rw [hS.1]
      have hLe : B_force_base ≤ B_force_max := le_max_left _ _
      exact ⟨(hS.2.2.2.2.2.2.2.2.2.1).trans hLe,
        fun j hj z hz => (hS.2.2.2.2.2.2.2.2.2.2 j (by omega) z hz).trans hLe⟩
    · have hS := hHsolveSpec (T_step k) (hTstep k).1 i
      dsimp only [D_step, Fin.cases_succ]
      rw [hS.1]
      have hOrd : J_out + 1 ≤ J_out + K - k.val := by have := k.isLt; omega
      have hBdJ1 : ∀ b : «ι», WeightedJetBound (J_out + 1) w (site.obs b)
          (chartTensorField (site.chart b) (T_step k).val) (q ^ k.val * B₀) :=
        fun b => ⟨((hTstep k).2.2 b).1, fun j hj z hz => ((hTstep k).2.2 b).2 j (hj.trans hOrd) z hz⟩
      have hFJ := hS.2.2.2.2.2.2.2.2.2 (J_out + 1) (by omega) (q ^ k.val * B₀)
        (mul_nonneg (pow_nonneg hq0 _) hB₀0) hBdJ1
      have hPow1 : q ^ k.val ≤ 1 := pow_le_one₀ hq0 hqLe1
      have hBfs0 : 0 ≤ B_force_step := by dsimp only [B_force_step]; positivity
      have hLe : B_force_step * (q ^ k.val * B₀) ≤ B_force_max := by
        calc
          B_force_step * (q ^ k.val * B₀) ≤ B_force_step * (1 * B₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow1 hB₀0) hBfs0
          _ = B_force_step * B₀ := by ring
          _ ≤ B_force_max := le_max_right _ _
      exact ⟨hFJ.1.trans hLe, fun j hj z hz => (hFJ.2 j hj z hz).trans hLe⟩
  have hStepDomFrame (m : Fin (K + 1)) (i : R_idx) :
      (D_at i).domain = (D_step m i).domain ∧ (D_at i).frame = (D_step m i).frame := by
    refine Fin.cases ?_ (fun k => ?_) m
    · have hS := hHbaseSpec i; exact ⟨(hDdom i).trans hS.1.symm, hS.2.2.2.2.1.symm⟩
    · have hS := hHsolveSpec (T_step k) (hTstep k).1 i; exact ⟨(hDdom i).trans hS.1.symm, hS.2.2.2.2.1.symm⟩
  let cost_step : ∀ (m : Fin (K + 1)) (i : R_idx), RealizedNormalMean.SourcePrices (D_step m i) J_out w :=
    fun m i => sourcePrices_transfer_of_eq (hStepDomFrame m i).1 (hStepDomFrame m i).2 (baseCost i) (hStepForce m i)
  have hMsumEq :
      (symLinearStrain (R_idx := R_idx) site.slope site.G hGSm (∑ m : Fin (K + 1), M_steps m)).val =
      ∑ m : Fin (K + 1), ∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_step m i).field := by
    have hL_sum : ∀ (S : Finset (Fin (K + 1))),
        symLinearStrain (R_idx := R_idx) site.slope site.G hGSm (∑ m ∈ S, M_steps m) =
        ∑ m ∈ S, symLinearStrain (R_idx := R_idx) site.slope site.G hGSm (M_steps m) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [symLinearStrain_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, symLinearStrain_add, ih, Finset.sum_insert ha]
    rw [hL_sum Finset.univ]
    have hEach (m : Fin (K + 1)) :
        (symLinearStrain (R_idx := R_idx) site.slope site.G hGSm (M_steps m)).val =
        ∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_step m i).field := by
      refine Fin.cases ?_ (fun k => ?_) m
      · rw [hM0]; rfl
      · rw [hMsucc k, hSolve2 (T_step k) (hTstep k).1]; rfl
    change ((∑ m : Fin (K + 1), symLinearStrain (R_idx := R_idx) site.slope site.G hGSm (M_steps m) : symTensorSubmodule n M) : Tensor) = _
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun m _ => hEach m
  have hΦtotEq : Φ₀ σ_tot + R_cont σ_tot = Φ_cut σ_tot := by
    dsimp only [R_cont]; abel
  refine ⟨σ_tot, amp, V_step, D_step, cost_step, hσSm, hσJet, hAmpSm, hσPos, hAmpSq, hAmpZero, hAmpJet,
    hΦcut_globSm σ_tot hσSm, ?_, ?_⟩
  · intro m i
    refine Fin.cases ?_ (fun k => ?_) m
    · have hS := hHbaseSpec i
      exact ⟨hS.1, hS.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, rfl⟩
    · have hS := hHsolveSpec (T_step k) (hTstep k).1 i
      exact ⟨hS.1, hS.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, rfl⟩
  · intro b
    have hR := hRes.2 b
    rw [hΦtotEq] at hR
    have hValEq : (T_demand - (symLinearStrain (R_idx := R_idx) site.slope site.G hGSm
        (∑ m : Fin (K + 1), M_steps m) + Φ_cut σ_tot)).val =
        T_demand.val - ((∑ m : Fin (K + 1), ∑ i : R_idx,
          linearStrain (I := IM) site.slope site.G (V_step m i).field) + (Φ_cut σ_tot).val) := by
      change T_demand.val - ((symLinearStrain (R_idx := R_idx) site.slope site.G hGSm
        (∑ m : Fin (K + 1), M_steps m)).val + (Φ_cut σ_tot).val) = _
      rw [hMsumEq]
    rwa [hValEq] at hR

end ManifoldTransportNeumann

/-! ## Section 4: Stage-0 `MaterialGridMeanData` & Arbitrary-Order `hMean0_hi` Assembly -/

section Stage0MeanDataAssembly

variable {n q : ℕ} {M «ι» R_idx : Type*} {S_grid S₀ : Type} {J F_sp : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [Fintype R_idx]
  [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem quarticPacketComponent_sum {ι' : Type*} (e : OpenPartialHomeomorph M X)
    (u v x : X) (s : Finset ι') (f : ι' → Tensor) :
    quarticPacketComponent e u v (∑ i ∈ s, f i) x =
      ∑ i ∈ s, quarticPacketComponent e u v (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private def quarticComponentJet_congr_open {f₁ f₂ : X → ℝ} {z : X} {k : ℕ} {δ L : ℝ}
    {O : Set X} (hOpen : IsOpen O) (hz : z ∈ O) (hJet : QuarticComponentJet f₂ z k δ L)
    (hSub : O ⊆ hJet.window) (hEq : EqOn f₁ f₂ O) :
    QuarticComponentJet f₁ z k δ L where
  window := O
  isOpen := hOpen
  mem := hz
  reg := (hJet.reg.mono hSub).congr (fun _ hy => hEq hy) (hEq hz)
  bound := by
    have hEv : f₁ =ᶠ[𝓝 z] f₂ := Filter.eventually_of_mem (hOpen.mem_nhds hz) hEq
    rw [iteratedFDerivWithin_of_isOpen k hOpen hz, (hEv.iteratedFDeriv ℝ k).eq_of_nhds]
    have hB := hJet.bound
    rwa [iteratedFDerivWithin_of_isOpen k hJet.isOpen hJet.mem] at hB

/-- **Unified Single-Band Stage-0 `MaterialGridMeanData` & Arbitrary-Order `hMean0_hi` Assembly**:
Combines:
1. The `(K + 1) × |R_idx|` placed normal-mean family `(V_step, D_step, cost_step)` and global
   continuum Neumann residual `err_neu` from `manifold_transport_neumann_closure`,
2. Any zero-mean injective single-letter primary `U` whose global Hermitian tensor `H_tot`
   approximates `Φ_cut_tot` on every observer chart `site.obs b` with `WeightedJetBound J_out`
   error `err_quad`,
3. `exists_observer_normal_readings_of_placed` + `placed_normalMeans_jets_and_hi` +
   `transport_stage0_materialGridMeanData_of_neumann_and_quadrature`,

returning BOTH:
- An actual `MaterialGridMeanData (q := q) j_grid β basis site phase wave r m rawRates rawCost U V Z 0`, AND
- Arbitrary-order `N_Y` zero-loss `hMean0_hi`! -/
theorem transport_stage0_meanData_of_neumann_and_room_quadrature
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F_sp)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (U V Z : Weight) (hUmean : U.weight.mean = 0)
    (hUimag : ∀ a, ContMDiff IM IY ∞ (U.weight.imagField a))
    (keyOf : Fin U.weight.count → Reg) (hKeyInj : Function.Injective keyOf)
    (hUlab : ∀ a, U.label a = Finsupp.single (keyOf a) 1)
    -- Multi-step placed normal means & continuum tensor from `manifold_transport_neumann_closure`
    (owner : R_idx → «ι») (rank : R_idx → ℕ) (K J_obs J_out N_Y : ℕ)
    (hObsLeNeu : J_obs ≤ J_out)
    (hObsOrd : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (V_step : Fin (K + 1) → R_idx → QuarticMeanField n M)
    (D_step : ∀ (_m : Fin (K + 1)) (i : R_idx),
      NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
    (w w_quad : Pos) (hw1 : (w : ℝ) ≤ 1)
    (hδw : (site.withMaterialPhases phase wave).δ ≤ (w : ℝ))
    (hδq : (site.withMaterialPhases phase wave).δ ≤ (w_quad : ℝ))
    (hWider : Real.sqrt site.δ ≤ (w : ℝ)) (hδ1 : site.δ ≤ 1)
    (hCoarseW : Real.sqrt (site.amplitude ^ blockExponent r) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
    (cost_step : ∀ (step : Fin (K + 1)) (i : R_idx), RealizedNormalMean.SourcePrices (D_step step i) J_out w)
    (B_pos : ℝ) (hBpos : 0 ≤ B_pos)
    (hCostLe : ∀ step i, (cost_step step i).positionPrice (D_step step i) ≤ B_pos)
    (inWin : ∀ step i, (site.chart (owner i)).symm '' (D_step step i).support ⊆ site.window (owner i))
    (hVsupp : ∀ step i, tsupport (V_step step i).field ⊆ (site.chart (owner i)).symm '' (D_step step i).support)
    (hVgerm : ∀ step i z, z ∈ (D_step step i).domain →
      (V_step step i).field ∘ ((site.chart (owner i)).symm : X → M) =ᶠ[𝓝 z] (D_step step i).position)
    (hVann : ∀ step i z, z ∈ (D_step step i).domain →
      ∀ q' ∈ ((D_step step i).row z).ker, (D_step step i).forcing z q' = 0)
    (overlap_guard : ℕ)
    (hOverlapGuard : ∀ step (x : M),
      (Finset.univ.filter (fun i : R_idx =>
        x ∈ (site.chart (owner i)).symm '' (D_step step i).support)).card ≤ overlap_guard)
    -- Continuum tensor `Φ_cut_tot`, demand smoothness, Neumann residual `err_neu`, quadrature error `err_quad`
    (Φ_cut_tot : symTensorSubmodule n M)
    (hDemandSm : ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) site.demand.val) (site.chart b).target)
    (hΦcutSm : ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) Φ_cut_tot.val) (site.chart b).target)
    (err_neu err_quad errVal : ℝ) (hErrSum : err_quad + err_neu ≤ errVal)
    (hNeuBd : ∀ b : «ι», WeightedJetBound J_out w (site.obs b)
      (chartTensorField (site.chart b)
        (site.demand.val - ((∑ step : Fin (K + 1), ∑ i : R_idx,
          linearStrain (I := IM) site.slope site.G (V_step step i).field) + Φ_cut_tot.val)))
      err_neu)
    (hQuadBd : ∀ b : «ι», WeightedJetBound J_obs w_quad (site.obs b)
      (chartTensorField (site.chart b)
        (Φ_cut_tot.val - ∑ p : Fin U.weight.count,
          (1 / 2 : ℝ) • (inducedMetric (I := IM) (U.weight.realField p) +
            inducedMetric (I := IM) (U.weight.imagField p))))
      err_quad)
    -- Stage-A/B absorption budgets
    (B_mean_hi : ℝ≥0) (τ : ℝ)
    (hPaidPos :
      let overlap := (K + 1) * overlap_guard
      let B_room := (normalMeanChartPrice site J_out : ℝ) * B_pos
      let B_tot := (overlap : ℝ) * B_room
      site.amplitude * (((quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (site.amplitude ^ ((1 : ℝ) - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (hPaidErr : site.amplitude * errVal ≤ (rawCost.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hMeanCoeff :
      (((K + 1) * overlap_guard : ℕ) : ℝ) * ((normalMeanChartPrice site J_out : ℝ) * B_pos) ≤
        ((rawCost.mean 0).coefficient : ℝ))
    (hBoughtHi :
      (((K + 1) * overlap_guard : ℕ) : ℝ) * (normalMeanChartPrice site J_out : ℝ) * B_pos ≤
        (B_mean_hi : ℝ)) :
    let live := site.withMaterialPhases phase wave
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    ∃ md : MaterialGridMeanData (q := q) j_grid β basis site phase wave r m rawRates rawCost U V Z 0,
      (∀ b z, md.value b z =
        ((quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 : ℕ) : ℝ) *
          ((((K + 1) * overlap_guard : ℕ) : ℝ) * ((normalMeanChartPrice site J_out : ℝ) * B_pos)) * (w : ℝ)⁻¹) ∧
      ∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
        ∀ k ≤ N_Y, (w : ℝ) ^ k *
          ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
            ((live.chart b).symm : X → M)) z‖ ≤ mf := by
  classical
  intro live meanRate₀_hi
  let count : ℕ := Fintype.card (Fin (K + 1) × R_idx)
  let e_idx : Fin (K + 1) × R_idx ≃ Fin count := Fintype.equivFin (Fin (K + 1) × R_idx)
  let summands : Fin count → QuarticMeanField n M := fun u => V_step (e_idx.symm u).1 (e_idx.symm u).2
  let owner_u : Fin count → «ι» := fun u => owner (e_idx.symm u).2
  let rank_u : Fin count → ℕ := fun u => rank (e_idx.symm u).2
  let D_u : ∀ u : Fin count, NormalMeanChart S₀ (rank_u u) site.G (site.chart (owner_u u)) site.slope :=
    fun u => D_step (e_idx.symm u).1 (e_idx.symm u).2
  let cost_u : ∀ u : Fin count, RealizedNormalMean.SourcePrices (D_u u) J_out w :=
    fun u => cost_step (e_idx.symm u).1 (e_idx.symm u).2
  let overlap : ℕ := (K + 1) * overlap_guard
  have hOverlapAll (x : M) :
      (Finset.univ.filter (fun u : Fin count => x ∈ (site.chart (owner_u u)).symm '' (D_u u).support)).card ≤
        overlap := by
    let P_set := Finset.univ.filter (fun p : Fin (K + 1) × R_idx =>
      x ∈ (site.chart (owner p.2)).symm '' (D_step p.1 p.2).support)
    have hCardEq : (Finset.univ.filter (fun u : Fin count =>
        x ∈ (site.chart (owner_u u)).symm '' (D_u u).support)).card = P_set.card := by
      refine Finset.card_bij (fun u _ => e_idx.symm u) (fun u hu => ?_) (fun u₁ _ u₂ _ h => e_idx.symm.injective h)
        (fun p hp => ⟨e_idx p, ?_, e_idx.symm_apply_apply p⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (show ∀ q : Fin (K + 1) × R_idx, q = p →
            x ∈ (site.chart (owner q.2)).symm '' (D_step q.1 q.2).support by
          rintro q rfl; exact (Finset.mem_filter.mp hp).2) (e_idx.symm (e_idx p)) (e_idx.symm_apply_apply p)
    rw [hCardEq]
    have hFiber : P_set.card = ∑ step : Fin (K + 1),
        (Finset.univ.filter (fun i : R_idx => x ∈ (site.chart (owner i)).symm '' (D_step step i).support)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun step _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hFiber]
    calc
      ∑ step : Fin (K + 1),
          (Finset.univ.filter (fun i : R_idx => x ∈ (site.chart (owner i)).symm '' (D_step step i).support)).card
          ≤ ∑ _step : Fin (K + 1), overlap_guard := Finset.sum_le_sum fun step _ => hOverlapGuard step x
      _ = overlap := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, overlap]
  obtain ⟨hTotJetHi, hRoomJetHi, hMean0Hi⟩ :=
    placed_normalMeans_jets_and_hi site phase wave summands owner_u rank_u D_u
      (fun u => inWin (e_idx.symm u).1 (e_idx.symm u).2)
      (fun u => hVsupp (e_idx.symm u).1 (e_idx.symm u).2)
      (fun u => hVann (e_idx.symm u).1 (e_idx.symm u).2)
      (fun u => hVgerm (e_idx.symm u).1 (e_idx.symm u).2)
      J_out N_Y (hNY.trans hObsLeNeu) w hw1 hWider hδ1 cost_u B_pos hBpos
      (fun u => hCostLe (e_idx.symm u).1 (e_idx.symm u).2)
      overlap hOverlapAll B_mean_hi τ hBoughtHi
  let B_room : ℝ := (normalMeanChartPrice site J_out : ℝ) * B_pos
  let B_tot : ℝ := (overlap : ℝ) * B_room
  have hBroom0 : 0 ≤ B_room := mul_nonneg (normalMeanChartPrice site J_out).2 hBpos
  have hBtot0 : 0 ≤ B_tot := mul_nonneg (Nat.cast_nonneg _) hBroom0
  have hGSm : ContMDiff IM IY ∞ site.G := site_smooth_G site
  let H_tot : Tensor := ∑ p : Fin U.weight.count,
    (1 / 2 : ℝ) • (inducedMetric (I := IM) (U.weight.realField p) +
      inducedMetric (I := IM) (U.weight.imagField p))
  have hHtotSm (b : «ι») : ContDiffOn ℝ ∞ (chartTensorField (site.chart b) H_tot) (site.chart b).target := by
    have hb := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    dsimp only [H_tot]
    rw [chartTensorField_sum]
    have hFunEq : (∑ p : Fin U.weight.count, chartTensorField (site.chart b)
        ((1 / 2 : ℝ) • (inducedMetric (I := IM) (U.weight.realField p) +
          inducedMetric (I := IM) (U.weight.imagField p)))) =
        fun y => ∑ p : Fin U.weight.count, chartTensorField (site.chart b)
          ((1 / 2 : ℝ) • (inducedMetric (I := IM) (U.weight.realField p) +
            inducedMetric (I := IM) (U.weight.imagField p))) y := by
      funext y; simp [Finset.sum_apply]
    rw [hFunEq]
    refine ContDiffOn.sum fun p _ => ?_
    rw [chartTensorField_smul, chartTensorField_add]
    exact ((chartTensorField_inducedMetric_contDiffOn (site.chart b) hb (U.weight.realSmooth p)).add
      (chartTensorField_inducedMetric_contDiffOn (site.chart b) hb (hUimag p))).const_smul (1 / 2 : ℝ)
  have hMeanSumSm (b : «ι») : ContDiffOn ℝ ∞
      (chartTensorField (site.chart b)
        (∑ step : Fin (K + 1), ∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_step step i).field))
      (site.chart b).target := by
    have hb := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    rw [chartTensorField_sum]
    have hFun1 : (∑ step : Fin (K + 1), chartTensorField (site.chart b)
        (∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_step step i).field)) =
        fun y => ∑ step : Fin (K + 1), ∑ i : R_idx,
          chartTensorField (site.chart b) (linearStrain (I := IM) site.slope site.G (V_step step i).field) y := by
      funext y
      simp only [Finset.sum_apply, chartTensorField_sum]
    rw [hFun1]
    exact ContDiffOn.sum fun step _ => ContDiffOn.sum fun i _ =>
      chartTensorField_linearStrain_contDiffOn (site.chart b) hb site.slope hGSm (V_step step i).smooth
  have hStrainEq : (∑ u : Fin count, linearStrain (I := IM) site.slope site.G (summands u).field) =
      ∑ step : Fin (K + 1), ∑ i : R_idx, linearStrain (I := IM) site.slope site.G (V_step step i).field := by
    have h1 := Equiv.sum_comp e_idx.symm (fun p : Fin (K + 1) × R_idx =>
      linearStrain (I := IM) site.slope site.G (V_step p.1 p.2).field)
    exact h1.trans (Fintype.sum_prod_type _)
  -- Build `hRem` for `transport_stage0_materialGridMeanData_of_neumann_and_quadrature`
  have hRem : ∀ a z, z ∈ live.obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0, ∀ u v : X,
        ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
          IsOpen O ∧ z ∈ O ∧
          (∀ t ∈ Finset.univ, NormalMeanReading live.G (live.chart a) live.slope (summands t) O (read t)) ∧
          left + right ≤ errVal * (‖u‖ * ‖v‖) ∧
          Nonempty (QuarticComponentJet (fun x =>
            (mixedChartLift live U V Z 0).formalMean a (live.chart a) u v x - continuum x) z k live.δ left) ∧
          Nonempty (QuarticComponentJet (fun x => continuum x - ∑ t, read t u v x) z k live.δ right) := by
    intro a z hz k hk u v
    have hzTgt : z ∈ (site.chart a).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
    have hChartA : site.chart a ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) _ _
    obtain ⟨O_obs, read, hOopen, hzO, hOsub, hReadAll⟩ :=
      exists_observer_normal_readings_of_placed (hGSm.of_le (by simp))
        (fun t => site.chart (owner_u t))
        (fun t => nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner_u t)) _ _)
        rank_u D_u summands
        (fun t => hVsupp (e_idx.symm t).1 (e_idx.symm t).2)
        (fun t => hVgerm (e_idx.symm t).1 (e_idx.symm t).2)
        (fun t => hVann (e_idx.symm t).1 (e_idx.symm t).2)
        (site.chart a) hChartA z hzTgt
    let continuum : X → ℝ := fun x => quarticPacketComponent (site.chart a) u v (site.demand.val - Φ_cut_tot.val) x
    have hkJ_obs : k ≤ J_obs := hk.trans (by omega)
    have hkJ_neu : k ≤ J_out := hkJ_obs.trans hObsLeNeu
    have hδ0 : 0 ≤ live.δ := (Real.rpow_pos_of_pos site.positive _).le
    -- Left jet: quadrature residual `Φ_cut_tot - H_tot`
    have hQuadSm : ContDiffOn ℝ ∞ (chartTensorField (site.chart a) (Φ_cut_tot.val - H_tot)) (site.chart a).target := by
      rw [chartTensorField_sub]; exact (hΦcutSm a).sub (hHtotSm a)
    have hLeftJet0 := weightedJetBound_chartTensorField_to_quarticComponentJet (site.chart a)
      (Φ_cut_tot.val - H_tot) hQuadSm (hQuadBd a) hz hzTgt hkJ_obs hδ0 hδq u v
    have hLeftEq : (fun x => (mixedChartLift live U V Z 0).formalMean a (live.chart a) u v x - continuum x) =
        fun x => quarticPacketComponent (site.chart a) u v (Φ_cut_tot.val - H_tot) x := by
      funext x
      have hFM := singleLetter_formalTrigMean_eq_sum_inducedMetric U hUmean keyOf hKeyInj hUlab
        (WeightCarrierTable.integer U.weight U.label (live.phase a) (live.wavelength a))
        (U.carriers (live.phase a) (live.wavelength a)) rfl (site.chart a) x u v
      change (quarticPacketComponent (site.chart a) u v site.demand.val x -
          formalTrigMean (physicalGramCoefficients (U.carriers (live.phase a) (live.wavelength a))
            (U.carriers (live.phase a) (live.wavelength a)) (site.chart a) x u v)) -
        (quarticPacketComponent (site.chart a) u v site.demand.val x -
          quarticPacketComponent (site.chart a) u v Φ_cut_tot.val x) =
        quarticPacketComponent (site.chart a) u v Φ_cut_tot.val x -
          quarticPacketComponent (site.chart a) u v H_tot x
      rw [hFM]
      have hHval : quarticPacketComponent (site.chart a) u v H_tot x =
          ∑ p : Fin U.weight.count, (1 / 2 : ℝ) *
            (quarticPacketComponent (site.chart a) u v (inducedMetric (I := IM) (U.weight.realField p)) x +
             quarticPacketComponent (site.chart a) u v (inducedMetric (I := IM) (U.weight.imagField p)) x) := by
        dsimp only [H_tot]
        rw [quarticPacketComponent_sum]
        rfl
      rw [hHval]; ring
    -- Right jet: global Neumann residual `site.demand - (∑ linearStrain + Φ_cut_tot)`
    let T_res : Tensor := site.demand.val - ((∑ step : Fin (K + 1), ∑ i : R_idx,
      linearStrain (I := IM) site.slope site.G (V_step step i).field) + Φ_cut_tot.val)
    have hResSm : ContDiffOn ℝ ∞ (chartTensorField (site.chart a) T_res) (site.chart a).target := by
      dsimp only [T_res]; rw [chartTensorField_sub, chartTensorField_add]
      exact (hDemandSm a).sub ((hMeanSumSm a).add (hΦcutSm a))
    let hRightJet0 := weightedJetBound_chartTensorField_to_quarticComponentJet (site.chart a)
      T_res hResSm (hNeuBd a) hz hzTgt hkJ_neu hδ0 hδw u v
    have hRightEqOn : EqOn (fun x => continuum x - ∑ t : Fin count, read t u v x)
        (fun x => quarticPacketComponent (site.chart a) u v T_res x) O_obs := by
      intro x hxO
      have hReadSum : ∑ t : Fin count, read t u v x =
          quarticPacketComponent (site.chart a) u v
            (∑ step : Fin (K + 1), ∑ i : R_idx,
              linearStrain (I := IM) site.slope site.G (V_step step i).field) x := by
        rw [← hStrainEq]
        have hEach (t : Fin count) : read t u v x =
            quarticPacketComponent (site.chart a) u v
              (linearStrain (I := IM) site.slope site.G (summands t).field) x :=
          ((hReadAll t).eq_strain hGSm hChartA site.slope_ne hOopen x hxO u v).symm
        simp_rw [hEach]
        exact (quarticPacketComponent_sum (site.chart a) u v x Finset.univ
          (fun t : Fin count => linearStrain (I := IM) site.slope site.G (summands t).field)).symm
      dsimp only
      rw [hReadSum]
      change (quarticPacketComponent (site.chart a) u v site.demand.val x -
          quarticPacketComponent (site.chart a) u v Φ_cut_tot.val x) -
        quarticPacketComponent (site.chart a) u v
          (∑ step : Fin (K + 1), ∑ i : R_idx,
            linearStrain (I := IM) site.slope site.G (V_step step i).field) x =
        quarticPacketComponent (site.chart a) u v site.demand.val x -
          (quarticPacketComponent (site.chart a) u v
            (∑ step : Fin (K + 1), ∑ i : R_idx,
              linearStrain (I := IM) site.slope site.G (V_step step i).field) x +
           quarticPacketComponent (site.chart a) u v Φ_cut_tot.val x)
      ring
    refine ⟨O_obs, read, continuum, err_quad * (‖u‖ * ‖v‖), err_neu * (‖u‖ * ‖v‖), hOopen, hzO,
      fun t _ => hReadAll t, ?_, ?_, ?_⟩
    · calc
        err_quad * (‖u‖ * ‖v‖) + err_neu * (‖u‖ * ‖v‖) = (err_quad + err_neu) * (‖u‖ * ‖v‖) := by ring
        _ ≤ errVal * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hErrSum (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    · rw [hLeftEq]; exact ⟨hLeftJet0⟩
    · exact ⟨quarticComponentJet_congr_open hOopen hzO hRightJet0 hOsub hRightEqOn⟩
  let md := transport_stage0_materialGridMeanData_of_neumann_and_quadrature
    (q := q) j_grid β basis site phase wave r m rawRates rawCost U V Z
    count summands w hw1 hδw hCoarseW hwInvLe B_tot B_room errVal overlap hBtot0 hBroom0
    (fun a => ⟨(hTotJetHi a).1, fun j hj z hz => (hTotJetHi a).2 j (by omega) z hz⟩)
    (fun a z hz => ⟨(hRoomJetHi a z hz).1, fun u hu t ht => (hRoomJetHi a z hz).2 u hu t (by omega)⟩)
    hRem hPaidPos hPaidErr hMeanCoeff
  exact ⟨md, fun _ _ => rfl, hMean0Hi⟩

end Stage0MeanDataAssembly

#print axioms exists_rescaled_guard_bump
#print axioms room_chartForm_lift_tensorSection_contDiffOn_any
#print axioms chartTensorField_inducedMetric_contDiffOn
#print axioms chartTensorField_linearStrain_contDiffOn
#print axioms multiRoom_window_tensor_overlap_bound
#print axioms manifold_depth0_solve_pack
#print axioms manifold_transport_neumann_closure
#print axioms transport_stage0_meanData_of_neumann_and_room_quadrature

end CriticalEmbedding.Feedback.Neon2MainTransportBandSolver
