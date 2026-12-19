import CriticalEmbedding.Coefficients.PhysicalHermiteCurl
import CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
import CriticalEmbedding.Feedback.FundedTailInverse
import CriticalEmbedding.Installation.NativeAccelerationJets

/-!
# Quantitative Pre-State Transport Bounds & Stage-A Universal Box Elimination

Eliminates ALL late-room `IsCompact K` constants from the `S`-order primary transport pipeline
(`Neon2ContinuumTransportMenu`) while keeping every spectral-floor `gap⁻¹` power strictly
controlled across arbitrary derivative order `K`:

1. **Section 1 — Abstract Resolvent Derivative Bound (`iteratedFDeriv_resolvent_bound`)**:
   If `T ∘ R = id`, `R ∘ T = id` on open `Ω`, `‖R x‖ ≤ M_R` on `Z ⊆ Ω`, and
   `w^j * ‖D^j T x‖ ≤ M_T / M_R` for all `1 ≤ j ≤ K`, then
   `w^k * ‖D^k R x‖ ≤ resolventJetCoeff M_T K * M_R` for all `k ≤ K` — strictly **linear**
   in `M_R` (zero `M_R^(k+1)` blowup!).

2. **Section 2 — `originalCurlInverse` Quantitative Operator Norm & Resolvent Jet Bound**:
   Combines `PhysicalHermiteCurl.physical_hermite_original_curl_gap` with Section 1 on the
   finite-dimensional polynomial cut space `CutSpace n D₀ = EuclideanSpace ℂ (CutExp n D₀)`,
   proving `‖curlCutInvOp D₀ m₀ U‖ ≤ C_L2 / (m₀ * gap)` and
   `w^k * ‖D^k (curlCutInvOp D₀ m₀ ∘ U)‖ ≤ C_curl / (m₀ * gap)` for ALL `k ≤ K` whenever
   `w^j * ‖D^j U‖ ≤ M_dU * gap` (`1 ≤ j ≤ K`).

3. **Section 3 — `cartesianPrimitive`, `transportPair`, & `normalizedCoefficients` Quantitative Jets**:
   Inductively proves `w^k * ‖D^k (normalizedCoefficients Q R L B 1 U b j)‖ ≤ C_hist * (1 + gap⁻¹)^j`
   for ALL `k ≤ K` and `j ≤ S` (with pure Stage-A constant `C_hist`).

4. **Section 4 — Quantitative Moving-Kernel Dual Jets & Stage-A Universal Compact Box**:
   - `room_kernel_dual_forcingJet`: delivers 100% pre-state `ForcingJet` bounds `(C_rows, C_dual)`
     for `materialKernelRows D z₀ basis` and its dual frame via `FundedTailInverse`.
   - `universal_nativeTaylor_lowered_price` & `universal_cut_stress_and_column_price`: instantiate
     `exists_primaryTaylor_cut_carrier_moment`, `exists_marked_material_buffer_jet_price`,
     `exists_compact_native_cut_stress_price`, and `compact_column_spatial_jet` ONCE at Stage A
     on the universal compact box `K_univ` (`‖H‖ ≤ M_H`, `c_pd ≤ λ_min(Im H)`, `‖ξ‖ ≤ M_ξ`,
     `‖fs_norm‖_coeff ≤ 1`) and scale linearly by `M_fs ≥ 1`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Set Function Filter Metric MeasureTheory MvPolynomial Matrix Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace ComplexConjugate
open scoped ComplexOrder MatrixOrder Manifold

namespace CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup ContinuousLinearMap.toNormedSpace

/-! ## Section 1: Abstract Resolvent Derivative Bound (Strictly Linear in `M_R`) -/

section ResolventBound

/-- Recursive Stage-A coefficient for the `k`-th derivative of a resolvent `R = T⁻¹`
when `w^j * ‖D^j T‖ ≤ M_T / M_R` for `1 ≤ j ≤ k`. -/
def resolventJetCoeff (M_T : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => max (resolventJetCoeff M_T k) ((4 : ℝ) ^ k * M_T * (resolventJetCoeff M_T k) ^ 2)

theorem resolventJetCoeff_ge_one (M_T : ℝ) (k : ℕ) : 1 ≤ resolventJetCoeff M_T k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

theorem resolventJetCoeff_mono (M_T : ℝ) {j k : ℕ} (h : j ≤ k) :
    resolventJetCoeff M_T j ≤ resolventJetCoeff M_T k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

section ResolventHelpers
variable {E_dom V : Type*}
  [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance resEndNorm : NormedAddCommGroup (V →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance resEndSpace : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
private local instance resDerNorm : NormedAddCommGroup (E_dom →L[ℝ] (V →L[ℝ] V)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance resDerSpace : NormedSpace ℝ (E_dom →L[ℝ] (V →L[ℝ] V)) := inferInstance
private local instance resDerEndNorm :
    NormedAddCommGroup ((E_dom →L[ℝ] (V →L[ℝ] V)) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V))) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance resDerEndSpace :
    NormedSpace ℝ ((E_dom →L[ℝ] (V →L[ℝ] V)) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V))) := inferInstance
private local instance resBilNorm :
    NormedAddCommGroup ((V →L[ℝ] V) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V)) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V))) :=
  ContinuousLinearMap.toNormedAddCommGroup

private def postCompCLM :
    (V →L[ℝ] V) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V)) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V)) :=
  (ContinuousLinearMap.compL ℝ E_dom (V →L[ℝ] V) (V →L[ℝ] V)).comp
    (ContinuousLinearMap.compL ℝ V V V)

private lemma norm_postCompCLM_le_one :
    ‖(postCompCLM (E_dom := E_dom) (V := V))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun L => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg L)) fun v => ?_
  calc
    ‖A.comp (L v)‖ ≤ ‖A‖ * ‖L v‖ := ContinuousLinearMap.opNorm_comp_le A (L v)
    _ ≤ ‖A‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg A)
    _ = ‖A‖ * ‖L‖ * ‖v‖ := by ring

private def preCompCLM :
    (V →L[ℝ] V) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V)) →L[ℝ] (E_dom →L[ℝ] (V →L[ℝ] V)) :=
  (ContinuousLinearMap.compL ℝ E_dom (V →L[ℝ] V) (V →L[ℝ] V)).comp
    (ContinuousLinearMap.compL ℝ V V V).flip

private lemma norm_preCompCLM_le_one :
    ‖(preCompCLM (E_dom := E_dom) (V := V))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun L => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg L)) fun v => ?_
  calc
    ‖(L v).comp B‖ ≤ ‖L v‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le (L v) B
    _ ≤ (‖L‖ * ‖v‖) * ‖B‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg B)
    _ = ‖B‖ * ‖L‖ * ‖v‖ := by ring

/-- **Abstract Resolvent Derivative Bound**:
If `T : E_dom → (V →L[ℝ] V)` is smooth on open `Ω` and `R` is its two-sided inverse on `Ω` with
`‖R x‖ ≤ M_R` and `w^j * ‖D^j T x‖ ≤ M_T / M_R` for all `1 ≤ j ≤ K` on `Z ⊆ Ω`, then `R` is smooth
on `Ω` and `w^k * ‖D^k R x‖ ≤ resolventJetCoeff M_T K * M_R` for ALL `k ≤ K` (strictly linear in
`M_R`, with zero `M_R^(k+1)` blowup!). -/
theorem iteratedFDeriv_resolvent_bound [CompleteSpace V]
    {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (T R : E_dom → (V →L[ℝ] V)) (hT : ContDiffOn ℝ ∞ T Ω)
    (hTR : ∀ x ∈ Ω, (T x).comp (R x) = ContinuousLinearMap.id ℝ V)
    (hRT : ∀ x ∈ Ω, (R x).comp (T x) = ContinuousLinearMap.id ℝ V)
    (w : {r : ℝ // 0 < r}) (K : ℕ) {M_R M_T : ℝ} (hMR : 0 < M_R) (hMT : 0 ≤ M_T)
    (hR0 : ∀ x ∈ Z, ‖R x‖ ≤ M_R)
    (hTd : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Z, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j T x‖ ≤ M_T / M_R) :
    ContDiffOn ℝ ∞ R Ω ∧ WeightedJetBound K w Z R (resolventJetCoeff M_T K * M_R) := by
  have hInv (x : E_dom) (hx : x ∈ Ω) : (T x).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (hTR x hx) (hRT x hx)
  have hReq (x : E_dom) (hx : x ∈ Ω) : R x = (T x).inverse := by
    have h1 := (hInv x hx).inverse_comp_self
    calc
      R x = (ContinuousLinearMap.id ℝ V).comp (R x) := (ContinuousLinearMap.id_comp _).symm
      _ = ((T x).inverse.comp (T x)).comp (R x) := by rw [h1]
      _ = (T x).inverse.comp ((T x).comp (R x)) := by rw [ContinuousLinearMap.comp_assoc]
      _ = (T x).inverse.comp (ContinuousLinearMap.id ℝ V) := by rw [hTR x hx]
      _ = (T x).inverse := ContinuousLinearMap.comp_id _
  have hRsmooth : ContDiffOn ℝ ∞ R Ω := by
    refine ContDiffOn.congr (f := fun x => (T x).inverse) ?_ hReq
    intro x hx
    exact ((hInv x hx).contDiffAt_map_inverse.comp x
      (hT.contDiffAt (opΩ.mem_nhds hx))).contDiffWithinAt
  have hFderivEq : EqOn (fderiv ℝ R) (fun x => -(postCompCLM (R x) (preCompCLM (R x) (fderiv ℝ T x)))) Ω := by
    intro x hx
    have hTdAt : HasFDerivAt T (fderiv ℝ T x) x :=
      ((hT.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hRdAt : HasFDerivAt R (fderiv ℝ R x) x :=
      ((hRsmooth.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hC := ((ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.hasFDerivAt (T x, R x)).comp x
      (hTdAt.prodMk hRdAt)
    have hZero : fderiv ℝ (fun y => (T y).comp (R y)) x = 0 := by
      have hEv : (fun y => (T y).comp (R y)) =ᶠ[𝓝 x] (fun _ => ContinuousLinearMap.id ℝ V) :=
        Filter.eventually_of_mem (opΩ.mem_nhds hx) hTR
      rw [hEv.fderiv_eq]
      exact fderiv_const_apply _
    have hEq0 := hZero.symm.trans hC.fderiv
    ext v u
    have hApply := congrArg (fun L : E_dom →L[ℝ] (V →L[ℝ] V) => (R x) (L v u)) hEq0
    simp only [_root_.zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.compL_apply, _root_.add_apply,
      map_zero, map_add] at hApply
    have hRTu : R x (T x (fderiv ℝ R x v u)) = fderiv ℝ R x v u := by
      have := congrArg (fun L : V →L[ℝ] V => L (fderiv ℝ R x v u)) (hRT x hx)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
    rw [hRTu] at hApply
    have hNeg : fderiv ℝ R x v u = -(R x (fderiv ℝ T x v (R x u))) := eq_neg_of_add_eq_zero_left hApply.symm
    exact hNeg
  have hBound : ∀ m ≤ K, WeightedJetBound m w Z R (resolventJetCoeff M_T m * M_R) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨mul_nonneg (zero_le_one.trans (resolventJetCoeff_ge_one M_T 0)) hMR.le, ?_⟩
      intro j hj x hx
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, resolventJetCoeff] using hR0 x hx
    | succ m ih =>
      intro hmK
      have hPrev := ih (Nat.le_of_succ_le hmK)
      have hCm : 0 ≤ resolventJetCoeff M_T m := zero_le_one.trans (resolventJetCoeff_ge_one M_T m)
      have hRJet : JetBudget m w Ω Z R (resolventJetCoeff M_T m * M_R) :=
        ⟨hRsmooth.of_le (by simp : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)), hPrev⟩
      have hFTJet : JetBudget m w Ω Z (fderiv ℝ T) ((w : ℝ)⁻¹ * (M_T / M_R)) := by
        have hw : 0 < (w : ℝ) := w.property
        refine ⟨hT.fderiv_of_isOpen opΩ (m := (m : WithTop ℕ∞)) (by simp), by positivity, ?_⟩
        intro j hj x hx
        have hShift : ‖iteratedFDeriv ℝ j (fderiv ℝ T) x‖ = ‖iteratedFDeriv ℝ (j + 1) T x‖ := by
          rw [norm_iteratedFDeriv_fderiv]
        rw [hShift]
        have hStep := hTd (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) (by omega) x hx
        have hMul : (w : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + 1) T x‖ =
            (w : ℝ)⁻¹ * ((w : ℝ) ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) T x‖) := by
          rw [pow_succ']; field_simp [w.property.ne']
        rw [hMul]
        exact mul_le_mul_of_nonneg_left hStep (inv_nonneg.mpr w.property.le)
      have hInner := JetBudget.bilinear opΩ hZΩ (preCompCLM (E_dom := E_dom) (V := V))
        (norm_preCompCLM_le_one (E_dom := E_dom) (V := V)) hRJet hFTJet
      have hOuter := JetBudget.bilinear opΩ hZΩ (postCompCLM (E_dom := E_dom) (V := V))
        (norm_postCompCLM_le_one (E_dom := E_dom) (V := V)) hRJet hInner
      refine ⟨mul_nonneg (zero_le_one.trans (resolventJetCoeff_ge_one M_T (m + 1))) hMR.le, ?_⟩
      intro j hj x hx
      cases j with
      | zero =>
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
        exact (hR0 x hx).trans (le_mul_of_one_le_left hMR.le (resolventJetCoeff_ge_one M_T (m + 1)))
      | succ j =>
        have hj' : j ≤ m := Nat.le_of_succ_le_succ hj
        have hGerm : fderiv ℝ R =ᶠ[𝓝 x]
            (fun y => -(postCompCLM (R y) (preCompCLM (R y) (fderiv ℝ T y)))) :=
          hFderivEq.eventuallyEq_of_mem (opΩ.mem_nhds (hZΩ hx))
        have hEqD : ‖iteratedFDeriv ℝ (j + 1) R x‖ =
            ‖iteratedFDeriv ℝ j (fun y => postCompCLM (R y) (preCompCLM (R y) (fderiv ℝ T y))) x‖ := by
          rw [← norm_iteratedFDeriv_fderiv, (hGerm.iteratedFDeriv ℝ j).eq_of_nhds]
          change ‖iteratedFDeriv ℝ j (-(fun y => postCompCLM (R y) (preCompCLM (R y) (fderiv ℝ T y)))) x‖ = _
          rw [iteratedFDeriv_neg_apply, norm_neg]
        rw [hEqD, pow_succ']
        have hOut := hOuter.2.2 j hj' x hx
        have hSimpl :
            (w : ℝ) * ((2 : ℝ) ^ m * (resolventJetCoeff M_T m * M_R) *
              ((2 : ℝ) ^ m * (resolventJetCoeff M_T m * M_R) * ((w : ℝ)⁻¹ * (M_T / M_R)))) =
            ((4 : ℝ) ^ m * M_T * (resolventJetCoeff M_T m) ^ 2) * M_R := by
          have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          rw [h4]
          field_simp [w.property.ne', hMR.ne']
        calc
          (w : ℝ) * (w : ℝ) ^ j *
              ‖iteratedFDeriv ℝ j (fun y => postCompCLM (R y) (preCompCLM (R y) (fderiv ℝ T y))) x‖
            = (w : ℝ) * ((w : ℝ) ^ j *
              ‖iteratedFDeriv ℝ j (fun y => postCompCLM (R y) (preCompCLM (R y) (fderiv ℝ T y))) x‖) := by ring
          _ ≤ (w : ℝ) * ((2 : ℝ) ^ m * (resolventJetCoeff M_T m * M_R) *
              ((2 : ℝ) ^ m * (resolventJetCoeff M_T m * M_R) * ((w : ℝ)⁻¹ * (M_T / M_R)))) :=
              mul_le_mul_of_nonneg_left hOut w.property.le
          _ = ((4 : ℝ) ^ m * M_T * (resolventJetCoeff M_T m) ^ 2) * M_R := hSimpl
          _ ≤ resolventJetCoeff M_T (m + 1) * M_R :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hMR.le
  exact ⟨hRsmooth, hBound K le_rfl⟩

end ResolventHelpers

end ResolventBound

/-! ## Section 2: `originalCurlInverse` Quantitative Operator Norm & Resolvent Jet Bound -/

section OriginalCurlResolvent

/-- Multi-indices of total degree at most `D₀` in `n` variables. -/
abbrev CutExp (n D₀ : ℕ) := {e : Fin n → Fin (D₀ + 1) // ∑ i, (e i).val ≤ D₀}

/-- Finite-dimensional complex Euclidean coordinate space for `restrictTotalDegree (Fin n) ℂ D₀`. -/
abbrev CutSpace (n D₀ : ℕ) := EuclideanSpace ℂ (CutExp n D₀)

/-- Euclidean-space representation of an `n × 2` complex matrix (avoids matrix-norm ambiguities). -/
abbrev Mat2Vec (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin 2)

/-- Convert `Mat2Vec n` to `Matrix (Fin n) (Fin 2) ℂ`. -/
def mat2OfVec {n : ℕ} (u : Mat2Vec n) : Matrix (Fin n) (Fin 2) ℂ := fun i j => u (i, j)

/-- Convert `Matrix (Fin n) (Fin 2) ℂ` to `Mat2Vec n`. -/
def vecOfMat2 {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℂ) : Mat2Vec n :=
  WithLp.toLp 2 (fun p : Fin n × Fin 2 => U p.1 p.2)

@[simp] theorem mat2OfVec_vecOfMat2 {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℂ) :
    mat2OfVec (vecOfMat2 U) = U := rfl

/-- Embed a bounded multi-index into `Fin n →₀ ℕ`. -/
def cutExpToFinsupp {n D₀ : ℕ} (e : CutExp n D₀) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e.val i).val)

@[simp] theorem cutExpToFinsupp_apply {n D₀ : ℕ} (e : CutExp n D₀) (i : Fin n) :
    cutExpToFinsupp e i = (e.val i).val := rfl

theorem cutExpToFinsupp_injective {n D₀ : ℕ} : Function.Injective (cutExpToFinsupp (n := n) (D₀ := D₀)) := by
  intro e₁ e₂ h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun f : Fin n →₀ ℕ => f i) h

/-- Explicit `ℂ`-linear equivalence between `CutSpace n D₀` and `restrictTotalDegree (Fin n) ℂ D₀`. -/
def cutSpaceEquiv (n D₀ : ℕ) : CutSpace n D₀ ≃ₗ[ℂ] restrictTotalDegree (Fin n) ℂ D₀ where
  toFun v :=
    ⟨∑ e : CutExp n D₀, v e • monomial (cutExpToFinsupp e) (1 : ℂ), by
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      rw [mem_restrictTotalDegree]
      calc
        (monomial (cutExpToFinsupp e) (1 : ℂ)).totalDegree
          ≤ (cutExpToFinsupp e).sum (fun _ k => k) := totalDegree_monomial_le _ (1 : ℂ)
        _ = ∑ i : Fin n, (e.val i).val := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
        _ ≤ D₀ := e.property⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
  map_smul' c v := by
    apply Subtype.ext
    simp only [PiLp.smul_apply, smul_eq_mul, smul_smul, RingHom.id_apply,
      Submodule.coe_smul_of_tower, Finset.smul_sum]
  invFun p := WithLp.toLp 2 (fun e : CutExp n D₀ => p.val.coeff (cutExpToFinsupp e))
  left_inv v := by
    ext e
    simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      have hne' : cutExpToFinsupp e' ≠ cutExpToFinsupp e := fun h => hne (cutExpToFinsupp_injective h)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ e)).elim
  right_inv p := by
    apply Subtype.ext
    ext s
    simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul]
    by_cases hs : s.sum (fun _ k => k) ≤ D₀
    · have hSumFin : ∑ i : Fin n, s i ≤ D₀ := by
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
      let e₀ : CutExp n D₀ :=
        ⟨fun i => ⟨s i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (s j))
          (Finset.mem_univ i)).trans hSumFin)⟩, hSumFin⟩
      have he₀ : cutExpToFinsupp e₀ = s := by
        ext i; rfl
      rw [Finset.sum_eq_single e₀]
      · simp [he₀]
      · intro e' _ hne
        have hne' : cutExpToFinsupp e' ≠ s := by
          intro h; exact hne (cutExpToFinsupp_injective (h.trans he₀.symm))
        simp [hne']
      · intro h; exact (h (Finset.mem_univ e₀)).elim
    · have hCoeff0 : p.val.coeff s = 0 := by
        by_contra hne
        have hdeg : s.sum (fun _ k => k) ≤ p.val.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        exact hs (hdeg.trans ((mem_restrictTotalDegree _ _ _).mp p.property))
      rw [hCoeff0]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne : cutExpToFinsupp e ≠ s := by
        intro h
        apply hs
        rw [← h, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact e.property
      simp [hne]

/-- The physical two-row curl restricted to `CutSpace n D₀` as a real continuous linear map. -/
def curlCutOp {n : ℕ} (D₀ : ℕ) (m₀ : ℝ) (hm₀ : 0 ≤ m₀) (U : Matrix (Fin n) (Fin 2) ℂ) :
    CutSpace n D₀ →L[ℝ] CutSpace n D₀ :=
  ((((cutSpaceEquiv n D₀).symm.toLinearMap.comp
      ((physicalRowCurl m₀ U).restrict (physicalRowCurl_cut m₀ hm₀ U D₀))).comp
    (cutSpaceEquiv n D₀).toLinearMap).restrictScalars ℝ).toContinuousLinearMap

private lemma curlCutOp_apply {n : ℕ} (D₀ : ℕ) (m₀ : ℝ) (hm₀ : 0 ≤ m₀)
    (U : Matrix (Fin n) (Fin 2) ℂ) (v : CutSpace n D₀) :
    (cutSpaceEquiv n D₀ (curlCutOp D₀ m₀ hm₀ U v)).val =
      physicalRowCurl m₀ U (cutSpaceEquiv n D₀ v).val := by
  simp only [curlCutOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.restrict_apply]

/-- `originalCurlInverse` restricted to `CutSpace n D₀` as a real continuous linear map. -/
def curlCutInvOp {n : ℕ} (D₀ : ℕ) (m₀ : ℝ) (hm₀ : 0 ≤ m₀) (U : Matrix (Fin n) (Fin 2) ℂ) :
    CutSpace n D₀ →L[ℝ] CutSpace n D₀ :=
  ((((cutSpaceEquiv n D₀).symm.toLinearMap.comp
      ((originalCurlInverse D₀ m₀ U).restrict (fun _ hf =>
        inverseAtPoles_preserves (physicalRowCurl m₀ U) (restrictTotalDegree (Fin n) ℂ D₀)
          (physicalRowCurl_cut m₀ hm₀ U D₀) _ hf))).comp
    (cutSpaceEquiv n D₀).toLinearMap).restrictScalars ℝ).toContinuousLinearMap

private lemma curlCutInvOp_apply {n : ℕ} (D₀ : ℕ) (m₀ : ℝ) (hm₀ : 0 ≤ m₀)
    (U : Matrix (Fin n) (Fin 2) ℂ) (v : CutSpace n D₀) :
    (cutSpaceEquiv n D₀ (curlCutInvOp D₀ m₀ hm₀ U v)).val =
      originalCurlInverse D₀ m₀ U (cutSpaceEquiv n D₀ v).val := by
  simp only [curlCutInvOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.restrict_apply]

/-- **Pure Stage-A Operator Norm Bound for `originalCurlInverse`**:
From `PhysicalHermiteCurl.physical_hermite_original_curl_gap`, there exists a constant `C_L2 > 0`
depending ONLY on `(n, D₀)` such that for EVERY `m₀ > 0`, positive-definite `U`, and spectral floor
`gap > 0` up to `D₀ + n`, `curlCutInvOp D₀ m₀ hm₀.le U` is the two-sided inverse of
`curlCutOp D₀ m₀ hm₀.le U` with operator norm `≤ C_L2 / (m₀ * gap)`. -/
theorem exists_originalCurlInverse_opNorm_bound (n D₀ : ℕ) :
    ∃ C_L2 : ℝ, 0 < C_L2 ∧
      ∀ (m₀ : ℝ) (hm₀ : 0 < m₀) (U : Matrix (Fin n) (Fin 2) ℂ),
        (twoColumnGram U).PosDef →
        ∀ (gap : ℝ), 0 < gap →
        (∀ u ≤ D₀ + n, ∀ v ≤ D₀ + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U)|) →
        (curlCutOp D₀ m₀ hm₀.le U).comp (curlCutInvOp D₀ m₀ hm₀.le U) = ContinuousLinearMap.id ℝ _ ∧
        (curlCutInvOp D₀ m₀ hm₀.le U).comp (curlCutOp D₀ m₀ hm₀.le U) = ContinuousLinearMap.id ℝ _ ∧
        ‖curlCutInvOp D₀ m₀ hm₀.le U‖ ≤ C_L2 / (m₀ * gap) := by
  classical
  obtain ⟨S, hSorig, hSgap⟩ := physical_hermite_original_curl_gap (n := n)
  obtain ⟨S_inj, hInj, hSorig', _⟩ := physical_hermite_number_symmetric (n := n)
  have hSequal (p : MvPolynomial (Fin n) ℂ) : S p = S_inj p :=
    Lp.ext ((hSorig p).trans (hSorig' p).symm)
  let emb : CutSpace n D₀ →L[ℂ] Lp ℂ 2 (volume : Measure (E n)) :=
    ((S.comp (restrictTotalDegree (Fin n) ℂ D₀).subtype).comp
      (cutSpaceEquiv n D₀).toLinearMap).toContinuousLinearMap
  have hEmbInj : Function.Injective emb := by
    intro u v huv
    apply (cutSpaceEquiv n D₀).injective
    apply Subtype.ext
    apply hInj
    rw [← hSequal, ← hSequal]
    exact huv
  obtain ⟨K_anti, _, hAnti⟩ := emb.toLinearMap.injective_iff_antilipschitz.mp hEmbInj
  have hKpos : (0 : ℝ) < (K_anti : ℝ) + 1 := by positivity
  let C_L2 : ℝ := ((K_anti : ℝ) + 1) * (‖emb‖ + 1)
  have hCL2pos : 0 < C_L2 := by dsimp only [C_L2]; positivity
  refine ⟨C_L2, hCL2pos, ?_⟩
  intro m₀ hm₀ U hGram gap hgap hFloor
  have hNoPole : ∀ u ≤ D₀ + Fintype.card (Fin n), ∀ v ≤ D₀ + Fintype.card (Fin n),
      ((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
        ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U) ≠ 0 := by
    intro u hu v hv
    simp only [Fintype.card_fin] at hu hv
    exact abs_pos.mp (hgap.trans_le (hFloor u hu v hv))
  have hSpec := originalCurlInverse_spec D₀ m₀ hm₀ U hGram hNoPole
  have hRight : (curlCutOp D₀ m₀ hm₀.le U).comp (curlCutInvOp D₀ m₀ hm₀.le U) =
      ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
    rw [ContinuousLinearMap.comp_apply, curlCutOp_apply, curlCutInvOp_apply,
      ContinuousLinearMap.id_apply]
    exact (hSpec (cutSpaceEquiv n D₀ v).val (cutSpaceEquiv n D₀ v).property).2
  have hLeft : (curlCutInvOp D₀ m₀ hm₀.le U).comp (curlCutOp D₀ m₀ hm₀.le U) =
      ContinuousLinearMap.id ℝ _ := by
    have hSurj : Function.Surjective (curlCutOp D₀ m₀ hm₀.le U).toLinearMap := fun v =>
      ⟨curlCutInvOp D₀ m₀ hm₀.le U v,
        congrArg (fun L : CutSpace n D₀ →L[ℝ] CutSpace n D₀ => L v) hRight⟩
    have hInj : Function.Injective (curlCutOp D₀ m₀ hm₀.le U) :=
      LinearMap.injective_iff_surjective.mpr hSurj
    apply ContinuousLinearMap.ext
    intro v
    apply hInj
    have h1 := congrArg (fun L : CutSpace n D₀ →L[ℝ] CutSpace n D₀ => L (curlCutOp D₀ m₀ hm₀.le U v)) hRight
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
  refine ⟨hRight, hLeft, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hCL2pos.le (mul_pos hm₀ hgap).le) fun v => ?_
  let w := curlCutInvOp D₀ m₀ hm₀.le U v
  have hLw : ‖w‖ ≤ ((K_anti : ℝ) + 1) * ‖emb w‖ := by
    have hD := hAnti.le_mul_dist w 0
    simp only [dist_zero_right, map_zero] at hD
    have h1 : ‖w‖ ≤ (K_anti : ℝ) * ‖emb w‖ := hD
    nlinarith [norm_nonneg (emb w)]
  have hEmbW : emb w = S (originalCurlInverse D₀ m₀ U (cutSpaceEquiv n D₀ v).val) := by
    simp only [emb, w, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype, curlCutInvOp_apply]
  have hGapW : m₀ * gap * ‖emb w‖ ≤ ‖emb v‖ := by
    rw [hEmbW]
    exact hSgap D₀ m₀ hm₀ U hGram gap hgap hFloor (cutSpaceEquiv n D₀ v).val (cutSpaceEquiv n D₀ v).property
  have hNormEmbV : ‖emb v‖ ≤ (‖emb‖ + 1) * ‖v‖ := by
    have h1 := emb.le_opNorm v
    nlinarith [norm_nonneg v]
  have hmgPos : 0 < m₀ * gap := mul_pos hm₀ hgap
  have hEmbBound : ‖emb w‖ ≤ (‖emb‖ + 1) * ‖v‖ / (m₀ * gap) :=
    (le_div_iff₀ hmgPos).mpr (by rw [mul_comm]; exact hGapW.trans hNormEmbV)
  calc
    ‖w‖ ≤ ((K_anti : ℝ) + 1) * ‖emb w‖ := hLw
    _ ≤ ((K_anti : ℝ) + 1) * ((‖emb‖ + 1) * ‖v‖ / (m₀ * gap)) :=
        mul_le_mul_of_nonneg_left hEmbBound hKpos.le
    _ = C_L2 / (m₀ * gap) * ‖v‖ := by dsimp only [C_L2]; ring

/-- Auxiliary polynomial bilinear row operator underlying `curlCutBilin`. -/
private def curlRowOp {n : ℕ} (u₁ u₂ : Mat2Vec n) : Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  let gD (a : Fin n → ℂ) : Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
    ∑ i : Fin n, a i • (pderiv i).toLinearMap
  let gA (a : Fin n → ℂ) : Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
    ∑ i : Fin n, conj (a i) • cartesianCreator i
  (gD (fun i => u₁ (i, 1))).comp (gA (fun i => u₂ (i, 0))) -
    (gD (fun i => u₁ (i, 0))).comp (gA (fun i => u₂ (i, 1)))

private lemma curlRowOp_cut {n : ℕ} (D₀ : ℕ) (u₁ u₂ : Mat2Vec n) (f : MvPolynomial (Fin n) ℂ)
    (hf : f ∈ restrictTotalDegree (Fin n) ℂ D₀) :
    curlRowOp u₁ u₂ f ∈ restrictTotalDegree (Fin n) ℂ D₀ := by
  have hTerm (a b : Fin n → ℂ) :
      (∑ i : Fin n, a i • (pderiv i).toLinearMap) ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) ∈
        restrictTotalDegree (Fin n) ℂ D₀ := by
    have hDeg : (∑ j : Fin n, conj (b j) • cartesianCreator j) f ∈ restrictTotalDegree (Fin n) ℂ (D₀ + 1) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (cartesian_mem_higher_degree D₀ j hf)
    have hGD := gaussian_derivative_mem D₀ (1 / 2) a hDeg
    have hEq : gaussianPolynomialDerivative (1 / 2) a ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) =
        (∑ i : Fin n, a i • (pderiv i).toLinearMap) ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) := by
      have hTwo : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      simp only [gaussianPolynomialDerivative, hTwo,
        Real.sqrt_one, Complex.ofReal_one, one_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_C_mul]
      rfl
    rwa [← hEq]
  exact Submodule.sub_mem _ (hTerm _ _) (hTerm _ _)

private lemma cutSpaceEquiv_real_smul {n D₀ : ℕ} (c : ℝ) (v : CutSpace n D₀) :
    (cutSpaceEquiv n D₀ (c • v)).val = (c : ℂ) • (cutSpaceEquiv n D₀ v).val := by
  rw [← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower]

private lemma curlTerm_add_right {n : ℕ} (a b₁ b₂ : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    (∑ i : Fin n, a i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b₁ j + b₂ j) • cartesianCreator j) f) =
      (∑ i : Fin n, a i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b₁ j) • cartesianCreator j) f) +
      (∑ i : Fin n, a i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b₂ j) • cartesianCreator j) f) := by
  have hIn : (∑ j : Fin n, conj (b₁ j + b₂ j) • cartesianCreator j) f =
      (∑ j : Fin n, conj (b₁ j) • cartesianCreator j) f +
      (∑ j : Fin n, conj (b₂ j) • cartesianCreator j) f := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_add, add_smul]
    exact Finset.sum_add_distrib
  rw [hIn, map_add]

private lemma curlTerm_smul_right {n : ℕ} (a : Fin n → ℂ) (c : ℝ) (b : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    (∑ i : Fin n, a i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj ((c : ℂ) * b j) • cartesianCreator j) f) =
      (c : ℂ) • (∑ i : Fin n, a i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) := by
  have hIn : (∑ j : Fin n, conj ((c : ℂ) * b j) • cartesianCreator j) f =
      (c : ℂ) • (∑ j : Fin n, conj (b j) • cartesianCreator j) f := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_mul, Complex.conj_ofReal,
      mul_smul, ← Finset.smul_sum]
  rw [hIn, map_smul]

private lemma curlTerm_add_left {n : ℕ} (a₁ a₂ b : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    (∑ i : Fin n, (a₁ i + a₂ i) • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) =
      (∑ i : Fin n, a₁ i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) +
      (∑ i : Fin n, a₂ i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, add_smul]
  exact Finset.sum_add_distrib

private lemma curlTerm_smul_left {n : ℕ} (c : ℝ) (a b : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    (∑ i : Fin n, ((c : ℂ) * a i) • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) =
      (c : ℂ) • (∑ i : Fin n, a i • (pderiv i).toLinearMap)
        ((∑ j : Fin n, conj (b j) • cartesianCreator j) f) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_smul, ← Finset.smul_sum]

private lemma curlRowOp_add_right {n : ℕ} (u₁ v₁ v₂ : Mat2Vec n) (f : MvPolynomial (Fin n) ℂ) :
    curlRowOp u₁ (v₁ + v₂) f = curlRowOp u₁ v₁ f + curlRowOp u₁ v₂ f := by
  dsimp only [curlRowOp, LinearMap.sub_apply, LinearMap.comp_apply]
  have h0 (j : Fin n) : (v₁ + v₂) (j, 0) = v₁ (j, 0) + v₂ (j, 0) := rfl
  have h1 (j : Fin n) : (v₁ + v₂) (j, 1) = v₁ (j, 1) + v₂ (j, 1) := rfl
  simp_rw [h0, h1]
  rw [curlTerm_add_right, curlTerm_add_right]
  abel

private lemma curlRowOp_smul_right {n : ℕ} (u₁ : Mat2Vec n) (c : ℝ) (v : Mat2Vec n) (f : MvPolynomial (Fin n) ℂ) :
    curlRowOp u₁ (c • v) f = ((c : ℝ) : ℂ) • curlRowOp u₁ v f := by
  dsimp only [curlRowOp, LinearMap.sub_apply, LinearMap.comp_apply]
  have h0 (j : Fin n) : (c • v) (j, 0) = (c : ℂ) * v (j, 0) := by rw [PiLp.smul_apply, Complex.real_smul]
  have h1 (j : Fin n) : (c • v) (j, 1) = (c : ℂ) * v (j, 1) := by rw [PiLp.smul_apply, Complex.real_smul]
  simp_rw [h0, h1]
  rw [curlTerm_smul_right, curlTerm_smul_right, ← smul_sub]

private lemma curlRowOp_add_left {n : ℕ} (u₁ u₂ v : Mat2Vec n) (f : MvPolynomial (Fin n) ℂ) :
    curlRowOp (u₁ + u₂) v f = curlRowOp u₁ v f + curlRowOp u₂ v f := by
  dsimp only [curlRowOp, LinearMap.sub_apply, LinearMap.comp_apply]
  have h0 (i : Fin n) : (u₁ + u₂) (i, 0) = u₁ (i, 0) + u₂ (i, 0) := rfl
  have h1 (i : Fin n) : (u₁ + u₂) (i, 1) = u₁ (i, 1) + u₂ (i, 1) := rfl
  simp_rw [h0, h1]
  rw [curlTerm_add_left, curlTerm_add_left]
  abel

private lemma curlRowOp_smul_left {n : ℕ} (c : ℝ) (u v : Mat2Vec n) (f : MvPolynomial (Fin n) ℂ) :
    curlRowOp (c • u) v f = ((c : ℝ) : ℂ) • curlRowOp u v f := by
  dsimp only [curlRowOp, LinearMap.sub_apply, LinearMap.comp_apply]
  have h0 (i : Fin n) : (c • u) (i, 0) = (c : ℂ) * u (i, 0) := by rw [PiLp.smul_apply, Complex.real_smul]
  have h1 (i : Fin n) : (c • u) (i, 1) = (c : ℂ) * u (i, 1) := by rw [PiLp.smul_apply, Complex.real_smul]
  simp_rw [h0, h1]
  rw [curlTerm_smul_left, curlTerm_smul_left, ← smul_sub]

/-- Bilinear structure of `curlCutOp D₀ m₀ hm₀ (mat2OfVec u)` as `(2 * m₀) • B_curl u u`. -/
private def curlCutBilin {n : ℕ} (D₀ : ℕ) :
    Mat2Vec n →L[ℝ] Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] CutSpace n D₀) :=
  let toCLM (u₁ u₂ : Mat2Vec n) : CutSpace n D₀ →L[ℝ] CutSpace n D₀ :=
    ((((cutSpaceEquiv n D₀).symm.toLinearMap.comp ((curlRowOp u₁ u₂).restrict (curlRowOp_cut D₀ u₁ u₂))).comp
      (cutSpaceEquiv n D₀).toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have hToCLM (u₁ u₂ : Mat2Vec n) (p : CutSpace n D₀) :
      (cutSpaceEquiv n D₀ (toCLM u₁ u₂ p)).val = curlRowOp u₁ u₂ (cutSpaceEquiv n D₀ p).val := by
    simp only [toCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.restrict_apply]
  let linRight (u₁ : Mat2Vec n) : Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] CutSpace n D₀) :=
    LinearMap.toContinuousLinearMap
      { toFun := toCLM u₁
        map_add' := fun v₁ v₂ => by
          apply ContinuousLinearMap.ext; intro p
          apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
          rw [_root_.add_apply, map_add, Submodule.coe_add, hToCLM, hToCLM, hToCLM, curlRowOp_add_right]
        map_smul' := fun c v => by
          apply ContinuousLinearMap.ext; intro p
          apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
          rw [RingHom.id_apply, _root_.smul_apply, cutSpaceEquiv_real_smul, hToCLM, hToCLM, curlRowOp_smul_right] }
  LinearMap.toContinuousLinearMap
    { toFun := linRight
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro p
        apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
        simp only [linRight, _root_.add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, map_add, Submodule.coe_add, hToCLM]
        exact curlRowOp_add_left u₁ u₂ v (cutSpaceEquiv n D₀ p).val
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro p
        apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
        simp only [linRight, RingHom.id_apply, _root_.smul_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        rw [cutSpaceEquiv_real_smul, hToCLM, hToCLM, curlRowOp_smul_left] }

private lemma curlCutBilin_apply {n : ℕ} (D₀ : ℕ) (u₁ u₂ : Mat2Vec n) (p : CutSpace n D₀) :
    (cutSpaceEquiv n D₀ (curlCutBilin D₀ u₁ u₂ p)).val =
      curlRowOp u₁ u₂ (cutSpaceEquiv n D₀ p).val := by
  simp only [curlCutBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.restrict_apply]

private lemma curlCutOp_eq_smul_bilin {n : ℕ} (D₀ : ℕ) (m₀ : ℝ) (hm₀ : 0 ≤ m₀) (u : Mat2Vec n) :
    curlCutOp D₀ m₀ hm₀ (mat2OfVec u) = (2 * m₀) • curlCutBilin D₀ u u := by
  apply ContinuousLinearMap.ext; intro p
  apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
  rw [curlCutOp_apply, _root_.smul_apply, cutSpaceEquiv_real_smul, curlCutBilin_apply]
  have hSq : (Real.sqrt (2 * m₀) : ℂ) * (Real.sqrt (2 * m₀) : ℂ) = ((2 * m₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hPair (a b : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
      gaussianPolynomialDerivative m₀ a (gaussianPolynomialAdjoint m₀ b f) =
        ((2 * m₀ : ℝ) : ℂ) •
          ((∑ i : Fin n, a i • (pderiv i).toLinearMap) ((∑ j : Fin n, conj (b j) • cartesianCreator j) f)) := by
    let r : ℂ := (Real.sqrt (2 * m₀) : ℝ)
    let g : MvPolynomial (Fin n) ℂ := (∑ j : Fin n, conj (b j) • cartesianCreator j) f
    have hAdj : gaussianPolynomialAdjoint m₀ b f = r • g := by
      change r • ∑ j : Fin n, C (conj (b j)) * polynomialCreation j f =
        r • (∑ j : Fin n, conj (b j) • cartesianCreator j) f
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← smul_eq_C_mul]
      rfl
    rw [hAdj]
    change r • ∑ i : Fin n, C (a i) * pderiv i (r • g) =
      ((2 * m₀ : ℝ) : ℂ) • (∑ i : Fin n, a i • (pderiv i).toLinearMap) g
    have hP (i : Fin n) : C (a i) * pderiv i (r • g) = r • (a i • pderiv i g) := by
      rw [← smul_eq_C_mul, (pderiv i).map_smul, smul_comm]
    simp_rw [hP]
    rw [← Finset.smul_sum, smul_smul, hSq]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  change gaussianPolynomialDerivative m₀ ((mat2OfVec u).col 1)
      (gaussianPolynomialAdjoint m₀ ((mat2OfVec u).col 0) (cutSpaceEquiv n D₀ p).val) -
    gaussianPolynomialDerivative m₀ ((mat2OfVec u).col 0)
      (gaussianPolynomialAdjoint m₀ ((mat2OfVec u).col 1) (cutSpaceEquiv n D₀ p).val) = _
  rw [hPair, hPair, ← smul_sub]
  rfl

/-- **Quantitative Resolvent Derivative Bound for `originalCurlInverse`**:
For ANY smooth matrix field `U : E_dom → Mat2Vec n` on open `Ω` with `Z ⊆ Ω`, `‖U x‖ ≤ M_U`,
`w^j * ‖D^j U x‖ ≤ M_dU * gap` (`1 ≤ j ≤ K`), `0 < gap ≤ 1`, and spectral floor `gap` up to
`D₀ + n`, the finite curl inverse `curlCutInvOp D₀ m₀ ∘ mat2OfVec ∘ U` satisfies
`w^k * ‖D^k (curlCutInvOp D₀ m₀ ∘ U) x‖ ≤ C_curl / (m₀ * gap)` for ALL `k ≤ K` with a pure
Stage-A constant `C_curl` independent of `(m₀, gap, w, Ω, Z, U)`! -/
theorem originalCurlInverse_resolvent_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n D₀ K : ℕ) (M_U M_dU : ℝ) (hMU : 0 ≤ M_U) (hMdU : 0 ≤ M_dU) :
    ∃ C_curl : ℝ, 0 < C_curl ∧
      ∀ {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ (w : {r : ℝ // 0 < r}) (m₀ gap : ℝ) (hm₀ : 0 < m₀), 0 < gap → gap ≤ 1 →
      ∀ (U : E_dom → Mat2Vec n), ContDiffOn ℝ ∞ U Ω →
      (∀ x ∈ Ω, (twoColumnGram (mat2OfVec (U x))).PosDef) →
      (∀ x ∈ Ω, ∀ u ≤ D₀ + n, ∀ v ≤ D₀ + n,
        gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x))) +
          ((v : ℝ) + 1) * spectralMinus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x)))|) →
      (∀ x ∈ Z, ‖U x‖ ≤ M_U) →
      (∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Z, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j U x‖ ≤ M_dU * gap) →
      ContDiffOn ℝ ∞ (fun x => curlCutInvOp D₀ m₀ hm₀.le (mat2OfVec (U x))) Ω ∧
      WeightedJetBound K w Z (fun x => curlCutInvOp D₀ m₀ hm₀.le (mat2OfVec (U x)))
        (C_curl / (m₀ * gap)) := by
  obtain ⟨C_L2, hCL2, hOpNorm⟩ := exists_originalCurlInverse_opNorm_bound n D₀
  let : NormedAddCommGroup (CutSpace n D₀ →L[ℝ] CutSpace n D₀) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (CutSpace n D₀ →L[ℝ] CutSpace n D₀) := inferInstance
  let : NormedAddCommGroup (Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] CutSpace n D₀)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] CutSpace n D₀)) := inferInstance
  let : NormedAddCommGroup (Mat2Vec n →L[ℝ] Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] CutSpace n D₀)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (Mat2Vec n →L[ℝ] Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] CutSpace n D₀)) :=
    inferInstance
  let B := curlCutBilin (n := n) D₀
  let B_norm : ℝ := ‖B‖ + 1
  have hBnormPos : 0 < B_norm := by dsimp only [B_norm]; positivity
  let M_T : ℝ := C_L2 * (2 * B_norm * (2 : ℝ) ^ K * (2 * M_U + M_dU) * M_dU)
  have hMT : 0 ≤ M_T := by dsimp only [M_T]; positivity
  refine ⟨resolventJetCoeff M_T K * C_L2,
    mul_pos (zero_lt_one.trans_le (resolventJetCoeff_ge_one M_T K)) hCL2, ?_⟩
  intro Ω Z opΩ hZΩ w m₀ gap hm₀ hgap hgap1 U hUsmooth hGram hFloor hU0 hUd
  let T : E_dom → (CutSpace n D₀ →L[ℝ] CutSpace n D₀) :=
    fun x => curlCutOp D₀ m₀ hm₀.le (mat2OfVec (U x))
  let R : E_dom → (CutSpace n D₀ →L[ℝ] CutSpace n D₀) :=
    fun x => curlCutInvOp D₀ m₀ hm₀.le (mat2OfVec (U x))
  have hTeq : T = fun x => (2 * m₀) • B (U x) (U x) := by
    funext x; exact curlCutOp_eq_smul_bilin D₀ m₀ hm₀.le (U x)
  have hTsmooth : ContDiffOn ℝ ∞ T Ω := by
    rw [hTeq]
    exact (((B.contDiff.comp_contDiffOn hUsmooth).clm_apply hUsmooth).const_smul (2 * m₀))
  have hBunit : ‖B_norm⁻¹ • B‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBnormPos.le)]
    have hLe : ‖B‖ ≤ B_norm := by dsimp only [B_norm]; linarith
    exact (inv_mul_le_iff₀ hBnormPos).mpr (by simpa only [mul_one] using hLe)
  have hTd : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Z,
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j T x‖ ≤ M_T / (C_L2 / (m₀ * gap)) := by
    intro j hj1 hjK x hx
    have hBil := (B_norm⁻¹ • B).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      (hUsmooth.of_le (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
      (hUsmooth.of_le (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
      opΩ.uniqueDiffOn (hZΩ hx) le_rfl hBunit
    simp_rw [iteratedFDerivWithin_of_isOpen _ opΩ (hZΩ hx)] at hBil
    have hScaleEq : T = fun y => (2 * m₀ * B_norm) • ((B_norm⁻¹ • B) (U y) (U y)) := by
      rw [hTeq]; funext y
      simp only [_root_.smul_apply, smul_smul]
      congr 1; field_simp [hBnormPos.ne']
    have hNormT : ‖iteratedFDeriv ℝ j T x‖ =
        (2 * m₀ * B_norm) * ‖iteratedFDeriv ℝ j (fun y => (B_norm⁻¹ • B) (U y) (U y)) x‖ := by
      rw [hScaleEq]
      have hSmAt : ContDiffAt ℝ j (fun y => (B_norm⁻¹ • B) (U y) (U y)) x :=
        ((((B_norm⁻¹ • B).contDiff.comp_contDiffOn hUsmooth).clm_apply hUsmooth).contDiffAt
          (opΩ.mem_nhds (hZΩ hx))).of_le (by simp : (j : WithTop ℕ∞) ≤ ∞)
      have hSM := iteratedFDeriv_const_smul_apply' (a := 2 * m₀ * B_norm) hSmAt
      rw [hSM, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hNormT]
    have hTerm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
        (w : ℝ) ^ j * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i U x‖ * ‖iteratedFDeriv ℝ (j - i) U x‖) ≤
          (j.choose i : ℝ) * ((2 * M_U + M_dU) * M_dU * gap) := by
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hSplit : (w : ℝ) ^ j = (w : ℝ) ^ i * (w : ℝ) ^ (j - i) := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      have hFact : (w : ℝ) ^ j * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i U x‖ * ‖iteratedFDeriv ℝ (j - i) U x‖) =
          (j.choose i : ℝ) * (((w : ℝ) ^ i * ‖iteratedFDeriv ℝ i U x‖) *
            ((w : ℝ) ^ (j - i) * ‖iteratedFDeriv ℝ (j - i) U x‖)) := by
        rw [hSplit]; ring
      rw [hFact]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : ‖iteratedFDeriv ℝ 0 U x‖ ≤ M_U := by
          simpa only [norm_iteratedFDeriv_zero] using hU0 x hx
        have hRight := hUd j hj1 hjK x hx
        simp only [pow_zero, one_mul, Nat.sub_zero]
        calc
          ‖iteratedFDeriv ℝ 0 U x‖ * ((w : ℝ) ^ j * ‖iteratedFDeriv ℝ j U x‖)
            ≤ M_U * (M_dU * gap) :=
              mul_le_mul hj0 hRight (mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _)) hMU
          _ ≤ (2 * M_U + M_dU) * M_dU * gap := by nlinarith [mul_nonneg hMdU hgap.le]
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have hLeft := hUd i hi1 (hij.trans hjK) x hx
        by_cases hijEq : i = j
        · subst hijEq
          have hR0 : (w : ℝ) ^ (i - i) * ‖iteratedFDeriv ℝ (i - i) U x‖ ≤ M_U := by
            rw [Nat.sub_self, pow_zero, one_mul, norm_iteratedFDeriv_zero]
            exact hU0 x hx
          calc
            ((w : ℝ) ^ i * ‖iteratedFDeriv ℝ i U x‖) * ((w : ℝ) ^ (i - i) * ‖iteratedFDeriv ℝ (i - i) U x‖)
              ≤ (M_dU * gap) * M_U :=
                mul_le_mul hLeft hR0 (mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _))
                  (mul_nonneg hMdU hgap.le)
            _ ≤ (2 * M_U + M_dU) * M_dU * gap := by nlinarith [mul_nonneg hMdU hgap.le]
        · have hji1 : 1 ≤ j - i := by omega
          have hRight := hUd (j - i) hji1 ((Nat.sub_le j i).trans hjK) x hx
          have hGapSq : M_dU * gap ≤ M_dU := mul_le_of_le_one_right hMdU hgap1
          calc
            ((w : ℝ) ^ i * ‖iteratedFDeriv ℝ i U x‖) * ((w : ℝ) ^ (j - i) * ‖iteratedFDeriv ℝ (j - i) U x‖)
              ≤ (M_dU * gap) * (M_dU * gap) :=
                mul_le_mul hLeft hRight (mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _))
                  (mul_nonneg hMdU hgap.le)
            _ ≤ M_dU * (M_dU * gap) := mul_le_mul_of_nonneg_right hGapSq (mul_nonneg hMdU hgap.le)
            _ ≤ (2 * M_U + M_dU) * M_dU * gap := by nlinarith [mul_nonneg hMdU hgap.le]
    have hSum : (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => (B_norm⁻¹ • B) (U y) (U y)) x‖ ≤
        (2 : ℝ) ^ K * ((2 * M_U + M_dU) * M_dU * gap) := by
      calc
        (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => (B_norm⁻¹ • B) (U y) (U y)) x‖
          ≤ (w : ℝ) ^ j * ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i U x‖ * ‖iteratedFDeriv ℝ (j - i) U x‖ :=
            mul_le_mul_of_nonneg_left hBil (pow_nonneg w.property.le _)
        _ = ∑ i ∈ Finset.range (j + 1),
              (w : ℝ) ^ j * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i U x‖ * ‖iteratedFDeriv ℝ (j - i) U x‖) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((2 * M_U + M_dU) * M_dU * gap) :=
            Finset.sum_le_sum hTerm
        _ = (2 : ℝ) ^ j * ((2 * M_U + M_dU) * M_dU * gap) := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose j
        _ ≤ (2 : ℝ) ^ K * ((2 * M_U + M_dU) * M_dU * gap) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjK) (by positivity)
    have hRhs : M_T / (C_L2 / (m₀ * gap)) =
        (2 * m₀ * B_norm) * ((2 : ℝ) ^ K * ((2 * M_U + M_dU) * M_dU * gap)) := by
      dsimp only [M_T]
      field_simp [hCL2.ne', hm₀.ne', hgap.ne']
    rw [hRhs]
    calc
      (w : ℝ) ^ j * ((2 * m₀ * B_norm) * ‖iteratedFDeriv ℝ j (fun y => (B_norm⁻¹ • B) (U y) (U y)) x‖)
        = (2 * m₀ * B_norm) * ((w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => (B_norm⁻¹ • B) (U y) (U y)) x‖) := by ring
      _ ≤ (2 * m₀ * B_norm) * ((2 : ℝ) ^ K * ((2 * M_U + M_dU) * M_dU * gap)) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
  have hRes := iteratedFDeriv_resolvent_bound opΩ hZΩ T R hTsmooth
    (fun x hx => (hOpNorm m₀ hm₀ (mat2OfVec (U x)) (hGram x hx) gap hgap (hFloor x hx)).1)
    (fun x hx => (hOpNorm m₀ hm₀ (mat2OfVec (U x)) (hGram x hx) gap hgap (hFloor x hx)).2.1)
    w K (div_pos hCL2 (mul_pos hm₀ hgap)) hMT
    (fun x hx => (hOpNorm m₀ hm₀ (mat2OfVec (U x)) (hGram x (hZΩ hx)) gap hgap (hFloor x (hZΩ hx))).2.2)
    hTd
  refine ⟨hRes.1, ?_⟩
  simpa only [mul_div_assoc] using hRes.2

end OriginalCurlResolvent

/-! ## Section 3: Quantitative `cartesianPrimitive`, `transportPair`, & `normalizedCoefficients` Bounds -/

section QuantitativeRecursion

/-- Two-by-two Gram matrix of `U : Mat2Vec n` as a real-linear map on `EuclideanSpace ℂ (Fin 2)`. -/
def gram2CLM {n : ℕ} (u : Mat2Vec n) :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  let G := twoColumnGram (mat2OfVec u)
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (G *ᵥ (fun j => v j))
      map_add' := fun v₁ v₂ => by
        ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply,
          Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }

private lemma gram2CLM_invertible_and_norm {n : ℕ} (u : Mat2Vec n) {c_U : ℝ} (hcU : 0 < c_U)
    (hLow : ∀ v : EuclideanSpace ℂ (Fin 2),
      c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re) :
    (gram2CLM u).IsInvertible ∧ ‖(gram2CLM u).inverse‖ ≤ c_U⁻¹ := by
  have hCoerc (v : EuclideanSpace ℂ (Fin 2)) : c_U * ‖v‖ ≤ ‖gram2CLM u v‖ := by
    by_cases hv : v = 0
    · subst hv; simp
    · have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hInn : (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re ≤
          ‖v‖ * ‖gram2CLM u v‖ := by
        have hEq : (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)) =
            inner ℂ v (gram2CLM u v) := by
          simp only [PiLp.inner_apply, gram2CLM, dotProduct, Pi.star_apply, RCLike.inner_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hEq]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm v (gram2CLM u v))
      have hSq : c_U * ‖v‖ ^ 2 ≤ ‖v‖ * ‖gram2CLM u v‖ := (hLow v).trans hInn
      nlinarith
  have hInj : Function.Injective (gram2CLM u) := by
    intro v₁ v₂ h
    have hSub : gram2CLM u (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
    have h0 := hCoerc (v₁ - v₂)
    rw [hSub, norm_zero] at h0
    have hN0 : ‖v₁ - v₂‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hN0)
  have hSurj : Function.Surjective (gram2CLM u).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hInj
  let eLin : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    LinearEquiv.ofBijective (gram2CLM u).toLinearMap ⟨hInj, hSurj⟩
  let R_inv : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    eLin.symm.toLinearMap.toContinuousLinearMap
  have hTR : (gram2CLM u).comp R_inv = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2)) := by
    apply ContinuousLinearMap.ext; intro w
    change eLin (eLin.symm w) = w
    exact eLin.apply_symm_apply w
  have hRT : R_inv.comp (gram2CLM u) = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2)) := by
    apply ContinuousLinearMap.ext; intro w
    change eLin.symm (eLin w) = w
    exact eLin.symm_apply_apply w
  have hInv : (gram2CLM u).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hTR hRT
  refine ⟨hInv, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hcU.le) fun w => ?_⟩
  have h1 := hCoerc ((gram2CLM u).inverse w)
  rw [hInv.self_apply_inverse] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcU.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hcU.ne', one_mul] at h2

/-- Bilinear smoothness of `gram2CLM`. -/
private def gram2Bilin (n : ℕ) :
    Mat2Vec n →L[ℝ] Mat2Vec n →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :=
  let form (u₁ u₂ : Mat2Vec n) : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 (fun i => ∑ j : Fin 2, (∑ k : Fin n, conj (u₁ (k, i)) * u₂ (k, j)) * v j)
        map_add' := fun v₁ v₂ => by
          ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext i
          simp only [PiLp.smul_apply, Complex.real_smul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
  let linR (u₁ : Mat2Vec n) : Mat2Vec n →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := form u₁
        map_add' := fun v₁ v₂ => by
          apply ContinuousLinearMap.ext; intro w; ext i
          simp only [_root_.add_apply, form, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          apply ContinuousLinearMap.ext; intro w; ext i
          simp only [form, RingHom.id_apply, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply, Complex.real_smul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
  LinearMap.toContinuousLinearMap
    { toFun := linR
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro w; ext i
        simp only [linR, form, _root_.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro w; ext i
        simp only [linR, form, RingHom.id_apply, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply, Complex.real_smul,
          map_mul, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }

private lemma gram2CLM_eq_bilin {n : ℕ} (u : Mat2Vec n) :
    gram2CLM u = gram2Bilin n u u := by
  apply ContinuousLinearMap.ext; intro v; ext i
  simp only [gram2CLM, gram2Bilin, twoColumnGram, mat2OfVec, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]

/-- Entrywise coefficient norm on `MvPolynomial (Fin n) ℂ` cut at total degree `D₀`. -/
def polyCutNorm {n : ℕ} (D₀ : ℕ) (p : MvPolynomial (Fin n) ℂ) : ℝ :=
  ‖WithLp.toLp 2 (fun e : CutExp n D₀ => p.coeff (cutExpToFinsupp e))‖

theorem polyCutNorm_nonneg {n : ℕ} (D₀ : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    0 ≤ polyCutNorm D₀ p := norm_nonneg _

theorem coeff_norm_le_polyCutNorm {n : ℕ} {D₀ : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (e : CutExp n D₀) : ‖p.coeff (cutExpToFinsupp e)‖ ≤ polyCutNorm D₀ p := by
  exact PiLp.norm_apply_le (WithLp.toLp 2 (fun e' : CutExp n D₀ => p.coeff (cutExpToFinsupp e'))) e

theorem coeff_norm_le_polyCutNorm_of_deg {n : ℕ} {D₀ : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ D₀) (s : Fin n →₀ ℕ) :
    ‖p.coeff s‖ ≤ polyCutNorm D₀ p := by
  by_cases hs : s.sum (fun _ k => k) ≤ D₀
  · have hSumFin : ∑ i : Fin n, s i ≤ D₀ := by
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
    let e₀ : CutExp n D₀ :=
      ⟨fun i => ⟨s i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (s j))
        (Finset.mem_univ i)).trans hSumFin)⟩, hSumFin⟩
    have he₀ : cutExpToFinsupp e₀ = s := by ext i; rfl
    rw [← he₀]
    exact coeff_norm_le_polyCutNorm e₀
  · have h0 : p.coeff s = 0 := by
      by_contra hne
      exact hs ((le_totalDegree (mem_support_iff.mpr hne)).trans hp)
    rw [h0, norm_zero]
    exact polyCutNorm_nonneg D₀ p

private lemma gDer_add_col {n : ℕ} (u₁ u₂ : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialDerivative 1 ((mat2OfVec (u₁ + u₂)).col j) f =
      gaussianPolynomialDerivative 1 ((mat2OfVec u₁).col j) f +
      gaussianPolynomialDerivative 1 ((mat2OfVec u₂).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u₁ (i, j) + u₂ (i, j)) * pderiv i f =
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u₁ (i, j)) * pderiv i f +
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u₂ (i, j)) * pderiv i f
  simp only [map_add, add_mul, Finset.sum_add_distrib, smul_add]

private lemma gDer_smul_col {n : ℕ} (c : ℝ) (u : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialDerivative 1 ((mat2OfVec (c • u)).col j) f =
      ((c : ℝ) : ℂ) • gaussianPolynomialDerivative 1 ((mat2OfVec u).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C ((c : ℂ) * u (i, j)) * pderiv i f =
    (c : ℂ) • (((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u (i, j)) * pderiv i f)
  simp only [map_mul, mul_assoc]
  simp only [← smul_eq_C_mul, ← Finset.smul_sum]
  rw [smul_comm]

private lemma gAdj_add_col {n : ℕ} (u₁ u₂ : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialAdjoint 1 ((mat2OfVec (u₁ + u₂)).col j) f =
      gaussianPolynomialAdjoint 1 ((mat2OfVec u₁).col j) f +
      gaussianPolynomialAdjoint 1 ((mat2OfVec u₂).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u₁ (i, j) + u₂ (i, j))) * polynomialCreation i f =
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u₁ (i, j))) * polynomialCreation i f +
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u₂ (i, j))) * polynomialCreation i f
  simp only [map_add, add_mul, Finset.sum_add_distrib, smul_add]

private lemma gAdj_smul_col {n : ℕ} (c : ℝ) (u : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialAdjoint 1 ((mat2OfVec (c • u)).col j) f =
      ((c : ℝ) : ℂ) • gaussianPolynomialAdjoint 1 ((mat2OfVec u).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj ((c : ℂ) * u (i, j))) * polynomialCreation i f =
    (c : ℂ) • (((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u (i, j))) * polynomialCreation i f)
  simp only [map_mul, Complex.conj_ofReal, mul_assoc]
  simp only [← smul_eq_C_mul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Quantitative Stage-A operator-norm bound on `cartesianPrimitive` and `transportPair`
at fixed `m = 1`: linear in `1 + gap⁻¹`! -/
theorem exists_transportPair_opNorm_bound (n D₀ : ℕ) (M_U c_U : ℝ) (hMU : 0 ≤ M_U) (hcU : 0 < c_U) :
    ∃ C_pair : ℝ, 0 < C_pair ∧
      ∀ (U : Matrix (Fin n) (Fin 2) ℂ),
        ‖vecOfMat2 U‖ ≤ M_U →
        (twoColumnGram U).PosDef →
        (∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram U *ᵥ (fun j => v j)).re) →
        ∀ (gap : ℝ), 0 < gap →
        (∀ u ≤ D₀ + n, ∀ v ≤ D₀ + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U)|) →
        ∀ g₁ g₂ : MvPolynomial (Fin n) ℂ,
          g₁.totalDegree ≤ D₀ + 1 → g₂.totalDegree ≤ D₀ + 1 →
          let sol := transportPair D₀ 1 U g₁ g₂
          polyCutNorm D₀ sol.2 ≤ C_pair * (1 + gap⁻¹) * max (polyCutNorm (D₀ + 1) g₁) (polyCutNorm (D₀ + 1) g₂) ∧
          polyCutNorm (D₀ + 2) sol.1 ≤ C_pair * (1 + gap⁻¹) * max (polyCutNorm (D₀ + 1) g₁) (polyCutNorm (D₀ + 1) g₂) := by
  classical
  obtain ⟨C_L2, hCL2, hCurlNorm⟩ := exists_originalCurlInverse_opNorm_bound n D₀
  -- Step 1: Compactness on Stage-A box `K_U = {u : Mat2Vec n | ‖u‖ ≤ M_U ∧ c_U ≤ λ_min(twoColumnGram u)}`
  let K_U : Set (Mat2Vec n) :=
    Metric.closedBall 0 M_U ∩
      {u | ∀ v : EuclideanSpace ℂ (Fin 2),
        c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re}
  have hKUcomp : IsCompact K_U := by
    refine (isCompact_closedBall (0 : Mat2Vec n) M_U).inter_right ?_
    have hEq : {u : Mat2Vec n | ∀ v : EuclideanSpace ℂ (Fin 2),
        c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re} =
        ⋂ v : EuclideanSpace ℂ (Fin 2),
          {u : Mat2Vec n | c_U * ‖v‖ ^ 2 ≤
            (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re} := by
      ext u; simp
    rw [hEq]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    have hCont : Continuous (fun u : Mat2Vec n =>
        inner ℂ v (gram2CLM u v)) := by
      have hG : Continuous (fun u : Mat2Vec n => gram2CLM u) := by
        simp_rw [gram2CLM_eq_bilin]
        exact ((gram2Bilin n).continuous.comp continuous_id).clm_apply continuous_id
      exact continuous_const.inner (hG.clm_apply continuous_const)
    refine Complex.continuous_re.comp (hCont.congr fun u => ?_)
    simp only [PiLp.inner_apply, gram2CLM, dotProduct, Pi.star_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Step 2: Uniform opNorm bounds on `g₁, g₂ ↦ gD(r) g₂ - gD(s) g₁`, `gA`, and `cartesianPrimitive` on `K_U`
  let derOp (u : Mat2Vec n) (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) : CutSpace n D₀ :=
    let g₁ := (cutSpaceEquiv n (D₀ + 1) p.1).val
    let g₂ := (cutSpaceEquiv n (D₀ + 1) p.2).val
    let h1 := gaussian_derivative_mem D₀ 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n (D₀ + 1) p.2).property
    let h2 := gaussian_derivative_mem D₀ 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n (D₀ + 1) p.1).property
    (cutSpaceEquiv n D₀).symm ⟨gaussianPolynomialDerivative 1 ((mat2OfVec u).col 0) g₂ -
      gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) g₁, Submodule.sub_mem _ h1 h2⟩
  have hDerOpEval (u : Mat2Vec n) (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) :
      (cutSpaceEquiv n D₀ (derOp u p)).val =
        gaussianPolynomialDerivative 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n (D₀ + 1) p.2).val -
        gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n (D₀ + 1) p.1).val := by
    simp only [derOp, LinearEquiv.apply_symm_apply]
  let derCLM (u : Mat2Vec n) : (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) →L[ℝ] CutSpace n D₀ :=
    LinearMap.toContinuousLinearMap
      { toFun := derOp u
        map_add' := fun p q => by
          apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
          rw [map_add, Submodule.coe_add, hDerOpEval, hDerOpEval, hDerOpEval,
            Prod.fst_add, Prod.snd_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add,
            map_add, map_add]
          abel
        map_smul' := fun c p => by
          apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
          rw [RingHom.id_apply, cutSpaceEquiv_real_smul c (derOp u p), hDerOpEval, hDerOpEval,
            Prod.smul_fst, Prod.smul_snd, cutSpaceEquiv_real_smul, cutSpaceEquiv_real_smul,
            map_smul, map_smul, smul_sub] }
  have hDerApply (u : Mat2Vec n) (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) :
      (cutSpaceEquiv n D₀ (derCLM u p)).val =
        gaussianPolynomialDerivative 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n (D₀ + 1) p.2).val -
        gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n (D₀ + 1) p.1).val := by
    simp only [derCLM, derOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply]
  have hDerCont : Continuous (fun u : Mat2Vec n => ‖derCLM u‖) := by
    refine continuous_norm.comp ?_
    let L : Mat2Vec n →L[ℝ] ((CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) →L[ℝ] CutSpace n D₀) :=
      LinearMap.toContinuousLinearMap
        { toFun := derCLM
          map_add' := fun u₁ u₂ => by
            apply ContinuousLinearMap.ext; intro p
            apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
            rw [_root_.add_apply, map_add, Submodule.coe_add, hDerApply, hDerApply, hDerApply,
              gDer_add_col, gDer_add_col]
            abel
          map_smul' := fun c u => by
            apply ContinuousLinearMap.ext; intro p
            apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
            rw [RingHom.id_apply, _root_.smul_apply, cutSpaceEquiv_real_smul, hDerApply, hDerApply,
              gDer_smul_col, gDer_smul_col, smul_sub] }
    exact L.continuous
  obtain ⟨M_der, hMder⟩ := hKUcomp.bddAbove_image hDerCont.continuousOn
  -- Adjoint operator `(u, y) ↦ (gA(r) y, gA(s) y)`
  let adjOp (u : Mat2Vec n) (y : CutSpace n D₀) : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1) :=
    ( (cutSpaceEquiv n (D₀ + 1)).symm ⟨gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n D₀ y).val,
        gaussian_adjoint_mem D₀ 1 _ (cutSpaceEquiv n D₀ y).property⟩,
      (cutSpaceEquiv n (D₀ + 1)).symm ⟨gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n D₀ y).val,
        gaussian_adjoint_mem D₀ 1 _ (cutSpaceEquiv n D₀ y).property⟩ )
  have hAdjOpEval1 (u : Mat2Vec n) (y : CutSpace n D₀) :
      (cutSpaceEquiv n (D₀ + 1) (adjOp u y).1).val =
        gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n D₀ y).val := by
    simp only [adjOp, LinearEquiv.apply_symm_apply]
  have hAdjOpEval2 (u : Mat2Vec n) (y : CutSpace n D₀) :
      (cutSpaceEquiv n (D₀ + 1) (adjOp u y).2).val =
        gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n D₀ y).val := by
    simp only [adjOp, LinearEquiv.apply_symm_apply]
  let adjCLM (u : Mat2Vec n) : CutSpace n D₀ →L[ℝ] (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := adjOp u
        map_add' := fun y₁ y₂ => by
          apply Prod.ext
          · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
            rw [Prod.fst_add, map_add, Submodule.coe_add, hAdjOpEval1, hAdjOpEval1, hAdjOpEval1,
              map_add, Submodule.coe_add, map_add]
          · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
            rw [Prod.snd_add, map_add, Submodule.coe_add, hAdjOpEval2, hAdjOpEval2, hAdjOpEval2,
              map_add, Submodule.coe_add, map_add]
        map_smul' := fun c y => by
          apply Prod.ext
          · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
            rw [RingHom.id_apply, Prod.smul_fst, cutSpaceEquiv_real_smul c (adjOp u y).1,
              hAdjOpEval1, hAdjOpEval1, cutSpaceEquiv_real_smul, map_smul]
          · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
            rw [RingHom.id_apply, Prod.smul_snd, cutSpaceEquiv_real_smul c (adjOp u y).2,
              hAdjOpEval2, hAdjOpEval2, cutSpaceEquiv_real_smul, map_smul] }
  have hAdjApply1 (u : Mat2Vec n) (y : CutSpace n D₀) :
      (cutSpaceEquiv n (D₀ + 1) (adjCLM u y).1).val =
        gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n D₀ y).val := by
    simp only [adjCLM, adjOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply]
  have hAdjApply2 (u : Mat2Vec n) (y : CutSpace n D₀) :
      (cutSpaceEquiv n (D₀ + 1) (adjCLM u y).2).val =
        gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n D₀ y).val := by
    simp only [adjCLM, adjOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply]
  have hAdjCont : Continuous (fun u : Mat2Vec n => ‖adjCLM u‖) := by
    refine continuous_norm.comp ?_
    let L : Mat2Vec n →L[ℝ] (CutSpace n D₀ →L[ℝ] (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1))) :=
      LinearMap.toContinuousLinearMap
        { toFun := adjCLM
          map_add' := fun u₁ u₂ => by
            apply ContinuousLinearMap.ext; intro y
            apply Prod.ext
            · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
              rw [_root_.add_apply, Prod.fst_add, map_add, Submodule.coe_add, hAdjApply1, hAdjApply1, hAdjApply1,
                gAdj_add_col]
            · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
              rw [_root_.add_apply, Prod.snd_add, map_add, Submodule.coe_add, hAdjApply2, hAdjApply2, hAdjApply2,
                gAdj_add_col]
          map_smul' := fun c u => by
            apply ContinuousLinearMap.ext; intro y
            apply Prod.ext
            · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
              rw [RingHom.id_apply, _root_.smul_apply, Prod.smul_fst, cutSpaceEquiv_real_smul,
                hAdjApply1, hAdjApply1, gAdj_smul_col]
            · apply (cutSpaceEquiv n (D₀ + 1)).injective; apply Subtype.ext
              rw [RingHom.id_apply, _root_.smul_apply, Prod.smul_snd, cutSpaceEquiv_real_smul,
                hAdjApply2, hAdjApply2, gAdj_smul_col] }
    exact L.continuous
  obtain ⟨M_adj, hMadj⟩ := hKUcomp.bddAbove_image hAdjCont.continuousOn
  -- Cartesian primitive operator on `K_U`: continuous in `u ∈ K_U` because `(twoColumnGram u)⁻¹` is continuous!
  let dualMat (u : Mat2Vec n) : Matrix (Fin 2) (Fin n) ℂ :=
    (twoColumnGram (mat2OfVec u))⁻¹ * (mat2OfVec u)ᴴ
  let primCut (u : Mat2Vec n) (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) : CutSpace n (D₀ + 2) :=
    WithLp.toLp 2 (fun e : CutExp n (D₀ + 2) =>
      (cartesianPrimitive (D₀ + 1) 1 (mat2OfVec u) (dualMat u)
        (cutSpaceEquiv n (D₀ + 1) p.1).val (cutSpaceEquiv n (D₀ + 1) p.2).val).coeff (cutExpToFinsupp e))
  let primCLM (u : Mat2Vec n) : (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) →L[ℝ] CutSpace n (D₀ + 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := primCut u
        map_add' := fun p q => by
          ext e
          have hSliceAdd : ∀ (T : Module.End ℂ (MvPolynomial (Fin n) ℂ)) (v : MvPolynomial (Fin n) ℂ)
              (N k : ℕ) (a b : MvPolynomial (Fin n) ℂ),
              slicePrimitive T v N k (a + b) = slicePrimitive T v N k a + slicePrimitive T v N k b := by
            intro T v N; induction N with
            | zero => intro k a b; simp [slicePrimitive]
            | succ N ih =>
              intro k a b
              simp only [slicePrimitive, mul_add, map_add, ih, ← smul_add]
              congr 1; abel
          simp only [primCut, cartesianPrimitive, Prod.fst_add, Prod.snd_add, map_add,
            Submodule.coe_add, hSliceAdd, PiLp.add_apply]
          have hSub : (cutSpaceEquiv n (D₀ + 1) p.2).val + (cutSpaceEquiv n (D₀ + 1) q.2).val -
              (gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) _ +
                gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) _) =
              ((cutSpaceEquiv n (D₀ + 1) p.2).val - gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) _) +
              ((cutSpaceEquiv n (D₀ + 1) q.2).val - gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) _) := by
            abel
          rw [hSub, hSliceAdd]
          simp only [MvPolynomial.coeff_add]
          ring
        map_smul' := fun c p => by
          ext e
          have hSliceSmul : ∀ (T : Module.End ℂ (MvPolynomial (Fin n) ℂ)) (v : MvPolynomial (Fin n) ℂ)
              (N k : ℕ) (a : MvPolynomial (Fin n) ℂ),
              slicePrimitive T v N k ((c : ℂ) • a) = (c : ℂ) • slicePrimitive T v N k a := by
            intro T v N; induction N with
            | zero => intro k a; simp [slicePrimitive]
            | succ N ih =>
              intro k a
              simp only [slicePrimitive, map_smul, mul_smul_comm, ih, ← smul_sub, smul_comm ((c : ℂ))]
          dsimp only [primCut, cartesianPrimitive, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          rw [← Complex.coe_smul c p.1, ← Complex.coe_smul c p.2, map_smul, map_smul,
            Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
            hSliceSmul, map_smul, ← smul_sub, hSliceSmul, ← smul_add]
          simp only [MvPolynomial.coeff_smul, PiLp.smul_apply, Complex.real_smul, smul_eq_mul] }
  have hPrimCont : ContinuousOn (fun u : Mat2Vec n => ‖primCLM u‖) K_U := by
    have hDetNe (u : Mat2Vec n) (hu : u ∈ K_U) : (twoColumnGram (mat2OfVec u)).det ≠ 0 := by
      have hI := (gram2CLM_invertible_and_norm u hcU hu.2).1
      intro h0
      have hKer := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      obtain ⟨v, hvNe, hv0⟩ := hKer
      let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
      have hw0 : gram2CLM u w = 0 := by
        ext i; exact congrFun hv0 i
      have hEq0 : w = 0 := by
        have := congrArg (gram2CLM u).inverse hw0
        rw [hI.inverse_apply_self, map_zero] at this
        exact this
      exact hvNe (funext fun i => congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z i) hEq0)
    have hGramEntry (i j : Fin 2) : ContinuousOn (fun u : Mat2Vec n => twoColumnGram (mat2OfVec u) i j) K_U := by
      simp only [twoColumnGram, mat2OfVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      exact continuousOn_finsetSum _ fun k _ =>
        (Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ (k, i))).continuousOn.mul
          (PiLp.continuous_apply 2 _ (k, j)).continuousOn
    have hDetCont : ContinuousOn (fun u : Mat2Vec n => (twoColumnGram (mat2OfVec u)).det) K_U := by
      simp only [Matrix.det_fin_two]
      exact ((hGramEntry 0 0).mul (hGramEntry 1 1)).sub ((hGramEntry 0 1).mul (hGramEntry 1 0))
    have hInvEntry (i t : Fin 2) : ContinuousOn (fun u : Mat2Vec n => (twoColumnGram (mat2OfVec u))⁻¹ i t) K_U := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      refine (hDetCont.inv₀ hDetNe).mul ?_
      simp only [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases t <;> first | exact hGramEntry _ _ | exact (hGramEntry _ _).neg
    have hDualCont (i : Fin 2) (j : Fin n) : ContinuousOn (fun u : Mat2Vec n => dualMat u i j) K_U := by
      simp only [dualMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, mat2OfVec]
      exact continuousOn_finsetSum _ fun t _ =>
        (hInvEntry i t).mul (Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ (j, t))).continuousOn
    -- On finite-dimensional `CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)`, entrywise continuity gives CLM continuity!
    have hEntryCont (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) (e : CutExp n (D₀ + 2)) :
        ContinuousOn (fun u : Mat2Vec n => primCLM u p e) K_U := by
      have hDerOn (a : Mat2Vec n → Fin n → ℂ) (f : Mat2Vec n → MvPolynomial (Fin n) ℂ)
          (ha : ∀ i, ContinuousOn (fun u => a u i) K_U)
          (hf : ∀ s, ContinuousOn (fun u => (f u).coeff s) K_U) (t : Fin n →₀ ℕ) :
          ContinuousOn (fun u => (gaussianPolynomialDerivative 1 (a u) (f u)).coeff t) K_U := by
        change ContinuousOn (fun u => (((Real.sqrt (2 * 1) : ℂ) •
          ∑ i : Fin n, C (a u i) * pderiv i (f u)).coeff t)) K_U
        simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_pderiv, smul_eq_mul]
        exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
          (ha i).mul ((hf (t + Finsupp.single i 1)).mul continuousOn_const))
      have hSliceCont : ∀ (N k : ℕ) (a : Mat2Vec n → Fin n → ℂ) (coord : Mat2Vec n → MvPolynomial (Fin n) ℂ)
          (f : Mat2Vec n → MvPolynomial (Fin n) ℂ),
          (∀ i, ContinuousOn (fun u => a u i) K_U) →
          (∀ s, ContinuousOn (fun u => (coord u).coeff s) K_U) →
          (∀ s, ContinuousOn (fun u => (f u).coeff s) K_U) →
          ∀ s, ContinuousOn (fun u => (slicePrimitive (gaussianPolynomialDerivative 1 (a u)) (coord u) N k (f u)).coeff s) K_U := by
        intro N; induction N with
        | zero => intro k a coord f _ _ _ s; simp [slicePrimitive]; exact continuousOn_const
        | succ N ih =>
          intro k a coord f ha hc hf s
          have hPow : ∀ r, ∀ t, ContinuousOn (fun u => ((coord u) ^ r).coeff t) K_U := by
            intro r; induction r with
            | zero => intro t; simp [coeff_one]; exact continuousOn_const
            | succ r ihr =>
              intro t
              simp only [pow_succ, coeff_mul]
              exact continuousOn_finsetSum _ fun x _ => (ihr x.1).mul (hc x.2)
          have hMul : ∀ t, ContinuousOn (fun u => ((coord u) ^ (k + 1) * f u).coeff t) K_U := by
            intro t
            simp only [coeff_mul]
            exact continuousOn_finsetSum _ fun x _ => (hPow (k + 1) x.1).mul (hf x.2)
          have hRec := ih (k + 1) a coord (fun u => gaussianPolynomialDerivative 1 (a u) (f u)) ha hc
            (hDerOn a f ha hf) s
          simp only [slicePrimitive, MvPolynomial.coeff_smul, MvPolynomial.coeff_sub, smul_eq_mul]
          exact continuousOn_const.mul ((hMul s).sub hRec)
      have hCoordCont (j : Fin 2) (s : Fin n →₀ ℕ) :
          ContinuousOn (fun u => (sliceCoordinate 1 (dualMat u) j).coeff s) K_U := by
        change ContinuousOn (fun u => (((Real.sqrt (2 * 1) : ℂ)⁻¹ •
          ∑ i : Fin n, C (dualMat u j i) * X i).coeff s)) K_U
        simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, smul_eq_mul]
        exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => (hDualCont j i).mul continuousOn_const)
      have hColCont (j : Fin 2) (i : Fin n) : ContinuousOn (fun u : Mat2Vec n => (mat2OfVec u).col j i) K_U :=
        (PiLp.continuous_apply 2 _ (i, j)).continuousOn
      have hA := hSliceCont (D₀ + 2) 0 (fun u => (mat2OfVec u).col 0)
        (fun u => sliceCoordinate 1 (dualMat u) 0) (fun _ => (cutSpaceEquiv n (D₀ + 1) p.1).val)
        (hColCont 0) (hCoordCont 0) (fun _ => continuousOn_const)
      have hSub (s : Fin n →₀ ℕ) :
          ContinuousOn (fun u => ((cutSpaceEquiv n (D₀ + 1) p.2).val -
            gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1)
              (slicePrimitive (gaussianPolynomialDerivative 1 ((mat2OfVec u).col 0))
                (sliceCoordinate 1 (dualMat u) 0) (D₀ + 2) 0 (cutSpaceEquiv n (D₀ + 1) p.1).val)).coeff s) K_U := by
        simp only [MvPolynomial.coeff_sub]
        exact continuousOn_const.sub (hDerOn _ _ (hColCont 1) hA s)
      have hB := hSliceCont (D₀ + 2) 0 (fun u => (mat2OfVec u).col 1)
        (fun u => sliceCoordinate 1 (dualMat u) 1) _ (hColCont 1) (hCoordCont 1) hSub
      dsimp only [primCLM, primCut, cartesianPrimitive, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      simp only [MvPolynomial.coeff_add]
      exact (hA _).add (hB _)
    have hMapCont : ContinuousOn primCLM K_U := by
      let bas := Module.finBasis ℝ (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1))
      let evalEquiv : ((CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) →L[ℝ] CutSpace n (D₀ + 2)) ≃L[ℝ]
          (Fin (Module.finrank ℝ (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1))) → CutSpace n (D₀ + 2)) :=
        LinearEquiv.toContinuousLinearEquiv
          { toFun := fun L i => L (bas i)
            invFun := fun f => (bas.constr ℝ f).toContinuousLinearMap
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun L => by
              apply ContinuousLinearMap.ext; intro p
              rw [← bas.sum_repr p, map_sum, LinearMap.coe_toContinuousLinearMap', map_sum]
              refine Finset.sum_congr rfl fun i _ => by simp [map_smul]
            right_inv := fun f => by
              funext i; simp }
      have hComp : ContinuousOn (evalEquiv ∘ primCLM) K_U := by
        refine continuousOn_pi.mpr fun i => ?_
        refine (PiLp.continuous_toLp 2 (fun _ : CutExp n (D₀ + 2) => ℂ)).continuousOn.comp
          (continuousOn_pi.mpr fun e => hEntryCont (bas i) e) (mapsTo_univ _ _)
      have hBack := evalEquiv.symm.continuous.continuousOn.comp hComp (mapsTo_univ _ _)
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hBack
    exact continuous_norm.continuousOn.comp hMapCont (mapsTo_image _ _)
  obtain ⟨M_prim, hMprim⟩ := hKUcomp.bddAbove_image hPrimCont
  let mDer := max 0 M_der
  let mAdj := max 0 M_adj
  let mPrim := max 0 M_prim
  let C_pair : ℝ := max (C_L2 * mDer) (mPrim * (1 + mAdj * C_L2 * mDer)) + 1
  have hCpairPos : 0 < C_pair := by dsimp only [C_pair]; positivity
  refine ⟨C_pair, hCpairPos, ?_⟩
  intro U hUnorm hGram hLow gap hgap hFloor g₁ g₂ hg₁ hg₂ sol
  have huMem : vecOfMat2 U ∈ K_U := ⟨by simpa only [mem_closedBall, dist_zero_right] using hUnorm, hLow⟩
  have hD : ‖derCLM (vecOfMat2 U)‖ ≤ mDer := (hMder ⟨vecOfMat2 U, huMem, rfl⟩).trans (le_max_right _ _)
  have hA : ‖adjCLM (vecOfMat2 U)‖ ≤ mAdj := (hMadj ⟨vecOfMat2 U, huMem, rfl⟩).trans (le_max_right _ _)
  have hP : ‖primCLM (vecOfMat2 U)‖ ≤ mPrim := (hMprim ⟨vecOfMat2 U, huMem, rfl⟩).trans (le_max_right _ _)
  let p₁ : CutSpace n (D₀ + 1) := (cutSpaceEquiv n (D₀ + 1)).symm ⟨g₁, (mem_restrictTotalDegree _ _ _).mpr hg₁⟩
  let p₂ : CutSpace n (D₀ + 1) := (cutSpaceEquiv n (D₀ + 1)).symm ⟨g₂, (mem_restrictTotalDegree _ _ _).mpr hg₂⟩
  have hNormPair : ‖(p₁, p₂)‖ = max (polyCutNorm (D₀ + 1) g₁) (polyCutNorm (D₀ + 1) g₂) := rfl
  let M_g := max (polyCutNorm (D₀ + 1) g₁) (polyCutNorm (D₀ + 1) g₂)
  have hMg : 0 ≤ M_g := (polyCutNorm_nonneg (D₀ + 1) g₁).trans (le_max_left _ _)
  have hCurl := (hCurlNorm 1 zero_lt_one U hGram gap hgap hFloor).2.2
  rw [one_mul] at hCurl
  let yVec : CutSpace n D₀ := curlCutInvOp D₀ 1 zero_le_one U (derCLM (vecOfMat2 U) (p₁, p₂))
  have hySub : (cutSpaceEquiv n D₀ yVec).val = sol.2 := by
    rw [show yVec = curlCutInvOp D₀ 1 zero_le_one U (derCLM (vecOfMat2 U) (p₁, p₂)) from rfl,
      curlCutInvOp_apply, hDerApply]
    simp only [p₁, p₂, LinearEquiv.apply_symm_apply, mat2OfVec_vecOfMat2]
    rfl
  have hyEq : polyCutNorm D₀ sol.2 = ‖yVec‖ := by
    have hBack : yVec = WithLp.toLp 2 (fun e : CutExp n D₀ => sol.2.coeff (cutExpToFinsupp e)) := by
      rw [← hySub]; exact ((cutSpaceEquiv n D₀).symm_apply_apply yVec).symm
    rw [hBack]; rfl
  have hyBound : ‖yVec‖ ≤ C_L2 * mDer * gap⁻¹ * M_g := by
    calc
      ‖yVec‖ ≤ ‖curlCutInvOp D₀ 1 zero_le_one U‖ * ‖derCLM (vecOfMat2 U) (p₁, p₂)‖ :=
        (curlCutInvOp D₀ 1 zero_le_one U).le_opNorm _
      _ ≤ (C_L2 / gap) * (mDer * M_g) :=
        mul_le_mul hCurl (((derCLM (vecOfMat2 U)).le_opNorm (p₁, p₂)).trans
          (mul_le_mul_of_nonneg_right hD (by rw [hNormPair]; exact hMg))) (norm_nonneg _)
          (div_nonneg hCL2.le hgap.le)
      _ = C_L2 * mDer * gap⁻¹ * M_g := by ring
  let rhsVec : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1) := (p₁, p₂) + adjCLM (vecOfMat2 U) yVec
  have hSol1Eq : polyCutNorm (D₀ + 2) sol.1 = ‖primCLM (vecOfMat2 U) rhsVec‖ := by
    have hFst : (cutSpaceEquiv n (D₀ + 1) rhsVec.1).val = g₁ + gaussianPolynomialAdjoint 1 (U.col 0) sol.2 := by
      simp only [rhsVec, Prod.fst_add, map_add, Submodule.coe_add, hAdjApply1, p₁,
        LinearEquiv.apply_symm_apply, mat2OfVec_vecOfMat2, hySub]
    have hSnd : (cutSpaceEquiv n (D₀ + 1) rhsVec.2).val = g₂ + gaussianPolynomialAdjoint 1 (U.col 1) sol.2 := by
      simp only [rhsVec, Prod.snd_add, map_add, Submodule.coe_add, hAdjApply2, p₂,
        LinearEquiv.apply_symm_apply, mat2OfVec_vecOfMat2, hySub]
    change polyCutNorm (D₀ + 2) sol.1 = ‖WithLp.toLp 2 (fun e : CutExp n (D₀ + 2) =>
      (cartesianPrimitive (D₀ + 1) 1 U ((twoColumnGram U)⁻¹ * Uᴴ)
        (cutSpaceEquiv n (D₀ + 1) rhsVec.1).val (cutSpaceEquiv n (D₀ + 1) rhsVec.2).val).coeff (cutExpToFinsupp e))‖
    rw [hFst, hSnd]; rfl
  have hRhsBound : ‖rhsVec‖ ≤ (1 + mAdj * C_L2 * mDer * gap⁻¹) * M_g := by
    have h1 : ‖rhsVec‖ ≤ ‖(p₁, p₂)‖ + ‖adjCLM (vecOfMat2 U) yVec‖ := norm_add_le _ _
    have h2 : ‖adjCLM (vecOfMat2 U) yVec‖ ≤ mAdj * (C_L2 * mDer * gap⁻¹ * M_g) :=
      ((adjCLM (vecOfMat2 U)).le_opNorm yVec).trans
        (mul_le_mul hA hyBound (norm_nonneg _) (le_max_left _ _))
    rw [hNormPair] at h1
    linarith
  have hGapInvLe : gap⁻¹ ≤ 1 + gap⁻¹ := by linarith
  have h1Gap : 1 ≤ 1 + gap⁻¹ := by linarith [inv_pos.mpr hgap]
  refine ⟨?_, ?_⟩
  · rw [hyEq]
    calc
      ‖yVec‖ ≤ C_L2 * mDer * gap⁻¹ * M_g := hyBound
      _ ≤ C_L2 * mDer * (1 + gap⁻¹) * M_g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGapInvLe (by positivity)) hMg
      _ ≤ C_pair * (1 + gap⁻¹) * M_g := by
          have hLe : C_L2 * mDer ≤ C_pair := (le_max_left _ _).trans (by dsimp only [C_pair]; linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLe (by positivity)) hMg
  · rw [hSol1Eq]
    have hNormSol1 : ‖primCLM (vecOfMat2 U) rhsVec‖ ≤ mPrim * ((1 + mAdj * C_L2 * mDer * gap⁻¹) * M_g) :=
      ((primCLM (vecOfMat2 U)).le_opNorm rhsVec).trans
        (mul_le_mul hP hRhsBound (norm_nonneg _) (le_max_left _ _))
    have hBr : 1 + mAdj * C_L2 * mDer * gap⁻¹ ≤ (1 + mAdj * C_L2 * mDer) * (1 + gap⁻¹) := by
      have hnn : 0 ≤ mAdj * C_L2 * mDer := by positivity
      nlinarith [inv_pos.mpr hgap]
    calc
      ‖primCLM (vecOfMat2 U) rhsVec‖ ≤ mPrim * ((1 + mAdj * C_L2 * mDer * gap⁻¹) * M_g) := hNormSol1
      _ ≤ mPrim * (((1 + mAdj * C_L2 * mDer) * (1 + gap⁻¹)) * M_g) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBr hMg) (le_max_left _ _)
      _ = (mPrim * (1 + mAdj * C_L2 * mDer)) * (1 + gap⁻¹) * M_g := by ring
      _ ≤ C_pair * (1 + gap⁻¹) * M_g := by
          have hLe : mPrim * (1 + mAdj * C_L2 * mDer) ≤ C_pair :=
            (le_max_right _ _).trans (by dsimp only [C_pair]; linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLe (by positivity)) hMg

end QuantitativeRecursion

/-! ## Section 4: Quantitative Moving-Kernel Dual Jets & Stage-A Universal Box Elimination -/

section PreStateUniversalBox

variable {n k : ℕ} {M S τ κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] [Fintype κ] [DecidableEq κ]

/-- Operator norm bound on `(metricRowGram A B).inverse` directly from `‖A‖` and
`‖metricRowRightInverse A B‖`: `‖(metricRowGram A B).inverse‖ ≤ ‖A‖ * ‖metricRowRightInverse A B‖^2`. -/
theorem norm_metricRowGram_inverse_le {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V ≃L[ℝ] StrongDual ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < A v v)
    (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    ‖(metricRowGram A B).inverse‖ ≤ ‖A.toContinuousLinearMap‖ * ‖metricRowRightInverse A B‖ ^ 2 := by
  let R := metricRowRightInverse A B
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hRight : B (R u) = u := metricRowRightInverse_rightInverse A hpos B hs u
  have hEval : ((metricRowGram A B).inverse w) u = A (R w) (R u) := by
    conv_lhs => rw [← hRight]
    have hAR : A (R w) = metricRowTranspose B ((metricRowGram A B).inverse w) := by
      change A (A.symm (metricRowTranspose B ((metricRowGram A B).inverse w))) = _
      exact A.apply_symm_apply _
    rw [hAR]; rfl
  rw [hEval]
  calc
    ‖A (R w) (R u)‖ ≤ ‖A (R w)‖ * ‖R u‖ := (A (R w)).le_opNorm (R u)
    _ ≤ (‖A.toContinuousLinearMap‖ * ‖R w‖) * (‖R‖ * ‖u‖) :=
        mul_le_mul (A.toContinuousLinearMap.le_opNorm (R w)) (R.le_opNorm u) (norm_nonneg _) (by positivity)
    _ ≤ (‖A.toContinuousLinearMap‖ * (‖R‖ * ‖w‖)) * (‖R‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (R.le_opNorm w) (ContinuousLinearMap.opNorm_nonneg _)) (by positivity)
    _ = ‖A.toContinuousLinearMap‖ * ‖R‖ ^ 2 * ‖w‖ * ‖u‖ := by ring

/-- **Pre-State Moving-Kernel & Dual-Frame `ForcingJet` Bounds (`room_kernel_dual_forcingJet`)**:
Replaces the late-room `IsCompact A` constants `P₁` in `exists_ordinary_pivot_outer_metric_jets`
with 100% pre-state constants `(C_rows, C_dual)` computed strictly from `(J, met, M_row, R_B, B_ker)`
via `FundedTailInverse.ForcingJet.exists_funded_inverse_price`! -/
theorem room_kernel_dual_forcingJet
    (J : ℕ) (met : S ≃L[ℝ] StrongDual ℝ S)
    (M_row R_B B_ker : ℝ) (hMrow : 0 ≤ M_row) (hRB : 0 ≤ R_B) (hBker : 0 ≤ B_ker) :
    ∃ C_rows C_dual : ℝ, 0 ≤ C_rows ∧ 0 ≤ C_dual ∧
      ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
        («D» : NormalMeanChart S k F e σ),
        «D».metric = (fun _ => met) →
        ∀ (z₀ : E n) (O Z : Set (E n)), IsOpen O → z₀ ∈ Z → Z ⊆ O → O ⊆ «D».domain →
        ∀ (w : {r : ℝ // 0 < r}),
        ForcingJet J w O Z «D».row M_row →
        (∀ y ∈ Z, ‖metricRowRightInverse met («D».row y)‖ ≤ R_B) →
        (∀ y ∈ O,
          let P := fun x => ContinuousLinearMap.id ℝ S -
            (metricRowRightInverse met («D».row x)).comp («D».row x)
          ‖(P y).comp (P z₀) + (ContinuousLinearMap.id ℝ S - P y).comp (ContinuousLinearMap.id ℝ S - P z₀) -
            ContinuousLinearMap.id ℝ S‖ ≤ 1 / 2) →
        ∀ (basis : Module.Basis κ ℝ («D».row z₀).ker),
          (∀ a, ‖(basis a : S)‖ ≤ B_ker) →
          (∀ a, ‖(basis.coord a).toContinuousLinearMap‖ ≤ B_ker) →
        ∃ dual : κ → E n → StrongDual ℝ S,
          (∀ a, ForcingJet J w O Z (fun y => materialKernelRows «D» z₀ basis y a) C_rows) ∧
          (∀ a, ForcingJet J w O Z (dual a) C_dual) ∧
          ∀ y ∈ O, ∀ t : S,
            t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
              ∑ a, dual a y t • materialKernelRows «D» z₀ basis y a := by
  classical
  let stdMet : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  obtain ⟨C_tr, hCtr, hTrans⟩ := exists_metricRowRightInverse_transfer_price (W := E k)
    stdMet (fun v hv => real_inner_self_pos.mpr hv)
  let R_std : ℝ := (1 + C_tr) * R_B
  have hRstd : 0 ≤ R_std := by dsimp only [R_std]; positivity
  -- Gram jet bound for any metric `A`: `B ∘ A⁻¹ ∘ Bᵀ`
  let gramBound (A : S ≃L[ℝ] StrongDual ℝ S) : ℝ :=
    (2 : ℝ) ^ J * M_row * ((‖A.symm.toContinuousLinearMap‖ + 1) * M_row)
  let invGramCap (A : S ≃L[ℝ] StrongDual ℝ S) (R_cap : ℝ) : ℝ :=
    ‖A.toContinuousLinearMap‖ * R_cap ^ 2
  obtain ⟨K_Gmet, hKGmet, hInvGmet⟩ := ForcingJet.exists_funded_inverse_price (n := n)
    (V := StrongDual ℝ (E k)) (W := E k) J (gramBound met) (invGramCap met R_B)
  obtain ⟨K_Gstd, hKGstd, hInvGstd⟩ := ForcingJet.exists_funded_inverse_price (n := n)
    (V := StrongDual ℝ (E k)) (W := E k) J (gramBound stdMet) (invGramCap stdMet R_std)
  let R_jet (A : S ≃L[ℝ] StrongDual ℝ S) (K_G : ℝ) : ℝ :=
    (‖A.symm.toContinuousLinearMap‖ + 1) * ((2 : ℝ) ^ J * M_row * K_G)
  let P_jet (A : S ≃L[ℝ] StrongDual ℝ S) (K_G : ℝ) : ℝ :=
    1 + (2 : ℝ) ^ J * R_jet A K_G * M_row
  let P_met_cap : ℝ := P_jet met K_Gmet
  let Q_std_cap : ℝ := P_jet stdMet K_Gstd
  have hPmetNN : 0 ≤ P_met_cap := by dsimp only [P_met_cap, P_jet, R_jet]; positivity
  have hQstdNN : 0 ≤ Q_std_cap := by dsimp only [Q_std_cap, P_jet, R_jet]; positivity
  let A_cap : ℝ := P_met_cap * (1 + R_B * M_row) + (1 + P_met_cap) * (1 + (1 + R_B * M_row))
  obtain ⟨K_Ainv, hKAinv, hInvA⟩ := ForcingJet.exists_funded_inverse_price (n := n)
    (V := S) (W := S) J A_cap 2
  let C_rows : ℝ := P_met_cap * B_ker
  let C_dual : ℝ := (B_ker * (1 + R_B * M_row)) * ((2 : ℝ) ^ J * K_Ainv * Q_std_cap)
  refine ⟨C_rows, C_dual, by dsimp only [C_rows]; positivity, by dsimp only [C_dual]; positivity, ?_⟩
  intro F e σ «D» hMetEq z₀ O Z opO hz₀Z hZO hOsub w hRowJet hRbound hProjHalf basis hBnorm hCnorm
  have hz₀O : z₀ ∈ O := hZO hz₀Z
  -- Helper: `ForcingJet J w O Z` for `metricKernelProjection A («D».row y)`
  have hProjJet (A : S ≃L[ℝ] StrongDual ℝ S) (hApos : ∀ v : S, v ≠ 0 → 0 < A v v)
      (R_cap K_G : ℝ) (hRcap : ∀ y ∈ Z, ‖metricRowRightInverse A («D».row y)‖ ≤ R_cap)
      (hInvG : ∀ (L : E n → StrongDual ℝ (E k) →L[ℝ] E k),
        ForcingJet J w O Z L (gramBound A) →
        (∀ y ∈ O, (L y).IsInvertible) → (∀ y ∈ Z, ‖(L y).inverse‖ ≤ invGramCap A R_cap) →
        ForcingJet J w O Z (fun y => (L y).inverse) K_G) :
      ForcingJet J w O Z (fun y => ContinuousLinearMap.id ℝ S -
        (metricRowRightInverse A («D».row y)).comp («D».row y)) (P_jet A K_G) := by
    let : NormedAddCommGroup (StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S) := inferInstance
    let : NormedAddCommGroup ((S →L[ℝ] E k) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedAddCommGroup (StrongDual ℝ (E k) →L[ℝ] S) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (StrongDual ℝ (E k) →L[ℝ] S) := inferInstance
    let : NormedAddCommGroup ((StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let trMap : (S →L[ℝ] E k) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S) :=
      LinearMap.toContinuousLinearMap
        { toFun := metricRowTranspose
          map_add' := fun _ _ => by ext f v; simp [metricRowTranspose]
          map_smul' := fun _ _ => by ext f v; simp [metricRowTranspose] }
    have hTrNorm : ‖trMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun f => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg f)) fun v => ?_
      calc
        ‖f (B v)‖ ≤ ‖f‖ * ‖B v‖ := f.le_opNorm (B v)
        _ ≤ ‖f‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg f)
        _ = ‖B‖ * ‖f‖ * ‖v‖ := by ring
    have hTrJet : ForcingJet J w O Z (fun y => metricRowTranspose («D».row y)) M_row :=
      (ForcingJet.linear opO hZO trMap hRowJet).increase
        ((mul_le_mul_of_nonneg_right hTrNorm hMrow).trans_eq (one_mul _))
    let postAsymm : (StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] S) :=
      ContinuousLinearMap.compL ℝ (StrongDual ℝ (E k)) (StrongDual ℝ S) S A.symm.toContinuousLinearMap
    have hPostNorm : ‖postAsymm‖ ≤ ‖A.symm.toContinuousLinearMap‖ + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
      calc
        ‖A.symm.toContinuousLinearMap.comp L‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A.symm.toContinuousLinearMap‖ + 1) * ‖L‖ := by nlinarith [norm_nonneg L]
    have hAsymmTr : ForcingJet J w O Z
        (fun y => A.symm.toContinuousLinearMap.comp (metricRowTranspose («D».row y)))
        ((‖A.symm.toContinuousLinearMap‖ + 1) * M_row) :=
      (ForcingJet.linear opO hZO postAsymm hTrJet).increase
        (mul_le_mul_of_nonneg_right hPostNorm hMrow)
    let : NormedAddCommGroup (StrongDual ℝ (E k) →L[ℝ] E k) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (StrongDual ℝ (E k) →L[ℝ] E k) := inferInstance
    let : NormedAddCommGroup ((StrongDual ℝ (E k) →L[ℝ] S) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] E k)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ ((StrongDual ℝ (E k) →L[ℝ] S) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] E k)) :=
      inferInstance
    let : NormedAddCommGroup
        ((S →L[ℝ] E k) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] S) →L[ℝ] (StrongDual ℝ (E k) →L[ℝ] E k)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hCompL : ‖ContinuousLinearMap.compL ℝ (StrongDual ℝ (E k)) S (E k)‖ ≤ 1 :=
      ContinuousLinearMap.norm_compL_le ℝ (StrongDual ℝ (E k)) S (E k)
    have hGramJet : ForcingJet J w O Z (fun y => metricRowGram A («D».row y)) (gramBound A) := by
      have hBil := JetBudget.bilinear opO hZO (ContinuousLinearMap.compL ℝ (StrongDual ℝ (E k)) S (E k))
        hCompL ⟨hRowJet.smooth.of_le (by simp), hRowJet.budget.2⟩
        ⟨hAsymmTr.smooth.of_le (by simp), hAsymmTr.budget.2⟩
      exact ⟨hRowJet.smooth.clm_comp hAsymmTr.smooth, hBil.1, hBil.2⟩
    have hGramInv : ForcingJet J w O Z (fun y => (metricRowGram A («D».row y)).inverse) K_G :=
      hInvG (fun y => metricRowGram A («D».row y)) hGramJet
        (fun y hy => metricRowGram_isInvertible A hApos («D».row y) («D».onto y (hOsub hy)))
        (fun y hy => (norm_metricRowGram_inverse_le A hApos («D».row y) («D».onto y (hOsub (hZO hy)))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRcap y hy) 2)
            (ContinuousLinearMap.opNorm_nonneg _)))
    let : NormedAddCommGroup (E k →L[ℝ] StrongDual ℝ (E k)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (E k →L[ℝ] StrongDual ℝ (E k)) := inferInstance
    let : NormedAddCommGroup (E k →L[ℝ] StrongDual ℝ S) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (E k →L[ℝ] StrongDual ℝ S) := inferInstance
    let : NormedAddCommGroup ((E k →L[ℝ] StrongDual ℝ (E k)) →L[ℝ] (E k →L[ℝ] StrongDual ℝ S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ ((E k →L[ℝ] StrongDual ℝ (E k)) →L[ℝ] (E k →L[ℝ] StrongDual ℝ S)) :=
      inferInstance
    let : NormedAddCommGroup
        ((StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ S) →L[ℝ]
          (E k →L[ℝ] StrongDual ℝ (E k)) →L[ℝ] (E k →L[ℝ] StrongDual ℝ S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hCompL2 : ‖ContinuousLinearMap.compL ℝ (E k) (StrongDual ℝ (E k)) (StrongDual ℝ S)‖ ≤ 1 :=
      ContinuousLinearMap.norm_compL_le ℝ (E k) (StrongDual ℝ (E k)) (StrongDual ℝ S)
    have hTrInv : ForcingJet J w O Z
        (fun y => (metricRowTranspose («D».row y)).comp (metricRowGram A («D».row y)).inverse)
        ((2 : ℝ) ^ J * M_row * K_G) := by
      have hBil := JetBudget.bilinear opO hZO
        (ContinuousLinearMap.compL ℝ (E k) (StrongDual ℝ (E k)) (StrongDual ℝ S)) hCompL2
        ⟨hTrJet.smooth.of_le (by simp), hTrJet.budget.2⟩
        ⟨hGramInv.smooth.of_le (by simp), hGramInv.budget.2⟩
      exact ⟨hTrJet.smooth.clm_comp hGramInv.smooth, hBil.1, hBil.2⟩
    let : NormedAddCommGroup (E k →L[ℝ] S) := ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (E k →L[ℝ] S) := inferInstance
    let : NormedAddCommGroup ((E k →L[ℝ] StrongDual ℝ S) →L[ℝ] (E k →L[ℝ] S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let postAsymm2 : (E k →L[ℝ] StrongDual ℝ S) →L[ℝ] (E k →L[ℝ] S) :=
      ContinuousLinearMap.compL ℝ (E k) (StrongDual ℝ S) S A.symm.toContinuousLinearMap
    have hPostNorm2 : ‖postAsymm2‖ ≤ ‖A.symm.toContinuousLinearMap‖ + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
      calc
        ‖A.symm.toContinuousLinearMap.comp L‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A.symm.toContinuousLinearMap‖ + 1) * ‖L‖ := by nlinarith [norm_nonneg L]
    have hRjet : ForcingJet J w O Z (fun y => metricRowRightInverse A («D».row y)) (R_jet A K_G) :=
      (ForcingJet.linear opO hZO postAsymm2 hTrInv).increase
        (mul_le_mul_of_nonneg_right hPostNorm2 hTrInv.budget.2.1)
    let : NormedAddCommGroup (S →L[ℝ] S) := ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ (S →L[ℝ] S) := inferInstance
    let : NormedAddCommGroup ((S →L[ℝ] E k) →L[ℝ] (S →L[ℝ] S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ ((S →L[ℝ] E k) →L[ℝ] (S →L[ℝ] S)) := inferInstance
    let : NormedAddCommGroup ((E k →L[ℝ] S) →L[ℝ] (S →L[ℝ] E k) →L[ℝ] (S →L[ℝ] S)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hCompL3 : ‖ContinuousLinearMap.compL ℝ S (E k) S‖ ≤ 1 :=
      ContinuousLinearMap.norm_compL_le ℝ S (E k) S
    have hRBJet : ForcingJet J w O Z (fun y => (metricRowRightInverse A («D».row y)).comp («D».row y))
        ((2 : ℝ) ^ J * R_jet A K_G * M_row) := by
      have hBil := JetBudget.bilinear opO hZO (ContinuousLinearMap.compL ℝ S (E k) S) hCompL3
        ⟨hRjet.smooth.of_le (by simp), hRjet.budget.2⟩
        ⟨hRowJet.smooth.of_le (by simp), hRowJet.budget.2⟩
      exact ⟨hRjet.smooth.clm_comp hRowJet.smooth, hBil.1, hBil.2⟩
    have hIdJet : ForcingJet J w O Z (fun _ : E n => ContinuousLinearMap.id ℝ S) 1 := by
      refine ⟨contDiffOn_const, contDiffOn_const, zero_le_one, fun j _ x _ => ?_⟩
      cases j with
      | zero =>
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
        exact ContinuousLinearMap.norm_id_le
      | succ j =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), norm_zero, mul_zero]
        exact zero_le_one
    exact ForcingJet.sub opO hZO hIdJet hRBJet
  have hMetPos : ∀ v : S, v ≠ 0 → 0 < met v v := fun v hv => by
    have := «D».positive z₀ (hOsub hz₀O) v hv
    rwa [hMetEq] at this
  have hPjet : ForcingJet J w O Z (fun y => ContinuousLinearMap.id ℝ S -
      (metricRowRightInverse met («D».row y)).comp («D».row y)) P_met_cap :=
    hProjJet met hMetPos R_B K_Gmet hRbound (fun L => hInvGmet w O Z L opO hZO)
  have hRstdBound : ∀ y ∈ Z, ‖metricRowRightInverse stdMet («D».row y)‖ ≤ R_std := fun y hy =>
    (hTrans («D».row y) (metricRowRightInverse met («D».row y))
      (metricRowRightInverse_rightInverse met hMetPos («D».row y) («D».onto y (hOsub (hZO hy))))).2.2.trans
      (mul_le_mul_of_nonneg_left (hRbound y hy) (by linarith))
  have hQjet : ForcingJet J w O Z (fun y => ContinuousLinearMap.id ℝ S -
      (metricRowRightInverse stdMet («D».row y)).comp («D».row y)) Q_std_cap :=
    hProjJet stdMet (fun v hv => real_inner_self_pos.mpr hv) R_std K_Gstd hRstdBound
      (fun L => hInvGstd w O Z L opO hZO)
  let one : S →L[ℝ] S := ContinuousLinearMap.id ℝ S
  let P : E n → (S →L[ℝ] S) := fun y => one - (metricRowRightInverse met («D».row y)).comp («D».row y)
  let Q : E n → (S →L[ℝ] S) := fun y => one - (metricRowRightInverse stdMet («D».row y)).comp («D».row y)
  let A : E n → (S →L[ℝ] S) := fun y => (P y).comp (P z₀) + (one - P y).comp (one - P z₀)
  have hPz0Norm : ‖P z₀‖ ≤ 1 + R_B * M_row := by
    have hR0 := hRbound z₀ hz₀Z
    have hRow0 : ‖«D».row z₀‖ ≤ M_row := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hRowJet.budget.2.2 0 (Nat.zero_le _) z₀ hz₀Z
    calc
      ‖P z₀‖ ≤ ‖one‖ + ‖(metricRowRightInverse met («D».row z₀)).comp («D».row z₀)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖metricRowRightInverse met («D».row z₀)‖ * ‖«D».row z₀‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + R_B * M_row := add_le_add le_rfl (mul_le_mul hR0 hRow0 (norm_nonneg _) hRB)
  have hOneSubPz0Norm : ‖one - P z₀‖ ≤ 1 + (1 + R_B * M_row) :=
    (norm_sub_le one (P z₀)).trans (add_le_add ContinuousLinearMap.norm_id_le hPz0Norm)
  have hIdJet : ForcingJet J w O Z (fun _ : E n => one) 1 := by
    refine ⟨contDiffOn_const, contDiffOn_const, zero_le_one, fun j _ x _ => ?_⟩
    cases j with
    | zero => rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
    | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp
  have hAjet : ForcingJet J w O Z A A_cap := by
    let right1 : (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S) := (ContinuousLinearMap.compL ℝ S S S).flip (P z₀)
    have hR1Norm : ‖right1‖ ≤ 1 + R_B * M_row := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L =>
      (ContinuousLinearMap.opNorm_comp_le L (P z₀)).trans
        ((mul_le_mul_of_nonneg_left hPz0Norm (norm_nonneg L)).trans_eq (mul_comm _ _))
    let right2 : (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S) := (ContinuousLinearMap.compL ℝ S S S).flip (one - P z₀)
    have hR2Norm : ‖right2‖ ≤ 1 + (1 + R_B * M_row) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L =>
      (ContinuousLinearMap.opNorm_comp_le L (one - P z₀)).trans
        ((mul_le_mul_of_nonneg_left hOneSubPz0Norm (norm_nonneg L)).trans_eq (mul_comm _ _))
    have hTerm1 : ForcingJet J w O Z (fun y => (P y).comp (P z₀)) (P_met_cap * (1 + R_B * M_row)) :=
      (ForcingJet.linear opO hZO right1 hPjet).increase
        ((mul_le_mul_of_nonneg_right hR1Norm hPmetNN).trans_eq (mul_comm _ _))
    have hSubP : ForcingJet J w O Z (fun y => one - P y) (1 + P_met_cap) := ForcingJet.sub opO hZO hIdJet hPjet
    have hTerm2 : ForcingJet J w O Z (fun y => (one - P y).comp (one - P z₀))
        ((1 + P_met_cap) * (1 + (1 + R_B * M_row))) :=
      (ForcingJet.linear opO hZO right2 hSubP).increase
        ((mul_le_mul_of_nonneg_right hR2Norm (by linarith)).trans_eq (mul_comm _ _))
    exact ForcingJet.add opO hZO hTerm1 hTerm2
  have hAinv (y : E n) (hy : y ∈ O) : (A y).IsInvertible := by
    have hInj : Function.Injective (A y).toLinearMap := by
      intro v₁ v₂ hv
      change A y v₁ = A y v₂ at hv
      have h0 : A y (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      have hSub : ‖A y (v₁ - v₂) - (v₁ - v₂)‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
        have hEq : A y (v₁ - v₂) - (v₁ - v₂) = (A y - one) (v₁ - v₂) := rfl
        rw [hEq]
        exact ((A y - one).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hProjHalf y hy) (norm_nonneg _))
      rw [h0, zero_sub, norm_neg] at hSub
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    let eLin : S ≃ₗ[ℝ] S := LinearEquiv.ofBijective (A y).toLinearMap
      ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
    let R_inv : S →L[ℝ] S := eLin.symm.toLinearMap.toContinuousLinearMap
    have hTR : (A y).comp R_inv = ContinuousLinearMap.id ℝ S := by
      ext u
      change eLin (eLin.symm u) = u
      exact eLin.apply_symm_apply u
    have hRT : R_inv.comp (A y) = ContinuousLinearMap.id ℝ S := by
      ext u
      change eLin.symm (eLin u) = u
      exact eLin.symm_apply_apply u
    exact ContinuousLinearMap.IsInvertible.of_inverse hTR hRT
  have hAinvNorm (y : E n) (hy : y ∈ O) : ‖(A y).inverse‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    let v := (A y).inverse u
    have hAv : A y v = u := (hAinv y hy).self_apply_inverse u
    have hSub : ‖A y v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      have hEq : A y v - v = (A y - one) v := rfl
      rw [hEq]
      exact ((A y - one).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hProjHalf y hy) (norm_nonneg v))
    have hTri : ‖v‖ - ‖u‖ ≤ ‖A y v - v‖ := by
      rw [← hAv]
      have h1 := norm_sub_norm_le v (A y v)
      rwa [norm_sub_rev] at h1
    linarith
  have hAinvJet : ForcingJet J w O Z (fun y => (A y).inverse) K_Ainv :=
    hInvA w O Z A opO hZO hAjet hAinv (fun y hy => hAinvNorm y (hZO hy))
  let : NormedAddCommGroup (S →L[ℝ] S) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (S →L[ℝ] S) := inferInstance
  let : NormedAddCommGroup ((S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S)) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ ((S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S)) := inferInstance
  let : NormedAddCommGroup ((S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hCompS : ‖ContinuousLinearMap.compL ℝ S S S‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ S S S
  have hAinvQJet : ForcingJet J w O Z (fun y => (A y).inverse.comp (Q y)) ((2 : ℝ) ^ J * K_Ainv * Q_std_cap) := by
    have hBil := JetBudget.bilinear opO hZO (ContinuousLinearMap.compL ℝ S S S) hCompS
      ⟨hAinvJet.smooth.of_le (by simp), hAinvJet.budget.2⟩
      ⟨hQjet.smooth.of_le (by simp), hQjet.budget.2⟩
    exact ⟨hAinvJet.smooth.clm_comp hQjet.smooth, hBil.1, hBil.2⟩
  have hPmem (y : E n) (hy : y ∈ «D».domain) (q : S) : P y q ∈ («D».row y).ker := by
    have := «D».kernelPart_mem hy q
    change «D».row y (q - metricRowRightInverse («D».metric y) («D».row y) («D».row y q)) = 0 at this
    rwa [hMetEq] at this
  let atKer : S →L[ℝ] («D».row z₀).ker := (P z₀).codRestrict («D».row z₀).ker (hPmem z₀ (hOsub hz₀O))
  have hAtKerNorm : ‖atKer‖ ≤ 1 + R_B * M_row :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ((P z₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hPz0Norm (norm_nonneg v))
  let dual (a : κ) (y : E n) : StrongDual ℝ S :=
    ((basis.coord a).toContinuousLinearMap.comp atKer).comp ((A y).inverse.comp (Q y))
  have hMatRowEq (a : κ) (y : E n) : materialKernelRows «D» z₀ basis y a = P y (basis a : S) := by
    change («D».kernelPart y (basis a : S)) = _
    dsimp only [NormalMeanChart.kernelPart, P]
    rw [hMetEq]; rfl
  refine ⟨dual, ?_, ?_, ?_⟩
  · intro a
    let evA : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (basis a : S)
    have hEvNorm : ‖evA‖ ≤ B_ker := ContinuousLinearMap.opNorm_le_bound _ hBker fun L =>
      (L.le_opNorm (basis a : S)).trans ((mul_le_mul_of_nonneg_left (hBnorm a) (norm_nonneg L)).trans_eq (mul_comm _ _))
    have hRaw := (ForcingJet.linear opO hZO evA hPjet).increase
      ((mul_le_mul_of_nonneg_right hEvNorm hPmetNN).trans_eq (mul_comm _ _))
    exact ForcingJet.congr opO hZO hRaw (fun y _ => hMatRowEq a y)
  · intro a
    let lead : S →L[ℝ] ℝ := (basis.coord a).toContinuousLinearMap.comp atKer
    have hLeadNorm : ‖lead‖ ≤ B_ker * (1 + R_B * M_row) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hCnorm a) hAtKerNorm (ContinuousLinearMap.opNorm_nonneg _) hBker)
    let postLead : (S →L[ℝ] S) →L[ℝ] StrongDual ℝ S := ContinuousLinearMap.compL ℝ S S ℝ lead
    have hPostLeadNorm : ‖postLead‖ ≤ B_ker * (1 + R_B * M_row) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L =>
        (ContinuousLinearMap.opNorm_comp_le lead L).trans (mul_le_mul_of_nonneg_right hLeadNorm (norm_nonneg L))
    exact (ForcingJet.linear opO hZO postLead hAinvQJet).increase
      (mul_le_mul_of_nonneg_right hPostLeadNorm hAinvQJet.budget.2.1)
  · intro y hy t
    have hPfix (q : S) (hq : q ∈ («D».row y).ker) : P y q = q := by
      change q - metricRowRightInverse met («D».row y) («D».row y q) = q
      rw [show «D».row y q = 0 from hq, map_zero, sub_zero]
    have hQmem (q : S) : Q y q ∈ («D».row y).ker := by
      change «D».row y (q - metricRowRightInverse stdMet («D».row y) («D».row y q)) = 0
      rw [map_sub, metricRowRightInverse_rightInverse stdMet (fun v hv => real_inner_self_pos.mpr hv)
        _ («D».onto y (hOsub hy)), sub_self]
    let h := (A y).inverse (Q y t)
    have hIdem (q : S) : P y (P y q) = P y q := hPfix _ (hPmem y (hOsub hy) q)
    have hSplit : P y (A y h) = P y (P z₀ h) := by
      change P y (P y (P z₀ h) + ((h - P z₀ h) - P y (h - P z₀ h))) = P y (P z₀ h)
      rw [map_add, map_sub, hIdem (P z₀ h), hIdem (h - P z₀ h), sub_self, add_zero]
    have hRepr := congrArg ((P y).comp («D».row z₀).ker.subtypeL) (basis.sum_repr (atKer h))
    have hExp : P y (P z₀ h) = ∑ a, dual a y t • materialKernelRows «D» z₀ basis y a := by
      simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hMatRowEq] at hRepr ⊢
      exact hRepr.symm
    change Q y t = _
    calc
      Q y t = P y (Q y t) := (hPfix _ (hQmem t)).symm
      _ = P y (A y h) := congrArg (P y) ((hAinv y hy).self_apply_inverse (Q y t)).symm
      _ = _ := hSplit.trans hExp

/-! ### Stage-A Universal Compact Box for `(H, ξ, fs_norm)` -/

/-- Euclidean vector encoding a symmetric `n × n` complex matrix. -/
abbrev HessVec (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)

/-- Symmetrized `n × n` complex matrix associated to `v : HessVec n`. -/
def hessVecToSymMatrix {n : ℕ} (v : HessVec n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (v (i, j) + v (j, i)) / 2

theorem hessVecToSymMatrix_transpose {n : ℕ} (v : HessVec n) :
    (hessVecToSymMatrix v).transpose = hessVecToSymMatrix v := by
  ext i j; simp [hessVecToSymMatrix, add_comm]

theorem hessVecToSymMatrix_of_symm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.transpose = H) :
    hessVecToSymMatrix (WithLp.toLp 2 (fun p : Fin n × Fin n => H p.1 p.2)) = H := by
  ext i j
  have hij : H j i = H i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hH
  simp [hessVecToSymMatrix, hij]

/-- Stage-A open set of symmetric Hessians with positive-definite imaginary part. -/
def omegaHess (n : ℕ) : Set (HessVec n) :=
  {v | (phaseImaginaryWeight (hessVecToSymMatrix v)).PosDef}

/-- Stage-A compact set of bounded symmetric Hessians with uniform coercivity `c_pd` and `‖ξ‖ ≤ M_ξ`. -/
def compactHessXi (n : ℕ) (M_H c_pd M_ξ : ℝ) : Set (HessVec n × StrongDual ℝ (E n)) :=
  {p | ‖p.1‖ ≤ M_H ∧ ‖p.2‖ ≤ M_ξ ∧
    ∀ u : EuclideanSpace ℂ (Fin n),
      c_pd * ‖u‖ ^ 2 ≤
        (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (hessVecToSymMatrix p.1) *ᵥ (fun i => u i)).re}

theorem isOpen_omegaHess (n : ℕ) : IsOpen (omegaHess n) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  let qReal (w : HessVec n) (u : E n) : ℝ :=
    (fun i => u i) ⬝ᵥ realDampingMatrix (hessVecToSymMatrix w) *ᵥ (fun i => u i)
  have hqCont : Continuous (fun p : HessVec n × E n => qReal p.1 p.2) := by
    simp only [qReal, dotProduct, Matrix.mulVec, realDampingMatrix, hessVecToSymMatrix]
    refine continuous_finsetSum _ fun i _ =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul
        (continuous_finsetSum _ fun j _ =>
          (Complex.continuous_im.comp
            ((((PiLp.continuous_apply 2 _ (i, j)).comp continuous_fst).add
              ((PiLp.continuous_apply 2 _ (j, i)).comp continuous_fst)).div_const 2)).mul
            ((PiLp.continuous_apply 2 _ j).comp continuous_snd))
  by_cases hn : n = 0
  · refine Filter.mem_of_superset Filter.univ_mem fun w _ => ?_
    exact phaseImaginaryWeight_posDef_of_real_test (hessVecToSymMatrix w) (hessVecToSymMatrix_transpose w)
      fun x hx => by exfalso; apply hx; funext i; exact Fin.elim0 (hn ▸ i)
  · have hPosN : 0 < n := Nat.pos_of_ne_zero hn
    let S_sph : Set (E n) := Metric.sphere 0 1
    have hCompS : IsCompact S_sph := isCompact_sphere (0 : E n) 1
    have hNonempS : S_sph.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hPosN⟩ (1 : ℝ), ?_⟩
      simp [S_sph]
    obtain ⟨u₀, hu₀, hMin⟩ := hCompS.exists_isMinOn hNonempS
      (hqCont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hu₀Ne : u₀ ≠ 0 := by
      intro h0
      have h1 : ‖u₀‖ = 1 := by simpa [S_sph] using hu₀
      rw [h0, norm_zero] at h1; norm_num at h1
    have hu₀FunNe : u₀.ofLp ≠ 0 := fun h => hu₀Ne (by ext i; exact congrFun h i)
    have hMinPos : 0 < qReal v u₀ := by
      have hDec := (materialScalarPhase_jet_and_decay 0 (hessVecToSymMatrix v)
        (hessVecToSymMatrix_transpose v) hv).2.2.2.1 u₀ hu₀FunNe
      simp only [materialScalarPhase, quadraticPhase_im] at hDec
      have hForm := realDampingMatrix_form (hessVecToSymMatrix v) (fun i => u₀ i)
      dsimp only [qReal]
      linarith
    have hOpenProd : IsOpen {p : HessVec n × E n | 0 < qReal p.1 p.2} :=
      isOpen_lt continuous_const hqCont
    have hSlice : ({v} : Set (HessVec n)) ×ˢ S_sph ⊆ {p | 0 < qReal p.1 p.2} := by
      rintro ⟨w, u⟩ ⟨hw, hu⟩
      change 0 < qReal w u
      have hwEq : w = v := mem_singleton_iff.mp hw
      rw [hwEq]
      exact hMinPos.trans_le (hMin hu)
    obtain ⟨U, V, opU, _, hvU, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton hCompS hOpenProd hSlice
    refine Filter.mem_of_superset (opU.mem_nhds (hvU (mem_singleton v))) fun w hw => ?_
    refine phaseImaginaryWeight_posDef_of_real_test (hessVecToSymMatrix w) (hessVecToSymMatrix_transpose w) ?_
    intro x hx
    let u : E n := WithLp.toLp 2 x
    have huNe : u ≠ 0 := fun h => hx (funext fun i => by simpa [u] using congrArg (fun z : E n => z i) h)
    have huNormPos : 0 < ‖u‖ := norm_pos_iff.mpr huNe
    let uUnit : E n := (‖u‖⁻¹ : ℝ) • u
    have huUnitMem : uUnit ∈ S_sph := by
      simp [S_sph, uUnit, norm_smul, inv_mul_cancel₀ huNormPos.ne']
    have hMemProd : (w, uUnit) ∈ U ×ˢ V := ⟨hw, hSV huUnitMem⟩
    have hPosUnit : 0 < qReal w uUnit := hUV hMemProd
    have hScale : x ⬝ᵥ ((fun i j => (hessVecToSymMatrix w i j).im : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) =
        ‖u‖ ^ 2 * qReal w uUnit := by
      have hNormNe : ‖WithLp.toLp 2 x‖ ≠ 0 := huNormPos.ne'
      simp only [qReal, realDampingMatrix, uUnit, u, PiLp.smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp [hNormNe]
    rw [hScale]
    positivity

theorem isCompact_compactHessXi (n : ℕ) (M_H c_pd M_ξ : ℝ) :
    IsCompact (compactHessXi n M_H c_pd M_ξ) := by
  have hSub : compactHessXi n M_H c_pd M_ξ =
      (Metric.closedBall (0 : HessVec n) M_H ×ˢ Metric.closedBall (0 : StrongDual ℝ (E n)) M_ξ) ∩
        ⋂ u : EuclideanSpace ℂ (Fin n),
          {p : HessVec n × StrongDual ℝ (E n) |
            c_pd * ‖u‖ ^ 2 ≤
              (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (hessVecToSymMatrix p.1) *ᵥ (fun i => u i)).re} := by
    ext p
    simp [compactHessXi, Metric.mem_closedBall, dist_zero_right, and_assoc]
  rw [hSub]
  refine ((isCompact_closedBall _ M_H).prod (isCompact_closedBall _ M_ξ)).inter_right ?_
  refine isClosed_iInter fun u => isClosed_le continuous_const ?_
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, phaseImaginaryWeight, hessVecToSymMatrix]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (Complex.continuous_im.comp
      ((((PiLp.continuous_apply 2 _ (i, j)).comp continuous_fst).add
        ((PiLp.continuous_apply 2 _ (j, i)).comp continuous_fst)).div_const 2))).mul continuous_const)

theorem compactHessXi_subset_omegaHess (n : ℕ) {M_H c_pd M_ξ : ℝ} (hc : 0 < c_pd) :
    compactHessXi n M_H c_pd M_ξ ⊆ omegaHess n ×ˢ Set.univ := by
  rintro ⟨v, ξ⟩ ⟨_, _, hLow⟩
  refine ⟨?_, mem_univ _⟩
  refine phaseImaginaryWeight_posDef_of_real_test (hessVecToSymMatrix v) (hessVecToSymMatrix_transpose v) ?_
  intro x hx
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => (x i : ℂ))
  have huNe : u ≠ 0 := by
    intro h0
    apply hx; funext i
    have h1 : (x i : ℂ) = 0 := by simpa [u] using congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i) h0
    exact Complex.ofReal_eq_zero.mp h1
  have hRePos : 0 < (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (hessVecToSymMatrix v) *ᵥ (fun i => u i)).re :=
    lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr huNe) 2)) (hLow u)
  have hEqReal : (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (hessVecToSymMatrix v) *ᵥ (fun i => u i)).re =
      x ⬝ᵥ ((fun i j => (hessVecToSymMatrix v i j).im : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
    have hC : star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (hessVecToSymMatrix v) *ᵥ (fun i => u i) =
        ((x ⬝ᵥ ((fun i j => (hessVecToSymMatrix v i j).im : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) : ℝ) : ℂ) := by
      simp only [u, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, phaseImaginaryWeight,
        Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hC, Complex.ofReal_re]
  rwa [hEqReal] at hRePos

/-- Stage-A universal parameter type for `(H, ξ)` together with `S + 1` normalized polynomial columns
of degree at most `D₀`. -/
abbrev UnivBoxParam (n S D₀ : ℕ) :=
  (HessVec n × StrongDual ℝ (E n)) × (Fin (S + 1) → Fin n → CutSpace n D₀)

/-- Universal Stage-A compact box `K_univ`: `(H, ξ) ∈ compactHessXi` and every polynomial column
entry has `CutSpace` norm `≤ 1`. -/
def univCompactBox (n S D₀ : ℕ) (M_H c_pd M_ξ : ℝ) : Set (UnivBoxParam n S D₀) :=
  compactHessXi n M_H c_pd M_ξ ×ˢ
    Set.univ.pi (fun _ : Fin (S + 1) => Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : CutSpace n D₀) 1))

theorem isCompact_univCompactBox (n S D₀ : ℕ) (M_H c_pd M_ξ : ℝ) :
    IsCompact (univCompactBox n S D₀ M_H c_pd M_ξ) :=
  (isCompact_compactHessXi n M_H c_pd M_ξ).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ 1)

/-- Convert a `UnivBoxParam` slot `u : Fin (S + 1)` to a polynomial column `Fin n → MvPolynomial (Fin n) ℂ`. -/
def univPolyCol {n S D₀ : ℕ} (u : Fin (S + 1)) (p : UnivBoxParam n S D₀) : Fin n → MvPolynomial (Fin n) ℂ :=
  fun i => (cutSpaceEquiv n D₀ (p.2 u i)).val

private lemma univPolyCol_smooth {n S D₀ : ℕ} (u : Fin (S + 1)) (Ω : Set (UnivBoxParam n S D₀)) :
    SmoothColumnOn Ω (univPolyCol u) := by
  intro i e
  have hCoeff : (fun p : UnivBoxParam n S D₀ => (univPolyCol u p i).coeff e) =
      if he : e.sum (fun _ k => k) ≤ D₀ then
        let hSum : ∑ j : Fin n, e j ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
        let e₀ : CutExp n D₀ :=
          ⟨fun j => ⟨e j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
            (Finset.mem_univ j)).trans hSum)⟩, hSum⟩
        fun p => p.2 u i e₀
      else fun _ => 0 := by
    funext p
    split_ifs with he
    · have hSum : ∑ j : Fin n, e j ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
      let e₀ : CutExp n D₀ :=
        ⟨fun j => ⟨e j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
          (Finset.mem_univ j)).trans hSum)⟩, hSum⟩
      have he₀ : cutExpToFinsupp e₀ = e := by ext j; rfl
      have hBack := congrArg (fun v : CutSpace n D₀ => v e₀) ((cutSpaceEquiv n D₀).symm_apply_apply (p.2 u i))
      simpa only [univPolyCol, cutSpaceEquiv, LinearEquiv.coe_symm_mk, WithLp.ofLp_toLp, he₀] using hBack
    · by_contra hne
      have hdeg := (le_totalDegree (mem_support_iff.mpr hne)).trans
        ((mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₀ (p.2 u i)).property)
      exact he hdeg
  rw [hCoeff]
  split_ifs with he
  · have hSum : ∑ j : Fin n, e j ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
    let e₀ : CutExp n D₀ :=
      ⟨fun j => ⟨e j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
        (Finset.mem_univ j)).trans hSum)⟩, hSum⟩
    let prU : (Fin (S + 1) → Fin n → CutSpace n D₀) →L[ℝ] (Fin n → CutSpace n D₀) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (S + 1) => Fin n → CutSpace n D₀) u
    let prI : (Fin n → CutSpace n D₀) →L[ℝ] CutSpace n D₀ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => CutSpace n D₀) i
    let prE : CutSpace n D₀ →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℂ) e₀ : CutSpace n D₀ →L[ℂ] ℂ).restrictScalars ℝ
    exact (prE.contDiff.comp (prI.contDiff.comp (prU.contDiff.comp contDiff_snd))).contDiffOn
  · exact contDiffOn_const

private lemma rebasePolynomial_smul_C {D₀ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℂ) (f : MvPolynomial (Fin n) ℂ) :
    rebasePolynomial D₀ A (C c * f) = C c * rebasePolynomial D₀ A f := by
  simp only [rebasePolynomial, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma envelopeRow_smul_C (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (l : Fin n)
    (c : ℂ) (f : MvPolynomial (Fin n) ℂ) :
    envelopeRow m H l (C c * f) = C c * envelopeRow m H l f := by
  simp only [envelopeRow, pderiv_C_mul]; ring

private lemma markedReceiverRow_smul_C {Z : Type*}
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (μ : ℝ)
    (G : E n → E (criticalDim n)) (frame : E n → E k →L[ℝ] E (criticalDim n))
    (strength : E n → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (f : Z → Fin n → MvPolynomial (Fin n) ℂ) (D₀ : ℕ) (a : Fin (criticalDim n)) (s : Fin 3)
    (c : ℂ) (p : Z × E n) :
    markedReceiverRow basis j μ G frame strength H ξ (fun z i => C c * f z i) D₀ a s p =
      C c * markedReceiverRow basis j μ G frame strength H ξ f D₀ a s p := by
  dsimp only [markedReceiverRow, nativeReceiverPolynomial, receiverPolynomial]
  let g0 (h : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
    C Complex.I * ∑ i, C ((physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) (ξ p.1)).carrier p.2 a i) * h i
  let g1 (h : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
    ∑ l, ∑ i, C (directionChange (nativeRoot (H p.1))
      (fun t => (physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) (ξ p.1)).direction t p.2) l a i) *
      envelopeRow 1 (whitenedHessian (H p.1)) l (h i)
  let g2 (h : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
    ∑ i, C ((physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) (ξ p.1)).connection p.2 a i +
      (tangentialReceiver μ G p.2 a i : ℂ)) * h i
  have hInner :
      (![g0 (fun i => C c * f p.1 i), g1 (fun i => C c * f p.1 i), g2 (fun i => C c * f p.1 i)] :
        Fin 3 → MvPolynomial (Fin n) ℂ) s =
      C c * (![g0 (f p.1), g1 (f p.1), g2 (f p.1)] : Fin 3 → MvPolynomial (Fin n) ℂ) s := by
    match s with
    | ⟨0, _⟩ =>
      change g0 (fun i => C c * f p.1 i) = C c * g0 (f p.1)
      dsimp only [g0]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    | ⟨1, _⟩ =>
      change g1 (fun i => C c * f p.1 i) = C c * g1 (f p.1)
      dsimp only [g1]
      simp only [envelopeRow_smul_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    | ⟨2, _⟩ =>
      change g2 (fun i => C c * f p.1 i) = C c * g2 (f p.1)
      dsimp only [g2]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [hInner, rebasePolynomial_smul_C]

private lemma primaryQuadrature_real_mul (ri : Bool) (c : ℝ) (z : ℂ) :
    primaryQuadrature ri ((c : ℂ) * z) = c * primaryQuadrature ri z := by
  cases ri <;> simp [primaryQuadrature]

/-- **Stage-A Universal-Box `globalNativeTaylorMark` Lowered Error Price**:
Produces a PURE STAGE-A constant `fee_univ ≥ 0` depending ONLY on `(basis, j, S, D₀, Q, J, M_H, c_pd, M_ξ, χ, cG, G₀, H₀, E₀)`
— ZERO late-room `IsCompact K`! For ANY actual late-room parameter `p` with `(H p, ξ p) ∈ compactHessXi`
and normalized history `fs.map (· p) = normalizeHistory b vs` bounded by `M_fs ≥ 1` in `polyCutNorm D₀`,
the `globalNativeTaylorMark` error `err im` and `primaryLowered G (err im)` are paid by
`M_fs * fee_univ * d^2 * (d/b)^(Q+1)`! -/
theorem universal_nativeTaylor_lowered_price
    {P «ι» : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype «ι»]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (S_ord D₀ Q J : ℕ) (order : J ≤ Q)
    (M_H c_pd M_ξ : ℝ) (hc : 0 < c_pd)
    (χ : E n → ℝ) (bounded : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (cG G₀ H₀ E₀ : ℝ) (cg : 0 < cG) (gg : 0 ≤ G₀) (hh : 0 ≤ H₀) (ee : 0 ≤ E₀) :
    ∃ fee_univ : ℝ, 0 ≤ fee_univ ∧
      ∀ (b : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ («G» : E n → E (criticalDim n)) (frame : E n → E k →L[ℝ] E (criticalDim n))
        (strength : E n → E k →L[ℝ] E k) (O Z : Set (E n)), IsOpen O → Z ⊆ O →
      ∀ R₀ R_B F₀ E₁ : ℝ, PhysicalSourceRowGeometry j μ «G» frame strength O Z b b (Q + 1) cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet (Q + 1) b O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H₀ →
      ForcingJet (Q + 1) b O Z (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ (K Ω : Set P) (T : NativeMaterialBuffer K Ω)
        (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (E n))
        (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (z : P → E n) (buf weight : P → ℝ) (p : P) (hp : p ∈ K),
        z p ∈ O → (hSymm : (H p).transpose = H p) →
        (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
      ∀ (M_fs : ℝ), 1 ≤ M_fs →
        (∀ u : Fin fs.length, ∀ i : Fin n,
          ((fs.get u p) i).totalDegree ≤ D₀ ∧ polyCutNorm D₀ ((fs.get u p) i) ≤ M_fs) →
      ∀ (d ρ v : {r : ℝ // 0 < r}), buf p = (b : ℝ) → (d : ℝ) ≤ b → (b : ℝ) ≤ 1 →
        (v : ℝ) ≤ (d : ℝ) ^ 2 → (ρ : ℝ) ≤ 1 →
      ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ), fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs →
        (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ D₀) →
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (Z₀ : Set (E n)), Z₀ ⊆ O →
        let U := Fin fs.length × Fin 3
        let cap := n * (D₀ + 1)
        let h := (d : ℝ) / buf p
        let rows := fun (u : U) a => markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) D₀ a u.2
        let grade := fun u : U => positiveGrade fs u.1
        let shift := fun u : U => u.2.val
        let mark := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H
        ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n cap Q))) (ℝ × P) n,
          A.mark = mark → A.cutoff = χ → A.coordinate = frozenCoordinate →
          A.grade = nativeSlotGrade (n := n) cap Q shift → A.powers = nativeSlotPowers (J := U) cap Q →
        ∀ target : primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
        ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) (z p) d ⊆ site.window i,
        let B := (A.material site i (h, p) (z p) d ρ target window).spatialSite
        let off := primaryOffset (z p) d
        let θ := fun x => A.cutoff ((ρ : ℝ) • off x)
        have hPos : (phaseImaginaryWeight (H p)).PosDef := by
          have hMem := compactHessXi_subset_omegaHess n hc hHX
          simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm (H p) hSymm] using hMem.1
        let V := fun im => reconstructedPosition j μ «G»
          (covectorChannel im (pulledPrimary (H p) hSymm hPos (ξ p) (z p) d vs)) frame strength
        let err := fun im => (if im then B.localImag else B.localReal) - (fun y => θ y • V im y)
        (∀ x ∈ Z₀, (ρ : ℝ) • off x ∈ tsupport A.cutoff → segment ℝ (z p) x ⊆ Z) →
        let E_err := (M_fs * fee_univ) * ((d : ℝ) ^ 2 * h ^ (Q + 1))
        ∀ im, ForcingJet J v O Z₀ (err im) E_err ∧
          ForcingJet J v O Z₀ (primaryLowered «G» (err im)) (μ * ((2 ^ (Q + 1) + 2 ^ Q) * H₀ * E_err)) := by
  classical
  let K_u := univCompactBox n S_ord D₀ M_H c_pd M_ξ
  let Ω_u : Set (UnivBoxParam n S_ord D₀) := (omegaHess n ×ˢ Set.univ) ×ˢ Set.univ
  have hKuComp : IsCompact K_u := isCompact_univCompactBox n S_ord D₀ M_H c_pd M_ξ
  have hΩuOpen : IsOpen Ω_u := ((isOpen_omegaHess n).prod isOpen_univ).prod isOpen_univ
  have hKuSub : K_u ⊆ Ω_u := fun p hp => ⟨compactHessXi_subset_omegaHess n hc hp.1, mem_univ _⟩
  let H_u : UnivBoxParam n S_ord D₀ → Matrix (Fin n) (Fin n) ℂ := fun p => hessVecToSymMatrix p.1.1
  let ξ_u : UnivBoxParam n S_ord D₀ → StrongDual ℝ (E n) := fun p => p.1.2
  let fs_u : List (UnivBoxParam n S_ord D₀ → Fin n → MvPolynomial (Fin n) ℂ) :=
    List.ofFn (fun u : Fin (S_ord + 1) => univPolyCol (D₀ := D₀) u)
  have hsH_u (a l : Fin n) : ContDiffOn ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => H_u p a l) Ω_u := by
    have h1 : ContDiff ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => p.1.1 (a, l)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (a, l) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => p.1.1 (l, a)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (l, a) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    exact ((h1.add h2).div_const 2).contDiffOn
  have hsξ_u : ContDiffOn ℝ ∞ ξ_u Ω_u := (contDiff_snd.comp contDiff_fst).contDiffOn
  have hsc_u : ∀ f ∈ fs_u, SmoothColumnOn Ω_u f := by
    intro f hf
    rw [List.mem_ofFn] at hf
    obtain ⟨u, rfl⟩ := hf
    exact univPolyCol_smooth u Ω_u
  have hSymm_u (p : UnivBoxParam n S_ord D₀) (_ : p ∈ Ω_u) : (H_u p).transpose = H_u p :=
    hessVecToSymMatrix_transpose p.1.1
  have hPos_u (p : UnivBoxParam n S_ord D₀) (hp : p ∈ Ω_u) : (phaseImaginaryWeight (H_u p)).PosDef := hp.1.1
  obtain ⟨W_u, hWu, hRowsU⟩ := exists_marked_material_buffer_jet_price (k := k) basis j (Q + 1) D₀
    K_u Ω_u hKuComp hΩuOpen hKuSub H_u ξ_u fs_u hsH_u hsξ_u hsc_u hSymm_u hPos_u cG G₀ H₀ E₀ cg gg hh ee
  let cap := n * (D₀ + 1)
  let Bx := Fin n → Fin (cap + 1)
  choose A₀ hA₀ hCarrier using fun t : Bx => exists_primaryTaylor_cut_carrier_moment
    (compactHessXi n M_H c_pd M_ξ) (isCompact_compactHessXi n M_H c_pd M_ξ)
    (fun p => hessVecToSymMatrix p.1) (fun p => p.2)
    (fun a l => (((EuclideanSpace.proj (a, l)).continuous.comp continuous_fst).add
      ((EuclideanSpace.proj (l, a)).continuous.comp continuous_fst)).div_const 2 |>.continuousOn)
    continuous_snd.continuousOn
    (fun p _ => hessVecToSymMatrix_transpose p.1)
    (fun p hp => (compactHessXi_subset_omegaHess n hc hp).1)
    χ bounded sχ (fun i => (t i).val) J (Q + 2)
  let fee_univ : ℝ := ∑ _u : Fin (S_ord + 1) × Fin 3, ∑ t : Bx, 2 * ((2 : ℝ) ^ J * A₀ t * W_u)
  have hFeeNN : 0 ≤ fee_univ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hA₀ t)) hWu)
  refine ⟨fee_univ, hFeeNN, ?_⟩
  intro b μ hm hμ1 «G» frame strength O Z opO hZO R₀ R_B F₀ E₁ hGeo hHess hSyn
    K Ω T H ξ fs hLen z buf weight p hp hzP hSymm hHX M_fs hMfs hDegNorm
    d ρ v hBuf hdb hb1 hvd hρ1 vs hSame hVsDeg site i Z₀ hZ₀O
    U cap' h rows grade shift mark A hMark hCut hCoord hGrade hPow target window B off θ hPos V err hSeg E_err im
  have hMfsPos : 0 < M_fs := lt_of_lt_of_le zero_lt_one hMfs
  -- Build the normalized point `p_u ∈ K_u` with `H_u p_u = H p`, `ξ_u p_u = ξ p`, and `fs_u[u] p_u = M_fs⁻¹ • fs[u] p`!
  let idxCast : Fin (S_ord + 1) ≃ Fin fs.length := finCongr hLen.symm
  let p_u : UnivBoxParam n S_ord D₀ :=
    ((WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p),
     fun u l => (M_fs⁻¹ : ℝ) •
       (cutSpaceEquiv n D₀).symm ⟨fs.get (idxCast u) p l,
         (mem_restrictTotalDegree _ _ _).mpr (hDegNorm (idxCast u) l).1⟩)
  have hPuMem : p_u ∈ K_u := by
    refine ⟨hHX, fun u _ l _ => ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMfsPos.le)]
    have hNorm : ‖(cutSpaceEquiv n D₀).symm ⟨fs.get (idxCast u) p l,
        (mem_restrictTotalDegree _ _ _).mpr (hDegNorm (idxCast u) l).1⟩‖ =
        polyCutNorm D₀ (fs.get (idxCast u) p l) := rfl
    rw [hNorm]
    exact (inv_mul_le_iff₀ hMfsPos).mpr (by simpa only [mul_one] using (hDegNorm (idxCast u) l).2)
  have hHpu : H_u p_u = H p := hessVecToSymMatrix_of_symm (H p) hSymm
  have hξpu : ξ_u p_u = ξ p := rfl
  let coeff := fun (u : U) (t : Bx) a y => (rows u a (p, y)).coeff (boundedMomentExponent cap t)
  let row := fun u t ri y => (WithLp.toLp 2 (fun a => primaryQuadrature ri (coeff u t a y)) : E (criticalDim n))
  have hTable (u : U) (t : Bx) (ri : Bool) : ForcingJet (Q + 1) b O Z (row u t ri) (M_fs * W_u) := by
    let u_cast : Fin fs_u.length × Fin 3 :=
      (⟨(idxCast.symm u.1).val, by simp only [fs_u, List.length_ofFn]; exact (idxCast.symm u.1).isLt⟩, u.2)
    have hUjet := hRowsU b μ hm hμ1 «G» frame strength O Z opO hZO R₀ R_B F₀ E₁ hGeo hHess hSyn
      p_u hPuMem u_cast t ri
    have hScaled := ForcingJet.scale opO hZO M_fs hUjet
    rw [abs_of_pos hMfsPos] at hScaled
    refine ForcingJet.congr opO hZO hScaled fun y _ => ?_
    ext a
    change primaryQuadrature ri
        ((markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) D₀ a u.2 (p, y)).coeff
          (boundedMomentExponent cap t)) =
      M_fs * primaryQuadrature ri
        ((markedReceiverRow basis j μ «G» frame strength H_u ξ_u (fs_u.get u_cast.1) D₀ a u_cast.2 (p_u, y)).coeff
          (boundedMomentExponent cap t))
    have hColScale (l : Fin n) :
        fs.get u.1 p l = C (M_fs : ℂ) * (fs_u.get u_cast.1 p_u l) := by
      have hGet : fs_u.get u_cast.1 p_u l = univPolyCol (idxCast.symm u.1) p_u l := by
        simp [fs_u, u_cast]
      rw [hGet]
      dsimp only [univPolyCol, p_u]
      rw [← Complex.coe_smul M_fs⁻¹, map_smul, Submodule.coe_smul_of_tower, LinearEquiv.apply_symm_apply,
        smul_eq_C_mul, ← mul_assoc, ← map_mul, idxCast.apply_symm_apply]
      have hInv : (M_fs : ℂ) * ((M_fs⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hMfsPos.ne', Complex.ofReal_one]
      rw [hInv, map_one, one_mul]
    have hRowEq : markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) D₀ a u.2 (p, y) =
        C (M_fs : ℂ) * markedReceiverRow basis j μ «G» frame strength H_u ξ_u (fs_u.get u_cast.1) D₀ a u_cast.2 (p_u, y) := by
      have h1 := markedReceiverRow_smul_C basis j μ «G» frame strength H_u ξ_u (fs_u.get u_cast.1) D₀ a u_cast.2 (M_fs : ℂ) (p_u, y)
      rw [← h1]
      dsimp only [markedReceiverRow, nativeReceiverPolynomial, receiverPolynomial]
      rw [hHpu, hξpu]
      simp_rw [← hColScale]
      rfl
    rw [hRowEq, coeff_C_mul, primaryQuadrature_real_mul]
  have hReg (u : U) (t : Bx) (a : Fin (criticalDim n)) : ContDiffOn ℝ ∞ (coeff u t a) O := by
    let pr : E (criticalDim n) →L[ℝ] ℝ := EuclideanSpace.proj a
    have re := Complex.ofRealCLM.contDiff.comp_contDiffOn (pr.contDiff.comp_contDiffOn (hTable u t false).smooth)
    have im := Complex.ofRealCLM.contDiff.comp_contDiffOn (pr.contDiff.comp_contDiffOn (hTable u t true).smooth)
    apply (re.add ((contDiffOn_const (c := Complex.I)).mul im)).congr
    intro y _
    change coeff u t a y = ((coeff u t a y).re : ℂ) + Complex.I * ((coeff u t a y).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hSmallD : (d : ℝ) ≤ 1 := hdb.trans hb1
  have hvd' : (v : ℝ) ≤ d := hvd.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr hSmallD)])
  have hPriced := nativeTaylor_material_error_jets basis j μ hm «G» frame strength H ξ fs D₀ Q T z buf weight p hp
    hSymm hPos b d ρ v hBuf hdb hb1 hvd' vs hSame hVsDeg site i J order O Z₀ opO hZ₀O hzP
    hGeo.smooth hGeo.immersion hGeo.normal hReg A hMark hCoord hGrade hPow target window A₀ (fun _ _ => M_fs * W_u) H₀
    hA₀ (fun _ _ => mul_nonneg hMfsPos.le hWu) hh
    (fun t x _ => by
      have hC := hCarrier t (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) hHX (z p) x d v hSmallD hvd ρ ⟨ρ.property.le, hρ1⟩
      simpa only [hCut, hessVecToSymMatrix_of_symm (H p) hSymm] using hC)
    (fun x hx live => ⟨(hSeg x hx live).trans hZO,
      fun y hy k hk => hHess.budget.2.2 k (by omega) y (hSeg x hx live hy),
      fun u t ri => ⟨mul_nonneg hMfsPos.le hWu, fun k hk y hy => (hTable u t ri).budget.2.2 k hk y (hSeg x hx live hy)⟩⟩) im
  let mass := fun u : U => (d : ℝ) ^ 2 * (h ^ grade u * (d : ℝ) ^ shift u)
  let cost := (∑ u : U, ∑ t : Bx, 2 * mass u * ((2 : ℝ) ^ J * A₀ t * (M_fs * W_u))) * h ^ (Q + 1)
  have hRatio : 0 ≤ h ∧ h ≤ 1 := by
    change 0 ≤ (d : ℝ) / buf p ∧ (d : ℝ) / buf p ≤ 1
    rw [hBuf]
    exact ⟨div_nonneg d.property.le b.property.le, (div_le_one b.property).mpr hdb⟩
  have hMassPaid (u : U) : mass u ≤ (d : ℝ) ^ 2 := mul_le_of_le_one_right (sq_nonneg _)
    ((mul_le_of_le_one_left (pow_nonneg d.property.le _) (pow_le_one₀ hRatio.1 hRatio.2)).trans
      (pow_le_one₀ d.property.le hSmallD))
  have hCardEq : (∑ _u : U, ∑ t : Bx, 2 * ((2 : ℝ) ^ J * A₀ t * W_u)) = fee_univ := by
    have hEquiv : U ≃ Fin (S_ord + 1) × Fin 3 := Equiv.prodCongr idxCast.symm (Equiv.refl _)
    exact Fintype.sum_equiv hEquiv _ _ (fun _ => rfl)
  have hCash : cost ≤ E_err := by
    dsimp only [cost, E_err]
    have hSumLe : (∑ u : U, ∑ t : Bx, 2 * mass u * ((2 : ℝ) ^ J * A₀ t * (M_fs * W_u))) ≤
        (M_fs * fee_univ) * (d : ℝ) ^ 2 := by
      calc
        (∑ u : U, ∑ t : Bx, 2 * mass u * ((2 : ℝ) ^ J * A₀ t * (M_fs * W_u)))
          ≤ ∑ u : U, ∑ t : Bx, 2 * (d : ℝ) ^ 2 * ((2 : ℝ) ^ J * A₀ t * (M_fs * W_u)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMassPaid u) (by norm_num))
                (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hA₀ t)) (mul_nonneg hMfsPos.le hWu))
        _ = M_fs * (∑ _u : U, ∑ t : Bx, 2 * ((2 : ℝ) ^ J * A₀ t * W_u)) * (d : ℝ) ^ 2 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = (M_fs * fee_univ) * (d : ℝ) ^ 2 := by rw [hCardEq]
    calc
      (∑ u : U, ∑ t : Bx, 2 * mass u * ((2 : ℝ) ^ J * A₀ t * (M_fs * W_u))) * h ^ (Q + 1)
        ≤ ((M_fs * fee_univ) * (d : ℝ) ^ 2) * h ^ (Q + 1) :=
          mul_le_mul_of_nonneg_right hSumLe (pow_nonneg hRatio.1 _)
      _ = (M_fs * fee_univ) * ((d : ℝ) ^ 2 * h ^ (Q + 1)) := by ring
  refine ⟨hPriced.1.increase hCash, hPriced.2.increase ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCash (by positivity)) hm.le

/-- **Stage-A Universal-Box Cutoff Stress & Polynomial Column Price**:
Instantiates `compact_column_spatial_jet` and `exists_compact_native_cut_stress_price` ONCE at
Stage A on `univCompactBox` and scales linearly by `M_fs ≥ 1` — ZERO late-room `IsCompact K`! -/
theorem universal_cut_stress_and_column_price
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (S_ord D₀ J N : ℕ)
    (M_H c_pd M_ξ : ℝ) (hc : 0 < c_pd)
    (χ : E n → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (one : ∀ y : E n, ‖y‖ < 1 → χ y = 1) :
    ∃ amp_univ tail_univ : ℝ, 0 ≤ amp_univ ∧ 0 ≤ tail_univ ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (E n))
        (hSymm : H.transpose = H)
        (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H q.1 q.2), ξ) ∈ compactHessXi n M_H c_pd M_ξ)
        (z x : E n) (v d b : {r : ℝ // 0 < r}),
        (d : ℝ) ≤ 1 → (d : ℝ) ≤ b → (v : ℝ) ≤ (d : ℝ) ^ 2 →
        ∀ ρ ∈ Icc (0 : ℝ) 1,
        ∀ (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) (hLen : vs.length = S_ord + 1)
          (M_fs : ℝ), 1 ≤ M_fs →
        (∀ t : Fin vs.length, ∀ a, (vs.get t a).totalDegree ≤ D₀) →
        (∀ t : Fin (normalizeHistory ((b : ℝ) : ℂ) vs).length, ∀ a,
          ((normalizeHistory ((b : ℝ) : ℂ) vs).get t a).totalDegree ≤ D₀ ∧
          polyCutNorm D₀ ((normalizeHistory ((b : ℝ) : ℂ) vs).get t a) ≤ M_fs) →
        have hPos : (phaseImaginaryWeight H).PosDef := by
          have hMem := compactHessXi_subset_omegaHess n hc hHX
          simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm H hSymm] using hMem.1
        (∀ t : Fin (normalizeHistory ((b : ℝ) : ℂ) vs).length, ∀ y₀ : E n, ∀ a : Fin n,
          SpatialObserverJet J y₀
            (fun y => eval (fun i => (y i : ℂ)) ((normalizeHistory ((b : ℝ) : ℂ) vs).get t a))
            (M_fs * amp_univ * (1 + ‖y₀‖) ^ (D₀ + 1)) ∧
          ∀ l : Fin n, SpatialObserverJet J y₀
            (fun y => eval (fun i => (y i : ℂ)) (envelopeRow 1 H l ((normalizeHistory ((b : ℝ) : ℂ) vs).get t a)))
            (M_fs * amp_univ * (1 + ‖y₀‖) ^ (D₀ + 1))) ∧
        ForcingJet J v Set.univ {x}
          (cutoffStress j (observationCut χ z d ρ)
            (covectorChannel false (pulledPrimary H hSymm hPos ξ z d vs)))
          (M_fs * tail_univ * ((d : ℝ) ^ 2 * ρ ^ (N + 1))) := by
  classical
  let K_u := univCompactBox n S_ord D₀ M_H c_pd M_ξ
  let Ω_u : Set (UnivBoxParam n S_ord D₀) := (omegaHess n ×ˢ Set.univ) ×ˢ Set.univ
  have hKuComp : IsCompact K_u := isCompact_univCompactBox n S_ord D₀ M_H c_pd M_ξ
  have hKuSub : K_u ⊆ Ω_u := fun p hp => ⟨compactHessXi_subset_omegaHess n hc hp.1, mem_univ _⟩
  let H_u : UnivBoxParam n S_ord D₀ → Matrix (Fin n) (Fin n) ℂ := fun p => hessVecToSymMatrix p.1.1
  let ξ_u : UnivBoxParam n S_ord D₀ → StrongDual ℝ (E n) := fun p => p.1.2
  let fs_u : List (UnivBoxParam n S_ord D₀ → Fin n → MvPolynomial (Fin n) ℂ) :=
    List.ofFn (fun u : Fin (S_ord + 1) => univPolyCol (D₀ := D₀) u)
  have hsH_u (a l : Fin n) : ContDiffOn ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => H_u p a l) Ω_u := by
    have h1 : ContDiff ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => p.1.1 (a, l)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (a, l) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => p.1.1 (l, a)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (l, a) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    exact ((h1.add h2).div_const 2).contDiffOn
  have hsξ_u : ContDiffOn ℝ ∞ ξ_u Ω_u := (contDiff_snd.comp contDiff_fst).contDiffOn
  have hsc_u : ∀ f ∈ fs_u, SmoothColumnOn Ω_u f := by
    intro f hf; rw [List.mem_ofFn] at hf; obtain ⟨u, rfl⟩ := hf; exact univPolyCol_smooth u Ω_u
  have hSymm_u (p : UnivBoxParam n S_ord D₀) (_ : p ∈ Ω_u) : (H_u p).transpose = H_u p :=
    hessVecToSymMatrix_transpose p.1.1
  have hPos_u (p : UnivBoxParam n S_ord D₀) (hp : p ∈ Ω_u) : (phaseImaginaryWeight (H_u p)).PosDef := hp.1.1
  obtain ⟨amp_u, hAmpU, hColU⟩ := compact_column_spatial_jet K_u hKuComp fs_u H_u 1 J D₀
    (fun f hf a e => (hsc_u f hf a e).mono hKuSub) (fun i l => (hsH_u i l).mono hKuSub)
  obtain ⟨tail_u, hTailU, hCutU⟩ := exists_compact_native_cut_stress_price j J N D₀ K_u Ω_u
    hKuComp hKuSub H_u ξ_u fs_u hsH_u hsξ_u hsc_u hSymm_u hPos_u χ compact smooth one
  refine ⟨amp_u, tail_u, hAmpU, hTailU, ?_⟩
  intro H ξ hSymm hHX z x v d b hd1 hdb hvd ρ hρ vs hLen M_fs hMfs hVsDeg hNormDeg hPos
  have hMfsPos : 0 < M_fs := lt_of_lt_of_le zero_lt_one hMfs
  let normH := normalizeHistory ((b : ℝ) : ℂ) vs
  have hNormLen : normH.length = S_ord + 1 := by simp [normH, hLen]
  let idxCast : Fin (S_ord + 1) ≃ Fin normH.length := finCongr hNormLen.symm
  let p_u : UnivBoxParam n S_ord D₀ :=
    ((WithLp.toLp 2 (fun q : Fin n × Fin n => H q.1 q.2), ξ),
     fun u l => (M_fs⁻¹ : ℝ) •
       (cutSpaceEquiv n D₀).symm ⟨normH.get (idxCast u) l,
         (mem_restrictTotalDegree _ _ _).mpr (hNormDeg (idxCast u) l).1⟩)
  have hPuMem : p_u ∈ K_u := by
    refine ⟨hHX, fun u _ l _ => ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMfsPos.le)]
    have hNorm : ‖(cutSpaceEquiv n D₀).symm ⟨normH.get (idxCast u) l,
        (mem_restrictTotalDegree _ _ _).mpr (hNormDeg (idxCast u) l).1⟩‖ =
        polyCutNorm D₀ (normH.get (idxCast u) l) := rfl
    rw [hNorm]
    exact (inv_mul_le_iff₀ hMfsPos).mpr (by simpa only [mul_one] using (hNormDeg (idxCast u) l).2)
  have hHpu : H_u p_u = H := hessVecToSymMatrix_of_symm H hSymm
  have hξpu : ξ_u p_u = ξ := rfl
  let vs_u : List (Fin n → MvPolynomial (Fin n) ℂ) :=
    vs.map (fun col a => C ((M_fs⁻¹ : ℝ) : ℂ) * col a)
  have hNormEq : fs_u.map (fun f => f p_u) = normalizeHistory ((b : ℝ) : ℂ) vs_u := by
    have hNormScale : ∀ (l : List (Fin n → MvPolynomial (Fin n) ℂ)),
        normalizeHistory ((b : ℝ) : ℂ) (l.map (fun col a => C ((M_fs⁻¹ : ℝ) : ℂ) * col a)) =
        (normalizeHistory ((b : ℝ) : ℂ) l).map (fun col a => C ((M_fs⁻¹ : ℝ) : ℂ) * col a) := by
      intro l; induction l with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.map_cons, normalizeHistory, List.length_map, ih]
        congr 1; funext a
        simp only [Pi.smul_apply, smul_eq_C_mul]; ring
    rw [hNormScale vs]
    apply List.ext_getElem
    · simp [fs_u, hLen]
    · intro k hk₁ hk₂
      simp only [List.getElem_map, fs_u, List.getElem_ofFn, p_u]
      funext a
      dsimp only [univPolyCol]
      rw [← Complex.coe_smul M_fs⁻¹, map_smul, Submodule.coe_smul_of_tower, LinearEquiv.apply_symm_apply,
        smul_eq_C_mul]
      rfl
  have hVsUDeg : ∀ t : Fin vs_u.length, ∀ a, (vs_u.get t a).totalDegree ≤ D₀ := by
    intro t a
    have hEq : vs_u.get t a = C ((M_fs⁻¹ : ℝ) : ℂ) * vs.get ⟨t.val, by simpa [vs_u] using t.isLt⟩ a := by
      simp [vs_u]
    rw [hEq]
    exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add]; exact hVsDeg _ a)
  refine ⟨?_, ?_⟩
  · intro t y₀ a
    let f_u := univPolyCol (n := n) (D₀ := D₀) (idxCast.symm t)
    have hfMem : f_u ∈ fs_u := List.mem_ofFn.mpr ⟨idxCast.symm t, rfl⟩
    have hRowDegU : RowDegree D₀ (f_u p_u) := fun l =>
      (mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₀ (p_u.2 (idxCast.symm t) l)).property
    have hPairU := hColU f_u hfMem p_u hPuMem hRowDegU y₀ a
    have hScaleCol : normH.get t a = C (M_fs : ℂ) * f_u p_u a := by
      dsimp only [f_u, univPolyCol, p_u]
      rw [← Complex.coe_smul M_fs⁻¹, map_smul, Submodule.coe_smul_of_tower, LinearEquiv.apply_symm_apply,
        smul_eq_C_mul, ← mul_assoc, ← map_mul, idxCast.apply_symm_apply]
      have hInv : (M_fs : ℂ) * ((M_fs⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hMfsPos.ne', Complex.ofReal_one]
      rw [hInv, map_one, one_mul]
    refine ⟨?_, fun l => ?_⟩
    · have hSc1 := ForcingJet.scale isOpen_univ (subset_univ {y₀}) M_fs hPairU.1
      rw [abs_of_pos hMfsPos, ← mul_assoc] at hSc1
      exact ForcingJet.congr isOpen_univ (subset_univ {y₀}) hSc1 fun y _ => by
        rw [hScaleCol, map_mul, eval_C, Pi.smul_apply, Complex.real_smul]
    · have hSc2 := ForcingJet.scale isOpen_univ (subset_univ {y₀}) M_fs (hPairU.2 l)
      rw [abs_of_pos hMfsPos, ← mul_assoc] at hSc2
      exact ForcingJet.congr isOpen_univ (subset_univ {y₀}) hSc2 fun y _ => by
        rw [hHpu, hScaleCol, envelopeRow_smul_C, map_mul, eval_C, Pi.smul_apply, Complex.real_smul]
  · have hCutJetU := hCutU p_u hPuMem z x v d b hd1 hdb hvd ρ hρ vs_u hNormEq hVsUDeg
    have hSc := ForcingJet.scale isOpen_univ (subset_univ {x}) M_fs hCutJetU
    rw [abs_of_pos hMfsPos] at hSc
    have hPullScale (y : E n) (i : Fin n) :
        pulledPrimary H hSymm hPos ξ z d vs y i =
          (M_fs : ℂ) * pulledPrimary (H_u p_u) (hSymm_u p_u (hKuSub hPuMem)) (hPos_u p_u (hKuSub hPuMem)) (ξ_u p_u) z d vs_u y i := by
      have hWave : ∀ (t : ℂ) (obs : (Fin n → MvPolynomial (Fin n) ℂ) → ℂ)
          (hObs : ∀ col, obs (fun a => C ((M_fs⁻¹ : ℝ) : ℂ) * col a) = ((M_fs⁻¹ : ℝ) : ℂ) * obs col)
          (l : List (Fin n → MvPolynomial (Fin n) ℂ)),
          waveValue t obs (l.map (fun col a => C ((M_fs⁻¹ : ℝ) : ℂ) * col a)) =
            ((M_fs⁻¹ : ℝ) : ℂ) * waveValue t obs l := by
        intro t obs hObs l; induction l with
        | nil => simp [waveValue]
        | cons c cs ih =>
          simp only [List.map_cons, waveValue, List.length_map, hObs, ih, smul_eq_mul]
          ring
      have hInv : (M_fs : ℂ) * ((M_fs⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hMfsPos.ne', Complex.ofReal_one]
      have hFin : pulledPrimary (H_u p_u) (hSymm_u p_u (hKuSub hPuMem)) (hPos_u p_u (hKuSub hPuMem)) (ξ_u p_u) z d vs_u y i =
          ((M_fs⁻¹ : ℝ) : ℂ) * pulledPrimary H hSymm hPos ξ z d vs y i := by
        simp only [pulledPrimary, hHpu, hξpu, finitePrimaryCovector]
        rw [hWave _ _ (fun col => by simp only [singlePrimaryCovector_apply, map_mul, eval_C]; ring)]
      rw [hFin, ← mul_assoc, hInv, one_mul]
    have hCutEq : EqOn (fun y => M_fs • cutoffStress j (observationCut χ z d ρ)
          (covectorChannel false (pulledPrimary (H_u p_u) (hSymm_u p_u (hKuSub hPuMem))
            (hPos_u p_u (hKuSub hPuMem)) (ξ_u p_u) z d vs_u)) y)
        (cutoffStress j (observationCut χ z d ρ) (covectorChannel false (pulledPrimary H hSymm hPos ξ z d vs)))
        Set.univ := by
      intro y _
      have hCov (i : Fin n) :
          (pulledPrimary H hSymm hPos ξ z d vs y i).re =
            M_fs * (pulledPrimary (H_u p_u) (hSymm_u p_u (hKuSub hPuMem))
              (hPos_u p_u (hKuSub hPuMem)) (ξ_u p_u) z d vs_u y i).re := by
        rw [hPullScale y i, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hDual : (WithLp.toLp 2 (fun i => (pulledPrimary H hSymm hPos ξ z d vs y i).re) : E n) =
          M_fs • (WithLp.toLp 2 (fun i => (pulledPrimary (H_u p_u) (hSymm_u p_u (hKuSub hPuMem))
            (hPos_u p_u (hKuSub hPuMem)) (ξ_u p_u) z d vs_u y i).re) : E n) := by
        ext i; simp [hCov i]
      simp only [cutoffStress, covectorChannel_false, primaryRealPart, primaryRealCovector_eq, hDual, map_smul]
    refine (ForcingJet.congr isOpen_univ (subset_univ {x}) hSc hCutEq.symm).increase (le_of_eq ?_)
    ring

end PreStateUniversalBox

#print axioms resolventJetCoeff_ge_one
#print axioms resolventJetCoeff_mono
#print axioms iteratedFDeriv_resolvent_bound
#print axioms exists_originalCurlInverse_opNorm_bound
#print axioms originalCurlInverse_resolvent_jet
#print axioms exists_transportPair_opNorm_bound
#print axioms norm_metricRowGram_inverse_le
#print axioms room_kernel_dual_forcingJet
#print axioms isOpen_omegaHess
#print axioms isCompact_compactHessXi
#print axioms compactHessXi_subset_omegaHess
#print axioms isCompact_univCompactBox
#print axioms universal_nativeTaylor_lowered_price
#print axioms universal_cut_stress_and_column_price

end CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

