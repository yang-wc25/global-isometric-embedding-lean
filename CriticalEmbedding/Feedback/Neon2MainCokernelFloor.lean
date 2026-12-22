import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
import CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

/-!
# Zero-`Coefficients/` Half-Radius Box Bounds & Basis-Independent Cokernel Floor (`Neon2MainCokernelFloor`)

Pure zero-`Coefficients/` companion to `Neon2MainRatioLipschitz` supplying the four remaining
pre-state compact-box bounds on `cbk`'s half-radius tube required by `Neon2MainRoomHistoryJets`,
`Neon2MainRoomHomotopy`, and `Neon2MainTransportAssemble`:

1. **`nativePhysicalPair_smul_freq` & `nativePhysicalSampleAt_smul`**:
   Exact positive-radial scaling `ξ ↦ α • ξ`, `H ↦ α • H` (`0 < α`) preserving
   `NativePhysicalSampleAt` (all 8 conjuncts, including `OpenedScalarCorrection` via
   `native_gaussian_correction_at_irrational`).
2. **`intrCokernelQuad_pos_of_sample` & `carrierCokernelGram_floor_of_intr_and_close`**:
   100% real-linear, basis-independent coercivity floor `c_intr > 0` for
   `‖w - P_eucl(C) w‖² + ∑_i (mixedStressCovector j ξ (e_i) (P_eucl(C) w))² + ∑_r ⟨l_r, P_eucl(C) w⟩²`
   transferred cleanly to `carrierCokernelGram (Complex.I • car) L` on any room with
   orthonormal basis of `(«D».row x₀).ker` and `‖«D».row z - «D».row x₀‖ * ‖R₀‖ ≤ ε_cok`!
3. **`cell_halfRadius_cokernel_and_box_bounds` & `finite_halfRadius_cokernel_and_box_bounds`**:
   - Stage-A (`I_row`-independent): `(c_pd, M_ξ, M_br, M_ll)` ALL `> 0`, plus `NativePhysicalSampleAt`
     and `finrank ℝ (mixedStressPencil j w.2.1 (α • ξ)).ker = 2`.
   - Stage-B/C (`∀ I_row ≥ 0`): `c_intr > 0` on `domI`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainCokernelFloor

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Positive-Radial Scaling & Basis-Independent Cokernel Coercivity -/

section LinearAlgebra

variable {n k : ℕ} {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

private lemma mixedStressCovector_smul_left (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (α : ℝ) (ξ u : StrongDual ℝ (E n)) :
    mixedStressCovector j (α • ξ) u = α • mixedStressCovector j ξ u := by
  ext q; rfl

private lemma mixedStressPencil_smul_left (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (C : S →L[ℝ] E k) (α : ℝ) (ξ u : StrongDual ℝ (E n)) :
    mixedStressPencil j C (α • ξ) u = α • mixedStressPencil j C ξ u := by
  ext q; rfl

theorem finrank_mixedStressPencil_ker_smul (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (C : S →L[ℝ] E k) {α : ℝ} (hα : α ≠ 0) (ξ : StrongDual ℝ (E n)) :
    Module.finrank ℝ (mixedStressPencil j C (α • ξ)).ker =
      Module.finrank ℝ (mixedStressPencil j C ξ).ker := by
  have hKer : (mixedStressPencil j C (α • ξ)).ker = (mixedStressPencil j C ξ).ker := by
    ext u
    change mixedStressPencil j C (α • ξ) u = 0 ↔ mixedStressPencil j C ξ u = 0
    rw [mixedStressPencil_smul_left, smul_eq_zero]
    simp [hα]
  rw [hKer]

theorem nativePhysicalPair_smul_freq (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (eb : Module.Basis (Fin n) ℝ (E n))
    (C : S →L[ℝ] E k) (Drow : E n →L[ℝ] S →L[ℝ] E k)
    {α : ℝ} (ξ : StrongDual ℝ (E n)) (b : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S) :
    nativePhysicalPair j met eb C Drow (α • ξ) b l =
      ((nativePhysicalPair j met eb C Drow ξ b l).1, α • (nativePhysicalPair j met eb C Drow ξ b l).2) := by
  have hTab (i : Fin 2) :
      fullShapeJetTable j met eb (C, Drow) (α • ξ) (b i) l =
        ((fullShapeJetTable j met eb (C, Drow) ξ (b i) l).1,
         α • (fullShapeJetTable j met eb (C, Drow) ξ (b i) l).2) := by
    refine Prod.ext rfl ?_
    ext a r
    change (mixedStressCovector j (α • ξ) (b i)) (metricRowRightInverse met C (Drow (eb a) (l r))) =
      α * (mixedStressCovector j ξ (b i)) (metricRowRightInverse met C (Drow (eb a) (l r)))
    rw [mixedStressCovector_smul_left, _root_.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · ext a r; simp only [nativePhysicalPair, hTab]
  · ext a r
    apply Complex.ext <;>
      simp [nativePhysicalPair, openedRightTable, physicalRightColumns, columnsOfRealImag,
        hTab, Fintype.linearCombination_apply_single]

theorem phaseImaginaryWeight_smul_posDef {H : Matrix (Fin n) (Fin n) ℂ}
    (hPos : (phaseImaginaryWeight H).PosDef) {α : ℝ} (hα : 0 < α) :
    (phaseImaginaryWeight (α • H)).PosDef := by
  have hEq : phaseImaginaryWeight (α • H) = α • phaseImaginaryWeight H := by
    ext i l; simp [phaseImaginaryWeight, Complex.real_smul]
  rw [hEq]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hPos.1.apply a b]
  · intro v hv
    have hvp := Complex.pos_iff.mp (hPos.dotProduct_mulVec_pos hv)
    have hmul : star v ⬝ᵥ ((α • phaseImaginaryWeight H) *ᵥ v) =
        (α : ℂ) * (star v ⬝ᵥ (phaseImaginaryWeight H *ᵥ v)) := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
    rw [hmul, Complex.pos_iff]
    exact ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact mul_pos hα hvp.1,
      by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hvp.2, mul_zero]⟩

theorem nativePhysicalSampleAt_smul (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (eb : Module.Basis (Fin n) ℝ (E n))
    (C : S →L[ℝ] E k) (Drow : E n →L[ℝ] S →L[ℝ] E k)
    (ξ : StrongDual ℝ (E n)) (b : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
    (H : Matrix (Fin n) (Fin n) ℂ) {α : ℝ} (hα : 0 < α)
    (hS : NativePhysicalSampleAt j met eb C Drow ξ b l H) :
    NativePhysicalSampleAt j met eb C Drow (α • ξ) b l (α • H) := by
  obtain ⟨h1, h2, hSym, hEq, hIm, hCompat, hGram, _⟩ := hS
  let T := nativePhysicalPair j met eb C Drow ξ b l
  have hPair : nativePhysicalPair j met eb C Drow (α • ξ) b l = (T.1, α • T.2) :=
    nativePhysicalPair_smul_freq j met eb C Drow ξ b l
  have hSymA : (α • H).transpose = α • H := by
    ext i r
    have hS0 := congrFun (congrFun hSym i) r
    simpa only [Matrix.transpose_apply, Matrix.smul_apply] using congrArg (α • ·) hS0
  have hEqA : (α • H) * T.1 = α • T.2 := by rw [Matrix.smul_mul, hEq]
  have hImA : (phaseImaginaryWeight (α • H)).PosDef := phaseImaginaryWeight_smul_posDef hIm hα
  have hCompatA : phaseCompatibilityMatrix T.1 (α • T.2) = 0 := by
    ext a r
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a r) hCompat
    simp only [phaseCompatibilityMatrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Complex.real_smul, Matrix.zero_apply] at h0 ⊢
    calc
      ∑ x, T.1 x a * ((α : ℂ) * T.2 x r) - ∑ x, ((α : ℂ) * T.2 x a) * T.1 x r
          = (α : ℂ) * (∑ x, T.1 x a * T.2 x r - ∑ x, T.2 x a * T.1 x r) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  have hGramEq : phaseRowGram T.1 (α • T.2) = α • phaseRowGram T.1 T.2 := by
    ext a r
    simp only [phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.real_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul]
    simp only [mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
  have hGramA : (phaseRowGram T.1 (α • T.2)).PosDef := by
    rw [hGramEq]
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext a r
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, hGram.1.apply a r]
    · intro v hv
      have hvp := Complex.pos_iff.mp (hGram.dotProduct_mulVec_pos hv)
      have hmul : star v ⬝ᵥ ((α • phaseRowGram T.1 T.2) *ᵥ v) =
          (α : ℂ) * (star v ⬝ᵥ (phaseRowGram T.1 T.2 *ᵥ v)) := by
        simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
      rw [hmul, Complex.pos_iff]
      exact ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact mul_pos hα hvp.1,
        by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hvp.2, mul_zero]⟩
  unfold NativePhysicalSampleAt
  rw [hPair]
  refine ⟨fun i => by rw [mixedStressPencil_smul_left, h1 i, smul_zero],
    fun i => ⟨(h2 i).1, fun v => by rw [mixedStressCovector_smul_left, _root_.smul_apply, (h2 i).2 v, smul_zero]⟩,
    hSymA, hEqA, hImA, hCompatA, hGramA, fun hIrr => ?_⟩
  apply native_gaussian_correction_at_irrational eb (α • ξ) T.1 (α • T.2) (α • H) hSymA hEqA hImA hGramA
  simpa only [nativePhysicalRatio, hPair] using hIrr

/-- Complex quadratic form of `phaseImaginaryWeight H` splits cleanly into real and imaginary parts. -/
theorem phaseImaginaryWeight_quad_real_imag (H : Matrix (Fin n) (Fin n) ℂ) (_hSym : H.transpose = H)
    (v : EuclideanSpace ℂ (Fin n)) :
    let a : E n := WithLp.toLp 2 (fun i => (v i).re)
    let b : E n := WithLp.toLp 2 (fun i => (v i).im)
    (star (fun i => v i) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun i => v i)).re =
      ((fun i => a i) ⬝ᵥ realDampingMatrix H *ᵥ (fun i => a i)) +
      ((fun i => b i) ⬝ᵥ realDampingMatrix H *ᵥ (fun i => b i)) := by
  intro a b
  have hExpand : (star (fun i => v i) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun i => v i)).re =
      ∑ i : Fin n, ∑ r : Fin n, (H i r).im * ((v i).re * (v r).re + (v i).im * (v r).im) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, phaseImaginaryWeight,
      Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hExpand]
  simp only [dotProduct, Matrix.mulVec, realDampingMatrix, a, b, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Basis-independent real cokernel quadratic form on `S`. -/
def intrCokernelQuad (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (C : S →L[ℝ] E k) (ξ : StrongDual ℝ (E n)) (l : Fin 2 → S) (w : S) : ℝ :=
  let eucl : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let P := metricKernelProjection eucl C
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  ‖w - P w‖ ^ 2 +
    (∑ i : Fin n, (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (P w)) ^ 2) +
    (∑ r : Fin 2, (inner ℝ (l r) (P w)) ^ 2)

theorem intrCokernelQuad_smul_ge (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (C : S →L[ℝ] E k) (ξ : StrongDual ℝ (E n)) (l : Fin 2 → S) {α : ℝ} (hα : 1 ≤ α) (w : S) :
    intrCokernelQuad j C ξ l w ≤ intrCokernelQuad j C (α • ξ) l w := by
  unfold intrCokernelQuad
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) le_rfl
  rw [mixedStressCovector_smul_left, _root_.smul_apply, smul_eq_mul, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [hα])

/-- Elementary real linear-algebra positivity of `intrCokernelQuad` at every ordinary sample. -/
theorem intrCokernelQuad_pos_of_sample (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] E k) (Drow : E n →L[ℝ] S →L[ℝ] E k)
    (hOnto : Function.Surjective C) (hDim : Module.finrank ℝ C.ker = n)
    (ξ : StrongDual ℝ (E n)) (b : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (hOrd : Module.finrank ℝ (mixedStressPencil j C ξ).ker = 2)
    (hS : NativePhysicalSampleAt j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C Drow ξ b l H)
    {w : S} (hw : w ≠ 0) :
    0 < intrCokernelQuad j C ξ l w := by
  let eucl : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have hEuclPos : ∀ v : S, v ≠ 0 → 0 < eucl v v := fun _ hv => real_inner_self_pos.mpr hv
  let P := metricKernelProjection eucl C
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  have hNN : 0 ≤ intrCokernelQuad j C ξ l w := by
    unfold intrCokernelQuad; positivity
  refine lt_of_le_of_ne hNN fun hZero => hw ?_
  have hQ0 : intrCokernelQuad j C ξ l w = 0 := hZero.symm
  have h1 : ‖w - P w‖ ^ 2 = 0 := by
    have hA : 0 ≤ ∑ i : Fin n, (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (P w)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB : 0 ≤ ∑ r : Fin 2, (inner ℝ (l r) (P w)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hC : 0 ≤ ‖w - P w‖ ^ 2 := sq_nonneg _
    unfold intrCokernelQuad at hQ0
    linarith only [hQ0, hA, hB, hC]
  have h2 : ∑ i : Fin n, (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (P w)) ^ 2 = 0 := by
    have hB : 0 ≤ ∑ r : Fin 2, (inner ℝ (l r) (P w)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA : 0 ≤ ∑ i : Fin n, (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (P w)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold intrCokernelQuad at hQ0
    linarith only [hQ0, h1, hA, hB]
  have h3 : ∑ r : Fin 2, (inner ℝ (l r) (P w)) ^ 2 = 0 := by
    unfold intrCokernelQuad at hQ0; linarith only [hQ0, h1, h2]
  have hPw : P w = w := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))).symm
  have hwKer : w ∈ C.ker := by
    rw [← hPw]
    change C (w - metricRowRightInverse eucl C (C w)) = 0
    rw [map_sub, metricRowRightInverse_rightInverse eucl hEuclPos C hOnto, sub_self]
  have hMix0 (i : Fin n) : mixedStressCovector j ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) w = 0 := by
    rw [← hPw]
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp h
  have hInn0 (r : Fin 2) : inner ℝ (l r) w = 0 := by
    rw [← hPw]
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3 r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp h
  -- Step 1: `l 0, l 1` are linearly independent because `(phaseRowGram T.1 T.2).PosDef`!
  let lK : Fin 2 → C.ker := fun r => ⟨l r, (hS.2.1 r).1⟩
  have hLinInd : LinearIndependent ℝ lK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let vC : Fin 2 → ℂ := fun r => (c r : ℂ)
    let T := nativePhysicalPair j met e₀.toBasis C Drow ξ b l
    have hcS : c 0 • l 0 + c 1 • l 1 = 0 := by
      have h := congrArg Subtype.val hc
      rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at h
      exact h
    have hT1v : T.1 *ᵥ vC = 0 := by
      funext a
      have hTab (i : Fin 2) : ∑ r : Fin 2, c r * (fullShapeJetTable j met e₀.toBasis (C, Drow) ξ (b i) l).1 a r = 0 := by
        have hEq : ∑ r : Fin 2, c r * (fullShapeJetTable j met e₀.toBasis (C, Drow) ξ (b i) l).1 a r =
            (e₀.toBasis.coord a) (contractionKernelCovectorOperator j.toLinearMap (b i) (c 0 • l 0 + c 1 • l 1)) := by
          simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]; rfl
        rw [hEq, hcS, map_zero, map_zero]
      apply Complex.ext
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.zero_re, Complex.re_sum,
          Complex.mul_re, vC, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hEq : ∑ r : Fin 2, (T.1 a r).re * c r =
            ∑ r : Fin 2, c r * (fullShapeJetTable j met e₀.toBasis (C, Drow) ξ (b 0) l).1 a r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [T, nativePhysicalPair, openedRightTable, physicalRightColumns, columnsOfRealImag,
            Fintype.linearCombination_apply_single, mul_comm]
        rw [hEq, hTab 0]
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.zero_im, Complex.im_sum,
          Complex.mul_im, vC, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        have hEq : ∑ r : Fin 2, (T.1 a r).im * c r =
            ∑ r : Fin 2, c r * (fullShapeJetTable j met e₀.toBasis (C, Drow) ξ (b 1) l).1 a r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [T, nativePhysicalPair, openedRightTable, physicalRightColumns, columnsOfRealImag,
            Fintype.linearCombination_apply_single, mul_comm]
        rw [hEq, hTab 1]
    have hvC0 : vC = 0 := by
      by_contra hvNe
      have hPos := hS.2.2.2.2.2.2.1.dotProduct_mulVec_pos hvNe
      have hQuad0 : star vC ⬝ᵥ phaseRowGram T.1 T.2 *ᵥ vC = 0 := by
        unfold phaseRowGram
        rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT1v, Matrix.mulVec_zero, dotProduct_zero,
          sub_zero, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hT1v,
          star_zero, zero_dotProduct, smul_zero]
      rw [hQuad0] at hPos
      exact lt_irrefl 0 hPos
    intro r
    exact Complex.ofReal_eq_zero.mp (congrFun hvC0 r)
  -- Step 2: `Φ : C.ker →ₗ[ℝ] (Fin n → ℝ)` has `finrank ℝ Φ.ker = 2 = finrank ℝ (span lK)`!
  let Φ : C.ker →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q i => mixedStressCovector j ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) q.1
      map_add' := fun _ _ => by ext i; simp [map_add]
      map_smul' := fun _ _ => by ext i; simp [map_smul] }
  let eKer : Module.Basis (Fin n) ℝ C.ker := (Module.finBasis ℝ C.ker).reindex (finCongr hDim)
  let M_Φ : Matrix (Fin n) (Fin n) ℝ := fun i a => Φ (eKer a) i
  have hRankΦ : Module.finrank ℝ (LinearMap.range Φ) = M_Φ.rank := by
    have hComp : Φ = M_Φ.mulVecLin.comp eKer.equivFun.toLinearMap := by
      ext q i
      change Φ q i = ∑ a : Fin n, Φ (eKer a) i * (eKer.repr q a)
      conv_lhs => rw [← eKer.sum_repr q, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hRangeEq : LinearMap.range Φ = LinearMap.range M_Φ.mulVecLin := by
      rw [hComp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eKer.equivFun.surjective)]
    rw [hRangeEq]; rfl
  let ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin M_Φ.transpose
  have hKerPsi : Module.finrank ℝ (LinearMap.ker ψ) = 2 := by
    let isoDual : (Fin n → ℝ) ≃ₗ[ℝ] StrongDual ℝ (E n) :=
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv).trans
        (InnerProductSpace.toDual ℝ (E n)).toLinearEquiv
    have hIsoKer : LinearMap.ker ψ = (mixedStressPencil j C ξ).ker.comap isoDual.toLinearMap := by
      ext c
      simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ψ,
        Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
      have hApp (a : Fin n) : (M_Φ.transpose *ᵥ c) a =
          (mixedStressPencil j C ξ (isoDual c)) (eKer a) := by
        have hIsoEq : isoDual c = ∑ i : Fin n, c i • InnerProductSpace.toDual ℝ (E n) (e₀ i) := by
          have hE : (EuclideanSpace.equiv (Fin n) ℝ).symm c = ∑ i : Fin n, c i • e₀ i := by
            have h1 := (e₀.sum_repr ((EuclideanSpace.equiv (Fin n) ℝ).symm c)).symm
            rw [h1]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [e₀, EuclideanSpace.basisFun_repr]
            rfl
          change InnerProductSpace.toDual ℝ (E n) ((EuclideanSpace.equiv (Fin n) ℝ).symm c) = _
          rw [hE, map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
        rw [hIsoEq, map_sum]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_Φ, Φ, LinearMap.coe_mk,
          AddHom.coe_mk, _root_.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, _root_.smul_apply, smul_eq_mul, mul_comm]
        rfl
      constructor
      · intro h
        change mixedStressPencil j C ξ (isoDual c) = 0
        ext q
        rw [← eKer.sum_repr q, map_sum, _root_.zero_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul, smul_eq_mul, ← hApp a, h a, mul_zero]
      · intro h a
        have h' : mixedStressPencil j C ξ (isoDual c) = 0 := h
        rw [hApp a, h', _root_.zero_apply]
    rw [hIsoKer, ← hOrd]
    exact (Submodule.comap_equiv_eq_map_symm isoDual _).symm ▸ LinearEquiv.finrank_map_eq isoDual.symm _
  have hRankPhiEq : Module.finrank ℝ (LinearMap.range Φ) + 2 = n := by
    have hRN := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_pi, Fintype.card_fin, hKerPsi] at hRN
    have hR : Module.finrank ℝ (LinearMap.range ψ) = M_Φ.rank := by
      change M_Φ.transpose.rank = M_Φ.rank
      exact Matrix.rank_transpose M_Φ
    rw [hRankΦ, ← hR]; exact hRN
  have hKerPhiDim : Module.finrank ℝ (LinearMap.ker Φ) = 2 := by
    have hRN := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hDim] at hRN; omega
  have hSpanLe : Submodule.span ℝ (Set.range lK) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change Φ (lK r) = 0
    ext i; exact (hS.2.1 r).2 _
  have hSpanDim : Module.finrank ℝ (Submodule.span ℝ (Set.range lK)) = 2 := by
    rw [finrank_span_eq_card hLinInd, Fintype.card_fin]
  have hSpanEq : Submodule.span ℝ (Set.range lK) = LinearMap.ker Φ :=
    Submodule.eq_of_le_of_finrank_eq hSpanLe (hSpanDim.trans hKerPhiDim.symm)
  have hwMem : (⟨w, hwKer⟩ : C.ker) ∈ Submodule.span ℝ (Set.range lK) := by
    rw [hSpanEq]; ext i; exact hMix0 i
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hwMem
  have hcFin : ∑ r : Fin 2, c r • lK r = ⟨w, hwKer⟩ := by
    have hsum : (c.sum fun i a => a • lK i) = ∑ r : Fin 2, c r • lK r :=
      Finsupp.sum_fintype c (fun i a => a • lK i) (fun _ => zero_smul _ _)
    exact hsum.symm.trans hc
  have hwEq : w = ∑ r : Fin 2, c r • l r := by
    have h := congrArg Subtype.val hcFin
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, lK] using h.symm
  have hNormSq0 : inner ℝ w w = 0 := by
    calc
      inner ℝ w w = inner ℝ (∑ r : Fin 2, c r • l r) w := by rw [hwEq]
      _ = ∑ r : Fin 2, inner ℝ (c r • l r) w := sum_inner _ _ _
      _ = 0 := Finset.sum_eq_zero fun r _ => by rw [real_inner_smul_left, hInn0 r, mul_zero]
  exact inner_self_eq_zero.mp hNormSq0

/-- **Basis-Independent Cokernel Coercivity Transfer to Room Graph Coordinates**:
Converts `intrCokernelQuad` coercivity `c_intr > 0` + orthonormal `basis` of `(«D».row x₀).ker`
+ room closeness `‖«D».row z - «D».row x₀‖ * ‖R₀‖ ≤ ε` into `(c_intr / 4)`-coercivity of
`carrierCokernelGram (Complex.I • car) L`! -/
theorem carrierCokernelGram_floor_of_intr_and_close {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S k F e μ)
    (O : Set (E n)) (opO : IsOpen O) (x₀ : E n) (hx₀ : x₀ ∈ O) (hOsub : O ⊆ «D».domain)
    (hSmall : ∀ z ∈ O,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
    (basis : OrthonormalBasis (Fin n) ℝ («D».row x₀).ker)
    (c_intr M_ll ε : ℝ) (hc : 0 < c_intr) (hMll : 0 ≤ M_ll) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 8) (hε2 : 288 * (M_ll ^ 2 + 1) * ε ^ 2 ≤ c_intr)
    (z : E n) (hz : z ∈ O)
    (hCloseZ : ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ ≤ ε)
    (ξ : StrongDual ℝ (E n)) (l : Fin 2 → S)
    (hlKer : ∀ r, l r ∈ («D».row z).ker) (hlNorm : ∀ r, ‖l r‖ ≤ M_ll)
    (hIntr : ∀ w : S, c_intr * ‖w‖ ^ 2 ≤ intrCokernelQuad «D».stress («D».row z) ξ l w) :
    let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hOsub hSmall
    let car := physicalKernelSymbol «D».stress (nativeGraphRows «D» graph basis.toBasis z) ξ z
    let L : Matrix (Fin 2) (Fin n) ℂ := fun r a => (nativeGraphLeft «D» graph basis.toBasis l r a : ℂ)
    ∀ v : EuclideanSpace ℂ (Fin n),
      (c_intr / 4) * ‖v‖ ^ 2 ≤
        (star (fun a => v a) ⬝ᵥ carrierCokernelGram (Complex.I • car) L *ᵥ (fun a => v a)).re := by
  intro graph car L v
  let R₀ := metricRowRightInverse («D».metric x₀) («D».row x₀)
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let eucl : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have hEuclPos : ∀ q : S, q ≠ 0 → 0 < eucl q q := fun _ hq => real_inner_self_pos.mpr hq
  -- Helper: real-vector bound for any `a : Fin n → ℝ`
  have hRealVec (a : Fin n → ℝ) :
      (c_intr / 4) * (∑ j : Fin n, (a j) ^ 2) ≤
        (∑ i : Fin n, (∑ j : Fin n, mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (graph.inclusion z (basis j)) * a j) ^ 2) +
        (∑ r : Fin 2, (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) ^ 2) := by
    let uK : («D».row x₀).ker := ∑ j : Fin n, a j • basis j
    have huNormSq : ‖(uK : S)‖ ^ 2 = ∑ j : Fin n, (a j) ^ 2 := by
      change ‖uK‖ ^ 2 = _
      have hR := basis.repr.norm_map uK
      rw [← hR, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [uK, map_sum, map_smul, basis.repr_self, Pi.single_apply]
    let w : S := graph.inclusion z uK
    have hwKer : w ∈ («D».row z).ker := by
      change «D».row z (graph.fiberEquiv z hz uK).1 = 0
      exact (graph.fiberEquiv z hz uK).2
    have hPw : metricKernelProjection eucl («D».row z) w = w := by
      change w - metricRowRightInverse eucl («D».row z) («D».row z w) = w
      rw [show «D».row z w = 0 from hwKer, map_zero, sub_zero]
    -- `‖w - uK‖ ≤ 2 * ε * ‖uK‖`
    have hwuDiff : ‖w - (uK : S)‖ ≤ 2 * ε * ‖(uK : S)‖ := by
      let T_z : E k →L[ℝ] E k := («D».row z).comp R₀
      have hRight0 : ∀ y : E k, «D».row x₀ (R₀ y) = y :=
        metricRowRightInverse_rightInverse («D».metric x₀) («D».positive x₀ (hOsub hx₀))
          («D».row x₀) («D».onto x₀ (hOsub hx₀))
      have hT0 : T_z - ContinuousLinearMap.id ℝ (E k) = («D».row z - «D».row x₀).comp R₀ := by
        ext y; simp [T_z, hRight0]
      have hTsub : ‖T_z - ContinuousLinearMap.id ℝ (E k)‖ ≤ 1 / 2 := by
        rw [hT0]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hCloseZ.trans (by linarith only [hε1]))
      have hTinv : T_z.IsInvertible := by
        have hInj : Function.Injective T_z.toLinearMap := by
          rw [injective_iff_map_eq_zero]
          intro y hy; by_contra hy0
          have hPos := norm_pos_iff.mpr hy0
          have h1 : ‖y‖ = ‖(T_z - ContinuousLinearMap.id ℝ (E k)) y‖ := by
            change ‖y‖ = ‖T_z y - y‖; rw [show T_z y = 0 from hy, zero_sub, norm_neg]
          have h2 : ‖(T_z - ContinuousLinearMap.id ℝ (E k)) y‖ ≤ (1 / 2 : ℝ) * ‖y‖ :=
            ((T_z - ContinuousLinearMap.id ℝ (E k)).le_opNorm y).trans (mul_le_mul_of_nonneg_right hTsub (norm_nonneg y))
          linarith only [hPos, h1, h2]
        exact ⟨(LinearEquiv.ofBijective T_z.toLinearMap ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩).toContinuousLinearEquiv,
          ContinuousLinearMap.ext fun _ => rfl⟩
      have hInvNorm : ‖T_z.inverse‖ ≤ 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
        let q := T_z.inverse y
        have hTq : T_z q = y := hTinv.self_apply_inverse y
        have hEq : q - y = -(T_z - ContinuousLinearMap.id ℝ (E k)) q := by
          simp only [_root_.sub_apply, ContinuousLinearMap.id_apply, hTq, neg_sub]
        have hDiff : ‖q - y‖ ≤ (1 / 2 : ℝ) * ‖q‖ := by
          rw [hEq, norm_neg]
          exact ((T_z - ContinuousLinearMap.id ℝ (E k)).le_opNorm q).trans (mul_le_mul_of_nonneg_right hTsub (norm_nonneg q))
        have hTri : ‖q‖ - ‖y‖ ≤ ‖q - y‖ := norm_sub_norm_le q y
        linarith only [hDiff, hTri]
      have hWsub : w - (uK : S) = -(R₀ (T_z.inverse ((«D».row z - «D».row x₀) (uK : S)))) := by
        have hu0 : «D».row x₀ (uK : S) = 0 := uK.2
        change ((uK : S) - R₀ (T_z.inverse («D».row z (uK : S)))) - (uK : S) = _
        rw [sub_sub_cancel_left, _root_.sub_apply, hu0, sub_zero]
      rw [hWsub, norm_neg]
      calc
        ‖R₀ (T_z.inverse ((«D».row z - «D».row x₀) (uK : S)))‖
            ≤ ‖R₀‖ * (‖T_z.inverse‖ * (‖«D».row z - «D».row x₀‖ * ‖(uK : S)‖)) :=
              (R₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((T_z.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((«D».row z - «D».row x₀).le_opNorm _) (norm_nonneg _)))
                (norm_nonneg _))
        _ = ‖T_z.inverse‖ * (‖«D».row z - «D».row x₀‖ * ‖R₀‖) * ‖(uK : S)‖ := by ring
        _ ≤ 2 * ε * ‖(uK : S)‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hInvNorm hCloseZ (by positivity) (by norm_num)) (norm_nonneg _)
    -- `‖(graph.coordinates (l r) : S) - l r‖ ≤ ε * ‖l r‖`
    have hCoordDiff (r : Fin 2) : ‖(graph.coordinates (l r) : S) - l r‖ ≤ ε * ‖l r‖ := by
      have hl0 : «D».row z (l r) = 0 := hlKer r
      have hEq : (graph.coordinates (l r) : S) - l r = R₀ ((«D».row z - «D».row x₀) (l r)) := by
        change (l r - R₀ («D».row x₀ (l r))) - l r = _
        rw [sub_sub_cancel_left, _root_.sub_apply, hl0, zero_sub, map_neg]
      rw [hEq]
      calc
        ‖R₀ ((«D».row z - «D».row x₀) (l r))‖
            ≤ ‖R₀‖ * (‖«D».row z - «D».row x₀‖ * ‖l r‖) :=
              (R₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((«D».row z - «D».row x₀).le_opNorm _) (norm_nonneg _))
        _ = (‖«D».row z - «D».row x₀‖ * ‖R₀‖) * ‖l r‖ := by ring
        _ ≤ ε * ‖l r‖ := mul_le_mul_of_nonneg_right hCloseZ (norm_nonneg _)
    -- Compare `(L_real *ᵥ a) r = inner (graph.coordinates (l r)) uK` with `inner (l r) w`!
    have hLeftEq (r : Fin 2) :
        ∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j =
          inner ℝ (graph.coordinates (l r) : S) (uK : S) := by
      change ∑ j : Fin n, (basis.toBasis.coord j (graph.coordinates (l r))) * a j = _
      have hCoord (j : Fin n) : basis.toBasis.coord j (graph.coordinates (l r)) =
          inner ℝ (basis j) (graph.coordinates (l r)) := by
        change (basis.repr (graph.coordinates (l r))) j = _
        exact OrthonormalBasis.repr_apply_apply basis (graph.coordinates (l r)) j
      simp_rw [hCoord]
      change _ = inner ℝ (graph.coordinates (l r)) uK
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, real_inner_comm (basis j) (graph.coordinates (l r)), mul_comm]
    have hLeftErr (r : Fin 2) :
        |inner ℝ (l r) w - ∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j| ≤
          3 * ε * M_ll * ‖(uK : S)‖ := by
      rw [hLeftEq r]
      have hSplit : inner ℝ (l r) w - inner ℝ (graph.coordinates (l r) : S) (uK : S) =
          inner ℝ (l r) (w - (uK : S)) - inner ℝ ((graph.coordinates (l r) : S) - l r) (uK : S) := by
        rw [inner_sub_right, inner_sub_left]; ring
      rw [hSplit]
      calc
        |inner ℝ (l r) (w - (uK : S)) - inner ℝ ((graph.coordinates (l r) : S) - l r) (uK : S)|
            ≤ |inner ℝ (l r) (w - (uK : S))| + |inner ℝ ((graph.coordinates (l r) : S) - l r) (uK : S)| := abs_sub _ _
        _ ≤ ‖l r‖ * ‖w - (uK : S)‖ + ‖(graph.coordinates (l r) : S) - l r‖ * ‖(uK : S)‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ M_ll * (2 * ε * ‖(uK : S)‖) + (ε * M_ll) * ‖(uK : S)‖ :=
              add_le_add (mul_le_mul (hlNorm r) hwuDiff (norm_nonneg _) hMll)
                (mul_le_mul_of_nonneg_right ((hCoordDiff r).trans (mul_le_mul_of_nonneg_left (hlNorm r) hε0)) (norm_nonneg _))
        _ = 3 * ε * M_ll * ‖(uK : S)‖ := by ring
    have hMixEq (i : Fin n) :
        ∑ j : Fin n, mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (graph.inclusion z (basis j)) * a j =
          mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) w := by
      have hwSum : w = ∑ j : Fin n, a j • graph.inclusion z (basis j) := by
        change graph.inclusion z (∑ j : Fin n, a j • basis j) = _
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
      rw [hwSum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hIntrW := hIntr w
    unfold intrCokernelQuad at hIntrW
    dsimp only at hIntrW
    rw [hPw, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hIntrW
    have hWnorm : (3 / 4 : ℝ) * ‖(uK : S)‖ ≤ ‖w‖ := by
      have hTri : ‖(uK : S)‖ - ‖w‖ ≤ ‖w - (uK : S)‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      nlinarith only [hTri, hwuDiff, hε1, norm_nonneg (uK : S)]
    have hSqLeft (r : Fin 2) :
        (inner ℝ (l r) w) ^ 2 ≤
          (3 / 2 : ℝ) * (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) ^ 2 +
            3 * (3 * ε * M_ll * ‖(uK : S)‖) ^ 2 := by
      have h1 := hLeftErr r
      have hSq : (inner ℝ (l r) w - ∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) ^ 2 ≤
          (3 * ε * M_ll * ‖(uK : S)‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith only [hSq, sq_nonneg ((∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) -
        2 * (inner ℝ (l r) w - ∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j))]
    have hSumLeft : ∑ r : Fin 2, (inner ℝ (l r) w) ^ 2 ≤
        (3 / 2 : ℝ) * (∑ r : Fin 2, (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) ^ 2) +
          54 * (ε ^ 2 * M_ll ^ 2) * ‖(uK : S)‖ ^ 2 := by
      calc
        ∑ r : Fin 2, (inner ℝ (l r) w) ^ 2
            ≤ ∑ r : Fin 2, ((3 / 2 : ℝ) * (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) ^ 2 +
                3 * (3 * ε * M_ll * ‖(uK : S)‖) ^ 2) := Finset.sum_le_sum fun r _ => hSqLeft r
        _ = (3 / 2 : ℝ) * (∑ r : Fin 2, (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * a j) ^ 2) +
              54 * (ε ^ 2 * M_ll ^ 2) * ‖(uK : S)‖ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Fin.sum_univ_two]; ring
    simp_rw [hMixEq]
    have hMixNN : 0 ≤ ∑ i : Fin n, (mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i)) w) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hErrLe : 54 * (ε ^ 2 * M_ll ^ 2) ≤ (3 / 16 : ℝ) * c_intr := by nlinarith only [hε2, sq_nonneg ε]
    have hErrU : 54 * (ε ^ 2 * M_ll ^ 2) * ‖(uK : S)‖ ^ 2 ≤ (3 / 16 : ℝ) * c_intr * ‖(uK : S)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hErrLe (sq_nonneg ‖(uK : S)‖)
    have hWsq : (9 / 16 : ℝ) * ‖(uK : S)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      nlinarith only [hWnorm, norm_nonneg (uK : S), norm_nonneg w]
    have hCw : (9 / 16 : ℝ) * c_intr * ‖(uK : S)‖ ^ 2 ≤ c_intr * ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hWsq hc.le; linarith only [this]
    rw [← huNormSq]
    linarith only [hIntrW, hSumLeft, hMixNN, hErrU, hCw]
  -- Sum `hRealVec` on `re v` and `im v`!
  have hQuadEq : (star (fun a => v a) ⬝ᵥ carrierCokernelGram (Complex.I • car) L *ᵥ (fun a => v a)).re =
      ((∑ i : Fin n, (∑ j : Fin n, mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
          (graph.inclusion z (basis j)) * (v j).re) ^ 2) +
       (∑ r : Fin 2, (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * (v j).re) ^ 2)) +
      ((∑ i : Fin n, (∑ j : Fin n, mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
          (graph.inclusion z (basis j)) * (v j).im) ^ 2) +
       (∑ r : Fin 2, (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * (v j).im) ^ 2)) := by
    have hQ : star (fun a => v a) ⬝ᵥ carrierCokernelGram (Complex.I • car) L *ᵥ (fun a => v a) =
        (∑ i : Fin n, ((‖((Complex.I • car).conjTranspose *ᵥ (fun a => v a)) i‖ ^ 2 : ℝ) : ℂ)) +
        (∑ r : Fin 2, ((‖(L *ᵥ (fun a => v a)) r‖ ^ 2 : ℝ) : ℂ)) := by
      unfold carrierCokernelGram
      rw [Matrix.add_mulVec, dotProduct_add]
      congr 1
      · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          show star (fun a => v a) ᵥ* (Complex.I • car) = star ((Complex.I • car).conjTranspose *ᵥ (fun a => v a)) by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
      · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          show star (fun a => v a) ᵥ* L.conjTranspose = star (L *ᵥ (fun a => v a)) by
            rw [Matrix.star_mulVec]]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    rw [hQ, Complex.add_re, Complex.re_sum, Complex.re_sum]
    have hCarTerm (i : Fin n) :
        (((‖((Complex.I • car).conjTranspose *ᵥ (fun a => v a)) i‖ ^ 2 : ℝ) : ℂ)).re =
        (∑ j : Fin n, mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (graph.inclusion z (basis j)) * (v j).re) ^ 2 +
        (∑ j : Fin n, mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (graph.inclusion z (basis j)) * (v j).im) ^ 2 := by
      rw [Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hEntry (j : Fin n) : (Complex.I • car).conjTranspose i j =
          (-Complex.I) * ((mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (graph.inclusion z (basis j)) : ℝ) : ℂ) := by
        have hKerSelf : «D».kernelPart z (graph.inclusion z (basis j)) = graph.inclusion z (basis j) := by
          change graph.inclusion z (basis j) - metricRowRightInverse («D».metric z) («D».row z)
            («D».row z (graph.inclusion z (basis j))) = graph.inclusion z (basis j)
          rw [show «D».row z (graph.inclusion z (basis j)) = 0 from (graph.fiberEquiv z hz (basis j)).2, map_zero, sub_zero]
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_I, car, physicalKernelSymbol, nativeGraphRows,
          hKerSelf, Complex.conj_ofReal, OrthonormalBasis.coe_toBasis]
        ring
      have hSumEq : ((Complex.I • car).conjTranspose *ᵥ (fun a => v a)) i =
          (-Complex.I) * ∑ j : Fin n, ((mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (graph.inclusion z (basis j)) : ℝ) : ℂ) * v j := by
        simp only [Matrix.mulVec, dotProduct, hEntry, Finset.mul_sum, mul_assoc]
      rw [hSumEq]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, zero_mul, sub_zero, zero_sub, neg_mul, one_mul, zero_add,
        Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      ring
    have hLTerm (r : Fin 2) :
        (((‖(L *ᵥ (fun a => v a)) r‖ ^ 2 : ℝ) : ℂ)).re =
        (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * (v j).re) ^ 2 +
        (∑ j : Fin n, nativeGraphLeft «D» graph basis.toBasis l r j * (v j).im) ^ 2 := by
      rw [Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Matrix.mulVec, dotProduct, L, Complex.re_sum, Complex.im_sum, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hCarTerm, hLTerm, Finset.sum_add_distrib]; ring
  have hNormV : ‖v‖ ^ 2 = (∑ j : Fin n, (v j).re ^ 2) + (∑ j : Fin n, (v j).im ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hQuadEq, hNormV, mul_add]
  exact add_le_add (hRealVec fun j => (v j).re) (hRealVec fun j => (v j).im)

end LinearAlgebra

/-! ## Section 2: Half-Radius Tube Compact Box & Cokernel Floor (`cbk`) -/

section HalfRadiusCokernelAndBox

universe uM uA

private theorem compact_tube_box_bounds
    {n : ℕ} {P : Type*} [TopologicalSpace P] {S : Type*} [NormedAddCommGroup S]
    {dom : Set P} (hdom_comp : IsCompact dom)
    (αOf : P → ℝ) (hα_cont : ContinuousOn αOf dom) (hα_ge : ∀ p ∈ dom, 1 ≤ αOf p)
    (HOf : P → Matrix (Fin n) (Fin n) ℂ) (hH_cont : ContinuousOn HOf dom)
    (hSym : ∀ p ∈ dom, (HOf p).transpose = HOf p)
    (hPos : ∀ p ∈ dom, (phaseImaginaryWeight (HOf p)).PosDef)
    (ξOf : P → StrongDual ℝ (E n)) (hξ_cont : ContinuousOn ξOf dom)
    (rOf : P → Fin 2 → StrongDual ℝ (E n)) (hr_cont : ∀ a, ContinuousOn (fun p => rOf p a) dom)
    (lOf : P → Fin 2 → S) (hl_cont : ∀ a, ContinuousOn (fun p => lOf p a) dom) :
    ∃ c_pd M_ξ M_br M_ll : ℝ,
      0 < c_pd ∧ 0 < M_ξ ∧ 0 < M_br ∧ 0 < M_ll ∧
      ∀ p ∈ dom,
        (∀ v : EuclideanSpace ℂ (Fin n),
          c_pd * ‖v‖ ^ 2 ≤ (star (fun i => v i) ⬝ᵥ phaseImaginaryWeight (αOf p • HOf p) *ᵥ (fun i => v i)).re) ∧
        ‖αOf p • ξOf p‖ ≤ M_ξ ∧
        (∀ a : Fin 2, ‖rOf p a‖ ≤ M_br) ∧
        (∀ a : Fin 2, ‖lOf p a‖ ≤ M_ll) := by
  have hCpd_ex : ∃ c_pd : ℝ, 0 < c_pd ∧ ∀ p ∈ dom, ∀ v : EuclideanSpace ℂ (Fin n),
      c_pd * ‖v‖ ^ 2 ≤
        (star (fun i => v i) ⬝ᵥ phaseImaginaryWeight (αOf p • HOf p) *ᵥ (fun i => v i)).re := by
    by_cases hne : (dom ×ˢ Metric.sphere (0 : E n) 1).Nonempty
    · let qIm : P × E n → ℝ := fun q =>
        (fun i => q.2 i) ⬝ᵥ realDampingMatrix (αOf q.1 • HOf q.1) *ᵥ (fun i => q.2 i)
      have hqImCont : ContinuousOn qIm (dom ×ˢ Metric.sphere (0 : E n) 1) := by
        simp only [qIm, dotProduct, Matrix.mulVec, realDampingMatrix, Matrix.smul_apply,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        refine continuousOn_finsetSum _ fun i _ =>
          ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn.mul
            (continuousOn_finsetSum _ fun l _ =>
              ((hα_cont.comp continuous_fst.continuousOn (fun _ h => h.1)).mul
                (Complex.continuous_im.comp_continuousOn (((continuous_apply l).comp
                  (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => M i)).comp_continuousOn
                  (hH_cont.comp continuous_fst.continuousOn (fun _ h => h.1))))).mul
                ((PiLp.continuous_apply 2 _ l).comp continuous_snd).continuousOn)
      obtain ⟨q₀, hq₀, hMin⟩ := (hdom_comp.prod (isCompact_sphere (0 : E n) 1)).exists_isMinOn hne hqImCont
      have hq₀Pos : 0 < qIm q₀ := by
        have hImP := phaseImaginaryWeight_smul_posDef (hPos q₀.1 hq₀.1) (zero_lt_one.trans_le (hα_ge q₀.1 hq₀.1))
        let uC : Fin n → ℂ := fun i => (q₀.2 i : ℂ)
        have huNe : uC ≠ 0 := by
          intro h0
          have hNorm1 : ‖q₀.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq₀.2
          have hZero : q₀.2 = 0 := by
            ext i; exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
          rw [hZero, norm_zero] at hNorm1; norm_num at hNorm1
        have hP0 := (Complex.pos_iff.mp (hImP.dotProduct_mulVec_pos huNe)).1
        have hEq : (star uC ⬝ᵥ phaseImaginaryWeight (αOf q₀.1 • HOf q₀.1) *ᵥ uC).re = qIm q₀ := by
          have hC : star uC ⬝ᵥ phaseImaginaryWeight (αOf q₀.1 • HOf q₀.1) *ᵥ uC = (qIm q₀ : ℂ) := by
            simp only [uC, qIm, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
              phaseImaginaryWeight, realDampingMatrix, Complex.conj_ofReal, Complex.ofReal_sum,
              Complex.ofReal_mul]
          rw [hC, Complex.ofReal_re]
        rwa [hEq] at hP0
      refine ⟨qIm q₀, hq₀Pos, fun p hp v => ?_⟩
      have hSymA : (αOf p • HOf p).transpose = αOf p • HOf p := by
        ext i l
        have hS := congrFun (congrFun (hSym p hp) i) l
        simpa only [Matrix.transpose_apply, Matrix.smul_apply] using congrArg (αOf p • ·) hS
      have hRealGe (u : E n) : qIm q₀ * ‖u‖ ^ 2 ≤
          (fun i => u i) ⬝ᵥ realDampingMatrix (αOf p • HOf p) *ᵥ (fun i => u i) := by
        by_cases hu : u = 0
        · rw [hu]; simp [dotProduct, Matrix.mulVec]
        · have huPos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          let u1 : E n := ‖u‖⁻¹ • u
          have hu1 : u1 ∈ Metric.sphere (0 : E n) 1 := by
            simp [u1, norm_smul, inv_mul_cancel₀ huPos.ne']
          have hM : qIm q₀ ≤ qIm (p, u1) := hMin ⟨hp, hu1⟩
          have hScale : (fun i => u i) ⬝ᵥ realDampingMatrix (αOf p • HOf p) *ᵥ (fun i => u i) =
              qIm (p, u1) * ‖u‖ ^ 2 := by
            simp only [qIm, u1, dotProduct, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
              field_simp [huPos.ne']
          rw [hScale]; exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)
      rw [phaseImaginaryWeight_quad_real_imag _ hSymA v]
      let a : E n := WithLp.toLp 2 (fun i => (v i).re)
      let b : E n := WithLp.toLp 2 (fun i => (v i).im)
      have hNsq : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [a, b, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hNsq, mul_add]
      exact add_le_add (hRealGe a) (hRealGe b)
    · refine ⟨1, zero_lt_one, fun p hp v => ?_⟩
      by_cases hv : v = 0
      · rw [hv]; simp [dotProduct, Matrix.mulVec]
      · exfalso
        have hNoSph : ¬ (Metric.sphere (0 : E n) 1).Nonempty := fun hS => hne (Set.Nonempty.prod ⟨p, hp⟩ hS)
        have hn0 : n = 0 := by
          by_contra hn; apply hNoSph
          exact ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp⟩
        apply hv; ext i; exact Fin.elim0 (hn0 ▸ i)
  obtain ⟨c_pd, hCpdPos, hCpdBd⟩ := hCpd_ex
  have hMaxOn (f_bd : P → ℝ) (hfC : ContinuousOn f_bd dom) :
      ∃ M : ℝ, 0 < M ∧ ∀ p ∈ dom, f_bd p ≤ M := by
    by_cases hne : dom.Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := hdom_comp.exists_isMaxOn hne hfC
      exact ⟨max 1 (f_bd p₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp => (hp₀ hp).trans (le_max_right _ _)⟩
    · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨M_ξ, hMξPos, hMξBd⟩ := hMaxOn (fun p => ‖αOf p • ξOf p‖) (hα_cont.smul hξ_cont).norm
  obtain ⟨M_br, hMbrPos, hMbrBd⟩ := hMaxOn (fun p => ∑ a : Fin 2, ‖rOf p a‖)
    (continuousOn_finsetSum _ fun a _ => (hr_cont a).norm)
  obtain ⟨M_ll, hMllPos, hMllBd⟩ := hMaxOn (fun p => ∑ a : Fin 2, ‖lOf p a‖)
    (continuousOn_finsetSum _ fun a _ => (hl_cont a).norm)
  exact ⟨c_pd, M_ξ, M_br, M_ll, hCpdPos, hMξPos, hMbrPos, hMllPos, fun p hp =>
    ⟨hCpdBd p hp, hMξBd p hp,
      fun a => (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans (hMbrBd p hp),
      fun a => (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans (hMllBd p hp)⟩⟩

private theorem compact_tube_cokernel_floor
    {n h : ℕ} {P : Type*} [TopologicalSpace P]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (hDimS : Module.finrank ℝ S = h + n)
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (met : S ≃L[ℝ] StrongDual ℝ S)
    {domI : Set P} (hdomI_comp : IsCompact domI)
    (COf : P → S →L[ℝ] E h) (hC_cont : ContinuousOn COf domI)
    (hCOnto : ∀ p ∈ domI, Function.Surjective (COf p))
    (DOf : P → E n →L[ℝ] S →L[ℝ] E h)
    (αOf : P → ℝ) (hα_ge : ∀ p ∈ domI, 1 ≤ αOf p)
    (ξOf : P → StrongDual ℝ (E n)) (hαξ_cont : ContinuousOn (fun p => αOf p • ξOf p) domI)
    (rOf : P → Fin 2 → StrongDual ℝ (E n))
    (lOf : P → Fin 2 → S) (hl_cont : ∀ a, ContinuousOn (fun p => lOf p a) domI)
    (HOf : P → Matrix (Fin n) (Fin n) ℂ)
    (hOrd : ∀ p ∈ domI, Module.finrank ℝ (mixedStressPencil j (COf p) (ξOf p)).ker = 2)
    (hPhys : ∀ p ∈ domI, NativePhysicalSampleAt j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (COf p) (DOf p) (ξOf p) (rOf p) (lOf p) (HOf p)) :
    ∃ c_intr : ℝ, 0 < c_intr ∧
      ∀ p ∈ domI, ∀ q : S, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j (COf p) (αOf p • ξOf p) (lOf p) q := by
  let eucl : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have hEuclPos : ∀ q : S, q ≠ 0 → 0 < eucl q q := fun _ hq => real_inner_self_pos.mpr hq
  let projP : P × S → S := fun q => metricKernelProjection eucl (COf q.1) q.2
  have hProjCont : ContinuousOn projP (domI ×ˢ Metric.sphere (0 : S) 1) := by
    have hPclm : ContinuousOn (fun p : P => metricKernelProjection eucl (COf p)) domI := by
      have hR : ContinuousOn (fun p => metricRowRightInverse eucl (COf p)) domI := fun p hp =>
        (((metricRowRightInverse_smooth eucl hEuclPos (COf p) (hCOnto p hp)).continuousAt).comp_continuousWithinAt
          (hC_cont p hp))
      exact continuousOn_const.sub (hR.clm_comp hC_cont)
    exact (hPclm.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply continuous_snd.continuousOn
  let qCok : P × S → ℝ := fun q => intrCokernelQuad j (COf q.1) (αOf q.1 • ξOf q.1) (lOf q.1) q.2
  have hqCokCont : ContinuousOn qCok (domI ×ˢ Metric.sphere (0 : S) 1) := by
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    refine (((continuous_snd.continuousOn.sub hProjCont).norm.pow 2).add
      (continuousOn_finsetSum _ fun i _ => ?_)).add
      (continuousOn_finsetSum _ fun r' _ => ?_)
    · have hMix : ContinuousOn (fun q : P × S =>
          mixedStressCovector j (αOf q.1 • ξOf q.1) (InnerProductSpace.toDual ℝ (E n) (e₀ i)))
          (domI ×ˢ Metric.sphere (0 : S) 1) :=
        (hαξ_cont.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_comp continuousOn_const
      exact (hMix.clm_apply hProjCont).pow 2
    · have hL : ContinuousOn (fun q : P × S => lOf q.1 r') (domI ×ˢ Metric.sphere (0 : S) 1) :=
        (hl_cont r').comp continuous_fst.continuousOn (fun _ h => h.1)
      exact (hL.inner hProjCont).pow 2
  by_cases hne : (domI ×ˢ Metric.sphere (0 : S) 1).Nonempty
  · obtain ⟨q₀, hq₀, hMin⟩ := (hdomI_comp.prod (isCompact_sphere (0 : S) 1)).exists_isMinOn hne hqCokCont
    have hq₀Pos : 0 < qCok q₀ := by
      have hOnto0 : Function.Surjective (COf q₀.1) := hCOnto q₀.1 hq₀.1
      have hKerDim0 : Module.finrank ℝ (COf q₀.1).ker = n := by
        have hRN := LinearMap.finrank_range_add_finrank_ker (COf q₀.1).toLinearMap
        rw [LinearMap.range_eq_top.mpr hOnto0, finrank_top, hDimS, finrank_euclideanSpace_fin] at hRN
        change Module.finrank ℝ (COf q₀.1).ker = n; omega
      have hα0 : 0 < αOf q₀.1 := zero_lt_one.trans_le (hα_ge q₀.1 hq₀.1)
      have hNe0 : q₀.2 ≠ 0 := by
        intro h0
        have h1 : ‖q₀.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq₀.2
        rw [h0, norm_zero] at h1; norm_num at h1
      exact intrCokernelQuad_pos_of_sample j met (COf q₀.1) (DOf q₀.1) hOnto0 hKerDim0
        _ _ _ _ ((finrank_mixedStressPencil_ker_smul j (COf q₀.1) hα0.ne' _).trans (hOrd q₀.1 hq₀.1))
        (nativePhysicalSampleAt_smul j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis _ _ _ _ _ _ hα0 (hPhys q₀.1 hq₀.1)) hNe0
    refine ⟨qCok q₀, hq₀Pos, fun p hp q => ?_⟩
    by_cases hq : q = 0
    · simp only [hq, intrCokernelQuad, map_zero, sub_self, norm_zero, zero_pow two_ne_zero,
        inner_zero_right, Finset.sum_const_zero, add_zero, mul_zero, le_rfl]
    · have hqPos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      let q1 : S := ‖q‖⁻¹ • q
      have hq1 : q1 ∈ Metric.sphere (0 : S) 1 := by
        simp [q1, norm_smul, inv_mul_cancel₀ hqPos.ne']
      have hM : qCok q₀ ≤ qCok (p, q1) := hMin ⟨hp, hq1⟩
      have hScale : intrCokernelQuad j (COf p) (αOf p • ξOf p) (lOf p) q = ‖q‖ ^ 2 * qCok (p, q1) := by
        have hScaleMap (fL : S →L[ℝ] ℝ) : (fL q) ^ 2 = ‖q‖ ^ 2 * (fL q1) ^ 2 := by
          simp only [q1, map_smul, smul_eq_mul, mul_pow, inv_pow]; field_simp [hqPos.ne']
        have hScaleP : ‖q - metricKernelProjection eucl (COf p) q‖ ^ 2 =
            ‖q‖ ^ 2 * ‖q1 - metricKernelProjection eucl (COf p) q1‖ ^ 2 := by
          have hSub : q1 - metricKernelProjection eucl (COf p) q1 = ‖q‖⁻¹ • (q - metricKernelProjection eucl (COf p) q) := by
            simp [q1, map_smul, smul_sub]
          rw [hSub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqPos.le), mul_pow, inv_pow]
          field_simp [hqPos.ne']
        unfold qCok intrCokernelQuad
        dsimp only
        rw [hScaleP]
        have hS1 : ∑ i : Fin n, (mixedStressCovector j (αOf p • ξOf p) (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i))
              (metricKernelProjection eucl (COf p) q)) ^ 2 =
            ‖q‖ ^ 2 * ∑ i : Fin n, (mixedStressCovector j (αOf p • ξOf p) (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i))
              (metricKernelProjection eucl (COf p) q1)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          exact hScaleMap ((mixedStressCovector j (αOf p • ξOf p) (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i))).comp
            (metricKernelProjection eucl (COf p)))
        have hS2 : ∑ r' : Fin 2, (inner ℝ (lOf p r') (metricKernelProjection eucl (COf p) q)) ^ 2 =
            ‖q‖ ^ 2 * ∑ r' : Fin 2, (inner ℝ (lOf p r') (metricKernelProjection eucl (COf p) q1)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
          exact hScaleMap ((InnerProductSpace.toDual ℝ S (lOf p r')).comp (metricKernelProjection eucl (COf p)))
        rw [hS1, hS2]; ring
      rw [hScale, mul_comm]; exact mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  · refine ⟨1, zero_lt_one, fun p hp q => ?_⟩
    by_cases hq : q = 0
    · simp only [hq, intrCokernelQuad, map_zero, sub_self, norm_zero, zero_pow two_ne_zero,
        inner_zero_right, Finset.sum_const_zero, add_zero, mul_zero, le_rfl]
    · exfalso
      exact hne ⟨(p, ‖q‖⁻¹ • q), ⟨hp, by
        simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hq).ne']⟩⟩

theorem cell_halfRadius_cokernel_and_box_bounds
    {n m h N : ℕ} {M A : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (hDimS : Module.finrank ℝ S = h + n)
    {f : M → E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {room : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S}
    {packet : A → S →L[ℝ] (E (m + 1) × E N)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (E (m + 1) × E N)}
    {σ : A → S} {sg : A → ℝ} {r : ℝ}
    {law : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : B → ∀ d, Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      packet angular σ sg law body r)
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (compact : ∀ x d, IsCompact (body x d))
    (k : T.centers) :
    let Out := E h
    let Stem := A × (Out →L[ℝ] Out)
    let Raw := Stem × ((S →L[ℝ] Out) × (E n →L[ℝ] S →L[ℝ] Out))
    let anchors := room.core ×ˢ orthogonalOutputActions Out
    let nominal : Stem → Raw := fun z ↦
      (z, (outputOrbitShape (room.shape packet) z, outputOrbitJet (room.jet angular) z))
    let cell := T.cell k
    let src := T.source k.val
    let L_k := body ⟨k.val.val.1, room.subset k.val.property.1⟩ cell.d
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ c_pd M_ξ M_br M_ll : ℝ,
      0 < c_pd ∧ 0 < M_ξ ∧ 0 < M_br ∧ 0 < M_ll ∧
      (∀ z : anchors, z ∈ T.window k →
        ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w, cell.sectionPoint w + scale • t)
            let ξ := α • src.chart (1, cell.angle pt)
            let H := α • cell.hessian pt
            (∀ v : EuclideanSpace ℂ (Fin n),
              c_pd * ‖v‖ ^ 2 ≤ (star (fun i => v i) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun i => v i)).re) ∧
            ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖cell.right pt a‖ ≤ M_br) ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ M_ll) ∧
            Module.finrank ℝ (mixedStressPencil j w.2.1 ξ).ker = 2 ∧
            NativePhysicalSampleAt j met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ c_intr : ℝ, 0 < c_intr ∧
          ∀ z : anchors, z ∈ T.window k →
            ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
              (∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
              ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                let pt := (w, cell.sectionPoint w + scale • t)
                let ξ := α • src.chart (1, cell.angle pt)
                ∀ q : S, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j w.2.1 ξ (cell.left pt) q := by
  classical
  intro Out Stem Raw anchors nominal cell src L_k eb
  let _ : NormedAddCommGroup (Out →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (S →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : ProperSpace (Out →L[ℝ] Out) := FiniteDimensional.proper ℝ (Out →L[ℝ] Out)
  let _ : ProperSpace Stem := prod_properSpace
  let _ : ProperSpace (S →L[ℝ] Out) := FiniteDimensional.proper ℝ (S →L[ℝ] Out)
  let _ : ProperSpace (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    FiniteDimensional.proper ℝ (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
  let _ : ProperSpace ((S →L[ℝ] Out) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)) := prod_properSpace
  let _ : ProperSpace Raw := prod_properSpace
  have hdist_raw (a b : Raw) : dist a b = ‖a - b‖ := by
    rcases a with ⟨⟨a1, a2⟩, a3, a4⟩
    rcases b with ⟨⟨b1, b2⟩, b3, b4⟩
    change dist ((a1, a2), (a3, a4)) ((b1, b2), (b3, b4)) = ‖((a1, a2), (a3, a4)) - ((b1, b2), (b3, b4))‖
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, dist_eq_norm]
  have hr : 0 < r := T.positive
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ S _ Out).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ S Out Out).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N := Out))).image_of_continuousOn cn
  let family : Set Raw := (fun z : anchors ↦ nominal z.val) '' T.window k
  have hincl : family ⊆ nominal '' anchors := by
    rintro _ ⟨z, _, rfl⟩; exact ⟨z.val, z.property, rfl⟩
  let x_k : B := ⟨k.val.val.1, room.subset k.val.property.1⟩
  obtain ⟨_, _, hscale_r, _, _, hsm_guard, _⟩ := T.paid k
  have hwf : ∀ v ∈ family, ∀ w : Raw, dist w v ≤ r →
      cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro _ ⟨z, hz, rfl⟩ w hw
    have ds : dist w.1 z.val ≤ r := (le_max_left _ _).trans hw
    have dc : ‖w.2.1 - outputOrbitShape (room.shape packet) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    have dj : ‖w.2.2 - outputOrbitJet (room.jet angular) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (σ z.val.1)
      (by simpa only [sub_self, norm_zero] using hr.le) (sg z.val.1)
      (by simpa only [sub_self, abs_zero] using hr.le)).1
  let sumTube : Set Raw :=
    (fun p : Raw × Raw ↦ p.1 + p.2) '' ((closure family) ×ˢ Metric.closedBall (0 : Raw) (r / 2))
  have hcl_comp : IsCompact (closure family) :=
    kb.of_isClosed_subset isClosed_closure (closure_minimal hincl kb.isClosed)
  have hsum_comp : IsCompact sumTube :=
    (hcl_comp.prod (isCompact_closedBall (0 : Raw) (r / 2))).image (continuous_fst.add continuous_snd)
  have hsum_works : ∀ w ∈ sumTube, cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro w ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    have hu_le : ‖u‖ ≤ r / 2 := by
      have h1 : dist u 0 ≤ r / 2 := Metric.mem_closedBall.mp hu
      rwa [hdist_raw, sub_zero] at h1
    have hdx : dist (x + u) x ≤ r / 2 := by rw [hdist_raw, add_sub_cancel_left]; exact hu_le
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    exact hwf v hv (x + u) ((dist_triangle _ x _).trans (by linarith))
  have hsum_mem (z : anchors) (hz : z ∈ T.window k) (w : Raw) (hw : dist w (nominal z.val) ≤ r / 2) :
      w ∈ sumTube := by
    refine ⟨(nominal z.val, w - nominal z.val), ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, hdist_raw, sub_zero, ← hdist_raw]; exact hw
    · change nominal z.val + (w - nominal z.val) = w; abel
  have hL_comp : IsCompact L_k := compact x_k cell.d
  let dom := sumTube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
  have hdom_comp : IsCompact dom := hsum_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
  let ptOf : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Raw × NativeMarkSource 96 cell.d :=
    fun p ↦ (p.1, cell.sectionPoint p.1 + p.2.1.1 • p.2.1.2)
  have hpt_cont : ContinuousOn ptOf dom := by
    have hsec : ContinuousOn cell.sectionPoint sumTube :=
      fun w hw ↦ (hsum_works w hw).2.1.continuousAt.continuousWithinAt
    exact continuous_fst.continuousOn.prodMk
      ((hsec.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)).add
        (((continuous_fst.comp (continuous_fst.comp continuous_snd)).smul
          (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousOn))
  have hpt_guard : MapsTo ptOf dom cell.guard := fun p hp ↦ by
    rcases eq_or_lt_of_le hp.2.1.1.1 with h0 | hpos
    · have h0' : p.2.1.1 = 0 := h0.symm
      simpa only [ptOf, h0', zero_smul, add_zero] using (hsum_works p.1 hp.1).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hsum_works p.1 hp.1
      exact (hfiber p.2.1.1 hpos (hp.2.1.1.2.trans ((half_le_self hr.le).trans hscale_r))).1 hp.2.1.2
  have hpt_phys (p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) (hp : p ∈ dom) :
      NativePhysicalSampleAt j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p)) (cell.hessian (ptOf p)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := hsum_works p.1 hp.1
    exact (hphys (ptOf p) (hpt_guard hp)).1
  have hpt_ord (p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) (hp : p ∈ dom) :
      Module.finrank ℝ (mixedStressPencil j p.1.2.1 (src.chart (1, cell.angle (ptOf p)))).ker = 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hinc, _⟩ := hsum_works p.1 hp.1
    obtain ⟨hdomA, _, hread⟩ := hinc (ptOf p) (hpt_guard hp)
    exact ((hread (cell.angle (ptOf p)) hdomA).mpr rfl).1
  have hα_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ p.2.2) dom :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hξ_raw_cont : ContinuousOn (fun p ↦ src.chart (1, cell.angle (ptOf p))) dom :=
    src.chart.continuous.comp_continuousOn
      (continuousOn_const.prodMk (hsm_guard.2.2.2.continuousOn.comp hpt_cont hpt_guard))
  have hξ_cont : ContinuousOn (fun p ↦ p.2.2 • src.chart (1, cell.angle (ptOf p))) dom :=
    hα_cont.smul hξ_raw_cont
  have hright_cont (a : Fin 2) : ContinuousOn (fun p ↦ cell.right (ptOf p) a) dom :=
    (hsm_guard.1 a).continuousOn.comp hpt_cont hpt_guard
  have hleft_cont (a : Fin 2) : ContinuousOn (fun p ↦ cell.left (ptOf p) a) dom :=
    (hsm_guard.2.1 a).continuousOn.comp hpt_cont hpt_guard
  have hhess_cont : ContinuousOn (fun p ↦ cell.hessian (ptOf p)) dom :=
    hsm_guard.2.2.1.continuousOn.comp hpt_cont hpt_guard
  -- Stage-A via decoupled `compact_tube_box_bounds`
  obtain ⟨c_pd, M_ξ, M_br, M_ll, hCpdPos, hMξPos, hMbrPos, hMllPos, hBoxAll⟩ :=
    compact_tube_box_bounds hdom_comp (fun p => p.2.2) hα_cont (fun _ hp => hp.2.2.1)
      (fun p => cell.hessian (ptOf p)) hhess_cont (fun p hp => (hpt_phys p hp).2.2.1)
      (fun p hp => (hpt_phys p hp).2.2.2.2.1) (fun p => src.chart (1, cell.angle (ptOf p))) hξ_raw_cont
      (fun p => cell.right (ptOf p)) hright_cont (fun p => cell.left (ptOf p)) hleft_cont
  refine ⟨c_pd, M_ξ, M_br, M_ll, hCpdPos, hMξPos, hMbrPos, hMllPos, ?_, ?_⟩
  · intro z hz w hw scale hscale t ht α hα pt ξ H
    let p_arg : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) := (w, (scale, t), α)
    have hp : p_arg ∈ dom := ⟨hsum_mem z hz w hw, ⟨hscale, ht⟩, hα⟩
    have hαPos : 0 < α := zero_lt_one.trans_le hα.1
    have hB := hBoxAll p_arg hp
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2,
      (finrank_mixedStressPencil_ker_smul j w.2.1 hαPos.ne' _).trans (hpt_ord p_arg hp),
      nativePhysicalSampleAt_smul j met eb w.2.1 w.2.2 _ _ _ _ hαPos (hpt_phys p_arg hp)⟩
  · -- Stage-B/C (`I_row`) via decoupled `compact_tube_cokernel_floor`
    intro I_row _hI0
    let invSet : Set Raw :=
      {w : Raw | ∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row}
    let tube : Set Raw := sumTube ∩ invSet
    have hinv_closed : IsClosed invSet :=
      (isClosed_hasBoundedRightInverse (S := S) (Out := Out) I_row).preimage (continuous_fst.comp continuous_snd)
    have htube_comp : IsCompact tube := hsum_comp.inter_right hinv_closed
    have htube_onto : ∀ w ∈ tube, Function.Surjective w.2.1 := by
      rintro w ⟨_, R_inv, hcomp, _⟩ y
      refine ⟨R_inv y, ?_⟩
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L : Out →L[ℝ] Out ↦ L y) hcomp
    let domI := tube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
    have hdomI_comp : IsCompact domI := htube_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
    have hdomI_sub : domI ⊆ dom := fun _ hp => ⟨hp.1.1, hp.2⟩
    obtain ⟨c_intr, hCintrPos, hCintrBd⟩ :=
      compact_tube_cokernel_floor hDimS j met hdomI_comp
        (fun p => p.1.2.1) (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn
        (fun p hp => htube_onto p.1 hp.1)
        (fun p => p.1.2.2) (fun p => p.2.2) (fun _ hp => hp.2.2.1)
        (fun p => src.chart (1, cell.angle (ptOf p))) (hξ_cont.mono hdomI_sub)
        (fun p => cell.right (ptOf p)) (fun p => cell.left (ptOf p))
        (fun a => (hleft_cont a).mono hdomI_sub) (fun p => cell.hessian (ptOf p))
        (fun p hp => hpt_ord p (hdomI_sub hp)) (fun p hp => hpt_phys p (hdomI_sub hp))
    refine ⟨c_intr, hCintrPos, ?_⟩
    intro z hz w hw hinv scale hscale t ht α hα pt ξ q
    exact hCintrBd (w, (scale, t), α) ⟨⟨hsum_mem z hz w hw, hinv⟩, ⟨hscale, ht⟩, hα⟩ q

/-- Generic finite-index aggregation helper for `cell_halfRadius_cokernel_and_box_bounds`. -/
theorem finite_halfRadius_cokernel_and_box_bounds {Idx : Type*} [Fintype Idx]
    (P : Idx → ℝ → ℝ → ℝ → ℝ → Prop) (Q : Idx → ℝ → ℝ → Prop)
    (hPmono : ∀ idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂, c₂ ≤ c₁ → m₁ ≤ m₂ → b₁ ≤ b₂ → l₁ ≤ l₂ →
      P idx c₁ m₁ b₁ l₁ → P idx c₂ m₂ b₂ l₂)
    (hQmono : ∀ idx I c₁ c₂, c₂ ≤ c₁ → Q idx I c₁ → Q idx I c₂)
    (hEach : ∀ idx : Idx, ∃ c m b l : ℝ, 0 < c ∧ 0 < m ∧ 0 < b ∧ 0 < l ∧ P idx c m b l ∧
      ∀ I : ℝ, 0 ≤ I → ∃ ci : ℝ, 0 < ci ∧ Q idx I ci) :
    ∃ c m b l : ℝ, 0 < c ∧ 0 < m ∧ 0 < b ∧ 0 < l ∧ (∀ idx, P idx c m b l) ∧
      ∀ I : ℝ, 0 ≤ I → ∃ ci : ℝ, 0 < ci ∧ ∀ idx, Q idx I ci := by
  classical
  by_cases hne : Nonempty Idx
  · have huniv : (Finset.univ : Finset Idx).Nonempty := Finset.univ_nonempty
    choose c m b l hc hm hb hl hP hQ using hEach
    let c₀ := Finset.univ.inf' huniv c
    let m₀ := Finset.univ.sup' huniv m
    let b₀ := Finset.univ.sup' huniv b
    let l₀ := Finset.univ.sup' huniv l
    refine ⟨c₀, m₀, b₀, l₀,
      (Finset.lt_inf'_iff huniv).mpr (fun i _ => hc i),
      (hm hne.some).trans_le (Finset.le_sup' m (Finset.mem_univ hne.some)),
      (hb hne.some).trans_le (Finset.le_sup' b (Finset.mem_univ hne.some)),
      (hl hne.some).trans_le (Finset.le_sup' l (Finset.mem_univ hne.some)),
      fun idx => hPmono idx _ _ _ _ _ _ _ _ (Finset.inf'_le c (Finset.mem_univ idx))
        (Finset.le_sup' m (Finset.mem_univ idx)) (Finset.le_sup' b (Finset.mem_univ idx))
        (Finset.le_sup' l (Finset.mem_univ idx)) (hP idx),
      fun I hI => ?_⟩
    choose ci hci hQi using fun idx => hQ idx I hI
    let ci₀ := Finset.univ.inf' huniv ci
    exact ⟨ci₀, (Finset.lt_inf'_iff huniv).mpr (fun i _ => hci i),
      fun idx => hQmono idx I _ _ (Finset.inf'_le ci (Finset.mem_univ idx)) (hQi idx)⟩
  · refine ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      fun idx => (hne ⟨idx⟩).elim, fun _ _ => ⟨1, zero_lt_one, fun idx => (hne ⟨idx⟩).elim⟩⟩

end HalfRadiusCokernelAndBox

#print axioms nativePhysicalPair_smul_freq
#print axioms nativePhysicalSampleAt_smul
#print axioms phaseImaginaryWeight_quad_real_imag
#print axioms intrCokernelQuad_pos_of_sample
#print axioms carrierCokernelGram_floor_of_intr_and_close
#print axioms cell_halfRadius_cokernel_and_box_bounds
#print axioms finite_halfRadius_cokernel_and_box_bounds

end CriticalEmbedding.Feedback.Neon2MainCokernelFloor
