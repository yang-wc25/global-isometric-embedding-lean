import CriticalEmbedding.Coefficients.PhysicalHermitePrimitive
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.NativeAngularSheetMeans

/-!
# Fast Pre-State Linear-Algebraic, Gram, and Compact-Tube Slot Conditioning (`Neon2SlotConditioningAlgebra`)

Depends **strictly on pre-cached `Coefficients/` modules** (`PhysicalHermitePrimitive`,
`NativeShapeStressCoordinates`, `NativeAngularSheetMeans` — ZERO `Feedback/MaterialHaarRoom`
import, so `Neon2SlotConditioningClosure` imports both `NativeSmoothedShapeElection` and
`Neon2SlotConditioningAlgebra` with ZERO duplicate `MaterialHaarRoom` collision!), proving:

1. **Section 1 — Pure Linear-Algebraic & Algebraic Gram Majorants (ZERO `CFC.sqrt` continuity!)**:
   - `isClosed_hasBoundedRightInverse`: closedness of `{C | ∃ R_inv, C.comp R_inv = id ∧ ‖R_inv‖ ≤ I_row}`.
   - `linearIndependent_left_of_nativePhysicalSampleAt`: linear independence of `q_left : Fin 2 → C.ker`
     from `(phaseRowGram T.1 T.2).PosDef`.
   - `mixedStressRangeSection_spec_of_nativePhysicalSampleAt`: exact equivalence
     `(∀ i, r (q_left i) = 0) ↔ mixedStressPencil j C ξ (mixedStressRangeSection j C ξ r) = r`.
   - `gramPriceMajorant`, `gramPriceMajorant_pos`, `gramPriceMajorant_continuousOn`, and
     `ordinaryGramPrice_le_gramPriceMajorant`: bounds
     `(1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U)^2 *
     (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹)` purely by a continuous function of
     `G := phaseRowGram pair.1 pair.2` via `sqrtWeightedColumns_gram_eq_phaseRowGram`!
2. **Section 2 — Compact Half-Radius Tube Conditioning on `ReferenceOutputRoom.SamplingTemplate`**:
   - `radialGainFactor`: `Real.sqrt (Real.sqrt (α ^ n)) / α` (definitionally identical to `radialGroundGain n α`).
   - `cell_halfRadius_conditioning_bounds`: strictly pre-state positive 7-tuple
     `(floor, cap_ang, freq, Bβ, B_left, B_gram, B_comp)` uniformly controlling every perturbed raw
     jet `w` within `r / 2` of `T.window k` with bounded right inverse `‖R_inv‖ ≤ I_row`, every
     shift `scale ∈ [0, r/2]`, `t ∈ L_k`, and every radial dilation `α ∈ [1, 1 + r/2]`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint
open CriticalEmbedding.SignedPencils.P03
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Pure Linear-Algebraic & Algebraic Gram Bounds -/

section LinearAlgebraAndGram

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

/-- For finite-dimensional normed spaces, the set of linear maps admitting a right inverse of
operator norm at most `I_row` is closed. -/
theorem isClosed_hasBoundedRightInverse
    {S Out : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [FiniteDimensional ℝ Out]
    (I_row : ℝ) :
    IsClosed {C : S →L[ℝ] Out | ∃ R_inv : Out →L[ℝ] S,
      C.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row} := by
  apply IsSeqClosed.isClosed
  intro u C hu hlim
  choose R hcomp hnorm using hu
  let K_inv : Set (Out →L[ℝ] S) := Metric.closedBall (0 : Out →L[ℝ] S) I_row
  have hK_comp : IsCompact K_inv := isCompact_closedBall 0 I_row
  have hR_mem : ∀ k, R k ∈ K_inv := fun k ↦ by
    simpa only [K_inv, Metric.mem_closedBall, dist_zero_right] using hnorm k
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := hK_comp.tendsto_subseq hR_mem
  have hu_sub : Tendsto (u ∘ φ) atTop (𝓝 C) := hlim.comp hφ_mono.tendsto_atTop
  have hcomp_cont : Continuous (fun p : (S →L[ℝ] Out) × (Out →L[ℝ] S) ↦ p.1.comp p.2) :=
    (ContinuousLinearMap.compL ℝ Out S Out).isBoundedBilinearMap.continuous
  have hprod_lim : Tendsto (fun k ↦ (u (φ k)).comp (R (φ k))) atTop (𝓝 (C.comp R₀)) :=
    (hcomp_cont.tendsto (C, R₀)).comp (hu_sub.prodMk_nhds hR_lim)
  have hconst_lim : Tendsto (fun k ↦ (u (φ k)).comp (R (φ k))) atTop
      (𝓝 (ContinuousLinearMap.id ℝ Out)) := by
    have heq : (fun k ↦ (u (φ k)).comp (R (φ k))) = fun _ ↦ ContinuousLinearMap.id ℝ Out :=
      funext fun k ↦ hcomp (φ k)
    rw [heq]
    exact tendsto_const_nhds
  refine ⟨R₀, tendsto_nhds_unique hprod_lim hconst_lim, ?_⟩
  simpa only [K_inv, Metric.mem_closedBall, dist_zero_right] using hR₀_mem

/-- Entry formula for the first matrix of `nativePhysicalPair`. -/
private theorem nativePhysicalPair_fst_apply
    {n : ℕ} {S Out : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Out] [InnerProductSpace ℝ Out] [FiniteDimensional ℝ Out]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (met : S ≃L[ℝ] StrongDual ℝ S)
    (eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (C : S →L[ℝ] Out) (dRow : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (Q : Fin 2 → S) (a : Fin n) (k : Fin 2) :
    (nativePhysicalPair j met eb C dRow ξ β Q).1 a k =
      ⟨(eb.coord a) (contractionKernelCovectorOperator j.toLinearMap (β 0) (Q k)),
       (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap (β 1) (Q k))⟩ := by
  simp only [nativePhysicalPair, openedRightTable, physicalRightColumns, columnsOfRealImag,
    Fintype.linearCombination_apply_single, one_smul, fullShapeJetTable, fullShapeJetTableFor]

/-- Positivity of `phaseRowGram T.1 T.2` together with `H * T.1 = T.2` implies that the two left
stress kernel vectors `Q 0, Q 1` are linearly independent in `C.ker`. -/
theorem linearIndependent_left_of_nativePhysicalSampleAt
    {n : ℕ} {S Out : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Out] [InnerProductSpace ℝ Out] [FiniteDimensional ℝ Out]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (met : S ≃L[ℝ] StrongDual ℝ S)
    (eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (C : S →L[ℝ] Out) (dRow : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (Q : Fin 2 → S) (H : Matrix (Fin n) (Fin n) ℂ)
    (phys : NativePhysicalSampleAt j met eb C dRow ξ β Q H) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ (⟨Q i, (phys.2.1 i).1⟩ : C.ker)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hQ0 : ∑ i : Fin 2, c i • Q i = 0 := by
    have h1 := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using h1
  let T := nativePhysicalPair j met eb C dRow ξ β Q
  let v : Fin 2 → ℂ := fun i ↦ (c i : ℂ)
  have hT1v : T.1 *ᵥ v = 0 := by
    ext a
    have hlin (l : Fin 2) :
        ∑ k : Fin 2, (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap (β l) (Q k)) * c k = 0 := by
      have h1 : ∑ k : Fin 2, c k * (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap (β l) (Q k)) =
          (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap (β l) (∑ k : Fin 2, c k • Q k)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [hQ0, map_zero, map_zero] at h1
      simpa only [mul_comm] using h1
    apply Complex.ext
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.zero_re, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, v, T,
        nativePhysicalPair_fst_apply]
      exact hlin 0
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.zero_im, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, v, T,
        nativePhysicalPair_fst_apply]
      exact hlin 1
  have hT2v : T.2 *ᵥ v = 0 := by
    have hHT : H * T.1 = T.2 := phys.2.2.2.1
    rw [← hHT, ← Matrix.mulVec_mulVec, hT1v, Matrix.mulVec_zero]
  have hG0 : star v ⬝ᵥ (phaseRowGram T.1 T.2 *ᵥ v) = 0 := by
    simp only [phaseRowGram, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      hT1v, hT2v, Matrix.mulVec_zero, sub_self, smul_zero, dotProduct_zero]
  have hgram : (phaseRowGram T.1 T.2).PosDef := phys.2.2.2.2.2.2.1
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hgram.dotProduct_mulVec_pos hne
    rw [hG0] at hpos
    exact lt_irrefl (0 : ℂ) hpos
  intro i
  have hvi := congrFun hv0 i
  exact Complex.ofReal_eq_zero.mp hvi

/-- At any corank-2 physical sample with `finrank ℝ C.ker = n`, `mixedStressRangeSection j C ξ`
is an exact right inverse of `mixedStressPencil j C ξ` on precisely the 2-test annihilator
`{r | ∀ i, r (q_left i) = 0}`. -/
theorem mixedStressRangeSection_spec_of_nativePhysicalSampleAt
    {n : ℕ} {S Out : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Out] [InnerProductSpace ℝ Out] [FiniteDimensional ℝ Out]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (met : S ≃L[ℝ] StrongDual ℝ S)
    (eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (C : S →L[ℝ] Out) (dRow : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (Q : Fin 2 → S) (H : Matrix (Fin n) (Fin n) ℂ)
    (hfinK : Module.finrank ℝ C.ker = n)
    (hker2 : Module.finrank ℝ (mixedStressPencil j C ξ).ker = 2)
    (phys : NativePhysicalSampleAt j met eb C dRow ξ β Q H) :
    let q_left : Fin 2 → C.ker := fun i ↦ ⟨Q i, (phys.2.1 i).1⟩
    let M₀ := mixedStressPencil j C ξ
    let T_comp := mixedStressRangeSection j C ξ
    ∀ r : StrongDual ℝ C.ker, (∀ i : Fin 2, r (q_left i) = 0) ↔ M₀ (T_comp r) = r := by
  classical
  intro q_left M₀ T_comp r
  constructor
  · intro hr0
    let ev : StrongDual ℝ C.ker →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun f i ↦ f (q_left i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : M₀.range ≤ LinearMap.ker ev := by
      rintro _ ⟨v, rfl⟩
      ext i
      exact (phys.2.1 i).2 v
    have hli : LinearIndependent ℝ q_left :=
      linearIndependent_left_of_nativePhysicalSampleAt j met eb C dRow ξ β Q H phys
    have hev_surj : Function.Surjective ev := by
      intro y
      let Vmap := Fintype.linearCombination ℝ q_left
      have hinj : Function.Injective Vmap :=
        linearIndependent_iff_injective_fintypeLinearCombination.mp hli
      obtain ⟨L_inv, hL_inv⟩ := Vmap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
      let f_lin : C.ker →ₗ[ℝ] ℝ :=
        { toFun := fun q ↦ ∑ i : Fin 2, y i * L_inv q i
          map_add' := fun q₁ q₂ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a q ↦ by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring }
      refine ⟨f_lin.toContinuousLinearMap, funext fun i ↦ ?_⟩
      change ∑ k : Fin 2, y k * L_inv (q_left i) k = y i
      have hsingle : L_inv (q_left i) = Pi.single i (1 : ℝ) := by
        have h1 := congrArg (fun A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) ↦ A (Pi.single i 1)) hL_inv
        simpa only [LinearMap.comp_apply, LinearMap.id_apply, Vmap,
          Fintype.linearCombination_apply_single, one_smul] using h1
      rw [hsingle]
      simp [Pi.single_apply]
    have hdim_dualK : Module.finrank ℝ (StrongDual ℝ C.ker) = n := by
      rw [show Module.finrank ℝ (StrongDual ℝ C.ker) = Module.finrank ℝ C.ker from
        (InnerProductSpace.toDual ℝ C.ker).toLinearEquiv.finrank_eq.symm, hfinK]
    have hdim_dualX : Module.finrank ℝ (StrongDual ℝ (CriticalEmbedding.E n)) = n := by
      rw [show Module.finrank ℝ (StrongDual ℝ (CriticalEmbedding.E n)) =
          Module.finrank ℝ (CriticalEmbedding.E n) from
        (InnerProductSpace.toDual ℝ (CriticalEmbedding.E n)).toLinearEquiv.finrank_eq.symm]
      exact finrank_euclideanSpace_fin
    have hdim_ev : Module.finrank ℝ (LinearMap.ker ev) + 2 = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_fin_fun, hdim_dualK] at h1
      omega
    have hdim_M₀ : Module.finrank ℝ M₀.range + 2 = n := by
      have h1 := M₀.toLinearMap.finrank_range_add_finrank_ker
      change Module.finrank ℝ M₀.range + Module.finrank ℝ M₀.ker =
        Module.finrank ℝ (StrongDual ℝ (CriticalEmbedding.E n)) at h1
      rw [hker2, hdim_dualX] at h1
      exact h1
    have hrange_eq : M₀.range = LinearMap.ker ev :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hr_mem : r ∈ M₀.range := by
      rw [hrange_eq]
      exact funext hr0
    exact apply_mixedStressRangeSection j C ξ r hr_mem
  · intro hEq i
    rw [← hEq]
    exact (phys.2.1 i).2 (T_comp r)

/-- Purely algebraic continuous majorant on `{G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef}` for the
entire `B_gram` factor in `SlotInverseConditioning`, eliminating `CFC.sqrt` completely via
`sqrtWeightedColumns_gram_eq_phaseRowGram`. -/
def gramPriceMajorant (n : ℕ) (G : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let colNorm : Fin 2 → ℝ := fun j ↦ Real.sqrt ((G j j).re)
  let rowBd : ℝ := 2 * (n : ℝ) * (colNorm 0 + colNorm 1)
  let invBd : ℝ := (1 + (n : ℝ) * ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * colNorm k) / 2
  let specBd : ℝ := (2 * |spectralMinus ((G 0 1).im) G.det.re|)⁻¹
  (1 + invBd) * (1 + rowBd) ^ 2 * (1 + specBd)

theorem gramPriceMajorant_pos (n : ℕ) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    0 < gramPriceMajorant n G := by
  dsimp only [gramPriceMajorant]
  have h1 : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ (1 + (n : ℝ) * ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re)) / 2 := by
    positivity
  have h3 : 0 ≤ 2 * (n : ℝ) * (Real.sqrt ((G 0 0).re) + Real.sqrt ((G 1 1).re)) := by positivity
  have h4 : 0 ≤ (2 * |spectralMinus ((G 0 1).im) G.det.re|)⁻¹ := by positivity
  positivity

/-- `gramPriceMajorant n` is continuous on the set of positive-definite 2×2 complex matrices. -/
theorem gramPriceMajorant_continuousOn (n : ℕ) :
    ContinuousOn (gramPriceMajorant n) {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := by
  let S_pos : Set (Matrix (Fin 2) (Fin 2) ℂ) := {G | G.PosDef}
  have hentry (i j : Fin 2) : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G i j) S_pos :=
    ((continuous_apply j).comp (continuous_apply i)).continuousOn
  have hdet_cont : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det) S_pos := by
    have heq : (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det) = fun G ↦ G 0 0 * G 1 1 - G 0 1 * G 1 0 :=
      funext fun G ↦ Matrix.det_fin_two G
    rw [heq]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hdet_ne (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G ∈ S_pos) : G.det ≠ 0 := by
    have hpos : 0 < G.det.re := (Complex.pos_iff.mp hG.det_pos).1
    intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hinv_entry (i k : Fin 2) : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G⁻¹ i k) S_pos := by
    have hformula : EqOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G⁻¹ i k)
        (fun G ↦ G.det⁻¹ * G.adjugate i k) S_pos := fun G _ ↦ by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    refine ContinuousOn.congr ?_ hformula
    have hadj : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.adjugate i k) S_pos := by
      fin_cases i <;> fin_cases k
      · exact (hentry 1 1).congr fun G _ ↦ by simp [Matrix.adjugate_fin_two]
      · exact (hentry 0 1).neg.congr fun G _ ↦ by simp [Matrix.adjugate_fin_two]
      · exact (hentry 1 0).neg.congr fun G _ ↦ by simp [Matrix.adjugate_fin_two]
      · exact (hentry 0 0).congr fun G _ ↦ by simp [Matrix.adjugate_fin_two]
    exact (hdet_cont.inv₀ hdet_ne).mul hadj
  have hcol (k : Fin 2) : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.sqrt ((G k k).re)) S_pos :=
    (Complex.continuous_re.comp_continuousOn (hentry k k)).sqrt
  have hrow : ContinuousOn
      (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ 2 * (n : ℝ) * (Real.sqrt ((G 0 0).re) + Real.sqrt ((G 1 1).re))) S_pos :=
    continuousOn_const.mul ((hcol 0).add (hcol 1))
  have hinvBd : ContinuousOn
      (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦
        (1 + (n : ℝ) * ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re)) / 2) S_pos := by
    have hsum : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦
        ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re)) S_pos :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦
        (hinv_entry i k).norm.mul (hcol k)
    exact (continuousOn_const.add (continuousOn_const.mul hsum)).div_const 2
  have hspec_cont : ContinuousOn
      (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ 2 * |spectralMinus ((G 0 1).im) G.det.re|) S_pos := by
    have ha : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ (G 0 1).im) S_pos :=
      Complex.continuous_im.comp_continuousOn (hentry 0 1)
    have hd : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det.re) S_pos :=
      Complex.continuous_re.comp_continuousOn hdet_cont
    have hsm : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ spectralMinus ((G 0 1).im) G.det.re) S_pos :=
      continuousOn_const.mul (ha.sub (((ha.pow 2).add hd).sqrt))
    exact continuousOn_const.mul hsm.abs
  have hspec_ne (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G ∈ S_pos) :
      2 * |spectralMinus ((G 0 1).im) G.det.re| ≠ 0 := by
    have hpos : 0 < G.det.re := (Complex.pos_iff.mp hG.det_pos).1
    have hneg : spectralMinus ((G 0 1).im) G.det.re < 0 := spectralMinus_neg hpos
    exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hneg.ne)
  exact ((continuousOn_const.add hinvBd).mul ((continuousOn_const.add hrow).pow 2)).mul
    (continuousOn_const.add (hspec_cont.inv₀ hspec_ne))

/-- Size of the two original creation and annihilation rows in Cartesian coordinates
(definitionally identical to `Neon2OrdinaryHermiteRows.ordinaryPhysicalRowPrice` and
`SmallPaths.ordinaryPhysicalRowPrice`). -/
def ordinaryPhysicalRowPrice {n : ℕ} (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (2 * m) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖

/-- Bounds the exact `SlotInverseConditioning.hgram` expression by `gramPriceMajorant n (phaseRowGram X F)`
with zero reference to `CFC.sqrt`. -/
theorem ordinaryGramPrice_le_gramPriceMajorant {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (X F : Matrix (Fin n) (Fin 2) ℂ)
    (hH : H.transpose = H) (hF : H * X = F)
    (hB : (phaseImaginaryWeight H).PosDef) :
    let U := sqrtWeightedColumns (phaseImaginaryWeight H) X
    (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
      (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤
      gramPriceMajorant n (phaseRowGram X F) := by
  intro U
  let G := phaseRowGram X F
  have hG_eq : twoColumnGram U = G :=
    sqrtWeightedColumns_gram_eq_phaseRowGram H X F hH hF hB.posSemidef
  have hdiag (j : Fin 2) : (G j j).re = ∑ i : Fin n, ‖U i j‖ ^ 2 := by
    rw [← hG_eq, twoColumnGram, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hU_entry (i : Fin n) (j : Fin 2) : ‖U i j‖ ≤ Real.sqrt ((G j j).re) := by
    have hsq : ‖U i j‖ ^ 2 ≤ (G j j).re := by
      rw [hdiag j]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U k j‖) (Finset.mem_univ i)
    exact Real.le_sqrt_of_sq_le hsq
  have hsq4 : Real.sqrt (2 * (2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrow_le : ordinaryPhysicalRowPrice 2 U ≤
      2 * (n : ℝ) * (Real.sqrt ((G 0 0).re) + Real.sqrt ((G 1 1).re)) := by
    unfold ordinaryPhysicalRowPrice
    rw [hsq4]
    have hsum : ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖ ≤
        (n : ℝ) * (Real.sqrt ((G 0 0).re) + Real.sqrt ((G 1 1).re)) := by
      calc
        ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖
          ≤ ∑ j : Fin 2, ∑ _i : Fin n, Real.sqrt ((G j j).re) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hU_entry i j
        _ = (n : ℝ) * (Real.sqrt ((G 0 0).re) + Real.sqrt ((G 1 1).re)) := by
            simp [Fin.sum_univ_two]; ring
    nlinarith
  have hinv_le : ordinaryPrimitiveGramPrice 2 U ≤
      (1 + (n : ℝ) * ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re)) / 2 := by
    unfold ordinaryPrimitiveGramPrice
    rw [hsq4, hG_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    gcongr
    calc
      ∑ i : Fin 2, ∑ l : Fin n, ‖((G⁻¹ * Uᴴ) i l)‖
        ≤ ∑ i : Fin 2, ∑ l : Fin n, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [Matrix.mul_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
          exact mul_le_mul_of_nonneg_left (hU_entry l k) (norm_nonneg _)
      _ = (n : ℝ) * ∑ i : Fin 2, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hcross : gramCross U = (G 0 1).im := by unfold gramCross; rw [hG_eq]
  have hdet : gramDet U = G.det.re := by unfold gramDet; rw [hG_eq]
  have hnn_inv : 0 ≤ ordinaryPrimitiveGramPrice 2 U := by unfold ordinaryPrimitiveGramPrice; positivity
  have hnn_row : 0 ≤ ordinaryPhysicalRowPrice 2 U := by
    unfold ordinaryPhysicalRowPrice; positivity
  have hnn_spec : 0 ≤ (2 * |spectralMinus ((G 0 1).im) G.det.re|)⁻¹ := by positivity
  dsimp only [gramPriceMajorant]
  rw [hcross, hdet]
  gcongr

end LinearAlgebraAndGram

/-! ## Section 2: Compact Half-Radius Tube Conditioning on `ReferenceOutputRoom.SamplingTemplate` -/

section PreStateTemplateConditioning

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

/-- Definitionally identical to `radialGroundGain n α` in `NativeMeasuredSmoothedShape`. -/
def radialGainFactor (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (α ^ n)) / α

theorem radialGainFactor_pos (n : ℕ) {α : ℝ} (hα : 0 < α) : 0 < radialGainFactor n α := by
  dsimp only [radialGainFactor]
  exact div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (pow_pos hα n))) hα

theorem radialGainFactor_continuousOn (n : ℕ) :
    ContinuousOn (radialGainFactor n) (Ioi (0 : ℝ)) := by
  unfold radialGainFactor
  exact (((continuous_pow n).continuousOn.sqrt).sqrt).div continuousOn_id fun _ h ↦ h.ne'

private theorem markHessianForm_smul_real {n : ℕ} (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (part : ℂ →L[ℝ] ℝ) :
    markHessianForm (α • H) (EuclideanSpace.equiv (Fin n) ℝ) part =
      α • markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part := by
  have hbil : materialPhaseBilinear (α • H) = α • materialPhaseBilinear H := by
    ext u v
    simp only [materialPhaseBilinear, Matrix.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, _root_.smul_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_comm (v l) α, smul_comm (u i) α]
  ext u v
  rw [markHessianForm_apply, _root_.smul_apply, _root_.smul_apply, markHessianForm_apply,
    hbil, _root_.smul_apply, _root_.smul_apply, map_smul]

private theorem norm_markHessianForm_sub_le {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) ℂ)
    (part : ℂ →L[ℝ] ℝ) :
    ‖markHessianForm H₁ (EuclideanSpace.equiv (Fin n) ℝ) part -
      markHessianForm H₂ (EuclideanSpace.equiv (Fin n) ℝ) part‖ ≤
      ‖part‖ * ∑ i : Fin n, ∑ l : Fin n, ‖H₁ i l - H₂ i l‖ := by
  have hsum_nn : 0 ≤ ‖part‖ * ∑ i : Fin n, ∑ l : Fin n, ‖H₁ i l - H₂ i l‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hsum_nn fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsum_nn (norm_nonneg u)) fun v ↦ ?_
  have hsub : ((markHessianForm H₁ (EuclideanSpace.equiv (Fin n) ℝ) part -
      markHessianForm H₂ (EuclideanSpace.equiv (Fin n) ℝ) part) u) v =
      ∑ i : Fin n, ∑ l : Fin n,
        (EuclideanSpace.equiv (Fin n) ℝ u i) *
        ((EuclideanSpace.equiv (Fin n) ℝ v l) * part (H₁ i l - H₂ i l)) := by
    simp only [_root_.sub_apply, markHessianForm_apply, materialPhaseBilinear,
      _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← mul_sub, ← map_sub]
  rw [hsub]
  have hcoord (w : CriticalEmbedding.E n) (k : Fin n) : |EuclideanSpace.equiv (Fin n) ℝ w k| ≤ ‖w‖ := by
    change |w.ofLp k| ≤ ‖w‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w k
  calc
    ‖∑ i : Fin n, ∑ l : Fin n,
        (EuclideanSpace.equiv (Fin n) ℝ u i) *
        ((EuclideanSpace.equiv (Fin n) ℝ v l) * part (H₁ i l - H₂ i l))‖
      ≤ ∑ i : Fin n, ∑ l : Fin n,
          ‖(EuclideanSpace.equiv (Fin n) ℝ u i) *
          ((EuclideanSpace.equiv (Fin n) ℝ v l) * part (H₁ i l - H₂ i l))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : Fin n, ∑ l : Fin n, ‖u‖ * (‖v‖ * (‖part‖ * ‖H₁ i l - H₂ i l‖)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hp : ‖part (H₁ i l - H₂ i l)‖ ≤ ‖part‖ * ‖H₁ i l - H₂ i l‖ := part.le_opNorm _
        have h1 : |EuclideanSpace.equiv (Fin n) ℝ v l| * ‖part (H₁ i l - H₂ i l)‖ ≤
            ‖v‖ * (‖part‖ * ‖H₁ i l - H₂ i l‖) :=
          mul_le_mul (hcoord v l) hp (norm_nonneg _) (norm_nonneg v)
        exact mul_le_mul (hcoord u i) h1 (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg u)
    _ = ‖part‖ * (∑ i : Fin n, ∑ l : Fin n, ‖H₁ i l - H₂ i l‖) * ‖u‖ * ‖v‖ := by
        simp only [← Finset.mul_sum]; ring

private theorem continuous_norm_markHessianForm {n : ℕ} (part : ℂ →L[ℝ] ℝ) :
    Continuous (fun H : Matrix (Fin n) (Fin n) ℂ ↦
      ‖markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part‖) := by
  rw [continuous_iff_continuousAt]
  intro H₀
  have hbound : Continuous (fun H : Matrix (Fin n) (Fin n) ℂ ↦
      ‖part‖ * ∑ i : Fin n, ∑ l : Fin n, ‖H i l - H₀ i l‖) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun l _ ↦
      (((continuous_apply l).comp (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i)).sub
        continuous_const).norm)
  have hzero : Tendsto (fun H : Matrix (Fin n) (Fin n) ℂ ↦
      ‖part‖ * ∑ i : Fin n, ∑ l : Fin n, ‖H i l - H₀ i l‖) (𝓝 H₀) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Finset.sum_const_zero, mul_zero] using hbound.tendsto H₀
  change Tendsto (fun H ↦ ‖markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part‖) (𝓝 H₀)
    (𝓝 ‖markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) part‖)
  rw [Metric.tendsto_nhds] at hzero ⊢
  intro ε hε
  filter_upwards [hzero ε hε] with H hH
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hH
  rw [Real.dist_eq]
  have htri : |‖markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part‖ -
      ‖markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) part‖| ≤
      ‖markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part -
        markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) part‖ := by
    set A := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part
    set B := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) part
    have h1 : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
      simpa only [sub_add_cancel] using ContinuousLinearMap.opNorm_add_le (A - B) B
    have h2 : ‖B‖ ≤ ‖A - B‖ + ‖A‖ := by
      have hB : B = -(A - B) + A := by abel
      conv_lhs => rw [hB]
      exact (ContinuousLinearMap.opNorm_add_le (-(A - B)) A).trans_eq
        (by rw [ContinuousLinearMap.opNorm_neg])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact htri.trans_lt ((norm_markHessianForm_sub_le H H₀ part).trans_lt hH)

/-- Compact half-radius conditioning bounds for ONE template cell `k : T.centers` of a
`ReferenceOutputRoom.SamplingTemplate` at full radius `r > 0`:
- **Stage-A (`I_row`-independent)** positive `(floor, cap_ang, freq, Bβ, B_left)` holding on the
  ENTIRE half-radius tube (`dist w (nominal z) ≤ r / 2`, no right-inverse bound needed!), so
  `dbl`, `hgrade`, `P_req`, and `L₂` are 100% Stage-A with zero circularity!
- **Stage-B/C (`∀ I_row ≥ 0`)** positive `(B_gram, B_comp)` holding on every `I_row`-bounded
  right-inverse sub-tube (`w.2.1.comp R_inv = id ∧ ‖R_inv‖ ≤ I_row`). -/
theorem cell_halfRadius_conditioning_bounds
    {n m h N : ℕ} {M A : Type*}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {room : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {angular : A → CriticalEmbedding.E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {r : ℝ}
    {law : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : B → ∀ d, Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room j met eb packet angular σ sg law body r)
    (hmet_pos : ∀ w : S, w ≠ 0 → 0 < met w w)
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (compact : ∀ x d, IsCompact (body x d))
    (k : T.centers) :
    let Out := CriticalEmbedding.E h
    let Stem := A × (Out →L[ℝ] Out)
    let Raw := Stem × ((S →L[ℝ] Out) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out))
    let anchors := room.core ×ˢ orthogonalOutputActions Out
    let nominal : Stem → Raw := fun z ↦
      (z, (outputOrbitShape (room.shape packet) z, outputOrbitJet (room.jet angular) z))
    let cell := T.cell k
    let src := T.source k.val
    let L_k := body ⟨k.val.val.1, room.subset k.val.property.1⟩ cell.d
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      (∀ z : anchors, z ∈ T.window k →
        ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w, cell.sectionPoint w + scale • t)
            let ξ := src.chart (1, cell.angle pt)
            let gain := radialGainFactor n α / α
            (∀ u : CriticalEmbedding.E n,
              floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
            ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
            ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
            ‖α • ξ‖ ≤ freq ∧
            ‖(fun i : Fin 2 ↦ gain • cell.right pt i)‖ ≤ Bβ ∧
            (∀ i : Fin 2, ‖gain⁻¹ • cell.left pt i‖ ≤ B_left)) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
          ∀ z : anchors, z ∈ T.window k →
            ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
              (∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
              ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                let pt := (w, cell.sectionPoint w + scale • t)
                let ξ := src.chart (1, cell.angle pt)
                let pair := nativePhysicalPair j met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
                gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
                ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (CriticalEmbedding.E n))
                  (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j w.2.1 (α • ξ)) ≤ B_comp := by
  classical
  intro Out Stem Raw anchors nominal cell src L_k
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
  -- Build Stage-A (`I_row`-free) compact half-radius tube!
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
    have hdx : dist (x + u) x ≤ r / 2 := by
      rw [hdist_raw, add_sub_cancel_left]
      exact hu_le
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    exact hwf v hv (x + u) ((dist_triangle _ x _).trans (by linarith))
  have hsum_mem (z : anchors) (hz : z ∈ T.window k) (w : Raw) (hw : dist w (nominal z.val) ≤ r / 2) :
      w ∈ sumTube := by
    refine ⟨(nominal z.val, w - nominal z.val), ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, hdist_raw, sub_zero, ← hdist_raw]
      exact hw
    · change nominal z.val + (w - nominal z.val) = w; abel
  -- Stage-A compact product domain `domFull := sumTube ×ˢ (Icc 0 (r/2) ×ˢ L_k) ×ˢ Icc 1 (1 + r/2)`
  have hL_comp : IsCompact L_k := compact x_k cell.d
  let dom := sumTube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
  have hdom_comp : IsCompact dom :=
    hsum_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
  let ptOf : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Raw × NativeMarkSource 96 cell.d :=
    fun p ↦ (p.1, cell.sectionPoint p.1 + p.2.1.1 • p.2.1.2)
  have hpt_cont : ContinuousOn ptOf dom := by
    have hsec : ContinuousOn cell.sectionPoint sumTube :=
      fun w hw ↦ (hsum_works w hw).2.1.continuousAt.continuousWithinAt
    have hsecdom : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ cell.sectionPoint p.1) dom :=
      hsec.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    exact continuous_fst.continuousOn.prodMk
      (hsecdom.add (((continuous_fst.comp (continuous_fst.comp continuous_snd)).smul
        (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousOn))
  have hpt_guard : MapsTo ptOf dom cell.guard := by
    rintro ⟨w, ⟨scale, t⟩, α⟩ ⟨hw, ⟨hscale, ht⟩, _⟩
    rcases eq_or_lt_of_le hscale.1 with rfl | hpos
    · simpa only [ptOf, zero_smul, add_zero] using (hsum_works w hw).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hsum_works w hw
      exact (hfiber scale hpos (hscale.2.trans ((half_le_self hr.le).trans hscale_r))).1 ht
  have hpt_phys : ∀ p ∈ dom,
      NativePhysicalSampleAt j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p)) (cell.hessian (ptOf p)) := fun p hp ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := hsum_works p.1 hp.1
    exact (hphys (ptOf p) (hpt_guard hp)).1
  -- Continuity of every cell field on `dom`
  have hang_cont : ContinuousOn (fun p ↦ cell.angle (ptOf p)) dom :=
    hsm_guard.2.2.2.continuousOn.comp hpt_cont hpt_guard
  have hξ_cont : ContinuousOn (fun p ↦ src.chart (1, cell.angle (ptOf p))) dom :=
    src.chart.continuous.comp_continuousOn (continuousOn_const.prodMk hang_cont)
  have hright_cont (i : Fin 2) : ContinuousOn (fun p ↦ cell.right (ptOf p) i) dom :=
    (hsm_guard.1 i).continuousOn.comp hpt_cont hpt_guard
  have hleft_cont (i : Fin 2) : ContinuousOn (fun p ↦ cell.left (ptOf p) i) dom :=
    (hsm_guard.2.1 i).continuousOn.comp hpt_cont hpt_guard
  have hhess_cont : ContinuousOn (fun p ↦ cell.hessian (ptOf p)) dom :=
    hsm_guard.2.2.1.continuousOn.comp hpt_cont hpt_guard
  have hα_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ p.2.2) dom :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hα_pos : ∀ p ∈ dom, 0 < p.2.2 := fun p hp ↦ zero_lt_one.trans_le hp.2.2.1
  have hgain_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
      radialGainFactor n p.2.2 / p.2.2) dom :=
    (((radialGainFactor_continuousOn n).comp hα_cont hα_pos).div hα_cont
      fun p hp ↦ (hα_pos p hp).ne')
  have hgain_ne : ∀ p ∈ dom, radialGainFactor n p.2.2 / p.2.2 ≠ 0 := fun p hp ↦
    (div_pos (radialGainFactor_pos n (hα_pos p hp)) (hα_pos p hp)).ne'
  have bound_on_dom (g : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → ℝ) (hg : ContinuousOn g dom) :
      ∃ M : ℝ, 0 < M ∧ ∀ p ∈ dom, g p ≤ M := by
    by_cases hne : dom.Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := hdom_comp.exists_isMaxOn hne hg
      exact ⟨max 1 (g p₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun p hp ↦ (hp₀ hp).trans (le_max_right _ _)⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  have hαH_cont : ContinuousOn (fun p ↦ p.2.2 • cell.hessian (ptOf p)) dom :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
      hα_cont.smul (((continuous_apply l).comp
        (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i)).comp_continuousOn hhess_cont)
  -- 2a. Positive damping floor via `dom ×ˢ sphere 0 1`
  have hfloor_ex : ∃ floor : ℝ, 0 < floor ∧ ∀ p ∈ dom, ∀ u : CriticalEmbedding.E n,
      floor * ‖u‖ ^ 2 ≤
        markHessianForm (p.2.2 • cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u := by
    let Sph : Set (CriticalEmbedding.E n) := Metric.sphere (0 : CriticalEmbedding.E n) 1
    let domS := dom ×ˢ Sph
    have hdomS_comp : IsCompact domS := hdom_comp.prod (isCompact_sphere 0 1)
    let qForm : (Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) × CriticalEmbedding.E n → ℝ :=
      fun x ↦ markHessianForm (x.1.2.2 • cell.hessian (ptOf x.1)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x.2 x.2
    have hqForm_cont : ContinuousOn qForm domS := by
      have heq : EqOn qForm (fun x ↦ ∑ i : Fin n, ∑ l : Fin n,
          (EuclideanSpace.equiv (Fin n) ℝ x.2 i) *
            ((EuclideanSpace.equiv (Fin n) ℝ x.2 l) *
              Complex.imCLM ((x.1.2.2 • cell.hessian (ptOf x.1)) i l))) domS := fun x _ ↦ by
        dsimp only [qForm]
        rw [markHessianForm_apply]
        simp only [materialPhaseBilinear, _root_.sum_apply, _root_.smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_sum,
          map_smul, smul_eq_mul, Finset.mul_sum]
      refine ContinuousOn.congr ?_ heq
      have hcoord (k : Fin n) : ContinuousOn (fun x : (Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) × CriticalEmbedding.E n ↦
          EuclideanSpace.equiv (Fin n) ℝ x.2 k) domS :=
        ((continuous_apply k).comp ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd)).continuousOn
      have hH_ent (i l : Fin n) : ContinuousOn (fun x : (Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) × CriticalEmbedding.E n ↦
          Complex.imCLM ((x.1.2.2 • cell.hessian (ptOf x.1)) i l)) domS :=
        Complex.imCLM.continuous.comp_continuousOn
          ((((continuous_apply l).comp
            (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i)).comp_continuousOn
            hαH_cont).comp continuous_fst.continuousOn fun _ hx ↦ hx.1)
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun l _ ↦
        (hcoord i).mul ((hcoord l).mul (hH_ent i l))
    have hqForm_pos (p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) (hp : p ∈ dom)
        (u : CriticalEmbedding.E n) (hu : u ≠ 0) : 0 < qForm (p, u) := by
      have him : (phaseImaginaryWeight (cell.hessian (ptOf p))).PosDef := (hpt_phys p hp).2.2.2.2.1
      have hu_vec : (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)) ≠ 0 := by
        intro h0; apply hu; ext i
        exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
      have hpos_c : 0 < (star (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)) ⬝ᵥ
          ((phaseImaginaryWeight (cell.hessian (ptOf p))) *ᵥ
            (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)))).re :=
        (Complex.pos_iff.mp (him.dotProduct_mulVec_pos hu_vec)).1
      have heq_base : markHessianForm (cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u =
          (star (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)) ⬝ᵥ
            ((phaseImaginaryWeight (cell.hessian (ptOf p))) *ᵥ
              (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)))).re := by
        rw [markHessianForm_apply]
        simp only [materialPhaseBilinear, phaseImaginaryWeight, dotProduct, Matrix.mulVec,
          _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, map_sum, map_smul, smul_eq_mul,
          Complex.re_sum, Finset.mul_sum, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
          sub_zero, Complex.imCLM_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      have hsm : qForm (p, u) = p.2.2 *
          markHessianForm (cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u := by
        dsimp only [qForm]
        rw [markHessianForm_smul_real]; rfl
      rw [hsm, heq_base]
      exact mul_pos (hα_pos p hp) hpos_c
    by_cases hne : domS.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hdomS_comp.exists_isMinOn hne hqForm_cont
      have hx₀_ne : x₀.2 ≠ 0 := by
        intro h0; have hm := mem_sphere_zero_iff_norm.mp hx₀.2; rw [h0, norm_zero] at hm; norm_num at hm
      refine ⟨qForm x₀, hqForm_pos x₀.1 hx₀.1 x₀.2 hx₀_ne, fun p hp u ↦ ?_⟩
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let u₁ : CriticalEmbedding.E n := ‖u‖⁻¹ • u
        have hu₁_mem : u₁ ∈ Sph := by
          simp only [Sph, mem_sphere_zero_iff_norm, u₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
        have hle : qForm x₀ ≤ qForm (p, u₁) := hmin (show (p, u₁) ∈ domS from ⟨hp, hu₁_mem⟩)
        have hscale_q : qForm (p, u) = ‖u‖ ^ 2 * qForm (p, u₁) := by
          have hu_eq : u = ‖u‖ • u₁ := by simp only [u₁, smul_inv_smul₀ hnu.ne']
          conv_lhs => rw [hu_eq]
          dsimp only [qForm]
          simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
        change qForm x₀ * ‖u‖ ^ 2 ≤ qForm (p, u)
        rw [hscale_q]
        nlinarith [sq_nonneg ‖u‖, hle]
    · refine ⟨1, zero_lt_one, fun p hp u ↦ ?_⟩
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hu₁_mem : ‖u‖⁻¹ • u ∈ Sph := by
          simp only [Sph, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
        exact (hne ⟨(p, ‖u‖⁻¹ • u), hp, hu₁_mem⟩).elim
  obtain ⟨floor, hfloor_pos, hfloor_bd⟩ := hfloor_ex
  -- 2b. Hessian norm cap
  obtain ⟨cap_ang, hcap_pos, hcap_bd⟩ := bound_on_dom
    (fun p ↦ max
      ‖markHessianForm (p.2.2 • cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖
      ‖markHessianForm (p.2.2 • cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖)
    (continuous_max.comp_continuousOn
      (((continuous_norm_markHessianForm Complex.imCLM).comp_continuousOn hαH_cont).prodMk
       ((continuous_norm_markHessianForm Complex.reCLM).comp_continuousOn hαH_cont)))
  -- 2c. Frequency norm bound
  obtain ⟨freq, hfreq_pos, hfreq_bd⟩ := bound_on_dom
    (fun p ↦ ‖p.2.2 • src.chart (1, cell.angle (ptOf p))‖)
    (hα_cont.smul hξ_cont).norm
  -- 2d. Right-column norm bound
  obtain ⟨Bβ, hBβ_pos, hBβ_bd⟩ := bound_on_dom
    (fun p ↦ ‖(fun i : Fin 2 ↦ (radialGainFactor n p.2.2 / p.2.2) • cell.right (ptOf p) i)‖)
    (continuousOn_pi.mpr fun i ↦ hgain_cont.smul (hright_cont i)).norm
  -- 2e. Left-column norm bound
  obtain ⟨B_left, hBleft_pos, hBleft_bd⟩ := bound_on_dom
    (fun p ↦ max
      ‖(radialGainFactor n p.2.2 / p.2.2)⁻¹ • cell.left (ptOf p) 0‖
      ‖(radialGainFactor n p.2.2 / p.2.2)⁻¹ • cell.left (ptOf p) 1‖)
    (continuous_max.comp_continuousOn
      ((((hgain_cont.inv₀ hgain_ne).smul (hleft_cont 0)).norm).prodMk
       (((hgain_cont.inv₀ hgain_ne).smul (hleft_cont 1)).norm)))
  -- Stage-A outputs are complete! Now refine Stage-A and solve Stage-B/C (`B_gram, B_comp`) for each `I_row ≥ 0`.
  refine ⟨floor, cap_ang, freq, Bβ, B_left, hfloor_pos, hcap_pos, hfreq_pos, hBβ_pos, hBleft_pos, ?_, ?_⟩
  · intro z hz w hw scale hscale t ht α hα
    let p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) := (w, (scale, t), α)
    have hpdom : p ∈ dom := ⟨hsum_mem z hz w hw, ⟨hscale, ht⟩, hα⟩
    refine ⟨hfloor_bd p hpdom,
      (le_max_left _ _).trans (hcap_bd p hpdom),
      (le_max_right _ _).trans (hcap_bd p hpdom),
      hfreq_bd p hpdom,
      hBβ_bd p hpdom,
      fun i ↦ by
        fin_cases i
        · exact (le_max_left _ _).trans (hBleft_bd p hpdom)
        · exact (le_max_right _ _).trans (hBleft_bd p hpdom)⟩
  · intro I_row _hI0
    let invSet : Set Raw :=
      {w : Raw | ∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row}
    let tube : Set Raw := sumTube ∩ invSet
    have hinv_closed : IsClosed invSet :=
      (isClosed_hasBoundedRightInverse (S := S) (Out := Out) I_row).preimage
        (continuous_fst.comp continuous_snd)
    have htube_comp : IsCompact tube := hsum_comp.inter_right hinv_closed
    have htube_sub : tube ⊆ sumTube := inter_subset_left
    have htube_works : ∀ w ∈ tube, cell.works j met eb src (law x_k cell.d) L_k w :=
      fun w hw ↦ hsum_works w (htube_sub hw)
    have htube_onto : ∀ w ∈ tube, Function.Surjective w.2.1 := by
      rintro w ⟨_, R_inv, hcomp, _⟩ y
      refine ⟨R_inv y, ?_⟩
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L : Out →L[ℝ] Out ↦ L y) hcomp
    obtain ⟨B_comp, hBcomp_pos, hBcomp_bd⟩ :=
      cell.exists_uniform_radial_mixedStressRangeSection_bound_on_tube j met eb src
        htube_comp hL_comp htube_works hsm_guard htube_onto (ρ := r / 2)
        ⟨(half_pos hr).le, (half_le_self hr.le).trans hscale_r⟩
    let domI := tube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
    have hdomI_comp : IsCompact domI :=
      htube_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
    have hdomI_sub : domI ⊆ dom := fun _ hp ↦ ⟨htube_sub hp.1, hp.2⟩
    let G_map : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun p ↦
        let pair := nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))
        p.2.2 • phaseRowGram pair.1 pair.2
    have hG_cont : ContinuousOn G_map domI := by
      have hright_I (i : Fin 2) : ContinuousOn (fun p ↦ cell.right (ptOf p) i) domI :=
        (hright_cont i).mono hdomI_sub
      have hleft_I (i : Fin 2) : ContinuousOn (fun p ↦ cell.left (ptOf p) i) domI :=
        (hleft_cont i).mono hdomI_sub
      have hξ_I : ContinuousOn (fun p ↦ src.chart (1, cell.angle (ptOf p))) domI :=
        hξ_cont.mono hdomI_sub
      have hα_I : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ p.2.2) domI :=
        hα_cont.mono hdomI_sub
      have htab_cont (i : Fin 2) :
          ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i) (cell.left (ptOf p))) domI := by
        have h1 : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i) (cell.left (ptOf p))).1) domI := by
          apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
          change ContinuousOn (fun p ↦ (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap
            (cell.right (ptOf p) i) (cell.left (ptOf p) l))) domI
          exact (eb.coord a).toContinuousLinearMap.continuous.comp_continuousOn
            (((contractionKernelCovectorOperator j.toLinearMap).continuous.comp_continuousOn (hright_I i)).clm_apply
              (hleft_I l))
        have h2 : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i) (cell.left (ptOf p))).2) domI := by
          have hrinv_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
              metricRowRightInverse met p.1.2.1) domI := by
            let projC : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → (S →L[ℝ] Out) := fun q ↦ q.1.2.1
            have hproj : Continuous projC :=
              continuous_fst.comp (continuous_snd.comp continuous_fst)
            exact fun p hp ↦
              (((metricRowRightInverse_smooth met hmet_pos (projC p) (htube_onto p.1 hp.1)).continuousAt).comp
                (hproj.continuousAt (x := p))).continuousWithinAt
          apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
          change ContinuousOn (fun p ↦ (mixedStressCovector j (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p) i)) (metricRowRightInverse met p.1.2.1 (p.1.2.2 (eb a) (cell.left (ptOf p) l)))) domI
          have hmix : ContinuousOn (fun p ↦ mixedStressCovector j (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i)) domI :=
            hξ_I.clm_comp ((contractionKernelCovectorOperator j.toLinearMap).continuous.comp_continuousOn (hright_I i))
          have hjet_app : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
              p.1.2.2 (eb a) (cell.left (ptOf p) l)) domI :=
            ((continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.clm_apply
              continuousOn_const).clm_apply (hleft_I l)
          exact hmix.clm_apply (hrinv_cont.clm_apply hjet_app)
        exact h1.prodMk h2
      have hpair_cont : ContinuousOn (fun p ↦
          nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))) domI := by
        have hopen (sel : (Matrix (Fin n) (Fin 2) ℝ × Matrix (Fin n) (Fin 2) ℝ) → Matrix (Fin n) (Fin 2) ℝ)
            (hsel : Continuous sel) :
            ContinuousOn (fun p ↦ openedRightTable (fun i ↦ sel (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2)
              (src.chart (1, cell.angle (ptOf p))) (cell.right (ptOf p) i) (cell.left (ptOf p))))) domI := by
          apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
          have h0 := (((continuous_apply l).comp (continuous_apply a)).comp hsel).comp_continuousOn (htab_cont 0)
          have h1 := (((continuous_apply l).comp (continuous_apply a)).comp hsel).comp_continuousOn (htab_cont 1)
          exact ((Complex.continuous_ofReal.comp_continuousOn h0).add
            ((continuousOn_const (c := Complex.I)).mul (Complex.continuous_ofReal.comp_continuousOn h1))).congr
            fun p _ ↦ by
              apply Complex.ext <;>
                simp [openedRightTable, physicalRightColumns, columnsOfRealImag,
                  Fintype.linearCombination_apply_single]
        exact (hopen Prod.fst continuous_fst).prodMk (hopen Prod.snd continuous_snd)
      have hent {α β : Type} (M_mat : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix α β ℂ)
          (hM : ContinuousOn M_mat domI) (i : α) (l : β) :
          ContinuousOn (fun p ↦ M_mat p i l) domI :=
        ((continuous_apply l).comp
          (continuous_apply i : Continuous fun M : Matrix α β ℂ ↦ M i)).comp_continuousOn hM
      have hgram_cont : ContinuousOn (fun p ↦
          phaseRowGram
            (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p)) (cell.left (ptOf p))).1
            (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p)) (cell.left (ptOf p))).2) domI := by
        have h1 := continuous_fst.comp_continuousOn hpair_cont
        have h2 := continuous_snd.comp_continuousOn hpair_cont
        have hconj {M_mat : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin n) (Fin 2) ℂ}
            (hM : ContinuousOn M_mat domI) : ContinuousOn (fun p ↦ (M_mat p)ᴴ) domI :=
          continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
            (Complex.continuous_conj.comp_continuousOn (hent (α := Fin n) (β := Fin 2) M_mat hM l i)).congr
              fun _ _ ↦ rfl
        have hmul {A_m : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin 2) (Fin n) ℂ}
            {B_m : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin n) (Fin 2) ℂ}
            (hA : ContinuousOn A_m domI) (hB : ContinuousOn B_m domI) :
            ContinuousOn (fun p ↦ A_m p * B_m p) domI :=
          continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
            (continuousOn_finsetSum Finset.univ fun m _ ↦
              (hent (α := Fin 2) (β := Fin n) A_m hA i m).mul
                (hent (α := Fin n) (β := Fin 2) B_m hB m l)).congr fun p _ ↦ by
                  simp only [Matrix.mul_apply]; rfl
        have hdiff := (hmul (hconj h1) h2).sub (hmul (hconj h2) h1)
        exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
          ((continuousOn_const (c := (2 * Complex.I)⁻¹)).mul
            (hent (α := Fin 2) (β := Fin 2) _ hdiff i l)).congr fun p _ ↦ rfl
      exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
        (hα_I.smul (hent (α := Fin 2) (β := Fin 2) _ hgram_cont i l)).congr fun _ _ ↦ rfl
    have hG_pos : MapsTo G_map domI {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := fun p hp ↦ by
      have hp' : p ∈ dom := hdomI_sub hp
      have hpd : (phaseRowGram
          (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))).1
          (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))).2).PosDef := (hpt_phys p hp').2.2.2.2.2.2.1
      set G₀ := phaseRowGram
        (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))).1
        (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))).2
      change (p.2.2 • G₀).PosDef
      apply Matrix.PosDef.of_dotProduct_mulVec_pos
      · ext a b
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.star_def, hpd.1.apply a b]
      · intro v hv
        have hvp := Complex.pos_iff.mp (hpd.dotProduct_mulVec_pos hv)
        have hmul : star v ⬝ᵥ ((p.2.2 • G₀) *ᵥ v) = (p.2.2 : ℂ) * (star v ⬝ᵥ (G₀ *ᵥ v)) := by
          simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
        rw [hmul, Complex.pos_iff]
        refine ⟨?_, ?_⟩
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_pos (hα_pos p hp') hvp.1
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← hvp.2, mul_zero, zero_mul, add_zero]
    have hBgram_ex : ∃ B_gram : ℝ, 0 < B_gram ∧ ∀ p ∈ domI, gramPriceMajorant n (G_map p) ≤ B_gram := by
      by_cases hne : domI.Nonempty
      · obtain ⟨p₀, _, hp₀⟩ := hdomI_comp.exists_isMaxOn hne ((gramPriceMajorant_continuousOn n).comp hG_cont hG_pos)
        exact ⟨max 1 (gramPriceMajorant n (G_map p₀)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
          fun p hp ↦ (hp₀ hp).trans (le_max_right _ _)⟩
      · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
    obtain ⟨B_gram, hBgram_pos, hBgram_bd⟩ := hBgram_ex
    refine ⟨B_gram, B_comp, hBgram_pos, hBcomp_pos, ?_⟩
    intro z hz w hw hinv scale hscale t ht α hα
    have hw_tube : w ∈ tube := ⟨hsum_mem z hz w hw, hinv⟩
    let p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) := (w, (scale, t), α)
    have hpdomI : p ∈ domI := ⟨hw_tube, ⟨hscale, ht⟩, hα⟩
    refine ⟨hBgram_bd p hpdomI, ?_⟩
    have h1 := hBcomp_bd w hw_tube scale hscale t ht α hα.1
    have hinv_le1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα.1
    exact h1.trans (mul_le_of_le_one_left hBcomp_pos.le hinv_le1)

end PreStateTemplateConditioning

end CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
end
